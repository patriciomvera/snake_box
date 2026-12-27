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
private def s2737666 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3424613) (lf 155653) (lf 155653)) (lf 127005338443943) (lf 15503777927) (lf 130307497500845)) (node (node (lf 9887797121270329483268) (lf 10940022812) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 15906349229) (lf 8781650092566125265038) (lf 1007715)) (node (node (lf 5838659591) (lf 13087604776) (lf 5838659591) (lf 5838659591)) (lf 846777897163571364) (lf 14967070875) (lf 14093884496544365527102)) (node (node (lf 2214846493) (lf 125359358771296) (lf 2214846493) (lf 2214846493)) (lf 1135011022429847708) (lf 1876069) (lf 3309861))) (node (node (node (lf 2483200005) (lf 3482023) (lf 2483200005) (lf 2483200005)) (lf 10920940892388331929636) (lf 647245) (lf 132507192058063)) (node (node (lf 1187857) (lf 10603487262) (lf 1187857) (lf 1187857)) (lf 11745419407) (lf 14027432081) (lf 8389566565)) (node (node (lf 188437) (lf 125356405981236) (lf 188437) (lf 188437)) (lf 105015642742935) (lf 1135030266031079580) (lf 141304358969585)) (node (node (lf 123705863954577) (lf 15772467302) (lf 123705863954577) (lf 123705863954577)) (lf 96114251522628260181950494) (lf 108203214782563847118798918) (lf 3375413))) (node (node (node (lf 2617319431) (lf 3416479) (lf 2617319431) (lf 2617319431)) (lf 828755251310133384) (lf 7315529805) (lf 62129856946225)) (node (node (lf 82814444134824463330082835) (lf 139648580960286) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 97318524493969) (lf 1728661) (lf 17181909176)) (node (node (lf 102815008776339) (lf 131953610063926) (lf 102815008776339) (lf 102815008776339)) (lf 8254906427) (lf 140202833862875) (lf 3293443)) (node (node (lf 55528894308389) (lf 138555109113976) (lf 55528894308389) (lf 55528894308389)) (lf 175926021685280) (lf 62129454243881) (lf 3440961))) (node (node (node (lf 2751537159) (lf 92368640737296) (lf 2751537159) (lf 2751537159)) (lf 4094042157) (lf 7449747535) (lf 132507057660081)) (node (node (lf 29139004465157) (lf 15435874339) (lf 29139004465157) (lf 29139004465157)) (lf 12282405043) (lf 122060220809366) (lf 9372081034554964132026)) (node (node (lf 1302559) (lf 16107724912) (lf 1302559) (lf 1302559)) (lf 4094074909) (lf 9371954918371161194654) (lf 3375385)) (node (lf 125906229436549) (lf 15369609413) (lf 68727060930661) (lf 3342667)))) (node (node (node (node (lf 1335429) (lf 3408231) (lf 1335429) (lf 1335429)) (lf 127005875364007) (lf 127008023044231) (lf 1957999)) (node (node (lf 95118293082253) (lf 10469531676) (lf 95118293082253) (lf 95118293082253)) (lf 3288719399) (lf 62127843434513) (lf 679987)) (node (node (lf 47832446984199) (lf 126455112319016) (lf 47832446984199) (lf 47832446984199)) (lf 846777897163456660) (lf 2072795) (lf 141304358985919)) (node (node (lf 6509830175) (lf 131956428636256) (lf 6509830175) (lf 6509830175)) (lf 4228341791) (lf 107598678076773038304280612) (lf 3408169))) (node (node (node (lf 11074084997) (lf 3391859) (lf 11074084997) (lf 11074084997)) (lf 101716168335525) (lf 1695949) (lf 132507191861423)) (node (node (lf 114908697059469) (lf 100066161770526) (lf 114908697059469) (lf 114908697059469)) (lf 16040452239) (lf 16174948497) (lf 8121147495)) (node (node (lf 270357) (lf 131953475846196) (lf 270357) (lf 270357)) (lf 855785096552431766) (lf 53332690001951) (lf 141304224751841)) (node (node (lf 1335331) (lf 139653412798566) (lf 1335331) (lf 1335331)) (lf 105015642808479) (lf 108203214782563297027211302) (lf 3506485))) (node (node (node (lf 4764917767) (lf 3539325) (lf 4764917767) (lf 4764917767)) (lf 1433773) (lf 7315496973) (lf 62129722499121)) (node (node (lf 14161191059) (lf 12080930868) (lf 14161191059) (lf 14161191059)) (lf 132503030833321) (lf 1761367) (lf 2056315)) (node (node (lf 1286173) (lf 14362001475) (lf 1286173) (lf 1286173)) (lf 12819325107) (lf 123710025162911) (lf 3449251)) (node (lf 88253503491431971867082756) (lf 1597507) (lf 66527500738601) (lf 3547567))) (node (node (node (lf 9740061023700435124228) (lf 117657408552976) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 7315234853) (lf 5302181903) (lf 1085498367919390896)) (node (node (lf 99516339626117) (lf 1925283) (lf 99516339626117) (lf 99516339626117)) (lf 12282388627) (lf 8120967255) (lf 1711436586065756220)) (node (node (lf 86441664369572614550765582) (lf 16913031292) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 8389107741) (lf 6510338129) (lf 3522841)) (node (lf 8412526040113556504708) (lf 15369543813) (lf 68727060930605) (lf 3293529)))) (node (node (node (node (lf 1597575) (lf 3342701) (lf 1597575) (lf 1597575)) (lf 8486285992611741450374) (lf 14027382921) (lf 69826572574799)) (node (node (lf 17043571204103) (lf 125354795368476) (lf 17043571204103) (lf 17043571204103)) (lf 4228243495) (lf 12396716465226540220432) (lf 2056371)) (node (node (lf 100615985488007) (lf 136350717116456) (lf 100615985488007) (lf 100615985488007)) (lf 11437512784544503578646) (lf 2072801) (lf 1153061709118554334)) (node (node (lf 2214830097) (lf 126459138850916) (lf 2214830097) (lf 2214830097)) (lf 8523341879) (lf 129757741859012) (lf 3162411))) (node (node (node (lf 13221601413) (lf 3424633) (lf 13221601413) (lf 13221601413)) (lf 101716168335497) (lf 1695939) (lf 9372026984762366017742)) (node (node (lf 6493974569610265067656) (lf 123155906297886) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 7583703087) (lf 5839151123) (lf 8523800663)) (node (node (lf 32437673631771) (lf 12214362166) (lf 32437673631771) (lf 32437673631771)) (lf 136901614297257) (lf 69825364451415) (lf 1157564759124410592)) (node (node (lf 811043) (lf 16644923512) (lf 811043) (lf 811043)) (lf 860289795624386718) (lf 130857387704486) (lf 3424567))) (node (node (node (lf 13355786375) (lf 3441023) (lf 13355786375) (lf 13355786375)) (lf 1433763) (lf 1679557) (lf 13577312605488242360368)) (node (node (lf 12013756563) (lf 1335363) (lf 12013756563) (lf 12013756563)) (lf 1080961229026328744) (lf 5839052823) (lf 8523833435)) (node (node (lf 103914386186389) (lf 15301640259) (lf 103914386186389) (lf 103914386186389)) (lf 16845856923) (lf 140202699612375) (lf 3178761)) (node (lf 95119098552453) (lf 811075) (lf 909419) (lf 3211591))) (node (node (node (lf 9731907717) (lf 9664552976) (lf 9731907717) (lf 9731907717)) (lf 11879686309) (lf 14966989007) (lf 974965)) (node (node (lf 810733704834072708) (lf 16644333688) (lf 810733704834072708) (lf 810733704834072708)) (lf 11363464594523139899412) (lf 189124053827670) (lf 17249050861)) (node (node (lf 8191075032088930599054) (lf 125358687682646) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 95509714816837451367415836) (lf 17248821457) (lf 3440925)) (node (lf 30239321546759) (lf 1630279) (lf 139104396091621) (lf 3375457)))) (node (node (node (node (lf 1089541) (lf 3375473) (lf 1089541) (lf 1089541)) (lf 26940786663433) (lf 114362498449544) (lf 110620845065368920025317422)) (node (node (lf 96217938927759) (lf 131951865233436) (lf 96217938927759) (lf 96217938927759)) (lf 12819243183) (lf 132506252353743) (lf 137454121795762)) (node (node (lf 819742003734659206) (lf 12080144436) (lf 819742003734659206) (lf 819742003734659206)) (lf 101717107957911) (lf 2072781) (lf 1148555359906676926)) (node (node (lf 794657) (lf 136354743648356) (lf 794657) (lf 794657)) (lf 69823216705591) (lf 129757741613220) (lf 3309867))) (node (node (node (lf 7231862348606289805445) (lf 3187075) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 101716705222793) (lf 1925339) (lf 9372022478413690945710)) (node (node (lf 7674638256168252833928) (lf 15771877406) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3288670225) (lf 14698602707) (lf 7986667575)) (node (node (lf 10404369013426501148690) (lf 125356540198966) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 136351858458792) (lf 69825364353055) (lf 3162371)) (node (node (lf 1859747) (lf 17047576702) (lf 1859747) (lf 1859747)) (lf 4228358177) (lf 62129454243941) (lf 3277117))) (node (node (node (lf 13356032135) (lf 85771570872336) (lf 13356032135) (lf 13356032135)) (lf 1925307) (lf 15906480269) (lf 141303419363537)) (node (node (lf 3556941843) (lf 15033172003) (lf 3556941843) (lf 3556941843)) (lf 3959857203) (lf 122609976631495) (lf 16980598971)) (node (node (lf 12684894365) (lf 1925187) (lf 12684894365) (lf 12684894365)) (lf 4094124061) (lf 122609976598687) (lf 3293453)) (node (lf 125905424130181) (lf 1859779) (lf 1958123) (lf 3162443))) (node (node (node (lf 1155085) (lf 138548129792016) (lf 1155085) (lf 1155085)) (lf 12684992677) (lf 13893165199) (lf 958515)) (node (node (lf 2080563207) (lf 17046986878) (lf 2080563207) (lf 2080563207)) (lf 93091568025196665124454420) (lf 2056411) (lf 2089087)) (node (node (lf 8191210140077751713934) (lf 131955757547606) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 139100905971885) (lf 1859683) (lf 3490079)) (node (lf 56628540137479) (lf 15503843527) (lf 139104396091565) (lf 3514795))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3457381) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 100616656707719) (lf 127008023109831) (lf 9298240007368016167116)) (node (node (lf 9887797121271134789636) (lf 92369446043676) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 15906218125) (lf 1712209) (lf 1007699)) (node (node (lf 5838921751) (lf 117659019165736) (lf 5838921751) (lf 5838921751)) (lf 846777897163571348) (lf 1843419) (lf 14093884494345342271550)) (node (node (lf 2214846481) (lf 126458870415456) (lf 2214846481) (lf 2214846481)) (lf 1135011022027194524) (lf 59930430971941) (lf 3227943))) (node (node (node (lf 4630814725) (lf 3506545) (lf 4630814725) (lf 4630814725)) (lf 10920940888539839889416) (lf 745549) (lf 132507192058031)) (node (node (lf 44533509398543) (lf 10940039198) (lf 44533509398543) (lf 44533509398543)) (lf 16040452263) (lf 132505178579089) (lf 8389566517)) (node (node (lf 2214780937) (lf 126455917625396) (lf 2214780937) (lf 2214780937)) (lf 855785096552530086) (lf 1826911) (lf 141304358969569)) (node (node (lf 88521290514576) (lf 131956831289446) (lf 88521290514576) (lf 88521290514576)) (lf 105015911309471) (lf 108203214782563847118798886) (lf 3391797))) (node (node (node (lf 4764803079) (lf 3441021) (lf 4764803079) (lf 4764803079)) (lf 828759099802173576) (lf 5436448781) (lf 62129856913457)) (node (node (lf 10134659219) (lf 11274616867) (lf 10134659219) (lf 10134659219)) (lf 132503030849705) (lf 14161584277) (lf 17181909176)) (node (node (lf 120407194820755) (lf 136351656640566) (lf 120407194820755) (lf 120407194820755)) (lf 12819341499) (lf 123710025195679) (lf 3326211)) (node (node (lf 55528088969221) (lf 139654620758136) (lf 55528088969221) (lf 55528088969221)) (lf 1441185969645944864) (lf 66527500754985) (lf 3473729))) (node (node (node (lf 1140924421) (lf 98965710602256) (lf 1140924421) (lf 1140924421)) (lf 3288702989) (lf 5436465167) (lf 141303419117745)) (node (node (lf 99516339626131) (lf 15436374118) (lf 99516339626131) (lf 99516339626131)) (lf 12550840499) (lf 118211594469526) (lf 2072701)) (node (node (lf 34636696870935) (lf 16643981379) (lf 34636696870935) (lf 34636696870935)) (lf 8389107765) (lf 9371954918371161129118) (lf 3408153)) (node (lf 6641602578041397330052) (lf 13758931077) (lf 62129722662989) (lf 3293521)))) (node (node (node (node (lf 1597573) (lf 3424615) (lf 1597573) (lf 1597573)) (lf 127005875298439) (lf 8486466157489704943750) (lf 69826572574823)) (node (node (lf 112710479126669) (lf 13087506460) (lf 112710479126669) (lf 112710479126669)) (lf 4228259887) (lf 62128917192781) (lf 111830139851395718072385586)) (node (node (lf 100615985488019) (lf 11275165736) (lf 100615985488019) (lf 100615985488019)) (lf 1499191) (lf 1794205) (lf 141304358887647)) (node (node (lf 2214830097) (lf 136354475212896) (lf 2214830097) (lf 2214830097)) (lf 8523341883) (lf 107598678058756990325784612) (lf 3424553))) (node (node (node (lf 13221568645) (lf 3252619) (lf 13221568645) (lf 13221568645)) (lf 92919941079177) (lf 1679555) (lf 140203773452495)) (node (node (lf 114909770817677) (lf 10603749406) (lf 114909770817677) (lf 114909770817677)) (lf 1450033) (lf 132506252353681) (lf 8121147479)) (node (node (lf 270345) (lf 136351522422836) (lf 270345) (lf 270345)) (lf 855784546461073558) (lf 69825498701903) (lf 141304224686305)) (node (node (lf 303139) (lf 16107044971) (lf 303139) (lf 303139)) (lf 140200551833775) (lf 127008828350631) (lf 3522869))) (node (node (node (lf 4765048839) (lf 3359103) (lf 4765048839) (lf 4765048839)) (lf 1417379) (lf 14027432133) (lf 13577312605488510992464)) (node (node (lf 10403111059) (lf 12214255651) (lf 10403111059) (lf 10403111059)) (lf 132503030833297) (lf 6376054867) (lf 8523849851)) (node (node (lf 33537051025429) (lf 14362894422) (lf 33537051025429) (lf 33537051025429)) (lf 12819325083) (lf 140202833862863) (lf 3514795)) (node (lf 88255274378863047984037892) (lf 565315) (lf 66528037642281) (lf 3178821))) (node (node (node (lf 9731907719) (lf 123154966773776) (lf 9731907719) (lf 9731907719)) (lf 7315365933) (lf 7449862223) (lf 9445818464107209818288)) (node (node (lf 10537312389) (lf 16107044899) (lf 10537312389) (lf 10537312389)) (lf 12550824083) (lf 794711) (lf 1711436586065690684)) (node (node (lf 105014166282395) (lf 17046683715) (lf 105014166282395) (lf 105014166282395)) (lf 33538661785629) (lf 1585320401457250336) (lf 3277083)) (node (lf 1368103) (lf 15369609413) (lf 68726792429645) (lf 3211615)))) (node (node (node (node (lf 1335443) (lf 3211631) (lf 1335443) (lf 1335443)) (lf 8486322024707295297670) (lf 14027366537) (lf 69826572574767)) (node (node (lf 25840603766799) (lf 126454307012636) (lf 25840603766799) (lf 25840603766799)) (lf 7449600047) (lf 15101206735) (lf 1859795)) (node (node (lf 118208171532423) (lf 138549740404776) (lf 118208171532423) (lf 118208171532423)) (lf 11437512780695877238806) (lf 1843357) (lf 1153061709118554302)) (node (node (lf 53328528777233) (lf 15301697636) (lf 53328528777233) (lf 53328528777233)) (lf 4228243487) (lf 129757741858980) (lf 3195179))) (node (node (node (lf 11074183301) (lf 3449251) (lf 11074183301) (lf 11074183301)) (lf 101716705222821) (lf 1794255) (lf 9372026984762366017710)) (node (node (lf 7674566190327676371080) (lf 125354929586206) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 3288703017) (lf 1761491) (lf 8523800631)) (node (node (lf 50029859676187) (lf 13087719478) (lf 50029859676187) (lf 50029859676187)) (lf 136901614280873) (lf 69825364451359) (lf 1157564759124345056)) (node (node (lf 1351843) (lf 16912449643) (lf 1351843) (lf 1351843)) (lf 1144019321196298414) (lf 127008761233574) (lf 3473719))) (node (node (node (lf 11208351879) (lf 3473791) (lf 11208351879) (lf 11208351879)) (lf 1532079) (lf 15906480325) (lf 13577312604388730732592)) (node (node (lf 7748434236364146507923) (lf 1597603) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1080961229026328720) (lf 47834326425623) (lf 8523833403)) (node (node (lf 10537361549) (lf 15302418532) (lf 10537361549) (lf 10537361549)) (lf 9224227824150620029082) (lf 122610245099679) (lf 3227913)) (node (lf 125905692598437) (lf 1614019) (lf 876643) (lf 3227975))) (node (node (node (lf 11342520453) (lf 15771762704) (lf 11342520453) (lf 11342520453)) (lf 12685025453) (lf 16040730831) (lf 1007733)) (node (node (lf 1237015) (lf 16912449571) (lf 1237015) (lf 1237015)) (lf 11363716799950764785700) (lf 1794139) (lf 17249050813)) (node (node (lf 8191210140627843104918) (lf 126458199326806) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 103916399665309) (lf 15101206689) (lf 3490077)) (node (lf 56628540153895) (lf 56630687883271) (lf 132507057823949) (lf 3408225)))) (node (node (node (node (lf 872488965) (lf 3408241) (lf 872488965) (lf 872488965)) (lf 57727649128487) (lf 13289160840) (lf 110621361578709332567638062)) (node (node (lf 113810124972175) (lf 136349911810076) (lf 113810124972175) (lf 113810124972175)) (lf 11879702671) (lf 132505178595473) (lf 8389599349)) (node (node (lf 963857191810515078) (lf 13087703092) (lf 963857191810515078) (lf 963857191810515078)) (lf 105015777091751) (lf 1679517) (lf 141304359002361)) (node (node (lf 6509830161) (lf 138553766936676) (lf 6509830161) (lf 6509830161)) (lf 69823216705567) (lf 1892455) (lf 3326251))) (node (node (node (lf 1105927) (lf 3219847) (lf 1105927) (lf 1105927)) (lf 6789194545579406164104) (lf 1053962173398220994) (lf 1974385)) (node (node (lf 1204243) (lf 131951999451166) (lf 1204243) (lf 1204243)) (lf 7583703081) (lf 14430134419) (lf 2039929)) (node (node (lf 87421711769747) (lf 126456051843126) (lf 87421711769747) (lf 87421711769747)) (lf 4228358203) (lf 105784551419033653416149022) (lf 3187075)) (node (node (lf 1351717) (lf 136355548954736) (lf 1351717) (lf 1351717)) (lf 4094042145) (lf 66527500755045) (lf 3277119))) (node (node (node (lf 7305658333200028598407) (lf 86871082516496) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1053944579064430754) (lf 1695823) (lf 141303419363505)) (node (node (lf 1946329093) (lf 15033720928) (lf 1946329093) (lf 1946329093)) (lf 3557187603) (lf 118211661586583) (lf 17114816731)) (node (node (lf 10537312397) (lf 1597547) (lf 10537312397) (lf 10537312397)) (lf 8389107771) (lf 140202699579551) (lf 3293455)) (node (lf 99517413499013) (lf 1613893) (lf 1925347) (lf 3195211))) (node (node (node (lf 15944059559941) (lf 139647641436176) (lf 15944059559941) (lf 15944059559941)) (lf 11611185293) (lf 16040845519) (lf 1007735)) (node (node (lf 3691241495) (lf 98967321215016) (lf 3691241495) (lf 3691241495)) (lf 11363716799950764670996) (lf 1794203) (lf 14093884496544902529118)) (node (node (lf 1318945) (lf 136353804124246) (lf 1318945) (lf 1318945)) (lf 139100905971869) (lf 6913040483) (lf 3522847)) (node (lf 88858040197222780681601030) (lf 13893165191) (lf 132507057627309) (lf 3539297))))) (node (node (node (node (node (lf 1106053) (lf 3539301) (lf 1106053) (lf 1106053)) (lf 127005875314855) (lf 118211393151111) (lf 9298240007368015970476)) (node (node (lf 86321394720901) (lf 98966515908636) (lf 86321394720901) (lf 86321394720901)) (lf 8707709976289488437388) (lf 62128917192783) (lf 1007667)) (node (node (lf 47832446984211) (lf 123156577386536) (lf 47832446984211) (lf 47832446984211)) (lf 828761849185206420) (lf 16980386011) (lf 141304358985967)) (node (node (lf 270367) (lf 15033262176) (lf 270367) (lf 270367)) (lf 1564735) (lf 59930162274341) (lf 3309863))) (node (node (node (lf 9463472261) (lf 3539313) (lf 9463472261) (lf 9463472261)) (lf 10920940892388331929608) (lf 745551) (lf 140203907735759)) (node (node (lf 26939175837705) (lf 92369580261406) (lf 26939175837705) (lf 26939175837705)) (lf 12819226767) (lf 16175079633) (lf 7852564533)) (node (node (lf 270359) (lf 12080472116) (lf 270359) (lf 270359)) (lf 855785096552530070) (lf 69825498701915) (lf 141304358904033)) (node (node (lf 123156108132496) (lf 136354877866086) (lf 123156108132496) (lf 123156108132496)) (lf 140200551866551) (lf 108203214755541699262988326) (lf 3424565))) (node (node (node (lf 2617368583) (lf 3473789) (lf 2617368583) (lf 2617368583)) (lf 828759099802157192) (lf 7315497029) (lf 62129856716849)) (node (node (lf 10403094675) (lf 11275624488) (lf 10403094675) (lf 10403094675)) (lf 132503030849681) (lf 1613973) (lf 2039992)) (node (node (lf 981886983818403986) (lf 138550679928886) (lf 981886983818403986) (lf 981886983818403986)) (lf 12685107355) (lf 123710025162959) (lf 3350935)) (node (node (lf 55528894341157) (lf 139654889193596) (lf 55528894341157) (lf 55528894341157)) (lf 175926021586976) (lf 66528037642341) (lf 3506497))) (node (node (node (lf 2751537157) (lf 100065222246416) (lf 2751537157) (lf 2751537157)) (lf 7315267629) (lf 6375989319) (lf 1153054011731837136)) (node (node (lf 10537312403) (lf 1925155) (lf 10537312403) (lf 10537312403)) (lf 12148170899) (lf 122060220711062) (lf 1711436586065756268)) (node (node (lf 52231030431771) (lf 16644595832) (lf 52231030431771) (lf 52231030431771)) (lf 4094009373) (lf 9371954918370892693662) (lf 3424537)) (node (lf 8412490009117514285188) (lf 1876165) (lf 62129722662957) (lf 3359063)))) (node (node (node (node (lf 1204359) (lf 3457383) (lf 1204359) (lf 1204359)) (lf 6715398561535624495238) (lf 14027382981) (lf 62129856897103)) (node (node (lf 112711552868493) (lf 117658213859356) (lf 112711552868493) (lf 112711552868493)) (lf 3288719375) (lf 53331750395921) (lf 2056419)) (node (node (lf 118208171532435) (lf 15771959336) (lf 118208171532435) (lf 118208171532435)) (lf 11437260579116744491030) (lf 16980336797) (lf 141304358887615)) (node (node (lf 270365) (lf 138553498501216) (lf 270365) (lf 270365)) (lf 4228309039) (lf 107598678076771388835266596) (lf 3457321))) (node (node (node (lf 10000375941) (lf 3375481) (lf 10000375941) (lf 10000375941)) (lf 101716705222823) (lf 1794253) (lf 140203773452463)) (node (node (lf 97317584773257) (lf 13087522846) (lf 97317584773257) (lf 97317584773257)) (lf 3288719401) (lf 8855446076609906966672) (lf 8121147447)) (node (node (lf 1261025489326342152) (lf 138550545711156) (lf 1261025489326342152) (lf 1261025489326342152)) (lf 101717107974313) (lf 53332689936415) (lf 141303956250849)) (node (node (lf 319523) (lf 16108052592) (lf 319523) (lf 319523)) (lf 140200551833759) (lf 131407143297191) (lf 3359031))) (node (node (node (lf 10134560903) (lf 3383707) (lf 10134560903) (lf 10134560903)) (lf 1532077) (lf 1712333) (lf 13577312605488510992432)) (node (node (lf 12013723795) (lf 12215148598) (lf 12013723795) (lf 12013723795)) (lf 132503030800529) (lf 6376054855) (lf 8389615707)) (node (node (lf 10478020867438799962132) (lf 15033172035) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 16845889723) (lf 123710025097375) (lf 3547567)) (node (lf 88255274414894044026257412) (lf 581699) (lf 1925227) (lf 3293509))) (node (node (node (lf 11342520455) (lf 125353990062096) (lf 11342520455) (lf 11342520455)) (lf 7315234829) (lf 7449731087) (lf 1153054011731607728)) (node (node (lf 12147990677) (lf 16107462768) (lf 12147990677) (lf 12147990677)) (lf 6863008549520194945170) (lf 991319) (lf 1711436585663037500)) (node (node (lf 105014166282391) (lf 17047249022) (lf 105014166282391) (lf 105014166282391)) (lf 68723570810925) (lf 15101321425) (lf 3293467)) (node (lf 30239724216359) (lf 125907840311429) (lf 68726792429613) (lf 3318163)))) (node (node (node (node (lf 1597587) (lf 3285391) (lf 1597587) (lf 1597587)) (lf 1384489) (lf 13960265924) (lf 69826438291535)) (node (node (lf 9961593105863934074886) (lf 10469859356) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 7449468943) (lf 16174948559) (lf 1859763)) (node (node (lf 118209782210711) (lf 139649252048936) (lf 118209782210711) (lf 118209782210711)) (lf 11437512784544503480342) (lf 15101173917) (lf 1153061709118423230)) (node (node (lf 6509830173) (lf 15772450916) (lf 6509830173) (lf 6509830173)) (lf 8523341871) (lf 125909249589412) (lf 3244331))) (node (node (node (lf 13221666949) (lf 3473785) (lf 13221666949) (lf 13221666949)) (lf 97318121808009) (lf 1925327) (lf 8855513644349823500462)) (node (node (lf 7674638256168252850316) (lf 126454441230366) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 3288702993) (lf 1794259) (lf 7986798679)) (node (node (lf 10404369013426501156891) (lf 117659958689846) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 101717040857256) (lf 69825364418639) (lf 1157564758855909600)) (node (node (lf 1368227) (lf 16913358972) (lf 1368227) (lf 1368227)) (lf 1144019321196232862) (lf 130857387475110) (lf 3506487))) (node (node (node (lf 11208417415) (lf 3506559) (lf 11208417415) (lf 11208417415)) (lf 1925295) (lf 1941709) (lf 141303419363565)) (node (node (lf 1220629) (lf 14362001443) (lf 1220629) (lf 1220629)) (lf 1466419) (lf 52232641372183) (lf 17114833147)) (node (node (lf 12684861595) (lf 15435874371) (lf 12684861595) (lf 12684861595)) (lf 1548349) (lf 140202699612319) (lf 3293449)) (node (lf 99517145063557) (lf 1630403) (lf 1007723) (lf 3293511))) (node (node (node (lf 11342585993) (lf 131951059927056) (lf 11342585993) (lf 11342585993)) (lf 11879686285) (lf 14966972615) (lf 958563)) (node (node (lf 2080563219) (lf 16912769148) (lf 2080563219) (lf 2080563219)) (lf 11363716799950764785684) (lf 1827035) (lf 16980484285)) (node (node (lf 8191210140627843104910) (lf 14362173526) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 139100906021045) (lf 17248821409) (lf 3522845)) (node (lf 56627600613383) (lf 12027664488512300269574) (lf 132507057823917) (lf 3473761)))) (node (node (node (node (lf 2483101701) (lf 3441009) (lf 2483101701) (lf 2483101701)) (lf 57727649128485) (lf 13960265864) (lf 110621361574202983892762670)) (node (node (lf 113811198713999) (lf 138548935098396) (lf 113811198713999) (lf 113811198713999)) (lf 16040468655) (lf 15101206733) (lf 8121131109)) (node (node (lf 963870385950048390) (lf 117659824472116) (lf 963870385950048390) (lf 963870385950048390)) (lf 105015777091735) (lf 2072733) (lf 141304359002353)) (node (node (lf 88521357631633) (lf 139653278580836) (lf 88521357631633) (lf 88521357631633)) (lf 69823216672799) (lf 57731273252903) (lf 3522861))) (node (node (node (lf 1006706695) (lf 3375485) (lf 1006706695) (lf 1006706695)) (lf 828759099802173604) (lf 1679437) (lf 62129856946281)) (node (node (lf 1543675923) (lf 136350046027806) (lf 1543675923) (lf 1543675923)) (lf 7583703057) (lf 14698569875) (lf 1693419988264583272)) (node (node (lf 102815008792731) (lf 12214689846) (lf 102815008792731) (lf 102815008792731)) (lf 4094124083) (lf 105785658223678075989245982) (lf 3227907)) (node (node (lf 29140078370853) (lf 138554572243056) (lf 29140078370853) (lf 29140078370853)) (lf 1441185969645944864) (lf 57731273498665) (lf 3375425))) (node (node (node (lf 1122313) (lf 9663963152) (lf 1122313) (lf 1122313)) (lf 1417261) (lf 5436465223) (lf 141303419347153)) (node (node (lf 3557007381) (lf 15301640227) (lf 3557007381) (lf 3557007381)) (lf 3959873587) (lf 122609976533143) (lf 17114816699)) (node (node (lf 12684861581) (lf 1925315) (lf 12684861581) (lf 12684861581)) (lf 68723570860061) (lf 140202699514015) (lf 3457297)) (node (lf 125906229502117) (lf 1459208065340948484) (lf 2056427) (lf 3244363))) (node (node (node (lf 24740957921293) (lf 86871887822876) (lf 24740957921293) (lf 24740957921293)) (lf 15906218149) (lf 14966972559) (lf 974947)) (node (node (lf 5838725143) (lf 100066832859176) (lf 5838725143) (lf 5838725143)) (lf 101716973740197) (lf 14967070931) (lf 14093884496544902529086)) (node (node (lf 2214846493) (lf 138552827412566) (lf 2214846493) (lf 2214846493)) (lf 1135011022429913260) (lf 15504023779) (lf 3178789)) (node (lf 88859811084653856798556166) (lf 15503909063) (lf 139104127590605) (lf 3375461))))) (node (node (node (node (node (lf 1204357) (lf 3359079) (lf 1204357) (lf 1204357)) (lf 127004935774343) (lf 127007486173319) (lf 9298226494919463764140)) (node (node (lf 95117487743109) (lf 100066027552796) (lf 95117487743109) (lf 95117487743109)) (lf 1433647) (lf 53331750412305) (lf 811059)) (node (node (lf 47832447049751) (lf 125355600674856) (lf 47832447049751) (lf 47832447049751)) (lf 846776247694688404) (lf 15101288605) (lf 141304358985951)) (node (node (lf 2214846481) (lf 15772418144) (lf 2214846481) (lf 2214846481)) (lf 4228341815) (lf 107598678076773038304280644) (lf 3375401))) (node (node (node (lf 10000343173) (lf 3359091) (lf 10000343173) (lf 10000343173)) (lf 10920940892388331913224) (lf 12175328519692063703106) (lf 140203907735727)) (node (node (lf 82208726765350394861289480) (lf 98966650126366) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 16040583343) (lf 15101206673) (lf 8523817079)) (node (node (lf 188425) (lf 15772057652) (lf 188425) (lf 188425)) (lf 828762948696850582) (lf 69825498701911) (lf 141304224751857)) (node (node (lf 123156108116112) (lf 138553901154406) (lf 123156108116112) (lf 123156108116112)) (lf 140200551866527) (lf 108203214782563847118569510) (lf 3473717))) (node (node (node (lf 2617434119) (lf 3506557) (lf 2617434119) (lf 2617434119)) (lf 10994736881380318609442) (lf 5167947789) (lf 62129722695729)) (node (node (lf 12013707411) (lf 12080021539) (lf 12013707411) (lf 12013707411)) (lf 97318390276241) (lf 14094467220) (lf 17181909176)) (node (node (lf 981886983952621714) (lf 139650191573046) (lf 981886983952621714) (lf 981886983952621714)) (lf 16845873339) (lf 140202833862871) (lf 3416479)) (node (lf 55528894275589) (lf 175925887369248) (lf 62129454227497) (lf 3522881))) (node (node (node (lf 2751602697) (lf 13087408144) (lf 2751602697) (lf 2751602697)) (lf 4094009381) (lf 7449731143) (lf 1153054011731837104)) (node (node (lf 12147925139) (lf 1335403) (lf 12147925139) (lf 12147925139)) (lf 12550856883) (lf 999917328870719638) (lf 14020088513050675347516)) (node (node (lf 86441664369572614550798358) (lf 16912449603) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 8389107757) (lf 1843297) (lf 3490073)) (node (lf 8412526037914533249156) (lf 1613957) (lf 68727060930637) (lf 3211609)))) (node (node (node (node (lf 1335431) (lf 3539303) (lf 1335431) (lf 1335431)) (lf 8486322024707362447522) (lf 13356277897) (lf 62129856897071)) (node (node (lf 918828892453707908) (lf 123155772080156) (lf 918828892453707908) (lf 918828892453707908)) (lf 7449485359) (lf 62128917192721) (lf 2056403)) (node (node (lf 118209782145171) (lf 131952670539816) (lf 118209782145171) (lf 118209782145171)) (lf 11437512784544503578662) (lf 1843405) (lf 140204578824383)) (node (node (lf 6509830173) (lf 139653010145376) (lf 6509830173) (lf 6509830173)) (lf 4228309023) (lf 130307497435301) (lf 3522857))) (node (node (node (lf 11074117765) (lf 3408249) (lf 11074117765) (lf 11074117765)) (lf 97318121824393) (lf 1925325) (lf 131407143362735)) (node (node (lf 114910844690577) (lf 117658348077086) (lf 114910844690577) (lf 114910844690577)) (lf 3288719377) (lf 1728595) (lf 8523800679)) (node (node (lf 17044376608787) (lf 139650057355316) (lf 17044376608787) (lf 17044376608787)) (lf 136901614297269) (lf 69825498701855) (lf 1157564759124410608)) (node (node (lf 417827) (lf 16643981419) (lf 417827) (lf 417827)) (lf 140200551768223) (lf 130857387704518) (lf 3408183))) (node (node (node (lf 11208302727) (lf 3408255) (lf 11208302727) (lf 11208302727)) (lf 1925293) (lf 15906513101) (lf 13577312605488510795824)) (node (node (lf 14161207443) (lf 1597475) (lf 14161207443) (lf 14161207443)) (lf 797232803100295312) (lf 6376054807) (lf 8389615675)) (node (node (lf 10478020867438799912972) (lf 15033983072) (lf 10478020867438799912972) (lf 10478020867438799912972)) (lf 12550824091) (lf 140202833862815) (lf 3383707)) (node (lf 99517413531813) (lf 680003) (lf 893035) (lf 3342661))) (node (node (node (lf 92918464454789) (lf 126453501706256) (lf 92918464454789) (lf 92918464454789)) (lf 90673421238059478307602444) (lf 14027448519) (lf 1153054011597390000)) (node (node (lf 12147925125) (lf 16643981347) (lf 12147925125) (lf 12147925125)) (lf 1482805) (lf 991329) (lf 17249050875)) (node (node (lf 105014166282383) (lf 123159664394326) (lf 105014166282383) (lf 105014166282383)) (lf 68723570810909) (lf 17248821471) (lf 3391773)) (node (lf 56628003282983) (lf 15369543813) (lf 110016824881924623630434348) (lf 3342687)))) (node (node (node (node (lf 873787397950718084) (lf 3342703) (lf 873787397950718084) (lf 873787397950718084)) (lf 26940786663461) (lf 114362498449544) (lf 69826438291503)) (node (node (lf 87420906365063) (lf 15771861020) (lf 87420906365063) (lf 87420906365063)) (lf 11879702695) (lf 14027448465) (lf 1728691)) (node (node (lf 118209782145159) (lf 100067638165556) (lf 118209782145159) (lf 118209782145159)) (lf 101717107957927) (lf 16980385949) (lf 1153061708313116862)) (node (node (lf 270353) (lf 131956697071716) (lf 270353) (lf 270353)) (lf 8523341855) (lf 1062975421309026468) (lf 3260715))) (node (node (node (lf 13221798021) (lf 3539321) (lf 13221798021) (lf 13221798021)) (lf 101716168319113) (lf 1794243) (lf 9372026984762365821102)) (node (node (lf 7674638256168252850312) (lf 10604077086) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 7583703085) (lf 1728659) (lf 7986798647)) (node (node (lf 10404369013426366930962) (lf 123157516910646) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 136351858475176) (lf 69825364418591) (lf 1157563659344281824)) (node (node (lf 1466531) (lf 17046683755) (lf 1466531) (lf 1466531)) (lf 4228358193) (lf 1071983720075411622) (lf 3522871))) (node (node (node (lf 13355901063) (lf 3539327) (lf 13355901063) (lf 13355901063)) (lf 1532067) (lf 1679501) (lf 132507192107217)) (node (node (lf 1946329107) (lf 14362632278) (lf 1946329107) (lf 1946329107)) (lf 3691421747) (lf 103367511432038389123694614) (lf 16980599003)) (node (node (lf 103914654638229) (lf 15436636262) (lf 103914654638229) (lf 103914654638229)) (lf 4094124085) (lf 140202699579599) (lf 3178765)) (node (lf 125906229469349) (lf 1728707) (lf 1941739) (lf 3342663))) (node (node (node (lf 756683911430455428) (lf 136349106503696) (lf 756683911430455428) (lf 756683911430455428)) (lf 15906250925) (lf 16040714439) (lf 958547)) (node (node (lf 3691175955) (lf 17046683683) (lf 3691175955) (lf 3691175955)) (lf 11363716796102272647188) (lf 1794259) (lf 1153060609606910140)) (node (node (lf 8191210140627843072142) (lf 15772336214) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 103915996946589) (lf 1153045214564843680) (lf 3359007)) (node (lf 56628540203047) (lf 14430101703) (lf 139104396091597) (lf 3490145)))) (node (node (node (node (lf 4630618117) (lf 3457393) (lf 4630618117) (lf 4630618117)) (lf 10920688686960707141640) (lf 13960249480) (lf 140203907735783)) (node (node (lf 927837190414786694) (lf 139648446742556) (lf 927837190414786694) (lf 927837190414786694)) (lf 12819226791) (lf 16174948557) (lf 8121131061)) (node (node (lf 2214780949) (lf 123157382692916) (lf 2214780949) (lf 2214780949)) (lf 101717107859607) (lf 16980222109) (lf 141304359002337)) (node (node (lf 123705863954589) (lf 15435915366) (lf 123705863954589) (lf 123705863954589)) (lf 69823216607263) (lf 56631493189671) (lf 3178801))) (node (node (node (lf 1543577607) (lf 3391869) (lf 1543577607) (lf 1543577607)) (lf 792726454291169416) (lf 5436448837) (lf 62129856946257)) (node (node (lf 3422773267) (lf 138549069316126) (lf 3422773267) (lf 3422773267)) (lf 91882494582086001678942224) (lf 1728709) (lf 2097401)) (node (node (lf 120407194837147) (lf 15772074038) (lf 120407194837147) (lf 120407194837147)) (lf 4228341787) (lf 123710025195735) (lf 3252619)) (node (node (lf 55528357437477) (lf 139654083887216) (lf 55528357437477) (lf 55528357437477)) (lf 175926021685296) (lf 66528037642343) (lf 3408193))) (node (node (node (lf 1140924423) (lf 10939924496) (lf 1140924423) (lf 1140924423)) (lf 3288703013) (lf 6376005711) (lf 141303419347121)) (node (node (lf 3556941829) (lf 15302156388) (lf 3556941829) (lf 3556941829)) (lf 3691405331) (lf 122060220809414) (lf 16846119099)) (node (node (lf 6936696433977169445004) (lf 16107044931) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 4094074925) (lf 9371954918371161194702) (lf 3490067)) (node (lf 125905692565637) (lf 1679557) (lf 1941613) (lf 3293515))) (node (node (node (lf 42333143965709) (lf 10469269532) (lf 42333143965709) (lf 42333143965709)) (lf 12684992653) (lf 16040714383) (lf 974899)) (node (node (lf 3691175943) (lf 11274838056) (lf 3691175943) (lf 3691175943)) (lf 101716973625493) (lf 16846151899) (lf 14093884496544902398014)) (node (node (lf 18144022470673) (lf 139652339056726) (lf 18144022470673) (lf 18144022470673)) (lf 1135011022429913244) (lf 8634112179769926238370) (lf 3227941)) (node (lf 100617059377319) (lf 14430036103) (lf 139104127590573) (lf 3391845))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6044e3c38f0781 0x272e28e889a9393 0x3a40ed83770611 0x273e1708324939b) (w 0x274607481d50611 0xe744e9c6cb0dfd 0x21043ff49d58d66 0x137a4ebc81b0fff)) (q (w 0x21343d649d98aae 0x277629789d493b7 0x1fcc4efc841107d 0xaa6154809e93c3) (w 0x1c424f1c60b0df9 0x1a1418849e58d1e 0x150c21d49e78dfe 0xb5c18849e98a9a))) (q (q (w 0x27b6426884a93d7 0x1ba437f89ef907a 0x27c636586b10a6e 0x27ce18382370605) (w 0x27d609d80e302bd 0x27de2a283f709c9 0x3bc4fcc3e7098d 0x27f64ef881a93f7)) (q (w 0xbd24ffc64b0dca 0x19dc1b08a0181ba 0xccc3624a038d12 0x281e2bd85a0940b) (w 0x20b23b7c8410edd 0x1dc2504c84b109a 0x1efa505c7a51066 0x20ec3ed4a0d9082)))) (q (q (q (w 0x212c42687f0941f 0x1d3c413868a9423 0x284e38d86c6904f 0x1afa50ac3af04b5) (w 0x26344c58a178e36 0x20cc3d24a19931e 0x28764ed87a09437 0xbe250fc61f0e25)) (q (w 0x16ca505c14f1416 0xff42d94a21840a 0x1fde3fc87f69447 0x138a512ca0d0f45) (w 0x1b5437b4a2787fa 0x28ae1ff84e49453 0x265412d4a2d8ab6 0x28be0d981cf03ae))) (q (q (w 0x1b1a518c3910dfd 0x21343de4a338666 0x28de2dd8980946b 0x1ef251cc84d1079) (w 0xf141878a3b93b6 0x28fe16b82f6947b 0x1a1416c86fb0741 0xbec33c82f09483)) (q (w 0xbee426881885e3 0x29163288a43900e 0x194a3a5c74b0ee5 0x1fb43ef477393ae) (w 0x291e12384270f32 0xc0a524c203064d 0x29360738a4b85ca 0x5a527c0e7002d))))) (q (q (q (q (w 0x73c1844a5187fe 0x91c3a2879a94a7 0x1e8c420882e8f37 0x295e343858a94ab) (w 0x275252cc6b11385 0x10ea508c56b1422 0x107252dc50b0a36 0x96a52ec41b0896)) (q (w 0x21043d14a5f84e2 0x23c44b2801694c3 0x298e1ff84e292cb 0x96a532c37b0605) (w 0x28d44254a67874a 0xf1a535c3c514d3 0xf545284a6d944a 0x29be34b84e294a3))) (q (q (w 0x1f04538c8331061 0xf1453ac6bd14e7 0x29e6426880694ef 0x1b4437f4a7b8ffa) (w 0x1e663cc824694fb 0x1bf417dc2fb1095 0x1d3c40385a09097 0x1abc53489e28e9f)) (q (w 0xc443a387ae94ff 0x1a7c51f82d70f46 0x22b400b4a3f8d5a 0xb8453248ad9146) (w 0x2a0651d83c094cb 0xbd4541ca1b1085 0x1a8c06e836f0dd2 0x2a1e4198842950b)))) (q (q (q (w 0xbc4544ca830dd1 0x293e0778a4e9517 0x70415d8a6d05e1 0x25e42f086ec94db) (w 0x25fc38d872112fa 0x1efc42183c10722 0x1e8c3d287470e92 0x81449a82d705ea)) (q (w 0x1b2c3744a8d8d4a 0x1c9c4bf897d151f 0x29b44bc4a918e42 0x1e943a488431522) (w 0x2a3448181c105e2 0x115421d47498d4a 0x78c01984c7096a 0x16442ca822904fa))) (q (q (w 0xd843a4897107ca 0x25dc0da891d01ba 0x1d260c786bf0d8a 0xe0420f8029060d) (w 0x5c1ef8519089a 0x1a5c25a84b70876 0x2a3627c86988f4b 0xf7c00b843b05ca)) (q (w 0x293c3d284c707ce 0x83412482530f4b 0x5243a48333065e 0x1d263628977036a) (w 0x25dc3a48a5b1119 0x1641ea83f907fa 0x289417a47498b56 0x25e4390897e949f)))))) (q (q (q (q (q (w 0xf1c1e082bb0722 0x64e0c9856a9523 0x1b82549c05d083d 0x95412984ff0e0e) (w 0x272451d830c952b 0x20f43744a97871e 0xc3c3d6884d1533 0x2a6e36583910d66)) (q (w 0xc3a54ec391061d 0x2a7e35983911502 0xf04506ca0d107d 0x1e8c42087889543) (w 0xaec2e382f30442 0x20cc3e04aa38382 0x1bbc34c4aa58f16 0xd8c3518a9a8ddf))) (q (q (w 0x2a9e1f285949537 0x1e92554c6df0d31 0x834124825314b6 0x1d2627587488f4b) (w 0x6d4199832f0f49 0xe5c1e247a58d8a 0x1c42556c1891557 0x20cc3d84aaf8daa)) (q (w 0x1bfc18787b190a2 0x1e54415873c9563 0x9f43024ab38006 0x96a55ac5910b2a) (w 0x20cc3c54ab786f2 0xdd61ba8ab68f17 0x2ade3a3883f0dd1 0xfbc55a4ab986d2)))) (q (q (q (w 0x2af616b82f29577 0x162255fc83f0dcd 0xb841824ac18d02 0x1acc1c88a3c9587) (w 0x2b163598a9c947b 0xf122fec5fd0b21 0x1a1c1874ac78722 0x2b2e16b830e9593)) (q (w 0xd2c1d94acd8d66 0x1d0a1d9c17702e2 0xb9406947438e8a 0xe8c13c825a8e8b) (w 0xb844e783050606 0x2b46038841e959f 0x1bfa525c0e31495 0x7041104ad38d92))) (q (q (w 0x299256bc5c715ab 0x1b2c3724a6581d2 0x2b361c88acc95b3 0x1a6256dc3911561) (w 0x2a843744add8dae 0x2b8651283c095bf 0x17ec21d4ae385ea 0xf54336866708de)) (q (w 0x19b413b86648bf7 0x2b96332860704ef 0x2b9e14b822d0419 0x1b9a574c6dd04b5) (w 0x1a8c1e38aeb941a 0xaec1124aed86c6 0x2bc62f486e695df 0x1d1c55f4af386c6))))) (q (q (q (q (w 0x2bd632086e6957f 0x2bb23b4c74d0ed1 0xa57bc2bb0bc2 0x5ca39ec73f0e7a) (w 0x1e6c40b473f827a 0x2bee1b3835b15f3 0x1b9257ec5df0cd1 0xb841804aff888a)) (q (w 0x1e3e3a6878e9603 0xc3c3dbc74d0f6d 0x2c16100825a9607 0x91a3a6c74d0f55) (w 0xcbc56147ab9566 0x1e563ca82469567 0x161a561c3850e31 0x1f742134b078d02))) (q (q (w 0xddc1b9825a8fbb 0x2c2650686ec86e7 0x1fd440fc821103d 0x2c2e29187188feb) (w 0x2c364cd871b1339 0x2c3e38d87211379 0x2c3c4e28727137d 0x2b5e15d8ad69623)) (q (w 0xc0a589c7ff0f11 0x9e41814b158066 0x34606882ec962f 0x273a58cc32f1601) (w 0x17fc2c94b1b865e 0x1acc07d83148bff 0x2c7e34286fe963b 0x1ce40014a9d953a)))) (q (q (q (w 0xe7458e47398e76 0x2c763df83c68e77 0x2ba2590c8210f19 0x1b245854ae98bba) (w 0x1b6c2aa87189617 0x2c9609f843a9647 0x1c4a3b2c8330ec9 0x6d45734b278daa)) (q (w 0xc5433f830c95cf 0xc5651a87e4861b 0x1641ea83f90f49 0xfbc2ca47a58b56) (w 0xe4433c8ade8fcb 0x1b9a51ac6cb153e 0x2bb2594c6a306c6 0xf5452d4b2b8576))) (q (q (w 0x2cbe34286e8965b 0x1e8c41f8b3185ea 0xaac57e47478e8e 0x20fe16580b48f47) (w 0x2bf625b82e90d31 0x2cce072813b01a5 0x2cc259ac3a70e31 0x2cc635188470f52)) (q (w 0x1e1a56dc6b315b5 0x2ce63d68b37909a 0xbca59dc0c502e1 0xe5c37f4ae195c2) (w 0x2cfe2f086e4967b 0x1a625a0c4b309c1 0x1faa1a8c351069e 0x1c623f5c427141e))))))) (q (q (q (q (q (q (w 0x94c36e820d074a 0x1b7459a4a0f836a 0x2d0e15c83c6966b 0x1e3437388211089) (w 0x1a8c5518ad70d0a 0xe023c6c5e106c6 0x9341c14aa384f2 0xbec326437f86fe)) (q (w 0x287417a43838df6 0xf1451d830c943b 0x2d1619786c095af 0x5dc0b984791649) (w 0x78a4f4c3d513d2 0x16442ca80290c02 0x2c9624e83e1083e 0x2c945a3c3e51569))) (q (q (w 0x7ac48a878d133a 0x26fc4dc85ab036a 0x1ca44e282ef0e5a 0x2c9635f8749131e) (w 0xbd406e8a5b113d 0xc4c3d6884d0f42 0xfe44bf86b90206 0x26e41ea81eb07fa)) (q (w 0x1ca44e283630d46 0xb5c35f8749131e 0x1eb65928205128e 0x296e2ca84530b25) (w 0x1eb449789b90f49 0x2c963c782208f5b 0x16425a4c363078d 0x10ec3008b4b87c2)))) (q (q (q (w 0x283c38c825b0db6 0x16ac02c83d5036a 0x1eb439189870b5a 0xfe410a87490d7e) (w 0xa420f46018412 0x374596888e941f 0x5a596c749130e 0x164457e844f141e)) (q (w 0x13f421d83e10b2a 0x260430087070d32 0xc5c18d891f0f1a 0x6d40f586c5065e) (w 0x26242d5805907aa 0x1c6c4c689870e42 0x1d2435f87ad0e46 0xcd4362431787f2))) (q (q (w 0x85418b82ef0637 0x13f625984c6862f 0x16ae1b4818d078d 0x261c18b87a5123d) (w 0x1afc3d687230e92 0x2cb450e8312862f 0x7ac351836305ae 0x81449b871b131a)) (q (w 0x1c8c3a48317120a 0x247a300c6bf0f5a 0x1ae40818601140a 0xc5c4828205126e) (w 0x1afc3d687230e92 0x1eb4391896f07f2 0xc5e1fe87490d7e 0x2cf2300c67d0b0d))))) (q (q (q (q (w 0x1a1c2c4467d8a6e 0x199a3d2c2f70f1b 0x1932333c66d089e 0x26405b47ad9096) (w 0x283e30586fa9097 0x2cb60988133148d 0xed25a6c83310a1 0x16ca5a7c249049a)) (q (w 0x18b412d4b518afa 0x2d56543880096a7 0x2c625abc54509bd 0x137a58ac2e1162a) (w 0x138a5acc4b90a7e 0x2d760878b5b8976 0x1c525afc10f12c9 0x28e44034b618a9e))) (q (q (w 0x15ec2f085a30dce 0x7941804a398d42 0x18da5b1c24d05c6 0x185c5234b6588ee) (w 0x290c2d04b678c2a 0x15f42d84a438c9a 0x1934419881c96d3 0x28e25b5c5a31016)) (q (w 0x275251cc6cb0c16 0x275c3264b6d8a6e 0x2dc634085a096df 0x532400c8331001) (w 0x2d344054b738266 0x2036410880c969b 0x5940a64b758b4a 0x201e59b880696ef)))) (q (q (q (w 0x4bc04880930f55 0x5fc0b381690262 0x24e2f086e68123 0x1b1a0bfc8211005) (w 0xd0c55148038e5a 0xc8a551c3050606 0x2a1c4184b378412 0xd4e09e83529063)) (q (w 0x2a1e01380290611 0x16ca52fc29914bd 0x27f43294b7980a2 0x1a541804b7b8dca) (w 0x1d0e3a1800296fb 0x2dfe2e585c9132d 0x5da5c0c4a7016d 0x1ac433e4b838132))) (q (q (w 0x2e1e1a183b4970b 0x299a4f8c39713e1 0x94c1c04a678756 0x2e2e0f083049713) (w 0xc9a5c6c2a30645 0xa7e17089cf053e 0x2e1a5c7c57b0b45 0x10725c3c9cf053e)) (q (w 0x2c5c1824b918802 0x2e4e2a384e0962f 0x1c625cac60b0c99 0x2e661c28b978c12) (w 0x2e6e15d82b910e9 0x16923e3c7c90f8d 0x2b3c5c34b9d8af6 0x2e1e1708303053e)))))) (q (q (q (q (q (w 0x7925cfc09b0901 0x2e8618284c707ca 0x10725d1ca7b0b15 0x14c0584ba5894a) (w 0x1b2434c4ba7809e 0x2eae02a83229753 0x2d2a405c8331015 0x184459648338be6)) (q (w 0x2eb62be85ae9697 0x2ebe2f08b090785 0x29623bdc7c90ef5 0x10045d24a598d56) (w 0x19f6365867c9763 0x2ece4a28369110d 0x1c5c38a862715d1 0x269c1b48892976b))) (q (q (w 0x2ee63e383c4976f 0x2eee33e839714d5 0x187c59a8a151769 0xbc13d81e4942b) (w 0xaa623f82a8805f 0x83a017c1b3005d 0x6dc176420f836a 0x1b862ee86e085db)) (q (w 0x18c231cc5d90c71 0xf5420546318bb2 0x18d62ec86348817 0x15fa319c5d90c65) (w 0x6d4106457f87b2 0x84e0da8212841b 0x18da108c1b50421 0x175c30146378bb2)))) (q (q (q (w 0x18162eb86048c07 0x792303c5d70c0d 0x6cc0f141e58366 0x79e0d981e683c7) (w 0x3420f4c1b303d1 0x6cc52f40d1869e 0x297e2ec8b64869f 0x7ea2f7c5cf0bdd)) (q (w 0x6b40fe41fb835a 0xfd61e683f483fb 0x186a0e4c1ab0391 0xf2c1ee461b8ba2) (w 0x18762e8861c87bb 0x72a30cc5d10c31 0x6ac0e641cb8356 0x28b60898a2c839b))) (q (q (w 0x278a58ac32f1629 0x1acc5184b658d5e 0x2ef619886c49463 0x17ea33ec6b10cf9) (w 0x67c4f445fb849e 0x27a612b8b62833f 0x2ac251cc5b91471 0x1a845d74ab18d66)) (q (w 0x2ebe3588bba96c7 0x2b3a5b3c5d116cd 0xb5c5204acf853e 0xe3a080029483) (w 0x91a060c75f0181 0x1e4c12347418f22 0x91e3cb82468ebf 0x109a137c79d04dd))))) (q (q (q (q (w 0x1f6c21347918fb2 0x1e5e3ef84268f27 0x1a2a213c7e1084d 0x21343bb468b9052) (w 0x1a2e420868a8eef 0x1d9a3aec8210eb9 0x1fe43bc47678ff2 0x3063fc80c08ef3)) (q (w 0x9ba3bac7c90ee9 0x20e43a0426f8f92 0x1e4641c87908e83 0x1e4a3afc83b0ebd) (w 0x20ac3a947939076 0x1dfe415877e8ea7 0x1f4a3c1c82b0f05 0x2054123479d9056))) (q (q (w 0x1d563f68754848f 0x1d6a3acc7ed0eb1 0x1fb43b6475b8fda 0x1f263f687cc8edb) (w 0x1f8a3e6c7ed0fa9 0x1fb43f447d38fda 0xe3f680028fab 0x5a3cbc7ed0f2d)) (q (w 0x10c400b47d992ba 0xf5e1eb80168863 0x5a1e9c3d3002d 0x256c00b47db919e) (w 0xf261e480168fbf 0x5a1eac3d5002d 0x10ac00b43d987b2 0x10de21b80168857)))) (q (q (q (w 0x5a3f0c901002d 0x25a400b47e392a6 0x1fb64b680168fd3 0x5a3fcc961002d) (w 0x24cc00b48159296 0x20a64ab80169043 0x5a415c94f002d 0x219c00b48399236)) (q (w 0x5e44580169077 0x10ea00ac0150875 0x2c21d484191a6 0x46008843a8017) (w 0x1f6221dc8e91081 0x6e42bf47d991d2 0x3460db80d08aff 0x1f7a3edc1a90fb5))) (q (q (w 0x23441e447df91ce 0xf660dc83d88793 0x1f8a3f0c8c50fc1 0x23d43f447e391be) (w 0x1fb647c87ec8fd3 0x20523fcc8ed0ff1 0x2334410481591ae 0x20a647188289043)) (q (w 0x20e2415c8db1055 0x217c41d48399192 0x5e44080169077 0x2902420c6af1471) (w 0x7043d2484d8cfe 0x1bb42ef85968f4b 0xf1a42fc4c70d26 0x295c179486794ea)))))))) (q (q (q (q (q (q (q (w 0xe5c53b488b8382 0xd841b1889c919f 0xb6c16c87aa91a7 0x12941f2841e91c7) (w 0x29843ff888a9203 0x544b2488b8d4a 0x246e4d8800b0022 0x1efc499c7ff0b11)) (q (w 0x178457b83c70d02 0x252e2e386a50382 0x1d34400878d05e5 0x178437388491086) (w 0x1e3635181c10b8e 0x41e1c781070621 0xc42049c6a10125 0xe04181494f8f6e))) (q (q (w 0x1a4634886dd162e 0xb5c35e8a5505e9 0x255e172830492a7 0x131a4adca670649) (w 0x29cc1e0495d87b6 0x25a61b0886692c3 0xe5c4b0c9610d79 0x24a4305892292db)) (q (w 0xe5c1c789469473 0x295653a89c89483 0x248252bc1d50609 0x2212539c9290b8a) (w 0x266a53ac36306d2 0x161a53bc69b0d3a 0x8142d84af787b6 0x1e9c0bf85889777)))) (q (q (q (w 0x171c3c682f30d02 0x2efe2f081c10d4a 0x66415d83631295 0x1e343428bbe9297) (w 0x2efe3698a308f1b 0xb8c5e0c0330601 0x2c241e349e993d2 0xaec2f086a11613)) (q (w 0x162434086e49787 0x2f1635087ff13be 0x1eaa5e3c1991785 0x1c525e4c1ef03ea) (w 0x7ac1104bcb8daa 0xb8c4f48302979b 0x2f3e07b873c93d3 0x15ec30581f30b45))) (q (q (w 0x29f62928a7c97a3 0x2f4e242848b084d 0x138a5eac5e30c95 0x7cc5c74bd78d1e) (w 0xb8e171835297b3 0x19321a9c2bb078d 0x8825edc5cf0ba2 0x34a5eec1ad0356)) (q (w 0xb945efc4bb021a 0x1d0a5f0c0e30276 0x109a5f1c06500c2 0x194c32885e30c22) (w 0xb7407b831097cb 0x7c40f6879b0e86 0x89c11281c3037e 0x3dc16f831097cf))))) (q (q (q (q (w 0x2fa45f18be697d3 0x2f9e590883497c7 0x2fae2e585c71331 0x11ec5f6c5511235) (w 0x89a5f7cb271796 0x1ee25f8c1bb00ba 0x2f921b8c371048e 0x1ee65f18a7d17a6)) (q (w 0x16925f2c11509c1 0x2fd62bd8bf383e6 0x2fde1ce852f0e05 0x2fe607380ef0791) (w 0x272a5fdc3fb082d 0x1e3c5f14bfd831e 0x3cc4f34be38f6e 0x1acc26f84e30a46))) (q (q (w 0x2f463598bd097ff 0x2fba600c4511235 0x27625f7ca2908aa 0x142448d49d987ee) (w 0x2764602c5191807 0x154c48d4c078966 0x4542708c098ab2 0x2aae3e38aaa9817)) (q (w 0x302e25985191815 0x270a06bc0d70005 0x137a606cc070722 0x246c607c3f70ab2) (w 0x30345f18bd309e6 0x258c4d788ef17d6 0x1acc25985191332 0x2f4a606cc071386)))) (q (q (q (w 0xe740b38be30266 0x1dec60688bd01f6 0x258c4d788ef17d6 0x1acc28e889b1332) (w 0x2f8e2b48c071386 0x1b4c3cd81bf0b11 0x184c5e986730d02 0x2fdc53e86ff0c7e)) (q (w 0x137c60488bd073a 0x215c5e889a507fa 0x15a45f18805101e 0x258c4d788ef17d6) (w 0x1acc25985191332 0x300a31fcc071386 0x146460484df07ee 0x29145e84be38966))) (q (q (w 0x178c5a54a458c16 0x207c32986510bca 0x2ffc0b381ed10a6 0x3cc3db877b0e76) (w 0xe7426f852309c6 0x300e3fd856a9697 0x137c45e85231696 0x29144d283fd17c6)) (q (w 0x26bc4778beb0c7e 0x226c5fe899912c6 0x301c4e184b30a3a 0x182c35785a08c7f) (w 0xfc41fe89a50af6 0x45c4fd8964948b 0x203c5228b5d09c6 0x302c45e83971772)))))) (q (q (q (q (q (w 0x301c4e1863f1286 0x12cc5fe899917d6 0xc3a31fc4ef12f6 0x3cc2704a458d0a) (w 0x2c00887ec9697 0x1c405c4bb99372 0x182c2d04be3810a 0xe6c37f4bfd8af6)) (q (w 0x6c42c488dc981b 0x3fc5e74c118356 0x2f3e1fe889281ff 0x6b40d78b4b0625) (w 0xb9434c4b4b8966 0x268408c86d50afe 0x13841fe83ff1352 0x1fb2609c4b309be))) (q (q (w 0x3ec1884c15822e 0x28ae0898a2a982f 0x1edc60cc9ed13cd 0x18fa60dc7fb0fe2) (w 0x17842c3463f8576 0xf444a88967183b 0x1b2c0494c1f8796 0x308e2ea86e49843)) (q (w 0x1ba2612c11314c5 0xd761ae8c278d9e 0x15ec073895d0b0d 0xff41ff89a512ca) (w 0x4b24aec4b313f6 0x131c20b80d500ba 0x1544079891b07be 0x270c4ec84df09c6)))) (q (q (q (w 0x142c28d891a9853 0x226a615c4b313b2 0x1b2c4e18c2b06d2 0x17844bd86ed0dca) (w 0x44c4b24c2b8d42 0x45c5af4c2d821a 0x22f44ee894316bf 0x120c61484e3185a)) (q (w 0x200440f895d0ca6 0x210c422876913da 0x27ec6158849107a 0x25ec5f584b30332) (w 0x27044cc86a10bc2 0x18fe15d863f09de 0x2576145828f0df9 0xc2418382e1066d))) (q (q (w 0x30ae08a84e29853 0x17ba617c3fd09bd 0x147444f45ef84ca 0x30ce38e8aae9863) (w 0x16225e5c3ad1795 0x1a1c2d24c358ba6 0x45c08787e8986f 0xa2c144830c9873)) (q (w 0x308e2e78c229877 0x30f60d681ab0445 0x309a61fc2610dd9 0x2c1c3724c2786b6) (w 0x310e2f5843f1883 0x2e3a622c0490b49 0x20d2147c28f0512 0x11c6224c4782fe))))) (q (q (q (q (w 0x31262ad88be988b 0x17ba625c43f07b9 0x31244e245ef8882 0x313630f866c9893) (w 0x1242627c57b0b0d 0x202211c4250846 0x174437d44438886 0xa340b44c518baa)) (q (w 0xff42d7428d8516 0x2e7262ac61f18a7 0x173c61a4b9d8d52 0x17b413086e6986b) (w 0x31661c583c098af 0xf4a62dcb070dcd 0xe241e04c5d806e 0x2b0462b4c5f86b6))) (q (q (w 0x443f14c578bda 0x30fa630c00b002a 0x1941134c3f84ca 0x1aa45c74c638386) (w 0x2f9e5f3822698cb 0xcaa62ec1b318b9 0x148c2724c67822a 0x14ac37f4c6987e2)) (q (w 0x31b61c983c498d7 0x1482637c6d30df9 0x28a2638c4c708a2 0x29a2fcc3790bf2) (w 0x5445640838106 0x27a412d40a78022 0x26c24d80b498e7 0x31de00a83d498eb)))) (q (q (q (w 0xdd263cc8170c31 0xd6c62c4c7b8c4e 0xab4159879898b3 0x188c10485b098fb) (w 0x2c008881498ff 0x1862640c977002a 0x320e37f87010d5e 0x31621d0c7bb0741)) (q (w 0x892642cc27141a 0xe34552c3c5154a 0x12a443b4c8783da 0x322615582b90cde) (w 0x2e82645cb5f09c1 0x27ec17280e7162e 0x32361ff84de9743 0x322c19b8ba112ca))) (q (q (w 0x12cc4fd88f10a46 0xffc08b84e2991f 0x14041fb8c009923 0x39c0698b5d098e) (w 0x322c6488965021e 0x300625989fb05c2 0x246c24f83df082d 0x137c2718551009a)) (q (w 0x322e1ff84b313b2 0xf1437285df1911 0x215c42787c713be 0x1cc436583911462) (w 0x2e844b28c8b1386 0x323c6008943066e 0x1b8c35084b313f6 0x266447882150ace))))))) (q (q (q (q (q (q (w 0x13bc31f89bb12f6 0x324e3e383c09913 0x299c5938c7b17dd 0x26c4478871d0bf2) (w 0x1b4c6414b279382 0x1e4c52388130716 0x31ce1ba8c7297df 0x246c2fb844d0cd5)) (q (w 0x1c4c2a885570532 0x17e46398627155e 0x26c447886d50e3a 0x17e659383371382) (w 0x1c06381867b0e01 0x22f2381c3c514d2 0x2d343804aaf822a 0x30b460484e4964f))) (q (q (w 0x31ce035841c985b 0xae443b8c7b8952 0x30664ed8c189907 0x3ec64183c50f7a) (w 0x25941ff8c2d117a 0xcdc35983911742 0x30044fd85191286 0x17e44e184b3191e)) (q (w 0x23c410a8c891382 0x18fc27789bb12f6 0x18fe35b8bd88bf3 0x1bfa5d0c8070449) (w 0x2d542c34c0193da 0x2f6423385a49907 0x7cc35b857b0b7a 0x32262598c2e97b3)))) (q (q (q (w 0x323e07983f109c9 0x246a64ac3fd0839 0x277264bc495093e 0x158a64cc73b0f62) (w 0x16d43108c9b89ea 0x1be42b38c9903d6 0x17e60cc85f8993b 0x2ca4f4c34713d1)) (q (w 0x26c24d8521033a 0x2a845474c9f8866 0x1cea650c3911543 0x1f1c3db83c50432) (w 0x22fc29789c48e77 0x1c4434685ae9947 0x329e3db880e994b 0xf0256fc36915bd))) (q (q (w 0xab46434aeb95d6 0x14ac29287dc990f 0x18841fc85b48a4b 0x30f4589858a8fbb) (w 0x2ee2654c1ab0362 0x1bf25dcc9b9002a 0x27b454e4cab8d66 0x1afa54ec6b313b6)) (q (w 0x1b2c56f4cad8e42 0x274a658c6a1195f 0x2e842d24cb393da 0x16f42bd86b703e6) (w 0x32d63b3812c9743 0x1d940964cb78f6a 0x6dc0d983009973 0x32f61f884e69977))))) (q (q (q (q (w 0x32fe07680ef002d 0x3b465f811310f9 0xfdc1ff8c769983 0xc1c13e860698ef) (w 0x5660ac80ad0cd2 0x277c1e287a30dc9 0x11ec42b884f0f8e 0x137c29185631462)) (q (w 0x131c228850b18ee 0x22e425989fb01da 0xe44365887d1146 0x12a445f86a11182) (w 0x22cc2b387270e42 0x114428580a69987 0x27ec07689d9098e 0x29e43e88b90966))) (q (q (w 0x2ffa5f9c6b717e5 0x2f4445a83fd0966 0x1ef44ed8a7913da 0x33164608391078a) (w 0x22ec2e382bb014e 0x2b7a661c8b31986 0x1a84663c6cb0722 0x1c8445f88c11993)) (q (w 0xda45e34ccb8e4e 0x22fc38d8cc4999b 0x22ec2e382bb199a 0x216c4548cc31996) (w 0x57a661c32f1166 0x2d2662c307005e 0x33141b9815d058a 0x56617280cb02b2)))) (q (q (q (w 0x11ec23e806b0fda 0x31dc26f84e3083a 0x131c228850b1772 0x227c25989fb01da) (w 0x21ec25489b911f2 0x17e43908727042a 0x1ac0ac88209997 0x10742b1847b08fa)) (q (w 0x146c63b84df09c6 0x24fc46680ed0a16 0x12a425989fb110e 0x12443e98798999f) (w 0xb742f585ed08c6 0x5a461186e50ad6 0x1dec4ef87f70622 0x215c42788550f6e))) (q (q (w 0x32644ea81ad03da 0x3ec29786a10d96 0x1fa2231c6b3073a 0x11ec23e806b02b2) (w 0x137c271841d0ac6 0x118c47a89b518ee 0x3b426383df0a16 0x27ec31d82150ace)) (q (w 0x32220acc4a90966 0x7cc4498bcf193a 0x264223ec89d1932 0x31dc0f984df193a) (w 0x266c1ef850b1932 0x56426388df132a 0x159c667847d01da 0x56625989fb042a)))))) (q (q (q (q (q (w 0x21b4432846310f1 0x1c84665863b02b2 0x17e4661832f0e4e 0x5400883d282b3) (w 0x3b4285851b098e 0x221c49f88cd08fb 0x443fc44918966 0x310242ac9ad002a)) (q (w 0xf143df87ff13be 0x21542e382bb0bc2 0x131c1ed83df0a16 0x1a8425989fb01da) (w 0x121457c861c9847 0x194c32681f303da 0x1f0c4ed881f061a 0xd6c1b383c50f7a))) (q (q (w 0x2f1c2e382bb0bc2 0x308c44a887f1132 0x11f257cc0fb071e 0x27ec47a889d136a) (w 0x142c630447d8966 0x224407684c707be 0x124423e8af9132a 0x12cc4fd871b13b2)) (q (w 0x2be4618873295f3 0x2f3c5ff4af98ace 0x1ef430589db13da 0xe3c15d83c50e06) (w 0x1ccc28e88871132 0x12cc57c86f90a5e 0x2bec30e4af98ace 0x7cc0f68bc3090a)))) (q (q (q (w 0x30445ed86530c9a 0x276c3ff881f061a 0xf143de87bf0f86 0x1a842e382bb0bc2) (w 0xcbc0ac8af895f7 0xc420acc5f91986 0x2ffe3de8bc793b6 0x2b7c1e086850cf6)) (q (w 0x3ec611c3690d42 0x251c4ce8b11071e 0x32c2620c7210c76 0x327649c89451482) (w 0x1cec0b3814b0259 0x52e1ce80fb0ef6 0x1a045f7843f0b0d 0x215c5fb8a3108c2))) (q (q (w 0x108c2f7814b100a 0x31f43cd87d31022 0x118c359852f06b2 0x3062211c2b3055a) (w 0x16f421145ef8d66 0x205c23086190847 0x23cc4b3879b0ad6 0xd643f884631366)) (q (w 0x2fdc1e282ad06ca 0x215c51886730d66 0x1d843de89c90296 0x14bc07d839d0bde) (w 0x1cec1b4899a8e77 0x14bc2f787bd1392 0x310464e839d01f6 0x1cee31d87270e42))))) (q (q (q (q (w 0x24e44a28ccd1281 0x265c6118b0e8fa7 0x322438585b49023 0x33344c84b0f87fa) (w 0x7ac0f98b0f134e 0xf143de89db061a 0x1c6c1c788110576 0x39c1ea481181f6)) (q (w 0x194c3fa856a97df 0x1c6c40887d28feb 0x1eaa60cc32f0e76 0x4c40978061037e) (w 0x7ac0b38aa50442 0x318c27185b501e6 0x24ec3bb878b07fa 0x182c30987bd0f82))) (q (q (w 0xaec38183c50c12 0x232c520852f0b8e 0x24e44a08931127a 0x19cc21147ab928e) (w 0x2fdc51884610c32 0x1e6c42b856b102e 0xd641b2814b055a 0x1d843f889c9078a)) (q (w 0x14bc35985ef0f7a 0x257c4d588eb137e 0x52e1c780fb132e 0x18243a18bd30ca1) (w 0x59c2da8133025e 0x304c4d4852307fa 0x17ba211cbdb12d6 0x108a5edc38f0a5e)))) (q (q (q (w 0x2f6c4ce85c718c6 0x6b40f581f303e2 0x276c3c5881f061a 0x1ef43e087c30eee) (w 0xe3c0a582bb078a 0x1acc60d414b81f6 0x1ccc0a587aa8847 0xcbc259873b1832)) (q (w 0x17e40ac85671986 0x56625989fa8297 0x128439dc3e3083d 0xd54660830697b7) (w 0x2f0c66681b70366 0x1fa43f183d50ff2 0x2d040ac84df021a 0x1b92609c1610966))) (q (q (w 0x17a45844c198d9a 0x28341e34c1b86ce 0x31061fe84e49847 0x28b4609c71b1825) (w 0x52c2fc87210ab6 0x14041ef8c769963 0x34c2638b4109c6 0x12cc17280e7021a)) (q (w 0x30944104cc382b2 0x24fc25981591986 0x17e41978ccb919a 0x10ec1e94ccf8296) (w 0x43466084c707be 0x58426f84e30aa6 0x33062598c0f02b2 0x10ea65fc0e7197d))))))))) (q (q (q (q (q (q (q (q (w 0x334600b83d50a16 0x4c5f088971985 0x131c1ef8cd099a7 0x303c0ac8cc1197e) (w 0x1fa2660ccd30966 0xaec1b487f90e4e 0x17bc3de83c50782 0x3cc08687ed0722)) (q (w 0x334e26f84e30a46 0x1f8c3f68cc90fd1 0x1404217852099ab 0x4340698cc31682) (w 0x335400982e501ce 0x33040a481590ace 0x10ea280c4b3184a 0xf641ea81b715ba))) (q (q (w 0x330c2ed86ee99af 0x146466b801305ca 0x30946608cd30a02 0x14062598159181e) (w 0x10722f7c3910bdd 0x330e2548cc180e2 0x16cc2d782a30419 0x2f6e0388bda99a7)) (q (w 0x333a66cc4a90839 0x17e40a58cb10a02 0x1c6c3e98af88297 0x1da3e9c5f90e42) (w 0x138c20e8cb1809a 0x2be424883f7092a 0x12460ac84b3042a 0x124464e87270f55)))) (q (q (q (w 0x22a43e989470966 0x52c05085f9065e 0x1c8457c80a68923 0x107452e84ac814f) (w 0x22cc5d088b48f57 0x1c8403382b91022 0x1eaa3e9c3fd07e2 0x29c3e984e31962)) (q (w 0x8542b3872113b2 0x29e0ac84b30142 0x107427a84950ac5 0x142c00a47d389be) (w 0x22ca408c8931342 0x7cc5d0899d1932 0x334423e82b91022 0x1f4c1f883fd07ee))) (q (q (w 0x32fc03b84c707be 0x19c05082150ace 0x1f4a23ec1590966 0x20461ff84e3009a) (w 0x11f6259856708fa 0x10e427c857f0d31 0xf7c3e9852107fa 0x335417280e7098e)) (q (w 0x564259856700ee 0x1c9c23e88110292 0x12cc05082150ace 0x107223ec32f014e) (w 0x1f4e26f87ab08e2 0x1bbc2bfc5db0afd 0xff41fb8cd705ca 0x14640ac80770fa6))))) (q (q (q (q (w 0x1343e946ef8966 0x1ccc37783ff09c6 0x159c25980a708fa 0x29e050832f042a) (w 0x11f620e802b0829 0x52c2fc80a70921 0x1c842ad8c12814f 0x12cc6658501184a)) (q (w 0x17bc3de83c48297 0x52c05344918722 0x1a62053c5f9065e 0x2d7426f83d90e0e) (w 0x14060f98ad68297 0x2a92377c0e7098d 0x29c36247d383e6 0x2f0418140a78bf2))) (q (q (w 0x2be64f686fc9023 0x105a5d0c2a70c69 0xe3c57d4bc1809a 0x29fc1e24c1381f6) (w 0x329c1864a7f8d96 0x17e405386be993b 0x32c627c86e0814f 0x16245c782170c99)) (q (w 0x45c2724cbf903e 0x12ec1eb4ccb87fe 0x334636586fa999f 0x2b92053c199014d) (w 0xdcc1814cd58c4a 0xe5c3814cdb81da 0x1b1266fc52f19bb 0x17e449a8ce1865e)))) (q (q (q (w 0x6646094ce3814e 0x291c0f6821e9827 0xc1a2c1c5eb0b06 0x5740178ce585ca) (w 0x32041fd8c9f102a 0x107c1ef83e70a16 0x118c25488af083a 0x159c02e806710d2)) (q (w 0x2234076863b042a 0xe444b886a115be 0x25f4656897f0d96 0x17e4053819919c6) (w 0xbc6728814993f 0x26c05b80b500d6 0x2f8c28d850b1902 0x118c25488af033a))) (q (q (w 0x85415582b910d2 0x2b7c44680ed0c76 0xe4455083550d96 0x25f44b886a119c6) (w 0x1cf2017c0a70332 0x1e5455281f118c6 0xf143e0878b190e 0x29f463586e50b06)) (q (w 0x27b44ef878b17d2 0x1ef43df87c113b6 0x2a841b3802f078a 0x1acc1c88c85193e) (w 0x17e4656897f0d96 0x6644ba894911aa 0x25c44be86a119c6 0x54c059402f814e)))))) (q (q (q (q (q (w 0x157424b809b02ea 0xe1428d850b1902 0x49c4348afb033a 0x3334446805d00ce) (w 0x1be460988af0332 0x29c4b88ce312fa 0x19340f9861c82a7 0x21143c7881f044a)) (q (w 0x2dec37284851092 0x318c1ee858688c7 0x206c210878f0ffe 0x1fd4329853d104a) (w 0x118c34086cd17a6 0x1e6c3e787ef102e 0x1be46098153190e 0xd6c1b386a111aa))) (q (q (w 0x17844a489751786 0x25f44b885c70576 0x54e053819919c6 0xe443728a0d0789) (w 0x17840a9897f0d96 0x1a8467181990576 0x54e053897112fa 0x29c0a9802f12f1)) (q (w 0x54e1f8841c805f 0xbc210c7270d7d 0x285c2fc44638bf2 0x207c3dc453d805e) (w 0x1f0c4ed89ed0f16 0xe441e287bd0f82 0xaec29e897f0d66 0x235423189790b8e)))) (q (q (q (w 0x6644b889751292 0x22ba231cce3014e 0x11cc31b453d81f6 0xabe1578c6c8b07) (w 0xc422fcc28f0789 0x8fa3dcc0fb071e 0x12c1fa47cf840e 0x1ef43428bc68fdf)) (q (w 0x3ec1c789c915be 0x3ec1c7816895f7 0xe340fb830e96f7 0x7e41894bc78d6e) (w 0x1e5400180ff1827 0x11742d04c6b8f32 0x9405a4c6d88c2 0xad41e34025816e))) (q (q (w 0x32162a884de856b 0x321e07d838f0619 0x16c2635c6b718d5 0x1be464fc5af062e) (w 0x30c00583d4999b 0x15c263850f0a06 0x1c241a686e099c7 0x7961f281e499cb)) (q (w 0x5cc0b882a5013d 0xa96345884e813f 0x1abc30586cb0705 0x339e39486c28707) (w 0x1b0a674c9df0125 0x56c0474ceb8e46 0x2dc13a802d08ae 0x11d4205402d8166))))) (q (q (q (q (w 0x178436587ac82b7 0x1eb640f865088af 0x19ba5bcc04f16f1 0xa43f2466f8be6) (w 0x27864f0856a99db 0xd8c2f08c830dd9 0x17144874c838d4a 0x2adc4274cef920e)) (q (w 0x123c3294cf18d96 0x33d6305870099e7 0x1bb267bc3970a5e 0xf9c0f24b5596aa) (w 0x33e633986fe83cb 0x1d262d787490b61 0x2c267dc57d0b21 0x2e3267ec099052e))) (q (q (w 0x12cc2714b8d854e 0x3bc07387e099ff 0xb845d58b1a9a03 0x340e5a685a29757) (w 0x2292682c0550421 0x15f43a44d078ab6 0x283e3578a0e9a13 0x30762bd86a11839)) (q (w 0x192a685c3fd0829 0x2e3457442fb85f6 0x2e3653387170e2a 0x1bf2686c2970421) (w 0x45c67f4d0f969a 0x15ec2dc85889a23 0xd9c61f83c69a27 0x124c5e089f69a2b)))) (q (q (q (w 0x140c262850f0022 0x6bc18749f787fe 0x15f434c4bc1835a 0x34661b1878c9a2f) (w 0x317268dc18d1941 0x3476184830305ca 0x1bf268fc4eb1299 0x213c41e83bf15ea)) (q (w 0xd8c34588270f7e 0x1b2c1e883cf05ae 0x311c2c34af58722 0x1a742e28c478d7a) (w 0x34862f083d10796 0x16ba691c4ef1299 0x349e3158d2587f2 0x2a62694c61f0e21))) (q (q (w 0xf3c16b8363104e 0x152c38b4a9987a2 0x2c1e44d2b8c4a 0x172435e4d2d802a) (w 0x34c61f284c69a5f 0x34ce34d851112cd 0x1a2c69ac82f0d79 0x9f40f14d378d96)) (q (w 0x217e1f2885e9a73 0x13b469884b31291 0x34f61fe841a9a77 0x252269fcbf91a75) (w 0x15f45534d4189da 0x2c9659288049a87 0x20126a2c3fd0b69 0xfdc2714d478e9a))))))) (q (q (q (q (q (q (w 0x209c3d082f49a93 0x353639486be9a97 0x131a6a7c2d7182d 0x2ffc1e04d5188a2) (w 0x355615c83c49aa7 0x28c26abc3fd14b9 0x2d342d04d598d96 0xf441e6860b16ca)) (q (w 0x357639686be9ab7 0x307c0bf88450dc9 0x259c4a886a10bc2 0x357e0f087e4983f) (w 0x1afa6b0c39d1a9d 0x6842bb4d638e46 0x44c20284e49acb 0x35a62598c8c9acf))) (q (q (w 0x1ed26adc5c11ab5 0x281448c4d6b8ef2 0xe4459385a09adb 0x1c6c4af896b0c16) (w 0x35be1e883cd0e4e 0x139423884b90021 0x15420e8a5d09c6 0x35ce2d98d71809e)) (q (w 0x2bd26bac05509c5 0x171c60f4af58d46 0x307e4b386cb12a2 0x35de16b83910621) (w 0x2e863888ba10e29 0x35e66ad8a0511fd 0x35ee40787b71589 0x182c6ad85a90d0a)))) (q (q (q (w 0xe440f983d1079a 0x35f61f285909ab7 0x35fe16b86a305e9 0x13f26c0c36105e9) (w 0x35ac1884d8387ca 0x6341e04d6b82ce 0xbd26c3c3691b0b 0x6141e04d8985ae)) (q (w 0x289a6c6c38f1b17 0x446964d8f8966 0xa643354d2d92b2 0x20bc3658ab89b23) (w 0x12cc4ec86bd12d6 0x259c69688891a82 0x144428185130a1e 0x32246a04ab99a66))) (q (q (w 0x25543108ae50ade 0x34b455c8d338b76 0x129428885030a1e 0x24c44a886ad12b2) (w 0x10540288d3e9573 0x2ae4252890107ca 0x34fe14186049573 0x16526c9c4b71a61)) (q (w 0x27dc6a04d958afa 0x27de69d895917f2 0x1ab42888d2112cd 0x27dc498895112be) (w 0x298417a49f79572 0xbcc0dd885e9573 0x20dc417874d13be 0xb5c4a986bd01aa))))) (q (q (q (q (w 0x144c444836f0d3e 0x14444b38d2112a2 0xfe420a485f8d5a 0x217c2df895507ca) (w 0x259c3568d2112a2 0x143c2818d2d0a22 0x34861fb8d4090bf 0x10541f28d3312a1)) (q (w 0x34b428889591a42 0x34da690c50f0a06 0x1eba699c3d1079e 0x3cc18886c90d16) (w 0x1c5c5c983850e22 0xf441e784b30a8a 0x25ac39286251a82 0x217c4af8d211a66))) (q (q (w 0x140c28789671a5a 0x1a7c16b86ad0a22 0x1a2e3658a98879f 0x113428184931a59) (w 0xfdc26f43cf879e 0x27dc1e7891890bf 0x1acc57a43cf9262 0x25ac4b3895f13ef)) (q (w 0x2a6639187290e5a 0x28d2578c36715e1 0x25442be85b103d6 0x1bf404989550c12) (w 0x1efc4f689df16ca 0xda40c683c10f7a 0xe4436585151112 0x25ac4b3895f0d66)))) (q (q (q (w 0x258c39187290e5a 0x258c35f8931079e 0x1afc4b14af5879e 0x153c6b24d21879e) (w 0x34de35b8d5a9a67 0x259c3658d7912bd 0x25642be8b469a77 0x1b1419988ff183e)) (q (w 0xe4469d895512be 0x25ac54c89190d66 0x24c457a872d0e46 0xf3c4b18d210e52) (w 0x2a6625c8c8c879f 0x347a57ac4eb08c5 0xaec3284b47879e 0x347e1b186ec983f))) (q (q (w 0x34b2690c36305e5 0x166464684550aa2 0x276469882ff17f2 0x334a69dc4b307ca) (w 0x29c2be8b511ae2 0x25344ac833311fe 0x35064a483fd079e 0x356e1fe8d7319a5)) (q (w 0x23fc2c386a51ad9 0xf441e582bb0c82 0x7ac0cc8a3d0c86 0x182468485b512a2) (w 0x1edc3fe88570e02 0x3cc29183110bde 0x25345138c8907fa 0x252425982d7079e)))))) (q (q (q (q (q (w 0x25ac1c886b3168e 0x359649886bf0e36 0x1edc27080f30621 0x2ff46b7880f0a46) (w 0x1acc25983cd0b72 0x35b638d896b0722 0x16641fb82370835 0xf9428486f11a5a)) (q (w 0x35b44a886c50a32 0x35944aa8d3711fe 0xb5c35f871b12d6 0x35965a389491262) (w 0xf1c32086470b41 0x1efc42486ed0332 0x1e84530874d14f2 0xf3469880d505ea))) (q (q (w 0x12cc16b894d07a2 0x1adc3518b471292 0x35944b383631262 0x16e464143cd879e) (w 0xf2c1e689511adb 0xf2e6b2896707a2 0x15441188d571a59 0x23fc64489d9161e)) (q (w 0x1b141b184b30f1a 0x34243858c88879b 0x255439983cd12a2 0x25346b289670796) (w 0x252435f863b079e 0x15f46ad43cb968e 0xf4669b896a879b 0x253450280a711fd)))) (q (q (q (w 0x24645a38949079e 0x34ec1e840a78796 0xccc6a088ff12aa 0xf2c48c80a70d8a) (w 0x29e4988b471292 0x12cc6988c2517f1 0x118c0f98c991156 0x25ac47f895512ce)) (q (w 0x32b41998d410e4e 0x253449886c50d7e 0x1324053895f079e 0x25ac359868a8797) (w 0x1c9c4b386a30e42 0x24c41e589190d7e 0x2522053c0a712be 0x2e2053c0a7168e))) (q (q (w 0x348a045c4a30116 0x29e0538963079e 0x12541e5c3e50829 0xfe420e43cf87ee) (w 0x128e238841687a3 0x1642345c4b909c1 0x34e42c849318d26 0x107a4a8c6930b2a)) (q (w 0x10b42b14955894a 0x2d1e1d6832a92bf 0x33525fcc3630781 0x335639284290932) (w 0x333a171c3a705c5 0x333e27284e10812 0x107c23b80510815 0xdc0f14d23882a))))) (q (q (q (q (w 0x34de19886c69a5b 0xc125cfc497173d 0x34e6170832f01da 0x34ee33c86710621) (w 0x350625b80e70e89 0x51259dc0c31675 0x12740084d658696 0x147444c4d6f8926)) (q (w 0x21526b9c0dd1ae3 0x142c42ac9ad0016 0x238c17a4d798a36 0x321625c8c8491c7) (w 0x365e365836f0dd1 0x1bc0e882c7047d 0x7461fe8b5080df 0xdb417982690dd9))) (q (q (w 0xdf2134c9df14c2 0x2f72163c24904a6 0xaec2e38ac51672 0x1cb439188eb11ee) (w 0x23621bec1af035a 0x232c2c0837d15ea 0xdf619988c3065e 0x3482518c6731461)) (q (w 0x2ce635181ab035e 0x1f6a30cc8130c31 0x13ac46c4d218186 0x295e0778a569b33) (w 0x2352524c1171491 0x367608b8d9b89da 0x367e1b4818112c1 0x1f6a6d0c4ef11dd)))) (q (q (q (w 0x80c0738da394ae 0x369619682e1064e 0x369e0ea80270481 0xc846d38d9d0fb5) (w 0x30c1968ce111de 0xc8c02a8da29b3b 0xb846d280c31b3a 0x13b44774d9d865a)) (q (w 0x8f26d3cce11b4b 0x43c14c87db03aa 0x29240ff829f0646 0x368a6d4c2e1065a) (w 0xb841968a49021e 0x295a6d1cda711aa 0x96a6d5c32d05c2 0x12ec069834b162e))) (q (q (w 0x368c4e78dab0fb6 0x369c46a8a491b52 0xcb417088e50352 0x5643ed40d39b3a) (w 0x13b446a8117021e 0x107a1a5cce111de 0x8245b44d9d8952 0x368e07387da96d3)) (q (w 0x36a62e481d111b9 0x82c5ae847d0fb5 0x369c46a8da907fa 0x23842e588eb094a) (w 0x230c67088ef0b86 0x13bc46c4da781a6 0x33844778da71b53 0xf942c588dc9b4f)))))))) (q (q (q (q (q (q (q (w 0x6ac33b841f07b6 0xaec47546778362 0x36b629f8c769b57 0xfc41fe8b9d11c1) (w 0xf6c5d18daf835a 0x6c40d5841f083a 0x129c6d44ba38d3a 0x369c67088ef1746)) (q (w 0x36bc4038c3c9b63 0x1ac03887db16ba 0x33844778db100ba 0x30f66d380d31186) (w 0x5642598c9100ed 0x36b420d4daf81a6 0xf6c24e81591682 0xd2c0338ca911b2))) (q (q (w 0x21746d78ba309de 0x6a446e869d187a 0x230c67088ef11ca 0x107a069cda701a6) (w 0x23645a083e50ada 0x338447784ef0696 0x103c37740d381a6 0x1c43ed84bb16ba)) (q (w 0x366c0698daf00d6 0x1f6a069cce111de 0x6a60058011002a 0xcda1a5c1030625) (w 0x14446d44337842a 0x2e8e35f856d91de 0x30f60d781ad1589 0x340a654c57d18a5)))) (q (q (q (w 0x6c40d68b650c16 0xf1451d8bc09a07 0x369e1998da09b37 0x23646d386c50ad9) (w 0x6646cd456d8a22 0x23dc47583910576 0x13bc477871b0e4e 0x34c465856d1186)) (q (w 0x15b65d1851111b2 0x23da593cb270b45 0x1ab435988ef0e36 0x34c4658ba30ada) (w 0x23941e684628adb 0x1adc47086b911aa 0x2814461872311b2 0x34c46586b311ee))) (q (q (w 0xf3446e4ba38d7e 0x34c47286bf06fa 0x17046814da78666 0x23dc47586cb0722) (w 0x34c46587230e5a 0x230c5d1856d11e6 0x238435f8d038666 0x156c6474da79b4e)) (q (w 0x29e445083130b4a 0x366c3c3838f13b6 0x18ec15d873317ba 0x232c0d881af035a) (w 0x3362647c56d01a6 0x88c2d2805d07e2 0xae4590880d10ba 0x23dc5628a3d0f66))))) (q (q (q (q (w 0x1afc64788eb0e42 0x6c40d581af035a 0x369c46c81991746 0x34c46583331186) (w 0x2f845f187da991f 0x21fc515819d0952 0xae41b4852310ba 0x2a7c4508ab10556)) (q (w 0x1b2c64c8391147a 0x17044758cad11ee 0x232c0d781ad191e 0x23cc19988c301a6) (w 0x369c46c81990ada 0x2ac63d886fc8fb7 0x6b43658ac50722 0x23cc06988cb035e))) (q (q (w 0xf344704c8f8ada 0x369c46c802f0fb6 0x34c47283331186 0xbe36284c90ada) (w 0xfc438c868f09cd 0x154c2ac81a88fb7 0x148c5074cd991ca 0x2b9c04c8b809b37)) (q (w 0x5ec02c885d041a 0x16c42d7805d00ce 0x2284304821f147a 0x15f45b68c8f0576) (w 0x237447088f711d6 0xdf468187230e5a 0x230c2b688f30356 0x215c3d98b210666)))) (q (q (q (w 0x235408183130f6e 0x232c5d186c5005e 0x1afc0d781ad01a6 0xdf6499878880cf) (w 0xbc46a80671b31 0x1b2c29386fa805f 0x24ce0178da480cf 0x18243478cbd0b51)) (q (w 0x6c40d6871716c2 0x18243ed4b618ab6 0x23ac2df85a30b4a 0x6c40d68b610e4a) (w 0x232c01788ef0d5a 0x31023edc55b01a6 0x23543ed88e10ab6 0x22841c28da91266))) (q (q (w 0x321c5e088f701e6 0x1edc53c8c3d0626 0x6bc0d68837105a 0x232c01788ef0d5a) (w 0x1b2c56d47db81a6 0x6b4291854711ee 0x232c2b688f3035e 0x2b6e49988d501a6)) (q (w 0x2404698806d1b45 0x16ec46188eb11ba 0x322447085c30b7e 0x2364259815915b6) (w 0x1ab43ed86bd09de 0x23bc2b688f30d36 0x235406988cb005e 0x1784608402f9266)))))) (q (q (q (q (q (w 0x298459c40d391ba 0x231a2b6c02f118e 0x34a3edc02f1672 0x34e01788c70d46) (w 0x239428d850b0351 0x1afc39188d89267 0x2b6e15d83c70332 0x2b6c5b0ccad11d5)) (q (w 0x23ac254867695b7 0xae415d805d10ba 0x6ac0d68bdd0446 0x209c3d3817f0f12) (w 0x1b2c3d081b1035e 0xbc46386a31672 0x1cb431e88ea8cef 0x132c35f88d90df6))) (q (q (w 0x209c373867709d6 0x6bc56d88f70d96 0x213c3df86a30362 0x1d3442487a106c6) (w 0x15b427688ef1672 0xcc4461802f118e 0x232a33bc4ed11de 0x6bc0d686770696)) (q (w 0x1af21a5c56d0f5e 0x113c20f46778b96 0x2b6e227859090bb 0x13b4477834b0d89) (w 0x2db630f8ccc8697 0x23ca5c0cdab17b9 0xd2e6cc834b1a9a 0x36925d1c3970781)))) (q (q (q (w 0x1b14477434b8696 0xf1a5e0c34b0d56 0x2c843df821f0256 0xd8c59c87a714c2) (w 0xbc46381ab035a 0x2f0419888c30576 0x1aac47786b91196 0x285c479421f8696)) (q (w 0x23bc35888f7043e 0x23dc5b0834b0d56 0xd2c35588ef0d62 0xd2e4248a8e843f) (w 0xd8c59c88ef8e9a 0x1c8447988f70d46 0x1afc01788c70e4e 0x2f0606a84c696c3))) (q (q (w 0x228408a8cd91681 0x66428c83c5072e 0x1c6c39488f711b2 0x2f7459087c30d7e) (w 0xbc19a821f11aa 0x2d8447582bb042a 0x33ea5eec7db11e6 0x237447083e50de2)) (q (w 0x2f742e385c10d7e 0x2d8447587db11e6 0x2d845c047db8d8a 0x1f6e3ed87a71642) (w 0xff41e6831f16a1 0x1b1446e88e11b1e 0x8543ed85c70b82 0x23ac10f88d511ca))))) (q (q (q (q (w 0x8c420d47db96c2 0x34825c0c3fd16a2 0x106c2718027009a 0x22825eec21f11aa) (w 0x276c6438b4b0ab6 0x2a7c17888f70f42 0x24cc43f818d06c2 0x238435b8bdd07ee)) (q (w 0x34c41f280d51702 0x231c0d581af035a 0x2ef446584b3005e 0x230c10f88d50d8a) (w 0x2f7426349338fb6 0x2d2e10f88d50966 0x1ef42c686470789 0x6143d789db0ffe))) (q (q (w 0x3364450838f190e 0x32245a583db07be 0x1a942dc88e107fa 0x6ac0d6893311ba) (w 0x23ac01788c70362 0x23545de88cb16c2 0x6ae3ed88c3043e 0x21fa0d8c5231ad1)) (q (w 0x66454f83610a3a 0x15b4479872911b2 0x6bc0d68acd0f5e 0x232c35f802f118e) (w 0x6b63ed88c3177a 0x1e9c0bf893301a5 0x23dc38d88f31672 0xbc46386bf035a)))) (q (q (q (w 0xbe0d58b6111d6 0x2dd2069c8e50351 0x36820d4c7b307e2 0x140c069402f805e) (w 0x16fc35e40d38a1e 0x6b62a384de8357 0x34c0d7c54510bd 0x2354259802f11b2)) (q (w 0x116469f402f843e 0x87e1978baa81a7 0x31922b6c5bb1739 0x1acc5fb458d8b76) (w 0x217e2e08bd08fb7 0x41a43fc5b917f9 0x1b5434841078d72 0x22860c28b7a8d23))) (q (q (w 0x33520c3c187055d 0x1a8c6cb42af886a 0x231e35689529187 0x2b7a465c3911539) (w 0x62466f48d5832a 0x237634f896891b3 0x2952470c6a712d9 0x1a943d248e58d5a)) (q (w 0x233e35388ce8f4b 0x310a475c6a118b5 0x97c62b48f38d42 0x24ce15b8c1a91ef) (w 0x15862b084330ac9 0x21fa2b2c5bd0c7d 0x1ac4033463f8d5e 0x21fe34f88c680cf))))))) (q (q (q (q (q (q (w 0x21da463c6a111ed 0x259247bc91100ea 0x2d6a4a9c91100da 0x1abc59349698186) (w 0x704352858a92db 0x36c06b4a558af6 0x71c17b40d7805e 0x7d4030822281b7)) (q (w 0x2a762bf869880c3 0x2692564cac90b45 0x318256fc6ab0d6a 0x1b5434c4b27932a) (w 0x2d2e02081fa9673 0xc4a5adc0ef17dd 0x1a625b0c10505be 0x1ab449a4b758e0a))) (q (q (w 0x1ae44bd4b7b8d56 0x24a5bdcb7b1286 0x2d546894b819582 0x16dc2ec8b5296ab) (w 0x2a6e16b8a9a96a7 0x1ba23d2c7ff0f49 0x65c15a4b9d86ce 0x2eae5ff83be856b)) (q (w 0x2f461c886b305ae 0x13925eec0a30ad5 0x1af25f7c04d00a2 0x17945234a099412) (w 0xbc2c58589088a 0x2fde1fe8b58888b 0x2ff636885310df5 0xbc2988535148d)))) (q (q (q (w 0x21243e383be97ff 0x1c7e38f8bca9823 0x2cb2048c02f0121 0xbc5b34b2d805e) (w 0x2f260178bc896cf 0x1d0a39cc02f0e71 0xbc39e4743805e 0xe01780028e7b)) (q (w 0x1e6a3ccc02f0f31 0xbc3ca479b805e 0x1d0601787408f2b 0x91a3afc02f0ebd) (w 0xbc5234247805e 0x2f2e0178c7c948f 0x3fa1b8c02f06e1 0xbc63540ff805e))) (q (q (w 0xbe01788e29837 0x240a471c3971b15 0x3943f04c3d89d6 0x244c28e88829883) (w 0x238c621c36306c2 0xd8c5474c578f7e 0x1474352891318b7 0x3746988883120e)) (q (w 0x12cc62b89df01aa 0x2c7a630c4eb1206 0x19c467c4b1f8cfe 0x1ef44f68b1f05ea) (w 0xe5c6308c4311c6 0x310e62b8a610a5e 0x2b8a62bc3e70835 0x1bfc3398b1f0312))))) (q (q (q (q (w 0x7f2630c3970a5e 0x27020fec0030f0a 0x274c06e84ef1396 0x1e1663083970a5e) (w 0x272e27184751935 0x31964b88d4312e5 0x31ae28e8bbd110d 0x310c6358bbd1289)) (q (w 0xa543b58247037a 0x353c0b38169026e 0xe5c06c80dd0242 0x276c2e881890a5e) (w 0x6241e087bd0eee 0x1b4c53e89d30e02 0x31841cb852f0dfe 0x2c7c0c48ae10f0a))) (q (q (w 0xe5c29786ff0ce6 0x24440e08ae08ed7 0x1ddc1028d448eef 0x26944a18ca91332) (w 0x2a844a2477792f6 0x2b8c06e88870a3a 0x1a9c3598777177a 0x1dac33886b10d5e)) (q (w 0x14bc58f87010c12 0x26423c2c3970312 0x24244b981c11b06 0xff418f85b494fb) (w 0x7044814c439b1e 0x310c3624c6192e2 0x1b1418f8a269887 0xff43a485b50d26)))) (q (q (q (w 0x23f40e0893898d7 0x29f46848c6118d6 0x1e145718ae101aa 0x1abc35386b30eee) (w 0x18243b586710d62 0x14bc1cb8701163e 0x324c42b476b8312 0x6241cb876b0eef)) (q (w 0x9f413886688ed7 0x182c2dc896c8f0b 0x1ce43a84a7d8af6 0xc3c0473980d2) (w 0x1e0c0fd41cb8396 0x14d438041fb8f2a 0x2c008882a8ea3 0x168a3c0c987002a))) (q (q (w 0x43c2704c6b8d0e 0x70417b4c7d8976 0x323e2268416990f 0x324e1ef8d51004e) (w 0x32f612180290479 0x72a582c1b51609 0x72e17982f50042 0x1a1436582f5125d)) (q (w 0x117c3254cd58dd2 0x20b44f686110df6 0x2c0266cc835103e 0x10242d94cdf865a) (w 0x28ec4e44cf9840e 0x105a4e4c38f0622 0x1e2c4284d03804e 0x17040f986fd0442)))))) (q (q (q (q (q (w 0x348636586b30c16 0xb5c35c81030621 0x176c2eb8d7c9a7f 0x16c402c85ae9a8b) (w 0x2b2a6a7c5db0bb2 0x3ec1864acb83e6 0x1b2c4f14d8b83e6 0x115e305845693c7)) (q (w 0x175c11081bb0b25 0x17a45234d978bb6 0x36860f982249b33 0x34161918d050649) (w 0x225a592cb250b11 0x12cc34c4da381ba 0x369617085db0bba 0x17642768c531901))) (q (q (w 0x176c21c8435085e 0x144456c89b4885f 0x26d428e8896886b 0x369e3a487808873) (w 0x34b62c98d2d0b21 0x36a62ed85d7049e 0x26c24a7c0f3129d 0x8b4362442f885e)) (q (w 0x10bc2ed85d90b62 0x1cb425586649b57 0xb3c1688749130e 0x1764127842f1b56) (w 0x10be2ed85d704aa 0x149c0cc81030921 0x22e40c288ce8923 0xaac2a385491372)))) (q (q (q (w 0x36ae1b189b4919f 0x9544ca8a2f0b25 0x28be2ed85d704b2 0x2eee2ed85d91775) (w 0x36b61cb81850789 0x10e61b083630871 0x36be4dc855b0e31 0x17642ee85470e31)) (q (w 0x36ce17083229b63 0xe3c1c88daf1171 0x36be2ec85dd070a 0x99e133826b0b11) (w 0x9ae0cb807510e5 0xd543ec82e50601 0x9ac433806d00e6 0x1aa41558239046a))) (q (q (w 0x2d6a135c42f1342 0x106c2638db587fe 0x36bc49f4db78966 0x219c1e2835519be) (w 0x1af441b87c70556 0x337e21789a10d52 0x337c0c68513112d 0x36dc1ed858b0376)) (q (w 0x261c35e882f0ffe 0x23a427684ef12ee 0x16ec135857b0d52 0x28bc34e842f1342) (w 0x225e62b87d884d7 0x2652517c4ed12ed 0x36de2dd8cdf9a8a 0x261c45c88cf17c9))))) (q (q (q (w 0x36bc49f84ef030a 0x219c41b87c7077e 0x12cc21c8db70d7a 0x10bc4d086a90556) (w 0x28bc13589270d3e 0x153c19883b084d7 0x1c8c38987110d8e 0x96412a85d90bba)) (q (w 0x276c09083108763 0xf1c6d787bd15c6 0xb5c351836312ee 0x24fc49384eb0332) (w 0x1b1415583310666 0x285c4da83b1130e 0x24fa1d8c26b1362 0xec435b88cf977a))) (q (q (w 0x9ac4d8842f1342 0x289651283be8763 0x26c222bc5b908ad 0x1eb25f2c26b140a) (w 0xf1438187c30ad2 0x1afc39489870332 0x10bc4d0860b0556 0xaac22b85b9136a)) (w 0x26e421789a10d5e 0x15a613589b10762 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1823994134176776196),(5,1053962173398220933),(8,1053962173398220935),(10,1053962173398220947),(11,702641815212294172),(18,7674638256168252850309),(22,7674566192526900969608),(23,419247152002633912475140212974032112369668),(48,10920940922624901677063),(51,14093884498193632993367),(55,779215655408902277),(65,370271745889421828350556932640439307141124),(69,72845344589573134576918664),(72,389300641935207681905832873525591345864708),(73,14020088513050473963580),(79,549707643026093256057979797638),(83,1491011),(96,129660319644891343849947155),(104,100067639189659),(105,138554573168781),(107,1823994134915096582),(109,93091568209844249846513669),(127,1787965339640979460),(131,1396163716932059167),(165,5213210682546026171505261765771396),(169,13959757895),(172,14429888645),(173,1035950524204638342),(191,3481957),(195,175925014814737),(201,12986944728737794727953),(207,579423947990079194407487381654),(212,94001324810660692282327078),(213,13872496543863466238055),(214,1148541614467727558),(215,123709488251087),(216,14429511775),(228,10773132750418941878276),(229,419247151880939454853230208444748456411142),(230,10773348927599370608644),(232,127008962699430),(241,810742502202318980),(242,108313439436965),(243,1026919682362613892),(244,1026919682631049348),(253,262460819745340580137078677510),(254,252559716987521837668862312452),(262,819750800968704134),(263,1035927981531660455),(264,1035923583082487942),(265,1035927981531652230),(271,1121500773102297223),(291,1806001728584532012),(307,107598678058756990325727277),(308,15385147571202418950189),(309,129204495917177),(311,130870204740245898366582796),(315,1153054011731607725),(326,86441664311034065799340054),(327,108203214755541699464142895),(335,828762948898250902),(338,115759148765143262890180658),(340,131401304367238),(343,9408974517204422500559),(346,175925887344657),(355,138551150149807),(369,77078245219249011094184093),(374,837769598330101906),(376,1387141674136010772),(381,14130714927699797540944),(390,1396149973036613654),(394,2810177),(395,1121523314164293758),(397,136901412946088),(411,136351858475049),(421,1945624866401976380),(423,1053947328648847525),(424,124258908332187),(425,1441214007192395808),(430,1711436585662636061),(440,307041168527758110209454997532),(441,8633927506343123763357),(442,9335106447525834768546),(446,89767022237457257977364516),(447,138551150149788),(449,314474553079800153585719427120),(464,120897230824728158263427102),(472,140203504574633),(473,628940642055360348704992313486),(484,80273342496835),(485,15369633990),(486,8634116683918504018088),(487,132506520838351),(488,127007553347720),(489,887298196832829572),(490,896305396087570564),(491,950348591616016516),(492,124804368744580),(494,178125984538628),(506,1468220762757849094),(517,1035945575865442438),(528,16980582641),(529,13023973324872827199510),(531,15053020595190753755202),(533,923326993851793540),(535,15772475569),(536,932334193106534532),(538,14020583965635273195628),(539,986377388634980484),(540,15771082805),(541,119860593524899),(545,9887819639268466335748),(546,32519705027659348935003224510071125509804759826468),(555,314474553264290111771061502000),(561,1026920227353051177),(574,13960265861),(584,572010484828921904),(593,1004416529646256264),(638,14430011540),(640,31132127499066211769253910),(658,119688342092277903713206338),(670,963857187447693335),(688,1144037465621446814),(690,13208364209366676987945),(692,8670766944693850513470),(694,13208413748962578186278),(703,15436906723),(705,1144046262788169902),(710,13208413752811003355174),(725,175930249445405),(759,1860056471401062422),(764,7261894955399589720474234757963808),(765,77380144857956366622785709),(766,1139536614974398660),(767,1139536614974136484),(768,107598788793268476805161028),(769,1135039063399366860),(770,1135039063399170220),(771,1135037413527748780),(780,14462751817976295047214),(781,13503584177088541343790),(782,13503584176538181550126),(792,1144046262788341966),(793,1144046262788341934),(794,1080995317645164718),(795,1144046262788145326),(796,1144045712428351662),(799,13208440776058035019846),(819,1153054011731583152),(823,9445818459157528420528),(827,13872496543863466237993),(830,1720444885033213983),(837,122060489285782),(840,9408969982265559056532),(880,1144052860663316666),(887,115461875736723),(896,1720444884026638398),(897,4685968442362444513312),(911,9408979012007553851551),(924,19948751844240868136501252),(925,114362967720069),(926,1787965337157812228),(927,67102393593621030745907350),(928,1751958533056086060),(929,1842008532686258180),(930,7748447747163028619411),(931,15385147571202888736788),(932,1121527164602957921),(933,3514653),(934,3547445),(935,124825944802264998271008838),(936,14093884489945752133694),(937,3252489),(938,3318025),(940,3318029),(941,3318031),(942,3481873),(943,1769972931565568044),(946,3449113),(947,3514649),(948,3547417),(949,572010483016966175),(950,3318043),(951,3416349),(953,13171484234767120597040),(954,3547421),(955,210560637960224),(956,3514655),(957,3547423),(959,3252517),(960,1008926177124515936),(961,3252519),(962,1085498366040055973),(965,3449129),(966,4612194980714644938793),(967,3547433),(968,14352044320389790793794),(969,14499618272979467206722),(970,1783483730447679532),(971,14942340130748496445506),(972,1819512527466643500),(973,1842030525603495980),(974,3252551),(977,1085498366039531569),(978,1032535084037082625523725967380),(981,8855446074960102162568),(984,3137847),(987,3547447),(988,1396180759362289695),(995,3547457),(996,3318085),(998,3318087),(999,8523188488507969568903),(1001,257522660298858163390787092488),(1002,3318105),(1004,129202415255684),(1005,14093884489946423025695),(1006,132506654990502),(1007,80273342496875),(1008,756685010740740136),(1009,1026900988382969956),(1010,125909249327237),(1012,1134987379439861884),(1013,12950091770787864870978),(1014,1143994578694602878),(1015,1468220762757849127),(1018,279807093712985205292776423456),(1019,3514721),(1020,1080944183911415920),(1023,3416421),(1024,3449189),(1025,136905372737720),(1027,2941225),(1029,3449191),(1030,3481959),(1032,846777897163571333),(1034,963850593599782998),(1039,3481969),(1040,819735405523927094),(1043,124826092412252981700476978),(1044,1035908187637710950),(1045,1008886589873487968),(1048,3121529),(1049,132506520928461),(1052,810728206269186100),(1053,657604719426961424),(1055,72845455256526777146785932),(1056,38388006967746293205008422),(1061,62870636662092569238446216),(1062,7748667831708851914846762539794462),(1066,1080983771162443888),(1070,130305886814344),(1071,108203546837467422882455593),(1075,36574359997418663395590176),(1087,4464580473187998277652),(1093,126034354072493372836585513),(1099,1058454773882224774),(1104,1288081174165708814),(1110,711649014467035166),(1121,1711437685778194461),(1123,114861087508177387602190381),(1125,1860056471401062438),(1127,136904969625654),(1129,138548934582325),(1130,4612235521360111583261),(1132,572017632325533727),(1134,36574359943347429515198493),(1136,38387859407305049414828063),(1137,175930383761439),(1138,36574286156374983437443101),(1141,940942028867007175288410374204),(1143,1391682112235405372),(1145,114861087508177387602452557),(1147,1116968032187777040),(1152,132506520920200),(1165,1117012568181407864),(1176,129757741736132),(1177,563013732679393312),(1189,4612194980717127966761),(1191,15975560476251551883314),(1192,8449559153044570308740),(1193,9150242661430939549736),(1194,132506252247176),(1195,828761848245551251),(1197,631420148985217471730276384918),(1198,14093884496544902029359),(1199,9371954918370355814558),(1200,36574359997418663529906208),(1202,1116972980930379896),(1204,118210788761747),(1206,314470019275912684102266372134),(1251,1441184869798641695),(1252,35665525535645875176710166),(1253,76775054691294902970728598),(1254,828761848849604741),(1255,855785096552554646),(1256,6936804533563372576901),(1257,14093884498194169839678),(1258,14093884498192558907423),(1259,3023205),(1260,140202162667727),(1261,3383607),(1262,14093884498192760234015),(1263,3416445),(1264,1715924790650994720),(1265,115457101809206640602046526),(1266,1153061708313116883),(1267,945879886451055134943434170390),(1268,9261292448533922095272),(1269,11437512784544503603222),(1270,3383679),(1271,3137917),(1272,4686036008453160796191),(1273,6936791021115222950025),(1274,56826191963905616159858828),(1275,4686036006802551136309),(1276,14094073989),(1277,14094344325),(1278,3121521),(1279,309521886338996907253506572368),(1280,11363716799950764785693),(1281,169330361147421),(1282,16711590057),(1283,108203214782563847118823494),(1284,1724945185656176744),(1285,2352908082848419961259257281806348),(1286,3121473),(1287,14093884496544566927454),(1288,314474552489441279634869321759),(1289,140204713124024),(1290,5192928280801277920932169986097311),(1291,17114833145),(1292,1008875594086023264),(1293,3449141),(1294,11474397264393022095380),(1295,9445881521099398504638),(1296,1040455772025577641),(1297,127008761372838),(1298,169878707732528),(1299,127008023134358),(1300,1153061709319864508),(1301,122060220391559),(1302,140202162249863),(1303,15772336249),(1304,1720444884496400439),(1305,140754199945385),(1306,4686035977664687554592),(1307,8412724170455587283040),(1308,8855473082259450224692),(1309,2629943),(1310,4685720720192743718944),(1311,36572293687334791498874900),(1312,139650191056927),(1313,2393604140929220610521119093997616),(1314,11437535333329435811878),(1315,262470492037476332793191841836),(1316,7932928714643804070023),(1317,846777897163399315),(1318,103366442524819),(1319,11843332145867213127700),(1320,968383332164452484),(1321,6936804533563641110676),(1322,107598235332395619655786537),(1323,828761849185247365),(1324,139654620700759),(1325,125909249663140),(1326,13758939272),(1327,1144046262788087982),(1328,3416373),(1329,118211594076295),(1330,9334881264245931221125),(1331,9408893424920318804130),(1332,3137857),(1333,210560637861920),(1334,34155880916661280966967316),(1335,118210789007510),(1336,3449209),(1337,8855464075059792781364),(1338,98966516506685),(1339,138553766912117),(1340,3383655),(1341,2941285),(1342,38387564200851427920691238),(1343,38388006967746290587664416),(1344,170978219360288),(1345,3121461),(1346,563017027187785757),(1347,846777897163235461),(1348,1391681012522451004),(1349,37783433390961692521037844),(1350,124259512500402),(1351,1711437685778710588),(1352,6491007449612255085941189368946720),(1353,13960249353),(1354,1157563659545469103),(1355,18135916661268419841335318),(1356,122060489285767),(1357,572025875844210726),(1358,1126026365982359730),(1359,4685743240939793858592),(1360,4686036008451483074592),(1361,76169374120719644240347284),(1362,31434358922440823179313160),(1363,15369781412),(1364,1017933926403367090),(1365,1950128460861276191),(1366,1441221706256875551),(1367,9150553435095270621214),(1368,11474446838078146199614),(1369,1121496924677243028),(1370,76171182126845240645615812),(1371,1878069772278464572),(1372,15385107008019447037972),(1373,76171182126845240645615749),(1374,11363716799950899028004),(1375,15385147574505182167100),(1376,107598936367221066481573924),(1377,1148555359906676799),(1378,1396185707164614694),(1379,1441221703438303264),(1380,7261870196599025378302320429162534),(1381,93696104915640006664953897),(1382,1396185707164639270),(1383,579411555725583813176189960340),(1384,114362363814021),(1385,14094442945647475408958),(1386,89464348029142593159110694),(1387,2287643989510319243286),(1388,1711437685778710636),(1389,1031448573509214404),(1390,1139534965237235890),(1391,136354877857879),(1392,35061136435334504106983456),(1393,35061136435334504106950676),(1394,633901471333153051283839123660),(1395,833265998501306502),(1396,1148555905367113890),(1397,37783433390988081404280864),(1398,4612235516959112167456),(1399,10920981455571303841800),(1400,14020088513050675388461),(1401,114852565098911132782338093),(1402,125356473065513),(1403,107601666485343975495213154),(1404,15237582629114894729278),(1405,309520677412938571602410594333),(1406,137454121574547),(1407,14020088513050675093573),(1408,846777897297813668),(1409,15975411826677053276198),(1410,8634116660276118233255),(1411,107598936367221066481573956),(1412,4612208495361817706528),(1413,1148548759614873695),(1414,9482747975546707083364),(1415,1157565307470667942),(1416,1157562001888608368),(1417,2924841),(1418,1121499673590669445),(1419,828761849185280148),(1420,1121499673590669476),(1421,1121500773102297238),(1422,228702445502496),(1423,1720444882952634419),(1424,3481897),(1425,1148548761561579679),(1426,2353026940507877404979661744947236),(1427,1026940575633997924),(1428,1711436586065690677),(1429,37783433377477281918033952),(1430,2150128559605231334346751075393563),(1431,1711436585662644275),(1432,1927609364018274324),(1433,7748434239113395355795),(1434,1148548761762881695),(1435,8523251547150365376687),(1436,1148557008368713906),(1437,8191075032088595030158),(1438,14093884496544902397983),(1439,14020088513050675388517),(1440,14899929238),(1441,1441184868859117585),(1442,140754199961781),(1443,9408663734191356371094),(1444,1441220603792457760),(1445,10846928735012546469897),(1446,3137895),(1447,139650795937950),(1448,127008962560166),(1449,631419243840446821342454792354),(1450,309520072839564499020589531172),(1451,1013428127752904902),(1452,123709756727494),(1453,896315842521899142),(1454,118210789040275),(1455,9150553435095270719608),(1456,11437512798288398827539),(1457,37783101282015471320039456),(1458,14093884496544566927422),(1459,314470321470415540720478142508),(1460,1071983720276615343),(1461,2393604140929220610521119093817382),(1462,1148554810352263394),(1463,13171484235866900856880),(1464,108203399286036679835312198),(1465,85837090770293658451419156),(1466,9482775003198496850098),(1467,703178656626871830444914221076),(1468,127008760733831),(1469,136353804632183),(1470,1022420481855627428),(1471,1080989263015518249),(1472,63145550647122476797166260155119534116),(1473,67102393539577835217404049),(1474,1720444884831887391),(1475,628944268906646712829074391188),(1476,1135011021691650204),(1477,8449437547608159715461),(1478,5192928278685214803058177340702882),(1479,108203214782563847118823462),(1480,127007552766087),(1481,1148541614467727510),(1482,111225861386506744800010288),(1483,1148555358832672879),(1484,1148555358832025663),(1485,131951059410985),(1486,1711436586065756205),(1487,8781650092015765151889),(1488,77380661420845722727334094),(1489,1441221703773716511),(1490,132506252263560),(1491,6494006103054195196039),(1492,124258908258427),(1493,35665599345142918206062614),(1494,130857387729094),(1495,4686035992507624718367),(1496,1085494518889906311),(1497,1135007172124975158),(1498,77380661380303427791585442),(1499,1135033560404377661),(1500,1144034165945630846),(1501,129208119910569),(1502,16711606441),(1503,1720444882952609847),(1504,14094467093),(1505,4612194980714644840480),(1506,15385147566807795408932),(1507,1396172513025081391),(1508,2150190453584585897409895756611588),(1509,1819512527466668073),(1510,10921224649951651635236),(1511,968383331761438748),(1512,4685743240939995267094),(1513,123314603042287727034376258),(1514,111225344864159682825683021),(1515,138003139313814),(1516,13208332683068297371689),(1517,13758505093),(1518,106389051217802972182487055),(1519,7932901679850289528979),(1520,968373436358566035),(1521,7674638256169058181253),(1522,129204764418217),(1523,13909313432329279275016),(1524,1396180759832092691),(1525,1117018059497611305),(1526,77078171589914098054824056),(1527,122060220211335),(1528,10921215660898096906281),(1529,108202698242201285109932073),(1530,886400735277397602011667947561),(1531,127008694296791),(1532,1441220604396478496),(1533,936862535100989575),(1534,14093884494345342246999),(1535,2576128491667288936085707345477676),(1536,15237582629114894598206),(1537,1945608371646890016),(1538,139104865599608),(1539,1148557009845149816),(1540,9150589481488032718968),(1541,9335169512214403211384),(1542,115457101795695840444506143),(1543,118211594543263),(1544,209461126332464),(1545,93696104915636158038458375),(1546,76774722469722402436710526),(1547,11437512784544503578655),(1548,1711436585663037531),(1549,421967749342159459622661963987299036446724),(1550,107599010140684363347304516),(1551,13577312605488242360361),(1552,14020097521898996146236),(1553,209460992016416),(1554,118211594150023),(1555,208915598835771),(1556,9150431836806961201300),(1557,968389381894627487),(1558,74961333834901890245099640),(1559,127008492937426),(1560,139654956302364),(1561,1148557009375576286),(1562,13134604256868827963428),(1563,108203214755541697383784486),(1564,9298127387684947132540),(1565,1396146124343336982),(1566,117659019255848),(1567,1711436585662554157),(1568,6198813155830516449320),(1569,1121527164602867895),(1570,108203214755541699262603271),(1571,299617157098871729127997325380),(1572,9298163434072474353694),(1573,178126320082948),(1574,9445881516150924902576),(1575,107598678076773038438522948),(1576,1720444884563615838),(1577,130857387704535),(1578,1148550411634622679),(1579,13288669317),(1580,1441221708136013856),(1581,1711437685778710581),(1582,108312969494662),(1583,1441220604194979871),(1584,8412679160296561352741),(1585,10920940921525859852293),(1586,963860487056687190),(1587,7932955736241568268447),(1588,118207567093831),(1589,108203214782563847118413862),(1590,108203214755541699263078479),(1591,14093884494345342009403),(1592,9298167939327006572692),(1593,114362498031751),(1594,72845418376549429549342860),(1595,70730204196258027511496836),(1596,15053047628335000698926),(1597,132504439890055),(1598,122060220588179),(1599,1085494518957400239),(1600,981902380337037398),(1601,37783101295547713229193269),(1602,140202431144134),(1603,93091568209844249846685716),(1604,15503966423),(1605,9408956502805039865976),(1606,122060220809351),(1607,112713231007880),(1608,118211594346631),(1609,115462479855749),(1610,127008023117960),(1611,1117025213370474616),(1612,4686035998005652668447),(1613,1144037465621381278),(1614,1616826354777767958),(1615,1121527164602957950),(1616,4686036008451348815904),(1617,9372080983420290474079),(1618,9445881514501657575622),(1619,2941239),(1620,130857387729111),(1621,14093884496544365264951),(1622,17114800369),(1623,4686036008451482845213),(1624,139654890217658),(1625,15237582630764162039870),(1626,1932061833804546056),(1627,1400637077774827528),(1628,1896033036785582088),(1629,103366442524835),(1630,828759099802173573),(1631,38825129559574344707721234465485113576522139844649),(1632,114362498031749),(1633,132504439890053),(1634,4624854909797813294788254985568404),(1635,4686036008451013083165),(1636,4686036000204675874845),(1637,122060220588167),(1638,1148554810150936802),(1639,8523395679379461947524),(1640,14093884498194169970782),(1641,8523413684433464918150),(1642,940927526516756041474427551764),(1643,626461136084909589234153734276),(1644,933445177517486532621052477519),(1645,70728949664524332602507421),(1646,4685968442361504858143),(1647,1925220),(1648,16711606453),(1649,579423948211471653439678988439),(1650,1157563659545428159),(1651,139104932864184),(1652,15385147574504980783164),(1653,140204444491960),(1654,125909249106053),(1655,8855464068462723014696),(1656,1724948484660822076),(1657,111225344855152483302244369),(1658,14093884491596093440062),(1659,14093884491596093464607),(1660,1040455773166313607),(1661,129757876101316),(1662,52896666541324006669254792),(1663,14430027926),(1664,815243901531111464),(1665,936857587298771077),(1666,69520245219352135872135336),(1667,9408843898517549547550),(1668,1121527164602982497),(1669,127008023118020),(1670,1035925232349929606),(1671,13245334269154263154750),(1672,118210789040263),(1673,107598678099293235598630948),(1674,14020966716627279519776),(1675,1126026915805282482),(1676,563012082606710825),(1677,4686036008451348815901),(1678,7268863942938726662278),(1679,1711436585663037493),(1680,2576175538829538201555900735758372),(1681,1076486769141743812),(1682,130857387704527),(1683,140203236540623),(1684,9445881521099398504670),(1685,9445881516150522241214),(1686,8707894651362471149736),(1687,13872496543863466139689),(1688,15369650324),(1689,9445881507353287975057),(1690,1873563973359403112),(1691,140754199961769),(1692,1121496924677243037),(1693,1396180210076278806),(1694,127008023019656),(1695,1396163717401862197),(1696,99516138307731),(1697,15504023716),(1698,1925349),(1699,2924853),(1700,118211594543254),(1701,2474746160557239841457292339200020),(1702,16980582625),(1703,15772475527),(1704,14094540948),(1705,35665599345142918205931542),(1706,1441185968370745361),(1707,127008023093384),(1708,1720444885033271351),(1709,8634116682269236576424),(1710,16712081633),(1711,125909249466501),(1712,11437553347727475515423),(1713,17114800353),(1714,981889732597473426),(1715,999917328669073543),(1716,14899929223),(1717,2393557084698662332589892580884502),(1718,37783101291044113601822773),(1719,1053966022494265479),(1720,139104327958556),(1721,1139542654636695573),(1722,968389381894496391),(1723,11437553347727475515414),(1724,131955221045360),(1725,1616862088905768998),(1726,15839568098),(1727,11363757332347545362452),(1728,11363716796102272589844),(1729,15369691284),(1730,175926021685277),(1731,175930249560093),(1732,11363716799950899027988),(1733,11437445230550092947487),(1734,175925887426591),(1735,15503909014),(1736,77380144857966262831538351),(1737,15369142419),(1738,127008962543780),(1739,89469181652578694911565862),(1740,20771479616327491572077834781940203566),(1741,14094316844858177626215),(1742,132504305672328),(1743,309521584181342487388310724637),(1744,89464348038150891925479432),(1745,129203085680661),(1746,129207046168757),(1747,616566079173800146065191190732),(1748,129207985668264),(1749,138554236182581),(1750,175930383663135),(1751,129207045185591),(1752,1148547112696996030),(1753,855785096552554662),(1754,968383333439651989),(1755,129200737296487)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2737666,get4 s2737666 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2737666 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4842108dab05e9 0x268435782d70622 0x276c53088cf085e 0x65c1e287bd0f7e) (w 0x15a44d682cd10e6 0x26c41d889b90556 0x2f9449386a504d6 0x1eb61c888ce8ad3)) (q (w 0x26542c982330d89 0xec44dc87ad0ad2 0x176c2eb826b1362 0xec6259897684d7) (w 0x1a6439689870922 0x36a436282fd0d7e 0x176c2eb85dd0b26 0x95412782d10556))) (q (q (w 0x261c24884628ad3 0xaac19a86bf0e5a 0xc2c12a824f05a2 0x12463628569121a) (w 0x15a616c82db1791 0x1e2c1798c630442 0x1efc3e085ed14c2 0x16f40e083c715da)) (q (w 0x66436583630d46 0x36a44c389b5132a 0x25642e6872d0e4e 0x243421789a10556) (w 0x249c12a824f05a2 0x1b1419786bf10e7 0x12461358491127e 0x1abc0f98c371589)))) (q (q (q (w 0x20b453c88370f6e 0xfd43a187d6919f 0x7416f84d508ce 0x88418686fd007e) (w 0x35646d08ac5119e 0x1edc36581f30722 0x20b44f688370f1e 0x1abc2e1869b0d7a)) (q (w 0x2d7463d83d2807f 0xcaa26ac4151986 0x31f41748549076a 0x96612c8255021e) (w 0x2b441ff83e70fb1 0x13541ff82590fb2 0xfc49f86f911d2 0x12ac332872b136a))) (q (q (w 0xb442ec85d7059e 0x26c44c38255049e 0x2684135890d0922 0x28bc4ac82ab085e) (w 0x25da01fc4911362 0xfc24889b109d2 0xca4170833884b3 0x6641e243b58656)) (q (w 0x13a634e8cde89ab 0xe4449f81150769 0x22e40cc83c5070a 0x1af441b87c7155a) (w 0x1abc155825909d2 0x2684135890d0b86 0xfc24889b1085e 0x12ac3928664807f))))) (q (q (q (q (w 0x261a12cc5d70bb2 0x26e412c83b589de 0x9ac16782d1007e 0x199212cc255049e) (w 0x9644d887210952 0xb3c168803f1372 0x9542ec824f04d6 0x1a7435e403f8bae)) (q (w 0x36bc275897684b3 0x7243bf8794859f 0x1cae2a787188923 0x1ef46d0812b0789) (w 0xc343d989db1642 0x13b44d8477f83e6 0x13c11782108faf 0x83c02c8d10845f))) (q (q (w 0x1646ba48cf8422 0x225e5ae889680b3 0x10bc4d086a90d79 0xfc42b68a79105a) (w 0x265402c8213112e 0x12cc2748db71a8a 0xfc11781eb1342 0x8be5178255085e)) (q (w 0x291a274c79b102d 0x1b144d848178c1e 0xcbc4394897845e 0x26c439089b9112e) (w 0x83c12782d1045e 0x10bc01f825504d6 0x8bc35f89b0807f 0x175c2c9403f807e)))) (q (q (q (w 0x201c5c7420f8bb6 0x353c106422f95aa 0x176c12a85d90b62 0x9565408d3e849f) (w 0xc346cb810308c5 0x1ef43e089db0f16 0x9ae15d8199078a 0x261a217c6cb0dcd)) (q (w 0x201e35f872909d6 0xbf4486820f08c5 0x1a6439489870666 0x177440389770966) (w 0x21ce35f86c50bb6 0xe4428e8da315c5 0x225e21c82d5127e 0x1f6453683e71781))) (q (q (w 0x225c1988afd121a 0x351461289950d4a 0x1a640cc8727135a 0x177440389770966) (w 0x1dac45c86c50bb6 0x249c38d89b90872 0x1afc394898710e6 0xc4405e81ca8873)) (q (w 0x7e416b8acb05ea 0xd8c5668af10126 0x1d343db86cb0d46 0x278c42789df10ae) (w 0x7ac56640bd8722 0x17645dd85b1127e 0x2bd448641cb8bb6 0x261c403c6c50666)))))) (q (q (q (q (q (w 0x21ce35f85810e46 0x3644ed8bc71835 0x1b3c3de81c7038a 0x2bac1e08ae115c6) (w 0xb5c27589771b5e 0x252c4868331127e 0x1784439892706c6 0x26d44ac85cd0d42)) (q (w 0x33344d086c50872 0x1c844d685db0bb2 0x1afc39189870332 0x7cc167826a8b9b) (w 0xccc49f890d0b82 0x33344d086c5065e 0x1c8c4c385db0bb2 0x9ae35f8721135a))) (q (q (w 0x24fc16b82cf15c1 0x36a435183630662 0x83c0dd826b124e 0x261c0cc85cd132a) (w 0x1b1421c89b50e46 0x328449f426b8d7e 0x1ea43fb856a859f 0x2d040e0852305e6)) (q (w 0xb3c1988115121a 0x25dc259869905aa 0xd8c3b588b909d6 0x16043508807124e) (w 0x6644da86c50bba 0x19a424189b90bb6 0x9ac21c85670e66 0x175c2ec803f0d7e)))) (q (q (q (w 0x1a6427583b0859f 0x176c36285dd05fa 0xbf61678995041e 0x24fc3d682d715c1) (w 0x36a435183630662 0x83c0dd82fd124e 0x26d40cc82cf132a 0x9ac4dc86c50872)) (q (w 0x268415d8456859f 0x93c48686b30722 0x26d41978333127e 0x9ac4dc86c50872) (w 0xb3c4c3872d135a 0x2f44d042fd8d7e 0x24fc0e583b18d66 0x243442483310f6e))) (q (q (w 0x249c1b1878d0126 0x1b2c362895905fa 0x10e44da826b1372 0xb3c4c3872d135a) (w 0xaec69041cb8d7e 0x93c48683911342 0x26d41978333127e 0x9ac4dc86c50872)) (q (w 0xb3c4c3872d135a 0x265410781bb0d7e 0x16c41d8424f8396 0x36a41988229127e) (w 0x2654107824f124e 0x261c39689ad0396 0x1b1413589b9059e 0x176435f8439136a))))) (q (q (q (q (w 0x32fa0e5c9590bb6 0x210c4228a791002 0x2d92107c57b107a 0x214c049864d076e) (w 0x29e440689df1032 0x1b2c30585e11012 0x9ae29187f4849f 0xb3e0e086a505e5)) (q (w 0x2f217ec3910fa5 0x304404940bd8d5e 0x278c53483be8763 0x36460d43b78d5e) (w 0x14ac30a86fa8873 0x16066d2893e8a57 0x17360df82b3044d 0x176433484a50769))) (q (q (w 0x72c4d8803f0bae 0xba40858b32876b 0xed44d645d7896e 0x18561c58c6e876b) (w 0x35144ca85e10869 0x1a6c33b882f13be 0x72c4d8890d0d4e 0xed44c38511136a)) (q (w 0x1e540f8873c886b 0x1bee15d865283e3 0x72c4d884ef0869 0x1eb615d83be886b) (w 0x249a395c3ad0e55 0xaec68c877f0b02 0x322407983851342 0x12cc27089950e32)))) (q (q (q (w 0x13b44bb8d450a8e 0x24342e585d90bba 0x14444da84351372 0x261c0e589b1076a) (w 0x10d60e589b109de 0x16fc2c0cbbb1341 0x1f4e0e587d68eff 0xed40e5877f1361)) (q (w 0x15245a0477f886a 0x14444c347d7822a 0xcb44e74807936a 0x225e1308a4690e7) (w 0x1cae2ec85dd0e55 0x1602474c6cb141d 0x1af441689ed141e 0x36c44dc86a70d96))) (q (q (w 0x1a6c4c38435070a 0x72c4d883b5100e 0x16063bf87d312ee 0x1a6c3538a0913a5) (w 0xc7465e87d8921b 0x36c45c98c7d0642 0x324448689b90a8e 0xfc3bf85810966)) (q (w 0x26c44038987086a 0xfe3e989770396 0x24fc3e98daf12ed 0x28244744435807e) (w 0xc4416a86988b03 0x17742598b4101e6 0x72c4d886ad0bb6 0x16fc62989a08bbb))))))) (q (q (q (q (q (q (w 0x72c4d885db0bb2 0x1edc2a385dc8bb3 0x1af448688371372 0x24fc35684350bb2) (w 0x1a6c3e98977007e 0x72c4d88987100e 0x1d4c3ca403f876a 0x13bc01f443580d2)) (q (w 0x2fe201fc1cb1362 0x171466f45d98332 0x26c427788068bb7 0x179c372477f8396) (w 0x1f6641789df0fa7 0x201e0e58a2f1361 0x369449f8daf0bb9 0x20dc3db803f0a46))) (q (q (w 0x1dfc34d86a70d7a 0x252e40381cb1362 0x17724accda5100d 0x1ab435e88370f6e) (w 0x36c41c28959127e 0xfc291894b1372 0x72c4d8877f0d36 0x1ba201fc807130e)) (q (w 0x72c4d8877f0d36 0x20bc4ef83630bbb 0x1a6c35386cb0d7a 0x249c0e589b10efe) (w 0x19ec2ee494b807e 0x1f044ef8a710d7a 0x72c4d8869b0f7e 0xfc493877f06c6)))) (q (q (q (w 0x24fc094887e8bbb 0xf040c288b90e56 0x36c41c283630bba 0xfc493894b1372) (w 0x26c43bf8987100e 0xe2c3cc403f8396 0x13bc01f45dd872a 0xed42ed81cb1362)) (q (w 0x2d9201fc1cb1362 0x7ac2d341cb96e2 0x169e0f5830c876b 0x1cf22edc6810b45) (w 0xa4c2d141098212 0x121c52342918522 0x6fc3cc4187830e 0x117c32844878f2e))) (q (q (w 0x153c38f445f88d6 0x227c5a3887c88d7 0x119c30d471f910e 0x1c9438b44678ada) (w 0x17b4373456d875a 0x1dfe36786e68e57 0x201e0e0836105e1 0x22e61af81c505e1)) (q (w 0x2e3a395c3670e55 0x129420a4927842e 0x252e1ad877e927f 0x26ca4acc20b0b65) (w 0xbc24bbc5cf15b2 0x30324c3c1bd06be 0x25c02d49958da6 0x26862f8859880b7))))) (q (q (q (q (w 0x26b61c483930f29 0xc8a029c0530421 0x8924d8c1b7036a 0x41406049b580ba) (w 0x96e01f825a8183 0x2b3a4dcc03f1575 0xfc1b94a2f807e 0x2a0601f8ab486e7)) (q (w 0x2b920cfc03f033d 0xfc50a4aad807e 0xd3e01f834e942b 0xdd2533c03f14cd) (w 0xfc5c34375807e 0x256e01f895a956b 0x42005c03f0015 0xfc00a4011807e))) (q (q (w 0x2aee01f8cda802b 0x31da565c03f19c5 0xfc5c64acd807e 0x2b5601f8d5a959f) (w 0x35ba1e6c03f0799 0xfc5824ae5807e 0x1b3c16e8826807f 0x2c160058838904f)) (q (w 0x2082599c38d0f31 0x1fa25c3c00b002a 0x2b940058b8d802a 0x2ee25ddc49d0926) (w 0x2c125e0c49d0926 0x164a582c0150022 0x1f825e4c1d30bea 0x16225f2c00b002a)))) (q (q (q (w 0xebc12d4bf98af6 0x30360428038875f 0x2e32608c68505e5 0x1e625c6c00b0022) (w 0x220a61bc35706be 0x30443744c7786d2 0x21660cb8858997b 0x32fe0db81b30609)) (q (w 0xeac533837314a5 0xb0c164825a94a7 0x4f609e825a9987 0x336e1d483a304b5) (w 0x5a66fc609140d 0x338e00580150022 0xbca147c28f0785 0x2f921e1c35f038a))) (q (q (w 0x445c34be58022 0x28865108828970f 0x20aa690c38502ed 0x28826a2c10b0222) (w 0x184c37e4a2187b2 0x336c39f825a8c27 0x353e1d1834e8e7f 0x356e088810b12c9)) (q (w 0x1cca6b7c10b002d 0xdd45514d758cc6 0x74c2ff4d978606 0x27f64fe80928bff) (w 0xb8a6d0c6230b61 0x246a171c25b15d2 0x182c5b84da38a9a 0x2d8e15e8b6296e3)))))) (q (q (q (q (q (w 0x107a583cb07167d 0x1f1c4124da587b6 0x36ae3d783109b53 0x31ba6d7c25f0c99) (w 0xa9636982dd054a 0xc44369c6850df9 0x183c0fb85a29b63 0x36662f38d989b6f)) (q (w 0x36e628385150029 0x36ee32984610c99 0x36f62f983e10b31 0x36fe2a0854b1235) (w 0x368612d803f1b41 0x106c20f846f0815 0x7641f485989b83 0x26b639e89ac9b87))) (q (q (w 0x24ea6e2c3a90655 0xf126e3c6b50d72 0x2cca6e4c19b057a 0xe5c67a4b33870e) (w 0x11ec23f83b29b97 0x17244c0447f8c5e 0x2dfc6774dcd920a 0x220c2e5889896ff)) (q (w 0x26242e2898099df 0xfa40ec8d949b9f 0x17f61f085fc9ba3 0x2ee26e9c78b044d) (w 0x212a6eac61f0c42 0x1884692484b858a 0x2fe62de8bf89a4b 0x2c7a6ebc6290cc9)))) (q (q (q (w 0x2a7c1e08b1f94d2 0x140f14dd98722 0xe9e1d383ae9bb7 0xb421d7cb6f1a25) (w 0xa6e05c80b30536 0x37125b7c67f1571 0x275c37d4dc58412 0x377e3168b689bbb)) (q (w 0x29b240bc60d102d 0x2c7c5714de1831a 0xe4451282f4963f 0x16f452a4de385ae) (w 0x2ff63588bfc94ab 0x33425b0c6b916c1 0x1a6c56c4de58d4e 0x35de3598d7695b3))) (q (q (w 0x19da6c4c69f1b11 0x1a9406d46778d36 0x379e2df8b9481b7 0x93a22bc6af08ad) (w 0x1abc4f1424f8b72 0x2bce3518af293c7 0x14aa060c2df0181 0x1a941e1452b8d5e)) (q (w 0xb8e1b982e28787 0x2cfa68fc6a31a3d 0x1adc6db4b3f8d42 0x28be65f8a2e9b6f) (w 0x294a134c6a304d1 0x18ac23f4a53865a 0x36662e78d9888ff 0x2ad240bc5d1102d))))) (q (q (q (q (w 0x16f41174ab5997e 0x365e65f8d96845f 0xeba152c3990549 0x170410743998b72) (w 0xebe61a8444841f 0xa92060c4b10181 0x1a1c58142a58d66 0x182c67a896d10ae)) (q (w 0x1254314866c888b 0x150e2a18da28963 0x18a666d8b830e7d 0x2e7a39fc4551451) (w 0x8824b6c55d0c56 0x13a430e4a298b82 0x4fe09f817289d3 0xf0230ec1bb1ba5))) (q (q (w 0x134431f4b03963e 0x21443db880b1aee 0x329c6bb4b1f90ae 0x33d426684cf0b42) (w 0x15ec30585b9163e 0x327442f4b1f8722 0x15ec4d24b8383e6 0x24142e18982993b)) (q (w 0x24142e58988994f 0x24842dd89229b47 0x28de51b89829ba7 0x6e447c861f0b61) (w 0x2c1ec4de9836a 0x248a6f5c011002a 0xba6f6c9290b7e 0x1a9445c82f1038e)))) (q (q (q (w 0x1e9653087a49bdf 0x26646f8cd4d1301 0x26ec6a689889be7 0x1bfc3098bfe9beb) (w 0x178c34282d90772 0x27b44c382f705e2 0x1e243c38a610f4a 0x14444c545e3844e)) (q (w 0x223a3d2c4210c27 0x37de1b089878a3a 0x4ac2f14df994da 0x26144a686b11bf2) (w 0x7042e38729131e 0x1afc50b82bb0d4a 0x13ac3d28df51be6 0x24122f1c4eb0c26))) (q (q (w 0x247a3d2c9111a9a 0x178c4958df39a9a 0x16422f1c4eb0f4a 0x15f41f286bf0de2) (w 0x184a2f1c5e30f4b 0x178e2f18df589d6 0x37e6284851917c9 0x1004088806b00b5)) (q (w 0x6d4193405b8416 0x13b42f14dfb836e 0x37f604d81768bc7 0x91c1d04dff8a9a) (w 0xa6614c825a8743 0x178c2758bbd1315 0x178c27589368bc7 0x133e267812c8bc7)))))))) (q (q (q (q (q (q (q (w 0x338a2f1c5110bc5 0x380628e85090a32 0x37ba2f1c4ed0bc5 0x1e62701c3950772) (w 0x107a1acc35906ca 0x381e1f28e05894e 0x1bfa704c0e51071 0x37d237fc7b710ae)) (q (w 0x61412a4df589da 0x6344c34e0b871e 0x383e35f87291c1b 0xe447078df704a9) (w 0x1afc50b8729131e 0x178e27585e31bea 0x383e6a684eb123d 0x178e27685e31256))) (q (q (w 0x262a643c6a5190d 0xc2c18d4e1189d6 0x3856276889a9c27 0x10ec008801507a5) (w 0x261a70bc3ef07d6 0x3746fa84eb1a9a 0xe2c5e545e38bc6 0x383a70cc3c70782)) (q (w 0x2c122f1cdf50bc6 0x2ca6fac5090a32 0x2182018c0310056 0x243a430c2bb057a) (w 0x2ca70dc8611736 0x11cc0084e1d812e 0x1e6c63c4e1f8896 0x289651282ce98f3)))) (q (q (q (w 0x17c41f289311a61 0x36e07080da9263 0x6e421d84b50d31 0x351c17840e1836e) (w 0x34a62a08d289a8f 0x1e02710c4950839 0x3622711c5090a32 0x30c0784d8981ba)) (q (w 0x287650e8d3e9c4b 0xf1269fc43b07ad 0x26c0164e27855a 0x389e1ca8e26805b) (w 0x96a714c3df0f01 0x351419542c5858a 0x38ae1c28391126e 0xb42716c09b02e9))) (q (q (w 0x32ec46442d184e6 0x38be0c6888e9977 0xf1c1e082b71665 0x2e5e5cb864c9c63) (w 0xd961b282b3078d 0x38ce250849717c9 0x38d625084971771 0x2ff271bc6930b2d)) (q (w 0x4140844bfd8c16 0x42624b83d0820b 0xf463cb8c371c61 0xf5a20cc3e50831) (w 0x6e45534e398016 0x40c6bb4e3b8366 0xd6606b83589c7b 0x38fe20f80510829))))) (q (q (q (q (w 0x304a720c1110655 0x2ccc3ca8003020a 0x127c0054105870e 0x37c0014e43892a) (w 0x391e11b841e9c8b 0x3902724c497082d 0xcb46d94e418416 0x37746894db3840a)) (q (w 0x1d043cf4ddd8b7a 0xe4447e4e4b857e 0x222c58e4e4d922a 0x2c761b18aea9117) (w 0x1c844d98b2b1355 0x2cae2ea85cf0e36 0x2e4a727c5471911 0x1c2c35f4b938966))) (q (q (w 0x1afa728cc891886 0x66467089251656 0x13bc4d78bbd1216 0x1af2729c9b7127a) (w 0xf9c56548319062 0x332c1fb8e558fbe 0x239c2598b41035a 0x394c4c2854718fa)) (q (w 0x6b64db893d12ea 0x4400580150fbd 0x395e25984de9ca7 0x1f7a72cc3631249) (w 0x332c1fb8c7d08fa 0x39763108bac9cb7 0x24f44ba84931cb5 0x395c6b48e549cb7)))) (q (q (q (w 0x395647384b31682 0x39661aa8b151cb1 0x24f44ba8c7d1ca9 0x14647294e559cb6) (w 0x6141cb8b1c9ca7 0x292c52487de963b 0x3964492889505c2 0x238c594835506d2)) (q (w 0x242c3e389df0662 0x1c0415d8857109e 0x26ac0c283970e06 0x17442ea85cf0e5a) (w 0x292672989b30d7e 0x379442789df12ed 0x26cc52489af0d36 0x14fc45b85d11ca6))) (q (q (w 0x395429185490a8a 0x22de49e8975035a 0x25de08781170fbd 0x261467084ef135d) (w 0x22dc27789849493 0x394e1cb87009497 0x7045038a7b1869 0x30d62e886a50b7a)) (q (w 0x395615d85c11485 0xae443880711b39 0x26ac39389b315da 0x264c1f48e550d7e) (w 0x1b14198890b186a 0x174c2e885d50b9e 0x267c35783f10332 0x86c381487187fa)))))) (q (q (q (q (q (w 0xcac19883851216 0x16a42d081eb064e 0x148c62888511016 0x25dc3ef82e918fa) (w 0xffc4cf86af10e2 0x174c2e883f107fa 0x277c372421b8332 0x137c2918c51109e)) (q (w 0x1a8c10d85d50b9e 0x11c468145cf8966 0xf9c284800b098e 0x324426f87df0a32) (w 0x2d742e789b30966 0x11ec64d421b8436 0x32246c78c43022a 0x26bc10d86af133e))) (q (q (w 0x261452489251496 0x25d40d686f9116e 0x31f420541ad927a 0x9c21984f5086e) (w 0x105420f852100a2 0x6e4349865d1a62 0x350c5538dbd0b32 0x17cc290421b87ca)) (q (w 0x34c434984b50b22 0x18e43c245cf87ca 0x174e1248429093e 0x1e1425481a7013d) (w 0x148421984f50c72 0x8441958b4f0ba6 0x31412485f519f6 0x78c00682e90186)))) (q (q (q (w 0xcd410d803301e2 0x173c1f287210d8a 0x2d0468b840a813f 0x148421984f509f2) (w 0xf5425b80c3018e 0x105420f807300a2 0x173c1f2865d0be6 0x138210dce3b0e5a)) (q (w 0x127c00a840b09ea 0x30c20d841f08de 0x1b140788237001a 0x16442cc869303ae) (w 0xf9410d8dc319f6 0x27a0ebc72d0b9e 0xf942cc86c505fe 0x27e0eb872d0b9e))) (q (q (w 0x75e3cd8bd30ad5 0x7c210dc52d0ad5 0x177c59441f183da 0x263439689bc8b9f) (w 0x1bf43208b2890e3 0x1e843a689ed1092 0x1a8c16b82f51bc6 0x164a45bc6b30d96)) (q (w 0x8842d181bb0af2 0x202110cb21101a 0x171c32644498892 0x3fc18949778bc2) (w 0x267e3598d609327 0x16c2327cda90c9d 0x6e434c4a49863e 0x271c4a34a4b836e))))) (q (q (q (q (w 0x61442d49c79182 0x13b446b485b832e 0x2d3e3ff8c4e9643 0x332c63e847d07ad) (w 0x151424983f7035e 0xf4c566893e986b 0x4400a800b10aa 0x332e34984de98a3)) (q (w 0x1bb2681c5490231 0x1662375c6eb0ce6 0x43c1e946ed87ca 0xdbc6c44d61822e) (w 0xf0451d8d3a9b13 0x2ffa51dc3911542 0x1e526cec36706b6 0x2eaa68acd15184e))) (q (q (w 0x249c2c44bab9666 0x213c42887ff1016 0x15ec474860b0706 0x3542493c5e10d42) (w 0x5041c04da98d2e 0x5541a283808283 0xf541eb84de82ab 0xe4436583b0868b)) (q (w 0x200430086bc8763 0x34d2300c69d14e2 0x23ac37387ff0cf6 0x180630088430d3a) (w 0x1ef25eac48b17a9 0xd843b54c019802 0x1e361b7878c9a6b 0xefa6f1c3630ed5)))) (q (q (q (w 0xaec1db4e5586c6 0x396e061811a9cb3 0x166272fc1971685 0xbd40dd86850b9e) (w 0x28722e7c36305e2 0x118c4814a1d85ae 0x6d40dc85b29cc3 0x235e46b83fd1cc7)) (q (w 0x39962ab85511609 0x292a733c4ed1239 0x282437e4e698966 0x39ae34d86cb0d4e) (w 0x39a2736ca75151d 0x1fac29d4e698daa 0x38636d80e08a77 0x335a2c2c5850dd5))) (q (q (w 0x3c004801307ee 0x154c2ac843a8fd7 0x39be54188c299af 0x296a738c5bd124d) (w 0x164c30281b90366 0x208463388a294b7 0x6dc0098391072e 0xe140da800f0012)) (q (w 0x6cc1258a5a9ce7 0x10b40704a5b8372 0x118c3f040e18866 0x11540788597140a) (w 0x1b844ec843b0a36 0x12cc2638a4b09f2 0x2400984eb102a 0x95c0dc81b3001e))))))) (q (q (q (q (q (q (w 0x39d627789648b2f 0x3c00480130b2e 0x313c53d863e8b2f 0x137c41483f10b72) (w 0x23e437084ff1912 0x95c00780090026 0x23d42f086a10966 0x2764070843a94f7)) (q (w 0x12cc3f18a4b14f6 0x13ac40a83df07ca 0x24009859707b6 0x182c46c40e1801e) (w 0x1f8441482bb0b2f 0x46423d8bbd0b5e 0x1b5c66b843b115a 0x292c47c84e309be))) (q (q (w 0x14642598e690fd6 0x2400984eb102a 0x39d407081b9001e 0x38600780090026) (w 0x1fae2d187ef0b41 0x398a3f7c51301e1 0x94431d872314be 0x94635f80e111b6)) (q (w 0x32ec18280ed0701 0x95c0d981b70496 0x9442d841b79192 0x2c22125c1b9036a) (w 0x144c00b8369031a 0x6dc19987e10576 0x2400980e111b6 0x23d435085e1001e)))) (q (q (q (w 0x1b6c5d0401785de 0x1b2c4fe864c836f 0x9462f085b90c16 0x7ec4f6838518dd) (w 0x12c41e83311362 0x24c4108289056e 0x2f44208251140e 0x93c30586af0d96)) (q (w 0x20a42dc88e711a2 0x346446283630496 0x92e00780090026 0x236c1258d6311f1) (w 0x23d400b883901c2 0x5e00780090026 0x237a125c0f30259 0x353431d801714b6))) (q (q (w 0x259200bc0e111b6 0x2400b828989da 0x10ea00bc00f0026 0x236c2878503035e) (w 0x5c40a84b301c2 0x5e0048013001e 0x38615e8197078d 0x234628785030875)) (q (w 0x20a2314c1150c51 0x237e0f585b78b6e 0x39aa473c5470689 0xd124fec5bf0c16) (w 0x6144564a5b802e 0x1e0252dca5b0a92 0x10c421b8a5b0332 0x239a52dc0170856))))) (q (q (q (q (w 0x34dc08c48e7802e 0x13bc3c04a7b89c6 0x2e8603a841a9613 0x156c637c3190231) (w 0x32ee26f84e31426 0x10ac21888e71611 0x246a584c017086e 0xf6434c8b091976)) (q (w 0x10ac21883d5086e 0x32ee36a801707ae 0x335e16b83631aa5 0x131c06a8b2f15c5) (w 0xd8c1e087bf13be 0xb840a54d378d46 0x20e408c814b968a 0x137c271855b1a6e))) (q (q (w 0x296c1eb83d507a6 0x2c2448d8cbb0fd2 0x5c21584370862 0x22b42ad83449613) (w 0x2c2400b8cbb871e 0x2ce61708b389a6f 0x34dc410814b1ce9 0x239c3c083d707aa)) (q (w 0x5c21b842b0862 0x34645408b268297 0x13bc48d8bbd0fc2 0x1e041e983d90c76) (w 0x10dc215843111ce 0x1b8c0a58839002e 0x52c65d88208297 0x1f820a5cb09002e)))) (q (q (q (w 0x31bc34c4a219442 0x138c48d855b1426 0x1fa436a84ef09be 0xf6447387810296) (w 0x10ac21883d5086e 0xd120a5c01707ae 0x10c421b85670ac6 0x16da473c14b002e)) (q (w 0xaec38186090c16 0x1ca453d831f0fc2 0xe5c52d83d919ce 0x138c0a587ed115a) (w 0xf541eb84df0a46 0x18242d745b7802e 0xaec53f87031052 0x284e00b83d507b2))) (q (q (w 0x1fa45098bbd0fc1 0x1e0426f85230b6e 0x10dc456839711ce 0xf5c215843107aa) (w 0x52c3f68a5b002e 0x5c1eb83d51856 0x33d430488de8b6f 0xf541ec87031196)) (q (w 0xf143de89ed002e 0x148c1a248cb8722 0x5c15d88cb11bf 0x20840a587ed14b6) (w 0x5c46f48e78b6e 0xaf45d0883a91bf 0x239c3f088df1196 0xf541e985b71042)))))) (q (q (q (q (q (w 0x52c3f68a5b002e 0x138c68187808b6f 0xf5421b84ef09be 0x5c1eb842b0862) (w 0x232e18585b712ca 0x24342e585bf1441 0x144445687e9072e 0x138c3c08523022a)) (q (w 0x232c41084ef09be 0xf5421b85b712ca 0x5c1eb842b0862 0x18da0a5c14b0fda) (w 0x16de2d985af0546 0x3042465c79d0fd5 0x1a94579836d038a 0x52c2768c8091bf))) (q (q (w 0x5c21b842b0862 0x284e275878091cf 0x10ac218814b1902 0x12b2510c017086e) (w 0x296e20a841b00ea 0xf4c26387ef1441 0x1fbe00b82ef07ae 0x28cc20a857114b5)) (q (w 0x10c41ea83d30c76 0x1fbc41c80170856 0x10dc0a58c810512 0xa2600b842b0862) (w 0x7ac0f985b31051 0x10fc37d4a2187b2 0x161c0df8565102e 0x1ffc5e2880d103e)))) (q (q (q (w 0x17841e487af0f66 0x70c0824a338d42 0xaec1c68b25037e 0xf243ef8b61061e) (w 0x28840a58c810d72 0xc2c66988290fc2 0x10ac21884370512 0x28cc1ec801707aa)) (q (w 0x1a1434086cd0d9e 0x2a043f186a10bc2 0x1f8431d83d30dc6 0xa241858cd31052) (w 0xf6400b83d50856 0x209c2698312820b 0x2d84001879905ba 0x16241f981bf0386))) (q (q (w 0x29e4400860f0b4a 0x20f4421820f0f6e 0x4142bd8b3f1092 0x1f7c5108cd31052) (w 0xa243f083d50792 0x2a043f186a10bc2 0x18ec1ec83d30dc6 0x52c64086b90616)) (q (w 0x5c21b842b0862 0x16bc5ba86c0820b 0x5440ba811a861f 0x924150838102ae) (w 0x1c2419283231a0a 0xc3c0a586c30e0e 0xf4c54089e90dc2 0xb8434c82890c76))))) (q (q (q (q (w 0x10dc3f78839065e 0x5c1ea83d70856 0x6ec5598b1907b2 0x1b8418788291a26) (w 0x2cfc421880113d2 0xcbc17086990d92 0x178435081051042 0x239c48d8a810fc6)) (q (w 0xf541e983d90c76 0x10ac218843707ae 0xa243f78839002e 0x144450941058dc6) (w 0x52c64081050fd2 0x5c2158431086e 0x334c59c85b6820b 0x170459388291502))) (q (q (w 0xa243f081050b8e 0xf6431d87ef1072 0x10c41ea83d3086e 0x41600b83d70856) (w 0x2a0208dc185175d 0x55e20a815195b6 0xa2622f86111bc9 0x1f1c2bd8291051d)) (q (w 0xa3e4168a79106e 0xa462bd82910bf1 0xa8642a800b0209 0xc3e24e8ae5002a) (w 0x16621c0c06b1c39 0x26741f2841f17e2 0x1e2c37585df0bc2 0xd4c3df87c113be)))) (q (q (q (w 0x1cb44df82bb0b82 0x1baa1e4c6bf122a 0x26a2269c7bf13be 0xda40c683f90792) (w 0x143c44f8bc11772 0xd4a1e4c5130a06 0x1b0637585f9941a 0x32f2383c369031a)) (q (w 0x2cbc167470993be 0x2d0a3efca6113be 0x298438447e38336 0x1fbe275898e8e13) (w 0x209e4e18a05125d 0x13ac4bf8d8308c5 0x1b1449782ff122a 0x227a414c9c3104e))) (q (q (w 0x239e2f085130e0e 0xf942b883c90829 0x1cb44df88e7133a 0x24546a686bf138a) (w 0x270c4138829131e 0x11f41f281e6904f 0x140c5e083c9082a 0xf261778511138a)) (q (w 0x1122414c3531621 0x27c3ab81e70032 0xab44df833f0e82 0xd4c1e086e30bbe) (w 0x347c72f83c706ca 0xbbc4db86bf1052 0x212453087bf122a 0x1d2c0a7814d0e9a))))))))) (q (q (q (q (q (q (q (q (w 0xd840dd82f10f52 0x3741e4898f0332 0x33040f349e9913e 0x13ac4bf83f7079e) (w 0x397c4df887b0952 0xd8c38487bf06a6 0x146c4e28bb90d46 0x6644f4851d0a16)) (q (w 0x263c48a82ef0376 0x25420f3c9c30792 0x28a21e4cd3107ca 0x154c34549e98576) (w 0x1a8c1b18ae09427 0x28a615d8e549443 0x251c52082d71441 0x263c70381e89443))) (q (q (w 0x9ec2b880b89467 0x38443d81a11466 0x251c55e8a610f7e 0x6ec19882370466) (w 0x1a8c39689bf05de 0x263c39489c506c6 0x1a1404942338d7e 0x1d3442282f304f7)) (q (w 0x1784689880502fe 0x212468f4a338d46 0x26743a68a7b8bc2 0x8cc4a381d9157a) (w 0x1a8c1b186c50662 0x1cb439489bf138a 0x8ce35f81bb131e 0x13f4559c4eb12fd)))) (q (q (q (w 0x79c11980370066 0x284a56dc9c3104e 0x1fb45dc8af3821a 0x12cc6128519181e) (w 0x1ccc56d84eb12fe 0x1afc11985670c76 0x2b6e4e1882703ce 0x2c2608681130fd9)) (q (w 0x131a588c4b3144e 0xde25980370066 0x174c5a085531771 0x303c0f48b091622) (w 0x13ac4bf84b3006e 0x8cc1778adb137e 0x7a64e1882703ce 0x2ee256dcb091565))) (q (q (w 0x2d046a884f50ab2 0x113420f4b118966 0x15642a98bb91c2e 0x25fc3628b41046e) (w 0x7641198adb09d6 0x270c41381e703d2 0x8ce39986be83d3 0x2ef45104adb8c76)) (q (w 0x6ec28e89c5030a 0x2c9e46081e71386 0x2ef4460817d138d 0xd841788a610f7e) (w 0x2c9c44f80dd0376 0x270c41381e703d2 0x79e2878a8082fb 0x143c28181af1771))))) (q (q (q (q (w 0x13bc4c741e98966 0x209e0be81e983d2 0x138c27a84751c2d 0x137a593c4b3199e) (w 0x1392597c5af08f6 0x305259cc47708f6 0x142c0054b43821e 0x100c5ab4b618a36)) (q (w 0x2e86264846296af 0x2ebe259853f09c1 0x57a5f8c4f51771 0xbc2065c0c30196) (w 0x51a608c0dd06de 0x12dc377414789f6 0x3056276897e8ddf 0x1af20bec17d104e))) (q (q (w 0x6441e3482797ce 0x277c2e74be786d2 0x20dc417874d0b9f 0x211413d82f898df) (w 0x344c402817f0e9a 0x24fa13dc5e10d46 0x13bc4e142f987fa 0x1afa65ec6c51977)) (q (w 0x9c4e1841f0cba 0x137c5ad8e2509de 0x13d428584e1191a 0x36f447c83cf1772) (w 0x2a9c3498599098e 0x107a667c3e502fa 0x333c5594d038cba 0x32f41858334999f)))) (q (q (q (w 0x281a69bc21505de 0x182437483f10cf6 0xaac2548669082a 0xf1c1ed85df10f6) (w 0x212452a8bf91cbe 0x1d3453c817f0f7e 0x1a943d087a714c2 0x2fe62de83630382)) (q (w 0xf9c5dc8d611a91 0x227c2638d510a16 0x23e41788c1101aa 0x33045a14e078966) (w 0x310c513887b0cb2 0x1efc4d48e5f07fa 0x6647038a6117f2 0x108435f89c506c6))) (q (q (w 0x25fc25984ef1386 0x333c4ce81c109d6 0x306a5a1cd37128e 0x277c4d48bc7184e) (w 0x1efc2da81c513b6 0x11ec1188a210f7a 0x137c20e88c1138e 0x2ee45668495181e)) (q (w 0x354444f83e70a16 0x36406e80df098e 0x25ac4db88f901aa 0x27141b186a50966) (w 0x2ef44a382d70842 0x154c721847c938f 0x288627184df1612 0x8fc68a81eb1325)))))) (q (q (q (q (q (w 0x2a124c9c01900e6 0x31c44f86990d92 0x2c243f68b1101ca 0x26a42bf86b71326) (w 0x30941558a2107fa 0x1efc42488c1078e 0x1d341c7838d13b6 0xbd457187a114c2)) (q (w 0xd8c16b8199138e 0x10845de89c5128e 0x2d0c48a84ef1386 0x32f44b589b70d4a) (w 0x12cc667899d02fa 0x32ea4b5c4eb12fe 0x2e8448a49938666 0x25fc4b5892f1326))) (q (q (w 0x25ae65e8ccf09d6 0xf9469886930b29 0xcc06383d49327 0x63406e8ae2938f) (w 0x1a8c1c88a2185ae 0x1c946264b0986d2 0x2d0e53a86c09623 0x2e8621484330a41)) (q (w 0xaf45fcc07510c5 0x31361a983c711f6 0x138c02a823100ed 0x1b142da8693123a) (w 0x182451c87490bc6 0x229a02aca17125e 0x12dc51387db021a 0x178c41c8917123a)))) (q (q (q (w 0x23ec491806d177a 0x15432885c70b72 0x13bc4958a17125e 0x1ef43e189ed103e) (w 0xaf424780a10c76 0x2ef448b83911b92 0xf2c49085c711f6 0x285c497847d083a)) (q (w 0x32ee275891c80ab 0x23242848519159a 0xff42f1891c997b 0x107c0398cbc999f) (w 0x16e447d892107ca 0x15466789230b82 0x11bc28c84ac80ab 0x2d0465d4cbd8c76))) (q (q (w 0x14640618a5b08e2 0x1cc03688391b26 0x23ec49083e50836 0x18ec49185c10b72) (w 0x11c42564a5b8ace 0x247428c8c891a2b 0x18ec65e8a5b0bc6 0x342a52dc0a10ace)) (q (w 0x399c5398ded07ca 0x18ec52d80551256 0x2b341fb800a80ab 0x137c539c50914b7) (w 0x2324566c4b30a32 0x1545fc841e997b 0x16e447d892107ca 0xfe423789230b82))))) (q (q (q (q (w 0x15424b886297f3 0x248c2dc89210796 0x24742f18df517f2 0x32246f64055997a) (w 0x350c4914bf98c76 0x32f62e385c11242 0x1814124821300dd 0x18ec2b38055095a)) (q (w 0x2b2c48f4055800a 0x16e44908dc300aa 0x4646448c0f1246 0xcc44648b4109be) (w 0x113400280070d8a 0x12cc1f38073083e 0x106c27a8a5a800f 0x1cc20f844d000e))) (q (q (w 0x2c12003c8c907ce 0x15627a8471089a 0x16e4037c6ed1241 0x296c11b892308aa) (w 0x15420a841f07fa 0x2b2e36288c909ea 0x24bc30483910e05 0x2c3c2da82bd032e)) (q (w 0x1afc03a823110c6 0xff43628331122e 0x34dc02a841c9a6f 0x16e449183fd1a6f) (w 0x148c56583e51242 0x360c2dc89209597 0xd1464480c31246 0x370e4648d691682)))) (q (q (q (w 0x78c1f2827d19f5 0x170465e89211246 0x370c56588fb0b8e 0x32f61c883b69597) (w 0x35626e1c5031609 0x2b12678ca7519e2 0x1abc0f985c118d6 0x343c2b24ac58c16)) (q (w 0x134c5f34c6b8d5e 0x381e1cb8aa09a1f 0x29d457586851aa5 0x18fa70ec6a10bc2) (w 0x18ac2da4e55849e 0x39de50b892c9cd3 0x16d42f7831f122d 0x23641e286090f7a))) (q (q (w 0x39e607983970a5e 0x1e4c29286d1141d 0xcaa292c7d10f3a 0x16840f583f114de) (w 0x232c3ca47938b46 0x1acc5228c6a8f3b 0x159440787b703e6 0x29166a6892c9197)) (q (w 0x247a537c1151975 0x296c2714c6b9976 0x12cc28c8b410aa6 0x247c5378c6b1cf7) (w 0xcd449688c9148a 0x29be08a8e7a948b 0x247448f8e791b1d 0x24b42f18d4d199e))))))) (q (q (q (q (q (q (w 0x31ae0c28e77125e 0x31ac4918cf71be5 0xe5c1e287bd13da 0xaec52288a7030a) (w 0x24bc49684211252 0x1112522c8fb1cee 0x1704357839103e6 0x291652286c4888b)) (q (w 0xb742348b2d06e1 0x305c45081670c7e 0x1dec40583c117aa 0xac43de88190f6e) (w 0x17bc42b8851056e 0x3ec3ed88d90a5e 0xe4435989251232 0xdc62dc860b0332))) (q (q (w 0x1f6e2598c0f1be9 0x248c6678d371911 0x14bc210892906e2 0x2ef448b87db114e) (w 0x353448f8e77125e 0x106a1b8ca45125a 0x24841f2850914b6 0x3724431837100ea)) (q (w 0x3ec29785ef0f7a 0x247c1c887db114e 0x108428c8d4d1252 0x39dc497892d1192) (w 0xdc65228bbd122e 0xdc448e8e0f1259 0x1f6e00280f086e3 0x22862c38b130449)))) (q (q (q (w 0x29163db880b1591 0x2c12564c1150669 0x12cc2878b13835e 0x2aaa635cbf717ab) (w 0x23a44538857030a 0x2aae1b885230a92 0x336c1a281df0b25 0x67c5828693080a)) (q (w 0x2ebc0efc4e109ca 0x36b445381150a2a 0x31f43e385ab110a 0x245c49085df10ae) (w 0x1114493838311d2 0x170435783711192 0xd1647d82bb1246 0x45428a84f303bd))) (q (q (w 0x179c490853b18fa 0x25dc22f89170bbe 0x202c40f8ac50c9a 0x2464464885110a6) (w 0x13241b88567124a 0x248c2e0863b1472 0x229c1a288fb0576 0x139428a819e83bf)) (q (w 0xe141c88917022a 0x215c3db81de833f 0x248c1b8819f13c6 0x19d4547419f914e) (w 0x29e44ef81150f26 0x1ef43df8917070a 0x29d42d58cbd076e 0xdc4453819f110a))))) (q (q (q (q (w 0x1704357863b1472 0x67e47d82bb1246 0x67c0c2839714fd 0x23ec49183710576) (w 0x379c12f8d12833f 0x34420efc69d0bca 0x45448b43458812 0xede2dc8c4e8707)) (q (w 0xfc41fe863f1245 0x7c616e81f0880b 0x70e0e1837d18c5 0x1bf442b8a4510a1) (w 0x14943f5437d8d66 0x19ba222ca7913da 0xf7c582445f893e 0x12cc5ab82f917ee))) (q (q (w 0x14962878dc285f3 0xbe617c8dd3079e 0x1a62337c50f1609 0x31c27084ff89fe) (w 0x33434c46758186 0x131c27c8b270f27 0x19d62be84b30cea 0x1052493c5f319f5)) (q (w 0x291664483fd00aa 0x2fe45ab853f0cdd 0x247c17c89291bda 0x2b6217cc4b309de) (w 0x454273466f9062 0x2c9e277891e89cf 0x113428184931609 0x28462978a1097ef)))) (q (q (q (w 0x13bc5fbcbf7123d 0x2fe435f892a97f3 0x32ae1c88caa997b 0x2e743af8d990c31) (w 0x11b414a8c270dca 0x274c38086710d5e 0x1dec4ef89ed02d2 0x15ac3fd87f30fe2)) (q (w 0xa56365852f072e 0x2a02236c4eb17ed 0x34c41f286198d26 0x1fee2378e568fe3) (w 0xa5451d8383114d 0x221453a80f3032a 0x249448c850b1682 0x1ba1c1c4f306e2))) (q (q (w 0x192a037c5df0bc2 0x1f1c40f83c11732 0x1bc3758849108a 0x24bc3908929000e) (w 0xe0c01b8a751592 0x43421b850b0d8a 0x13e465e84831192 0x2c140cc868b1532)) (q (w 0x247422683710ff6 0x2fe44958bf708da 0x2ddc1e0406f80aa 0x13f44428a7501aa) (w 0x1fdc2b583710a16 0x212442387c70eea 0x24821c1c92b0332 0x1bac2ef85e10b32)))))) (q (q (q (q (q (w 0x13f453a8e250066 0x1c8449483830a16 0x1bc4538295125e 0x137c345840d01e6) (w 0x2c1427984f70332 0x32f4236891d0ff6 0x2fe4495837117ee 0x249448c8055089a)) (q (w 0x13bc49540558906 0x29e44f681ca80df 0x20c454741cb8c16 0x64a14ac69b0d4e) (w 0x282467a4193891e 0x11b66228c128707 0x2c12325c52f1ca5 0x20e2504c5530ab2))) (q (q (w 0x38845824a99821a 0x10525bbc8c914b6 0x2e6628c83e514b6 0x16825ceca5b09c9) (w 0xa8c2d94bf787e2 0x18c431b83fd0afa 0x24ac2888b268c63 0x257a5fcc6e306e2)) (q (w 0x26545b3495f8852 0x18942ab8c32932b 0x18a60ce862896cf 0xc9a609c40909c5) (w 0x1062613c2e9021e 0x298a20cc06d07f6 0xbe44864a638966 0x13c45ee809485f3)))) (q (q (q (w 0x1db43ea8137084a 0xd9c14687990eb6 0x2fa40b4816706d2 0x1dec1e083c518b2) (w 0x108c42b87bd0f6e 0xbe40c28d590bde 0x132449286b3073a 0x245c01d8bf9125a)) (q (w 0x44c45380f31922 0x12cc646852314c6 0xf7c02a8416812b 0x323404a892f1cca) (w 0x12cc1ff8a63009a 0x4de1ce890c812b 0x24b2146cb4f1035 0x31ac39942f997f2))) (q (q (w 0x1be41b886e30d7e 0x16840038aca884b 0x1edc40583110d0e 0xe44655885710a2) (w 0xfc40798bbd122e 0x12cc26f8b41033e 0x1afc39989290d96 0x28e437c83710dc6)) (q (w 0x1e21289230d5e 0x1ccc003853f17a9 0x1afc1b886e30df2 0xcac54a88ce800f) (w 0x31c57e8385177a 0x33c407888d5122e 0x137428d8027110a 0xf7c24f8415083e))))) (q (q (q (q (w 0x1b2c37184b31aa2 0x15fc35f872d123e 0x148c1b889210d42 0x3ac70440c7800e) (w 0x177c23d8668884b 0x15427a8c4f0ac6 0xaac21284c707b6 0x213c3e387ff1b5a)) (q (w 0x23544e9888510ae 0x31c50488a7072e 0x1be42598523012a 0x1c396891f0d96) (w 0x1a8449186af0d7e 0x296a063c3711242 0x1d6e2598d511192 0x1a641f380cd1071))) (q (q (w 0x12cc263875b09f2 0x2d046b48e570afe 0x15420f44f9818e 0x10947128035004e) (w 0x31c6b48b4109f2 0x32c1418606806b 0x8e423d81a50cd2 0x352460784df00ea)) (q (w 0x2c1452d8b7706aa 0x15428588391942 0x10946a884c707ce 0x245c1c888d5110a) (w 0x1b1447d8095177a 0x248435080350b7a 0x1b2c37184b31192 0x1cb448f819906e2)))) (q (q (q (w 0xd649186bf000e 0x148471284f50d15 0x27c20f8455004e 0xf9404a842500aa) (w 0x1cb41b886e31b06 0x2d0406183d4813f 0xd2063ce571ad2 0xd635f8007013e)) (q (w 0x27e01a84c51489 0x7ac18f8c99122d 0x352423a86210b6a 0x282427a88a7160a) (w 0x1b1404f8d511912 0x1c396891f006a 0xd625983710d7e 0x24aa04fc1131531))) (q (q (w 0x8e601a81a5964e 0x12cc11c85031625 0x8e42878b268473 0x1f6a11cc0351256) (w 0x151458244f9801a 0x1a6c217475b8a7e 0x1f6e53c8cde885f 0x27642778525123d)) (q (w 0x282611c892f0966 0x20046268da50b0d 0x1bac42488430f8e 0x1a842dc857b0bc2) (w 0x107a531cbf9125a 0x360c1f28e25004e 0x24a453a8a631242 0x24b411c892f195a)))))))) (q (q (q (q (q (q (w 0x296a531c19917f2 0x247c531851b0a16 0x282449580550a4a 0x276426f84e11192) (w 0x248c11c892f0966 0x1a045b54a099912 0x1adc1c8860b06fa 0x1ffc4ef88ea9533)) (q (w 0x18de153863691d7 0xa362dc828d0c99 0x35846c74acb8c16 0x15f42ff4b1387ce) (w 0x372c5a6863e8bff 0x16cc2078d94969b 0x2d3e2be8231046e 0x19b438886dd1985))) (q (q (w 0xd0c139829897ab 0xd0e06e888c8533 0x1a8460c4bdd923a 0xfc41da8c6697d3) (w 0x45427084e50d2e 0x3d407c89ac876b 0x3d407c873c935b 0xe4c1c4874081eb)) (q (w 0x1cf6200895881f3 0x2aa2619c4bd1519 0xc7c3a24aa9897a 0xcaa3a2c2e10606) (w 0xa9e1048b69054e 0x114c3028d250029 0x525b4c5950b26 0x16c423b8a5f1066)))) (q (q (q (w 0x1a6457486df0b66 0x4c2be82e1096e 0x2da2622c24d04a6 0x1d1406189cf05fe) (w 0xd1c36f834d188a 0x12dc34c83510db2 0xd1e170857d049a 0xa041a6c0e7060d)) (q (w 0x82412d81dd0b26 0xd1c00982e10afa 0x164c2fa86368413 0x1a6412d82ff0e1e) (w 0x324153832b064e 0xd1c00982e10186 0x8242d885b308ee 0xa0418340c98afa))) (q (q (w 0x521a8c1dd0b26 0x1a6465885fd0dae 0x96c6ef82a7019e 0x16c423b80c906a2) (w 0x4c1a382090b66 0x1cf2064c2e10afa 0x1f941e940cf8afa 0xf540f082098b2a)) (q (w 0x15f42d885af0416 0x1fe21a3ce3b0192 0x8240f08637820a 0xd4426185948413) (w 0x1c3c533869903ba 0x15c153832b14be 0x15f4104820b0b66 0xd1c71d80c905c2))))) (q (q (q (q (w 0x164432b841483bb 0x1cf46af83e507aa 0x15f471d834703ba 0x10244ac40c98192) (w 0x5e00b88ec83bb 0x2d4a153c4b915b9 0x2bbc4bc43478dba 0x14dc38143519206)) (q (w 0x1b5e0c2887c8987 0xb8458b895b1569 0x241460f89888db3 0x1d1670b85908e1f) (w 0x12d4263850b09f1 0x23b63918b448ff3 0x9c3a48693098d 0x106c254865900ee))) (q (q (w 0xae45f34959882a 0xf541e9841a92b7 0x2bbe24f841e95bb 0x27644684b4587be) (w 0x13b446d88150966 0x3c004801309de 0x140c287891a91a3 0x2da66f4801696a7)) (q (w 0x1122622c5111c45 0x6cc4e3426d84da 0x109607684248367 0x2f2224c1a11bfd) (w 0x100c59740bd93ee 0x1fee23887fa938f 0x31e21a3c68d068d 0x10ec62849f78ba2)))) (q (q (q (w 0x1c2635187088877 0x1b620e5c6af0395 0x1a843ef46d9997e 0x2cbe1b48d0e8fbf) (w 0x2c7a236c6b708d9 0x1a8c58e4b1f8d6a 0x31362528b10963b 0x34a2493c3e1124d)) (q (w 0x2ed2628c7250db6 0x23445334bb594ce 0x2ba414b85b091a3 0x12642404ae98d1a) (w 0x2b666cc8ad88933 0x1ba25c4c2491711 0x29a44714c678d9a 0x160c20a4a698cfa))) (q (q (w 0x31e63a483f90c5e 0x2cfa64cc25f0b11 0xdbc5004cbd8d96 0xcec1884a018d46) (w 0x101c72e433d867a 0x12d41eb80111502 0x15f426386ef08aa 0x2e0e1c88b82880f)) (q (w 0x32aa65fc39106f9 0x330e0c683910eee 0x24e20c8c1911aa9 0x333e4a289471caa) (w 0x1072261c3970985 0x21c435f4cdf8462 0x33de2878b8c99e3 0x296a29fc53f0a8a)))))) (q (q (q (q (q (w 0x1d421e841d0a0e 0x14cc43c83d1094e 0x1c0415e82b10a72 0x1edc3de88571b5a) (w 0x26cc0c287b913b6 0x1acc16b88f512ce 0x141c5c643d18722 0xff466545458a2a)) (q (w 0x182c4d38c530f73 0x1b1419a83d10c12 0x35744de82ef0616 0x151446943d18a7e) (w 0x634283889c8a8b 0x332e34580f31aa6 0x107425d806d0861 0x2e3452d81af08fa))) (q (q (w 0x23d46658bbb0a1e 0xc2c177833505ae 0x12ec51584309777 0x6bc24988bf08fa) (w 0x234c2a283d107ee 0x1acc47a86c51776 0x27121e8c53f0722 0xf461e8853f9ac6)) (q (w 0x25122a2ccb50f51 0xf46489833107a2 0x36c25ddc6851955 0x203c40687b710a6) (w 0x253c42b480f8722 0x1a0c2578cab09c6 0x2b8a257c3910d12 0xf44496468385ae)))) (q (q (q (w 0xf4648986c50666 0x1a260cb82bd158d 0x354c429c51311a5 0x40c199892d05ae) (w 0x25141e8897d0d72 0xf4648986c50662 0x6344a7c5131139 0xcc44a2839107a2)) (q (w 0xf4629f89130d8a 0x88265ac56719e1 0x1acc15d8a990bbe 0x8862e0860b03e6) (w 0x16d418886091775 0x1ef40f589db13da 0xfe40c683c515ae 0x143c2898b8d113a))) (q (q (w 0xaec1c886b30a06 0x1eca54cc10307a2 0x2e0c186899b0442 0x40c54c89a703e6) (w 0x33da54cc39107a2 0x2b144d38b570a06 0xf143de89db14f2 0x12cc289889d031a)) (q (w 0xf4415d8a9912fa 0x159c678853f0722 0x2a6630588ca8a7f 0xf4465a885306a5) (w 0x1efc3c482270256 0x32d415d81c10b8e 0x201c4a7485387a2 0x214e1e8885314c2))))) (q (q (q (q (w 0x269c2ef85c11729 0xbc40dd8d430b32 0x1efc3e18a61103e 0x2274469818d06a6) (w 0xf4428983e50576 0x266c6b189c5196a 0x33841b843d190a6 0xf4629f894507a2)) (q (w 0x338449680dd129d 0xf461e8853f128a 0x1c52429c2b91549 0x27ea38ac6db0aaa) (w 0xc9a4a7ca570d2e 0xe744f34a5785c2 0x16ec2bd8c4693cf 0x6ec5aa4aa58d3a))) (q (q (w 0x1784181830506aa 0x49c30e8598958b 0x17841a989210f82 0x29d415d85c108aa) (w 0x109449189291686 0x2546c78cad07be 0x1bc5a08e651aa2 0x6642598239125e)) (q (w 0x32b4495406f81e6 0x17b426983c68c3b 0x2dca5aac2b306ce 0x354212888514ea) (w 0x15ac4538d5117a6 0x2824291855b1cca 0x1dbc4958007125e 0x254259863b0f7e)))) (q (q (q (w 0x1f143fb84eb123a 0x13bc49289190332 0x1f1611c892e800f 0x13bc275861d123a) (w 0x181a5b9c92916af 0x10ba141c28308b2 0x277c3ff85ed04ce 0x116615e8be684cf)) (q (w 0x6341b481031475 0x2e0e28988848bdb 0xcc5c6cb3b01e1 0x16641e587f108f2) (w 0x177c2f0892107ca 0x143c2b785750e0e 0x2e0c0a480550a4a 0xaec48e811b114e))) (q (q (w 0x1cb44978929006a 0x2fe449686bf1ac6 0x24ac01acbbd11f6 0x18245e685b08237) (w 0x248c2c489770af2 0x9443c78801103e 0xd9c4248843108a 0x1a842e38af1037e)) (q (w 0x2c9a292c6cb0bc2 0x121c2c4492d9c9e 0xefc34086cd0526 0x1f1c350877f0126) (w 0xaec4bb8461106e 0x20d440f86fb11e6 0x20bc3ff89df0bc2 0x3bf8b8e)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1823994134176776196),(3,123322277221104157339689012),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,1966243),(18,7674638256168252850309),(22,62871780292670594393186440),(23,419247152002633912475140212974032112369668),(24,7674732831760427630725),(26,1121520014555775028),(27,14429757573),(31,1040433780048076967),(41,1035923583082487951),(42,14027227188),(44,118211594215559),(45,1040432129908023431),(48,10920940922624901677063),(51,14093884498193632993367),(55,64986404195156136804294679),(65,370271745889421828350556932640439307141124),(69,72845344589573134576918664),(72,389300641935207681905832873525591345864708),(73,14020088513050473963580),(74,118209580687412),(79,7932910687049342812212),(83,1491011),(94,4686036006804967055413),(96,15827698258648691277843),(99,999917325649092740),(100,127008962437301),(101,6936696433976968110220),(103,127008962437255),(104,100067639189659),(105,138554573168781),(107,1823994134915096582),(109,11363649242107862032389),(112,175929444237329),(122,1787965338030366724),(124,1751958533391613983),(127,1787965339640979460),(130,80273342496881),(131,1396163716932059167),(132,127007485730952),(141,1013410533552881716),(155,38388007003775639509983263),(158,6420241645857945133211),(159,67103463518288104782012566),(160,76169300279688057769386131),(163,102265185853586),(165,968354193227153521),(168,9298240002969432629444),(169,13959757895),(170,138551150084251),(171,9298240002969432539332),(172,14429888645),(173,1035950524204638342),(190,17047003262),(191,3481957),(195,435579043897361968613270922093486078681105),(200,1441185968370720785),(201,12987016787982039621649),(207,41376886880154467422648930238357970996),(210,136354475704372),(212,94001324810660692282327078),(213,13872496543863466238055),(214,7181353014),(215,123709488251087),(216,14429511775),(217,896314743211597958),(219,77380661375804228358594766),(225,287234733948715503537556365317),(228,10773132750418941878276),(229,124826276857169123924820030),(230,10773348927599370608644),(232,127008962699430),(235,479136350120297425260912114396912823926816),(238,1040455773166428295),(239,911231467998003576728762228781),(241,810742502202318980),(242,108313439436965),(243,9298240002969432760516),(244,139652406165625),(248,2150098842696874520912291057254404),(253,262460819745340580137078677510),(254,252559716987521837668862312452),(260,72543998803576541917888646),(262,819750800968704134),(263,7727890247903576009709022910128169),(264,1035923583082487942),(265,1035927981531652230),(269,12986944721041146249247),(271,1121500773102297223),(272,128456817514859390782857257),(279,292187098531873319065309487142),(281,1144052860529279200),(284,118209580621876),(291,1806001728584532012),(293,1261090910939283464),(295,13245334270803194994789),(296,38388006967746293205008432),(298,3210012724991399206944),(300,1693419988264484965),(301,102266259734690),(307,8458079279276121550873565743300653),(308,1878069767647412269),(309,552155413660648863493387583520),(310,1207024624592855044),(311,130870204740245898366582796),(315,1153054011731607725),(317,309519165776233357734404456468),(321,138554371768461),(324,7748791630851859145610763730280496),(326,287236245327382478658267021360),(327,933442456770242052457163513888),(328,886461786547801479550077362208),(330,572025880273813564),(332,105016045478050),(333,594274089346039146732810502280),(335,828762948898250902),(336,8855419053362740609158),(338,38387674912839417496821815),(339,1139534965237276850),(340,131401304367238),(343,9408974517204422500559),(346,175925887344657),(354,8892168410377017901201),(355,138551150149807),(359,11363649245956354228265),(360,1080967826297438376),(369,77075699505508196780597405),(374,837769598330101906),(376,1387141674136010772),(380,12080611380),(381,14130714927699797540944),(382,314468205850073573737623715848),(390,1396149973036613654),(391,1080987620258488526),(394,2810177),(395,1121523314164293758),(397,136901412946088),(411,136351858475049),(414,11437512783995016241174),(417,963856087936049173),(418,127008022913159),(419,77078282306397989200248994),(421,1945624866401976380),(422,846776247694688403),(423,105015844151461),(424,732933046702085125956226564104),(425,1441214007192395808),(428,32038969464750270773895174),(430,1711436585662636061),(434,1441176622521909277),(440,136901278269492),(441,851279847053607069),(442,1139514621721690274),(446,314473646274736963220564008998),(447,138551150149788),(448,7674566198024459092103),(449,2576165636820861038088427181686846),(460,287236245327382478658266857508),(464,311992928758686608703401328670),(467,1148522919883980959),(471,3969690555134157295794631275832246199942234148),(472,38388006967745190941876272),(473,628940642055360348704992313486),(474,59487456038678643604649163526769541223),(475,107598678099293235598630980),(479,933444572722481282184276049961),(481,1387164214124494893),(484,1031423281989845124),(485,15369633990),(486,1040457422433861800),(487,132506520838351),(488,138555177050236),(489,887298196832829572),(490,896305396087570564),(491,950348591616016516),(492,124804368744580),(494,178125984538628),(506,1468220762757849094),(514,886430055233751422241814126644),(515,5111754073522757791420646962659460),(517,1035945575865442438),(524,1031438677770051719),(528,16980582641),(529,13023973324872827199510),(530,86321663098932),(531,15053020595190753755202),(533,923326993851793540),(535,14020097521899533074492),(536,932334193106534532),(538,2150079032935904588249800676261892),(539,986377388634980484),(540,3456759802610970293228846919682433648594952196),(541,8302016736099391078512),(545,9887819639268466335748),(546,309054892208587514135781786254548807814840141776257090),(548,8301967182756440096913),(555,38388006967746293205024816),(556,1441220607818833937),(559,1153054011127603376),(561,1026920227353051177),(563,60819442221795472521890746632105213990),(565,1148557008301383839),(566,886458763716739102561779728391),(574,13960265861),(575,72241841050081336164081814),(584,262460819671553603842240454660),(588,72846562295392469364818062),(593,1004416529646256264),(599,64987068286961538367643703),(600,1153054009650970799),(609,4685968438513214160927),(615,10330604571072852557832),(617,176480005750844),(618,175928370511920),(627,8191322758108935544991),(628,311994441502579288907440308268),(636,98966516703367),(638,14430011540),(639,1017936126030790834),(640,31132127499066211769253910),(658,3651148203210380444910302565605417),(661,14093884496543895789647),(669,2150173131189928875084353894891550),(670,963857187447693335),(671,1135044010395533367),(673,9150598493085333971064),(674,1391629878520086536),(688,1144037465621446814),(690,13208364209366676987945),(692,2150190453584401461496005454520324),(694,77077913403056559163367583),(703,15436906723),(704,2576175541247943486333639845535838),(705,1144046262788169902),(706,14020088501502648746021),(710,13208413752811003355174),(715,4685981958111477760031),(723,1396207697866973206),(725,175930249445405),(731,9372026980363782439110),(742,10920940921525658525704),(743,1032535088501609035725523034132),(745,9372031483412244439205),(747,100615985537171),(748,1441220606745362485),(749,108203399286036679835312166),(750,1819524075560099884),(753,139103724535895),(758,572025877991710749),(759,1860056471401062422),(764,1715933584461996064),(765,77380144857956366622785709),(766,139103590695117),(767,1139537714687090857),(768,37783396461468940560269372),(769,1135039063399366860),(770,1135039063399170220),(771,1135037413527748780),(777,139104864895072),(778,1720444884563640379),(780,9298240002968425955524),(781,13503584177088541343790),(782,1148550408211202100),(788,549710363957796167558068674705),(792,9372026984762030350542),(793,1144046262788341934),(794,1080995317645164718),(795,131951194325124),(796,1144045712428351662),(799,13208440776058035019846),(805,1720444884026662943),(807,11843318662559812943920),(819,1153054011731583152),(823,38388007003783337568206952),(826,69823915677937120580886660),(827,13872514559911377379369),(830,1720444885033213983),(833,35061136435335603819905044),(836,1441221707330674705),(837,122060489285782),(840,9408969982265559056532),(864,4612194984562935537696),(873,14093884494345342009395),(875,86871887847452),(876,828762948898046100),(880,1144052860663316666),(885,208915598770236),(886,15839568036),(887,13154820243),(893,13577312604388730732585),(895,11474446838078146068542),(896,1720444884026638398),(897,4685968442362444513312),(899,563012083076374557),(900,1878069768117198884),(903,911196412728114770315634802768),(906,1153061707037786271),(911,440756830163169145189180882972),(917,14020088513050675290157),(924,19948751844240868136501252),(925,114362967720069),(926,127008761110663),(927,1153061709319610556),(928,1751958533056086060),(929,1842008532686258180),(930,1062975421309206734),(931,15385147571202888736788),(932,1121527164602957921),(933,3514653),(934,3547445),(935,124825944802264998271008838),(936,14093884489945752133694),(937,3252489),(938,3318025),(940,3318029),(941,8302039254097393516596),(942,3481873),(943,1769972931565568044),(946,3449113),(947,3514649),(948,3547417),(949,572010483016966175),(950,3318043),(951,3416349),(953,13171484234767120597040),(954,3547421),(955,210560637960224),(956,3514655),(957,3547423),(960,1008926177124515936),(961,3252519),(962,1085498366040055973),(965,3449129),(966,4612194980714175078429),(967,3547433),(968,14352044320389790793794),(969,1126024165750661267),(970,1783483730447679532),(971,14942340130748496445506),(972,1819512527466643500),(973,1842030525603495980),(974,3991994022093203360272890240274414771796033580),(977,1085498366039531569),(978,139104932913381),(981,8855446074960102162568),(982,1441214007326769193),(984,3137847),(987,3547447),(988,127008828539095),(994,139652406607924),(995,3547457),(996,3318085),(998,3318087),(999,8523188488507969568903),(1001,14020088513050675388493),(1002,3318105),(1003,123709488029855),(1004,13909408048608418078797),(1005,124830408950359633001488454),(1006,132506654990502),(1007,15385147562956551528489),(1008,756685010740740136),(1009,1441205211099373585),(1010,125909249327237),(1012,1134987379439861884),(1013,7261909810680282510471119617310798),(1014,1143994578694602878),(1015,139653010145367),(1016,1135039062862299284),(1018,279807093712985205292776423456),(1019,3514721),(1020,120409678053511),(1021,14430118095),(1023,3416421),(1024,3449189),(1025,136905372737720),(1027,11363649242107258052628),(1029,3449191),(1030,3481959),(1031,13245334266954702577686),(1032,846777897163571333),(1034,963850593599782998),(1035,279808000370424893023302664236),(1039,3481969),(1040,819735405523927094),(1043,299617157098853683939135225864),(1044,792359307813599686294067552288),(1045,1008886589873487968),(1048,1715937986401435752),(1049,132506520928461),(1052,810728206269186100),(1053,657604719426961424),(1055,72845455256526777146785932),(1056,38388006967746293205008422),(1061,72845455265533977341075592),(1062,7748667831708851914846762539794462),(1065,31434358890913976117501960),(1066,1080983771162443888),(1068,85771570913308),(1069,10604380193),(1070,130305886814344),(1071,108203546837467422882455593),(1072,92368641335345),(1075,36574359997418663395590176),(1080,9482761497890326970464),(1081,855784546662424726),(1087,4464580473187998277652),(1093,257522056057331805708100116512),(1099,2150158270771006118243477641109550),(1104,19275996696640531701683464855647207432),(1110,711649014467035166),(1115,314474553079592963810383011860),(1116,1387164214124453908),(1121,1711437685778194461),(1123,114861087508177387602190381),(1125,38387453520386983515840553),(1127,1035946123473518759),(1128,1148522920622260345),(1129,138548934582325),(1130,4612235521360111583261),(1131,15503482966),(1132,572017632325533727),(1134,36574359943347429515198493),(1135,114859316620751259287593005),(1136,38387859407305049414828063),(1137,175930383761439),(1138,36574286156374983437443101),(1139,76775091147884402001616937),(1140,14093884498193834369118),(1141,126035128867289459990233148),(1142,1148554809278128309),(1143,1391682112235405372),(1147,1116968032187777040),(1152,132506520920200),(1158,4686036011203080994878),(1165,1117012568181407864),(1171,132506655170765),(1174,9408879927315374481460),(1176,139104396026004),(1177,563013732679393312),(1183,132506252263620),(1189,1711436585663037499),(1191,101167217844357),(1192,8449559153044570308740),(1193,9150242661430939549736),(1194,132506252247176),(1195,828761848245551251),(1196,5213195835124347337695294567530593),(1197,1441220602986995729),(1198,14093884496544902029359),(1199,1144037465621373086),(1200,36574359997418663529906208),(1202,1116972980930379896),(1204,118210788761747),(1205,139654150996065),(1206,9408879922918536241297),(1211,111225787599531549271654441),(1219,139103254085660),(1225,15369273492),(1226,519972560543226244764445460867938014035999),(1231,1396185707164639263),(1232,1139543212245418148),(1238,32038969473756370651242500),(1240,104465954168995),(1242,10921089541962830520358),(1244,9298240002969432588421),(1251,1040455773166649551),(1252,35665525535645875176710166),(1253,76775054691294902970728598),(1254,828761848849604741),(1255,855785096552554646),(1256,6936804533563372576901),(1257,14093884498194169839678),(1258,14093884498192558907423),(1259,3023205),(1260,140202162667727),(1261,3383607),(1262,14093884498192760234015),(1263,3416445),(1264,1715924790650994720),(1265,14093884498193834369086),(1266,1153061708313116883),(1267,945879886451055134942964211734),(1268,10920981455021548027940),(1269,11437512784544503603222),(1270,3383679),(1271,3137917),(1272,4686036008453160796191),(1273,6936791021115222950025),(1274,56826191963905616159858828),(1275,33854018585804027250196524),(1276,14094073989),(1277,14094344325),(1278,4686036011203685048382),(1279,309521886338996907253506572368),(1280,1387177408264028189),(1281,169330361147421),(1282,16711590057),(1283,108203214782563847118823494),(1284,122060220563508),(1285,2352908082848419961259257281806348),(1286,3121473),(1287,14093884496544566927454),(1288,38388006895676051696123935),(1289,120410952949910),(1290,633902378027486230457500319903),(1291,17114833145),(1292,1008875594086023264),(1293,3449141),(1294,35062058781549237465686036),(1295,9445881521099398504638),(1296,4279923881266553200669),(1297,127008761372838),(1298,30527664611779644701933609),(1299,127008023134358),(1300,11806479219254102499369),(1301,122060220391559),(1302,140202162249863),(1303,6789226077373397647508),(1304,1720444884496400439),(1305,37783101291044111051563044),(1306,4686035977664687554592),(1307,8486529217774857560160),(1308,8855473082259450224692),(1309,4686035977664687505430),(1310,4685720720192743718944),(1311,36572293687334791498874900),(1312,139650191056927),(1313,2393604140929220610521119093997616),(1314,1040449724577382452),(1315,262470492037476332793191841836),(1316,8781690634856899731607),(1317,16778936483),(1318,103366442524819),(1319,11843332145867213127700),(1320,968383332164452484),(1321,631407152995754114171500994708),(1322,13134545706772720951337),(1323,828762948898177174),(1324,139654620700759),(1325,981902929958592674),(1326,13758939272),(1327,1144046262788087982),(1328,3416373),(1329,5050852368396942799552886627639348),(1330,9334881264245931221125),(1331,1148522920622260386),(1332,572025877991751711),(1333,210560637861920),(1334,34155880916661280966967316),(1335,1139528915506970783),(1336,3449209),(1337,1139528916916560034),(1338,98966516506685),(1339,138553766912117),(1340,3383655),(1341,1945623766084919349),(1342,38387564200851427920691238),(1343,38388006967746290587664416),(1344,9298240002969432588484),(1345,3121461),(1346,563017027187785757),(1347,846777897163235461),(1348,1391681012522451004),(1349,37783433390961692521037844),(1350,124259512500402),(1351,1711437685778710588),(1352,6491007449612255085941189368946720),(1353,13960249353),(1354,1157563659545469103),(1355,18135916661268419841335318),(1356,38387564200851425773150249),(1357,572025875844210726),(1358,1126026365982359730),(1359,4685743240939793858592),(1360,4686036008451483074592),(1361,76169374120719644240347284),(1362,4464643549974282149956),(1363,15369781412),(1364,1017933924859789459),(1365,41376785463152572095460157623349182512),(1366,77380550699847784177729740),(1367,9150553435095270621214),(1368,11474446838078146199614),(1369,139652339056737),(1370,9371774752393350267028),(1371,1878069772278464572),(1372,15385107008019447037972),(1373,6789217068525882196125),(1374,11363716799950899028004),(1375,15385147574505182167100),(1376,107598936367221066481573924),(1377,1148555359906676799),(1378,3732411555168788437776356701167717),(1379,1441221703438303264),(1380,7932933216593492828311),(1381,314471832996706020120186093616),(1382,139103120842914),(1383,633902377326298265033976938658),(1384,114362363814021),(1385,14094442945647475408958),(1386,1040455773166420136),(1387,2287643989510319243286),(1388,63140905975324751721832615431750762542),(1389,1144052860529148017),(1390,729663413110751364),(1391,136354877857879),(1392,35061136435334504106983456),(1393,35061136435334504106950676),(1394,123709689569415),(1395,833265998501306502),(1396,77078282337941328869294242),(1397,37783433390988081404280864),(1398,4612235516959112167456),(1399,132504910069896),(1400,14020088513050675388461),(1401,120410952949907),(1402,125356473065513),(1403,107601666485343975495213154),(1404,15237582629114894729278),(1405,309520677412938571602410594333),(1406,137454121574547),(1407,14020088513050675093573),(1408,846777897297813668),(1409,314471832295522556093642571796),(1410,981897982156111924),(1411,7708197100478817968404084491591748),(1412,572025875844210717),(1413,1148548759614873695),(1414,9482747975546707083364),(1415,1157565307470667942),(1416,9408924972110761820336),(1417,1040449724644516002),(1418,1121499673590669445),(1419,828761849185280148),(1420,1121499673590669476),(1421,1121500773102297238),(1422,4686036011753104908319),(1423,38387564200851427450871861),(1424,14362632313),(1425,1148548761561579679),(1426,2353026940507877404979661744947236),(1428,1711436586065690677),(1429,77682892871172650990641184),(1430,2150128559605231334346751075393563),(1431,563009330270674961),(1432,1927609364018274324),(1433,1819512527802261548),(1434,1148548761762881695),(1435,8523251547150365376687),(1436,131406069620886),(1437,8191075032088595030158),(1438,14093884496544902397983),(1439,1711436586065731685),(1440,14899929238),(1441,54407417829821393318256672),(1442,16174915720),(1443,9408663734191356371094),(1444,1441220603792457760),(1445,10846928735012546469897),(1446,38387564200851427920756767),(1447,1040457420420489353),(1448,127008962560166),(1449,136354543026296),(1450,563005481778749472),(1451,132503231537204),(1452,123709756727494),(1453,896315842521899142),(1454,118210789040275),(1455,9150553435095270719608),(1456,13825712261),(1457,37783101282015471319908369),(1458,14093884496544566927422),(1459,1148557009375387855),(1460,15503483006),(1461,2393604140929220610521119093817382),(1462,1148554810352263394),(1463,15385120549605124513812),(1464,886403456061535570322036416582),(1465,98963563487284),(1466,9482775003198496850098),(1467,72845824380583627291951156),(1468,127008760733831),(1469,136353804632183),(1470,1022420481855627428),(1471,1080989266169765993),(1472,63145550647122476797166260155119534116),(1473,123707138146332),(1474,1720444884831887391),(1475,981897982156128310),(1476,138551150108828),(1477,8449437547608159715461),(1478,549699785008265762067788710020),(1479,108203214782563847118823462),(1480,127007552766087),(1481,140202833797270),(1483,7464558159129905195981896342634544),(1484,9335083945472898498722),(1485,131951059410985),(1486,8191336271656999207062),(1487,8781650092015765151889),(1488,138553499181212),(1489,1441221703773716511),(1490,132506252263560),(1491,6494006103054195196039),(1492,124258908258427),(1493,8194385665763294277821554506432534),(1494,130857387729094),(1495,123709756727446),(1496,1085494518889906311),(1497,1135007172124975158),(1498,77380661380303427321823394),(1499,1135033560404377661),(1500,1144034165945630846),(1502,16711606441),(1503,1720444882952609847),(1504,1144038015041675390),(1505,4612194980714644840480),(1506,15385147566807795408932),(1507,1396172513025081391),(1508,1085493419445690537),(1509,1819512527466668073),(1511,968383331761438748),(1512,4685743240939995267094),(1513,123314603042287727034376258),(1514,633902378027517755657307889826),(1515,138003139313814),(1516,13208332683068297371689),(1517,13758505093),(1518,963869286773473301),(1519,7932901679850289528979),(1520,968373436358566035),(1521,7674638256169058181253),(1522,981897982156013608),(1524,1711436585126109275),(1525,1117018059497611305),(1526,77078171589914098054824056),(1527,122060220211335),(1528,1144036914724700286),(1529,108202698242201285109932073),(1530,886400735277397602011667947561),(1531,108206203191135883687157858),(1533,936862535100989575),(1534,14093884491596093415511),(1535,2576128491667288936085707345477676),(1536,11843381719552337100862),(1537,1945608371646890016),(1538,139104865599608),(1539,1148557009845149816),(1540,9150589481488032718968),(1541,9335169512214403211384),(1542,59243416400319521383055493),(1543,118211594543263),(1544,1387177408263913501),(1545,1040449725516660871),(1546,139652339056761),(1547,11437512784544503578655),(1548,1711436585663037531),(1549,421967749342159459622661963987299036446724),(1550,107599010140684363347304516),(1551,13577312605488242360361),(1552,14020097521898996146236),(1553,209460992016416),(1554,118211594150023),(1555,968375087236694163),(1556,9150431836806961201300),(1557,968389381894627487),(1558,74961333834901890245099640),(1559,127008492937426),(1560,139654956302364),(1561,124259512238227),(1562,1013428127551381666),(1563,1819512527668027438),(1564,9298127387684947132540),(1565,1396146124343336982),(1566,117659019255848),(1567,1711436585662554157),(1568,6198813155830516449320),(1569,1121527164602867895),(1570,16980230240),(1572,9298163434072474353694),(1573,178126320082948),(1574,1148550411634614448),(1575,107598678076773038438522948),(1576,1148550411634614491),(1577,130857387704535),(1578,1148550411634622679),(1579,13288669317),(1580,1441221708136013856),(1581,1711437685778710581),(1582,108312969494662),(1583,1441220604194979871),(1584,8412679160296561352741),(1585,10920940921525859852293),(1586,963860487056687190),(1587,1711436585662898236),(1588,118207567093831),(1589,1040455223410589748),(1590,108203214755541699263078479),(1591,113949707990238812917112852),(1592,9298167939327006572692),(1593,114362498031751),(1594,72845418376549429549342860),(1595,756690507694317608),(1596,628948804444721801468095004769),(1597,132504439890055),(1598,122060220588179),(1599,1085494518957400239),(1600,981902380337037398),(1601,37783101295547713229193269),(1602,140202431144134),(1603,11363649242107862130708),(1604,15503966423),(1605,9408956502805039865976),(1606,122060220809351),(1607,112713231007880),(1608,118211594346631),(1609,115462479855749),(1610,127008023117960),(1611,1117025213370474616),(1612,881448370804924729788666880045),(1613,1144037465621381278),(1614,1117019159478968419),(1615,1121527164602957950),(1616,4686036008451348815904),(1617,9372080983420290474079),(1618,9445881514501657575622),(1619,8486511172590022500448),(1620,130857387729111),(1621,1720444884832075831),(1622,17114800369),(1623,4686036008451482845213),(1624,139654890217658),(1625,15237582630764162039870),(1627,1400637077774827528),(1628,1896033036785582088),(1629,117659824562228),(1630,1711437685778686053),(1631,38387896273771601955577894),(1632,114362498031749),(1633,4686022494353931821085),(1634,4624854909797813294788254985568404),(1635,4686036008451013083165),(1636,4686036000204675874845),(1638,1148554810150936802),(1639,628949710696143916159818317878),(1640,14093884498194169970782),(1641,8523413684433464918150),(1642,940927526516756041474427551764),(1643,37783285573811974187515926),(1644,933445177517486532621052477519),(1645,860288145685758111),(1646,4685968442361504858143),(1647,936857586560737447),(1648,16711606453),(1649,981897982155915292),(1650,1157563659545428159),(1651,139104932864184),(1652,15385147574504980783164),(1653,140204444491960),(1654,125909249106053),(1655,8855193845888011018268),(1657,111225344855152483302244369),(1658,14093884491596093440062),(1660,1040455773166313607),(1661,129757876101316),(1662,52896666541324006669254792),(1663,14430027926),(1664,815243901531111464),(1665,1157557611291771016),(1666,69520245219352135872135336),(1667,9408843898517549547550),(1668,1121527164602982497),(1669,127008023118020),(1670,1035925232349929606),(1672,118210789040263),(1673,107598678099293235598630948),(1674,8855446084306689687696),(1675,1126026915805282482),(1676,563012082606710825),(1677,4686036008451348815901),(1678,7268863942938726662278),(1679,208915598770229),(1680,8191075032088662097983),(1681,1076486769141743812),(1682,132506655146191),(1683,140203236540623),(1685,9445881516150522241214),(1686,8707894651362471149736),(1687,13872496543863466139689),(1688,15369650324),(1689,9445881507353287975057),(1690,572010482547023901),(1692,1121496924677243037),(1693,1396180210076278806),(1694,127008023019656),(1695,65894242622850078675615876),(1696,99516138307731),(1697,15504023716),(1698,8264965591174996852832),(1699,1607818055877165076),(1700,118211594543254),(1701,2474746160557239841457292339200020),(1702,16980582625),(1703,860288146021327007),(1704,14094540948),(1705,35665599345142918205931542),(1707,127008023093384),(1708,1720444885033271351),(1709,9150409306713055330424),(1710,16712081633),(1711,125909249466501),(1712,7932987261437885997188),(1713,17114800353),(1714,981889732597473426),(1715,999917328669073543),(1716,14899929223),(1717,2393557084698662332589892580884502),(1718,37783101291044113601822773),(1719,55314223014629288371585052),(1720,139104327958556),(1721,1139542654636695573),(1722,9482770506745560834225),(1723,1396185707164639254),(1724,131955221045360),(1725,1616862088905768998),(1726,15839568098),(1727,11363757332347545362452),(1728,11363716796102272589844),(1729,15369691284),(1730,175926021685277),(1731,175930249560093),(1732,11363757365882650009629),(1733,11437445230550092947487),(1734,175925887426591),(1735,15503909014),(1736,77380144857966262831538351),(1737,15369142419),(1738,127008962543780),(1739,57732997103667068974366868),(1740,309519165997544756919495245870),(1741,14094316844858177626215),(1742,2576175536713622981926657091674158),(1743,309521584181342487388310724637),(1744,72846304045459243500118178),(1745,8855446054064213532768),(1747,616566079173800146065191190732),(1748,13758783636),(1749,15348222528170928521238),(1750,175930383663135),(1751,111225344864161882049978405),(1753,1040435979809628329),(1754,968383333439651989),(1755,108203030288100962167349295),(1756,123708883837075),(1757,13577312604388730724400),(1758,132506520756388),(1759,9408956494009484279928),(1760,1035945575193837702),(1762,8523220018653901873302),(1763,126456051982423),(1766,8412724196295184293984),(1767,8855464099249048592480),(1768,127008962322565),(1770,8892407130847169839230),(1771,9445818463005819134127),(1772,4685896366076239069216),(1773,810742502202318983),(1774,287236245253572983264370827300),(1776,34155880916661280966942740),(1777,572025878662783007),(1778,14093884498194371297374),(1779,111225861422538290866479152),(1781,124809201172684),(1783,6247244631740855176926266120110086),(1784,1139547610224033888),(1787,1139533857469997109),(1788,139102046715944),(1789,101167352012950),(1790,67103020796430335752716433),(1792,16980230172),(1793,51177853966212741009640274432440303622),(1794,123708212650120),(1795,4686036008451348627487),(1797,391846156621488159),(1798,139103254085665),(1800,136354475212887),(1801,136901278629943),(1802,136349911539740),(1804,122113314269300151577550880),(1805,131952670801969),(1806,29910794270579454103364553222218055702),(1807,1076480171736342663),(1808,132505044304008),(1810,810733704968315012),(1811,1441221702901375008),(1812,1008926177124458592),(1813,554650940923858391541696167999),(1814,67103020796430335752749201),(1815,123155772080161),(1816,122113314206249756794478624),(1817,981899629007347752),(1818,1144034166146474110),(1819,1062975420302393508),(1820,65894242622850079749456006),(1821,1876131),(1822,1396185709312139317),(1823,13960249479),(1824,8523251546600273862791),(1825,132505782591621),(1826,14942159966418610831366),(1827,936856487049109669),(1828,932353987671367816),(1829,277330607474187983474303238160),(1830,1144014372185038888),(1831,140203236532439),(1832,1148554809681043639),(1834,4686036006804967432262),(1835,14899929286),(1836,38388006967746290587762729),(1837,963857191810539654),(1839,175925887311889),(1840,8412679167448890220630),(1841,15503769763),(1842,9408843898519966613556),(1843,117659824758836),(1844,1148544912465641638),(1845,4686036011203483729982),(1846,14020336229722616733812),(1847,1391682112234889245),(1848,314474553264290111771061764137),(1849,118208439771199),(1850,1116972980930379873)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2737666 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1186491892d1ccd 0x121e41789df1979 0x24bc3bfc6a70cee 0xcd2230c2f908c2) (w 0x46e49586c50236 0x46a2c3c9d70b0d 0x1b8c56d411b842a 0x10944fc863691e7)) (q (w 0x1b1419a805b0bae 0x22140ca8b4280b7 0x349c28d8b04925b 0x16e02d850b0d26) (w 0x22824ebc40118e5 0x15e40f5805d07b6 0x349c2da841d082a 0x142c582862b07f2))) (q (q (w 0x1a842e384830a36 0x2472450c2f90bc2 0x15ac29185291912 0x322465d45298312) (w 0x218c0cd856b0a46 0x85429488a700b6 0x194c41187f70c76 0x23cc49688a10576)) (q (w 0x17842e3811b123e 0x118449582bb05f2 0x10fc135405b9246 0x46e30488170e22) (w 0xe841fa852d0fe9 0x135427587cd17a6 0x7bc3e387990f36 0x25dc2d1882503ea)))) (q (q (q (w 0x2cfc364867b0236 0xd6c15d857b0b8e 0x2fa40cc8bc306ce 0x46c503426b8bc2) (w 0x2cfc13586c90cf6 0x16c2f085c717d2 0xd9c1ad892f0576 0x249448c81991786)) (q (w 0x1f24625411b85f2 0x25dc149826b8f32 0x207c26a8c630df6 0x212442287c70f1e) (w 0x2f0c1ad83670236 0x17842e389250332 0x9aa08dc2bb05f2 0x7bc2d142939296))) (q (q (w 0x358c48f443f8c1e 0x46e497811b08c3 0x306423287d30f2d 0x1abc738820f0bba) (w 0x149431f8a3908ae 0x18ec48c89250d96 0x16c2cd85e10d42 0x46c292c2bb05f2)) (q (w 0x183c149411b8616 0x344c37d8977037e 0x29e43ff89df1032 0x178435085c71012) (w 0x46c19a42938576 0xaec0e18293042a 0x171c35085e10af6 0x46e49282f900b6))))) (q (q (q (q (w 0x207c294cc4b0df5 0x2c2c3fa452d908a 0x14b4135863f967e 0x1f2400383c5070a) (w 0x182430787990f36 0x70c1498525125e 0x1a842f0857b0576 0xd9c1ad805b0b8e)) (q (w 0xbe449281991786 0x1f4e232856a8a5b 0x1f342758bd30fd6 0x10fc50387990f36) (w 0x1fdc5f48b3f0cf6 0x25dc40d882313be 0x2f0c1ad83670a5a 0x46c391891f0332))) (q (q (w 0x24941498525125e 0x15ec15d81c31232 0xbe435085e100b6 0x2fa45e9411b8b8e) (w 0x1e6c230852d8bc2 0xbe44978919124a 0x1740bd829a88c3 0x17341a9807910c6)) (q (w 0x6fc1b3826f056a 0x120c4a5846104ba 0x1e3c40d88450df6 0x1ffc0bf860f0f8e) (w 0x313c1468acb100a 0x1a842e3863b0236 0xbe410a805b0bc2 0xd9c40b40798576)))) (q (q (q (w 0x6645f4848b1786 0x46e35085e11296 0x1e610a80790671 0x16c17c824f0a49) (w 0xd9c13586fa84df 0x20d41df881f06b6 0x171c3548677154a 0x24aa135c60f0bc2)) (q (w 0x2464492826b19d6 0x15ec15d81c300f2 0x171c35085e100b6 0x9ae17c826f125e) (w 0x9bc497807919d5 0x24ac354867680f3 0x25dc40e8a7100f2 0xaec17c805b04d6))) (q (q (w 0x13ac3e983f480f3 0x1e643cd87cd0a5a 0x281c5b5843f03ea 0x6645e1836706b6) (w 0x208c3fb881b13be 0x15ec0e1828d0526 0x24642e386a10bc2 0xaec4bb805b124a)) (q (w 0x9ae03c891f05f2 0x277c135867b167d 0xaec17c89771036 0x207c2948c4e84d7) (w 0x171c42188451002 0x1e643e485e10d42 0xa3408d863e851b 0x1e6c00384d5070a)))))) (q (q (q (q (q (w 0xd9c13586090c1e 0x247c0cc8bc306b6 0x70c48c892500f2 0x178402d857b0576) (w 0x9bc49785c70d42 0xb746a9400785f2 0x17b45c1405b86b6 0xdc448b8d63125e)) (q (w 0x1e601a84eb123e 0x2ab208dc2cb0589 0x2aac0cf41c388ee 0x24bc03c891d1246) (w 0x23ec15d86bf0e46 0x29d20cfcd5d1252 0x27c4538d8d1b72 0x52c3ad84bb09c2))) (q (q (w 0xfdc49083e907c2 0x107420f840507fe 0x1a2443184a700ea 0x215c42887c71016) (w 0x67c01a89171956 0x24bc3658c6b1472 0x357449486bf0e46 0xd61b88079123a)) (q (w 0x248c01a8a63123d 0x107a03cc05507fa 0x9ae1f4819f80e6 0x296c345850b00f1) (w 0x1afc3998e651192 0xd41b886e30c76 0x1afc3998e651cae 0xd41b886e30c76)))) (q (q (q (w 0x137c349815680f3 0x8dc227859884df 0xa361f08a5d082a 0x107c11b84550b31) (w 0x1b1403c83e100aa 0x248c35b8e1c80f3 0x354404a8a45084a 0x6241b884b307be)) (q (w 0x3ec1c78035123e 0xad603c89210527 0x27c0a584bb09c1 0xbe6039873a858b) (w 0x3954162855b125d 0xb161b883f107fe 0xce6272855b0465 0xce41fe82c51245))) (q (q (w 0x229c17c809f813e 0xd41b886e3056a 0xad603c89210c76 0xd41b886e3013d) (w 0xa4c453409f8c76 0x27e03c8921013e 0x205c3cb83671c61 0x2fa44a585a10c1a)) (q (w 0x20643e389df14f2 0x16e467988251036 0x248c1f886b70af6 0x27c0398d570836) (w 0x112c431819b057a 0x249421e82b50942 0x1a8401a891f1232 0xdc403c89210bc2))))) (q (q (q (q (w 0x1541f3841e813f 0x3994399419b80e6 0x1b8c34986bf09be 0x16da149c03506e2) (w 0x12ec4e384df1cca 0xff41498cf90296 0x39943e242938c76 0x33436d8698856b)) (q (w 0x52c25c868b125e 0xfc41ff8a5b1caa 0x248c2bf82b51cae 0x248404f819b0526) (w 0x1e61b888c900f2 0x24a435d861d0f89 0x2ef448b407980f2 0x27e709807980f2))) (q (q (w 0x20e20a5c0071251 0x2d7425980951926 0x1f1404f89171cca 0x1f0402e8cb8813f) (w 0x221402a85ab083e 0x2541ef82bb084a 0x1bc6a880d516e6 0x39942ad88a70312)) (q (w 0x23ec1b88035123e 0x1f1404f84d900f2 0xd45ab891e80df 0xcd463e8838812b) (w 0x1c49086c507d2 0x23ec1ff80951252 0x52a04ac06f00f2 0xac1f1892116ee)))) (q (q (q (w 0x12e419a8d6107d2 0x25426f84e50d8a 0x1bc03c88fb1192 0x27e01384fc812b) (w 0x31f441c8055083e 0x1b14137833507fe 0x1b8c49480071242 0x1e403788fb06e2)) (q (w 0xd448f8b57012a 0x1e01a891f1976 0xd63498ced12a1 0xd9c1598c230e55) (w 0x22441f40558d42 0x164422a8a8080df 0x25600381a480f3 0x399a0a5c5131cd9))) (q (q (w 0x66e003892b0472 0x69608a855b1681 0x13b448e85471411 0x66c49780071256) (w 0xe343a04007812a 0x1b7c5e48da0812b 0x10cc0db419b8afa 0x16ac1558024836f)) (q (w 0x9be2378c808473 0x15b2149c4650b41 0x4a46bf42b58c3e 0x35dc6a987af14c2) (w 0xd8c16b86ad0722 0xbe62758970858b 0x106a19cc55717d9 0x304c31b43719626))))))) (q (q (q (q (q (q (w 0xf8e5b88a0e877f 0x7c2202c691000d 0x39431b41f185be 0x3ac4fc42df81d6) (w 0x112e7378c10884b 0x2d82230c10d1681 0x28ac2308637181e 0x1ec44ea44658966)) (q (w 0x1544345446f933e 0x13561fd84148973 0x30320abc57d02ad 0x27646bc44d980e2) (w 0x43c31b45258966 0x20c42174529822e 0x14b622a8606885f 0x10ba2b6c3fd08f9))) (q (q (w 0x25ca2e6c69f06de 0x24fa303c6ab0d52 0xf5420a460d87f2 0x183e08b810f1ac2) (w 0x4400a83d30829 0x30d43078baf14b6 0x1876276896e8c1f 0x74e2be81d3154d)) (q (w 0x36542c983eb0c09 0x217430243eb8afa 0xfac11b8d7d0b1e 0x74c362857d142e) (w 0x1afc28187328b1f 0x143c5c3463f8b1e 0x163c35f87330c7e 0x8a42d88b5108ee)))) (q (q (q (w 0x1d122c7c57d0d8a 0x41433a8b8708aa 0x163c2f1893519f2 0x8a45a885b108ee) (w 0x1b1419988cd0afa 0xfaa082cdd11282 0x15f408285930de2 0x24d2082c1d30d7e)) (q (w 0x1e8420489ed00ce 0xb5417582f31042 0x66c25a8b510d32 0x1d146e881bb0452) (w 0x182432a86210b26 0x24dc35183630e92 0x1cb46d08947128a 0x74c08287210e4e))) (q (q (w 0x23342be8333000e 0x19e18d86c50d7e 0x357c17f840719f5 0x1b142be8d4307ca) (w 0x19e03388cd020b 0x31e40cdc509170d 0x1c9c2be83e50bfa 0x19c3948937142e)) (q (w 0x193c1e340678d7e 0x389c61b8e1883a7 0x101e33f8af887d7 0x35f2204caa90029) (w 0x15f43a486bf0caa 0xfbc22a8cfa8b1f 0x33c31b857d1372 0x15f43a4870515fa))))) (q (q (q (q (w 0x159c2c786bf0e66 0xfbe3028d2c819f 0x33e03387a5019d 0x317417484bb1a2d) (w 0x4fa0eec57d03ba 0xa469e413f8aaa 0x32467d827d03c6 0x9241f745559b2a)) (q (w 0x2c5ba82a714be 0xc7c5a8840309b6 0x15f435f86c50632 0x1b1452485290192) (w 0x15542be852907da 0x2f5c3828a5e854f 0x164c69681dd0492 0x77635f80c90afa))) (q (q (w 0x148c458818519b9 0x12e43458a13131e 0x24144c482bb0f02 0x16dc1248a5e8633) (w 0xc643948d6307de 0x1afc59c81dd08a6 0x15541538ca90c12 0x19c06780c90afa)) (q (w 0x1efc3428ab883bb 0x1a1459442a795da 0x15f442e8a808633 0x33ec13e81e30052) (w 0x25ba1f6cd950192 0xfb21f7c5e30e52 0x32435f83ef07ca 0x114e1e8898c87db)))) (q (q (q (w 0x19c06781dd07d9 0xfb63658b1c83bb 0x136e36f84f71a2d 0xbcc16a84bf0d31) (w 0x32c42c885930376 0x21243a6824d0bea 0xd8c351898f151e 0xfe43c044f788a6)) (q (w 0x195417385af09b6 0x13dc696825b0be6 0x108435f8d5d11b6 0x15f40ee8b6d18fe) (w 0x33c03380c9000e 0x221a033c067177a 0x2192067c0dd0a3a 0x120c247841d00ea))) (q (q (w 0x148c3b48c0283bb 0x7761fe81dd1912 0x17420e84710335 0x3cc06781dd025a) (w 0x363c1fe85191912 0x6644a085e3126a 0x1b141998007126e 0x355c5c340cf977a)) (q (w 0x12cc4ec8231190a 0x1afc3628b0f07fa 0x66c27589348337 0x24dc35f80cf0e66) (w 0x140c5c340cf977a 0x129c20e83f90a1e 0x1f1c070886500ea 0x19c49c8c211092)))))) (q (q (q (q (q (w 0xccc00383631282 0x2ef40678d4d128a 0x66c6b189468337 0x33e3628bbd019e) (w 0x221c0498a0d0b55 0x7045e240939766 0x77657a83348337 0xb9e03380cf11fa)) (q (w 0xaec36585130125 0xb9c49b8d63128e 0x250403389390dc6 0x24da049c0cf11fa) (w 0x33c47e8d4d03ba 0x24e049894500ce 0xcd20eec4630669 0x24c36242e785de))) (q (q (w 0x123e0898c128127 0x245218cc31905e9 0x338400344db9ac6 0x1556670809289ef) (w 0x107c1fc83df17c9 0x404096805d083a 0x129c6f789030a06 0xac43eb87690e9a)) (q (w 0x2bb4452884910c2 0x24543658b1d1842 0x3741b7818d1ac6 0x23fc48388830bc2) (w 0x277c66a458f9216 0xaec2d587bf14c2 0x1a8c06e836f1ac6 0x34644484593800e)))) (q (q (q (w 0x163c00385930b63 0x144c067809300ce 0xf422aac555000e 0x15562aa858f9a9a) (w 0x164e35f856f1911 0x2264424874d1821 0x26fc1b18513151e 0x7046a683d11ac6)) (q (w 0x243c4cb80070d4a 0x33c033855519c2 0xeac59b45558126 0xefe29483be8be7) (w 0x324c27a847b10a9 0x12cc1fe8c891886 0x17d42948a268beb 0x13ac4bc45f58966))) (q (q (w 0x24c4c485f50c7f 0x13ac4be45f58aaa 0x19560678c3c8c9f 0x13ac4be851d17b9) (w 0xbe419780071a32 0xd8428e888c85f3 0x3464536867592fa 0x66417c84eb12e2)) (q (w 0xcbc00385f500ce 0x16d217cc6550126 0xefc18f800b08f6 0xefe5ae84e309be) (w 0x267469a8a6f1165 0x664003836114da 0x380420183be8cab 0x19c32a85090a32))))) (q (q (q (q (w 0x12cc19785f5002e 0x13f21dfc09305f2 0x5c1df80d51626 0x37e21dfc2f90126) (w 0x34d44528ac91a92 0x33c1df8883122a 0x1474259832f000e 0xefe50b809305f2)) (q (w 0x8cc0498e5105f1 0x1a17cc3bf0aaa 0xbe436243bf88c6 0xd5c1c58a2485f3) (w 0x34644be42d985b2 0x1ffc4ef8b808cab 0x57a345c5e10d42 0x3746f04691828e))) (q (q (w 0xf6c27e46df86c2 0x29b444580d50e0b 0x1cee15d80070b8e 0x25ba3adc693144d) (w 0x34644c685e30e76 0x26347068df7000e 0x1b1419780071a32 0x17d417c8981120a)) (q (w 0x19c06780930aaa 0x310c32c8d0a8127 0x236c04986bf1626 0x1c243df40cf926e) (w 0x65c1b183c705f3 0x18ec35f842110e2 0x1556254886b0572 0x16ac59486090f45)))) (q (q (q (w 0x37447788068beb 0x2b4239dc3630d4a 0x1e5e4eb882b07ce 0x1e5c43582f91cbd) (w 0x22c439d888f0bae 0x21c44c7836314d2 0x155435f8421195a 0x70449b80930c76)) (q (w 0x33c4b780671302 0x24145de8936819f 0x33e49b84f7019e 0xbe628a85070015) (w 0x33e0678d5d0125 0x155624a849f170d 0x1f7411881dd11f9 0x342c64a83df170e))) (q (q (w 0x1b1406780670aaa 0x322427a89350126 0x2d6c19a41dd926a 0x13ac0ee455580a2) (w 0x34945b041dd819e 0x77239dc4250d26 0x2c4c4ac47a399c2 0x13241fe834511ae)) (q (w 0x1b1419886bf019e 0x28921a2c1dd0126 0x397c15c87bd080e 0x31ec2da88690c12) (w 0x1a5472083850802 0x1cec40a820b0e7a 0x22bc225888d0bae 0x31843658de306c6)))))))) (q (q (q (q (q (q (q (w 0x19c4be89711206 0x1c35f8727019e 0x24c36283310f46 0x33a033c34503ba) (w 0x33a033c06709d6 0x1afc390806712d6 0x19642c140678126 0x334c151804f083a)) (q (w 0x15f4033830b16a2 0x33e15d89768127 0x355c20e847117e1 0x2fc20eec3fd1912) (w 0x16d44b4847b1aa2 0x1b403982310fda 0x322425983fd03ba 0x69c0ba41dd8d8a))) (q (q (w 0x50c28584f50a06 0xf7c22684148287 0x144c597889e8417 0x26fc39985e1057a) (w 0xaa40a1820b1baa 0x5f46a1899d0b6a 0x1cc03687ed0462 0x9541c788c1070a)) (q (w 0xd8c03a887b032e 0x7744bf85e3138a 0x1b1435f8a05000e 0x1d9c598414380ce) (w 0x131c06a812d068b 0x12dc0cb8143081e 0x1cc03a87ed10f6 0x19c081805d00da)))) (q (q (q (w 0x25fc2f189c506c6 0x50e502800703ba 0x1d6402080450105 0x71c5d581fd0bd6) (w 0x1d741898a011a3e 0x29844ef870904d2 0x1ef43df87c313b6 0x65c12a83c7071a)) (q (w 0x1ae416b830b014e 0x2ee2020c3630206 0xb34399850f0a06 0x8fc155804110f6) (w 0x19c2cd831707f2 0x350c4ce86bf136e 0x2714003821502fa 0x28140ee897f0bc6))) (q (q (w 0x1fba022c0bb0286 0x1afc022841d0ae2 0x1160a181dd12fe 0x1ccc56e86630f9d) (w 0x107420d857107ce 0x107c2b88d748107 0xc5c56e823f07ce 0x23e402280830802)) (q (w 0x25fc2f186bf02fa 0x1160a18a0503ba 0xb42041caf5131d 0x2b9c2da865b053a) (w 0x26fc47387328287 0x5f46a1899d0d7e 0x7764e28045122a 0x1bcc0ee8d5d0105))))) (q (q (q (q (w 0x350c35f8045122a 0x1f745dc408382fa 0x834285851b137e 0x1c163837f1a32) (w 0xc2c37989c50106 0x26740228915001a 0x19c35f817d1a86 0x7f6172834c8107)) (q (w 0x20c0fe80451c25 0x1fb2041c06702fa 0x1cca12ac07100d6 0x9a671a84a70a12) (w 0x1afc20089d718f6 0x107c2548268853b 0x23e414e8add07ce 0x12b2134c0830d7e))) (q (q (w 0x15c414ec98f12d6 0x107c20d83f9089a 0x1ccc24a829c858f 0x2aca168c571053b) (w 0x108425684711912 0x2b74200841d07be 0x20c35f82c707ce 0xa74134898f11f2)) (q (w 0x2b74200841d07be 0x1afc13482c707ce 0x1bea14ec8f90106 0x171c2f085790b0e) (w 0x14fc4df85b70d42 0xa746a68d5d0926 0x2b74200841d0906 0x9a416383db07ce)))) (q (q (q (w 0x267435f88f900ce 0x11448a817d1a86 0x9c3f642698106 0x1a4c2da84c7009e) (w 0x10842568c7908e6 0x15c44c7844d05a2 0x95435f84110826 0x1fba12ac08304d2)) (q (w 0x131c25a8bb90a1e 0x10544bf83f90aaa 0x23e4033830b1a16 0x95413480450d8a) (w 0xa766ae898e84ab 0xc1c37981dd09d6 0xcd435f817d098a 0x1a5436280450616))) (q (q (w 0x1346c7897f16f2 0x20c12a83e70fda 0x2c1a022c06704d2 0x178435087ff13be) (w 0x7761b18d7e8107 0x107202dc38700b5 0x148c51842559c3e 0xb1e5418d1e84d3)) (q (w 0x22da168c38f1aa5 0x1ec46bb43178722 0x138c29180f30e02 0x18241a6c39109be) (w 0x101e03383fd0b6a 0x29c18881f10619 0x6ec59241f18616 0x1a542bc81eb060e)))))) (q (q (q (q (q (w 0xfe4693862b0b6a 0x15561fc896c8a7f 0x178447585850d15 0x2de45c8458593be) (w 0x1a845608b288b0f 0x198e2f089068cb7 0x138c2da80f30b4d 0xc2c3ad8ad489c7)) (q (w 0x128420f45a780ce 0x24e0498bac8d2b 0x1ccc4158e430ad9 0x156c089810d0aa6) (w 0x14f6081853c8adb 0x1c061c88e1b15ad 0x1c2628785030021 0x1c2431b85030029))) (q (q (w 0x1c4fd850f1aba 0x22441b487ac8e13 0x1f1c4ef8cbd120e 0x83239dc857109e) (w 0x2762da8481013a 0x1cec44c83691985 0x120636583911956 0x15bc289809d0c12)) (q (w 0x2814033830b00ee 0x353408283d10d7e 0x358c0228d5d002e 0x2761fc8493083a) (w 0x16d430485130901 0xfe420e809d009e 0xf444fd87090926 0x357400b8d4d020a)))) (q (q (q (w 0x28140338d63008a 0x2b9471c409d800e 0x2a240c49d0926 0xf5c669850f07f2) (w 0x12d425b84810b0e 0x357400b809d0d26 0x1c50280670616 0x12063278452813b)) (q (w 0x198c4bb8af51301 0x1f0c4ef881f0dd6 0x127643083c70f7e 0x127431fc63f1311) (w 0x5dc1aa885b0902 0x1c3438582a9060e 0x107c66680290c12 0x2f6c2268733034e))) (q (q (w 0xfe45b0800b0a32 0xf5c669811d0412 0x1afc50280670616 0x12cc25a86930d2e) (w 0x5c25f84c1096e 0x10045bc841a893b 0x127c32c8da68cc7 0x1c360058d3e8e13)) (q (w 0xd5429e8a3b0901 0x69c15483070766 0x11418580710052 0x2052154c19900ce) (w 0x188c15483b389d6 0x19c185811d0e92 0x25bc2f6888e8553 0x1c3428d82a908a6))))) (q (q (q (q (w 0x1142af8709083e 0x12741fc84210e42 0x130425f866319a6 0x1a4c25a84b3096e) (w 0x2814033830b0d2e 0xecc41542a98d7e 0x398224ec6ef0767 0x1c1a260ca0509d6)) (q (w 0x32b44c4855f8bc2 0x6341b48ca1008a 0x26042f6c88f0d42 0x142c2608453120a) (w 0xf941d980150a12 0xff4200849d07be 0x27ec502806707f2 0x17b4229449d8552))) (q (q (w 0x130603385090a16 0x276c3ff8d3b0b15 0x6ec56387bd0f7e 0x7f41c882bb0b8e) (w 0x1bcc0c68a191312 0x2e8444786e30842 0x15e41ed86bf0d76 0x19c185800d19a6)) (q (w 0x26042608015093a 0xf7c502890507ca 0x1e140f245ed8dde 0x125431081e583fa) (w 0x1be451d873306aa 0x188e1aa86c08c43 0xaec2f085c70a7e 0x18840228cad1312)))) (q (q (q (w 0x241407386bf00ce 0x260422986a1140a 0x31d229fc6ef07ca 0x3314399814302ba) (w 0x22c4435813b0aaa 0x14fc0bd8185032e 0x19c18585ed0a3a 0xb94006849d0d7e)) (q (w 0x2604260801501ce 0x1b14502890507ca 0x25ba09dc6ef07be 0x4ec07981030b4e) (w 0x27da09dca0500ce 0x192c5df82610c8a 0x15ac56b8dd9050e 0x108c0f5820d10ae))) (q (q (w 0x138c02285b50f6e 0xe3c22d89d908f6 0x148c27a88a5002a 0x169c64480f3021a) (w 0x166c23189030332 0x3450280670616 0x50e37783e507be 0x50a0aecc771225)) (q (w 0x1274154813b09d6 0x240c02c8b0e8277 0x1c6c31b810508c6 0x27ec35f8a05195a) (w 0x16d412a8d3c8287 0x322402c804d09ea 0x118c48187e10b4e 0x1afc50281430126))))))) (q (q (q (q (q (q (w 0xaa42758e6313f6 0x1c04e813b093a 0x1e5c24b878080b3 0x223c435850b0a36) (w 0x112049c18d032e 0x40c3808ad71586 0x16d44b7868d03d6 0x11cc6448b9b0b5e)) (q (w 0x442388497092a 0x50e4828067089a 0x147445881a708fd 0x18ac02287330986) (w 0x16d43ee896f0c12 0x13c00882b90b4e 0x10741ef886b009a 0xc2c0a1841513ae))) (q (q (w 0x26020a1c90500ce 0x50c28484c1020a 0x164482882b0126 0x27ec24e8e630276) (w 0x1c35f8a050552 0x1c2c4af4059813a 0x27615d85aa8127 0x23a082c3691119)) (q (w 0x23e05b80b304ea 0x25ba059c0110541 0x634664413b9cc2 0x19c4c0888f08a6) (w 0x36e428380b28287 0x5405941a78a2a 0x9563d88caa8167 0x2352130c0110e19)))) (q (q (q (w 0x223436586a10722 0x2ca13ac97112fa 0xd8451042a189ea 0x8a46ed820c8553) (w 0xc2c23b862f16a2 0x83602c82ef00ce 0x118e286851f0165 0x11fe28485190165)) (q (w 0x127644683910551 0x15e4320864315ed 0x314c3fe8a3d0836 0x18242f781eb0462) (w 0x3cc20383350a46 0x363c3628c89069a 0xe441548899179e 0x66416b830b0b36))) (q (q (w 0x1c6c022849d0966 0x1084352851d0d7e 0x19c02c82ef0bc6 0xe441548986880f) (w 0x1afc394871b008a 0x16403386a5080e 0x15f44e3847e880f 0x1ca41f789810966)) (q (w 0x108402c82ef0d7e 0x14741b0889087df 0xe446c780f31aa6 0x178c16b89710332) (w 0x1acc1f7805905de 0x19c35f871b008a 0x142469e8c80893b 0xf942fe8b4f041a))))) (q (q (q (q (w 0x16417785e31a86 0xcd42ff86c50afa 0xfbc24e86c51a12 0x16417780670616) (w 0x3214059420d880e 0x107432c84730b06 0x7441468b4f0402 0xc2c1fe83cd1952)) (q (w 0x74635f86c500ce 0x15f410683e51501 0xf8442e8cfa8403 0xc2c19a8b4f0402) (w 0x1b1402c82ef00ce 0x1afc6818cfa8403 0x19c1858335169e 0xa36362805905de))) (q (q (w 0xf3620686591759 0x3684175c2eb0811 0xf342c383b30026 0xcd46e88bc9051a) (w 0x74410089271a4a 0xc2c2be86c50d7e 0x746033805905de 0x50c100c4eb04e9)) (q (w 0x9d610680670a16 0x7441fe8cad008a 0x8c432c841c851b 0xcd414685af0b66) (w 0x16417780670616 0x382a146c6c50d7e 0x114c4b788b114ea 0x83402c82ef00ce)))) (q (q (q (w 0x223453a8a96879b 0xf34275897d115e 0x2ac05481710a7a 0x334285837f050a) (w 0x321420e87ab01a2 0x8c4116803f16ea 0x334c38581eb0452 0xc2c2d785b30b6e)) (q (w 0x19c02c82d705de 0x3435f86c5041a 0x1baa01fc28d097a 0x1784054ca011506) (w 0x25c444680ab94ea 0x8a6177897d12f2 0x26244c080ab111d 0x142c11484eb08a6))) (q (q (w 0x19c02c82d705de 0x180c01f83fd041a 0xbac0e8820d051a 0x12d4546403f802a) (w 0x2bc0b983cc8157 0x12b4114823f09d6 0x16416b86590b5a 0x112057c20d00ce)) (q (w 0x2bc66687490286 0xd2421284f50066 0x12d426380d105da 0x2c1f380ab083e) (w 0x100408e83b300e6 0x1afc0e8820d07fa 0x19c1858335007e 0x2ae362805905de)))))) (q (q (q (q (q (w 0x81c1188c5715b9 0xcd40558e630b66 0xbbc033830b007e 0x1cca01fc6c500b2) (w 0x1afc01f8d251a4e 0x11bc458403f841a 0x107411883348157 0xc2c23d84710b6a)) (q (w 0x1b14033805905de 0x37aa057c3fd09be 0xff426f80af09ea 0xb1c50040af8d26) (w 0x262444785e101a3 0xb5c11484eb1302 0x476106806700b2 0x9d40228cad0a16))) (q (q (w 0x74401f80af1bd6 0x6641b18b628287 0x164275897110d2 0x21ac15e804082e7) (w 0x5cc4b789851302 0x4242388719070a 0x18ac2da8231083a 0x2ec19a8733042a)) (q (w 0xbbc185859b0862 0x1a34106806700b2 0x2bc35f86c50372 0x10940a183f903a2) (w 0x10631d803f0d26 0xcd439982071cd1 0x19c185863b0082 0x1afc106805905de)))) (q (q (q (w 0x1060a183f90d8a 0xfe43ee849519bd 0x19c18583350c7e 0x2bc362805905de) (w 0x2e820b9c143007e 0x50c10681730082 0x83401f80af0902 0x82c1fe864e807f)) (q (w 0x10601f820d08a6 0x2be1ef844d1a15 0x50e51182311aad 0x4760228cad0239) (w 0x19c057851b0402 0x10401f81d1041a 0x1b2c12a8d7682e7 0x80603a86948373))) (q (q (w 0x29844ef88df148d 0x74c3df86cd0912 0x178415e80e115da 0x6e40228cad1312) (w 0x2614033830b014e 0x6e60cb805906c6 0x6e41c88609193d 0x65c6a9805b071a)) (q (w 0xf7c1b1820110d6 0xfc21e805905ae 0x1ae40e889810082 0x19c0b9896f0206) (w 0x6e40a186c48373 0x24c2da4143807e 0x289c26f82310ada 0xfc10683fd1aae))))) (q (q (q (q (w 0x1b1435f869302e6 0x328408e40938286 0x804435851b032e 0x5cc1b1809307be) (w 0x1a8c01f81d100ce 0x19a01fc0590082 0xfc02c82ef1c26 0x22444ef8c20807f)) (q (w 0x38f428787f10f5e 0x144c45b888d01aa 0xe4415483631aba 0xf443518d63008a) (w 0x19c02c820d007e 0x10428988988083 0x358c02283910552 0xf4435180671aba))) (q (q (w 0x10602c820d007e 0xfe0208593007d 0x1d340bf88490cb5 0xd8c35182f30f4e) (w 0x1161b183168083 0x1a8c3738a831afd 0x19e06e836f00b3 0x251a049c333000d)) (q (w 0x27bc610411d977a 0x5ce2818bc08287 0x1afa0dcca05000d 0x1b2c57641d18ade) (w 0x1f3412f85dc8403 0x1fac4f18d130c9a 0x31b44f68801103e 0x27fc41e8843108a)))) (q (q (q (w 0x93c2bd86af197a 0x1b2c2dc85e10c16 0x8362bd8d6c8417 0x5ce6b18173083d) (w 0x140c28881c31771 0x70e39684a5174a 0x9041998c83000d 0x1ff453c85a503d6)) (q (w 0x1adc35085e1076e 0x114a12ac5b90af6 0xfc412a825f8a22 0xfc4d48567083a) (w 0xeda12ac9bf02fa 0xf4435085e10ee6 0x2f0443d82bd0a0a 0x26fc2dc8483094e))) (q (q (w 0x296a13ac03f1352 0x9d412a42858a06 0xf7c1f2899d0386 0x5ce6b1817307b6) (w 0x70e19980e712ad 0x3cc0818b4112fd 0x29846bf825e84ab 0x37412a812d0ec6)) (q (w 0x1c289889f06c2 0x1fb40cb817d0386 0x1cc03a806d10f6 0x7442b3817300ba) (w 0x4766b1811d1ac6 0xa120b9c39119ad 0x395c6ae850f002e 0x1fc41358b8c84ab))))))))) (q (q (q (q (q (q (q (q (w 0x250449d8ccf1152 0x2232135cbbd007e 0x9ac1c88e3d0552 0x21243e387b711c6) (w 0x1b8c12a83630296 0x11e41f884930a26 0x1a8c28785030166 0x4740e88d63000e)) (q (w 0x84c16982428297 0x103c5c48279011e 0x10c42638d1d0386 0x52c199894f16b6) (w 0x5c3718bbd007e 0x11e41fd84930a26 0x52e28785030166 0x52e0a585750d7d))) (q (q (w 0x70e4a080e110c9 0x70c16b8e3d0451 0x2a3c42487c70f6e 0x8a637186a306c6) (w 0x2b12135c18d10b1 0x250449d89390d42 0x9d41358a3a84eb 0xd540aa8d4101e6)) (q (w 0xccc1728a4d162e 0x13142188229000e 0xf2c23e807500da 0x2ef401f841d082a) (w 0x18da0aac0170dc6 0x52c25b84bf033e 0x2cc249815507f6 0x474289850f0a06)))) (q (q (q (w 0x2b8a08ec1d104aa 0x4720a5c2d70722 0x4762b3825f1aba 0x127c1f08e471b79) (w 0x20f4245844482ab 0x17842dc8b3f13fe 0x1b2c2bd86af0c16 0xeda0e8c6cb0a56)) (q (w 0x7141cc422987b6 0x27a212ac2b70bca 0xe1c04a425f83e6 0x6be25981ae812b) (w 0x32f213ac5b91839 0x74635081d113de 0x37f213cc811000d 0x43427242858aba))) (q (q (w 0x17946d78588851b 0xb4e0758c40858f 0x354464989690fc1 0x13d471942eb8966) (w 0x17bc48a42ed9982 0x2f9412c89d9105a 0x360c6a8890716fe 0xc5e31d86ad0966)) (q (w 0x323a199c4ef1209 0x33fc1ef82eb009a 0xcd625989d917ca 0x105c2778ae51209) (w 0x128c5f24349809a 0xd243f082eb004e 0x12cc26f84fd12d2 0xc5c47e42eb99fe))))) (q (q (q (q (w 0xbac1f38d61098a 0x137c29188c509ea 0xbae67f80f30966 0xfd218bcc850669) (w 0x1d7c6fc87d108b6 0x242c65e82c71226 0x106c0268d00858f 0xb1c48383e51b06)) (q (w 0x167c0fb859d054a 0x1edc1868d3b0096 0x1ff440c800710ae 0xd342578cf5107a) (w 0x12cc26483910bde 0x33fc0798e570a46 0xc5c48a860b0d5e 0xbac488803f1212))) (q (q (w 0x218438142a587e2 0x22941768185072e 0x148c67f81150a52 0x2454305863b1cae) (w 0x244401f8909062e 0xa9447e42c785d6 0x240a152c3f1058e 0x6c42f742c789da)) (q (w 0x361453487bd1206 0x3404076888302ba 0x1b8c07d8173000e 0x6c60c2839d0d66) (w 0x323468042eb89b6 0x240c00384b30a8e 0x244435684ed19ae 0x245407d818505d6)))) (q (q (q (w 0x1a175c1b1071e 0x29846bf83171b6a 0x3544628d8d0f7e 0x1a0d8c1b1122a) (w 0x5741b180ed81da 0x6c461e42ed8dc6 0x6c617682eb120a 0xbae25c8d4917c9)) (q (w 0xcd63138d910e25 0xd2635183630695 0x94c6de86e11539 0x6ec16a832b119e) (w 0xd243a682f105ea 0x2d042918b03070a 0xfc0a588fd022a 0x22943518363085a))) (q (q (w 0x244c65689151bc6 0x6642598d5101aa 0x309437787e084a7 0x1c25983df02b2) (w 0x238c28d815c8693 0x14bc4e988570f8e 0x245435788a5072e 0x244c01f8909195a)) (q (w 0x2132129c2530692 0x1b3441e8a8513da 0x2cb452386eb0f76 0xac43248645048e) (w 0x24cc2ec83c7067e 0x91e24286a30332 0x15aa1a4c6a30e8d 0x640638523048e)))))) (q (q (q (q (q (w 0xac43cc87590102 0x176407083c7067e 0x53c0a683490f7e 0x24cc441874b0fee) (w 0x23fc351851b1662 0x35421e88c51216 0x6642598d5105da 0x39346c68d068103)) (q (w 0xf041c2821f11fa 0x24541ff8316843f 0x87c3de89ed11d2 0x3bc68080c70a46) (w 0xbb40cc8081000e 0x94c48784b31aa2 0xfc4848913118a 0x32cc3de4081987a))) (q (q (w 0x22944718397043f 0x35242918be50aa6 0x242435784b31682 0x14bc10f4247807e) (w 0x1a10fc8e3072e 0x45468088fd02e6 0x3cc10f88a50226 0xfc48486af048e)) (q (w 0xc6a10fc2ed0332 0x2d046b481151a02 0x5940eb42478ab6 0xf1c0a682b70726) (w 0x1d2c48785d918be 0x2cc465687bf0fe6 0x220c29084f30692 0x34043f0800701d6)))) (q (q (q (w 0x242c47f80c3022e 0xbb40cc80d50ace 0x91c45281b111fa 0x244c040821f122a) (w 0x12cc10f891505d6 0x1a0d8c0811226 0x6c461e41d79636 0x12e43c987e08363)) (q (w 0x15fc5f283ff0db6 0x360c4ec83e7062e 0x13f4040803f0966 0x15645f2421f8362) (w 0x334619424789ea 0x35a472b87e114b6 0x792129c8c51682 0x2a8400387e106aa))) (q (q (w 0x10741cb8de3009a 0x22946a487fb08f6 0x13d41238be514b6 0x1a84105890f04a6) (w 0x360c1f389070afe 0x12cc27e821f122a 0x231448584c90332 0x20401f89091226)) (q (w 0xb9400340818362 0x79658a80068363 0x23540ca868515c5 0x1c52105c6a306c2) (w 0xddc003421f875a 0x76e0ed8006848f 0x1a0e7c1cf000d 0xc1400342538602))))) (q (q (q (q (w 0xbae4e6800685cb 0x1a176c9cf000d 0xcbc00343018606 0xc1618380068607) (w 0x1a183c309000d 0x2744003430993ea 0x3c617780f08637 0x1a074c0e9000d)) (q (w 0x39c00340e381c6 0x3be077800681cf 0x1a17fc2ff000d 0x27cc00341d583aa) (w 0xcb61968006865f 0x1a170c2e1000d 0xbbc0f141e183c2 0xd2e1bd800683c7))) (q (q (w 0x1a1bbc379000d 0x2c6400343799602 0xdfe517800686f7 0x1a1ccca65000d) (w 0x2a1c003437386e6 0xf3658b80068767 0x1a1f7caa3000d 0x2ad4003437586ea)) (q (w 0xa7e14f800687eb 0x1a203cb8b000d 0x2f84003440996fa 0x10f66148006881b) (w 0x1a222c9fb000d 0x2aec003445b9a02 0x122668e800688f7 0x254224ecd41000d)))) (q (q (q (w 0x56400344ad85de 0x12be69c800682b3 0x1a25ecb5b000d 0xb8c00344c190e6) (w 0x130e6cb800685c7 0x1a271ca53000d 0xbbc2f145059abe 0x14f66d980068a0f)) (q (w 0x1a29fc2ef1c49 0x293400345558dde 0x15b647680068abb 0x1a2c1c6d9000d) (w 0xbbc3fc42098412 0x13e617784f88b13 0x1a064c0c9000d 0xbbc01a459394ae))) (q (q (w 0x7f60fe8006806b 0x1a177c2ef0791 0x27b414440078276 0x4ee41a881f105a) (w 0xa26088810b1029 0xf26285851b0165 0x28f22cec6cb1509 0x225a2cfc1f70562)) (q (w 0x193460c833b12ba 0x20bc4ef842f19b2 0x27b47358835103e 0x1a9c35e87d9105a) (w 0x2b6219dc6cb0d36 0x14e429d839b073e 0x1d4084439b8a66 0x14ce1b486c0873f))))))) (q (q (q (q (q (q (w 0x270229cc2bb0a01 0x34c22d3c58f0a22 0x1b8c3f845ad8c32 0x107a2dbc50f0b4e) (w 0x2442018c08f0062 0x8a420b45e386a6 0xc41cf8479134a 0x21da018c9991376)) (q (w 0x20042f1803108b2 0x1bac42488430f8e 0x1784350850f16a6 0x6341b489bb1332) (w 0x1efc22c40319136 0x226c1b485850453 0xfe4281891a873f 0xe7c2dc841d134a))) (q (q (w 0x2d4a1cfc50f10ee 0x211437545e58212 0x178435083b702fe 0x279426345ed86d2) (w 0xf6c20b857508ee 0x17944d28b530bda 0x36fc4dd8031073e 0x226c2db89990a1e)) (q (w 0x16143df40318b4e 0x1d447b85e317d6 0x1162050c9990142 0x1784050887709a6) (w 0x226c0c683691332 0xc42498b528143 0x169c4dd85b70142 0x2863df80e08063)))) (q (q (q (w 0x1efa018c5130061 0xc21cfc3530692 0x5741a440319ac6 0x124c18745858dc6) (w 0x124e271853c861f 0x65c15e82a701c1 0x1a4c69842a786c6 0x107c02884bd0412)) (q (w 0x38da104c555082a 0x3bc01c84c701a6 0xe62aa896503c2 0x28ca069c67b0bb5) (w 0x25ea1b6c36d038a 0xb0c25844e389d6 0x6c419783750de6 0x2444478841d12a6))) (q (q (w 0x23dc2118192865f 0xefc19789bb083a 0x1ce20c9c0fb073a 0x5a41b5803d0122) (w 0x321c06d82f5025a 0x4bc53087670ef2 0x267c6b587af0f6a 0x64c16b86a501ba)) (q (w 0x296c23884c707ce 0x326c1ce80fb0a42 0x258c4d788bd12be 0x13d429184b311e2) (w 0x63c2b386b30df2 0x25ec6c189991136 0xf46a88c08807b 0x4b201ec97b0966))))) (q (q (q (q (w 0x156c45e80fb1526 0x1d9c42488c31386 0xb5c50087a90e9a 0x33fa048c18f12f6) (w 0xffc20b80db809a 0x244073815912ca 0x25ec28c844d1382 0x362a048c4c501aa)) (q (w 0x4b44d2876113b6 0x10c44a9804d1b1e 0x4be02e80fb11e2 0x4bc0738cb7133d) (w 0xe7407d805d004e 0x270c45e8471082e 0xce4604891b14b6 0x23c406a84c50122))) (q (q (w 0x2460c784f512f6 0xf44e18d510671 0x226c4bd84b30122 0x13d4226891a807b) (w 0x64e4f088c2825f 0x4be20d83f7025d 0x2762197c1f31469 0x277c18c43398966)) (q (w 0x2a218cc6a314c2 0x67a054c3610d0a 0x18ec059419f87ce 0xd24417436b8876) (w 0x3741b7843b8d7a 0x143c0d7836a8963 0x1c9469941af8a06 0x9961328c9886d7)))) (q (q (q (w 0x20c1ae80230921 0x20e2f089df178a 0x124636d85510e21 0x16de16b83611aa5) (w 0x25c22edc3630ce9 0x6ec60d89930786 0x52c17980d501be 0x182c5b286150ce6)) (q (w 0x2a7c0fb894912ea 0x1adc16b8d5301ee 0x27b44ed803f12e6 0xf043df8a610f7a) (w 0x348c3c240f78722 0x397c4bc88690952 0xbc453087bf06a6 0x7de48181bb03c6))) (q (q (w 0xfc410b821d0b49 0x25fc1e582f10d5e 0x32b432e83c70e9a 0x25e43df88091092) (w 0x25f41cf83491a3e 0x16642bc85df0de2 0xf9401f8973154e 0xcc0fb42178bb6)) (q (w 0x240c01f80d5042e 0x7de1f285db0d7e 0x264c00280291b81 0xf9401f81f705de) (w 0x12541fd83ca83ef 0x1bc422a80110fe2 0x78435f8591102a 0x34c44c98693096a)))))) (q (q (q (q (q (w 0x2a420f0c3e50aaa 0x1bc44be810509a6 0x24d42cc86bf0bbe 0x634362830305fe) (w 0xf940f080ed111a 0x2234289896e83c3 0x85c179c18d0332 0x35fc49a42178d7e)) (q (w 0x2124481874d177a 0x25f42ed8d1f042e 0x166435f85df0de2 0x1134137421787ca) (w 0x370420f841b0b12 0x9be362803f046e 0x7da1e1c5131119 0xf940fbc26f05e6))) (q (q (w 0x264a10bc0d5042e 0x7de1f2821703ee 0x7dc04981e11205 0xe4454c41e18d8a) (w 0x1cb44bf897903ef 0x240c49a80071ac6 0xfc4b9809309ee 0x1e4b886c50d7e)) (q (w 0x1ca4396865512f1 0x14741a18a6c842f 0x25bc0cc86550bb6 0x25c40038903042e) (w 0xe02137c6bf03c2 0x182440a86690506 0x12a40ce87eb17c6 0x14ac15588690f9a)))) (q (q (q (w 0x175c1e38e5f07d6 0x22343df8809109e 0xd8c22588af0fbe 0x25f435786cb1bc6) (w 0x25e4656872712fe 0x25d4173819904de 0x25cc2de8c610af6 0x240c10b896f007e)) (q (w 0x1b140f08971000e 0x7cc54d40078d7e 0x9be721841e842f 0x34a0a1c14313c5) (w 0xe441be86851af6 0xbce0f98cbe8507 0xdf627784a512dd 0x14820cac195073d))) (q (q (w 0xdbc0ca4381889a 0xfae1b78348832b 0x270224bc49717f5 0x17c43a24195832a) (w 0x1872269c5211bd6 0x7844bd452b89de 0x263c650893683c3 0x2ef4351836f0316)) (q (w 0x2634447886b195a 0x12940f084eb1316 0x14fc272852b0952 0x1424698802700ee) (w 0x125426984b509ea 0x105422684a50952 0x134a2f1c3e50836 0xf3e1e785190a12))))) (q (q (q (q (w 0x22ba2f2c5110c39 0xf041c289ad02f2 0x1f403d894912ea 0x30c0c5812d029e) (w 0xf544348d93018a 0x170c481819f00ea 0x1d2c3df882f0d7a 0xd2430389730ece)) (q (w 0x183423a84791662 0x22344be8c8106de 0x1a7c1f28e3b0686 0x240402e8503094a) (w 0x15dc056866c80fb 0x1794276807c815b 0x178c295850f09de 0x9c01a8d3080fb))) (q (q (w 0x263a01ac3e500e6 0x19a4304870b19a2 0x78a0bcc52308be 0x5e4138818b846a) (w 0x6ec60887a113da 0x13d42908dbd08aa 0x104401a853f1682 0x223c1e7898d1b06)) (q (w 0x178c1fe89830d52 0x5e6277807d035e 0x67e6c180c31681 0x24dc122831f047d) (w 0x1b2c2e68067194e 0x195c32e8491131e 0x16645a085df0cc2 0x13d40cf84370066)))) (q (q (q (w 0x1aa40bc841f0702 0xf3c4c6888f1306 0x1f46c181af07fa 0x178c1f28e3b09de) (w 0x14bc557894280fb 0x63c365819300ce 0x27044c5889b1386 0x195c32e86bf0922)) (q (w 0x16642418b410bbe 0x9c019826f083e 0x19e0d78d8307ca 0x360c033853f09c1) (w 0x6ec22540678966 0x58c09641799b7a 0x1d9c0a6820b0327 0x304450d87a90ee2))) (q (q (w 0x5f4656855b117a 0x360c06a818f02f2 0x1742908dbd0376 0xf3c27a8381083e) (w 0x5e61b783e5035e 0x1b142e9815503c5 0x262a0aacdbd195a 0x5544e0889b02f2)) (q (w 0xe046de841f0052 0xf3c03384f50a42 0x178c1f281af07fa 0x177c68f406780fa) (w 0x8d43a686691092 0x11dc3c281e31822 0x37042058411006a 0x226c03385e307ca)))))))) (q (q (q (q (q (w 0x55603e89c10376 0x5541fc8b531c21 0x19c03e897b0bc6 0x1e140c5866882ab) (w 0x325c01984771b82 0x24c42f88c050a0e 0x178c1f281550a12 0xce033807d12f6)) (q (w 0x197c1008bd51385 0x22f20aac5df0556 0x270c0b8884f170a 0x1c942ba83490152) (w 0x1da0bcc36f01ba 0x5e433680ad02aa 0xf5429f80c5031a 0x11e45d084771a62))) (q (q (w 0x1a4c2ef8411006a 0x37040ad840b1382 0x350c4d08aa70b32 0x38ec44d897b0066) (w 0x19c03e85e307ca 0x17c439386648067 0x104423b8d5d1742 0xcc01f8dc10816)) (q (w 0xce1f285e300ce 0x1b441989010a41 0x34c449882ef0d26 0xcc00284f90b12) (w 0x125420c403387ca 0x12dc13084ad07ae 0x1352033c3e51c76 0x39d203ec011092a)))) (q (q (q (w 0x197403b82370d8e 0x105455385910952 0xf541ec882b0836 0x38ec0338d3101ca) (w 0x146c285807d0a26 0x9ba033c3e50066 0xcc2858067006a 0x1414218403387ca)) (q (w 0x142c349826100fa 0x38ec076851b1a62 0xd61f280330aaa 0x10c420a84a509a5) (w 0x155471d83d50856 0xd601a83e50066 0x19e03e849f1c7d 0x1f628286930889))) (q (q (w 0x1f41f280670069 0x38440f040358066 0x19c276837c80cf 0x10dc6468e3f0a06) (w 0x13d42aa8e3b00fa 0xd425a83e50066 0x197417f859880cf 0x38fc03386bf0d8a)) (q (w 0x155471d807d086e 0xcc01a84b51a62 0x375c1ba403387ca 0x144c44d40358de6) (w 0x6640c6898b00cf 0x3160728d9280fb 0xe7a0aac06b092d 0x14744e0817986c6))))) (q (q (q (q (w 0x34c421280d512a6 0xcc4dd8693018a 0x1474540418b80fa 0x62c01983e50a36) (w 0x25ec2898e108317 0x62e0c580ed1b06 0x11545a08d490541 0x67e25980330dda)) (q (w 0x25ec259809109c1 0x8dc61389428123 0x30c0cf822b0122 0x62c44d891112a6) (w 0x13ac4bd8d83004e 0x352460281948123 0x26ec1f285550186 0x12cc0c5889b0066))) (q (q (w 0x13ac4bd8d8301aa 0xf44a140918122 0x24431b8c9117de 0x25ec6c184b3004e) (w 0x2460c5803309d6 0x38ec01380f10411 0x140c187818b07ca 0x656048898b0066)) (q (w 0x65428785110b59 0x2444c5803307ca 0x26ec1a48228832b 0x27041b780dd0066) (w 0x15540c5889b0a22 0x2444c583e5032a 0x67c1cf88f6833f 0x374019807d1376)))) (q (w 0x226c28889c106de 0xf940ca85550316 0x18da03ec0911316 0xcc6c1815901ce) (w 0x26942be80788123 0x2d4c1fd803880f3 0x140c18784170a22 0xe603e83e50066))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1823994134176776196),(3,136903560331350),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,1966243),(18,7674638256168252850309),(22,62871780292670594393186440),(23,419247152002633912475140212974032112369668),(24,1148549861475516536),(25,1974501),(26,626470506366834265832272707636),(27,14429757573),(28,1117018616769740852),(30,74961628766591402369531959),(31,2040039),(32,37782916828106973113630756),(34,4686036006801745813524),(41,1035923583082487951),(42,4612235513110284541984),(44,37783433354932895636430868),(45,4612217475622701891606),(48,10920940922624901677063),(51,136354542321692),(55,72845455256526777952116878),(60,76171477301772015748710502),(62,136354810896504),(64,9298280527665604337704),(65,4649875534353193507883145869301121670392905757),(69,72845344589573134576918664),(71,515044717463179285298995593348),(72,125908510883892),(73,136901614182452),(74,1751958533391704108),(78,1441220607818932253),(79,118210654445701),(80,228706002370577),(83,1491011),(84,563017580634611741),(85,554644894855761138465722785845),(86,633898146676410093217783095433),(87,15503909069),(89,131956026753228),(94,4686036006804967055413),(96,15827698258648691277843),(98,15369216147),(99,999917325649092740),(100,127008962437172),(101,6936696433976968110220),(103,13577366650333441073193),(104,563009330606391325),(105,13208422760010325221414),(107,1823994134915096582),(109,118210788663431),(112,175929444237329),(113,86321663205428),(115,10000425012),(116,86321663090740),(118,10537312308),(119,10000310324),(120,702643465285042229),(122,1787965338030366724),(123,5050849868033644202588214045089824),(124,1751958533391613983),(127,1787965339640979460),(130,963856090553565245),(131,1396163716932059167),(132,127007485730952),(141,1085469776657268881),(142,16711950505),(151,74961629032352715296014456),(155,38388007003775639509983263),(157,933445177628180507861923258416),(158,6420241645857945133211),(159,77077101530108795473338518),(160,76169300279688057769386131),(161,38388006967746293205024828),(163,102265185853586),(165,38387674687635794681921556),(168,9298240002969432629444),(169,13959757895),(170,113812608000135),(171,9298240004069145493700),(172,14429495348),(173,1035950524204638342),(174,1134999475543580712),(185,38388006990237899841339414),(188,4612194954325090631700),(190,17047003262),(191,3481957),(195,435579043897361968613270922093486078681105),(200,1441185968370720785),(201,84627131806909561951125512),(205,126035128867289459990110249),(210,140202162446495),(211,131956496515229),(212,94001324810660692282327078),(213,13872496543863466238055),(214,7181353014),(215,1843415),(216,12013690932),(217,896314743211597958),(219,9445881515601102094555),(220,16711491636),(225,11806997171149904248886),(228,10773132750418941878276),(229,124826276857169123924820030),(230,10773348927599370608644),(231,95119098552372),(232,2576175538829649066693219771400258),(233,34156213174242234534854688),(234,92919806599220),(235,1121500773102043188),(237,95118829854772),(238,1387177408398270484),(239,911231467998003576728762228781),(241,774711505958502453),(242,1121499673590276148),(243,9298240002969432760516),(244,139652406165625),(248,6287839163020111044943508718927876),(251,4685981958111746252841),(253,262460819745340580137078677510),(254,103365100068916),(260,8855468594057616572468),(261,4612122901679660310548),(262,4612194981816908152885),(263,7727890247903576009709022910128169),(264,1035923583082487942),(265,1035927981531652230),(267,4686036001304187674665),(269,12986944721041146249247),(271,1153061707037728927),(272,128456817514859390782857257),(279,292187098531873319065309487142),(281,1144052860529279200),(284,792344495188874540259801538589),(291,103915459944500),(293,1261090910939283464),(295,13245334270803194994789),(296,38388006967746293205008432),(297,846777896962129972),(298,35063018228437495063158829),(300,1693419988264484965),(301,102266259734690),(303,10920981455022487576612),(306,107598678058756990325628973),(307,8458079279276121550873565743300653),(308,1720497661725810743),(309,10470162465),(310,1207024624592855044),(314,13134644792563942072388),(315,1153054011731607725),(316,846777896961876020),(317,309519165776233357734404456468),(321,4685968447862754172966),(322,77076658808251026444042385),(324,7896030709700805820502),(326,999917328065093779),(327,933442456770242052457163513888),(328,886461786547801479550077362208),(329,886400735498763035597200941135),(330,572025880273813564),(332,105016045478050),(333,594274089346039146732810502280),(334,1144051210724032608),(335,828762948495392820),(338,968366286445273128),(339,37783212016548397403242513),(340,522451645326860317),(343,9408974517204422500559),(346,77077913371531361771774111),(354,4686036011199792324630),(355,117659019452456),(359,11363649245956354228265),(360,35665525535645875243835414),(361,756691059061342248),(364,4685927890723740713001),(367,131951932645510),(368,12282388532),(369,77075441242078467832651828),(370,828760198978109492),(371,101717040758837),(373,828757449729155124),(374,855785096552300596),(376,1387141674136010772),(377,38387896273771601955577897),(380,123708883837061),(381,14130714927699797540944),(382,314468205850073573737623715848),(383,101715899752500),(384,846777896961998900),(385,136901614297140),(386,846774597487591476),(387,846777896022474804),(388,56825417196149820548546612),(390,1396149973036613654),(391,131956496613585),(394,2810177),(395,1148536115768393768),(396,15385147566804842225684),(397,6936804526965497307188),(406,101717107875892),(407,38388006922686654344142880),(409,123156577591336),(410,77380661420846272885686447),(411,136351858475049),(412,17114521807),(413,2576175541247758991868556340953154),(414,11437512783995016241174),(417,963856087936049173),(418,1265580218794811412),(419,77078282306397989200248994),(420,1878069768117198868),(421,139100905775156),(422,64987511328579828742283317),(423,105015844151461),(424,732933046702085125956226564104),(425,1441214007192395808),(428,32038969464750270773895174),(430,1711436585662636061),(434,1441176622521909277),(437,9408924968811085684881),(438,4612194981816908029997),(440,8523364144837630902408),(441,851275997957562420),(442,1139514621251829812),(443,139100905906228),(444,846777897297674292),(445,1121499673590530100),(447,6789226065278165745716),(448,1135030266031120540),(449,2576165636820861038088427181686846),(460,9334881264244320411700),(461,34712080154090341327987238398079206686231716421663),(463,37783101097362937520324628),(464,311992928758686608703401328670),(467,1148522919883980959),(471,3969690555134157295794631275832246199942234148),(472,38388006967745190941876272),(473,846777894210412596),(474,59487456038678643604649163526769541223),(475,107598678099293235598630980),(479,1026874047126208553),(481,123709420126236),(484,16107815069),(485,15369633990),(486,828760199582089268),(488,138555177050236),(489,887298196832829572),(490,896305396087570564),(492,124804368744580),(494,178125984538628),(497,7748766872050815147554488925798470),(501,1878069767647240212),(502,572025879400980511),(503,76169374120717993496444980),(506,9371774752391269875764),(514,9408969982263881269300),(515,8449437545956878884916),(516,1022420481855488052),(518,968361341596360756),(528,16980582641),(529,13023973324872827199510),(530,14094147717),(531,15053020595190753755202),(535,314474553374993101358751350844),(536,932334193106534532),(538,2150079032935904588249800676261892),(540,3456759802610970293228846919682433648594952196),(541,309521584181342487388176687124),(542,9150431829659867054132),(543,886400735609443500039457857577),(545,9887819639268466335748),(546,14093951028),(548,8301967182756440096913),(549,572025875709853725),(553,138555176222816),(555,38388006967746293205024816),(556,1441220607818833937),(557,756686660007526440),(560,122060220391571),(561,139104328728733),(562,1080985970789310621),(563,60819442221795472521890746632105213990),(565,1148557008301383839),(566,886458763716739102561779728391),(567,4686035996356385349663),(573,6789203555527171481652),(574,13960265861),(575,16980508878),(576,138555176960124),(579,1697926886896574565),(580,7268863942936511954996),(583,1040449725516734599),(584,1153061708313092311),(585,631419242253896213419093295156),(588,72846562295392469364818062),(590,84672462872628),(593,1004416529646256264),(599,1121496923536334900),(600,37783396506511534104944669),(604,140202431144086),(606,896305396288897076),(608,855784545856962612),(609,57732997090154069860974644),(615,10330604571072852557832),(620,7231862353554629075077),(621,1121520013548699688),(625,136353804124257),(627,8191322758108935544991),(628,311994441502579288907440308268),(635,16711606324),(636,85771907293237),(638,14430011540),(639,1017936126030790834),(640,31132127499066211769253910),(658,1148549860804501616),(660,1080982120351064196),(662,138554371768492),(665,4612194984561660395549),(668,34155954712645874571542550),(669,2150173131189928875084353894891550),(670,1040435979809529908),(671,702644564997996597),(673,9150598493085333971064),(674,1391629878520086536),(682,13154541620),(686,103366442246196),(687,563012082606612509),(688,1144037465621446814),(690,13208364209366676987945),(692,2150190453584401461496005454520324),(694,1148554809278128180),(703,15436906723),(704,2576175541247943486333639845535838),(705,828762946817654836),(706,126036715503464122776092692),(707,127008761315463),(708,120409677684789),(710,13208413752811003355174),(711,16711950460),(713,828762947891413044),(715,4685981958111477760031),(718,572025875709968413),(719,38387564200826136200339488),(723,15100510328),(725,175930249445405),(728,68914527665196939723743260),(731,35665599322623819349467158),(742,314474553374993096960435986461),(743,1032535088501609035725523034132),(747,100615985537171),(748,1441220606745362485),(749,117653516034101),(750,1819524075560099884),(759,1860056471401062422),(761,9408879910273146044591),(762,7708108003858232444808992957833245),(764,1715933584461996064),(765,77380144857956366622785709),(768,37783396461468940560269372),(770,1135039063399170220),(771,126458199482487),(775,68010010390135471145762948),(777,139104864895072),(778,1720444884563640379),(781,13503584177088541343790),(782,123159664599136),(785,6973432271945286885408),(788,549710363957796167558068674705),(792,9372026984762030350542),(793,1144046262788341934),(794,1080995317645164718),(795,131951194325124),(796,1144045712428351662),(799,131956429471856),(810,76170222351147474696445993),(819,1153054011731583152),(823,38388007003783337568206952),(827,13872514559911377379369),(830,1720444885033213983),(833,35061136435335603819905044),(836,1441221707330674705),(837,126035128889807458127020068),(840,465521675725584822268471689356),(864,4612194984562935537696),(873,14093884494345342009395),(875,86871887847452),(879,508962286787174429),(880,1144052860663316666),(885,208915598770236),(893,13577312604388730732585),(895,11474446838078146068542),(898,14429618245),(899,563012083076374557),(903,911196412728114770315634802768),(911,440756830163169145189180882972),(917,14020088513050675290157),(927,1153061709319610556),(928,1751958533056086060),(929,1842008532686258180),(933,3514653),(934,3547445),(935,124825944802264998271008838),(936,14093884489945752133694),(937,3252489),(938,3318025),(940,3318029),(943,1769972931565568044),(946,3449113),(947,3514649),(948,3547417),(949,572010483016966175),(950,3318043),(951,3416349),(954,3547421),(955,210560637960224),(956,3514655),(957,3547423),(959,4686036011203685031977),(960,1008926177124515936),(961,3252519),(965,3449129),(966,4612194980714175078429),(967,3547433),(968,14352044320389790793794),(970,1783483730447679532),(973,1842030525603495980),(974,3991994022093203360272890240274414771796033580),(982,1441214007326769193),(987,3547447),(988,127008828539095),(995,3547457),(1002,3318105),(1003,123709488029855),(1004,13909408048608418078797),(1005,124830408950359633001488454),(1006,132506654990502),(1007,15385147562956551528489),(1009,1441205211099373585),(1010,125909249327237),(1012,1134987379439861884),(1014,1143994578694602878),(1016,1135039062862299284),(1019,3514721),(1021,14430118095),(1023,3416421),(1024,3449189),(1025,136905372737720),(1027,11363649242107258052628),(1030,3481959),(1031,13245334266954702577686),(1034,963850593599782998),(1035,279808000370424893023302664236),(1039,3481969),(1040,819735405523927094),(1043,299617157098853683939135225864),(1044,792359307813599686294067552288),(1045,1008886589873487968),(1053,657604719426961424),(1056,38388006967746293205008422),(1061,72845455265533977341075592),(1065,31434358890913976117501960),(1069,10604380193),(1071,108203546837467422882455593),(1072,92368641335345),(1075,36574359997418663395590176),(1087,4464580473187998277652),(1110,711649014467035166),(1116,1387164214124453908),(1121,1711437685778194461),(1123,114861087508177387602190381),(1125,38387453520386983515840553),(1128,1148522920622260345),(1129,138548934582325),(1130,4612235521360111583261),(1132,572017632325533727),(1134,36574359943347429515198493),(1136,38387859407305049414828063),(1138,36574286156374983437443101),(1139,76775091147884402001616937),(1140,14093884498193834369118),(1141,126035128867289459990233148),(1143,1391682112235405372),(1147,1116968032187777040),(1158,4686036011203080994878),(1177,563013732679393312),(1189,1711436585663037499),(1193,9150242661430939549736),(1194,132506252247176),(1197,1441220602986995729),(1198,14093884496544902029359),(1199,1144037465621373086),(1200,36574359997418663529906208),(1202,1116972980930379896),(1205,139654150996065),(1219,139103254085660),(1225,15369273492),(1226,519972560543226244764445460867938014035999),(1231,1396185707164639263),(1240,104465954168995),(1242,10921089541962830520358),(1252,35665525535645875176710166),(1253,76775054691294902970728598),(1258,14093884498192558907423),(1259,127007552839815),(1261,3383607),(1262,14093884498192760234015),(1263,3416445),(1266,1153061708313116883),(1267,945879886451055134942964211734),(1269,11437512784544503603222),(1270,3383679),(1271,3137917),(1272,4686036008453160796191),(1278,4686036011203685048382),(1280,1387177408264028189),(1281,169330361147421),(1285,2352908082848419961259257281806348),(1286,3121473),(1287,14093884496544566927454),(1288,38388006895676051696123935),(1289,120410952949910),(1290,633902378027486230457500319903),(1291,17114833145),(1294,35062058781549237465686036),(1295,9445881521099398504638),(1299,127008023134358),(1300,11806479219254102499369),(1301,122060220391559),(1302,140202162249863),(1305,37783101291044111051563044),(1307,8486529217774857560160),(1311,36572293687334791498874900),(1312,139650191056927),(1313,2393604140929220610521119093997616),(1317,16778936483),(1319,11843332145867213127700),(1320,968383332164452484),(1322,13134545706772720951337),(1324,139654620700759),(1325,981902929958592674),(1328,3416373),(1331,1148522920622260386),(1332,572025877991751711),(1333,210560637861920),(1335,1139528915506970783),(1337,1139528916916560034),(1339,138553766912117),(1340,3383655),(1341,1945623766084919349),(1342,38387564200851427920691238),(1343,38388006967746290587664416),(1348,1391681012522451004),(1349,37783433390961692521037844),(1351,1711437685778710588),(1354,1157563659545469103),(1360,4686036008451483074592),(1362,4464643549974282149956),(1367,9150553435095270621214),(1368,11474446838078146199614),(1371,1878069772278464572),(1374,11363716799950899028004),(1375,15385147574505182167100),(1379,1441221703438303264),(1381,314471832996706020120186093616),(1382,139103120842914),(1383,633902377326298265033976938658),(1384,114362363814021),(1385,14094442945647475408958),(1387,2287643989510319243286),(1389,1144052860529148017),(1391,136354877857879),(1392,35061136435334504106983456),(1393,35061136435334504106950676),(1396,77078282337941328869294242),(1397,37783433390988081404280864),(1398,4612235516959112167456),(1399,132504910069896),(1400,14020088513050675388461),(1401,120410952949907),(1405,309520677412938571602410594333),(1406,137454121574547),(1407,14020088513050675093573),(1409,314471832295522556093642571796),(1412,572025875844210717),(1414,9482747975546707083364),(1416,9408924972110761820336),(1417,1040449724644516002),(1423,38387564200851427450871861),(1424,14362632313),(1425,1148548761561579679),(1429,77682892871172650990641184),(1430,2150128559605231334346751075393563),(1431,563009330270674961),(1432,1927609364018274324),(1433,1819512527802261548),(1434,1148548761762881695),(1437,8191075032088595030158),(1438,14093884496544902397983),(1440,14899929238),(1442,16174915720),(1443,9408663734191356371094),(1444,1441220603792457760),(1445,10846928735012546469897),(1446,38387564200851427920756767),(1449,136354543026296),(1450,563005481778749472),(1452,123709756727494),(1454,118210789040275),(1455,9150553435095270719608),(1456,13825712261),(1458,14093884496544566927422),(1459,1148557009375387855),(1460,15503483006),(1463,15385120549605124513812),(1469,136353804632183),(1474,1720444884831887391),(1476,138551150108828),(1479,108203214782563847118823462),(1481,140202833797270),(1483,7464558159129905195981896342634544),(1484,9335083945472898498722),(1485,131951059410985),(1486,8191336271656999207062),(1487,8781650092015765151889),(1489,1441221703773716511),(1491,6494006103054195196039),(1492,124258908258427),(1496,1085494518889906311),(1498,77380661380303427321823394),(1499,1135033560404377661),(1502,16711606441),(1507,1396172513025081391),(1509,1819512527466668073),(1512,4685743240939995267094),(1513,123314603042287727034376258),(1516,13208332683068297371689),(1519,7932901679850289528979),(1521,7674638256169058181253),(1525,1117018059497611305),(1529,108202698242201285109932073),(1530,886400735277397602011667947561),(1531,108206203191135883687157858),(1533,936862535100989575),(1534,14093884491596093415511),(1535,2576128491667288936085707345477676),(1536,11843381719552337100862),(1538,139104865599608),(1539,1148557009845149816),(1540,9150589481488032718968),(1541,9335169512214403211384),(1543,118211594543263),(1544,1387177408263913501),(1545,1040449725516660871),(1546,139652339056761),(1547,11437512784544503578655),(1549,421967749342159459622661963987299036446724),(1551,13577312605488242360361),(1552,14020097521898996146236),(1554,118211594150023),(1557,968389381894627487),(1558,74961333834901890245099640),(1559,127008492937426),(1560,139654956302364),(1561,124259512238227),(1562,1013428127551381666),(1563,1819512527668027438),(1564,9298127387684947132540),(1565,1396146124343336982),(1566,117659019255848),(1567,1711436585662554157),(1570,16980230240),(1572,9298163434072474353694),(1574,1148550411634614448),(1576,1148550411634614491),(1578,1148550411634622679),(1580,1441221708136013856),(1581,1711437685778710581),(1583,1441220604194979871),(1585,10920940921525859852293),(1586,963860487056687190),(1587,1711436585662898236),(1588,118207567093831),(1591,113949707990238812917112852),(1592,9298167939327006572692),(1594,72845418376549429549342860),(1598,122060220588179),(1602,140202431144134),(1603,11363649242107862130708),(1604,15503966423),(1605,9408956502805039865976),(1606,122060220809351),(1608,118211594346631),(1610,127008023117960),(1611,1117025213370474616),(1613,1144037465621381278),(1614,1117019159478968419),(1616,4686036008451348815904),(1617,9372080983420290474079),(1618,9445881514501657575622),(1619,8486511172590022500448),(1620,130857387729111),(1621,1720444884832075831),(1622,17114800369),(1623,4686036008451482845213),(1624,139654890217658),(1633,4686022494353931821085),(1635,4686036008451013083165),(1639,628949710696143916159818317878),(1640,14093884498194169970782),(1643,37783285573811974187515926),(1645,860288145685758111),(1649,981897982155915292),(1650,1157563659545428159),(1651,139104932864184),(1652,15385147574504980783164),(1655,8855193845888011018268),(1658,14093884491596093440062),(1662,52896666541324006669254792),(1663,14430027926),(1666,69520245219352135872135336),(1670,1035925232349929606),(1672,118210789040263),(1674,8855446084306689687696),(1676,563012082606710825),(1677,4686036008451348815901),(1679,208915598770229),(1680,8191075032088662097983),(1681,1076486769141743812),(1683,140203236540623),(1685,9445881516150522241214),(1687,13872496543863466139689),(1688,15369650324),(1690,572010482547023901),(1693,1396180210076278806),(1698,8264965591174996852832),(1699,1607818055877165076),(1700,118211594543254),(1701,2474746160557239841457292339200020),(1702,16980582625),(1703,860288146021327007),(1704,14094540948),(1705,35665599345142918205931542),(1708,1720444885033271351),(1709,9150409306713055330424),(1710,16712081633),(1712,7932987261437885997188),(1713,17114800353),(1714,981889732597473426),(1715,999917328669073543),(1719,55314223014629288371585052),(1720,139104327958556),(1721,1139542654636695573),(1727,11363757332347545362452),(1728,11363716796102272589844),(1729,15369691284),(1730,175926021685277),(1731,175930249560093),(1732,11363757365882650009629),(1733,11437445230550092947487),(1734,175925887426591),(1735,15503909014),(1740,309519165997544756919495245870),(1741,14094316844858177626215),(1742,2576175536713622981926657091674158),(1743,309521584181342487388310724637),(1745,8855446054064213532768),(1748,13758783636),(1749,15348222528170928521238),(1750,175930383663135),(1755,108203030288100962167349295),(1757,13577312604388730724400),(1759,9408956494009484279928),(1760,1035945575193837702),(1762,8523220018653901873302),(1763,126456051982423),(1766,8412724196295184293984),(1767,8855464099249048592480),(1774,287236245253572983264370827300),(1777,572025878662783007),(1778,14093884498194371297374),(1779,111225861422538290866479152),(1783,6247244631740855176926266120110086),(1784,1139547610224033888),(1788,139102046715944),(1789,101167352012950),(1793,51177853966212741009640274432440303622),(1794,123708212650120),(1795,4686036008451348627487),(1797,391846156621488159),(1800,136354475212887),(1802,136349911539740),(1808,132505044304008),(1812,1008926177124458592),(1813,554650940923858391541696167999),(1814,67103020796430335752749201),(1815,123155772080161),(1816,122113314206249756794478624),(1821,1876131),(1822,1396185709312139317),(1823,13960249479),(1824,8523251546600273862791),(1825,132505782591621),(1826,14942159966418610831366),(1828,932353987671367816),(1829,277330607474187983474303238160),(1831,140203236532439),(1834,4686036006804967432262),(1835,14899929286),(1836,38388006967746290587762729),(1837,963857191810539654),(1839,175925887311889),(1845,4686036011203483729982),(1848,314474553264290111771061764137),(1849,118208439771199)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2737666 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x38ec281830f0411 0xe4708418b87ca 0x250c01e84de832b 0x2441ff8c9101da) (w 0x6544bd8d830966 0x107a01cc0391316 0xf944c58503061e 0xe0201ec07d0066)) (q (w 0x6da0cac417190a 0x107c09783810e6e 0x1f401983e507fa 0x25ec0ca803d0ace) (w 0x159c03e83e509d6 0x138a097c149007a 0x4bc44d83c90672 0x106a097c03d0066))) (q (q (w 0x13ac4bd819587ee 0xf2401e807d07ca 0x2abc5a0419f8066 0x23a44bd85230a5e) (w 0x35fc4a1807909d6 0x212441e874d13da 0x226c06e836f1186 0xf9409789c3033e)) (q (w 0xf401c80331376 0x29842e740799382 0x654602412f8d46 0x138c03c807d07ca) (w 0x6bc163403d807a 0x1f63928d2a80f3 0x360203cc0790665 0x29cc18b41958d3e)))) (q (q (q (w 0x2ca0cfc519118a 0x6de28c8c0f0a12 0x1e448884b30842 0x116c69a888283c3) (w 0x34c4483420185a6 0x24542978201169a 0x243c48282a5033e 0xfc4848421035e)) (q (w 0x229403c89110966 0x5546fc420183c2 0x2364483886107ca 0x2454152860b169a) (w 0x6bc0cf890f120a 0x229401f89090842 0x804646852303c2 0x67e25980791222))) (q (q (w 0x67c04081af1209 0x4e2040c0791222 0x5343b682f5017e 0x1774477838b17fa) (w 0x24cc550884f0e96 0x240c48585851662 0x244401f89090102 0x374351888300f2)) (q (w 0x63466188fd09ee 0x242430586cb1106 0x2fe03c8911007e 0x2fa0cfc6a311dd) (w 0x244205fc1610a26 0x2fc48780791aba 0x2fc289815c817f 0x136c48840bf8dc6))))) (q (q (q (q (w 0x24442c780bf00f2 0xe5c3bb40bf80f2 0x240c26d81e18cfa 0x1e448881810102) (w 0x144c441815d1226 0x1e605f88a50a22 0x1e448280811879 0x12e02581fa80f3)) (q (w 0x2061cb8c011745 0xadc1d386c9172d 0x2fe12e8af10bd2 0x26244de81991691) (w 0x30844f7867c82bb 0x27b40698b6483f7 0x105a100c60b14f2 0x8a623883e7013e))) (q (q (w 0x12a115c67700f1 0x168c2d082358562 0x97634d8d9e848b 0x1e1a130cb6f0f7d) (w 0x48c407426f8402 0x1e1c0698ac706a2 0x182c10082f30f7a 0x1adc4bc85c10576)) (q (w 0x8541c8803f12e6 0x80617d86fc8247 0x3da0dcc1b9000d 0x4744b781990bb6) (w 0x1c50b897f0372 0x24d207bc42112f2 0x1e00380f7177a 0x105a07bce43082d)))) (q (q (q (w 0x6e626e895f1a2a 0x1efc33c8685157d 0x2662138c3c11aa6 0x1a8c55b42a1807a) (w 0xb1e1b786ea854b 0x3152120c24100f1 0x1a1c64342d38f72 0x223c1ed80dd0b16)) (q (w 0x704259851d098e 0x154c3c042ef8d4a 0x24451582fb8ab2 0x1a7c34e89810a32) (w 0x146453943178c3a 0x1acc37f89ea8667 0xdf601f897286a3 0x26c419181ff06e5))) (q (q (w 0x8421d3c32d05c2 0x18a40bb8249012e 0x34121e7c3ad0ab6 0xf5e17082791712) (w 0x91c04480cb0d21 0x26402940cb849a 0x153c1d681770982 0xc2c135887d0e3e)) (q (w 0x61437c817b05c2 0x262a029c513031a 0x13041e781778c3a 0x22c41d68b4703ae) (w 0x14c44788db10d6 0x6640cb817b05c2 0x2c2029c18d030a 0x3434108809900e2)))))) (q (q (q (q (q (w 0x2c66a280850222 0x2c4191830302ed 0x2c608a83ad05c2 0x2c419683a70635) (w 0x21ac4588d45075a 0x14c28980b1911e 0x65c0cc8185031a 0x514716424782f6)) (q (w 0x934287850319c6 0x22342b68e14828b 0x2c4123887d022a 0x6640c2818d00a6) (w 0x96a029c17b032e 0x13a459a8287028a 0x252c0678dbb0c12 0x20d44ef881f017e))) (q (q (w 0x8ac2f082bb105e 0x226434d86ab19de 0x226c448889d111a 0x5ec0c6826b112a) (w 0x5c064859b0df2 0xfc235854f056a 0x14c1d6853d00f2 0x2c608a810b0a26)) (q (w 0x61445e84ed115d 0x2fe0588053007e 0xa6a067c18d0dad 0xdcc39283b30ae2) (w 0x124c17085f3159e 0x1b7438c4145810a 0x57c17c81470c56 0x100c0594147810a)))) (q (q (q (w 0x1c5c36d83470e4a 0x51c1b9862d0e32 0x32c5338145063e 0x22b442d80e90a2a) (w 0x45c06781851146 0x2c405f8547021e 0x22c2058c05302f6 0x45405fc199030a)) (q (w 0xfc0cc81768197 0x2c602980b10196 0x22320a2c1991c5d 0xfc44d814789da) (w 0x5145c9818d00a6 0x5de289815f8162 0x3a40ed845109b1 0x2243c083091056))) (q (q (w 0x65c0cc886b050a 0x4fc0da82e306e6 0xeb47208dc5168e 0xb840af8177017e) (w 0x14e02980b102f6 0x11ea058c19910d5 0xb8408a8dfb053e 0x187209fc513017e)) (q (w 0x4fe289813f0332 0x20ac1bd834f174d 0x3a407183730112 0xc9c14f8cdb0746) (w 0x236c4c581d707ea 0x14c0bd819905c2 0x65c05880bf027e 0xa467e832281c7))))) (q (q (q (q (w 0xb940428cdb06e6 0x351407483cd0602 0x2c4071819911b6 0x5ec17080bf032e) (w 0x2642538024810b 0x356c4018636804b 0x42c0888297004a 0x9617083a90646)) (q (w 0x23c204cc2e108f5 0x9404c80171006 0x2660c288bc804b 0x5ec04280250d8a) (w 0x200c43a4025827e 0xd5419181eb1082 0x9e443683d119b6 0x3a4203839905d6))) (q (q (w 0xfc41d886f0012 0x21dc43d81110216 0xb84012819710b6 0x96042813f00a6) (w 0x9402980ed07e9 0x2160c6889a804b 0x23405a834f06f1 0x35940b8854d19c6)) (q (w 0x3c66d8111001a 0xc9a046c0970746 0x234216808f009e 0x25c088800505c2) (w 0x9cc13f80b4809f 0x9ac04b84a7009e 0x336c0a2817b031a 0xbb401280cf001e)))) (q (q (q (w 0x13e01280cf0222 0x33c0c687d7028d 0x2262046c025028a 0x21c01380b90956) (w 0x336c26182991cb2 0xf5c1aa8b89070a 0x224c44082e104f2 0xa7c108408780f2)) (q (w 0xf4205ac2e1064e 0x2d46b7803f010e 0x227c673811d007e 0x234042818d04d6) (w 0x940678145009e 0x512012c05302f6 0x2bfc552404f8fae 0x51a043c69b0bd6))) (q (q (w 0xc0c042818d009e 0xc740b8404f804a 0x144c027408d82ea 0xbec1fc84e6816b) (w 0x1bdc347851f08c6 0x17844c6834b0c3a 0x182c4c180c91302 0x177c181898b1312)) (q (w 0x1af418b898c8173 0x26c69040e38cee 0x147c23186fd05f6 0x187437b81150d92) (w 0x3a64c586a70696 0xee46338bff0a75 0x39ac6f2813b072a 0x3a44c6869b0bd2))))))) (q (q (q (q (q (q (w 0x2e430a870f0882 0x13c0b0817b0bbe 0x26144a681970162 0x20bc4ef82bb0e6a) (w 0x20d440f882d13da 0x1a9c4c48da301c6 0xc0c4c58053131e 0xcb403c8199016a)) (q (w 0x14744c640b9804a 0x3244c0848701d3 0x207c05c8de71306 0x368c15d80e3106a) (w 0x13c19680791312 0x262c029898f0d4e 0x6640128303016a 0x24341dc82948173))) (q (q (w 0xc0c4c58053131e 0x38e0cc80b5004a 0x38c4c68a6f0c39 0x236c01283031316) (w 0x1e02071c199016a 0x147c52d82fb173e 0x29ba085c50d11b6 0x4764c6861d11b6)) (q (w 0xb2c63a851f0f01 0x187428686290112 0x22646d83031316 0x1bc046884b0279) (w 0x209c24d809b00ba 0x146c28581bb0f02 0x3b41aa83bb087a 0x2244c6869b052a)))) (q (q (q (w 0x1e40bd80e30a46 0x65c058804f065a 0x14c4c786a711b6 0x9418180b51316) (w 0x329a027c0b90332 0x262c0278dcd0192 0xc0c1968199016a 0x144c05f4025804a)) (q (w 0x1e2012c025019e 0x6bc4c7404f977a 0x15442ab80b280a7 0x226277882a80df) (w 0x23627781af1055 0x2ce31b842112ca 0x23c205ac4ed1029 0x6bc40a84ed1aba))) (q (q (w 0x23c205cc63707a6 0x2e404440c98842 0x18dc6568cb08113 0xf4c2598a4b04ae) (w 0x205404488f10dc6 0x108447a40e387a6 0x224478863701c6 0x2e441584eb07a6)) (q (w 0x2e6275882a8113 0x2cc31b8b210191 0x13ac62240c98fd2 0x32606484310fd2) (w 0x38e263851d01e1 0x32440a80b30fd1 0x326252830e8167 0xa2209dc5591acd))))) (q (q (q (q (w 0x152417d413d822a 0x2c60cb80b0827f 0x39c20a3c6ad13d5 0xcc3f8415f8d5e) (w 0x5c6350872a82c3 0x2e620bac5c1087d 0x1acc40741779c76 0x6d634e8266832f)) (q (w 0x17320edc6a70cdd 0x1a9c217422b8d4e 0x9563528254848f 0xf8a12bc3630631) (w 0x12ac05642678d5e 0x9ae35989e6815b 0xe0a01ac6f50069 0x1a8c63742738d4e))) (q (q (w 0x9fe164807884f3 0x1e20e7c1cf00f1 0xb3403c42858662 0xa261618078850f) (w 0x1e214bc2c100f1 0x1d403c422d845a 0x1b6036807880eb 0x1e20eac1d500f1)) (q (w 0x7fc03c429b865a 0x81e103807883ff 0x1e2102c20500f1 0x1cc03c41d983b2) (w 0x8c6118807880e7 0x1e211bc23700f1 0x24c03c42038406 0x8f611e80788127)))) (q (q (q (w 0x1e211dc23b00f1 0x8fc03c42438486 0x84610a821080f3 0x1da0f1c21503c5) (w 0x8541734077842a 0x6e60dc8560842b 0x18da041c6a10105 0x9f40f1423f8066)) (q (w 0x1f7a0f1c5910b2a 0xa7e12c882f06c6 0x187c5b483d50b5d 0xad63f683d90c6e) (w 0x22b441083d51855 0x2a847038ca11ce6 0xd8c3f682c18166 0x259435f87210332))) (q (q (w 0x18dc0d7882b09de 0x2ce25980b30d46 0x18dc2768d5d12c9 0x205405c80b3102a) (w 0x56c05640b38166 0x107c691841500ee 0x22440184a50126 0x18dc396803f0166)) (q (w 0x259426484eb1056 0x22604986c480ef 0x20aa056c9650166 0x2b411f83bf1aba) (w 0x2cc31b896500ee 0x2b64ae8e4a80ef 0x1dc05a808d00ed 0x9fc144825a811b)))))) (q (q (q (q (q (w 0x2d6242821a8167 0x370205cca4f1c61 0x14744e0415b9a4e 0xc4211fcde30437) (w 0x66a12dc3910d66 0x6b41cd419b8bc2 0x27f447487d9073a 0x20b44f6882f13be)) (q (w 0x9fe36586a70d7a 0x148c3408bf709c9 0x51c13986fd01e6 0x29e441b87b7073a) (w 0x1a7c35e882d13da 0x2b320a3c60b0d4e 0x18ec00b8a0f0a46 0x148c59e42738c3a))) (q (q (w 0x1a9c13989831912 0x26042f081da84e7 0x33443048ca91b9e 0x1a9c31d8c890a46) (w 0x260c2df827e8513 0x1324139898d0512 0x25ba139c94d0d3e 0x232139c273170a)) (q (w 0x11cc2c3828988fa 0xff4654857d0c62 0x2d7408b82888587 0x20b434e8d2e8593) (w 0x27544c642cd93b6 0x148c06e888f0a3a 0x12ec0c184df025a 0x1b403a811910d6)))) (q (q (q (w 0x215c166841d00ba 0x267c3da87b70ece 0x24dc07986a71162 0x43408982888233) (w 0x44e4c082c90232 0x22c4643868504e5 0x26341778a6f01aa 0x1d3449b88db0336)) (q (w 0x27b441787ff106e 0x1a744c486bd105a 0x46630e85c90d4e 0x137c4c784710225) (w 0x311452d8d490672 0x236c28c84b30a12 0xb6c17b41138c3a 0x3a4447418381b2))) (q (q (w 0xa261b083630337 0x1092166c13f1161 0x9cc16642e38966 0x20b44c189ed185e) (w 0x1b2c19d86bd0c16 0x10a419c898f0d4e 0x12cc4c2894d0d3e 0x25bc31d85e10792)) (q (w 0x260a139c4ef09da 0xb0c49b88b1028e 0xce4688813b131e 0x260406283c9011a) (w 0x25bc171863b04e6 0x55a0a3c4ef09da 0x16fc6e7898307ca 0x1b8c277863b028e))))) (q (q (q (q (w 0x125427a8780828f 0x1e020abc415093e 0x263c19c8273990a 0x24dc458846f059b) (w 0xf9c1ef8d61027e 0x30bc1fe852302ae 0x12cc46d8a371b1e 0x13bc01984ed12de)) (q (w 0x22c409b82cc85c7 0xf7c6b0813f126e 0xff46c788db07ce 0x55c2598c2f0a46) (w 0x55e2598c2f07fa 0xb360ac85551055 0x1a7416682e30961 0x24dc64880331302))) (q (q (w 0x13b4277896f0966 0x13fc52d42e78d4e 0x20ac67f857f05d2 0xf7c6b08b1309c2) (w 0x12cc64888db07ce 0x1e0424a841485d7 0x236c28c850914b6 0x2634173898e85db)) (q (w 0xcc49b82eb05da 0xb9e27784ed12de 0xbb6285851b0f01 0x13b44b782ef8672) (w 0xa7e2e4829e85f3 0x1b1217dc38f0d05 0xc3e1858309842a 0x1402188ccad1311)))) (q (q (q (w 0x49c095877d012a 0x97c112801d039a 0x73615d85c103e6 0x296c3c0855709c9) (w 0x21aa12fc4b911b6 0x285c22940a18142 0x1db409a80c0862f 0x2ccc3d481c71836)) (q (w 0x1ebc1a086cd071a 0x16450e81dd1466 0xd8c12b8e0b05ae 0x1b14142893706da) (w 0x26144a685e11a32 0x32b44c4803f1306 0x55405040c18d46 0xf941b183c90692))) (q (q (w 0x39403b80c11302 0x52406a80ed01d6 0x2864c58cad1312 0x1b040dd83550609) (w 0x2c40368ddd1a32 0x38fc0aa841b0906 0x3962f086a107f6 0x346405886230609)) (q (w 0x56c03980710052 0x1a5c25b80e500ee 0x1072072c5e1098e 0x24dc24181f3136a) (w 0x24c18182bb0df6 0x24da075c03f1306 0xa141e080031666 0xd8c06c80df0252)))))))) (q (q (q (q (q (q (q (w 0x3ac0608d1906da 0x26144a6803b07f6 0x1e3c3e385b90292 0xedc3ff881b100a) (w 0x15fc36280e507b6 0xfc4c1850b0f02 0x1a8465689890bc2 0x1b8c28d81611302)) (q (w 0x25bc4c583170142 0x2ea2001c2f905de 0x12fc10686e50362 0x5fc422800300ee) (w 0x3941ed83e7076e 0x15fc28587811306 0x26042f086a1007e 0x284371851b02c2))) (q (q (w 0x25bc18b8cad1312 0xe17c898b05de 0x10ea01dc6a9053d 0x2cb40a640a18d3e) (w 0x81c2da40c18302 0x7643f240d98802 0x289a075c57d01cb 0x260c6c180eb0a7e)) (q (w 0x18ec25985bf1b9e 0x4d61fe837081d7 0x14641ef8381082d 0x52619c8c850f02) (w 0x31c41fe857f1865 0x12f40488c450362 0x11140a483ff14a2 0x52619c84b311b6)))) (q (q (q (w 0xce41ef840f04e5 0x36e1ff80da82ab 0xb5c05c415b859a 0x263414286a3126e) (w 0x285c36287d51312 0x261435d84f1195a 0xd8406e818d0992 0x2622139c003111e)) (q (w 0x262c00182e301d6 0x2a240ca42ef84e6 0xbbc258867f0cf6 0xc447836101ba) (w 0x656139898b0d3e 0xce40ca8c451319 0x1b40aa82cc832b 0x65600181950292))) (q (q (w 0x5260a4815502b5 0xcc4c5803b1301 0xe7c4c4403b995a 0x14644c1898d0076) (w 0x556259825f144e 0x360c0adc0270a7d 0x1d8c53088071302 0x1740aa80f3025a)) (q (w 0x5241b080dd031a 0xe7c4c64155911e 0x97e0198c451312 0x12a464a803b1305) (w 0x311201dc3531312 0x397c43542738672 0x1efc139898d0076 0x97c4c0880714c2))))) (q (q (q (q (w 0x52406e836102aa 0x223c0c68339032a 0x4bc3df403b8006 0x26041f2818d06a6) (w 0x37465689891a32 0x6c505412f86de 0x11640fc8069003a 0x1d9c3df8313025a)) (q (w 0x1ea4530875513b6 0xb5c0ee80b90f42 0xa140c689370206 0xdbc351812f0d8a) (w 0xfc4c186b5130a 0x6e06e8cad1312 0x263200ec6df1301 0x6e4b7801b142e))) (q (q (w 0x120c0e685e90df5 0xf9427b8209126e 0x1e2c40f855f1302 0xda41a987c10f86) (w 0x26344c288db031a 0xc447801b142e 0x260c65689890b82 0x25bc276898b007e)) (q (w 0x262c00d80890076 0x223c01d896f09da 0x4dc45840038006 0x20aa00dc523027e) (w 0xee51584e5021a 0x1edc4f686d3182d 0x2e61ce8837105a 0x1af43398ab11a75)))) (q (q (q (w 0x2e61ce80fb0172 0x6c45ef84fb1c51 0x20ac16683f7097a 0x56446d8a2b0076) (w 0x263434d85808077 0xec291813f0a32 0x25bc35780b91162 0xc4c7860b09da)) (q (w 0xbac16640b98b7e 0x326c72481b8825f 0xc166848f009a 0x32241fe8d8f0966) (w 0x1edc4f6826a826f 0x22c412c8837105a 0xf9409f89811b9e 0x1a9c31d813707be))) (q (q (w 0xc4c7803f1316 0x32242918d8f01e6 0x2d84173888e826f 0x265466841498006) (w 0x31f450985231162 0x13cc0a4882b021e 0x3244185894d0866 0x27b42bd81b50966)) (q (w 0x20bc4ef8087105a 0x1b2c4c18a3704b2 0x263c35380331302 0xb246a440878006) (w 0x236c3c08a5b092a 0x1d346c4888e8293 0x6c458883708ca 0x25342df827f0d7a)))))) (q (q (q (q (q (w 0x2624353869f0992 0x148c09f80aa8037 0x6e00d89831912 0x26046e785e10455) (w 0x43c0a382c3111e 0xc4c78d8f07fa 0x45450940ab9312 0x260c2df827f1162)) (q (w 0x253400d89370156 0x26242648003131e 0x263200dc69f085a 0xf2200dc01b0a12) (w 0x3aa055c14707ee 0x2ac44784b10b96 0x263c35389890d46 0x1cc20b40ab8006))) (q (q (w 0x24dc08c82eb0a52 0x20b43db89ed04d6 0x26046e786bd106e 0xc4c786a70d3e) (w 0x56c20b40eb81e6 0x3ac6c183e50a3a 0x137c458852308e2 0x3ae2598c0f1a92)) (q (w 0x388208cc3e115dd 0x51e46d878114b6 0x27b467a8c690395 0x5141b4832e82ab) (w 0x56e001898f111e 0x26241c885390111 0xc4c7803f1306 0x65627b89370206)))) (q (q (q (w 0x24c28e87330d8d 0x7cc06982f2836b 0x6540a281b50b82 0x263c4c4860b032e) (w 0x40c01f89830006 0x223a069c4f7126e 0x12a4176886b0322 0x2fcc1f8841d092a)) (q (w 0x1ecc4ed880d0f7a 0xe440f985bd061a 0x24dc0818003131e 0xcc4c0857b09ee) (w 0xfc4c1896f01a6 0x54c5f940d38112 0x1ecc435880d0952 0x16f4280830d0572))) (q (q (w 0xe44362809303e6 0xc4c784f7126e 0x54e01f89830af6 0x1ccc29c80930d85) (w 0xfc4c181531312 0x263c27b89370722 0x6a420e41538006 0x7cc2de84a9061a)) (q (w 0x1b1435f80930e66 0x1abc2bd81530162 0x24dc1c8803f1306 0x54e001898f09ee) (w 0x260435f80330e65 0x54e00181530323 0x7cc11087b30619 0x6561c886c50126))))) (q (q (q (q (w 0x6544c081f70111 0x260c0a984211312 0x263c27b8937007e 0x67404541538006) (w 0xaac15c886b028e 0x7dc2de82fd1312 0xfc4c18003131e 0x46608c81468117)) (q (w 0x262415d85c105f9 0x284c04589810232 0x49c09280fb1162 0xc4c7815301e6) (w 0x13dc49b803f1306 0x260a045c0d30112 0xbf2069c03f02b6 0x14e415d85c1024e))) (q (q (w 0x34c4c684211312 0xe44044808b028a 0xfc4c184f7126e 0x51a045c003131e) (w 0x2e4069c9890a12 0x262c276896f0a32 0x24409741198116 0x34a093c4b31922)) (q (w 0x146408c8983026e 0x13b44b78127126e 0x32ba069c08b1316 0x514069898d0d36) (w 0x49c49b8391111e 0x22c4c584ed12de 0x3252069c003131e 0x25bc2598c2f08e2)))) (q (q (q (w 0x262c06982ed09da 0x51c4c441198116 0x146c08c89830172 0x49c49b80d30a16) (w 0x22c4c584ed12de 0x2d041348ae28117 0x1ef4079812113da 0xe4435983c11aa6)) (q (w 0x22c16b8003131e 0x30dc3ea84f08173 0x263421089890b3e 0x13244c280b906c6) (w 0x22c16b8003131e 0x2e64c5803f1306 0xc2c10982a30215 0xa5c319810a81a7))) (q (q (w 0x28ac0dd80d300f2 0x33d4339852305ee 0x2634210898916ca 0x1edc530885703ba) (w 0x51418789eb0f5e 0x49409480bf0162 0x262c01f89830172 0xc4c783910d66)) (q (w 0x3a205cc08b05ae 0x263c0928145058a 0x34e05c808b0006 0x3cc085c5b7130d) (w 0x1acc46d833309ca 0x22c001898f0722 0x3ec085411981a6 0x146408c813f1162))))))) (q (q (q (q (q (q (w 0xc4c783910d66 0x2582085c0d30116 0x2634055836305c6 0x2e434f80d30216) (w 0xc4c786b30722 0x2d140a440b98116 0x2ac1718157010e 0x2e449b808b0966)) (q (w 0x2d542ee8aa0810f 0xcc4c086c5050a 0x34e001898f130a 0xc27887d50466) (w 0xd8c05c89370992 0x21c4c5808b0d46 0x14240a4410b931a 0x2e449b84b30a32))) (q (q (w 0x1e0425184de8233 0x1464175850914b6 0x2e449b88db0966 0x29ac37e412f8216) (w 0x4fc5098b9c826f 0x5261f083e90a52 0xe1445885230769 0x27b40e58dad04ce)) (q (w 0x209440c87c714f2 0x107c1f88483183e 0xaec05c89370836 0x263c30586af0b82) (w 0x5543de41538006 0x14a445883971b5a 0x17040a983e90292 0xfc02789830576)))) (q (q (q (w 0x24dc001898f11b6 0x4bc08c89890172 0x3ac3c0412f8216 0x262c00d851914b6) (w 0x236c0858119025e 0x21c08e401b8116 0x6c05f80b9126e 0x29847018154810f)) (q (w 0x7d411387890f0e 0x182c357822f0382 0x54a075c5c10576 0x13c07589810292) (w 0x261446d894d1312 0x4ac0458003131e 0x6c06580bf0252 0xfc4c180b9126e))) (q (q (w 0x51a043c0871316 0x32c5098087168a 0x2e449b801b017e 0x5c406f85688037) (w 0x1d3442282f1059e 0x29542d2880502fe 0x107c20e83db07e2 0x202472f886b0952)) (q (w 0x7042de87df0f7e 0x260436583630af6 0x25342108033131a 0x263c358808b130a) (w 0x13c01f89830006 0x6c4b784ed1316 0x346436f819a810f 0x13c04389890116))))) (q (q (q (q (w 0x6c4b784ed1316 0x38c34981e28173 0x1ccc6e0800d000a 0x2e44c086bf07ca) (w 0x22c001804f010e 0x25bc276898b007e 0x12843c040058036 0x162434483fb10d6)) (q (w 0x26246e0841b083e 0x262c01f803307ca 0x38f44ed87bd09da 0xc4c78005126e) (w 0x36045801b12de 0x1ac40b984211319 0x260458f89890206 0x263c0028937001a))) (q (q (w 0x262c01f89830006 0x22c00d896f09da 0x5140ee80e8801b 0x1ebc530800d0252) (w 0x25bc00289371c7a 0x22c001898f0036 0x6dc0018ada800b 0x27a006c4b30c76)) (q (w 0x1f54069401b8056 0x2c24351893709e2 0x263c4158555028a 0x6c35d84c90006) (w 0x26344478369000a 0x296c210840f0a36 0x26240868cff1426 0x36c41588db001a)))) (q (q (q (w 0x272a006c0050036 0x12cc27e80c70186 0x21e2078cfe8057 0x1abc2db8cd70335) (w 0x22c41cb803f1306 0x24dc05f80f3131e 0x340158087021e 0x36c41588db0006)) (q (w 0x2b4a045c0050036 0x1edc34c852310ae 0x103c6c5857f1cae 0x24dc04580890122) (w 0xac043810f019a 0x20ac00688b1072e 0x260c357801b01b6 0xc4c788db007e))) (q (q (w 0x8da006c4b3000a 0xae2448305066e 0x26346e780351889 0x22c405f8aa111c2) (w 0xc4c7839111b6 0xd61aa89810d3a 0xac01a813f0075 0x104c1ef80e70362)) (q (w 0x56404882cd1056 0xae185898b000a 0xe440a581211aa5 0x87403a403585ae) (w 0x2c451f8bd110fe 0xa2401a81250252 0x1a9c002802b0d3e 0x263c1c8800d1316)))))) (q (q (q (q (q (w 0x44c4c6402b8006 0x263c3538981053e 0xd649b81270006 0x26342948d4908fd) (w 0x1401980ab0036 0xcaa00dc1270966 0x25841c283250462 0x43c1748d8f146e)) (q (w 0x1cc03a882b0162 0x1a7c00d80350512 0x140158937024e 0x263c006898b0d4e) (w 0x2c4429401b8006 0x1ac0f985c310d6 0x344449b839100da 0x13460980511306))) (q (q (w 0x12cc006898b0036 0x1402e8003131e 0x17041378224801b 0x1344096401b8576) (w 0x29e43b285790b42 0x1ef43e083e503c6 0x37436f83c71302 0x174447814506c2)) (q (w 0x182c15d86b1000a 0x260c2e08003131e 0x25bc276898b007e 0x10844c4851d001a) (w 0x25bc276898b131a 0x74447402b801a 0xa4013851d1326 0x1421089890056)))) (q (q (q (w 0x344b784ed1316 0xfcc1ac401d931a 0x2fcc30b8d85025a 0x16f4465888f028a) (w 0xcc4c0851d0af6 0x262440687670f7a 0x6c3d987b513b6 0xe4408181f3061a)) (q (w 0x263400e84f7126e 0xc4c78985129a 0xfc4c1800500ba 0x344b784ed1316) (w 0x15ec2de85a4803b 0xcc6ac8981099a 0x1edc4c4880d10ae 0x7cc186801b0f66))) (q (q (w 0x1402e83910206 0x260c001898f0d62 0x25bc276898b007e 0xf0200dc01d001a) (w 0xba42eb8e2b028a 0x7ac03580711056 0x1e2472f822310d6 0x16f40e087df0f7e)) (q (w 0xfc4c1800500ba 0x13dc1b18a691162 0x13b44c5801b126e 0x263c00e800d12de) (w 0x7437181910006 0x25bc00184ed1316 0x1d4002401b801a 0x5cc044401d8036))))) (q (q (q (q (w 0x2c427681031316 0x6c006896f0d62 0xae001898f003a 0x24c2ae86f30d8d) (w 0x20ac28e888f0b6e 0x2c4081806d00e6 0xac4c684ed1316 0x25bc35880050722)) (q (w 0x6c001898f001a 0x13c4c54005803a 0x6c006896f09da 0x8f2002c005126e) (w 0x1da00dc3230532 0x7604b809b16c2 0x1cfc1ba844d0669 0x8f2015c6d50bee))) (q (q (w 0x92431a4035839e 0x2c4413b8ae88077 0x44005808c80a3 0x3c46d4400b802a) (w 0x1534005401185d2 0x6fc0f840158a06 0x15dc28180c880e3 0x152c2a0800a80ef)) (q (w 0xde2043c50f00ee 0x45c2c9408b839e 0x22a04bc29b0406 0x8ea045c29b06ee) (w 0x24ea04fc3210532 0x2a055c6a90d5a 0x2d9c38e802b0922 0x1b403982b48057)))) (q (q (q (w 0x329405985fa8163 0x187c2a78b35142a 0xd205cc72518a2 0xc8c1d28a670166) (w 0xd6170829b040a 0x287a059c67b11a9 0x1294392861f00a2 0x2fe035808c80a3)) (q (w 0x2b32061c54705a5 0x5e00b851900de 0x232037c5090015 0x260098009001e) (w 0x6bc006c4ef0019 0x1d2c05a80c0801f 0xd2459883930fe6 0x6b2009c3630416))) (q (q (w 0x3062ea85d11956 0x32e4a18a17128d 0x2722066c0171385 0xb5c17d80fb0ce2) (w 0xa82069c0dd06c2 0x52a06fc9a50b72 0x38e4cb89410d4a 0x199a074c0fb05a1)) (q (w 0xc940ff822d0c72 0x8421c40eb8656 0x2af40ee8387056e 0x1d342ec83c7178e) (w 0x1a8c1b187c70f6e 0x1adc074402185ae 0x351c52a40e985ae 0x154c005410b8382))))))))) (q (q (q (q (q (q (q (q (w 0x1abc3058200821b 0x177c2bc8a428227 0xfc401485990b2a 0xa61f4847d083e) (w 0x15e440c83f10e9d 0x3240a8865116b2 0xa61f480290906 0x45e35b8db70f39)) (q (w 0x22f405a81330f21 0x111c1ee81a50f96 0x53c0a682751286 0x1dd440087f71afe) (w 0x212442188470e9a 0x9ec4e182c7038e 0xf44cc81d10bc2 0x258c4d784c9134a))) (q (q (w 0x2d61b780dd031e 0x212416385e10541 0xdbc06e8d7f0e9a 0x32240578c088233) (w 0x325c23e8c2c823b 0x2428c85090666 0x1a8c5448d7e8243 0x146c285800a824b)) (q (w 0x3da094c339024f 0x1cc1f3843307ee 0x2bc4d240f796c2 0x142c424800b0042) (w 0x17844e18d1f0672 0x14744e083631942 0x26bc01e89990d4a 0x262c4dd819912c6)))) (q (q (q (w 0x302c05a89c0815f 0x2d9c602412b823a 0xd8c3518ca0825f 0x22f40958942827f) (w 0x1a940cc8d350296 0x3741b0803d1332 0x4d45ae80b08257 0x46405a894307fa)) (q (w 0x4ac4e180171382 0x832058c0091376 0x23dc09a89a50e0a 0xb7c42487c701c2) (w 0xd8c2f08c911a3e 0x147405789c11286 0x12cc4dd80b11136 0x244c5803d1332))) (q (q (w 0xe1416a80ea815f 0x1cc4604820b0b3a 0x4845a08d491382 0x22f44a18115023a) (w 0x6644e18d350296 0xf44cc86a50966 0x3741b0898b015e 0x3fc07a83a08163)) (q (w 0xafc052807b025a 0x98c3ca87410f3e 0x5340a7828b067e 0x1efc3b1874b0b56) (w 0x270410583eb1662 0x37405886f9025e 0x6644b189af06c2 0x1ee057863b1316))))) (q (q (q (q (w 0x22f464885d70581 0xd8c6508e071286 0x4a44e1851d1382 0x2bc03d889b01ee) (w 0x266435284b30332 0x322203dc98b007a 0x217c45e89a51812 0x1e844ed8a79133e)) (q (w 0xf44cc82d7190e 0x137c1148b5e815f 0x142423f8a5b1a92 0x14644e180af1286) (w 0x26643c689c1002e 0x1ec44d80dd007a 0x2be00484b31376 0x14744cc8d191381))) (q (q (w 0x1ec05789bb007a 0x22f46058942815f 0x270c1b08d350296 0x262c0c780af025e) (w 0xf44cc86a501ba 0x64c09c40af9136 0x1db4136800100ca 0x256c2d58bcb0eb2)) (q (w 0xb1c37486cd0416 0x21240a6814f06ba 0x1efc3b1874d0e96 0xdbc1f58c111662) (w 0x1a940e080af1382 0x63c06e803d1332 0x1ec4c589af1136 0x303c5b0808c8003)))) (q (q (q (w 0x1ee25985d71922 0x1ec4a1813f0435 0x2bc11f88bc815f 0x262c0cc81291386) (w 0x15146bf40018002 0x299a057c36f01ba 0x241ba40b18012 0x3ae0048430816b)) (q (w 0x296a07ac00908f5 0x2466d40f78012 0x4660048c3481ff 0x2ed2063c009018d) (w 0x2408d411d8012 0x4860048a6e8237 0x822095c0090c1d 0x24528412f8012))) (q (q (w 0x4e60048332826b 0x6a04fc009013d 0x24015401b8012 0x2e600480b88057) (w 0x14201ac0090069 0xf6c10640098012 0x60d7800080a3 0x15ac3de848d030d)) (q (w 0xe440c484230bde 0x283451441458a5e 0x51e1b18397151e 0x2a3a075c13b01d5) (w 0x1a8c0cc83630bf2 0xa9408f8daa8293 0x1acc09f8391024a 0x47e1b182d70d96)))))) (q (q (q (q (q (w 0x2a0a9cd630009 0x34d445d41558a1e 0x11c472b41579132 0x142423f817701ee) (w 0x1474449415b8a32 0x264435282a902e3 0xfc4d4839102b6 0x4e41a641738002)) (q (w 0x6da09cc60b0966 0x34c61841778966 0x4e40cc81771182 0x4119800502e6) (w 0x29f41ab823481a7 0xe5c3b58597169a 0x24e445482550a5e 0x13240d6815b02ee))) (q (q (w 0xfc027893b0c16 0x402780cb126e 0x32e00080d30466 0xf6c069c0751c09) (w 0x32e0d780ca8273 0x35cc07183611ae1 0x4fc4de830b02b6 0x32c4c489bf0332)) (q (w 0x38c027894081c7 0x32e0d780010196 0x113c38c803b0c09 0x166420f868d070a) (w 0xdc03980e50b6e 0x31245a080c701e6 0x269c44e86b701d2 0xf946c186f9007e)))) (q (q (q (w 0x285c19c83c911a6 0x148c0ec80c6806f 0x19242ef856b0b32 0x1fcc42483c71a3e) (w 0x7741a4874d0f7e 0x3541e488d3006e 0xce450b8d8307ca 0x1f6c59140378332)) (q (w 0x107c1c287a10702 0x1cc1f385b705ea 0x3cc469889d07e2 0x2d042328e570c6e) (w 0x358c2ad8a2d08c2 0x285c4d386b705ae 0xf2201dc6a5007e 0xec45f40c78672))) (q (q (w 0x227407485b901ba 0x1be401f89a7161a 0x285c06388d30d7e 0x15ac14989908077) (w 0x2f4c2f08d990c82 0xf1c3cd8d1f0c8e 0x1b34367838d1092 0x202433d85d50d02)) (q (w 0x2b8c3a687bf0fe6 0xb5c0ee8349024a 0x664499830b014e 0x14444940e38d46) (w 0x35406e84fd1122 0x66401b803b01c6 0x285c06388d3007e 0x40658d630006))))) (q (q (q (q (w 0x285c0278944806f 0x594245856a8077 0xac419f83a10026 0x1fcc3a583c7029a) (w 0x82c1f58b310f7e 0x31c053888701ba 0x13240d686f9009e 0x1a8c0cc893306c6)) (q (w 0xdc6b180030076 0x9b2001c0010196 0x2bc00c8757014a 0x30fc0798637012a) (w 0x21245a08461029e 0x156c516874b02ba 0x22ec59887bf0e9a 0x82c1f58a0101a2))) (q (q (w 0x226416b80e901ba 0xd8c02780c71282 0x26244de81990d46 0x285c00189a31356) (w 0x401f80cb1ac6 0xb7c3fd8e3e8007 0x4e1f28d830792 0xa45cd84a715a1)) (q (w 0xf4200cc5c107d2 0x22a2014cce71a32 0xaec4a2859702ee 0xfc4a0893b0292) (w 0x27b46cd83b4806f 0xee30586af14f2 0x159c35f815b0e65 0x1b7c0b889a680a3)))) (q (q (q (w 0x25601f89910292 0x29645981771335 0x31e0bb851d10f9 0x31c45f807b1139) (w 0x165c0a480a50dbe 0xdc02880950576 0x14740ab4095861e 0x1ec44c40a58242)) (q (w 0x26f46f1844b1176 0x1444cb81c1014a 0xc1878037012a 0x30c44e240378002) (w 0x1444ce8d190dbe 0x40018037137e 0x1afc3948004806f 0xfc0d3889280a3))) (q (q (w 0x21f428a812a812b 0x307c01d80190906 0x2542e086af0c16 0x207c3d685ab070a) (w 0x212441e88450f8e 0x1b2c0a38119151e 0x114c39986a306c6 0x1b1435f821500a2)) (q (w 0xa449c40198576 0x224a014c215126e 0x260c4c885170dbe 0x2566f8800080a3) (w 0x7bc3af87e709e1 0x25416c8255045e 0xfc02886af0c16 0xaec264830f035a))))))) (q (q (q (q (q (q (w 0x400180370032 0x20f41c2803a80a3 0x2a3c72c88b30b82 0xd8c36581471322) (w 0x14422986a31a32 0xc3c01f80190052 0x6601b80010006 0xdc00c81af1311)) (q (w 0x205a00cc03700a6 0x177c329864d0916 0x17040dd81bd0b32 0x53417881310266) (w 0x1f0c3b78a61103e 0x22fc41482bb0f7e 0x269c4de8967113a 0x110a014c8d3007e))) (q (q (w 0x4b42b5875700ca 0x256c0b1816501f2 0x82c0a7814d06ca 0x1d9c3a587f70f7e) (w 0x2cc41a488991176 0x3544698029073e 0x360c1f28013034a 0x1afc595871b0df2)) (q (w 0x4e36282150332 0xe7c06e83c91121 0x2272014c3631a32 0x26f44cd86df0792) (w 0x10400f826c806f 0x2a2c3a58685029e 0x66406e8b310216 0x1f8c2de81c10d46)))) (q (q (q (w 0x7e1b187df0f7e 0x1d5c00f85251131 0x1f7c3df85d901f2 0x268c4cb88bb16aa) (w 0x69401b83630052 0x66401f8339002e 0xc24264830b035a 0xc00c81530026)) (q (w 0x47c4d340038002 0x22d2009c9a91276 0x5e4c1893b0fae 0x227446980dd0295) (w 0x27144a286a5024e 0x13c0cc84211336 0x14b433440198066 0x1b84304849f049a))) (q (q (w 0x33fc50985a901ee 0x4b40798049008e 0xbc16a805f0d32 0x7143a680ad05ea) (w 0x2a2c424857b038e 0x2a3c62c80c11272 0x25ac08f86af0d96 0x17641e3828b0556)) (q (w 0x1efc3b18809109e 0x66431d84c90692 0x4c019857f014e 0x1a8c01f804f0842) (w 0x12cc607801906c6 0x1484579808c803f 0x13f46a883e7024e 0x3094607801f01aa))))) (q (q (q (q (w 0x7e25985670842 0x1b4403a814510f1 0xd7c1ab8351083a 0x290407d849507ee) (w 0x22fc4a280190ed6 0x10844e289b31946 0x6600f804f014e 0xd8c09f80e91181)) (q (w 0x251c6f188a88053 0x4c00f80190052 0x664210803f009e 0x666ae80048027) (w 0x84419540138026 0x4457e8ce5152a 0x31c45a2802701e2 0x1ec5a08a130016))) (q (q (w 0x1afc2108115181e 0x324401f80330afe 0x4625986c5042a 0x35241748c330ac5) (w 0x109461c808d1682 0x271445f8d35113a 0x7e2598c910ace 0x2a2c03081831c89)) (q (w 0x16f42ee878f0e9a 0x22d402a88490382 0x2a8454788b31156 0x1a8c0cc8de30d96) (w 0x4400f896b06c6 0x15fc10a830b035a 0xfc26480330d8a 0x642b380130842)))) (q (q (q (w 0xc65680010006 0x144400240018002 0x44bd89c109d6 0x143c2a180768007) (w 0x25ec275898b0342 0x1f1c07088770002 0x1cbc4f88849117a 0x1b8c3518363151e)) (q (w 0x44bd89c30006 0x427140039376 0x16405480668023 0xc44cc80d50bc2) (w 0x14444e08363007a 0x262c00189bb1286 0x4430940138022 0x6840168b528033))) (q (q (w 0x396c0d9832a803f 0x8144eb841d00f2 0x71c1f980688053 0x37c2bd8a330b4a) (w 0x2d2c01489a515be 0xadc3ca87530f06 0x4b41c283930556 0x3f462f83c1078e)) (q (w 0x129c00f88bd0132 0x23dc3df87631012 0x1784153825710ee 0xc44cc80d51a32) (w 0x27043518363007a 0x26bc009830b0032 0x400189bb12f6 0x316a001c0111316)))))) (q (q (q (q (q (w 0x4e3b186a313be 0xd8c598874b029d 0x2d4a014c42700fe 0x21dc0d0808f0136) (w 0x14c43a18028805b 0x2ec464e40298a6a 0x2ec16d89651a96 0xde06e83610006)) (q (w 0x133c02f80630051 0xdc01680dd0026 0xf941ef83e71332 0x22f435884cb12aa) (w 0x1b2c35184a50a6e 0x270400984cf00ba 0xc293898b0a22 0x226c06e8963135e))) (q (q (w 0x4e000897b010a 0x262c5a98033055d 0x4c4e1801909d6 0x4e001800112f6) (w 0x4c00885131315 0x3741b083448027 0x21242fa8cd08053 0x29843a689ed0f7e)) (q (w 0x444c584a50f42 0x44bd8a590006 0x644e089c30d96 0x16aa016c0131136) (w 0x10c15f84d7062a 0x4043cf812d00be 0x22e44038def0e82 0xe2c014802d1406)))) (q (q (q (w 0x270c52c8b03072a 0x4c31d89af12c6 0x226c06e8361010a 0x266400c89c10d46) (w 0xc000897b0066 0xcc00c82ae8027 0x444c580030026 0x144c008898b16a6)) (q (w 0x782001c0111316 0x13e469840118302 0x164411b86931b82 0x1b141f282150b32) (w 0x3442ef85e112e2 0x25f401f893505ae 0x4e0018001000e 0x1c4be839f009d))) (q (q (w 0xdbc00980030002 0xd0c003897d031e 0x13ac001800112f2 0x4275888c8027) (w 0x99a009c0050026 0x179c53c89ed17fe 0xd4c57687bd0bd2 0xe541c586cb0576)) (q (w 0x353400140199cb2 0xc009856708a6 0x24d4022897e8053 0x26a2016c0010686) (w 0x70a01bc93b1612 0x1d9c3df812d0206 0x107c598834900ba 0x140c1f280c901a6))))) (q (q (q (q (w 0x24e405e899c8077 0x26dc21a80ae807b 0x2f4081838708da 0xba020c18d05ae) (w 0x251c667819f07e6 0xf041488041127a 0x71c3df87af1012 0x28cc1b682a704ae)) (q (w 0xf42bd85b90bc2 0x3740c680370076 0x29c1b786a30dc6 0xfc6b1802d1b8e) (w 0xb601480030026 0x25046b18b09137d 0xc0148013005a 0xb40278002805b))) (q (q (w 0x3740c6839e805b 0xbe016802906de 0x11e40138b3b01e1 0xf2c20f81610016) (w 0x3242b785750a1e 0x9e28183e50d7e 0x9c4cb81c11515 0x26fc36580111176)) (q (w 0x3741b786a30dc6 0xb401789791ac6 0x4c00180010052 0x221c05e889e805b) (w 0xfc449804f1ac6 0x226400980290006 0xfc400c402f805a 0x32420a80cf113e)))) (q (q (q (w 0x140c1f280270e46 0x2224000888d0d7e 0x16c41b186e3112a 0xbc2e080290026) (w 0xfc01688931132 0x1c4be40138006 0x662758004800f 0xc00084eb000d)) (q (w 0x9e001858f000a 0xa6039806d0119 0x106c6e083fb0791 0xfc1f280c50052) (w 0xbe088808c805b 0x24d44b8802114f5 0xfc000897512e6 0x13ac05381990006))) (q (q (w 0xc000804f005a 0x18fc00280270026 0x6640bc40218002 0x25c428d816101aa) (w 0x1b8c00980010caa 0x1401084eb004e 0x4c28980010c7e 0x866b1897e8027)) (q (w 0x4fa013c04f1269 0xc00380270332 0x35744b740278002 0xc0098027005b) (w 0x32b44bf40278002 0x40098027006f 0xcc4b840278006 0x2da01dc0010026)))))))) (q (q (q (q (q (w 0x740ce8be3017e 0xf1c43482ab0952 0x175c3ef87bf0fc6 0xec0e0844b111a) (w 0x85c6f18935115e 0x9c01f89730026 0xc003819906c6 0xc00980370002)) (q (w 0xc009802d0002 0x1cb400c40018002 0x400180130d7e 0xcc6ae89808003) (w 0x168402585a28007 0x760ff83228027 0x25f2013c00f12e5 0x3c457402d801e))) (q (q (w 0xee007896e806f 0x252201ec00f12e9 0x14640374041801e 0x11600789708087) (w 0x25f2023c1af0785 0x7a44bf4049835e 0x1428880488097 0x13e000804989de)) (q (w 0x2028c00f12f1 0x13b4027405389de 0x143c00a404f8002 0x1564086401580ee) (w 0x166007888c80ab 0x25ca02ec1af18c9 0x17141154017802e 0x24d202fc0010bc2)))) (q (q (q (w 0xe140044061835e 0x196276800080c7 0x238431e8647026d 0x1a7c0c283ed072e) (w 0x1b2c00086a706c6 0x6bc289834280d3 0x1ce289805880df 0x1406e80650002)) (q (w 0x1a7c703407580a6 0x1de0c6800106c6 0x1a7c02e81bb1515 0x19402783630002) (w 0x140c0aa405d80ea 0x17c4bc87dd00f3 0x1b2c00b820500ba 0x1a7c0c6814b00c2))) (q (q (w 0x1dc0d783630002 0x1d40328053008e 0x16ec14a4017809e 0x6aa02ec00106c6) (w 0xcc1f2897904f2 0x6bc00b805d12e2 0x1d4000869f0d4e 0x14c0028065009e)) (q (w 0xcc1578078802f 0x180409c886880bb 0x1a7c2f085c5054e 0x17e0d783630002) (w 0x1142be83e503cd 0x1d402786e300be 0x14c01d81af12f2 0x28202fc0650002))))) (q (w 0x17c01386070b7e 0x6bc4bf805d12f2 0x1d402783630dc6 0x14c03280170076) (w 0x178002 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,983093),(1,136905371713632),(2,1835104),(3,136903559970902),(4,1148550411634614462),(5,14631420108),(6,15034146937),(7,1761401),(8,4686035992508430016541),(9,3991994022093203360272890240148300787284803624),(10,140752589160607),(11,434216),(12,1835095),(13,57128534202866953104949288),(14,7010591510958326538280),(15,614086269237463628168316387448),(16,1121520016635707478),(18,12281348129),(19,126451958202454),(20,9799016488),(21,9408979020804720877620),(22,138546787590230),(23,824246153117843588),(24,1148549861475516536),(25,1974501),(26,9408924972107941969960),(27,86869539471390),(28,136354810757172),(29,123153423269974),(30,8121049174),(31,2040039),(32,8120877123),(33,2072782),(34,125352446558294),(35,15100198940),(36,8322490454),(37,139646433435734),(39,1015861),(40,131949516423254),(42,122609976574111),(44,85770027843612),(45,4612217475622701891606),(46,140204645949665),(48,123707272642614),(49,1148550411634614335),(50,712757),(51,136354542321692),(52,572025879736524831),(54,9195020328),(55,123700829921301),(56,51509978423472536965222422688752123908),(57,123703179001884),(62,1148550411231813822),(64,38387896309794898530533407),(65,567611759503734256304188012201544482357277),(66,136349911810081),(67,140754602959008),(68,16710533160),(69,1139511322648936488),(70,9798992004),(72,125908510883892),(73,136901613223976),(75,968374534258720808),(76,136350046027809),(78,1441220607818932253),(79,472950223541218124266982146088),(83,1491011),(85,126456051998839),(88,140200551833772),(89,4612222010561229471773),(90,139100905914420),(92,9408924972110761418792),(97,1148550411634614487),(102,9335169525960445771896),(107,1823994134915096582),(108,130857386958888),(109,14429528199),(111,1117019159479066729),(115,10000425012),(117,968387730009636996),(118,10537312308),(119,10000310324),(122,828760199649271860),(123,119861197504711),(127,105015642783903),(130,963856090553565245),(131,1396163716932059167),(132,127007485730952),(137,314473646385435442613838282814),(139,3991987216445864941503620972782266136431878188),(141,132503634845841),(142,9445881516150320717996),(145,616566683009074722633301696550),(147,1687709),(148,17114521757),(151,1080989818610548788),(154,118210855846020),(157,118211392823431),(158,824246153117728854),(160,76169300279688057769386131),(161,38388006967746293205024828),(168,9298240002969432629444),(172,14429495348),(175,38388006967746293205286953),(186,108203214796074095909134377),(190,17047003262),(197,131956765106228),(203,1616862092596797462),(214,7181353014),(215,1843415),(216,12013690932),(228,10773132750418941878276),(231,95118829191208),(233,34156213174242234534854688),(234,90718635196456),(235,1121500773102043188),(237,4686036011203886415976),(239,911231467998003576728762228781),(242,1121499673590276148),(253,38388006967745192753856543),(254,103365100068916),(255,100617059360808),(257,100616522227752),(258,127005875298344),(259,127004801294376),(263,7727890247903576009709022910128169),(271,1153061707037728927),(283,101715899654184),(284,792344495188874540259801538589),(288,828753601908244520),(289,828759099600601128),(290,32702415033071574984971967466806770913572894900264),(291,38388007003782237519675452),(293,1261090910939283464),(295,13245334270803194994789),(296,38388006967746293205008432),(297,846777896962129972),(300,1693419988264484965),(301,1396185707164614678),(302,37783396506504934216425501),(304,11843345687452890603540),(306,107598678058756990325628973),(312,309520677117799676372635090966),(321,4685968447862754172966),(323,132503030603816),(326,999917328065093779),(327,933442456770242052457163513888),(328,886461786547801479550077362208),(330,572025880273813564),(333,101717106917416),(334,1144051210724032608),(335,4612231018860264202281),(343,9408974517204422500559),(368,12282388532),(370,828760198978109492),(383,101715899752500),(384,846777896961998900),(385,136901614297140),(386,846774597487591476),(387,846777896022474804),(390,1396149973036613654),(392,1148554809210437728),(411,136351858475049),(412,17114521807),(414,11437512783995016241174),(437,9408924968811085684881),(444,846777897297674292),(446,136903559790678),(447,6789226065278165745716),(471,3969690555134157295794631275832246199942234148),(472,38388006967745190941876272),(473,846777894210412596),(479,1026874047126208553),(486,828760199582089268),(488,138555177050236),(503,76169374120717993496444980),(506,9371774752391269875764),(514,9408969982263881269300),(516,1022420481855488052),(518,968361341596360756),(546,14093951028),(548,8301967182756440096913),(553,138555176222816),(555,38388006967746293205024816),(563,60819442221795472521890746632105213990),(576,138555176960124),(588,72846562295392469364818062),(590,84672462872628),(599,1121496923536334900),(635,16711606324),(660,1080982120351064196),(665,4612194984561660395549),(686,103366442246196),(687,563012082606612509),(690,13208364209366676987945),(694,1148554809278128180),(703,15436906723),(705,828762946817654836),(710,13208413752811003355174),(723,15100510328),(725,175930249445405),(747,100615985537171),(759,1860056471401062422),(771,126458199482487),(777,139104864895072),(778,1720444884563640379),(781,13503584177088541343790),(827,13872514559911377379369),(836,1441221707330674705),(837,126035128889807458127020068),(899,563012083076374557),(928,1751958533056086060),(936,14093884489945752133694),(943,1769972931565568044),(948,3547417),(956,3514655),(957,3547423),(959,4686036011203685031977),(965,3449129),(987,3547447),(995,3547457),(1023,3416421),(1030,3481959),(1039,3481969),(1075,36574359997418663395590176),(1123,114861087508177387602190381),(1128,1148522920622260345),(1130,4612235521360111583261),(1134,36574359943347429515198493),(1138,36574286156374983437443101),(1139,76775091147884402001616937),(1141,126035128867289459990233148),(1147,1116968032187777040),(1193,9150242661430939549736),(1194,132506252247176),(1197,1441220602986995729),(1200,36574359997418663529906208),(1205,139654150996065),(1259,127007552839815),(1261,3383607),(1262,14093884498192760234015),(1263,3416445),(1266,1153061708313116883),(1270,3383679),(1286,3121473),(1288,38388006895676051696123935),(1301,122060220391559),(1302,140202162249863),(1332,572025877991751711),(1339,138553766912117),(1340,3383655),(1343,38388006967746290587664416),(1351,1711437685778710588),(1360,4686036008451483074592),(1371,1878069772278464572),(1379,1441221703438303264),(1381,314471832996706020120186093616),(1387,2287643989510319243286),(1391,136354877857879),(1392,35061136435334504106983456),(1397,37783433390988081404280864),(1405,309520677412938571602410594333),(1406,137454121574547),(1407,14020088513050675093573),(1431,563009330270674961),(1446,38387564200851427920756767),(1449,136354543026296),(1455,9150553435095270719608),(1469,136353804632183),(1479,108203214782563847118823462),(1496,1085494518889906311),(1499,1135033560404377661),(1509,1819512527466668073),(1516,13208332683068297371689),(1525,1117018059497611305),(1530,886400735277397602011667947561),(1533,936862535100989575),(1538,139104865599608),(1539,1148557009845149816),(1546,139652339056761),(1552,14020097521898996146236),(1561,124259512238227),(1565,1396146124343336982),(1574,1148550411634614448),(1576,1148550411634614491),(1585,10920940921525859852293),(1592,9298167939327006572692),(1602,140202431144134),(1604,15503966423),(1605,9408956502805039865976),(1613,1144037465621381278),(1622,17114800369),(1635,4686036008451013083165),(1651,139104932864184),(1652,15385147574504980783164),(1658,14093884491596093440062),(1663,14430027926),(1677,4686036008451348815901),(1688,15369650324),(1693,1396180210076278806),(1702,16980582625),(1703,860288146021327007),(1709,9150409306713055330424),(1710,16712081633),(1713,17114800353),(1731,175930249560093),(1733,11437445230550092947487),(1734,175925887426591),(1742,2576175536713622981926657091674158),(1759,9408956494009484279928),(1808,132505044304008),(1831,140203236532439),(1834,4686036006804967432262),(1837,963857191810539654)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2737666 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x219c457817b0029 0x1cbc2e582bb00d2 0xa7c4b8803312f2 0x1b8c34f86bb06c6) (w 0x6bc00086a70df2 0x1200ac017009e 0x400a805389de 0x1f4005401580ca)) (q (w 0x1c9410f83ad0a1e 0x21a2032c04b00bf 0x12940d7897f06d6 0xcc14f804480d3) (w 0x1aec032800f16f6 0x5c0278001006e 0x196000801500a2 0x19fc303806315c1))) (q (q (w 0x61402281c1053e 0x12c007803306c6 0x19400080510d3e 0x5600a8017009e) (w 0x16ac0c6826111b9 0x144c1b182bb111a 0x42e5869f001e 0x5c00a804f00de)) (q (w 0x4276800100a6 0x4ec146808c8003 0x10c1f380f70ab2 0x5625984c70a12) (w 0x25545d883e70119 0x146c0d140178052 0xabc0058087050e 0x314439280b9189a)))) (q (q (q (w 0x15c2d9400b8066 0x353c1214029840e 0x52021c3290482 0xcc0c540158a32) (w 0x13b400784ef12de 0x4044404f8002 0xffc06d841a80af 0x18e00083e50122)) (q (w 0xe6000804f0071 0x13e01c80630901 0x35340318019000d 0x62a027c04f0072) (w 0x6bc4bc40658002 0x1d6297808080df 0x420680eb024d 0x1e602b803880ef))) (q (q (w 0x22342cc85df0a65 0x1a4c69880ed05fe 0xf94362812f02a2 0x25e401c804f0dc6) (w 0x25ba027c1990002 0xcc091804f0042 0x25cc49a807903e6 0x8601c803f00c6)) (q (w 0x8401980650031 0xce36280388043 0xe5c0eb813d115d 0x25cc4bf8a7f070a) (w 0x13e0008025007e 0xe401083030065 0x412940218002 0xe600082e48067))))) (q (q (q (q (w 0xc12031c0010601 0x418340658002 0x1ee00080ec80f3 0x3ba03fc00101cd) (w 0x40d840818002 0x23e00081c88113 0xde2048c00105c1 0x41bf40958002)) (q (w 0x29600081e48143 0xf32054c0010765 0x41f740ad8002 0x2d600080b4815f) (w 0x101205bc0010811 0x422240b98002 0x2f600083be8177 0x127205fc00101e9))) (q (q (w 0x40ac40c18002 0x31e00084ae818b 0x1572064c00107e9 0x42b640cb8002) (w 0x3460008582819f 0x7f2069c00109ed 0x404140d58002 0x24e00080928107)) (q (w 0x9206dc00103a9 0x414d40258002 0x38600081ce81bb 0x25a045c0010115) (w 0x401540978002 0x600080348057 0x270201acd631375 0xdf44bd40e388a6)))) (q (q (q (w 0x39e01d898a81cb 0x3a635386b31285 0x2842075c4ef1381 0x1d043cf82bf0146) (w 0x1dec5638c3b02d2 0x215c1b387bd0f6e 0x277403a805b0bde 0x22f41c880fb0a5e)) (q (w 0x1b2c0068943135e 0x254a02dc19901d2 0xfdc20e823701aa 0xd540628c05092a) (w 0x14bc2f787bd1b1a 0x250c4dd88bd01f6 0x1d602d80eb001a 0x4d44a98e211809))) (q (q (w 0x36341aa80cb018a 0x16c2f780eb0f7a 0x26ec45e80fb0a5e 0x2f403a800d1286) (w 0x13bc4bd405b8042 0x23202dc00500b6 0x1da03ac0c51456 0x15403a4077818a)) (q (w 0x5600a851900fe 0x270436586a111a9 0x266403b80151136 0x250c1c880158042) (w 0x25ea006c05b001a 0x14006805580a6 0x1fc040808c801b 0x20406d803880b7)))))) (q (q (q (q (q (w 0x23403f80d080eb 0x37404b807516be 0x3404884ef017a 0x342006c0550042) (w 0x1d4046807f021e 0x1de04880dd012e 0x45a006c00d0009 0x1dec19e816908d2)) (q (w 0x2d340cb88570f6e 0x37c305857b19ea 0xe444cc89af134a 0x42464d40978042) (w 0x1be447b80971912 0x1a2443b80bd01d2 0x36340cc8ac7056e 0x3ec29785ef0f7a))) (q (q (w 0x5401088bd1286 0x3402989430722 0x1da006c00500aa 0x340028021017a) (w 0x36c03c400d80aa 0x56065808d0102 0x156193820300b5 0x24403a813d0142)) (q (w 0x3602b800c8103 0x25e30581f30505 0x1401080bd0019 0x2861fd808c801b) (w 0x3740ff83a90651 0x80c05a80148147 0x3205ac0dd03fe 0x154064400d8032)))) (q (q (q (w 0x6bc00640558122 0x32e01089710193 0x2fc2eb802f0145 0x32a017c09100ea) (w 0x159c00140a389da 0x265c0518999001a 0x14444be40038042 0x346a051c0c9001a)) (q (w 0x34289888d020a 0x32405180030d3a 0x346288800c8197 0xa52023c0470019) (w 0x32023c04706d2 0x11c05140d58a26 0x144c03f80ae808f 0x3741028323002e))) (q (q (w 0x11c2dd85c912e6 0x24d40488003001a 0x32405186e30196 0x11e037800c802f) (w 0x35744bd4017802e 0x5e00680170192 0x11a03fcd5d0019 0xda40084017802e)) (q (w 0x11e27680168023 0x1a8444d8085198d 0x270400685130006 0x250c065c00d0a22) (w 0x3a602380dd01bf 0x32a075c5a70019 0x1ec44d40cb808e 0x3b61aa836900c6))))) (q (q (q (q (w 0x10e101806d0085 0x23405681410181 0x5603a801500b6 0x29a445e8d5b00a9) (w 0x250c048807501da 0x3a407586f90196 0x37a02ac017008e 0x444e040ad808e)) (q (w 0x3406a889b0a22 0x460238017117a 0xda400186a11541 0x256c55b87be8197) (w 0x8e206fc3690d96 0x11244248d5b0f8e 0x6845a98a8f0136 0x32c1c280df10ee))) (q (q (w 0x14444e086a106d2 0xc25285131136 0x34008802500aa 0xe03f80ad008e) (w 0xbc6ad80430029 0x26ea008c09100ea 0xc00b801589da 0x10e0068d4d005f)) (q (w 0x144c3de8d871131 0x268c0f9830d13b6 0x3402183d1007e 0x5c0018103005e) (w 0x5e01780570722 0x2502021c07b00c5 0xbc001801701a6 0x264400bc0970007)))) (q (q (q (w 0xec2017c0211272 0xc15d8017176e 0x77c30a8012802f 0x1ffc305857b0522) (w 0x20b44f68a79105e 0x1a9c12c8835103e 0x17140ed40138006 0x28c2f086a112f6)) (q (w 0x8406489710006 0xd6c22e8116808f 0x115c0a18113056e 0x16e42bd8e55049e) (w 0x11c01f89730c16 0xc05186cb0bc2 0xe44064897512e2 0x11e06489350042))) (q (q (w 0x18c72d804d0485 0x25841e283550556 0xc8c193838501fe 0x1f1c0098973040a) (w 0x1a742e286bd106e 0x25f44bd808b0d4e 0x25d44b88003000e 0x94048830b0192)) (q (w 0x1e010804701ba 0x91c1aa80430209 0x11c06e80910b8a 0xc00385e10d42) (w 0x4e01080c912e2 0x115c1ad83670489 0x7ac191838515d6 0x16e42bd824f171e))))))) (q (q (q (q (q (q (w 0x4c07286af0c16 0x1c36586a10bc2 0x25d44b8800301ba 0x94048830b0192) (w 0x25c2003c021008e 0xc00380c90efe 0x292009c0210146 0x394027825106aa)) (q (w 0xaec051801312f6 0x3244b88047000e 0x1e01080030df2 0x8c3a0877d011d) (w 0xc30887508027 0x13b40034023800e 0xc2e0802e8087 0x10c4cc803f1322))) (q (q (w 0x10c4cc80570042 0xda4575402f8042 0xe4406a889b010a 0x1b2c04980479286) (w 0x34407185e10d42 0xc00685670086 0x1b2c023404f805e 0x34407185e10d42)) (q (w 0xc00685670086 0x11e02786c5005e 0x13e0068d4d066d 0x1a1c16e8071075d) (w 0x96c011853118c6 0x17bc3ff878b1a76 0x1f040f689db13da 0x2b1c56b87bd0f7e)))) (q (q (q (w 0x250c04283910206 0x13c673851d135e 0x29c02180070d62 0xaec01785c7001a) (w 0x5a011c003008e 0x38c00185c70a26 0x3401f85670086 0x5d457f8d9c802f)) (q (w 0x2b2c0af8251041e 0x24ec305857b049e 0x1ac401f8017127a 0x178435086cb014e) (w 0x10c01180e3005e 0x1c00182bb0ace 0x19a00bc00d008e 0x5c4a183b106d2))) (q (q (w 0x11c15d802301c6 0xc0068567005e 0x10c07540178086 0x7ec00888bc8047) (w 0x2664003800301da 0x24401186e30086 0x1e010801701ba 0xda404e8a0d1841)) (q (w 0xc01180431332 0x10c0338021000e 0x34c00b4003801a 0x13b402240038006) (w 0x1632003c0211332 0x122006c00308ce 0x301c4e0401189da 0xc00889c312f6))))) (q (q (q (q (w 0x444e0861309d6 0x1740418050802f 0x6342d5828f04ca 0x25fc2898059020a) (w 0x1a84371857b035e 0x1ffc41b87c7007a 0xc2dd8259105e 0x1c2cd80ab002e)) (q (w 0x30ca011c4ef0076 0x16c0468c710112 0x3cc1c78270805f 0x26ec67f88bd0bc2) (w 0xbc64583ff145a 0x664093889b06d2 0x314259833901ce 0x270c4bd86e3035e))) (q (q (w 0xe1c1e0402f8006 0x15fc017404386b6 0x1adc00380170b36 0x8e01080231286) (w 0xbe1b4819915f5 0x9c2023c4ed0045 0xc2027c9bb0bc2 0x13a02ac07b00ba)) (q (w 0x22f404c838f00ba 0x270c02a889b06d2 0x2cba027c0030dc6 0x7a031c5e1057a) (w 0x1b40318877094e 0x1744dd803100b6 0x6402a889b009e 0x2b7c00b86e3000e)))) (q (q (q (w 0x250c08189c30b36 0x1e0018023008e 0x5e04680b915f9 0x22c05a80b10645) (w 0x374048802d12fe 0x1c03b84ed0006 0x2441d5801c803f 0x16c00b401d81ba)) (q (w 0xe141918203002f 0x7405f805904ba 0x25fc2dd8081006e 0x1aa42cd857f008a) (w 0x24406e807500ee 0x7c27680210006 0x27c04a401f800e 0xc8c02680b101c2))) (q (q (w 0x2fc00b8203064e 0x7406e809100ea 0x1c00f89c3002f 0x84001859b0afe) (w 0x13b4001804a800f 0x2e288800a803b 0xac4345801311d5 0x10c2f08369118e)) (q (w 0x277c3ff818d0b56 0x20dc41787c70092 0x2c02885c50d7a 0x13bc01d851300b2) (w 0x74007893516f6 0x1a740038027007a 0x3e2768021008a 0x3c4e1812912f5)))))) (q (q (q (q (q (w 0x16c63840138006 0xac1fe8c8b190a 0xc25989c30c3e 0xe3c059802e803f) (w 0x30c009801e8047 0x3c4d289c312f6 0x39a00fc003000e 0x3344bd40279c9e)) (q (w 0x2704001800f003e 0x156c644401f801e 0x1a844e18023117a 0xc010889b1332) (w 0x25ec009801f004e 0x3c4d289431386 0x4e2758003000e 0x270c003800b1349))) (q (q (w 0xc00780131316 0x17841b481d28017 0x144443b89c1057a 0x10743048483094e) (w 0x16c200806d01b2 0x144c018889b010a 0x1c4d289c31332 0x2c4dd80131316)) (q (w 0x2e0018021001e 0xc2bf80171351 0x6c054400f8042 0x37404880db0482) (w 0x13402d4013840a 0x3840198039013e 0xc9c191801d11a2 0x244003800f040a)))) (q (q (q (w 0x14a2007c00b01ba 0xc9c4e180010026 0x37404889a5040a 0xa472d40018006) (w 0xeb40008079016e 0xc8c4e180b101c2 0x2444d28205064e 0x1c007800b01ba)) (q (w 0x2c4070801b0006 0x270c4d282050646 0x2c04880dd001e 0x602b8003000e) (w 0x1e001896b137d 0x2e2b98bfb16a5 0x3e00181af1829 0x26fc007829d1385))) (q (q (w 0x1e0018007131e 0x6400080210179 0x3c188898a801f 0x32009c00700a6) (w 0x3600085c90522 0x239415c8069115d 0x1a74016836910ce 0x14444b8888d0b92)) (q (w 0x6bc5bd806112f6 0x5e01080010006 0x1c94043817b09da 0x1d7a00cccad0a26) (w 0x186c0b388130262 0x2fd42b28bd9099a 0x1ecc3da880d0ef2 0x31344d285bd1b16))))) (q (q (q (q (w 0x26bc15582b3055a 0xc1c781031332 0x2ba00dc0210002 0x269400489d700b6) (w 0x276c0838d8b05aa 0xe3c00d83bd0f7a 0x5ec25288bd0346 0x27041b48725010e)) (q (w 0x4656889b0a22 0x30405d80a08037 0x5bc0b589e50932 0x2d4c03e862502da) (w 0x1c940438cad0a9e 0x5c00c89430036 0x2dec19b851302f6 0x1c3928cad010e))) (q (q (w 0x5e0008013035e 0x5c03784ed0069 0x92a00bc013000e 0x7d410c832b01ae) (w 0x25cc409800d03d6 0x1da453c80090ebe 0xe241598bcb0f8e 0x20dc41683850726)) (q (w 0x24435e825d10ce 0xc2c0d68041004a 0x8400089710b92 0x31341d2811a801b) (w 0x68c00686070012 0xb4082888d115e 0x6bc276802114ee 0x144c39280870a22)))) (q (q (q (w 0x1c009801700be 0x9f414080648013 0x2d4c16586250cd6 0x2442878dbf023a) (w 0x362528725019e 0x16c03584c50015 0x17c0d18009001a 0x33c39280870a26)) (q (w 0x260098007002e 0x33c004801500dd 0x1e0098007002e 0x171c2e0803f1321) (w 0x26010800117d6 0x169a002c00f0009 0x1ca005c0050022 0x20dc3e3809d09da))) (q (q (w 0x3600080070cee 0x178403d87071135 0x270c007c9990062 0x2c31d8b7b001a) (w 0x400281af000e 0x2672006c0030042 0x84000800311ce 0x2c002800d1ac6)) (q (w 0x13b44e1400d800e 0x4600181af12fe 0x219c3df867b19d1 0x144c4468105013a) (w 0x244bd89710d36 0x401281af0576 0x13b400740098042 0x1431d80110012)))))))) (q (w 0x400680070016 0x31c44f40098042 0x33c4ce817d0abe 0x2c002800d0012) (w 0x840008003000e 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1.H3 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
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
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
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
  intro h12 h28 h32 h44 h64 h76 h100 h106 h110 h116 h122 h123
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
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
  have u42 := (R u106 Z2117 106)
  have u108 := (R u44 Z2223 44)
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2737666 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3778,(R u1 Z5 1),(R u1 Z5 1)⟩,Z969,(R u100 Z1801 100),Z2798⟩,⟨⟨(R Z270 u5 5),Z3942,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 Z1111 85),Z2009,(R u57 Z2923 57)⟩,⟨⟨(R u12 Z521 12),Z4021,(R u12 Z521 12),(R u12 Z521 12)⟩,(R Z1336 u122 122),(R u101 Z2317 101),(R Z3235 u64 64)⟩,⟨⟨(R u32 Z780 32),Z4133,(R u32 Z780 32),(R u32 Z780 32)⟩,(R Z1550 u96 96),Z2541,Z3495⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3830,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1011 u28 28),(R u37 Z1873 37),Z2838⟩,⟨⟨Z353,Z3961,Z353,Z353⟩,(R u85 Z1167 85),(R u100 Z2050 100),(R u57 Z2951 57)⟩,⟨⟨(R u44 (R u12 Z569 12) 44),Z4042,(R u44 (R u12 Z569 12) 44),(R u44 (R u12 Z569 12) 44)⟩,Z1384,(R u110 Z2379 110),Z3295⟩,⟨⟨Z812,Z4149,Z812,Z812⟩,Z1579,Z2615,Z3563⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3875,(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z1039 u116 116),(R u37 Z1908 37),Z2863⟩,⟨⟨Z429,Z3980,Z429,Z429⟩,Z1214,(R u110 (R u106 Z2150 106) 110),(R (R (R Z3100 u116 116) u122 122) u123 123)⟩,⟨⟨Z656,Z4061,Z656,Z656⟩,(R u21 Z1462 21),Z2411,Z3325⟩,⟨⟨Z898,Z4165,Z898,Z898⟩,(R (R u32 (R Z1629 u28 28) 32) u64 64),Z2654,Z3616⟩⟩,⟨⟨⟨(R u12 Z149 12),Z3900,(R u12 Z149 12),(R u12 Z149 12)⟩,(R u21 Z1078 21),(R u37 Z1961 37),Z2901⟩,⟨⟨Z476,Z4003,Z476,Z476⟩,(R u121 Z1265 121),(R (R Z2219 u108 108) u123 123),Z3155⟩,⟨⟨Z724,Z4096,Z724,Z724⟩,(R u32 Z1512 32),Z2431,Z3432⟩,⟨Z929,(R u100 Z1750 100),Z2764,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3786,(R u65 Z22 65),(R u65 Z22 65)⟩,Z980,Z1811,Z2806⟩,⟨⟨Z287,Z3947,Z287,Z287⟩,(R u21 Z1130 21),Z2021,(R u57 Z2928 57)⟩,⟨⟨Z532,Z4027,Z532,Z532⟩,(R Z1340 u122 122),(R u110 (R u106 Z2361 106) 110),Z3241⟩,⟨⟨(R u32 Z787 32),Z4137,(R u32 Z787 32),(R u32 Z787 32)⟩,(R u32 Z1556 32),Z2563,Z3509⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3835,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1017,(R u101 Z1889 101),Z2842⟩,⟨⟨Z383,Z3965,Z383,Z383⟩,(R u85 Z1171 85),(R u100 Z2056 100),(R u57 Z3001 57)⟩,⟨⟨(R u44 (R u12 Z578 12) 44),Z4046,(R u44 (R u12 Z578 12) 44),(R u44 (R u12 Z578 12) 44)⟩,(R Z1392 u123 123),Z2389,Z3302⟩,⟨⟨Z830,Z4153,Z830,Z830⟩,Z1596,Z2620,Z3569⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3879,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1060 85),(R u37 Z1915 37),Z2875⟩,⟨⟨(R u65 Z441 65),Z3984,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1221,Z2170,Z3105⟩,⟨⟨Z671,Z4083,Z671,Z671⟩,(R u85 Z1484 85),Z2415,Z3333⟩,⟨Z904,Z1659,Z2662,Z3620⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3908,(R Z164 u36 36),(R Z164 u36 36)⟩,(R u21 Z1083 21),(R u37 Z1971 37),(R Z2908 u116 116)⟩,⟨⟨Z502,Z4008,Z502,Z502⟩,(R u121 Z1277 121),(R u44 Z2229 44),(R (R Z3181 u46 46) u64 64)⟩,⟨⟨Z749,Z4100,Z749,Z749⟩,(R u32 Z1516 32),(R u44 Z2440 44),Z3439⟩,⟨Z934,(R u100 Z1754 100),Z2768,Z3730⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3817,(R u65 Z27 65),(R u65 Z27 65)⟩,Z985,(R u100 Z1851 100),Z2814⟩,⟨⟨Z305,Z3953,Z305,Z305⟩,(R u21 Z1140 21),(R Z2034 u36 36),(R u121 Z2941 121)⟩,⟨⟨Z555,Z4031,Z555,Z555⟩,(R Z1364 u28 28),(R u110 (R u106 Z2367 106) 110),(R Z3258 u123 123)⟩,⟨⟨(R u32 Z791 32),Z4141,(R u32 Z791 32),(R u32 Z791 32)⟩,(R u32 Z1560 32),(R (R Z2588 u116 116) u122 122),Z3517⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3860,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1023,(R u101 Z1894 101),Z2853⟩,⟨⟨Z400,Z3972,Z400,Z400⟩,(R u32 Z1191 32),(R u57 Z2080 57),(R u57 Z3011 57)⟩,⟨⟨Z621,Z4051,Z621,Z621⟩,Z1429,Z2394,(R Z3313 u96 96)⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4157,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,(R Z1600 u96 96),(R (R Z2642 u116 116) u123 123),Z3575⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3883,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1065 85),(R u110 (R u101 Z1936 101) 110),(R Z2884 u64 64)⟩,⟨⟨(R u65 Z449 65),Z3991,(R u65 Z449 65),(R u65 Z449 65)⟩,(R Z1230 u96 96),(R u44 Z2179 44),(R u57 Z3117 57)⟩,⟨⟨Z703,Z4087,Z703,Z703⟩,(R u85 Z1493 85),Z2420,Z3351⟩,⟨Z921,(R u37 (R u1 Z1678 1) 37),(R u37 (R u21 Z2716 21) 37),Z3644⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3912,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u85 Z1103 85),(R u101 Z1986 101),(R u57 Z2914 57)⟩,⟨⟨(R Z506 u76 76),Z4012,(R Z506 u76 76),(R Z506 u76 76)⟩,(R Z1309 u28 28),(R u44 (R (R Z2244 u36 36) u42 42) 44),(R u110 Z3198 110)⟩,⟨⟨Z772,Z4125,Z772,Z772⟩,Z1525,(R u110 Z2475 110),Z3454⟩,⟨Z944,Z1765,Z2790,Z3758⟩⟩⟩,⟨⟨⟨⟨Z35,Z3826,Z35,Z35⟩,Z995,(R (R u100 Z1867 100) u116 116),Z2829⟩,⟨⟨Z334,Z3957,Z334,Z334⟩,(R u85 Z1157 85),Z2045,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨(R Z559 u76 76),Z4036,(R Z559 u76 76),(R Z559 u76 76)⟩,Z1370,(R u110 (R u106 Z2372 106) 110),(R Z3263 u123 123)⟩,⟨⟨(R u32 (R u12 Z796 12) 32),Z4145,(R u32 (R u12 Z796 12) 32),(R u32 (R u12 Z796 12) 32)⟩,Z1566,(R (R Z2593 u116 116) u122 122),Z3524⟩⟩,⟨⟨⟨Z87,Z3866,Z87,Z87⟩,Z1032,(R u101 Z1901 101),Z2858⟩,⟨⟨Z405,Z3976,Z405,Z405⟩,(R u32 Z1199 32),(R u121 Z2102 121),(R u57 Z3015 57)⟩,⟨⟨(R Z644 u5 5),Z4057,(R Z644 u5 5),(R Z644 u5 5)⟩,(R (R Z1446 u76 76) u96 96),Z2402,Z3317⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4161,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,(R u32 Z1609 32),Z2648,Z3602⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3896,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1073 85),(R u101 Z1941 101),Z2893⟩,⟨⟨(R u12 Z462 12),Z3999,(R u12 Z462 12),(R u12 Z462 12)⟩,(R u57 Z1242 57),Z2207,(R u121 Z3138 121)⟩,⟨⟨(R u110 Z713 110),Z4092,(R u110 Z713 110),(R u110 Z713 110)⟩,(R u32 Z1503 32),Z2426,Z3378⟩,⟨Z925,(R u101 (R u65 Z1704 65) 101),(R u101 (R u85 Z2742 85) 101),Z3661⟩⟩,⟨⟨⟨Z247,Z3916,Z247,Z247⟩,(R u85 Z1107 85),(R u101 Z1997 101),(R u57 Z2918 57)⟩,⟨⟨(R u12 Z517 12),Z4016,(R u12 Z517 12),(R u12 Z517 12)⟩,Z1313,(R u110 (R u101 Z2310 101) 110),Z3211⟩,⟨⟨Z776,Z4129,Z776,Z776⟩,Z1544,Z2488,Z3465⟩,⟨Z956,(R u100 Z1797 100),Z2794,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3780,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z970,Z1808,Z2800⟩,⟨⟨(R Z272 u5 5),Z3943,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u85 Z1112 85),Z2011,(R u57 Z2924 57)⟩,⟨⟨(R u12 Z522 12),Z4024,(R u12 Z522 12),(R u12 Z522 12)⟩,(R Z1337 u122 122),(R u110 (R u106 Z2356 106) 110),(R Z3236 u64 64)⟩,⟨⟨(R u12 Z782 12),Z4134,(R u12 Z782 12),(R u12 Z782 12)⟩,(R Z1552 u96 96),Z2554,Z3501⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3831,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1013 u28 28),(R u37 Z1875 37),Z2839⟩,⟨⟨Z363,Z3962,Z363,Z363⟩,(R u85 Z1168 85),Z2053,(R u57 Z2953 57)⟩,⟨⟨(R u12 Z570 12),Z4043,(R u12 Z570 12),(R u12 Z570 12)⟩,(R Z1389 u123 123),Z2382,Z3296⟩,⟨⟨(R (R Z824 u76 76) u96 96),Z4150,(R (R Z824 u76 76) u96 96),(R (R Z824 u76 76) u96 96)⟩,Z1591,Z2616,Z3564⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3876,(R u1 Z92 1),(R u1 Z92 1)⟩,(R Z1040 u116 116),(R u37 Z1909 37),Z2866⟩,⟨⟨(R u65 Z434 65),Z3981,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1215,(R u106 Z2152 106),(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨⟨Z657,Z4062,Z657,Z657⟩,(R u85 Z1475 85),Z2412,Z3327⟩,⟨⟨Z899,Z4166,Z899,Z899⟩,(R (R u32 Z1630 32) u64 64),Z2656,Z3617⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3901,(R u12 Z152 12),(R u12 Z152 12)⟩,(R u21 Z1079 21),(R u37 Z1962 37),Z2905⟩,⟨⟨Z491,Z4004,Z491,Z491⟩,(R u121 Z1268 121),(R (R Z2220 u108 108) u123 123),Z3158⟩,⟨⟨Z736,Z4097,Z736,Z736⟩,(R u32 Z1513 32),Z2432,Z3433⟩,⟨Z930,(R u100 Z1751 100),Z2765,Z3694⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3787,(R u65 Z23 65),(R u65 Z23 65)⟩,Z982,Z1817,Z2811⟩,⟨⟨Z288,Z3948,Z288,Z288⟩,(R u21 Z1131 21),Z2025,(R u57 Z2929 57)⟩,⟨⟨Z550,Z4028,Z550,Z550⟩,Z1341,(R u110 (R u106 Z2362 106) 110),Z3245⟩,⟨⟨(R u12 Z788 12),Z4138,(R u12 Z788 12),(R u12 Z788 12)⟩,(R u32 Z1557 32),Z2565,Z3510⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3854,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1018,(R u101 Z1890 101),Z2849⟩,⟨⟨Z394,Z3967,Z394,Z394⟩,Z1182,Z2057,(R u57 Z3002 57)⟩,⟨⟨(R u44 (R u12 Z583 12) 44),Z4047,(R u44 (R u12 Z583 12) 44),(R u44 (R u12 Z583 12) 44)⟩,(R Z1393 u123 123),Z2390,Z3304⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4154,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1597,Z2636,Z3570⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3880,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1061 85),(R u101 Z1932 101),(R Z2880 u64 64)⟩,⟨⟨(R u65 Z443 65),Z3985,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1224,(R u44 Z2171 44),(R u57 Z3106 57)⟩,⟨⟨Z677,Z4084,Z677,Z677⟩,(R u85 Z1487 85),Z2416,Z3337⟩,⟨Z906,(R u37 (R u1 Z1666 1) 37),Z2665,Z3632⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3909,(R u100 Z174 100),(R u100 Z174 100)⟩,(R u21 Z1085 21),(R u37 Z1972 37),Z2909⟩,⟨⟨(R u106 Z503 106),Z4009,(R u106 Z503 106),(R u106 Z503 106)⟩,(R u121 Z1280 121),(R u44 (R u12 Z2230 12) 44),(R (R Z3182 u46 46) u64 64)⟩,⟨⟨Z753,Z4101,Z753,Z753⟩,Z1517,(R (R Z2459 u46 46) u64 64),Z3446⟩,⟨Z936,(R u106 Z1755 106),Z2770,Z3752⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3820,(R u65 Z31 65),(R u65 Z31 65)⟩,Z988,(R u100 Z1857 100),Z2815⟩,⟨⟨Z308,Z3954,Z308,Z308⟩,(R u21 Z1144 21),(R u100 Z2042 100),(R u121 Z2942 121)⟩,⟨⟨Z556,Z4032,Z556,Z556⟩,(R Z1365 u28 28),(R u110 (R u106 Z2368 106) 110),(R Z3259 u123 123)⟩,⟨⟨Z792,Z4142,Z792,Z792⟩,(R u32 Z1561 32),(R (R Z2589 u116 116) u122 122),Z3519⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3861,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1026,(R u101 Z1895 101),Z2854⟩,⟨⟨Z401,Z3973,Z401,Z401⟩,(R u32 Z1193 32),(R u121 (R u106 Z2093 106) 121),(R u57 Z3012 57)⟩,⟨⟨Z622,Z4052,Z622,Z622⟩,Z1435,Z2398,(R Z3314 u96 96)⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4158,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,(R Z1601 u96 96),(R (R Z2644 u116 116) u123 123),Z3577⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3884,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1066 85),(R u101 Z1937 101),(R Z2885 u64 64)⟩,⟨⟨Z455,Z3992,Z455,Z455⟩,(R Z1232 u96 96),Z2185,(R u57 Z3118 57)⟩,⟨⟨(R u110 Z706 110),Z4088,(R u110 Z706 110),(R u110 Z706 110)⟩,Z1496,Z2421,Z3353⟩,⟨Z922,(R u101 (R u65 Z1692 65) 101),(R u37 (R u21 Z2719 21) 37),Z3645⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3913,(R u100 Z183 100),(R u100 Z183 100)⟩,(R u85 Z1104 85),(R u101 Z1987 101),(R u57 Z2915 57)⟩,⟨⟨Z512,Z4013,Z512,Z512⟩,(R Z1310 u28 28),Z2276,(R u110 Z3200 110)⟩,⟨⟨Z773,Z4126,Z773,Z773⟩,Z1532,(R u110 Z2476 110),Z3456⟩,⟨Z945,Z1785,Z2791,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3827,(R u1 Z36 1),(R u1 Z36 1)⟩,Z996,(R (R (R u100 Z1868 100) u108 108) u116 116),Z2830⟩,⟨⟨Z335,Z3958,Z335,Z335⟩,(R u85 Z1158 85),Z2047,(R u57 Z2947 57)⟩,⟨⟨(R Z560 u76 76),Z4037,(R Z560 u76 76),(R Z560 u76 76)⟩,Z1372,(R u110 (R u106 Z2373 106) 110),Z3291⟩,⟨⟨(R u32 Z797 32),Z4146,(R u32 Z797 32),(R u32 Z797 32)⟩,Z1569,Z2594,Z3525⟩⟩,⟨⟨⟨Z88,Z3868,Z88,Z88⟩,Z1036,(R u101 (R Z1904 u69 69) 101),Z2859⟩,⟨⟨Z406,Z3977,Z406,Z406⟩,(R u32 Z1200 32),(R u121 Z2106 121),Z3052⟩,⟨⟨Z645,Z4058,Z645,Z645⟩,(R u21 Z1449 21),Z2404,Z3318⟩,⟨⟨Z883,Z4162,Z883,Z883⟩,(R u32 Z1620 32),Z2649,Z3610⟩⟩,⟨⟨⟨Z139,Z3897,Z139,Z139⟩,(R u85 (R Z1075 u69 69) 85),Z1958,Z2894⟩,⟨⟨(R u12 Z470 12),Z4000,(R u12 Z470 12),(R u12 Z470 12)⟩,(R u57 Z1245 57),Z2211,(R u121 Z3143 121)⟩,⟨⟨(R u110 Z715 110),Z4093,(R u110 Z715 110),(R u110 Z715 110)⟩,(R u32 Z1504 32),Z2427,Z3388⟩,⟨Z926,Z1712,(R u101 (R u85 Z2745 85) 101),Z3663⟩⟩,⟨⟨⟨Z258,Z3917,Z258,Z258⟩,(R u85 Z1108 85),(R u101 Z1998 101),(R u57 Z2919 57)⟩,⟨⟨(R u12 Z518 12),Z4017,(R u12 Z518 12),(R u12 Z518 12)⟩,(R Z1314 u28 28),(R u110 (R u101 Z2311 101) 110),(R Z3232 u64 64)⟩,⟨⟨Z777,Z4130,Z777,Z777⟩,Z1545,(R u57 Z2490 57),Z3467⟩,⟨Z957,(R u100 Z1798 100),Z2795,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3783,(R u65 Z19 65),(R u65 Z19 65)⟩,Z971,Z1809,Z2803⟩,⟨⟨Z284,Z3944,Z284,Z284⟩,Z1128,Z2019,(R u57 Z2925 57)⟩,⟨⟨Z528,Z4025,Z528,Z528⟩,(R Z1338 u122 122),(R u110 Z2358 110),Z3239⟩,⟨⟨(R u32 (R u12 Z783 12) 32),Z4135,(R u32 (R u12 Z783 12) 32),(R u32 (R u12 Z783 12) 32)⟩,Z1553,Z2560,Z3505⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3832,(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z1014 u28 28),(R u37 Z1879 37),Z2840⟩,⟨⟨Z365,Z3963,Z365,Z365⟩,(R u85 Z1169 85),(R u100 Z2054 100),(R u57 Z2955 57)⟩,⟨⟨(R u44 (R u12 Z572 12) 44),Z4044,(R u44 (R u12 Z572 12) 44),(R u44 (R u12 Z572 12) 44)⟩,(R Z1390 u123 123),Z2385,Z3298⟩,⟨⟨(R (R Z828 u76 76) u96 96),Z4151,(R (R Z828 u76 76) u96 96),(R (R Z828 u76 76) u96 96)⟩,Z1592,Z2618,Z3566⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3877,(R u1 Z100 1),(R u1 Z100 1)⟩,(R Z1041 u116 116),(R u37 Z1911 37),Z2869⟩,⟨⟨(R u65 Z437 65),Z3982,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1218,(R u110 (R u106 Z2161 106) 110),(R (R (R (R Z3102 u108 108) u116 116) u122 122) u123 123)⟩,⟨⟨(R Z669 u69 69),Z4063,(R Z669 u69 69),(R Z669 u69 69)⟩,(R u85 Z1481 85),Z2413,Z3328⟩,⟨⟨Z901,Z4167,Z901,Z901⟩,(R (R u32 (R Z1631 u28 28) 32) u64 64),Z2658,Z3618⟩⟩,⟨⟨⟨(R u12 Z155 12),Z3902,(R u12 Z155 12),(R u12 Z155 12)⟩,(R u21 Z1080 21),(R u37 Z1969 37),(R Z2906 u116 116)⟩,⟨⟨(R u106 Z492 106),Z4006,(R u106 Z492 106),(R u106 Z492 106)⟩,(R u121 Z1271 121),(R (R Z2221 u108 108) u123 123),(R (R Z3179 u46 46) u64 64)⟩,⟨⟨Z740,Z4098,Z740,Z740⟩,(R u32 Z1514 32),Z2433,Z3434⟩,⟨Z932,(R u106 (R u100 Z1752 100) 106),Z2766,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3789,(R u65 Z25 65),(R u65 Z25 65)⟩,Z983,(R u100 Z1845 100),Z2812⟩,⟨⟨Z289,Z3951,Z289,Z289⟩,(R u21 Z1132 21),Z2026,(R u121 Z2939 121)⟩,⟨⟨Z551,Z4029,Z551,Z551⟩,(R Z1362 u28 28),(R u110 Z2365 110),Z3246⟩,⟨⟨(R u32 (R u12 Z789 12) 32),Z4139,(R u32 (R u12 Z789 12) 32),(R u32 (R u12 Z789 12) 32)⟩,(R u32 Z1558 32),Z2566,Z3512⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3858,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1020,(R u101 Z1891 101),Z2850⟩,⟨⟨Z396,Z3968,Z396,Z396⟩,(R u32 Z1187 32),Z2061,(R u57 Z3003 57)⟩,⟨⟨(R (R u12 Z586 12) u28 28),Z4048,(R (R u12 Z586 12) u28 28),(R (R u12 Z586 12) u28 28)⟩,Z1422,Z2391,Z3307⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4155,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1598,Z2639,Z3572⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3881,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1062 85),(R u110 (R u101 Z1933 101) 110),(R Z2881 u64 64)⟩,⟨⟨(R u65 Z446 65),Z3986,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1227,(R u44 Z2175 44),(R u57 Z3111 57)⟩,⟨⟨(R Z694 u46 46),Z4085,(R Z694 u46 46),(R Z694 u46 46)⟩,(R u85 Z1488 85),Z2417,Z3339⟩,⟨Z908,(R u37 (R u1 Z1672 1) 37),Z2700,Z3639⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3910,(R u100 Z177 100),(R u100 Z177 100)⟩,(R u21 Z1086 21),(R u37 Z1974 37),(R Z2910 u116 116)⟩,⟨⟨(R u106 Z504 106),Z4010,(R u106 Z504 106),(R u106 Z504 106)⟩,Z1282,(R u44 (R u12 Z2233 12) 44),(R (R Z3184 u46 46) u64 64)⟩,⟨⟨Z756,Z4102,Z756,Z756⟩,Z1518,(R u110 Z2463 110),Z3447⟩,⟨Z941,Z1757,Z2771,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3823,(R u65 Z32 65),(R u65 Z32 65)⟩,Z989,(R (R (R u100 Z1865 100) u108 108) u116 116),Z2823⟩,⟨⟨(R Z323 u5 5),Z3955,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u21 Z1145 21),(R u100 Z2043 100),(R u121 Z2943 121)⟩,⟨⟨Z557,Z4033,Z557,Z557⟩,(R Z1366 u28 28),(R u110 Z2370 110),(R Z3260 u123 123)⟩,⟨⟨(R u32 Z793 32),Z4143,(R u32 Z793 32),(R u32 Z793 32)⟩,(R u32 Z1562 32),(R (R Z2591 u116 116) u122 122),Z3521⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3862,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1027,(R u101 Z1896 101),Z2855⟩,⟨⟨Z403,Z3974,Z403,Z403⟩,(R u32 Z1196 32),(R u121 (R u106 Z2096 106) 121),(R u57 Z3013 57)⟩,⟨⟨(R Z642 u5 5),Z4055,(R Z642 u5 5),(R Z642 u5 5)⟩,(R (R Z1441 u76 76) u96 96),Z2399,(R Z3315 u96 96)⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4159,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,(R Z1603 u96 96),(R (R Z2645 u116 116) u123 123),Z3578⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3885,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1068 85),(R u110 (R u101 Z1939 101) 110),Z2887⟩,⟨⟨Z459,Z3997,Z459,Z459⟩,Z1235,Z2188,(R u121 Z3132 121)⟩,⟨⟨(R u110 Z707 110),Z4089,(R u110 Z707 110),(R u110 Z707 110)⟩,Z1500,Z2424,Z3357⟩,⟨Z923,(R u101 (R u65 Z1698 65) 101),(R u37 (R u21 Z2720 21) 37),Z3649⟩⟩,⟨⟨⟨(R u100 Z186 100),Z3914,(R u100 Z186 100),(R u100 Z186 100)⟩,(R u85 Z1105 85),(R u101 Z1995 101),(R u57 Z2916 57)⟩,⟨⟨(R u12 Z513 12),Z4014,(R u12 Z513 12),(R u12 Z513 12)⟩,(R Z1311 u28 28),(R u110 (R u101 Z2304 101) 110),(R u110 Z3204 110)⟩,⟨⟨Z774,Z4127,Z774,Z774⟩,Z1533,(R u110 Z2477 110),Z3458⟩,⟨Z946,(R Z1787 u36 36),Z2792,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3828,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1002,(R (R (R u100 Z1869 100) u108 108) u116 116),Z2832⟩,⟨⟨Z336,Z3959,Z336,Z336⟩,(R u85 Z1159 85),(R u100 Z2048 100),(R u57 Z2948 57)⟩,⟨⟨(R Z562 u76 76),Z4040,(R Z562 u76 76),(R Z562 u76 76)⟩,Z1373,(R u110 (R u106 Z2374 106) 110),Z3292⟩,⟨⟨Z805,Z4147,Z805,Z805⟩,Z1572,Z2604,Z3534⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3873,(R u1 Z89 1),(R u1 Z89 1)⟩,(R Z1037 u116 116),Z1905,Z2860⟩,⟨⟨(R u1 Z408 1),Z3978,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u32 Z1202 32),(R u121 Z2109 121),(R (R Z3074 u28 28) u64 64)⟩,⟨⟨Z647,Z4059,Z647,Z647⟩,(R u21 Z1452 21),Z2408,Z3321⟩,⟨⟨Z894,Z4163,Z894,Z894⟩,(R u32 (R Z1627 u28 28) 32),Z2651,Z3614⟩⟩,⟨⟨⟨Z141,Z3898,Z141,Z141⟩,Z1076,(R u37 Z1959 37),Z2899⟩,⟨⟨(R u12 Z471 12),Z4001,(R u12 Z471 12),(R u12 Z471 12)⟩,(R u57 Z1248 57),Z2214,(R u121 Z3144 121)⟩,⟨⟨(R u110 Z717 110),Z4094,(R u110 Z717 110),(R u110 Z717 110)⟩,Z1510,Z2428,Z3395⟩,⟨Z927,(R (R Z1734 u36 36) u42 42),(R u101 (R u85 Z2746 85) 101),Z3665⟩⟩,⟨⟨⟨Z261,Z3940,Z261,Z261⟩,(R u85 Z1109 85),(R u101 Z1999 101),(R u57 Z2920 57)⟩,⟨⟨(R u12 Z519 12),Z4018,(R u12 Z519 12),(R u12 Z519 12)⟩,Z1316,(R u101 Z2313 101),(R Z3233 u64 64)⟩,⟨⟨(R u12 Z778 12),Z4131,(R u12 Z778 12),(R u12 Z778 12)⟩,(R Z1548 u96 96),(R u121 Z2516 121),Z3488⟩,⟨Z959,(R u100 Z1799 100),Z2796,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3784,(R u65 Z21 65),(R u65 Z21 65)⟩,Z972,Z1810,Z2804⟩,⟨⟨Z285,Z3945,Z285,Z285⟩,Z1129,Z2020,(R u57 Z2927 57)⟩,⟨⟨Z531,Z4026,Z531,Z531⟩,(R Z1339 u122 122),(R u110 Z2359 110),Z3240⟩,⟨⟨(R u32 Z785 32),Z4136,(R u32 Z785 32),(R u32 Z785 32)⟩,(R u32 Z1554 32),Z2562,Z3508⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3833,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1015 u28 28),(R u37 (R Z1888 u5 5) 37),Z2841⟩,⟨⟨Z374,Z3964,Z374,Z374⟩,(R u85 Z1170 85),(R u100 Z2055 100),(R u57 Z3000 57)⟩,⟨⟨(R u44 (R u12 Z574 12) 44),Z4045,(R u44 (R u12 Z574 12) 44),(R u44 (R u12 Z574 12) 44)⟩,(R Z1391 u123 123),Z2388,Z3301⟩,⟨⟨(R (R Z829 u76 76) u96 96),Z4152,(R (R Z829 u76 76) u96 96),(R (R Z829 u76 76) u96 96)⟩,Z1595,Z2619,Z3568⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3878,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1912 37),Z2872⟩,⟨⟨(R u65 Z440 65),Z3983,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1220,(R (R (R u106 Z2167 106) u108 108) u122 122),(R (R (R Z3103 u108 108) u116 116) u123 123)⟩,⟨⟨(R Z670 u69 69),Z4064,(R Z670 u69 69),(R Z670 u69 69)⟩,(R u85 Z1482 85),Z2414,Z3331⟩,⟨Z903,(R (R u32 (R Z1632 u28 28) 32) u64 64),Z2660,Z3619⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3905,(R u12 Z158 12),(R u12 Z158 12)⟩,(R u21 Z1081 21),(R u37 Z1970 37),(R Z2907 u116 116)⟩,⟨⟨(R u106 Z495 106),Z4007,(R u106 Z495 106),(R u106 Z495 106)⟩,(R u121 Z1274 121),(R Z2222 u123 123),(R Z3180 u64 64)⟩,⟨⟨Z747,Z4099,Z747,Z747⟩,(R u32 Z1515 32),Z2435,Z3437⟩,⟨Z933,(R u106 (R u100 Z1753 100) 106),Z2767,Z3726⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3792,(R u65 Z26 65),(R u65 Z26 65)⟩,Z984,(R u100 Z1848 100),Z2813⟩,⟨⟨(R Z298 u69 69),Z3952,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u21 Z1133 21),Z2031,(R u121 Z2940 121)⟩,⟨⟨Z554,Z4030,Z554,Z554⟩,(R Z1363 u28 28),(R u110 (R u106 Z2366 106) 110),Z3252⟩,⟨⟨(R u12 Z790 12),Z4140,(R u12 Z790 12),(R u12 Z790 12)⟩,(R u32 Z1559 32),Z2586,Z3515⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3859,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1021,(R u101 Z1892 101),Z2851⟩,⟨⟨Z399,Z3971,Z399,Z399⟩,(R u32 Z1190 32),Z2064,(R u57 Z3010 57)⟩,⟨⟨Z619,Z4049,Z619,Z619⟩,Z1424,Z2392,(R Z3312 u96 96)⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z4156,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1599,(R (R Z2641 u116 116) u123 123),Z3574⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3882,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1064 85),(R u101 Z1934 101),(R Z2883 u64 64)⟩,⟨⟨(R u65 Z447 65),Z3990,(R u65 Z447 65),(R u65 Z447 65)⟩,(R Z1229 u96 96),(R u44 Z2177 44),(R u57 Z3112 57)⟩,⟨⟨(R Z697 u46 46),Z4086,(R Z697 u46 46),(R Z697 u46 46)⟩,(R u85 Z1490 85),Z2418,Z3341⟩,⟨Z920,(R u37 (R u1 Z1677 1) 37),(R u37 (R u21 Z2710 21) 37),Z3641⟩⟩,⟨⟨⟨Z179,Z3911,Z179,Z179⟩,Z1102,(R u101 Z1985 101),(R Z2911 u116 116)⟩,⟨⟨(R u106 Z505 106),Z4011,(R u106 Z505 106),(R u106 Z505 106)⟩,Z1288,(R u44 (R u12 Z2242 12) 44),(R u110 Z3187 110)⟩,⟨⟨Z758,Z4124,Z758,Z758⟩,Z1519,(R u110 Z2464 110),Z3452⟩,⟨Z943,(R u106 Z1758 106),Z2777,Z3757⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3825,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z990,(R (R u100 Z1866 100) u108 108),Z2824⟩,⟨⟨Z331,Z3956,Z331,Z331⟩,(R u85 Z1156 85),(R u100 Z2044 100),(R u121 Z2944 121)⟩,⟨⟨Z558,Z4034,Z558,Z558⟩,Z1369,(R u110 Z2371 110),(R Z3262 u123 123)⟩,⟨⟨(R u32 (R u12 Z794 12) 32),Z4144,(R u32 (R u12 Z794 12) 32),(R u32 (R u12 Z794 12) 32)⟩,(R u32 Z1563 32),(R Z2592 u122 122),Z3522⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3864,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1029,(R u101 Z1898 101),Z2856⟩,⟨⟨Z404,Z3975,Z404,Z404⟩,(R u32 Z1197 32),(R u121 (R u106 Z2100 106) 121),(R u57 Z3014 57)⟩,⟨⟨(R Z643 u5 5),Z4056,(R Z643 u5 5),(R Z643 u5 5)⟩,(R (R Z1445 u76 76) u96 96),Z2401,(R Z3316 u96 96)⟩,⟨⟨(R u85 (R u65 Z873 65) 85),Z4160,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,(R u32 Z1608 32),(R Z2646 u123 123),Z3579⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3886,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1069 85),(R u110 (R u101 Z1940 101) 110),Z2888⟩,⟨⟨(R u12 Z460 12),Z3998,(R u12 Z460 12),(R u12 Z460 12)⟩,(R u57 Z1239 57),Z2196,(R u121 Z3137 121)⟩,⟨⟨Z709,Z4090,Z709,Z709⟩,(R u32 Z1501 32),Z2425,Z3372⟩,⟨Z924,(R u101 (R u65 Z1703 65) 101),(R u101 (R u85 Z2736 85) 101),Z3651⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3915,(R Z188 u76 76),(R Z188 u76 76)⟩,(R u85 Z1106 85),(R u101 Z1996 101),(R u57 Z2917 57)⟩,⟨⟨(R u12 Z515 12),Z4015,(R u12 Z515 12),(R u12 Z515 12)⟩,(R Z1312 u28 28),(R u110 (R u101 Z2307 101) 110),(R Z3206 u122 122)⟩,⟨⟨Z775,Z4128,Z775,Z775⟩,Z1543,(R Z2486 u108 108),Z3460⟩,⟨Z954,(R u100 Z1796 100),Z2793,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3829,(R u1 Z42 1),(R u1 Z42 1)⟩,(R Z1010 u28 28),(R (R (R u100 Z1870 100) u108 108) u116 116),Z2837⟩,⟨⟨(R Z349 u69 69),Z3960,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1166 85),(R u100 Z2049 100),(R u57 Z2950 57)⟩,⟨⟨(R u12 Z566 12),Z4041,(R u12 Z566 12),(R u12 Z566 12)⟩,Z1375,(R u110 Z2375 110),Z3293⟩,⟨⟨Z807,Z4148,Z807,Z807⟩,Z1573,Z2610,Z3545⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3874,(R u1 Z90 1),(R u1 Z90 1)⟩,(R Z1038 u116 116),(R u37 Z1906 37),Z2862⟩,⟨⟨(R u1 Z423 1),Z3979,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1205,(R u110 (R u106 Z2148 106) 110),(R (R (R (R Z3099 u108 108) u116 116) u122 122) u123 123)⟩,⟨⟨Z648,Z4060,Z648,Z648⟩,(R u21 Z1461 21),Z2409,Z3322⟩,⟨⟨Z896,Z4164,Z896,Z896⟩,(R (R u32 (R Z1628 u28 28) 32) u64 64),Z2652,Z3615⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3899,(R u12 Z146 12),(R u12 Z146 12)⟩,(R u21 Z1077 21),(R u37 Z1960 37),Z2900⟩,⟨⟨(R u12 Z473 12),Z4002,(R u12 Z473 12),(R u12 Z473 12)⟩,(R u57 Z1251 57),(R (R Z2217 u108 108) u123 123),(R u121 Z3150 121)⟩,⟨⟨Z718,Z4095,Z718,Z718⟩,(R u32 Z1511 32),Z2429,Z3408⟩,⟨Z928,(R u106 (R u100 Z1749 100) 106),Z2753,Z3668⟩⟩,⟨⟨⟨Z262,Z3941,Z262,Z262⟩,(R u85 Z1110 85),(R u101 Z2000 101),(R u57 Z2922 57)⟩,⟨⟨(R u12 Z520 12),Z4020,(R u12 Z520 12),(R u12 Z520 12)⟩,Z1328,(R u101 Z2316 101),(R Z3234 u64 64)⟩,⟨⟨Z779,Z4132,Z779,Z779⟩,(R Z1549 u96 96),Z2537,Z3491⟩,⟨Z967,(R u100 Z1800 100),Z2797,Z3776⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
