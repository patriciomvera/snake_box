import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2733669 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359055) (lf 57349) (lf 57349)) (lf 792726454291169416) (lf 8707854109071898083468) (lf 66527500738601)) (node (node (lf 112710479093893) (lf 3441021) (lf 112710479093893) (lf 112710479093893)) (lf 132503030849705) (lf 990910679573217476) (lf 141303419363561)) (node (node (lf 118209782145159) (lf 1335363) (lf 118209782145159) (lf 118209782145159)) (lf 1548349) (lf 105180088500219139439820828) (lf 17114816699)) (node (node (lf 2214846481) (lf 983107) (lf 2214846481) (lf 2214846481)) (lf 1613893) (lf 12986944728738600517712) (lf 3178773))) (node (node (node (lf 2483200005) (lf 3195229) (lf 2483200005) (lf 2483200005)) (lf 3288703013) (lf 14966972615) (lf 1941613)) (node (node (lf 113810124955783) (lf 100065222246416) (lf 113810124955783) (lf 113810124955783)) (lf 29140480991253) (lf 999917878962176198) (lf 974947)) (node (node (lf 10404224882845128286226) (lf 11274838056) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 103915996946589) (lf 121510330736797) (lf 1153060609606779068)) (node (node (lf 15100813457) (lf 125358687682646) (lf 15100813457) (lf 15100813457)) (lf 1026937276495052932) (lf 141302345474257) (lf 3178789))) (node (node (node (lf 4764917767) (lf 3359079) (lf 4764917767) (lf 4764917767)) (lf 8707709976289488437388) (lf 62128917192721) (lf 139104396091565)) (node (node (lf 14161207443) (lf 116558702215196) (lf 14161207443) (lf 14161207443)) (lf 93696104730988573316399126) (lf 123709622509781) (lf 137454121795762)) (node (node (lf 51131384569869) (lf 123157382692916) (lf 51131384569869) (lf 51131384569869)) (lf 8523341855) (lf 69825498701855) (lf 1153061709118423230)) (node (node (lf 125905692598437) (lf 131956697071716) (lf 125905692598437) (lf 125905692598437)) (lf 12101460473105837752328) (lf 59930162274341) (lf 3375413))) (node (node (node (lf 9731907719) (lf 3482023) (lf 9731907719) (lf 9731907719)) (lf 12819226767) (lf 5839151123) (lf 7449731119)) (node (node (lf 47832446984199) (lf 117658348077086) (lf 47832446984199) (lf 47832446984199)) (lf 991285) (lf 53332555817045) (lf 8523800663)) (node (node (lf 86441664369572614550798350) (lf 131953610063926) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 4228358177) (lf 123710025097375) (lf 3293443)) (node (node (lf 100616656707719) (lf 17046683768) (lf 100616656707719) (lf 100616656707719)) (lf 5436448837) (lf 13208400242012188098598) (lf 3547567)))) (node (node (node (node (lf 1335429) (lf 3473749) (lf 1335429) (lf 1335429)) (lf 1044931881915941000) (lf 7449747535) (lf 132506789388457)) (node (node (lf 918828892453732493) (lf 3359103) (lf 918828892453732493) (lf 918828892453732493)) (lf 132503030833297) (lf 120960776315076) (lf 141303419314353)) (node (node (lf 14563942537) (lf 15033720928) (lf 14563942537) (lf 14563942537)) (lf 68723570860061) (lf 139103322218715) (lf 14020088513050675347548)) (node (node (lf 53328528777233) (lf 17046683715) (lf 53328528777233) (lf 53328528777233)) (lf 5704818693) (lf 12986944728738332016672) (lf 3293463))) (node (node (node (lf 13221568645) (lf 3375457) (lf 13221568645) (lf 13221568645)) (lf 3020201997) (lf 14966972559) (lf 68727060930637)) (node (node (lf 82209907429036952849072140) (lf 123154966773776) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 93091568025196665124454420) (lf 999917328870719638) (lf 1007699)) (node (node (lf 120407194837147) (lf 123156577386536) (lf 120407194837147) (lf 120407194837147)) (lf 851282596235411612) (lf 8265136760400524181660) (lf 69826438225983)) (node (node (lf 319523) (lf 14362280022) (lf 319523) (lf 319523)) (lf 712775) (lf 141302345441441) (lf 3227943))) (node (node (node (lf 13355786375) (lf 3506535) (lf 13355786375) (lf 13355786375)) (lf 3288719375) (lf 132506252353741) (lf 139104127393965)) (node (node (lf 46732801122323) (lf 15771861020) (lf 46732801122323) (lf 46732801122323)) (lf 104465887019174) (lf 123159866687700) (lf 8121131061)) (node (node (lf 103914386186381) (lf 131953475846196) (lf 103914386186381) (lf 103914386186381)) (lf 69823216672799) (lf 69825364418639) (lf 141304359002337)) (node (node (lf 99517413499013) (lf 16107044971) (lf 99517413499013) (lf 99517413499013)) (lf 12175328519692063703106) (lf 107598678076773038304034852) (lf 3522869))) (node (node (node (lf 92918464454789) (lf 3375481) (lf 92918464454789) (lf 92918464454789)) (lf 3288719401) (lf 14698602707) (lf 132507191861423)) (node (node (lf 12282159251) (lf 15771877406) (lf 12282159251) (lf 12282159251)) (lf 1531963) (lf 51133398294557) (lf 7986667575)) (node (node (lf 122606352326807) (lf 14227767363) (lf 122606352326807) (lf 122606352326807)) (lf 499745) (lf 140202699612319) (lf 3416479)) (node (lf 1384489) (lf 7315497029) (lf 8121032805) (lf 3375433)))) (node (node (node (node (lf 1597575) (lf 3408215) (lf 1597575) (lf 1597575)) (lf 1925293) (lf 5302181903) (lf 893035)) (node (node (lf 43432789811215) (lf 3473791) (lf 43432789811215) (lf 43432789811215)) (lf 3959873587) (lf 65427317907479) (lf 9445818464107209818288)) (node (node (lf 14496743560) (lf 1925283) (lf 14496743560) (lf 14496743560)) (lf 4094009373) (lf 139103053766813) (lf 14020088509751603462204)) (node (node (lf 10805829789) (lf 125358553464916) (lf 10805829789) (lf 10805829789)) (lf 97926681115943859833552900) (lf 123710025179345) (lf 3326235))) (node (node (node (lf 882795696314450053) (lf 3490145) (lf 882795696314450053) (lf 882795696314450053)) (lf 12685025453) (lf 6510223439) (lf 68726792429613)) (node (node (lf 7674638247921714299016) (lf 9664659472) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 103366241173668) (lf 66526426882133) (lf 679987)) (node (node (lf 981886983952629915) (lf 11275272232) (lf 981886983952629915) (lf 981886983952629915)) (lf 4228341815) (lf 53332690034775) (lf 14093884496544365527102)) (node (node (lf 1859747) (lf 15033262176) (lf 1859747) (lf 1859747)) (lf 5839052807) (lf 9445746397716005126304) (lf 3162411))) (node (node (node (lf 13355901063) (lf 3342701) (lf 13355901063) (lf 13355901063)) (lf 7449468943) (lf 1080987069898670284) (lf 1957999)) (node (node (lf 46732801122309) (lf 139648446742556) (lf 46732801122309) (lf 46732801122309)) (lf 855784546461073558) (lf 6376087579) (lf 7852564565)) (node (node (lf 990879889489084556) (lf 12214362166) (lf 990879889489084556) (lf 990879889489084556)) (lf 140200551866527) (lf 105785658228184424664121374) (lf 141304291885280)) (node (node (lf 8412490009117514285188) (lf 16912449643) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1925325) (lf 1062977070778040484) (lf 3391803))) (node (node (node (lf 24740957921293) (lf 3473785) (lf 24740957921293) (lf 24740957921293)) (lf 3288703017) (lf 1744981) (lf 1974385)) (node (node (lf 14429708439) (lf 139648580960286) (lf 14429708439) (lf 14429708439)) (lf 12685107379) (lf 53332555767837) (lf 8389615707)) (node (node (lf 8191075032088930599054) (lf 15033172035) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 565315) (lf 140202699514015) (lf 3547567)) (node (lf 2751766537) (lf 14027432133) (lf 925801) (lf 3490121)))) (node (node (node (node (lf 1089541) (lf 3539287) (lf 1089541) (lf 1089541)) (lf 1532067) (lf 14027448519) (lf 1941739)) (node (node (lf 96217938927759) (lf 86871082516496) (lf 96217938927759) (lf 96217938927759)) (lf 12550856883) (lf 103367511405016791359471638) (lf 1007733)) (node (node (lf 17044376608787) (lf 16912769148) (lf 17044376608787) (lf 17044376608787)) (lf 68723570745373) (lf 139103322218701) (lf 141304224522429)) (node (node (lf 15100813471) (lf 14228062292) (lf 15100813471) (lf 15100813471)) (lf 125908377182341) (lf 141302345490593) (lf 3359007))) (node (node (node (lf 4764803079) (lf 3391845) (lf 4764803079) (lf 4764803079)) (lf 15906218149) (lf 62128917192781) (lf 139104396091621)) (node (node (lf 1204243) (lf 92369446043676) (lf 1204243) (lf 1204243)) (lf 4228309031) (lf 6510288981) (lf 2056371)) (node (node (lf 33537051025429) (lf 12080144436) (lf 33537051025429) (lf 33537051025429)) (lf 4228309023) (lf 69825498701911) (lf 141304358756543)) (node (node (lf 88253503491431971867082756) (lf 138553498501216) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 117661100425350) (lf 827491) (lf 3326251))) (node (node (node (lf 1140924423) (lf 3375473) (lf 1140924423) (lf 1140924423)) (lf 16040468655) (lf 5839167571) (lf 69826572574799)) (node (node (lf 47830836371475) (lf 100066161770526) (lf 47830836371475) (lf 47830836371475)) (lf 450601) (lf 16846135515) (lf 991351)) (node (node (lf 1302559) (lf 123157516910646) (lf 1302559) (lf 1302559)) (lf 140200551768223) (lf 123710025162959) (lf 3187075)) (node (node (lf 3691307015) (lf 16107110512) (lf 3691307015) (lf 3691307015)) (lf 1794243) (lf 7449944103) (lf 3440961))) (node (node (node (lf 95118293082253) (lf 3219847) (lf 95118293082253) (lf 95118293082253)) (lf 7583703081) (lf 102762974726248130400632852) (lf 13577312605488510992464)) (node (node (lf 100615985488019) (lf 12080930868) (lf 100615985488019) (lf 100615985488019)) (lf 12819325083) (lf 68725718556749) (lf 17114833147)) (node (node (lf 1318945) (lf 1925187) (lf 1318945) (lf 1318945)) (lf 1614019) (lf 9371954918370892693662) (lf 3178765)) (node (lf 97318121824393) (lf 15906480325) (lf 66528037642341) (lf 3244363))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3375445) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1044931881915957412) (lf 1695823) (lf 7047258153)) (node (node (lf 112711552835717) (lf 3473789) (lf 112711552835717) (lf 112711552835717)) (lf 132503030849681) (lf 120960776315090) (lf 141303419347177)) (node (node (lf 10805764233) (lf 1597603) (lf 10805764233) (lf 10805764233)) (lf 4094124085) (lf 105181121531399715726917660) (lf 2072701)) (node (node (lf 53328528793617) (lf 1597560) (lf 53328528793617) (lf 53328528793617)) (lf 5704884293) (lf 106389051217826615441096736) (lf 3326229))) (node (node (node (lf 4630683653) (lf 3277149) (lf 4630683653) (lf 4630683653)) (lf 4094042157) (lf 16040714439) (lf 68727060930661)) (node (node (lf 927837190414786694) (lf 13087408144) (lf 927837190414786694) (lf 927837190414786694)) (lf 4094074917) (lf 999917878962176150) (lf 974931)) (node (node (lf 10404369013426366930962) (lf 13087604776) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 139100905971885) (lf 139103053717661) (lf 1139548160517701820)) (node (node (lf 1008894837821505680) (lf 14362173526) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 1630279) (lf 123709890896033) (lf 3309861))) (node (node (node (lf 9597689991) (lf 3408231) (lf 9597689991) (lf 9597689991)) (lf 1433647) (lf 132506252353743) (lf 132507057627309)) (node (node (lf 945853788618670227) (lf 117658213859356) (lf 945853788618670227) (lf 945853788618670227)) (lf 105015642841239) (lf 14564384981) (lf 8389599349)) (node (node (lf 85837127663781805736280084) (lf 125356405981236) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 69823216705591) (lf 69825364451415) (lf 1153061708313116862)) (node (node (lf 99517145063557) (lf 15301804132) (lf 99517145063557) (lf 99517145063557)) (lf 12101532535097922191368) (lf 107598678076773038304280644) (lf 3391797))) (node (node (node (lf 92918464454791) (lf 3539313) (lf 92918464454791) (lf 92918464454791)) (lf 16040583343) (lf 14430150867) (lf 110621361578709332567638062)) (node (node (lf 10256632915856606773254) (lf 123155906297886) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 8120606761) (lf 68725987057755) (lf 8523800631)) (node (node (lf 86441664369572614550765582) (lf 12214796342) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 516145) (lf 140202833862815) (lf 3318163)) (node (node (lf 6715398561535624495238) (lf 139654889193596) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 6241787981) (lf 13208400242011785445414) (lf 3178821)))) (node (node (node (node (lf 1597573) (lf 3490133) (lf 1597573) (lf 1597573)) (lf 10994736881380318609442) (lf 5436465167) (lf 16108036324)) (node (node (lf 918828892453707908) (lf 3383707) (lf 918828892453707908) (lf 918828892453707908)) (lf 132503030800529) (lf 1761367) (lf 9445818464107210014928)) (node (node (lf 10738647176) (lf 15302156388) (lf 10738647176) (lf 10738647176)) (lf 4094074925) (lf 123709890977949) (lf 14020088513050675347516)) (node (node (lf 6509830173) (lf 17047249022) (lf 6509830173) (lf 6509830173)) (lf 6778560517) (lf 12986944727638820388896) (lf 3326231))) (node (node (node (lf 11074117765) (lf 3408225) (lf 11074117765) (lf 11074117765)) (lf 7315234853) (lf 16040714383) (lf 68727060930605)) (node (node (lf 82209907429036952849055752) (lf 125353990062096) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 103366241173668) (lf 1777753) (lf 1007667)) (node (node (lf 120407060603027) (lf 125355600674856) (lf 120407060603027) (lf 120407060603027)) (lf 1135011022429913260) (lf 9298167940976811278492) (lf 14093884496544902529118)) (node (node (lf 1351843) (lf 138552827412566) (lf 1351843) (lf 1351843)) (lf 5839052807) (lf 9445746397716005191888) (lf 3309863))) (node (node (node (lf 11208351879) (lf 3178861) (lf 11208351879) (lf 11208351879)) (lf 7449485359) (lf 123709085556881) (lf 8855504637150434525356)) (node (node (lf 29139004465157) (lf 131951865233436) (lf 29139004465157) (lf 29139004465157)) (lf 104465887019158) (lf 6376104027) (lf 8389566565)) (node (node (lf 121508719730843) (lf 12080578612) (lf 121508719730843) (lf 121508719730843)) (lf 69823216607263) (lf 52232641437727) (lf 141304358904033)) (node (node (lf 125906229502117) (lf 16108052592) (lf 125906229502117) (lf 125906229502117)) (lf 1695949) (lf 128108474179749) (lf 3506487))) (node (node (node (lf 11342520453) (lf 3408249) (lf 11342520453) (lf 11342520453)) (lf 3288719377) (lf 14430134419) (lf 140203773255855)) (node (node (lf 14429642899) (lf 131951999451166) (lf 14429642899) (lf 14429642899)) (lf 4228358203) (lf 68725718605853) (lf 13872496543863466164312)) (node (node (lf 87421577519247) (lf 14228676692) (lf 87421577519247) (lf 87421577519247)) (lf 4094042145) (lf 140202699579599) (lf 3449251)) (node (lf 22542605918217) (lf 7315628109) (lf 860261) (lf 3408201)))) (node (node (node (node (lf 1335443) (lf 3424599) (lf 1335443) (lf 1335443)) (lf 1433763) (lf 7449862223) (lf 909419)) (node (node (lf 9961593105863934074886) (lf 3506559) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 12282405043) (lf 103367511432038939215151174) (lf 9445818464106941382832)) (node (node (lf 118757994446984) (lf 16107462768) (lf 118757994446984) (lf 118757994446984)) (lf 8389107757) (lf 123709890928845) (lf 139105067180221)) (node (node (lf 88521357631633) (lf 14227955796) (lf 88521357631633) (lf 88521357631633)) (lf 125908377247941) (lf 141302345490649) (lf 3391773))) (node (node (node (lf 1105927) (lf 3514795) (lf 1105927) (lf 1105927)) (lf 15906250925) (lf 7583965263) (lf 110016382146554406048989228)) (node (node (lf 7674638256168252850316) (lf 139647641436176) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12617949348) (lf 6510288983) (lf 111830139851395718072385586)) (node (node (lf 981886983818403986) (lf 138549740404776) (lf 981886983818403986) (lf 981886983818403986)) (lf 4228341791) (lf 69825498701915) (lf 14093884494345342271550)) (node (node (lf 1351717) (lf 15772418144) (lf 1351717) (lf 1351717)) (lf 118211393151111) (lf 9445746397715736690848) (lf 3195179))) (node (node (node (lf 13356032135) (lf 3211631) (lf 13356032135) (lf 13356032135)) (lf 11879702695) (lf 1008921229322190992) (lf 8523751535)) (node (node (lf 10182836931262867980292) (lf 10940039198) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 450613) (lf 104576584825608357357961242) (lf 7852564533)) (node (node (lf 990895282853224602) (lf 13087719478) (lf 990895282853224602) (lf 990895282853224602)) (lf 105015642808479) (lf 123710025195735) (lf 141304291786976)) (node (node (lf 8412526040113556504708) (lf 16913358972) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1695939) (lf 1044961022799544484) (lf 3350935))) (node (node (node (lf 42333143965709) (lf 3506553) (lf 42333143965709) (lf 42333143965709)) (lf 3288702993) (lf 51132995510293) (lf 62129856946257)) (node (node (lf 12282159239) (lf 11274616867) (lf 12282159239) (lf 12282159239)) (lf 12685107355) (lf 68725987057741) (lf 8389615675)) (node (node (lf 8191210140627843104918) (lf 15033983072) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 581699) (lf 8265145767599913156766) (lf 3383707)) (node (lf 89464347790445215167578120) (lf 14832771277) (lf 991337) (lf 3539273)))) (node (node (node (node (lf 2483101701) (lf 3391835) (lf 2483101701) (lf 2483101701)) (lf 1925307) (lf 14966989007) (lf 1958123)) (node (node (lf 113810124972175) (lf 10939924496) (lf 113810124972175) (lf 113810124972175)) (lf 12282388627) (lf 103367511432038939215052822) (lf 958563)) (node (node (lf 32437673631771) (lf 17046986878) (lf 32437673631771) (lf 32437673631771)) (lf 103916399665309) (lf 123709890863261) (lf 139104127525053)) (node (node (lf 10805813393) (lf 138552693194836) (lf 10805813393) (lf 10805813393)) (lf 1026937276964839618) (lf 123709890961617) (lf 3440927))) (node (node (node (lf 1543626759) (lf 3424613) (lf 1543626759) (lf 1543626759)) (lf 12684992653) (lf 7584096337) (lf 132507057823949)) (node (node (lf 1543675923) (lf 98966515908636) (lf 1543675923) (lf 1543675923)) (lf 4228309015) (lf 66526963769429) (lf 1859795)) (node (node (lf 51129237069845) (lf 13087703092) (lf 51129237069845) (lf 51129237069845)) (lf 8523341879) (lf 53332690001951) (lf 140203773386943)) (node (node (lf 88255274378863047984037892) (lf 139653010145376) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 5436399685) (lf 1053967672365564066) (lf 3211569))) (node (node (node (lf 1140924421) (lf 3408241) (lf 1140924421) (lf 1140924421)) (lf 12819226791) (lf 6107603027) (lf 69826572574767)) (node (node (lf 47832446984211) (lf 10603749406) (lf 47832446984211) (lf 47832446984211)) (lf 991287) (lf 14832853147) (lf 8121147479)) (node (node (lf 52229017165847) (lf 125356540198966) (lf 52229017165847) (lf 52229017165847)) (lf 860289795624386718) (lf 140202833862871) (lf 3195139)) (node (node (lf 88858040197222780681601030) (lf 138554572243056) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 1925339) (lf 13208400242012188328006) (lf 3473729))) (node (node (node (lf 112710479126669) (lf 3375485) (lf 112710479126669) (lf 112710479126669)) (lf 7583703057) (lf 102762974708232082422267924) (lf 13577312605488510992432)) (node (node (lf 118208171532435) (lf 12214255651) (lf 118208171532435) (lf 118208171532435)) (lf 12550824091) (lf 51132995575837) (lf 16980599003)) (node (node (lf 18144022470673) (lf 1597547) (lf 18144022470673) (lf 18144022470673)) (lf 1630403) (lf 1843297) (lf 3326223)) (node (lf 128104447402121) (lf 13758931085) (lf 7584161893) (lf 3260747))))) (node (node (node (node (node (lf 1106053) (lf 3391829) (lf 1106053) (lf 1106053)) (lf 1044928033423917192) (lf 5436465223) (lf 8121098345)) (node (node (lf 112711552966797) (lf 3506557) (lf 112711552966797) (lf 112711552966797)) (lf 97318390276241) (lf 118761551708356) (lf 132507057856721)) (node (node (lf 14563942551) (lf 14228414548) (lf 14563942551) (lf 14563942551)) (lf 4094124061) (lf 105181121517887267174711324) (lf 68727732019293)) (node (node (lf 6509830175) (lf 16912449603) (lf 6509830175) (lf 6509830175)) (lf 6778626117) (lf 12986944728738600517664) (lf 3211543))) (node (node (node (lf 9463472261) (lf 3211615) (lf 9463472261) (lf 9463472261)) (lf 7315267629) (lf 13893165199) (lf 62129722662989)) (node (node (lf 927837191354310790) (lf 116557896908816) (lf 927837191354310790) (lf 927837191354310790)) (lf 4094074901) (lf 972895731106496662) (lf 974899)) (node (node (lf 87421711769747) (lf 116559507521576) (lf 87421711769747) (lf 87421711769747)) (lf 139100905971869) (lf 139103053652125) (lf 1153060608667254972)) (node (node (lf 1335331) (lf 15772336214) (lf 1335331) (lf 1335331)) (lf 5839118407) (lf 141302345474209) (lf 3326245))) (node (node (node (lf 10134560903) (lf 3424615) (lf 10134560903) (lf 10134560903)) (lf 3288719399) (lf 123709085573265) (lf 139104127590605)) (node (node (lf 29139004465171) (lf 123155772080156) (lf 29139004465171) (lf 29139004465171)) (lf 100617327796375) (lf 15101272279) (lf 8121131109)) (node (node (lf 85837127663781805736230924) (lf 12080472116) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 69823216705567) (lf 52232909938719) (lf 1148555359906676926)) (node (node (lf 125906229469349) (lf 138553766936676) (lf 125906229469349) (lf 125906229469349)) (lf 12101532535098593296392) (lf 107598678076773038304280612) (lf 3424565))) (node (node (node (lf 11342520455) (lf 3391859) (lf 11342520455) (lf 11342520455)) (lf 16040452239) (lf 14698586323) (lf 140203907735759)) (node (node (lf 10256777044238822162438) (lf 125354929586206) (lf 10256777044238822162438) (lf 10256777044238822162438)) (lf 991273) (lf 53332555816989) (lf 974935)) (node (node (lf 88521357615255) (lf 138550679928886) (lf 88521357615255) (lf 88521357615255)) (lf 516129) (lf 140202699612375) (lf 3326211)) (node (lf 783718705347707014) (lf 7315529805) (lf 1908841) (lf 3195205)))) (node (node (node (node (lf 1204359) (lf 3539285) (lf 1204359) (lf 1204359)) (lf 1433773) (lf 6375989319) (lf 15638233256)) (node (node (lf 17043571204103) (lf 3408255) (lf 17043571204103) (lf 17043571204103)) (lf 1466419) (lf 48934106488855) (lf 9445818464107210014896)) (node (node (lf 118757994446984) (lf 1925155) (lf 118757994446984) (lf 118757994446984)) (lf 4094074909) (lf 139103053766869) (lf 14020088513050675216444)) (node (node (lf 6509830161) (lf 117661971955796) (lf 6509830161) (lf 6509830161)) (lf 55531042086981) (lf 123710025212121) (lf 3277083))) (node (node (node (lf 13221601413) (lf 3440993) (lf 13221601413) (lf 13221601413)) (lf 7315365933) (lf 8781650092566125265038) (lf 62129722466349)) (node (node (lf 6493974569610265067656) (lf 15771762704) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12617949362) (lf 53332287348821) (lf 811091)) (node (node (lf 120407194820755) (lf 15771959336) (lf 120407194820755) (lf 120407194820755)) (lf 1135011022429847708) (lf 9298154428528259072156) (lf 14093884496544902529086)) (node (node (lf 1368227) (lf 139652339056726) (lf 1368227) (lf 1368227)) (lf 581639) (lf 8302034753247350751392) (lf 3326247))) (node (node (node (lf 13355835527) (lf 3195245) (lf 13355835527) (lf 13355835527)) (lf 3154436111) (lf 132505178579089) (lf 9298240007368015970476)) (node (node (lf 46731190509573) (lf 10469965852) (lf 46731190509573) (lf 46731190509573)) (lf 100617260679318) (lf 6241869851) (lf 8389566549)) (node (node (lf 121508719763613) (lf 138550545711156) (lf 121508719763613) (lf 121508719763613)) (lf 105015911309471) (lf 69825364418591) (lf 141304224686305)) (node (node (lf 125905692565637) (lf 983147) (lf 125905692565637) (lf 125905692565637)) (lf 1679555) (lf 130307497435301) (lf 3522871))) (node (node (node (lf 11342585993) (lf 3424633) (lf 11342585993) (lf 11342585993)) (lf 7583703087) (lf 14698569875) (lf 1080995317913600174)) (node (node (lf 10671546503) (lf 10604183582) (lf 10671546503) (lf 10671546503)) (lf 94905178124558541550665754) (lf 53332555767885) (lf 2056315)) (node (node (lf 122608365592719) (lf 14362001475) (lf 122608365592719) (lf 122608365592719)) (lf 1441185969645944864) (lf 122609976598687) (lf 3482023)) (node (lf 3288670247) (lf 6241755149) (lf 7047258153) (lf 3424585)))) (node (node (node (node (lf 1597587) (lf 3473751) (lf 1597587) (lf 1597587)) (lf 1532079) (lf 7449731087) (lf 876643)) (node (node (lf 87420906365063) (lf 3539327) (lf 87420906365063) (lf 87420906365063)) (lf 12550840499) (lf 103366625961301253300994070) (lf 9445818463007429755056)) (node (node (lf 14496825480) (lf 983075) (lf 14496825480) (lf 14496825480)) (lf 8389107741) (lf 139103322218709) (lf 141304224653533)) (node (node (lf 123705863954589) (lf 15772319828) (lf 123705863954589) (lf 123705863954589)) (lf 117111747289221) (lf 123710025179297) (lf 3440925))) (node (node (node (lf 1543577607) (lf 3539297) (lf 1543577607) (lf 1543577607)) (lf 12684992677) (lf 62128917192783) (lf 110016824881924623630434348)) (node (node (lf 7674638256168252850312) (lf 86871887822876) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1499191) (lf 66526963769431) (lf 2056419)) (node (node (lf 981886983952621714) (lf 139649252048936) (lf 981886983952621714) (lf 981886983952621714)) (lf 8523341883) (lf 53332690034719) (lf 115457101795695841518534718)) (node (node (lf 55528894341157) (lf 131956428636256) (lf 55528894341157) (lf 55528894341157)) (lf 117661570228418) (lf 9445746396616225063072) (lf 3244331))) (node (node (node (lf 7305658333200028598407) (lf 3285391) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 12819243183) (lf 1080978823360118928) (lf 7584211023)) (node (node (lf 10182981046450943836164) (lf 92369580261406) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 3691421737) (lf 14967087323) (lf 7852433461)) (node (node (lf 8117414157133615939724) (lf 116560447045686) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 140200551833775) (lf 140202833862875) (lf 141304157569248)) (node (node (lf 1368103) (lf 17046683755) (lf 1368103) (lf 1368103)) (lf 1794255) (lf 1062975421309026468) (lf 3375425))) (node (node (node (lf 9887797121270329483268) (lf 3539321) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 7583703085) (lf 102762974726248130400632900) (lf 62129856946225)) (node (node (lf 14429642887) (lf 11275624488) (lf 14429642887) (lf 14429642887)) (lf 16845873339) (lf 53332555702301) (lf 8523833435)) (node (node (lf 8191210140627843072142) (lf 15301640259) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 680003) (lf 9371954918371161194654) (lf 3178761)) (node (lf 97318121824421) (lf 15906513101) (lf 8121032745) (lf 3162443)))) (node (node (node (node (lf 4630585349) (lf 3440987) (lf 4630585349) (lf 4630585349)) (lf 1053944579064430754) (lf 16040730831) (lf 1925347)) (node (node (lf 113811198713999) (lf 92368640737296) (lf 113811198713999) (lf 113811198713999)) (lf 1482805) (lf 103367511432038389123694614) (lf 958547)) (node (node (lf 50029859676187) (lf 98967321215016) (lf 50029859676187) (lf 50029859676187)) (lf 139100906021045) (lf 139103322218653) (lf 1153060609606910172)) (node (node (lf 15100813469) (lf 139652204838996) (lf 15100813469) (lf 15100813469)) (lf 954875284410613892) (lf 141302345474265) (lf 3522847))) (node (node (node (lf 2617368583) (lf 3457381) (lf 2617368583) (lf 2617368583)) (lf 15906349229) (lf 6510223377) (lf 132507057823917)) (node (node (lf 1812111379) (lf 100066027552796) (lf 1812111379) (lf 1812111379)) (lf 3691307031) (lf 8120901717) (lf 1859763)) (node (node (lf 51129505521685) (lf 116560312827956) (lf 51129505521685) (lf 51129505521685)) (lf 4228243487) (lf 69825498701903) (lf 1153061709118554334)) (node (node (lf 99517413531813) (lf 15301697636) (lf 99517413531813) (lf 99517413531813)) (lf 7047094341) (lf 1876069) (lf 3244337))) (node (node (node (lf 2751602697) (lf 3441009) (lf 2751602697) (lf 2751602697)) (lf 11745419407) (lf 5704933395) (lf 8523735119)) (node (node (lf 47830836371463) (lf 13087522846) (lf 47830836371463) (lf 47830836371463)) (lf 8120623145) (lf 9224371956933029675162) (lf 8121147447)) (node (node (lf 52228882915351) (lf 12214689846) (lf 52228882915351) (lf 52228882915351)) (lf 1144019321196232862) (lf 123710025162911) (lf 3227907)) (node (node (lf 100617059377319) (lf 139654083887216) (lf 100617059377319) (lf 100617059377319)) (lf 1053962173398220994) (lf 13208400242012188327974) (lf 3506497))) (node (node (node (lf 112711552868493) (lf 3391869) (lf 112711552868493) (lf 112711552868493)) (lf 91882494582086001678942224) (lf 102762974726246480931749908) (lf 13577312605488242360368)) (node (node (lf 118209782145171) (lf 12215148598) (lf 118209782145171) (lf 118209782145171)) (lf 16845856923) (lf 68725718556701) (lf 16980598971)) (node (node (lf 2214846493) (lf 1925315) (lf 2214846493) (lf 2214846493)) (lf 1728707) (lf 53332690051153) (lf 3457297)) (node (lf 128104984289445) (lf 15906611405) (lf 62129454227497) (lf 3293515))))) (node (node (node (node (node (lf 1204357) (lf 3424597) (lf 1204357) (lf 1204357)) (lf 1044931881915957384) (lf 6376005711) (lf 8121032745)) (node (node (lf 918828891648401540) (lf 3539325) (lf 918828891648401540) (lf 918828891648401540)) (lf 132503030833321) (lf 120960574963908) (lf 132507057660081)) (node (node (lf 14563860617) (lf 14362632278) (lf 14563860617) (lf 14563860617)) (lf 8389107771) (lf 123709890978005) (lf 68727732019261)) (node (node (lf 2214830097) (lf 16913031292) (lf 2214830097) (lf 2214830097)) (lf 6778691653) (lf 12986944728738600452128) (lf 3277079))) (node (node (node (lf 11074084997) (lf 3318163) (lf 11074084997) (lf 11074084997)) (lf 4094009381) (lf 16040845519) (lf 62129722662957)) (node (node (lf 1187857) (lf 117657408552976) (lf 1187857) (lf 1187857)) (lf 3557072917) (lf 999917878962077846) (lf 1007715)) (node (node (lf 102815008792731) (lf 117659019165736) (lf 102815008792731) (lf 102815008792731)) (lf 139100905906333) (lf 9298167940976811344076) (lf 2089087)) (node (node (lf 303139) (lf 131955757547606) (lf 303139) (lf 303139)) (lf 647239) (lf 141302345441489) (lf 3211559))) (node (node (node (lf 11208302727) (lf 3457383) (lf 11208302727) (lf 11208302727)) (lf 4228259887) (lf 132505178595473) (lf 139104127590573)) (node (node (lf 46731190509587) (lf 125354795368476) (lf 46731190509587) (lf 46731190509587)) (lf 105015642742935) (lf 15101272277) (lf 8121131093)) (node (node (lf 103914654638235) (lf 15772057652) (lf 103914654638235) (lf 103914654638235)) (lf 69823216672815) (lf 69825364451359) (lf 141304359002353)) (node (node (lf 125905424130181) (lf 139653278580836) (lf 125905424130181) (lf 125905424130181)) (lf 12101532535098593280008) (lf 107598678058756990325784612) (lf 3506485))) (node (node (node (lf 9731907717) (lf 3252619) (lf 9731907717) (lf 9731907717)) (lf 1450033) (lf 14295916691) (lf 140203907735727)) (node (node (lf 10671546515) (lf 10604077086) (lf 10671546515) (lf 10671546515)) (lf 1405189058061565992) (lf 68725718605909) (lf 974903)) (node (node (lf 105014166282391) (lf 139650191573046) (lf 105014166282391) (lf 105014166282391)) (lf 499761) (lf 122610245099679) (lf 3350935)) (node (lf 819750800901554310) (lf 6241755205) (lf 7584161893) (lf 3227973)))) (node (node (node (node (lf 1335431) (lf 3359063) (lf 1335431) (lf 1335431)) (lf 1532077) (lf 7449731143) (lf 1925227)) (node (node (lf 25840603766799) (lf 3441023) (lf 25840603766799) (lf 25840603766799)) (lf 3959857203) (lf 52232641372183) (lf 8892402629997261095088)) (node (node (lf 14496825494) (lf 1335403) (lf 14496825494) (lf 14496825494)) (lf 8389107765) (lf 121510733455517) (lf 14020088513050138345532)) (node (node (lf 10625756950164884652048) (lf 123159530176596) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 55531042021381) (lf 123710025212065) (lf 3293467))) (node (node (node (lf 13221798021) (lf 3473761) (lf 13221798021) (lf 13221798021)) (lf 11879686309) (lf 1712209) (lf 68726792429645)) (node (node (lf 7674566190327676371080) (lf 131951059927056) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12148162724) (lf 5973401685) (lf 811059)) (node (node (lf 837756402579759250) (lf 131952670539816) (lf 837756402579759250) (lf 837756402579759250)) (lf 1564735) (lf 1826911) (lf 14093884496544902398014)) (node (node (lf 1466531) (lf 125359358771296) (lf 1466531) (lf 1466531)) (lf 5839118407) (lf 9445746397716005191840) (lf 3522857))) (node (node (node (lf 11208417415) (lf 3309933) (lf 11208417415) (lf 11208417415)) (lf 7449468967) (lf 132506252353681) (lf 9298226494919463764140)) (node (node (lf 46732801187861) (lf 138548935098396) (lf 46732801187861) (lf 46732801187861)) (lf 104465886920854) (lf 8255168603) (lf 8389566517)) (node (node (lf 846764701413228684) (lf 139650057355316) (lf 846764701413228684) (lf 846764701413228684)) (lf 140200551866551) (lf 69825364353055) (lf 141304291885296)) (node (node (lf 125906229436549) (lf 1925240) (lf 125906229436549) (lf 125906229436549)) (lf 1794253) (lf 1062977070778040516) (lf 3227961))) (node (node (node (lf 1155085) (lf 3449251) (lf 1155085) (lf 1155085)) (lf 62125695688721) (lf 8043744303020015894674) (lf 1144045712696787118)) (node (node (lf 12282224791) (lf 138549069316126) (lf 12282224791) (lf 12282224791)) (lf 12819341499) (lf 68725987057749) (lf 8523849851)) (node (node (lf 7010483411371519295630) (lf 14362894422) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 1597507) (lf 140202699579551) (lf 3514795)) (node (lf 2751782921) (lf 7315496973) (lf 8121098345) (lf 3457353)))) (node (node (node (node (lf 873787397950718084) (lf 3490135) (lf 873787397950718084) (lf 873787397950718084)) (lf 1925295) (lf 100949364644900102929432590) (lf 1007723)) (node (node (lf 113809185431687) (lf 85771570872336) (lf 113809185431687) (lf 113809185431687)) (lf 12148170899) (lf 103367511432038939215151126) (lf 974965)) (node (node (lf 1269787) (lf 1335416) (lf 1269787) (lf 1269787)) (lf 68723570810909) (lf 123709890928797) (lf 141304224653501)) (node (node (lf 10805829777) (lf 131955623329876) (lf 10805829777) (lf 10805829777)) (lf 125907840311429) (lf 123710025113761) (lf 3522845))) (node (node (node (lf 2617319431) (lf 3375461) (lf 2617319431) (lf 2617319431)) (lf 11611185293) (lf 6510223437) (lf 110016824868412175078228012)) (node (node (lf 7674638256168252833928) (lf 10940022812) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3691405335) (lf 8120901719) (lf 2056403)) (node (node (lf 1286173) (lf 100067638165556) (lf 1286173) (lf 1286173)) (lf 4228309039) (lf 53332690001999) (lf 141304358887615)) (node (node (lf 55528894275589) (lf 15033368672) (lf 55528894275589) (lf 55528894275589)) (lf 113263053914246) (lf 1859683) (lf 3309867))) (node (node (node (lf 1122313) (lf 3309935) (lf 1122313) (lf 1122313)) (lf 11879702671) (lf 1728595) (lf 7584210991)) (node (node (lf 1237015) (lf 98966650126366) (lf 1237015) (lf 1237015)) (lf 8120623157) (lf 14832853203) (lf 8523817079)) (node (node (lf 990895282853224588) (lf 117659958689846) (lf 990895282853224588) (lf 990895282853224588)) (lf 140200551833759) (lf 123710025195679) (lf 3162371)) (node (node (lf 3691372583) (lf 17047576702) (lf 3691372583) (lf 3691372583)) (lf 1925327) (lf 1062977070777794724) (lf 3408193))) (node (node (node (lf 86321394720901) (lf 3187075) (lf 86321394720901) (lf 86321394720901)) (lf 3288670225) (lf 102762089264516544363790356) (lf 62129856716849)) (node (node (lf 14429905047) (lf 12080021539) (lf 14429905047) (lf 14429905047)) (lf 12819325107) (lf 68725987057693) (lf 8523833403)) (node (node (lf 8191210140077751713934) (lf 15302418532) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 811075) (lf 9371954918371161129118) (lf 3211529)) (node (lf 92919941079177) (lf 14832738501) (lf 860201) (lf 3195211)))) (node (node (node (node (lf 2483134469) (lf 3178845) (lf 2483134469) (lf 2483134469)) (lf 1417261) (lf 14027448463) (lf 2056427)) (node (node (lf 96217938911367) (lf 98965710602256) (lf 96217938911367) (lf 96217938911367)) (lf 3557187621) (lf 122610110881943) (lf 1007735)) (node (node (lf 32437673615379) (lf 100066832859176) (lf 32437673615379) (lf 32437673615379)) (lf 139100906021021) (lf 139103053717709) (lf 1153060609606910140)) (node (node (lf 123705863938193) (lf 123159664394326) (lf 123705863938193) (lf 123705863938193)) (lf 1026932878448541828) (lf 123709890961569) (lf 3326241))) (node (node (node (lf 2617434119) (lf 3506533) (lf 2617434119) (lf 2617434119)) (lf 15906218125) (lf 7583965201) (lf 139104396091597)) (node (node (lf 10403111059) (lf 13087506460) (lf 10403111059) (lf 10403111059)) (lf 34638307581975) (lf 8120967257) (lf 1728691)) (node (node (lf 51131384569877) (lf 117659824472116) (lf 51131384569877) (lf 51131384569877)) (lf 8523341871) (lf 53332689936415) (lf 1153061709118554302)) (node (node (lf 95119098552453) (lf 15772450916) (lf 95119098552453) (lf 95119098552453)) (lf 12101532535098593296452) (lf 59930162520101) (lf 3309873))) (node (node (node (lf 9740061023700435124228) (lf 3457393) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 16040452263) (lf 6107619411) (lf 8523735087)) (node (node (lf 47832447049751) (lf 116558836432926) (lf 47832447049751) (lf 47832447049751)) (lf 434217) (lf 1810525) (lf 1040503)) (node (node (lf 86441664369572614550798358) (lf 15772074038) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 516157) (lf 140202833862863) (lf 3252619)) (node (node (lf 96218610196615) (lf 16912449656) (lf 96218610196615) (lf 96218610196615)) (lf 1679437) (lf 13208400238713250562086) (lf 3522881))) (node (node (node (lf 95118293049477) (lf 3416479) (lf 95118293049477) (lf 95118293049477)) (lf 97318524493969) (lf 102762974726248130400518164) (lf 13577312604388730732592)) (node (node (lf 118209782210711) (lf 1597475) (lf 118209782210711) (lf 118209782210711)) (lf 9224227824150620029082) (lf 68725718491165) (lf 17114816731)) (node (node (lf 53328528793629) (lf 16107724912) (lf 53328528793629) (lf 53328528793629)) (lf 1859779) (lf 53332689952801) (lf 3522833)) (node (lf 128104447385737) (lf 15906480269) (lf 8121032805) (lf 3342667))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x279617282db123d 0x279e1d484b30925 0x27a64ab84b512b1 0x27ae4c684b5131d) (w 0x27ac25d84b1133d 0x1c8c29188cc93d7 0x5a4f6c301061a 0xb2a4f7c06100ce)) (q (w 0x70c15949f18526 0x27d6377872e93e7 0x125a4fbc6e30692 0x8dc0a749f988b2) (w 0x1aa423a49fb846a 0x220440489fd8e12 0x20ec41e876b0eda 0x188c1c385fb0b92))) (q (q (w 0x1a8c354872e8edb 0x280643f883893ff 0x125624d86a30929 0x12821fdc3fb010d) (w 0x222c407449b8ad6 0x1254502c7e91407 0x281e1d485f70786 0x21f2504c54113ed)) (q (w 0x28364158a0b90fe 0x28a507c5850e12 0x194c3964a1184ca 0x22c04b80b09427) (w 0x1adc39e4a1587ba 0x28662328482942f 0x5440ab82f30269 0x22c413b89309437)))) (q (q (q (w 0xf7250ec06100ca 0x120a50fc5610aae 0x1c72510c71d0d6e 0x12bc23c4a238df2) (w 0x3c42514a2588b2 0x28a64458888944f 0x1c343978a2b90f6 0x28b637786e10a9a)) (q (w 0x28be07380ed002d 0x1ba425780df0931 0x282c42d4a3188b2 0x28d633c87091467) (w 0x28de14d82990265 0x25244a686391285 0x28ee0cc81129473 0x1e4a51ec5b90bb5))) (q (q (w 0x222c434479390fe 0x222c4014a3f9112 0x131c4944a41901e 0x1be43904a43924a) (w 0x291e4458828948b 0x292e2c48a499112 0x1c82526c19911d9 0x293e3a486f90646)) (q (w 0x253c231856f0945 0x294649f88d7127a 0x294e42388611029 0x171a52ac357059d) (w 0xd5c1654a578d5a 0x296e43f880494b3 0x18e42e74a5d9056 0x291e523880e94bf))))) (q (q (q (q (w 0x20cc4184a618926 0xdb42c487dd1063 0x224c418858694c7 0x299e437880694cb) (w 0x51423e8a698f2a 0x29b62ae84a294d7 0x29be24986a90e55 0x872538c6f90e3d)) (q (w 0x6ac0de81c5137e 0x29d619d872e94e7 0x291253bc88b0fa9 0x17a44d74a798e92) (w 0x29f6445887a94f7 0x5c23c2c78501c5 0xffc3914a7f8322 0x137c31087229503))) (q (q (w 0x2a1644588589507 0x1e22543c6390e49 0x21fc42d47638ec6 0x1edc41387fc8f13) (w 0x872544c20b0792 0xb32545c61b0cce 0xa5c1564a8d83c2 0x104420a8a6e951f)) (q (w 0x29be0de82b28823 0x11de23b869d08fd 0x1ee610587670f71 0xb3a548c4630905) (w 0xa6c1654a9383c2 0x2a5e0f08054952b 0x278254cc3250e41 0x15bc5134a9b8dc2)))) (q (q (q (w 0x2a762918482944f 0xab254fc19111d9 0x1d9c3c54aa18526 0x2a8e117821c8f17) (w 0x5a3e1c87f0f85 0x1c92552c9171306 0x2aa62928aa78c7e 0x2aae40588330f8d)) (q (w 0x2ab641e88611011 0x162a557c5c708f6 0xc941564ab194ba 0x2ad60ee82ce9567) (w 0x222255bc34f0439 0x2ac423f4a7794ee 0x2ae6419880a88ff 0x2aee0ce819111c5))) (q (q (w 0x2af60d581ad0409 0x21aa55fc86f10d9 0x15742534ac194b6 0x2b1644588409587) (w 0x1bd43974ac7906e 0x2b2e35f82cc9593 0x1372566cac70bbd 0x14642d54acf8df6)) (q (w 0x1ede3db820a95a3 0x2a163968a851111 0x19ba569c51d1531 0x2b043754ad58846) (w 0x2b66143820895af 0x2b6e32082870d29 0x5a56ec9ff092d 0x3ac46ec8d311ba)))))) (q (q (q (q (q (w 0x238256fc0f101ea 0x2b7c483896f145e 0x2ace1498ab2945f 0x2b7e07980e9002d) (w 0x259a570c4b50929 0x2202571c98b15be 0x13dc3864ae590de 0x2ba626f870c95cf)) (q (w 0x2552575c69f0e19 0x12e44924aed8972 0x2bc61c083be95df 0x223c579c86f1025) (w 0x1fb257bc49315eb 0x2bee4168af990de 0x2bfe2c48afd878a 0xf12580c6f90e79))) (q (q (w 0x1d72581c76b0fda 0xc3da8b0590ce 0x2c26191821c960f 0xacc35f8719090d) (w 0xc745844b0b855e 0x1fe2586c2ad1613 0x2c161e48003160a 0x1c32587c6b90e89)) (q (w 0x1c32588c76910fa 0x2c562c58b13941a 0x17120e4c1c9055d 0xa4c1574b178d4e) (w 0x1b8429c84929633 0x201443f87ea9637 0x4a428884dc963b 0x2c86180836c963f)))) (q (q (q (w 0x872591c3010559 0x1cba592c31f064e 0x15042c48b279492 0x1d9c3b24b298682) (w 0x1d9e14b80c28ecb 0x20e423a86ad0b85 0x872595c769100a 0xabc156834d046a)) (q (w 0x1b02596c29313e2 0x280c43d4b2f8532 0x2cce41988169663 0xa6410e47cb8f96) (w 0x1c341b089f4966b 0x20a443d888f0b0a 0x203c40987730ed6 0x1bbc22c86e10926))) (q (q (w 0x1c221b0c4ef0d9a 0x1bec36047738dde 0x13c40678478966f 0x28342c54b398daa) (w 0x298653085849677 0x124a59eca5d0b09 0x162a59fc4590dd2 0x2c4c2c24b418876)) (q (w 0x1a4c119868a9627 0x2d1652385849687 0x2d0e3458b430c9d 0x1c2a5a3c7010439) (w 0x2d2e1878b498c56 0x11d23f8c8330fe1 0x299c4404b4d870e 0x1c34354847894cf))))) (q (q (q (q (w 0x1dbc440880b169f 0x1dbe3e287c70ed6 0x1d763af875d0005 0x11e23afc6cd0edd) (w 0x193a3b5c76b100e 0x1dbe346869307ea 0xd823e2c12702e5 0xe1c4a143618a72)) (q (w 0x2d461c3895a9017 0xaaa5a9c3e90e11 0x10f444f4b558526 0x1f363b887cc96af) (w 0x82a3b8c7710f91 0x72c5aa47c9960e 0x2d6657d858a960f 0x11e23dac7b50415))) (q (q (w 0x1a9c2e14b5b94ce 0x1fe63fc83c896bb 0x2d7e190831b0439 0x21f423a86a90e19) (w 0x217a3b4c769100a 0x2d86417885f90c2 0xefa5b1c58b0cfe 0x17ec5b2c58b15f6)) (q (w 0xaca5b3c43b070e 0x1ab42e38b698366 0xe1c2fd83be96d7 0x15a409484dc96db) (w 0x28043f54b6f8dfe 0x2dce11a82ac96e3 0x22ea3f7c8610fdd 0x1dc0ab4b7589e2)))) (q (q (q (w 0x2de632385d096ef 0x11d25bdc6ab0e5d 0x1d5c0014b7d89da 0x13c42c247578eb2) (w 0x2dfe19789f08eb3 0x11d25a3c61f168d 0x2d1458d4b818702 0x1be439f4b458a72)) (q (w 0x2e1627888bc9707 0x1c2a5c3c02f002d 0xd5c3a24b89861e 0x2e3603c80b29717) (w 0x12545c7ca470b11 0x2e4e1cc84889723 0x2e5649385391269 0x2e5e233829b0d81))) (q (q (w 0x11425ccc1250185 0x66c05680b500f6 0x2e7644587e89737 0x42a5cfc067015d) (w 0x1b405a4ba181ae 0x13c45588b389747 0x6145894ba588b2 0x2ea61a0872e974f)) (q (w 0x128a5d5c6230e11 0xbec3604bad88c6 0x15c08542fb85fa 0x2bcc24942fd81ae) (w 0x2d064158b40975f 0x2e7a5d8c25d0159 0xbcc1954b9f80ee 0x78c1a787448657))))))) (q (q (q (q (q (q (w 0x78e0d682150e02 0x12625d9c27b06d9 0x1f2e37482c10f96 0xcb25dac2d9126d) (w 0xa2c5d14bb7846a 0x11be060846e9747 0x1b8429c86ef14e9 0x170c1c084889773)) (q (w 0x11d25ddc6a709be 0x2ef61c3871114ce 0x20da5dfc4630909 0x15345d44bc19116) (w 0x2894533870c9753 0x1b3c18b80cf09fa 0x29612e80a49787 0x1cd2542ca850cf5))) (q (q (w 0x1b0239ac5db0d4e 0xf6c30e897d08de 0x1ab42ed43db8c3e 0xaaa5e2c49908df) (w 0x8cc38f86b9045e 0x8ce04c80b4845f 0x11e25e3c6530e55 0x4745444bc989fa)) (q (w 0x21bc4474bcb8236 0x834107835c979b 0x2f46572883a979f 0x12925e9c5c90e16) (w 0x11ea5eac0fd08d6 0x2f5e368838714ae 0x27e45ecca4108f1 0x2f761c085d497b7)))) (q (q (q (w 0x11ea5efc43f113d 0x29f44204be18da2 0x1f9643c87e494fb 0x12625adcb5b0e19) (w 0x2f962f08be394a6 0x2f9e02880530599 0x2a225b8cb710785 0x177a5f4c65d0cbe)) (q (w 0xbc0e84beb8d5a 0x281650283c297db 0x7925f7c86f10b9 0x1afc56582cb04b6) (w 0x2fce023811297e3 0x12625fac0470221 0xea42578a251482 0xaba512c4590dca))) (q (q (w 0x27da5fbc115004e 0x21242ef4bf98a9a 0x205e40b86af1066 0x176a419c6510bc1) (w 0x205c3e54bfb8d4e 0x20ea3e5c6e50932 0x2ab42e1481790de 0x2ab6310871e9077)) (q (w 0x235a5e6cbcd1089 0x287e49d8947143e 0x16ca423c861108d 0x7925fec4430ab2) (w 0xb2c0d6825301e6 0x23c5e54bff8592 0x23404787c89803 0x57c0b1811b0232))))) (q (q (q (q (w 0x188c385411982f6 0xe1c3118bd28f93 0x278c2a688ee97a7 0x35c1664c039356) (w 0x218441e4c0583aa 0xab41778bb6907b 0x6840874bb7855e 0x30265f787ec980f)) (q (w 0x17421f83c70cfe 0x17240f883c69817 0x21fc43788390fda 0x7c633f885b10ba) (w 0x1c843f6c6b90559 0x172241cc47509be 0xab40d986b9155a 0x2b94436485d8566))) (q (q (w 0x2b96375870d155b 0x1262606c6c30dde 0x280c4344c0f97d6 0xea437584951823) (w 0x3045c34c13896e 0x1baa5c3c4830912 0x304424b4c15947e 0x12c422c8c118dd6)) (q (w 0xbfe09382fe982f 0x27d260ccaf513f1 0x2eb260ac6d7182a 0x2b0423c4c1b8982) (w 0x1b1c4cd4ac18dd6 0x18e438f4c1d8d86 0x171c5e0880e983f 0x16e41d483870932)))) (q (q (q (w 0x2a8e12a8aa29783 0x37c2a68c1917f1 0x1b6c60b4bf98dd2 0xaaa610c54d182f) (w 0x10fc1e34c238d7a 0x309e35e82ae984b 0x2f2a3b2c7650005 0x5ec0a1814500e2)) (q (w 0x30ae2578bf89853 0x2692616c55b094d 0x3bc07b88e91842 0x305c4d54c2181ae) (w 0x35c07780f71806 0x3a44f781149807 0xea42f049ef980e 0x305e04c8174980f))) (q (q (w 0xd72617c6e11751 0x27c412d8c3185de 0x30bc4d480f7059a 0xdb43ea888b1112) (w 0xa4c39386ef0682 0x199c0f2488991da 0xd3c17a873f0592 0x7260e4832c9867)) (q (w 0x7a40798adf1866 0x278438182931306 0x67446683151112 0xb644b181790332) (w 0x124c0ae8142986b 0x21fc43788110f2a 0x4423cac805100e 0x8d41574805986a)))))) (q (q (q (q (q (w 0x201e4f882ef065a 0x258c14988050206 0x20160ce870305b2 0x2ada516c3411459) (w 0x20145504ab786aa 0xcb2402c2d912c6 0x6cc1574c35842a 0x1f843d781f3186f)) (q (w 0x17421f867d10c6 0x75417a873f0ca2 0x1c0c14982c90392 0x1c0c17781c883e7) (w 0xbd60e782ae8393 0x22240e481f313c1 0x270c2fe88cd062a 0x1cfa0f9c29305ea))) (q (q (w 0x7cc55047af8ca2 0x6640bc898315be 0x7ce0ce81a11162 0x6743818293100d) (w 0x20144ec81f3055a 0x7ce16c89630526 0xa4c4c18bf715bd 0xb644b181f3021e)) (q (w 0x11d409d815e83e7 0x21bc401879b08f6 0x125c40788131116 0x1b4422c84af070e) (w 0x2e1a403c9a9100b 0x1534403480f8a2a 0x201e4d483410dc2 0x1cfc409c25f0591)))) (q (q (q (w 0x2662431c6f906aa 0xbd440789c3100e 0x3cc07b8adf055e 0x5e4149898301ae) (w 0x674466819911da 0x27c412d82cc901f 0x29dc39948898526 0x222253bc65306da)) (q (w 0x87443189e1101e 0xa4c4e78323063a 0x7cc4ef82d912c6 0xb644b18293055a) (w 0x19f460483c483e7 0x43a407c43f0ca6 0x260c0f98bf715be 0x7ce16c89630526))) (q (q (w 0x9dc45881a113dd 0x260c16c896303e6 0x9de2dc85dc83e7 0x27be4f888891861) (w 0x11642588ad71791 0x2dcc1574c098d8e 0x21b65f7886c96e7 0x1baa5f7c55b0945)) (q (w 0xb940f94c3990d6 0x15341a08a7683e7 0xabc2d28b869877 0xcbc1674b8797ee) (w 0xab261fc1d5187b 0x194c33d4c4193de 0x43c0cc8c409887 0xc045b44c418526))))) (q (q (q (q (w 0x302636d8c0896d3 0x5e40ce88071199 0xbd44e180d717ee 0x260c56f848b0526) (w 0x19ea403c0ef11da 0x1c44328887d0f12 0x233416484fd03c6 0x166418081c9065a)) (q (w 0x2fdc1568b73033a 0x1d2c4ec86230da2 0xbd44e1874913be 0x276413c85fd0526) (w 0x266440389e10e96 0x2b7c17a89c3170e 0x260c14981e901e6 0x78e3938c408393))) (q (q (w 0x27c42cccb73156d 0x273c14981e313c2 0x166462041c98392 0x7244d480f713e2) (w 0xa4c0f982e5139e 0xb9416c89628393 0x7ce3f087de83c7 0x17f644a859986da)) (q (w 0x78a3c4c34106d9 0x9740ba41c98392 0x19fa3efc353059e 0x2adc4f84807887e) (w 0x1d244318b0c90fb 0x16e42ef4b0d8526 0x2012620c3a9170f 0xd0446689c302fa)))) (q (q (q (w 0x23b455982f50a9a 0xa4c06b80ef15be 0x1a42622c6e11306 0x2c22623c71d0b36) (w 0xa4c1568c499112 0x273c58689e1188a 0x266426289a913be 0x2bd424b4c45898e)) (q (w 0x1b84377854d1752 0x94c306876e9897 0x1d2c619821d0cce 0x2d7a3b7cab70592) (w 0x233405b8b9f04ae 0x7c427e88b1085e 0x9e4311876d1816 0x6cc015876f13b2))) (q (q (w 0x7a45508b73055e 0x3cc3668703139e 0x180c1c38105020e 0x260c56f82f51386) (w 0x23b462589e10526 0x78c62280d701de 0x26a4263899908b2 0xb940e484ab098a)) (q (w 0x222459689ee8393 0x21f40f8c293055a 0x273c1498b7304af 0x1dbe3728c408edb) (w 0x1db24c1c6ef0e19 0x7260f182e50392 0x2f923b6c3a90785 0x27be37086530752)))))))) (q (q (q (q (q (q (q (w 0x2b7e14988631611 0x21064208b9d0785 0x30ea5cec04f0591 0x1b345e94b9f8dc2) (w 0x302e25789f897a7 0xaba422c86f1089 0x30ce0d7886f8356 0x145424141c98392)) (q (w 0x30563618c149877 0x2f2636a80cf1791 0x124a5edc45917b5 0xa42424c418752) (w 0x223c2a68bae988b 0x72416f894a975f 0x17f45d441c985ca 0x313637083410dde))) (q (q (w 0x258a3cec7e10f39 0xb565da82e305aa 0x2ea2171c6db1535 0xc5445e4a9b8dde) (w 0x199c5a34ba992ca 0xaba5dac7430e82 0x1afc320863917da 0x145424184891442)) (q (w 0x17343254bed898e 0x1afc1fc82af16e6 0x145424184891442 0x18645104c4f898e) (w 0x2fb42638515189e 0xa4c0778a5897db 0x1c7435a85d4989f 0x8741a8874098a3)))) (q (q (q (w 0xe1c4e24c53968e 0xac11b81d098ab 0x28462158a10846f 0x292016c02d07f5) (w 0x6ac11b404b8096 0x8de30d866e814b 0xed21fdc61b0cd9 0xdec1db43b586f6)) (q (w 0x16ee1bf85ba876f 0xe721cdc3790735 0xde41cf439d86f2 0xe861bc83a0873f) (w 0x7920f3c1ad03cd 0xdec1dc41e5835a 0x192e30c864a8773 0x193a326c6190c99))) (q (q (w 0x6ac0e8464f8c32 0x74e0d581d283a3 0x2efa336c61b15a9 0x6ac551466f8986) (w 0x18de30886369547 0x18ca31ac6110c69 0x6a40ed46338c22 0x76e1b883908353)) (q (w 0x198a0dcc1a70371 0x69c0dd43918c26 0x6ee48d8ae2834f 0x279a331c5eb0edd) (w 0x1b7c509476f8dca 0x2b5636b872e93cf 0x2a6a53ac6e314e9 0xc8c1174a9b8dc2))))) (q (q (q (q (w 0x2b8e36b8c0c845f 0x10425d2c4ad1749 0x12e45b344118a92 0xd86256836096cf) (w 0x304a5f2c6e517c9 0x1b7c39a4c0d8dca 0x2f4e2fd8bd28e6b 0x308253bc6df14ed)) (q (w 0x17c44f74c138d8e 0x2fa63098be893df 0x203a596c8891659 0x1b1c601480f8be2) (w 0x28560088a149807 0xa5e0c6e51781 0x1d6c00147618ec2 0x1d6e3d8820a8007))) (q (q (w 0xbb2105c7b30415 0x1fd41e442ed8fa2 0x1ece3fb83c88f63 0xf223e8c7fb0791) (w 0x1ffc1e447f58ffa 0x105e40084168793 0x134a3fbc81b09a5 0x219435944d3903a)) (q (w 0x1e6644587988d67 0xbb220bc88b082d 0x21fc3fb42ed90fe 0x1ace43f86b28fef) (w 0x1e5a3bec8610ef9 0x1f843bf47978fc2 0x1d6e43b875a8eff 0x20823d8c8770f61)))) (q (q (q (w 0x21e442647e190f2 0xe43c80028ff7 0x1eca105c8790415 0x219c3d447b390f2) (w 0x1f3e43387ce8f53 0x1f423f3c8670fcd 0x209c3c747d190aa 0x1d8641387608f1f)) (q (w 0x1dea3fac8270fe9 0x1f4c3d2477b8fa6 0x1e463e987908f4b 0x1e0a3d6c7d30f59) (w 0x1f4c3cf47838fa6 0x1f4e4be80168f3f 0x5a1e9c3d3002d 0xde400b437d86fa))) (q (q (w 0x1ff647f801686f3 0x5a3ffc97b002d 0xdec00b436f86de 0xdfe1bf801686f7) (w 0x5a1e6c3cd002d 0x248c00b43d987b2 0x206e4bb80169003 0x5a40ec96b002d)) (q (w 0x262c00b4821930e 0x21364bf8016904f 0x5a42ac96f002d 0x25cc00b486192a6) (w 0x219e49d801690cb 0x5a43bc8a3002d 0x541ee4017917e 0x21e648183dc802b)))))) (q (q (q (q (q (w 0xf72005c00b07b9 0x244443c40118022 0x1f4e48887d287bb 0x1ff22ddc1b10b75) (w 0x243c3ff47fd834a 0xdbe480836e8fff 0x20021bfc1b106fd 0x242c40d480191ea)) (q (w 0x2076482881c9037 0x209a410c9191041 0x244c42648279236 0x21564838854909b) (w 0x2192430c8fd10c1 0x23e443348659212 0x21de44d887690cf 0x104200bc8b7002d))) (q (q (w 0x61459444118dc2 0x21fe2f98c0c90f3 0x2f02445c0051429 0x18842ea489b8bd6) (w 0x74245fc7111147 0x23fe1578b73004e 0x2c00880151549 0x3a41bc4903939e)) (q (w 0x3a4552492381e6 0x1b2c3e4493b81e6 0xa5431e832c8f93 0x309c15982af0ba2) (w 0x28924a9c609038a 0x33c18b8bc90f2a 0x1e5627e83a908b2 0x25ae2aa855f0021)))) (q (q (q (w 0x192c4b7c23d0e41 0x12241fc86b712e7 0x25de28a8a210906 0x1c045b9832d0559) (w 0xa5c157497b8d72 0x2adc165497d838a 0x261e1c0848492ff 0x201e13d8623100d)) (q (w 0x262e36386c51321 0x285616d82e1126d 0x2c043a0826306b5 0x15143fa4b298df2) (w 0x194c4a44bc18a96 0x30861c389c6981b 0x315e1a0833912cd 0xa4c62cc1c3055d))) (q (q (w 0x256c2fc896098b7 0x317e2ff88e498bb 0x2642630c5ff12b5 0xc5445d4c638bfe) (w 0x7841be4c65861e 0x25cc38e4c679596 0x1b0c36289c492e7 0x31ae22185aa98d3)) (q (w 0x119c1bc4c6d8abe 0x31c6244848318df 0x31ce36286c91285 0x1e5263ac5ff1285) (w 0x1f223cac4af0dca 0x280450587111776 0x1b2c403862310b6 0x57c60081629777))))) (q (q (q (q (w 0x2002600c1630122 0x219a63bc0f301d2 0x19fa63cc0f301d2 0x181421f86eb10da) (w 0x31f61c0848698f7 0x23b263fc42f016d 0x2940ab4c818ade 0x1a9c38440a58566)) (q (w 0x1b2c5008a0b0b8a 0x117422d8b049907 0x321621d83c6960b 0x11d25accb59078d) (w 0x296c50086d116d6 0x321e37c874096d7 0x2b22644c2950559 0x10e41e44c8b8a66))) (q (q (w 0x1ae43914435886a 0x323e35b84a4991b 0x2a0e2c58a830cfd 0xbfa648c5350b09) (w 0x14bc39e42ff852a 0x184c33d4c938ca2 0x11a458f4c958c22 0x30a58fc6fb0ace)) (q (w 0x49414b846b01f6 0x1fd4427863681f7 0x32665248584992f 0x326e27085331916) (w 0x161264ec4e108e9 0x32862708c9f8a66 0x192a651c4e11921 0x27fc23c4ca587fa)))) (q (q (q (w 0x20ac4148a5b1452 0x15944814ca78b0a 0x32ae37e87209953 0x1c8264fc4e5193d) (w 0x159c4814cad87fa 0x1dc05b4caf8ada 0x16e432985da9963 0xd161a2872e9967)) (q (w 0x32d630886130cf1 0x32de44a879d02bd 0x1c2265cc6ef0f91 0x1bcc3864cbb8c2e) (w 0x1cb2184c309197b 0x11d265fc2470496 0x18d2660c37506e2 0x330e30887b11096))) (q (q (w 0x1d1c5804cc5844a 0x33261ab8c86998f 0x321a665c6150b89 0x97c5844ccd8e8e) (w 0x32ea667c1ad0c36 0x88c3884cbb8c22 0xe3459542238c62 0xc1c65e4cd18c5e)) (q (w 0xf845ae8708997b 0x1042ef4cd38c5e 0x92c122827699ab 0x336641e887099af) (w 0x336e20684130bb5 0x1d0266ac03f19a9 0x337637c83570ade 0x172266fc5b90b85))))))) (q (q (q (q (q (q (w 0x3312670c3e707d6 0x184c3954cc587d6 0x9240b14ce38c2e 0xfac2e14247848e) (w 0x33962dc8cd48493 0x15bc46c4ce78db2 0x2e1e36c8b8699d3 0x332a675c6210e39)) (q (w 0x2d743854ccb8c22 0x33a6674896696bb 0x206a676c02f06f1 0x33be00580150022) (w 0x1cba678c6d904ed 0x6ac6764cf3865e 0x33d607f82d099db 0x172267bc52f094d))) (q (q (w 0xf945954cf98366 0xe8c67b4cfb87c2 0x184430a85c299ef 0x33fe37b872c99fb) (w 0x21c2680c6651601 0x19045384d03908e 0x2d2683c3231a0b 0x1d1c5224d09812e)) (q (w 0x1fd442786329a17 0x343e31086949a1b 0x9a613482710f6d 0x2152138c7471a0d) (w 0x269400a800b0022 0x162457d83c69a23 0x344e36f872e95f7 0x1d0268ac6b50e89)))) (q (q (q (w 0x1be43a38d07156e 0x2bf657e858a9a2f 0x2a2419a86f71a25 0x346622d84749a27) (w 0x1cc6399869f0e61 0x144448147339452 0x1bf43914d1b8a4a 0x347e5e687309a3b)) (q (w 0x1eda690c6fb1205 0x1dec0494d23868e 0xe8c253409382c6 0x12141fb839e8ef7) (w 0x349e0038d258906 0x27d2694c6fd0e3d 0x98c6294c999932 0x341e6838c871602))) (q (q (w 0x87458486410e3d 0x331666285849a57 0x1504696c6ef1625 0x34c6005839e9a5f) (w 0x34ce241848507ee 0x327269ac3591769 0x1b8c3964c9d88b6 0x1cce39988289a6f)) (q (w 0x2bea69cc0ff14b1 0x188c33f4d3b8702 0x34fe26f85849a7b 0x16126a0c41908a1) (w 0x6ac1554d4389ee 0x1ae41574d45835e 0x352627789649a8f 0x352e5b583010ed1))))) (q (q (q (q (w 0x1b4427786231655 0x353e50085c29a9b 0x11e22ddc61d0b75 0x35462c28a5d94ba) (w 0x321c580826307f5 0x3556377872a9aa7 0x288a6abc6651685 0x2ca6acc63f0a3e)) (q (w 0x1cfa6adc2830132 0xab26aec66706b2 0x29244fa4d5f96be 0x358e1ad87449ac3) (w 0x1b2c1c2862f0b85 0xce464087449acb 0xfe41cf4c81865e 0x35a666d85889acf))) (q (q (w 0x35ae41f8ab908e9 0x35b620484050bb5 0x214c1c84d699ad2 0x35c61aa82c89adf) (w 0x16226a5c6cb1a95 0x7541034d738a7e 0x35de0ee82c89aeb 0x6e26bcc5650941)) (q (w 0x19442ee4d7b8456 0x1c3437686a70e8a 0x21ac4348a0b158a 0x2b926bec6d90dd6) (w 0x1baa572c6a30d52 0x20b434f8d7f957e 0xeda6c0c5851626 0x2fc09a4d838846)))) (q (q (q (w 0x361e41888729b0b 0x1e1c0714d898b0a 0x363621e85889b17 0x2cc05a80250115) (w 0x1d6625d8758804b 0x35c1674d8f8316 0x1bbc51a4d9183aa 0x9840514a358ca6)) (q (w 0x155c051c17302e2 0xfec39f4d9387aa 0x188c3778a849b2b 0x12c422c8ac0950b) (w 0x365e3a6871c9583 0x8e45384d998c72 0x2d54149874912fe 0x153425b8adc9b37))) (q (q (w 0x222406b80f7124e 0xdb43ea8a031452 0x24bc36b834104f6 0x1d243a68931126a) (w 0x22740cc88d502f2 0x2a8458483010342 0x20126cec8f5125a 0x249c495854d0dc2)) (q (w 0x35c63b80f705ea 0xd0444481790526 0x2fb456f8925126a 0x22e45508b091b3a) (w 0x24b40cc819d11aa 0x17cc3754bed91ea 0x23d449681f09b3b 0x368614982cc9b3f)))))) (q (q (q (q (q (w 0x366a6d1c52f0925 0x24b46cf874915be 0x15344024d9b91ea 0x24d4171817d0682) (w 0x2c3452188b91256 0x2fdc55982f5124e 0x3bc63b80f711aa 0xa4c5f68d9b01ae)) (q (w 0x2c362bd88f5125a 0x1c725f6c5150911 0x3dc0874d9b8c72 0x369617089309b3f) (w 0x19e2586cb0d123a 0x27944984da790be 0x2baa586cb0d1b53 0x21ac55c86eb110a))) (q (q (w 0x31dc4f84aeb94b6 0x36ae1498bb705ea 0x27c416480f303c9 0x2edc156832d042a) (w 0x279448e829316e6 0x24c4586819d05c2 0x36be51489e69b5b 0x4526d8c02f03a1)) (q (w 0x2474149891d11fe 0x36d61d484989b67 0x2d7c4448db781ae 0x137c27e88b9014a) (w 0x21ac4348d4b1406 0xe1c36d84590dd6 0x12ac2628a43124e 0x24b449585ff1b66)))) (q (q (q (w 0x2474361857b11ea 0x31dc4448b5e9487 0x23d449682f5055a 0x290c6d5891d0526) (w 0x24cc17089e5123a 0x31da521cdad161a 0x24c2586c29317ee 0x12f43754a439486)) (q (w 0x203e1d4880e9b57 0x12942ac8049076d 0x3c45364dad8946 0xaf42ef4a6d898a) (w 0x2b1424984950d5a 0x28342c34db39406 0x2fd65fa82cc941b 0x1aa424b4db998ee))) (q (q (w 0x36f61d484949b77 0x36fe2c288291406 0x20a46e0ca030edd 0x161452384969b87) (w 0x37161d48a60948f 0x16226e3c0f70945 0x22326e4c6eb1b0e 0xc5c4fa86ef1622)) (q (w 0x361c3754dcb89ee 0xc5c3548b129b9b 0x20ac52d86d51792 0x1baa6e7c4ef0b0a) (w 0x10ec6e44dd18c0a 0x19c08a4dc98c0a 0x23540c1889d1ba7 0x37560bc8c7701de))))) (q (q (q (q (w 0x1cc26ebcdc30b11 0x376e1a08dd98ca6 0x37762518421076d 0x291a6efc4410cfd) (w 0x235422c86db0a76 0x3dc0778dd5124e 0x2daa6f0c4bb01ae 0x128c4934de3870e)) (q (w 0x36a26f2c52f0a76 0x44447f8de78526 0x2d8a47fcda5123a 0x24ca6f4c27b0882) (w 0x2acc6f08deb89de 0x24a447f893113ca 0x369448e89251486 0xa4c17a8c7691ff))) (q (q (w 0x369448e8da91bdb 0x34bc49a48ff91fe 0x24cc43e830109de 0xa4c5598b73055a) (w 0x24c44f284bb0d8e 0x23fc087819111aa 0x24a447a892d031a 0x369448e89251486)) (q (w 0xc946f58a4691ff 0x61422c86e90a76 0xa5c46a8927055a 0x200457780e701d6) (w 0x35c0228067123e 0x66c0878115161a 0x290c49488ff113a 0x23fe4928da5123a)))) (q (q (q (w 0x11ac577cddd0949 0x3b40338800961b 0x65c087811501ce 0x19541d385da9003) (w 0xd042a08dd89a5f 0x19f45b0858a9bbb 0x7940028db896c3 0x22242788de1059a)) (q (w 0x22e42788de10526 0x247449889e51252 0x23fc52189251b4a 0x37366e6875891ff) (w 0x12d422b84df148d 0x2e5424284891bc3 0x3dc36b802f124e 0xabc49a80d718ee))) (q (q (w 0x279414988631112 0xc9458488b90316 0x290c49488f5125a 0x369448e88ff1262) (w 0x8e42e68db090c7 0x1ae435f871f090a 0x23fc43182ad0566 0xab211ccda5123a)) (q (w 0x218e6d2891d1bce 0xbc6768db91b51 0x122435f8467055e 0x8e443187190906) (w 0x8e66d2891d11fe 0x37826d8c0f50221 0x14ec24284890db6 0x3dc46a802f124e))))))))) (q (q (q (q (q (q (q (q (w 0x313c06b8dd518ee 0x2dcc498875110fa 0x24b46d48293055e 0x23fc521892911ea) (w 0x36a611c8da5123a 0x375608780450229 0xea43b78c930bb5 0x128407a8d829927)) (q (w 0x23542978de50e7a 0x6146c04de1944e 0x118c51388d51bc2 0x1bb43538c93124e) (w 0x282c5018ac50e1a 0x2b94375886b10d2 0x12fc36186d90be6 0x36a411c89331262))) (q (q (w 0xc04521892911fe 0x1bbc2a08ba69927 0x36a6078810e974f 0x16042c58b9502f2) (w 0x2354400889d087a 0x1c344428831174e 0xc0464989350dde 0x12fc11c89330d86)) (q (w 0x8e652189291262 0xbc6768db913c9 0x122435f8467055e 0x23fc49884df0906) (w 0x218a400cda5123a 0x174a11cc8010472 0x2cec3884801984e 0x23fe5088744913b)))) (q (q (q (w 0x2cee1578b7303a1 0x14ec5d3cc4f11a9 0x1c8a5cac927172a 0x11942434c938c8e) (w 0x1bac34c872e9b4b 0x23fe35c88fe9b73 0x14ec3758d870b01 0x2fac3b74de18db6)) (q (w 0x280c56281d51bcb 0xcbc06b8869059e 0x1b0c60a887f0dd6 0x379e1d485f30db6) (w 0x37ae31e81cb0ba1 0x171a5d2c18b1749 0x37626f7c47b054e 0x1dbc6f8cb331126))) (q (q (w 0x296c5008dee9be7 0x14ec2c44def8da2 0x1b445a64df5830a 0x37de6f78810969b) (w 0x1baa6fcc3a91689 0x1b142ff8dfb90d2 0x37b424b892b1406 0x2c245ca888901ae)) (q (w 0xb844f286db123a 0x24a447a892d1262 0x218c11c84ab1486 0x36243754dfd8916) (w 0x24ac24385ff09be 0xabc63b8ded005e 0x62c4448d898526 0x2c241928b951172))))) (q (q (q (q (w 0x24c417089e5123a 0x1a7422b8459124a 0x24b42458dfd0d46 0x12ac521892911ea) (w 0x3122492c8630472 0xb844f2891d01ee 0x218c49289271262 0x2eda431c8f5125a)) (q (w 0x24b444489f11abe 0x249648e829311ea 0x115c624ca03092d 0x17fc3758d8910d2) (w 0x235449586db030a 0x37b449384c9172a 0x24a406b80f701de 0x247449289310956))) (q (q (w 0x24c436182e113ca 0x290c43189330472 0x1a9c1de85de8473 0x211c414870d0b02) (w 0x20545018a0b0ed2 0x1164366876f1022 0x218e1d486e509de 0x27d2492c0670215)) (q (w 0x98c40949278dc2 0x279623184a49027 0x198a521c6e513f1 0x2e744f84b9583aa) (w 0x1aa46244b9d8526 0x1b842c488791052 0x357e21786909893 0x13c0f24d898c42)))) (q (q (q (w 0x37f60ea82ce9bdb 0x330a593cb270b09 0x104420b4dff8456 0x280c32c83a50823) (w 0x294c2ed4e019452 0x2f1a702c4951c07 0x204c5a34bc78dbe 0x381e55b87430e82)) (q (w 0x2a42704c387155d 0x2b145e24e0b8982 0x10bc33e4bc59406 0x20ec23d4e0d8b5a) (w 0x2c1e1908b069c1f 0x21ea4f7c45913dd 0x4044f24daf9b5e 0x36be3778dae9c23))) (q (q (w 0x384e25c838708ed 0x14c470ac45f148d 0x33643754e1789c6 0x3866035811499b3) (w 0x33b270dc3b70941 0x387615982ad052e 0x62c2c24e1f890e 0x3886256853909e2)) (q (w 0x5d2711c6670e85 0x291a712c74304ca 0x389e06f853b02fe 0x16c2714c4c70905) (w 0x1d2715c74d089e 0x7141594e2d8ef2 0x254616d89509c5f 0x289e23184c3144d)))))) (q (q (q (q (q (w 0x286a718c42f0b59 0xb8449c40818102 0x19942af87429c67 0x38de18a89829c6b) (w 0x38e633285710e85 0x357271dc5230e45 0x10842524d5d8df2 0x1b40854e3d8946)) (q (w 0x1212720c1971c7f 0x1612721c48307ee 0x19442ed4e45830a 0x39263778a749c8f) (w 0x1222725c1c91241 0x1fc41e14e4d8a26 0x128402884a29c9f 0xece1d984a69ca3))) (q (q (w 0x1292729c6390ba1 0x130c54e4e55809e 0x21cc3754e5788c6 0x1adc3904e598fe2) (w 0x397635b8e509cb7 0x30a4a8c9511301 0x397e075829708d6 0x120a730c5e90dd5)) (q (w 0x18e46944e6388ce 0x95612a86909a53 0xece2ac80f50765 0x2b3a326c23f0c99) (w 0x68408a4acf8aa6 0x106c20e87429ccb 0x2d261898b489ccf 0x39a613d843f0cf9)))) (q (q (q (w 0x1c42735c4691ca1 0x39be4428e6d861e 0x2da738ca4b0e61 0x2042739c44d00f6) (w 0x10743464d4f9a9e 0x1d1c6ae4e758d2a 0x341e3a38d069abb 0x1832346c6690d19)) (q (w 0x2b5c23a4e7783d2 0x39ee2618a909cf3 0xb3273ec4690945 0x7141574e7f8536) (w 0xa4c17289211d03 0x26044a882e11272 0x2fd60798bf49243 0x36aa741c19d021d))) (q (q (w 0x15c0884dab8d8e 0x3a1e14982f49d0b 0x2602744ca031bf5 0x1d1c38e4e8b8db2) (w 0x2e1a746c6f90c72 0x35c46d8a5503aa 0x124c24c89890a76 0xdcc5018ac51636)) (q (w 0x12d436d895106ea 0x12d42f48dfb0bd2 0x1aca46dc6db0d8a 0x236c4c04dfb8542) (w 0x1baa46dc92112ea 0x1b645c38e8f9a06 0x7542ff86c506e6 0xb341498e3286e7))))) (q (q (q (q (w 0x3dc25f895106e6 0x25d446d896d12a2 0x14c1db43739242 0x2602748c42111b7) (w 0x664087437386e6 0x25d274ac0ef1d27 0x3a5e4c089210bfe 0xb2a74cc2e11301)) (q (w 0x14542404e9b8d7e 0x14543a48a229d3b 0x280461b85c69d3f 0x2604362837706e2) (w 0x24e4149892112ea 0x1b1461c89511d32 0x3a2c49089751302 0xdde25e898086e3))) (q (q (w 0xabc0e18bf506dd 0xddc4b4848508ce 0x3a6449c82930956 0x3a5c1b8437792a2) (w 0xdc41bb8e4a86e3 0x95a1b8c37312e2 0xabc5b9802f1246 0xa4c1b889791202)) (q (w 0xa4088437192a2 0x26041b88e3286e7 0xdde1498e8086e3 0x1cf2480c19d0215) (w 0x157c68049218ab6 0x11b409580c292eb 0x11b61ab82d08257 0x1d2c1e584431aad)))) (q (q (q (w 0x2c00a881c9873 0xbfa680c9950022 0xa5415542ff86a2 0x5fc59e4d57838a) (w 0xf0a59ec4f11672 0x7ae33183a903d6 0x176c2ef824f0351 0x188c66c85c29c67)) (q (w 0x17c46974cd98d8a 0x6340c288989a5f 0x8745928d1c9c97 0x32406887649a3b) (w 0x3a2e27787689d03 0x2b3a74bc4670ecd 0x4ca567c50908d2 0x2adc5c14e9985f2))) (q (q (w 0x3a8e177821c9d43 0x3a96390871d047a 0x5c26bcc4691af1 0xc5c5734ea79d32) (w 0x60c2c44ae78dde 0x13240874ea9887a 0x3dc26284a69d57 0x99421583fa9d5b)) (q (w 0xcec29c8adc9d5f 0x1f545148c2e9d63 0x226e22c889a9d67 0xea43318a530929) (w 0x13dc18a8b129d6b 0x3cc07487fc9d6f 0x8c410047fd98b6 0x2f8e5f185de9d73))))))) (q (q (q (q (q (q (w 0x3aee21d8dc30b01 0x2b8a75ec0f70949 0xab4180848709be 0x2a360808a8c9d7f) (w 0x3ab2479c2e511e5 0xe1c2e34ec18ab6 0x78407982cc9d87 0x340e68185dc9d8b)) (q (w 0x69458c81bd04ad 0x1baa0d2c7fd121a 0x69447942579a06 0x14bc60841a5922a) (w 0x2d23fec6db0e8a 0x43a479c44f0342 0x145473d458f8b1e 0x69416d88fa921b))) (q (q (w 0x1afc15741a5922a 0x340e0e28c3b11f7 0x1772763c3e9077d 0x1adc2544d1f9a3e) (w 0x14e43954ec98e8a 0x21ac6d54ecb8dde 0x3b361c385ff1a96 0x42a767c43d0b15)) (q (w 0x23da768c0f300ca 0x69648a81a505c2 0x192a47bc2990591 0x121a48ac3ff047e) (w 0x9fc1194ed38d6e 0x145472d8c3a9dab 0x106c2da4e5b898e 0x14161f185049daf)))) (q (q (q (w 0x1a5276cc6410e49 0x193276dc63f0892 0x1d2c636464d87fe 0x2e1e2f48b8698db) (w 0x339a678c5e919e1 0x143450c4ce78bd2 0x32ce2f38cb29433 0x25ea403c5fb100d)) (q (w 0x1b2c111497b8df2 0x2c360068b0c8447 0x2b9a1ebc3d71871 0x12bc44d4ae78d9e) (w 0x1da636687689137 0x2caa61cc611192d 0x1b346684b2b8da2 0x33463688cfa992f))) (q (q (w 0x2baa560c6db1581 0x1a745724aeb8d86 0x27be25789ee95cb 0x33625e2c6e51789) (w 0x1b543ca4cd98bf2 0x2d763658b5c8f2b 0x3722669c6cb19a5 0x1b9c6d94cfb897e)) (q (w 0x37262a48e009b67 0x31226c0c6c31b01 0x12cc4314c498a72 0x38063718eb090c7) (w 0x379a758c4bd1d99 0x1b0c6be4de7896e 0x15d41ea85789afb 0x15e617282388aeb))))) (q (q (q (q (w 0x349a659c6df1965 0x1b847654d2788ce 0x226e368889a9d97 0x334264bc4f9192d) (w 0x1b1c5604cd187c6 0x334e1f18cd29583 0x372a6f9c5391be5 0x10cc6e44dcb8d9e)) (q (w 0x347e36f8d1e9b93 0x3b3627084ed0791 0x148c19287ed1531 0x3b766fd847a8fdb) (w 0x1c9448ac91502ad 0x8b41758be89dbf 0x224c38489270e56 0x20445998a0b0fee))) (q (q (w 0x254406d80bd13f2 0x116436686e3056a 0xbac6914ee1834a 0x32ec3848927045a) (w 0x20445998a0b1126 0x1d846208d23834a 0x1b8c15a895101c2 0x4e40904ee3834a)) (q (w 0x18cc32c87f509a6 0xbac1a3875b1096 0x1c24493872b045a 0x282c449878f1976) (w 0x20445998af31a46 0x25447708ee313f2 0x116436686e3056a 0xe241c384af17f2)))) (q (q (q (w 0x3102090c1a50706 0xbae37181399406 0x200c386812108f1 0x12bc36682eb10f6) (w 0x4e4401412188b2 0x1b8c090847505d7 0x48622c84af0d9a 0x22721a3c7491601)) (q (w 0x176a269c43b0c46 0x348e2dc89278752 0x124c1df845718f9 0x21cc3f888691406) (w 0x33be4df8cee98fb 0x1c92770c6f90d81 0x6a2771c6410646 0x313c4774ee5806e))) (q (q (w 0x3b9e4a6896513c6 0x3ba603281e10409 0x361e3758d870b15 0x3bae3d988250aa1) (w 0x36d2776c98913aa 0x18942e14eef8dca 0x3bc6356869d070a 0x4ca779c4690951)) (q (w 0x4ce0ba81770322 0x296c27c8b5308e9 0x1e0406941779416 0x43a5a9c1a50eae) (w 0x14ec4d64ef581d6 0x14e44784ef78a82 0x33ea77bcef711c2 0x1b744b34ef98a76)))))) (q (q (q (q (q (w 0x17fc4e04efb8dae 0xed402a4efd8c0a 0x1b6c36e895680ab 0x6260c488b09dff) (w 0x3bfc4b186e91351 0x15341a48adc9dff 0x2c5c3e44add81be 0x304625a8c10962f)) (q (w 0x171c2e1822b0c69 0x21da780c6ad0d3a 0x22b4008800b002a 0x3b5e76b85ae9e07) (w 0x3c1606d80e116a5 0x3c1e224851b0b61 0x3c26122824f0cf9 0x19e433e82251871))) (q (q (w 0x292e5258bc69873 0x3a8a785c3130e19 0x5440a982610476 0x349a751c17314fe) (w 0x1242534f0d92fa 0x189c5444f0f808a 0x6942e385c507d2 0x1bd42a1872a9e23)) (q (w 0x150c2a48a889e27 0x1d246644f15834a 0x16241f185849e2f 0x4660d281189e33) (w 0x30a25e5c1a51795 0x6945f44c29834a 0x1d5e0d2875697d3 0x2c12001c1a50005)))) (q (q (q (w 0x6943b24b05834a 0x1d760d2875c8ecb 0x1eda3b0c1a50ec1 0x69460047b7834a) (w 0x1ee60d287b89803 0x1d6a3dac1a50f69 0x694105475b834a 0x344e0d28d128417)) (q (w 0x9a2544c1a51511 0x6947404269834a 0x3a0626a8572834b 0x26a2352c6a516f5) (w 0x26a25bdc48308c6 0x137c5bd8f1b8986 0x177c3048d749e3b 0xe1c1dd83bd1386))) (q (q (w 0x2764458847b00da 0x9cc3b78f1d1332 0x3c6433b84091512 0x1a6430985850b12) (w 0x92c13383710d4e 0x1940f08206877b 0x15dc28684829aeb 0x3dc25284a30842)) (q (w 0x15ec25989a908c6 0x108625c89990956 0x56439389df12c6 0x3c762a0834113ea) (w 0x20c43eb836d077a 0x1f0c5018ac51572 0x27fc0c287c10f8e 0x1cbc37b8c8b0e62))))) (q (q (q (q (w 0x170a1dec3410a82 0x161a3e0ca89070a 0xe1421b85c307d6 0x197432f81b51512) (w 0x29dc4ec86091386 0x1f5c3ee8a011062 0x1f0e2f2861306da 0x1f1e2a08f1d1d51)) (q (w 0x5144cc8e571199 0xfac1f789a908fa 0x280450185c30ede 0x20ac414879714b6) (w 0x2fa41c287c7106a 0x276413e86091386 0x1a6464589ff030a 0x27d44ef83710d4e))) (q (q (w 0x184c10587bb0bca 0x1cbc37b87310496 0x8846ee83410a82 0x1a9c64587310f86) (w 0xef415483710dee 0xb4c17082df0472 0x1504352872f0d32 0x30a1f5c341030a)) (q (w 0x11ac165835d05f2 0x20a4501876f1352 0x2a94458829b0f8e 0x1ac03681dd1276) (w 0x1c9c13382090406 0x15041a089ff02b2 0x2a2223ec9631dd2 0x161c05583ed0452)))) (q (q (q (w 0x68a055c057087a 0x3dc4cc81131cae 0x3aa44d484ab0972 0x29c2bd81590ede) (w 0x150432e865f0156 0x822055c3710c26 0x2764458806d0516 0x1df441886530156)) (q (w 0x1f543ed87dd1406 0x258c1f5847d06da 0xef415481b313be 0xb8416982df0472) (w 0x1cc435289ff030a 0x1bdc34c8c8b13ea 0x2ae1a085410e5e 0x12cc26f8b7b1331))) (q (q (w 0x3aa42c384ab0972 0xef603688b1087a 0x57c0b0803b0ec9 0x316065813b018a) (w 0x48c0af803b02c1 0x31428280c9034a 0xf243d88791103e 0x16142c48f190812)) (q (w 0x20c43ea87990c26 0x12cc4d440cb8fba 0x32c255811101ee 0x32e3ee8831077a) (w 0x58209dc4b91331 0x1e3c3b08123011a 0x20d43db879d011b 0x66c4588ea904e6)))))))) (q (q (q (q (q (q (q (w 0x6144d480f70216 0x9cc45843eb919a 0x42c3ae819b0f6a 0xfac24b80d701ba) (w 0x2343db43ed919a 0x20d4458879d04e6 0x3441f683bd00da 0x2360c280cf0192)) (q (w 0x58401d876f01c9 0x1edc08b876302be 0xa6c23382730186 0x24ec458879d0172) (w 0x1940368835154a 0x184c0c283bd00d6 0x26a201dc24b12c6 0x39606b80f7092e))) (q (q (w 0x394088876f1e35 0x108404689990076 0x258c065836d0496 0x2bcc17082d313be) (w 0x27fc0c281590e4e 0x322c4fa87310c26 0x1cbc1b880ab0dee 0x57a01dc3410a82)) (q (w 0x69409183eb01ba 0x31428280c901a2 0x1f441e4881f0f1a 0x162478c84090f62) (w 0x258c78e83bd0b0a 0xdb412582e105a6 0xec3ec879b105a 0x1cc4309818506e2)))) (q (q (q (w 0x1cbc37b8c8b13ea 0xee05583410a82 0xec046c2df0471 0x2ae3b087b68077) (w 0x3163b087ab0351 0x312065c0bb19aa 0x57c0b180bd007a 0x57a01ec5d90196)) (q (w 0xea05ec0bb017a 0xa3c154403b8dbe 0x32e2318aee818b 0x26644d480e581ee) (w 0x12ac4b184b90966 0x99c4b18d75077b 0x22c21580b087d7 0xf2c31c8d1d0d1e))) (q (q (w 0x1bbc687870a87db 0x1c9c4ef87510d9e 0xfb61f681d28843 0x16e42e383bb0bbd) (w 0x223450086d30bd6 0x1a3a23ec88f108a 0x18e41f685d9846e 0x11f44e181c1038e)) (q (w 0x7540ee86df0842 0x8241038abd0366 0x10ec45889d900da 0x162426f842f1d52) (w 0x1c9c14e83eb0b0a 0x223450585410af6 0xdb413388931062 0xb4c4b189cf011a))))) (q (q (q (q (w 0xec44a81f305c2 0x27621f5c1850682 0x82a1f6c6090876 0x176c3dd803d018a) (w 0x8941c583bb04fa 0x11f466b85c50b8e 0x10ec21e86df0b72 0x22543b8879d0a82)) (q (w 0x223c422888d1402 0x270c36985e5139a 0x47c176403d87da 0x1fec10586350de6) (w 0x1eec3de875d0b86 0x177c13e83ad0776 0x1b7c2dc81d519ae 0x10dc458806d0402))) (q (q (w 0x8840db843b087a 0x1b4c01e81b3053e 0x223450083ed1386 0x2734133888f108a) (w 0x172c0e9403d8bca 0xb3c1008bcf0902 0x3cc0f0899918ce 0x34007800500ca)) (q (w 0x12ac4b183bd0972 0xf42c4858709be 0xb7c046837107d6 0xdb413382e105a6) (w 0x225444981f31062 0x564393829d0076 0xee0c285410682 0x1bf416681dd0439)))) (q (q (q (w 0x179c68f403d8d72 0x44a062c5b90ca6 0x6a208fc19b00da 0x22c214fc7b50f52) (w 0x19f208fc8cd023e 0x12b465343bd8876 0x19408943eb8a72 0x108670c893b154a)) (q (w 0x219223ec5b91c11 0x26cc00a800b0022 0x1a963b283c88b97 0x1b4e21883a5077d) (w 0x2c6a3b1c18b1a85 0x1a746bf477d896a 0x3f4251478d905a 0x12dc249478f88d6))) (q (q (w 0x1e6e35c871c8f33 0x55a3ddc6cb1779 0x4323dec23f047a 0x2eb23e1c0f51e1e) (w 0x207c28047c781ee 0xedc25345018f62 0x15241d287988ff7 0xc3c2481f8dae)) (q (w 0x83410a83288f0b 0x2c6e05d8b5295df 0x2dee29b85310ff1 0xb3c4bf81dd1669) (w 0x2eb655b8744966b 0x2ef625b84bd1319 0x3912687c3830d49 0x1afc2424d1f89de)))))) (q (q (q (q (q (w 0x350e6ea82ad1c3a 0x4826bac0f70599 0x1f4a090c6ef0a72 0x361a6bfc0e901e6) (w 0x1bbc5094e098882 0x2a163298a849427 0x1cb44fa854717d1 0x1dee3bd85e09e3b)) (q (w 0xb2a78fc62b1511 0xefa6f6c2c91bda 0x118c3604f218752 0x3c8e149861d0c3e) (w 0x3c9630c861f0e39 0x2a563e98d7f1529 0x26fa793c1c90471 0x13c5f94f29870e))) (q (q (w 0x3cae075811097e7 0x1b02796c2db12bd 0x3cbe30e861f08ae 0x23a2798c0f70225) (w 0x14bc29d874506ae 0x273a799c61b0c3e 0xa4c59d4f358af2 0x3ce616d89ce9e6f)) (q (w 0x174279dc2e1128d 0x86c10b89bf14e6 0x128a79ec61d0c32 0x1b1479e4f3f9596) (w 0x3d0617086eb128e 0x1d127a1c0ef059d 0x3d1630d861f0ab6 0x3cbc7a3c0d71ddd)))) (q (q (q (w 0x3d264d28293059a 0x3cb27a5c0210371 0x1bac4348a031e92 0x251c79e86c50bd2) (w 0x17127a4c6d905c2 0x35d2113c227045a 0x251c7a48f2d0526 0x19bc4ca4f4985c2)) (q (w 0xf44035839f097a 0x1f4a1e8c4b7134a 0x36c62558f2b1b62 0x70c6d884b71349) (w 0x3cf42de83d1040a 0x24821e8cf3b1e92 0x1ee2490c61b0c3e 0x3b346d8c3030616))) (q (q (w 0x2a162f38a849e57 0x8121e8c3d1139d 0x3cd27a4c06b0386 0xea46f243d187a2) (w 0xec40708c0e9bcb 0x3d36076810a981f 0x3d3e37884e70e11 0x3d464af8b19128d)) (q (w 0x3d4e0fe82db05c2 0x1b1c4a38f231329 0x3d4c2bc4f558d92 0x39521e8c9cf07a2) (w 0x2b146f24e5580a6 0x3cf479d4f539406 0x17d62fa85e9125a 0x24b626283a91349))))) (q (q (q (q (w 0x3d4279ec6571511 0x15e416d82e103ea 0x12b42c241f587a2 0x7d44e743d189de) (w 0x3d46377870a83eb 0x20a43538ac5124d 0x10ec2f885891496 0x292e29c86530dbe)) (q (w 0x8227abca031ddd 0x1d843d54f598366 0x1dbc35689269eb7 0x3b2c4478af3108a) (w 0x16027aec6df0a72 0x1b408a4f5f8a72 0x292e2598a4a9ec3 0x12227b1c32f1e85))) (q (q (w 0x18945444af195e2 0x3bc6fe4f658c4e 0x3d9e2c6871c9bfb 0x1c24533ca671699) (w 0x1b7c57b8bc69ed3 0x1ab442289269ed7 0x1b7c5e38f6b111e 0xeda7b6c3a90ca6)) (q (w 0xe1c23d4f6f809a 0x3dce2778eb09ee3 0x170a6f3c5391bcd 0x1caa6bdc5c71af6) (w 0x34627bac53d0cba 0x3dde1c38d1989ce 0x2e623adc75b1095 0x3e6233829b01f2)))) (q (q (q (w 0x10dc1c282490b15 0x33fe19a8cfe9ef3 0x19fa7bdc6590cf9 0x11843ae4f7d84f2) (w 0x1bc426587089eff 0x3c9628a8f249f03 0x2f1a490c7491241 0xe1c66c4f838dde)) (q (w 0x1d2439e4cd98b72 0xbb27c2c61b0c3e 0xe141df428f851e 0x14e479989d69f0f) (w 0x3e26276858a9e67 0x19e27c5c26d1511 0x282c314870907c6 0x3e36438885f10d6))) (q (q (w 0x3e3e19f83350f6d 0x26fa7c8cbfb13cd 0x273c0ea8b8706ee 0x3e5622c81769f27) (w 0x1b0c22c84b102ed 0x75461e89e682ef 0x24b449385e10d4e 0x30f64e786d70ca6)) (q (w 0x311a7cbc0290911 0x186430d861f0e9a 0x1eb40d44c4783ea 0xf243318ce7049e) (w 0x1bbc0bb8a730e5a 0xcbc62389d3055e 0x1e644e582cf0a86 0xea461e8eef1f26))))))) (q (q (q (q (q (q (w 0x280c5628a29103e 0x304c22c886b10d2 0x12ac26389951b56 0x25e4307821b042e) (w 0x257c14989cf0dae 0x6641ae89f082ef 0x85c62d8d7f021e 0xd7454a47998436)) (q (w 0x4440cc806500d6 0x207e10d8217021e 0x2a561498c591afd 0x257c39381770f31) (w 0x2694262881e82ef 0xb6c4af8a9502ee 0x3c9c0e48727139e 0x1e660ea85e082ef))) (q (q (w 0x26cc4e781771e75 0x1d247b3834682ef 0x207e30c861b0c3e 0x272c217874b0d21) (w 0x26fc1c38807078e 0x1ac45687d312fa 0x186c02b806500da 0x1cf2609c1f50c32)) (q (w 0x186c30f85a90b2a 0x3e141ed858e987b 0x187c30c871d0526 0x2e821edc7491e4a) (w 0x1fc442f84991826 0x21a443988711406 0x26544e986c70dd6 0x131c61e892d103e)))) (q (q (q (w 0x3cbc4e786db0956 0x7dc159458f8526 0x6741ed8111065a 0x86c108810f059a) (w 0x257c2c78a950526 0x26cc4e78f2705b6 0x3cec245817713ae 0x6745db4211939e)) (q (w 0x131414980f7021e 0x257c4a38f451242 0x8444d282db05c2 0x26cc4e7817713ae) (w 0x5dc2f989ce82ef 0x8466508cc282ef 0x2f1c1edc6a70bb9 0x3d0c0ea858f8ca6))) (q (q (w 0x5dc29c89cf0db6 0x376240fca29158a 0x5dc29c881f065e 0x7546f2481f9452) (w 0x273c36d81771e86 0x1dba490cac51406 0x14e4490832f13fe 0x21a45148a0302ee)) (q (w 0x257c40f88689243 0x1b6c36482d70dd6 0x273c0bb89d7096a 0x1b1453982ae903f) (w 0xa4c2bc89210dd6 0x12d436d821b042e 0x251c0bb89d7139e 0x207e4e78f2d103e))))) (q (q (q (q (w 0x1b147a08609137d 0x1b6c2bc89210dd6 0x5dc4eb89cf096a 0x273c796881f1396) (w 0x15e454a89f0903f 0x273c10d821706ba 0x3cb44e78f3b103e 0x262c6e6435d939e)) (q (w 0x119c4be88c9132a 0x35fc3608c671566 0x1874488861f18b6 0x3ccc4e784b50db6) (w 0x21a230ec29302ee 0x274c36186eb1b82 0x3cbc47481850c3a 0x12d436d8293189e))) (q (q (w 0x5dc1ae8f33139e 0xd764e78f3b1e6a 0x257a30ec06b0215 0x303a1aec35d1e72) (w 0x3ec3e9481f83b2 0x2324456804700ce 0x62c0c6810b11d2 0x24460bb8179030a)) (q (w 0x2324490cab313a5 0x20c42c2875909de 0x244436c86eb10e6 0xa4c4ca82cd0976) (w 0x273c7aa81771e46 0x3cec1ae89a501ee 0x24464e78f2d139e 0x10f44be8f29078d)))) (q (q (q (w 0x1b403288ad0fa6 0x273c25d805700d6 0x6cc10047d382ee 0x1b64375492d83aa) (w 0xb6c4af8f55128f 0x12fc4e7835d134a 0x16024afc177139e 0xe1c52b49b38876)) (q (w 0x186c30f874493a7 0xd6a30fc9110a5e 0x162c30f84ef1242 0x22b42a0843d13ae) (w 0x5e40c8819b11d2 0x1fc441887d30216 0x86c10b895f10e6 0x273c25d8f351222))) (q (q (w 0x187c4eb47d382ee 0x85c474835b0a82 0x85e48881770436 0x86e4e787d31e75) (w 0x1ec46a5884b1e01 0x26fc29a8387169a 0x1a3c720860911d2 0x10ec21e89cb115a)) (q (w 0x162c2178407086e 0x21cc52d8a011062 0x183c30d895f10d6 0x24440fa89790c32) (w 0x62c4e784bb1e6a 0x5dc10d88c909e2 0x128a0bbc9cf1e76 0x5dc4ca84630986)))))) (q (q (q (q (q (w 0x2444297835d134a 0x3c407b821682ef 0x5de1ae89a502ee 0x273c0bb85e50be9) (w 0x104c203867c82ef 0x85e2b18f1683eb 0x126210dc749190d 0x1d34569435d8762)) (q (w 0xe3412484748beb 0x1f4441185028493 0x1d947bb83c88a07 0x1866318870a8c1f) (w 0x186e39186ed0e55 0x272230fc6f30e15 0x9ec33f47d38cf2 0x250410b894e9047))) (q (q (w 0x212e49b88d7129a 0x15243778f950791 0xc4c30c48ad8a86 0x232662788e28c33) (w 0xa4c16681ad10f9 0xc8405248e982ee 0x23264648958814b 0x187a488c6f91b35)) (q (w 0xe94352461f860e 0x2acc4b349218712 0x313c475495f91a2 0x2acc45a497992c2) (w 0x163c61f8dd8932b 0x1bb467982ca934b 0x13a427d86a4937f 0x1d2456946a5819a)))) (q (q (q (w 0x272e37c8959117a 0x273e0cc81a11131 0x19e24ebc359182d 0xf2252bc405081e) (w 0x1bdc1a24a958706 0x103c37a83c8868b 0x1cc2569c7310e5e 0x139c3fc4ba18cb6)) (q (w 0xcf43da4c0f89f2 0x2a5423a47b58666 0x304e74689c8952b 0x250c4a68e8d1291) (w 0xeac4904c17929e 0x3740d249218706 0xe0c49083c90932 0x152c2a280c908b2))) (q (q (w 0x311e0cc88b4987b 0xb22650c0dd0931 0x1262679c1af035a 0x3cc4324d7f81b6) (w 0x272468b89d49b83 0x25043a689489b9b 0xeac65085509bcb 0x20822a8c7b3104a)) (q (w 0x21f4074882581e6 0x2c6417a8b730356 0x27144b289e30526 0x2572650c177129a) (w 0x37360bb890f1b9a 0x1a92780c6b50b9d 0x1bb439e46a5818e 0x8760bb821c9e2f))))) (q (q (q (q (w 0x2cb2445c1771115 0x5dc5924b2d82ee 0x2d7e0bb8b5e964b 0x2a8a5a1c1771685) (w 0x5dc55b4aa382ee 0x2c260bb8b08956f 0x7c2629c17718a5 0x5dc56f41f182ee)) (q (w 0x21f60bb887c95bf 0x2a4bfc17712fd 0x5dc008400b82ee 0x560bb80148023) (w 0x345a4b5c17712d5 0x5dc6834d1782ee 0x34ae0bb8d2a9a0f 0x34c2699c1771a65))) (q (q (w 0x5dc7034d3182ee 0x3a960bb8ea49c0f 0x3472750c1771d41 0x5dc7514d1d82ee) (w 0x2eb60bb8bac9d47 0xf259ac1771669 0xf842c5403d82ee 0x2d4c3b2818b0792)) (q (w 0x15e20bbc02306e2 0x32ec4e843e183d2 0x37060748dc09977 0x3c8e1b880bb0f09) (w 0x34a792c0e71041 0xf243c18eef0176 0x26ea794c02306e2 0x219a796c9411192)))) (q (q (q (w 0x313c4684f2f8016 0x2a22799c8bd116a 0x32f42588f0b1f2a 0x2c6a79ac6c71416) (w 0x1c4258dc37101ba 0x2eb25b4cc8316d2 0x2c644ac4c839026 0x64446c4f399282)) (q (w 0x1ef43254f3b9566 0x55c685872307fe 0x2c00a88609e83 0x2eb44098b089e8b) (w 0xa4c37c8b73055a 0x204e4ac89091376 0x1d24527886f1c0d 0x54410486f8526))) (q (q (w 0xc9437c8f40949f 0x31c1d8875c9e83 0x11e43fc8499019a 0x21a452d8c971406) (w 0x1b6c363845910d6 0x282c5b44c978962 0x2da631186eb10d6 0x3bba7aaca5b1699)) (q (w 0x10ec6c34a419482 0x20027bbc6c71ecf 0x3cba400c1c50c12 0x17427c2c0150022) (w 0x3e4e30481c10c7a 0x18240e0863d0bad 0x309c18088be9f33 0x2cd245fc1c50566)))))))))) (q (q (q (q (q (w 0x1d027cdc0ef06ae 0x3bc1ab8a590d72 0x133c66d8eea9f3b 0x1ac1044f9f8d4e) (w 0x23fc0ba4fa1873a 0x3bc1ab8a591c82 0xd6471148ff9da2 0x8027d1cb091c47)) (q (w 0x8727d2c259199e 0x2b7c5504fa786b2 0x3eae14a8b289f53 0xff43258d5d18a5) (w 0x29c43908fab037a 0x1be471782ad0566 0x3a9c0ba4d5d9f52 0x1d12050c0ed0142))) (q (q (w 0x2a2e35c82951516 0x2004753c2db16a1 0x38ca7d6c3810472 0x1dc0184faf99aa) (w 0x35f27d9c1c31f63 0x64452a8c6503aa 0x235c47f80ef06ae 0x3ed61708d7d929a)) (q (w 0xf847d68f7712c1 0x1bac4358a5b08ea 0x12c436384590db6 0x1b47d988609f5b) (w 0x3ccc45080e701da 0x5e40c5818d1d56 0x122c23888d91f5a 0x296c23a83810af6)))) (q (q (q (w 0x116436d86eb10d6 0x1d927d6c4b10d8e 0xb6c7d64fb3818e 0x256a7d6c5790a76) (w 0x239245fc965117e 0x3eb46278377169a 0x296c29d84590af2 0x12c436386eb10d6)) (q (w 0x3ed450a8fad8db6 0x14bc1f08fad0472 0x259a7d6c4b10a76 0x3ede7d68fb585b6) (w 0x31c64b8ce702ed 0x271c755819111a2 0x24d477b837701de 0x11c414e8ee71f5a))) (q (q (w 0x14ec2bd83e10916 0x20c44348ac51582 0x330422c847510e6 0x1b6c375886b14b6) (w 0x14dc29884b10d8e 0x253a0bbcfb7056a 0x5dc7d68c9785c2 0x247c1c388be82ef)) (q (w 0x11d41c08a0b07c2 0x1b6c375886b14b6 0xb6c25886c708b2 0x339e16d8964917f) (w 0x293e0058011149d 0x2d3245fc8bf1429 0x1bac4358a5b08b2 0x3eb636d84b10d8e))))) (q (q (q (q (w 0x15443ae80c71e51 0x23942a58fb78ff2 0xddc7d689c7189e 0x21a450181770af2) (w 0x296c23a80231982 0x116436d86eb10d6 0xa7456084b10d8e 0x2c8c3884fb9917e)) (q (w 0x11d45058fb907d2 0x1b6c375886b14b6 0xa4c25886c708b2 0x2c8c3864fb9917e) (w 0x22fc1498fb9099e 0x1b6c375886b1416 0x3eda267c4b10d8e 0x8c25886db08b2))) (q (q (w 0x3ede2a585450706 0x3304297894f1afa 0x116452d8475099e 0x1bac43588691406) (w 0x2b0436d84b10d8e 0xb8445f857902ee 0x20845af89f2899f 0x315473c4cc183ba)) (q (w 0x1b6c36384590b7a 0x27126bec4cf0962 0x24cc45f8d7d06ee 0x23ba6bec3e1099e) (w 0x233c0ce88ff187a 0x280c23c8475019e 0x2534435886914b6 0x278c4dc8d7d0dd6)))) (w 0x22fc2678933130a 0x1b6c363845902ee 0x5de29783e10962 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1769950938648330244),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(18,515044718053547161499015979150),(22,108313439240333),(29,572010483016966175),(30,76473819180403598646591638),(37,113260906135695),(42,64685132155621040228204679),(64,544759511306622051278887469189),(70,1376309),(73,556749474090244277097970156648469169831942),(80,549711271537550549223010877575),(81,549707643026093256057979797638),(82,68916889100672946746425501),(85,262463237744553761983627837444),(94,86441664369572614550757395),(98,4685981957011764920358),(101,972895731307430022),(114,972895731307700358),(124,959367336615452819),(125,968373436358566035),(140,389300641935207681905832873525591345864708),(143,7969754630650977288208),(144,38388006895682650913808439),(149,986386185466331283),(153,549711270910478344306795102350),(156,15237542081323072151634),(157,116556286402649),(187,5111479217584038084176735086764117),(196,648584323548848157),(210,15089819494550180372486),(211,10773348923201055662084),(212,10846928735012546469894),(220,10773132750418941878276),(221,1143997327339405366),(228,1843241),(232,1026915284316102788),(233,1026919682631049348),(237,11953940565911115702276),(241,1490985),(242,95668787273862),(243,100067236438150),(245,7261914758208867169881298185822245),(248,1144014922814079126),(249,3547457),(250,13577312602189103489072),(261,1769972931565568044),(264,32154452287398636290799854303080767508897197293600),(267,1148557008301383839),(269,1148557008301703358),(270,102266259734690),(273,14020088501504192159789),(275,107598678058756990325727277),(279,1153060604975915181),(281,62870636662092569238446216),(283,139654017433774),(284,1376296),(291,86441664311034065799340054),(292,59157542118927522824365464420080042061),(298,77380144857966262831538351),(299,299617157098880736327050657830),(308,1819512527466668073),(312,1148557009375109293),(315,13208400242012188352550),(327,126035017979635242799374362),(335,262460819745340580137078677510),(362,12215287849),(369,17046626391),(373,12581210934708896718930),(374,126035017979635242799349786),(378,125906229543045),(381,124258908332187),(382,10737606665),(383,77078245219249011094184093),(388,14020088509750529450013),(405,1135011022027194523),(418,14093884494344268242975),(419,1148557009174143198),(430,103367511405016791359078407),(432,4686035998007800537158),(439,80273342496835),(440,67),(441,118760477474949),(443,125906363785385),(444,887298196832829572),(445,896305396087570564),(446,950348591616016516),(447,124804368744580),(456,13503584177088541343790),(461,125358554316997),(462,116561924366468),(463,125358017388676),(464,125358554259588),(473,1013428677844263047),(474,14362984647),(475,13826056326),(476,14362927238),(478,13577312605488242499632),(484,15053020595190753755202),(486,923326993851793540),(488,106390084249006641502658592),(489,932334193106534532),(491,77078319244940828349309135),(492,986377388634980484),(493,13208422764408774393894),(494,119860593524899),(496,991273),(501,2576153251072722070489298540691476),(502,8597214155580105302097),(509,131957436039342),(520,562209947727087625842204203496954823041094),(523,124825649582289029129879566),(528,7969817691493806260344),(538,123314603042287727034376258),(566,9408663734191356371094),(567,13208400242012188205126),(571,12544200349672429617172),(574,287233524912156870526424612884),(575,2352999702199755993894608833871892),(586,12617996333166656798742),(589,9408812373322977894598),(617,2535588436701454094533093818335264),(640,2150173130585465956269840052797468),(641,2515281263158786803703400460992540),(642,105181121517887267174752284),(680,255926293344472667839163127412269544561154517931409415),(698,1144037465621446814),(700,1376377),(711,945894393560890520941710000166),(716,1950092727538810912),(733,1868003),(741,1008926177124515936),(748,628946386445513113324024627374),(762,9335178533710127866013),(766,1724912746170286112),(775,31058303747765227746775518968219488925451905187844),(780,14020088513050675290157),(781,7748506937589557275769059312255070),(782,92919471194245),(783,1711436585663037499),(793,13429734148748914294828),(794,13429788193594314162220),(795,13429788191944442740780),(805,1080994217999302828),(806,138554573168781),(807,1135037413527748780),(817,196819360079910),(822,139654017376430),(823,14430150852),(838,77380144848956864486310063),(850,262471398990104467994314973190),(857,126035018231867610875183154),(873,99135754568064472118321220),(920,1720444884026638398),(921,1589840494832894014),(922,945894393560854487196217425982),(939,1751936540138848260),(940,106389936675054051691593757),(941,1643872141999194156),(942,1787965337157812228),(943,93394131665628081068408852),(944,1823994134176776196),(945,12987070831177568550941),(946,1842008532686258180),(947,945855437886111891),(948,126035128795223068785541180),(949,127243722573444371188432916),(950,12101532535099063042056),(951,1540284405183602770),(952,3547445),(953,14020097521899197530204),(957,7261652348774667755361664387317798),(958,103367843595034403728408646),(959,3547409),(961,3350805),(962,19949268407121976427069444),(964,11806488197315359408159),(965,3350807),(966,13023946316472021352531),(967,999917878961954963),(968,3350811),(969,3416349),(970,37782141979261094703915037),(971,3547421),(972,13208620922792378695750),(973,1153060608667254963),(974,3547423),(975,3350817),(978,3350821),(980,3252519),(982,3350823),(983,1153061709118161007),(984,14352044320389790793794),(985,14499618272979467206722),(986,1783483730783207455),(987,1819512527466643500),(988,1842030525603495980),(989,309517654545131346151762182204),(990,1067474069577007261),(992,32519705020853701596584455240803633361169395597356),(993,999917878961766535),(994,67102393593621030745907350),(995,999917878962200759),(996,14020088513050473963580),(997,2109588502523850108951231763628054),(998,3547447),(999,3252537),(1000,14794766178158820032578),(1001,111230030337156604477898832),(1007,8191178623676855869590),(1008,3219805),(1010,3219781),(1011,3252549),(1014,1153060607123431581),(1015,3481929),(1016,3514697),(1018,14942340130748496445506),(1019,126035018123768025208995866),(1020,14610298737421724516418),(1021,8191327264457878585478),(1022,347129557461909450811982505345323557863446),(1023,80273342496875),(1024,1085493417432490153),(1026,19608161693956502602497815978887585814),(1027,1657393389933207569),(1029,1026919676791791668),(1031,38387564133289733841362952),(1033,76472823231868948714356790),(1035,3449189),(1037,1026900988382969956),(1038,954843394345042004),(1039,886468435639809351763261579271),(1040,1134987379439861884),(1041,13577312604388730732561),(1042,9297983254904349687932),(1043,1143994578694602878),(1048,3514721),(1049,13208945181965146439718),(1052,56497382744171945496208457852261122116),(1053,103065206253218178899132484),(1054,3481957),(1056,13245230667667914391560),(1058,3449191),(1059,3481959),(1061,54406311020664021645164574),(1062,1080944183911415920),(1066,963850593599782998),(1070,7221171720671603667238291109617732),(1071,3481969),(1072,819735405523927094),(1073,37782510954693660795961382),(1074,1008886589873487968),(1075,810728206269186100),(1078,3088753),(1079,77078356066365883635130549),(1083,657604719426961424),(1084,38387896309796549677416479),(1086,9408663735841026490518),(1087,544999332895186966),(1092,100617462079638),(1093,4422080338314117699579800034803847),(1101,454911396824776726),(1102,2535588435190149223542019976560672),(1105,1031448572636463213),(1110,567658781228085927502770334724510811070530),(1124,9408848383420647522334),(1133,13826056359),(1134,711649014467035166),(1140,1148518522441531542),(1145,8892344050210917433480),(1147,104466155495590),(1149,14161453220),(1151,9408839377325804224671),(1152,123705595445384),(1153,119860593524856),(1158,139103322169557),(1160,9445881522748665929948),(1162,72544293960510362747142301),(1168,262470492369558261266127536146),(1169,887309742778802308),(1170,87970997739653),(1171,13208400242012188328023),(1174,792726452276879397),(1181,100615448461432),(1187,1693419988130267224),(1192,1491011),(1193,9298244506566039773340),(1199,9372085499664435429404),(1205,1148541615004549255),(1207,9445872513899875238061),(1209,77380587633869427754893516),(1210,9445881522748665897167),(1211,77380587588826834210062549),(1212,9408920441015759192094),(1213,140204578349212),(1214,125906229469331),(1215,9408663734191759048854),(1217,14020097521899197399100),(1219,118761551708229),(1221,125358553636981),(1226,9334876759545247678492),(1234,7748766888976957276838106818740318),(1241,12987016787982040137816),(1247,945862056861521402186907435102),(1253,77078355872688551347273756),(1255,123705862897680),(1257,107598678058756989453492260),(1259,77077212143019243320033425),(1266,972895731307823254),(1267,1720444884832100414),(1268,8265105215405815439414),(1269,1008923978503233625),(1270,76473782525628768177332277),(1271,4685981949314579349526),(1272,104465887043734),(1273,103366241099909),(1274,14093884498194169839678),(1275,14093884498192558907423),(1276,103367511432038939215175702),(1277,779213455983091866),(1278,7708157486397560813708492415868996),(1279,1720444882952806462),(1280,3416421),(1281,3383639),(1282,12654934857309208739848),(1283,28413003779751312214900744),(1284,14093884498192760234015),(1285,3416445),(1286,14056855885013754445856),(1287,2535603292888878138225496202870816),(1288,131401304367238),(1289,14093884498194169995326),(1290,12215287929),(1291,1153061708313116883),(1292,139102919524565),(1293,66498963579883554308505740),(1294,75325607182385),(1295,8302039248048467902494),(1296,9445872506202152960213),(1297,1153061709319864540),(1298,4280059004100794302484),(1299,140202162692255),(1300,3383679),(1301,3137917),(1302,38388006981251043833643039),(1303,83021986971678),(1304,12617964806318856790047),(1305,3121521),(1306,314474553190503138225203937360),(1307,981885336094474395),(1308,8744567407048492089396),(1309,1013428674085699720),(1310,13208400242012188352582),(1311,3137913),(1312,1535775857284104214),(1313,12617996333166656921622),(1314,1153061709319733436),(1315,2393564522011669832017055712542742),(1316,3137889),(1317,572019281593294880),(1318,123705863634974),(1319,1135026966690889852),(1320,534844504167757660019835174942),(1321,2941271),(1322,1148518521434792086),(1323,13577312604388730724423),(1324,1148518522240098454),(1325,3416405),(1326,106691983639995675218427924),(1327,9335137996365948010692),(1328,2393564522011669832017055712854048),(1329,240188780625111996147993804832),(1330,14130642861308592652320),(1331,14056873898312483905618),(1332,2793757),(1333,19275672131039408277628379748389519372),(1334,123709488251039),(1335,103366241132713),(1336,1153061709319864508),(1337,6863004042621361627236),(1338,1720444884831944759),(1339,38387564160297588515799072),(1340,1148557008301686972),(1341,1026943868463816800),(1342,3121511),(1343,8191070527389791600782),(1344,9335178522163913654413),(1345,4103816276144165773997616754870209056508084256),(1346,38388006990269788900016176),(1347,9445872508951536042172),(1348,262470492037476332793191841836),(1349,631422266007385873780386922658),(1350,968374537145360519),(1351,12617949331),(1352,120960776331477),(1353,855784545856962695),(1354,555397317357814416417362702358108093136962),(1355,59848580340445931772117127),(1356,9445872513898734067869),(1357,1720444885033213983),(1358,1139529467276443805),(1359,88521223110686),(1360,12617965749),(1361,105015844151461),(1362,80273342496888),(1363,9445872508950931939516),(1364,9445872508949925167261),(1365,2793781),(1366,3121529),(1367,19275915559573569796066474858350149652),(1368,12581116358017210253344),(1369,139100503318685),(1370,855784546259771542),(1371,1148522920622260386),(1372,3514709),(1373,88521222914078),(1374,127554691555464),(1375,3449209),(1376,4464580490782332067860),(1377,8302007728899599098006),(1378,3383655),(1379,2941285),(1380,14093884494344268505150),(1381,116010759012502),(1382,13171506750565831458854),(1383,1139534415481462938),(1384,77380587521269540660576461),(1385,67798375979971741657494453086925111358),(1386,14093884496545103724606),(1387,12581224458703797551192),(1388,8892375573760652378248),(1389,77380587593332631719485609),(1390,945889557857612048679974658079),(1391,77380661434328480908484770),(1392,103367622126017478889357334),(1393,38388007003775639376035900),(1394,37783396443447944108728380),(1395,14020097521897922011165),(1396,14020520860264573075516),(1397,103065538353158300222816316),(1398,954863183070961718),(1399,103915929854108),(1400,812155164661241028682101424198),(1401,3449175),(1402,3137879),(1403,115759001083088888255889478),(1404,3449161),(1405,257520848090868998546137546760),(1406,257520848017082022251433558024),(1407,257520848090868998546271764488),(1408,1153061709319880926),(1409,15532626932808569896968),(1410,262468981064678267941168398340),(1411,1031424932129906845),(1412,1139514621721690274),(1413,9482765981703577444516),(1414,118761685434515),(1415,1148548761762906291),(1416,15385147574505182036028),(1417,2535603292888472296343975930331168),(1418,2535603292888472287334577115463712),(1419,63145550647122476797166260155119534116),(1420,12282405028),(1421,26296055177628833498177540),(1422,2793801),(1423,1139531116677685405),(1424,1441255788768526368),(1425,12148162621),(1426,1139514621251829917),(1427,2576168112700238546999185020272672),(1428,77380661434346623051677854),(1429,1032474637598514425730978979908),(1430,824258248484053142),(1431,1126024165750956215),(1432,3121495),(1433,3514711),(1434,77076031587433920668647574),(1435,1139534965237235890),(1436,102762273731957281459183645),(1437,1026920232789540996),(1438,240188780625134525140777033757),(1439,103366625961301253502320695),(1440,15348200029416728494112),(1441,633901471333153050184327495884),(1442,314466089824209518745889587232),(1443,1148555905367113890),(1444,14020088513050675388461),(1445,114852565098911132782338093),(1446,12544240884268300673106),(1447,7708157486397560741648699153154068),(1448,1026920776303419446),(1449,19949194611137382822494212),(1450,103366375415972),(1451,810727104274112564),(1452,257520848017082022251299340296),(1453,2535603292888287801877792377241620),(1454,940942028867007175288410374204),(1455,851279847053607069),(1456,2292184663456931934276724996833312),(1457,2292179711696774792755625400336416),(1458,257520848017082022251433852960),(1459,34155881083315910609518624),(1460,30076319005451335182145875271387676760),(1461,8458230324885248585012813404741700),(1462,99136086627472197265522758),(1463,9408830389920510238877),(1464,13171443691373076185096),(1465,12148162733),(1466,6641530481409864146996),(1467,8117414157133615865989),(1468,9335097462319832473764),(1469,119687567288493311217205314),(1470,841834289141892124979080306756),(1471,100617461874751),(1472,102765963206876661629493330),(1473,1153061709319880894),(1474,6715317457704702353462),(1475,1612355193830686758),(1476,14020088513050675347509),(1477,9408965508355497320607),(1478,62870636653085369849487502),(1479,12654903335411560087584),(1480,240188780625143531241661005846),(1481,1031445275444158597),(1482,196823789379671),(1483,1126024165952250003),(1484,7748434239113395355795),(1485,594278926303732229409510375560),(1486,104465887043719),(1487,38387564128771290807140383),(1488,14093884491595489198127),(1489,8892267485169968095374),(1490,3579060210201847570461),(1491,9408663735840757055518),(1492,1135007172124975158),(1493,114852565098911132782731356),(1494,77078245444448234050519202),(1495,948300457841202021045948170271),(1496,53199193175658590463164552),(1497,11806425148020893155345),(1498,77380661380303427791585442),(1499,1135012121605980316),(1500,14093884498192760496183),(1501,534854476883373740126638669841),(1502,117661972242521),(1503,118761685950660),(1504,122407650373614628820762655),(1505,4612235505416387600413),(1506,124825649627329423986966550),(1507,1720444884832100446),(1508,102763306749625409194074141),(1509,2150128559605231334346751075393563),(1510,3137895),(1511,139650795937950),(1512,3121509),(1513,37783433377473435774976036),(1514,972895730301067411),(1515,881516070503235678486193799188),(1516,103669669090959102281662484),(1517,2393611563733162676467502080507924),(1518,1062975421308764229),(1519,810727105347854388),(1520,102762421305909871135719444),(1521,2393581854380998068496594586877974),(1522,272378243961112456061486678038),(1523,109413689344135),(1524,38387490355314592152240172),(1525,13208400238712243929126),(1526,1139534415280120004),(1527,9408852906269715611798),(1528,7785350250207089180806),(1529,118758464290951),(1530,118759538180231),(1531,972877037261029509),(1532,38388006855147505353941023),(1533,13208422764408774393926),(1534,77380144799408473029337248),(1535,855784546461163688),(1536,3189150858733424164177580376726053472253952017),(1537,628949709035797343986032377941),(1538,100617259638807),(1539,13208400242012188237862),(1540,37783396443445195127889940),(1541,12618104422856248696854),(1542,1080962875139153972),(1543,119688268305299409180672066),(1544,2454463750953809599534917992726550),(1545,9408979014206442307691),(1546,38388007003775639510253630),(1547,66497561474192870334038068),(1548,115759001083088888255914006),(1549,1013431976379195542),(1550,138552693170293),(1551,9445872513900143747260),(1552,1144039658134085701),(1553,124807187701924),(1554,99136086640982995006267400),(1555,15235195044),(1556,3166850113202627131669033295454382120826470417),(1557,4686035992510107934751),(1558,9408852906269715513494),(1559,1720444884831887391),(1560,1144019321397559454),(1561,1482915),(1562,1135011021691650204),(1563,12148162597),(1564,500916249433740747871160036878566971506754),(1565,1139534415280120018),(1567,100615380787239),(1568,12618104422856315822162),(1569,13577375657532561621040),(1570,972894631594369157),(1571,1013398437313626140),(1572,314466089676631058704939343894),(1573,38388006855147505152417814),(1574,38388006850629059836379167),(1575,140200014946463),(1576,77380587570812985120686244),(1577,77380661294708645384437919),(1578,1135032458745126981),(1579,139650191056927),(1580,99517749076101),(1581,100617462030469),(1582,8855464076159304409142),(1583,1026907584580100126),(1584,1026920778719633462),(1585,1026937271394050132),(1586,98966516506685),(1587,63777589254200074196631684),(1588,138553766912117),(1589,77380144799411771899838671),(1590,9408924968811891458255),(1591,7859263343234412232836),(1592,8117540287060575830148),(1593,125356406153333),(1594,1026919679208005684),(1595,824251100920053800),(1596,824257697989820468),(1597,299617157098894249324284608529),(1598,62644331958875087762681958859585224774),(1599,6493974569610130817105),(1600,77078245444444381531070519),(1601,631424986090448479849102540962),(1602,99136086640987944151187464),(1603,1153061709319749822),(1604,12617998517),(1605,14093884494344469831742),(1606,1139540462862303411),(1607,1130522268155822230),(1608,106389051208818866430148639),(1609,9335178527112722612397),(1610,1657386792460812336),(1611,139650057355385),(1612,2576175540340474259280834415018016),(1613,314472436869243447634991497248),(1614,102762974748767778006278212),(1615,106390158035981287140098077),(1616,9297726534879094947892),(1617,106389051204313617334009887),(1618,1080994217999442092),(1619,21103847432788343848839105142306635796),(1620,9408843898520101027960),(1621,1153060607593251003),(1622,9445872513899875115196),(1623,1004420928095117432),(1624,62870636594536924620849285),(1625,1612358493171130438),(1626,1657386792460812368),(1627,115758115495227372037423126),(1628,14020097521898996146236),(1629,1711506404651393116),(1630,1711436585662906427),(1631,14093884496544902029359),(1632,41874393996367695751286072422016532604),(1633,307042983687519092713074475052),(1634,3925099953606785422212565201455916912747094048),(1635,1148557009375576286),(1636,9445881522747390484639),(1637,13134604256868827963428),(1638,1148557009375445182),(1639,1139542110049312935),(1640,126034354072504369630814285),(1641,114861087508177387602452557),(1642,13208400238713250177031),(1643,13208400238713451716655),(1644,37783396506509884636463189),(1645,13208400238713250766927),(1646,9445881522746920722591),(1647,13134604257418583777348),(1648,107598678058756989990314020),(1649,1720444884563615838),(1650,13208400238713451503623),(1651,138550679928953),(1652,8228216230858358964254),(1653,1153060609606778989),(1654,108312969494662),(1655,1026940575633997924),(1656,1612355194434920486),(1657,12752183459),(1658,7932955736241568268447),(1659,972895727079120967),(1660,107600485893723258083909700),(1661,36574359997423613681319968),(1662,13134604256868827963460),(1663,1720444884563640379),(1664,981901280825409620),(1665,76473007712839731984638121),(1666,9445881522748665594029),(1667,77078356138423475055640735),(1668,62871780364728737918419079),(1669,1148557009375428796),(1670,2271899778577775274351287710793772),(1671,2150158272886700103058918511525892),(1672,981902380337037398),(1673,63473212927221098099327446318045315116),(1674,1148548762098712766),(1675,77078356138423475190014114),(1676,102763306875729497698246724),(1677,1139532215585316984),(1678,76473265944715673285705885),(1679,106390084249006641569767455),(1680,1139548708260118648),(1681,13208400242012188352599),(1682,1026939476592181380),(1683,125358822826131),(1684,9445872508951535780027),(1685,633901773896662832675353378978),(1686,2576175539736011349473519827648544),(1687,1612353545368780879),(1688,1026940575633998021),(1689,8412697201091874013390),(1690,633902378027445672222330732703),(1691,14093884496544365264951),(1692,1148536114761842847),(1693,487779811128841545717303738376),(1694,111225787599528250737033264),(1695,12987503176741796118560),(1696,1080987069898653895),(1697,972894630118334624),(1698,12617949347),(1699,16845807780),(1700,9297978721614351212598),(1701,8458212976799737115084156371116100),(1702,8458074323888559693652228924153924),(1703,103669669163025493486485572),(1704,2352999702804366491168061698342932),(1705,9445881522748598763726),(1706,14093884498194169970782),(1707,1031427681311695017),(1708,9445881522748665798861),(1709,72845455265533977341075596),(1710,633902378470167537138789589154),(1711,9445818464107209556049),(1712,13023973341919015845950),(1713,631424986680919934991791931550),(1714,13134644787616005505101),(1715,130307430326404),(1716,7261974183562103962291632886898720),(1717,107900909459610304393134148),(1718,13208400238713250652239),(1719,14462814868921438027822),(1720,1148518522240229542),(1721,106389051190798420002734111),(1722,118209782366374),(1723,855784546461147305),(1724,1148538315999994054),(1725,59156568563266547544185103954687098884),(1727,846786653429897554816791928851),(1728,2535600813381616266739538607964192),(1729,16040648838),(1730,981886983952621719),(1731,2454463750953809599533818548191264),(1732,9445818464103182475345),(1733,14757638469841737367558),(1734,12986944728738331623441),(1735,12987052816779059044381),(1736,104465885880343),(1737,557139212270719285252192338054),(1738,77380661420845721116459182),(1739,9335178533710866424028),(1740,9335178533710396661980),(1741,9445872513900143747292),(1742,1693419988264583256),(1743,118761685704864),(1744,100617462005910),(1745,103371385356380809277882438),(1746,120960977641668),(1747,15680241429891399876688),(1748,118761685516447),(1749,1693419988264484949),(1750,8302007728900404330633),(1751,1715941285406056510),(1752,1842030525804879918),(1753,124825428221364543198642231),(1754,12618104419557713788950),(1755,12618253054838158581842),(1756,7748811437892340124226825084403774),(1757,103367696007569365969592342),(1758,1540282755513507862),(1759,29319919527920164950769686),(1760,1008906931979452512),(1761,1589824001084678226),(1762,292183169190877665041144496160),(1763,999917878962176183),(1764,15237582624165078949967),(1765,314474553264218049226603929629),(1766,76472749260214831644762166),(1767,309514329740854972839673200669),(1768,13872496543863466238040),(1769,118757994406021),(1770,14496825479),(1771,29319919509905216350322720),(1772,1720444884227964990),(1773,1720444884227964959),(1774,1720444884227989535),(1775,111225344855152483302244369),(1776,2454458795566616722231602266636319),(1777,1032498818955718821412696948821),(1778,9482765963555997745204),(1779,6752080356857969647703),(1780,279807093712985204193801535505),(1781,8892375604550803300525),(1782,855784546461139112),(1783,8458022326779910829354518493823029),(1784,1544804498760515646),(1785,4685981954812272066622),(1786,12986944725439730024479),(1787,6957124016109687217982421898657845),(1788,38386973855494326018785312),(1789,8458066897759923964227587458506773),(1790,104465886863399),(1791,307042983687519092713074475045),(1792,945889557857517473087799877654),(1793,12654997919800901779526),(1794,2393596711475227188891808397049878),(1795,77380661294713593589498018),(1796,20106967047816328580752111692056625169),(1797,123709823836373),(1798,61149051897978828111922237476950573104),(1799,19275996696640531701773557191911440404),(1800,7969961830873688367239),(1801,12544240887017348177940),(1802,2393564522011669845528404686012438),(1803,309520676712101926535528972310),(1804,118758598508677),(1805,8191327264458147479686),(1806,108314513285254),(1807,8117526774614171492486),(1808,12987079838376353505309),(1809,9445881516150320652447),(1810,633902377326325282232486584470),(1811,2393564521407059343750801230389277),(1812,123709823819986),(1813,76473450434700800018350225),(1814,14315015698960621871108),(1815,125906699329705),(1816,8302034753247350358097),(1817,7261830582517546858164898899492870),(1818,9445881516150522241214),(1819,14020097521899197399069),(1820,9445881516149314142367),(1821,9335178530960543547549),(1822,972895731106570390),(1823,92919471194257),(1824,92919404085393),(1825,118761551708365),(1826,12986944728738600517663),(1827,13208945181965146669126),(1828,1720444885033271351),(1829,86871083065377),(1830,1013428677710028996),(1831,15827774837987251617800),(1832,999917878962176135),(1833,9335137996365948010660),(1834,972895731106242695),(1835,139102651064477),(1836,12138502600934768312408),(1837,1153060607929000124),(1838,1130525566757953671),(1839,118209647952019),(1840,13872496543863466139736),(1841,120960776315027),(1842,123709554827400),(1843,1153061706366836926),(1844,1657386792662138897),(1845,999919528296767623),(1846,14020088509751603462197),(1847,15790975940827720417333),(1848,314470019017617729175188652064),(1849,72845344589573134576918664),(1850,9445818463007429746864),(1851,15638233129),(1852,2454463750953809577013621186773060),(1853,14765711573),(1854,999919528296767638),(1855,100616455241875),(1856,8265145769249180598430),(1857,123709554925718),(1858,14496743433),(1859,125906363785349),(1860,12655011434998635757656),(1861,1032479775975951629076266516540),(1862,1148557009375502556),(1863,13245307245357341409368),(1864,14966907047),(1865,123709554942102),(1866,123709555138719),(1867,959366236768223379),(1868,981889732597473426),(1869,116011228913814),(1870,9335065929974743187652),(1871,1148557009039925461),(1872,77380661434355418943291554),(1873,549711874340253389903805759638),(1874,77380587633858430155210914),(1875,1026920778719469637),(1876,12986944728738331615249),(1877,1008923978503553174),(1878,1013431976379072695),(1879,16108085391),(1880,54708505568580830419976277),(1881,1445725307562287135),(1882,3726665689638652657686),(1883,309521886338924840862032855069),(1884,6973648475517619568776),(1885,34155733495852522252460114),(1886,972895731106496695),(1887,35394955179117357827672437754220576856),(1888,1148541614467629239),(1889,107598678058756990325923876),(1890,100617260703879),(1891,99135939067030406135652422),(1892,77077802650529023699435670),(1893,14093884498193632993367),(1894,123314344747336099095494722),(1895,12986944727638819995665),(1896,100616656650375),(1897,138003474981060),(1898,62870599741582824055120008),(1899,9445746396616225054880),(1900,9445872508950931800237),(1901,77380587593332632860598448),(1902,4650168178185767948605416452004964240816775205),(1903,633901773527669423098173849757),(1904,1148557008368713906),(1905,9445872508950931742893),(1906,10846928735012546469897),(1907,9297726534876007923742),(1908,1044935730206638215),(1909,2555846082366163931527589801771038),(1910,628911624662493794067850821662),(1911,1540279456911474710),(1912,13134590744420476936269),(1913,999919528229519510),(1914,118761685516435),(1915,1144031963700273247),(1916,299617157098894243276903415839),(1917,139650191532151),(1918,131956697145449),(1919,14362787959),(1920,1130533264413204676),(1921,981897982155816976),(1922,215421516141055859897210675204),(1923,77380144799411770892746909),(1924,13577312602188096593959),(1925,14020088513050675216429),(1926,972894629648474259),(1927,999917878961578119),(1928,32519705027659348935003224510071125509804759826468),(1929,14093884494345342246999),(1930,2576128491667288936085707345477676),(1931,1153061708313116795),(1932,12986944728738331992096),(1933,119311306784854),(1934,519972560685230351203679064875734239903775),(1935,20771479616327491572077834781940203566),(1936,12101532535099063140420),(1937,1992383480595245744132),(1938,9297875168512487489660),(1939,1843368),(1940,3813571723627911055162893905614212411051704341),(1941,2150175606465360032561456914800686),(1942,8264708851355110244382),(1943,65894058146388948185825332),(1944,972895729294246024),(1945,6678423985497584156700),(1946,4649875535350276763995034804212802464195821614),(1947,1026921332502495364),(1948,1008896482927362100),(1949,9334867741350809747486),(1950,2292187139941215097370564656316460),(1951,8191327264456335212694),(1952,77078356079875580388180125),(1953,104465886920863),(1954,8043708269823003770934),(1955,1540314091594899538),(1956,1044934630695026821),(1957,10773132750418941878293),(1958,87971601645703),(1959,14020088509751603454037),(1960,14020097521899197530172),(1961,124825944775239551612018726),(1962,15385039471619571621970),(1963,1860035030454779926),(1964,1044931881915711525),(1965,1328598175166021636),(1966,4686036005155767066711),(1967,106390158035981836896362576),(1968,118758598508689),(1969,100616455315519),(1970,2292182188181463838263381710028846),(1971,2454463750954141672455091759284256),(1972,2535603292888878156238794932265042),(1973,314473646385372383421888348230),(1974,38387896287282400233979991),(1975,13826056335),(1976,102762974766780527046967316),(1977,54708505568580830420017237),(1978,14093884496544902422607),(1979,2454463750047115234822846667202592),(1980,59157785507842766644410556735099084832),(1981,111225861386504544165945392),(1982,13577312604388730732585),(1983,14647106653327127003140),(1984,14020088509751603486811),(1985,1720444885033427038),(1986,981897982156111924),(1987,99135754586078870158024774),(1988,106389051190801168849281056),(1989,2292174755704676234238832587186220),(1990,933444573054567718107344601165),(1991,1819524075560099884),(1992,7748766872050815147557787527594046),(1993,1085493419445690537),(1994,1032479776197398126353835532365),(1995,990910679572619397),(1996,1085493417432424617),(1997,9408663730893022838943),(1998,1153061707239055519),(1999,487305287266746059243349059646680442880030),(2000,70125519875978382674305188),(2001,5192928284428313593642551459725471),(2002,626469900169808900805520294024),(2003,9408699767386824523935),(2004,9445881522744773222562),(2005,633902378470167533840254787742),(2006,4464580495730469953621),(2007,7261830582517546858164898899492887),(2008,7231862353554427674757),(2009,123615801299341883471872004),(2010,139650191573113),(2011,31241002609609837113886603356448428678988756672533)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2733669,get4 s2733669 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2733669 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3dda267c6671611 0x258445fc8bd0316 0x256c7178801064a 0x3eb42bc82db0702) (w 0x1bac4358a5b08ea 0x12c436d86c708b2 0x16f4753498582ee 0x35f62dc85c6987b)) (q (w 0x39e2753c31d1651 0x1b6c3638459187a 0xd646434c3d8962 0xabc5848fab1cf3) (w 0x3dde0e28c331c5e 0x247c4ac895b0e92 0x5d27d6c3e112ce 0xd647124fb99d5e))) (q (q (w 0x309c38b85d49c4b 0x3eee0e28e2f1eee 0x261461e82db1f59 0x24d24c2c1770a5e) (w 0x1be46414ba7974e 0x3bdc1a98f42987b 0x2c245d381dd187a 0x14ec1568b731866)) (q (w 0xa4c29783e10916 0x30cc3a48fa8974f 0x11d2409c2b51026 0x11641bb8ad71842) (w 0x204c25886db0d8e 0x14bc4c28ba70af2 0x1ec325481382ee 0x26160ab872300f2)))) (q (q (q (w 0xd722e7c6090b9d 0x311c4624ad781c2 0x204c50a4abb9576 0x25243a38f9c974f) (w 0x14ec29782e111ae 0x5e4704889e9843 0x247446b88ff032e 0x6440cb8896988f)) (q (w 0x22d40cd88989907 0xb846234c839906 0x1b6c363853b1842 0x308629783e10962) (w 0xad43818fb71095 0x204c5d38c2106e2 0x21a45018ac102ee 0x1bac4358a5b08ea))) (q (q (w 0x12c436384590db6 0x5de4098c9705c2 0x22f2409c2db1e75 0x204e409884b85b6) (w 0xc947a08e2f0471 0x339c425853b1026 0x13c427784df07c2 0x3e8c685481382ee)) (q (w 0x30f4584484b8e8e 0xa4c5508c3316e6 0x3ccc5598ee6974f 0x13bc2788813056a) (w 0x21c2409c1770a76 0xbf41e24c219b4e 0x21cc50187f10932 0x1bac206840710d2))))) (q (q (q (q (w 0x272c77384f91dd6 0x12c436d86c708b2 0x6644a881770996 0xbf640988c911b2) (w 0x25e43108c210dd5 0x212c20384130e3a 0x259477586f90e92 0x23f417e84fd09f6)) (q (w 0x1b6c36388c911b2 0x132c26f852f0962 0xb6c4a8881302ee 0x212e16d895885fb) (w 0x11647a348c99026 0x1b1c37588691406 0x16c24e5c6db0962 0xf1c4b0842f0e96))) (q (q (w 0x25f44ad8b51100e 0x1b403288a110c2 0x272c085805700d6 0x21cc43887f110be) (w 0x247c45e819d0dd6 0xf8425886db0d8e 0x14bc26f84fd05b6 0x29e248fc1771192)) (q (w 0x14bc4b287491d4e 0xbf40ac817709be 0xbf616d891f1192 0x6f40e18dc110f9) (w 0x24a479c88c99212 0xbf415a881307c2 0x29658380a49027 0xbd44978cd91255)))) (q (q (q (w 0x21f47038c770e96 0x23d445c819d014a 0xa4c1f084b10db6 0x2adc5af8a6e814b) (w 0x36dc4f848b986aa 0x21a45018c331172 0x1b6c36384590dd6 0x3ae415948f58962)) (q (w 0x40c55b81bd123f 0x24ae14982cd0592 0x24ac0ea83a9170d 0x2b1445b8377118e) (w 0x24be36d86eb10d2 0x247e0de806b123d 0xb240748ab7002e 0x2e5445b8293059a))) (q (q (w 0x2b141bb8ed1118e 0x23d449786eb10d2 0x1b6c36384fd014a 0x5dc26f852f0962) (w 0x24ca052c81305fa 0x29e247ac3e110de 0x233c45b874915be 0x19447478cf0916f)) (q (w 0x1b6c06b82c70ffa 0x3340dc47fd83aa 0x296c500847b0b8e 0x87c62a86631086) (w 0x7542dc87fd10fa 0x12c436384591256 0x6744bd837707c2 0x1e8c48c82b51942)))))) (q (q (q (q (q (w 0x67445b84fb1782 0x21bc773837111ea 0x5dc26f8813014a 0x22de17e82b50a5e) (w 0x27c416480e91981 0x246414988b91da2 0x2adc48f88209173 0xa4c16682c901d2)) (q (w 0x15c727491f9232 0x198c1d4810b1092 0xe1c48f81d50ffa 0x11646508ed112f6) (w 0x22e415a84b10d8e 0x29447a886f116e 0x137c29782fd1026 0x9fc05640a582ee))) (q (q (w 0x5440ab816b164a 0x264056416b80ee 0x1d245928a4485fb 0x64c0778fb88ffb) (w 0x194433e827b113e 0x1d1c3a2885f1292 0x33241ab86f910e2 0x235c4a686eb1176)) (q (w 0x14ec27784f10afa 0x14bc25886db0d8e 0x29416d893702ee 0x1b45ef83c69027) (w 0x24746db810b00ae 0x16c42178f20916f 0x22de45b89490e96 0x15443b280d91b69)))) (q (q (q (w 0x14bc22c88b70712 0x280c0ce83e109be 0x1bac43987f110d2 0x12c44a084fd1176) (w 0x3bac1e486db0d8e 0x5dc40984f90996 0x235a2a8c0a51272 0x67447f85510a96)) (q (w 0x5dc29784fd1176 0xb6c49b83e1123a 0x154605288131282 0x1d0445bc3551d49) (w 0x253445cc7490df2 0x24dc40989410aa2 0x14bc05288f905b6 0x2a22052c17709be))) (q (q (w 0x3cc54945518666 0x29617080a49027 0x23d614082870439 0x54c03c81270439) (w 0x1d1247fcb2502ae 0x1d1c48fc1751d5e 0x3324077819106ae 0xf54099492b8df2)) (q (w 0x69a099ceaf07f6 0x3741ae41a78f42 0x1e860e28b5486bb 0x24be1a9834d0439) (w 0x7544e382cf160e 0x23c406b85e1147a 0x1034209854b0932 0x16e471949cb9236))))) (q (q (q (q (w 0x271c1ae83a9148b 0x3bb460787a906ee 0x21a45018ac51396 0x1b1c22c894f0dd6) (w 0x24d426584b10db6 0x13bc27c898907c2 0x259c0bb84fd11a2 0x36477749cb814a)) (q (w 0xd744c483890eba 0x29be22c86db0962 0x272e16d82e11395 0x278c278895f192d) (w 0x2a4e0bb80a51396 0x1b6c22c835d0d49 0x11ea1aec9890962 0x11644358a5b14de))) (q (q (w 0xd7437584b10d8e 0x1b6c36387f91dd6 0x2a4c4c484cb0962 0x278c0bb895f09f6) (w 0x2c220bbc0a51396 0x7543d08f4306a6 0x246c51e85e1138e 0x104c2a588f11d1e)) (q (w 0x12c436d86c7081a 0xd764b383e1126a 0x1b1c1ae8e8902ed 0x272c4f184b10db6) (w 0x2960528c97014a 0xacc35c81c51309 0x21a0bbc325055a 0x17d44c2872307fe)))) (q (q (q (w 0x55c15986b9037a 0xc944f982ad1c5e 0x29616d80a486bb 0x1cf21ffc0d11e45) (w 0x109c2b9440d8846 0x2cd22b9cc871706 0x190451145f5956e 0x64475549358e8e)) (q (w 0x54008801692bf 0x15c46ca49898016 0xd5c52c8f9d0d72 0x25041bb89ae9397) (w 0x2a4e0928ea294df 0x1fda583ccd706d9 0x25f443b4b358de2 0x194036806b1156))) (q (q (w 0x1bac09c88689783 0x116436d84b10d8e 0x19409288668273 0x23e40858ea300d6) (w 0x25844008b5097bf 0x29409c4c218702 0xa4c46482ae814b 0x20944b248c99096)) (q (w 0x147471287fc904b 0x191432380888ffb 0x1ef451140898062 0x1ff2623c7490a3a) (w 0x3d123fec7490ac6 0x18842e24c778022 0x21c35c8a809983 0x55c1568177037a))))))) (q (q (q (q (q (q (w 0x2ad2043c9f30566 0x5de1918b09125e 0x2a0635287651529 0x2a4a54ac0651e99) (w 0x31c5404a9381ce 0x18842e44a81819a 0x77c03282009b2b 0x343e1c48d0e9b4f)) (q (w 0x20e26dacf5710d1 0xc9428e80870e9a 0xacc0938a729073 0x6543ef8b5f02a6) (w 0xddc61988c711ca 0x29ce22c8eee824f 0x196c3964db78962 0xe1c7c786331b83))) (q (q (w 0x11cc7858f350ee6 0x213c5148a0b0db6 0x1b1c2588f950fea 0x4069484f8dde) (w 0x13f47ab80bb01c6 0x21a422c884f08ea 0x15242a1854d14b6 0xdc4456878b0f06)) (q (w 0x1b6c05286eb10d6 0x49a000c6c70962 0xddc53788e501de 0x2f0421f8c208177) (w 0x15c1c383c50176 0x34e0098a928177 0x35c24780bb0215 0x302426f8abb1b6e)))) (q (q (q (w 0x11640008ac108f6 0x21a4501886b14b6 0x1b1c37588730fe2 0x14e429786db0962) (w 0x62bc80a50a9a 0x2ee60180ef1329 0x2ec45e883912c9 0x15c08a810b0992)) (q (w 0x11642458471078e 0x21cc3f8886b14b6 0x1b6c25886c70dd6 0x1c9c55d850307c6) (w 0xf0a05dc371014a 0x280c1d58499006a 0x49e43987f110d2 0x116423980bb0d4a))) (q (q (w 0x1b6c25886c70dd6 0x15242a1854d0a72 0x41b88579014a 0x280c1c18f288177) (w 0x11d42a4854310d2 0x1bac4358a5b0176 0x1b1c22c86db014a 0x2c2455046a58962)) (q (w 0x315447281990fbe 0x1e0e619837714de 0x3084720843f1141 0xd41e2878311b2) (w 0x2a04490849901ae 0x1fc44348a03070e 0x153429c852f10e6 0xdc42bc85490a86))))) (q (q (q (q (w 0x296c05d84750002 0x1b6c05286eb10d6 0x31c25886c708b2 0x3bc47240358d4a) (w 0x2ee1c383770f06 0x21840358f470215 0x2d440cc8a9512fa 0x116405d895911b2)) (q (w 0x1a964978f428177 0x401a80bb08f5 0x280c4358a5b08b2 0x12c436386eb10d2) (w 0x153429c852f0db6 0x279a000c579014a 0xd4c55a40358d4e 0x4e416d80008177))) (q (q (w 0x1e0e53789588003 0x280452d85b90491 0x24740778bde8f17 0x2a0445d8195126e) (w 0x14bc1f08939024e 0x14e44a085490a86 0x11ec000854d11ae 0x21ac52d847509be)) (q (w 0x116436d80a50dd6 0x173a093c4b10d8e 0x33544a48a390b6e 0x248424c83c5087e) (w 0x1ac43380b91a1e 0x42c768889f00ae 0x21ac22c884f1c82 0x1fc44348ac51406)))) (q (q (q (w 0x12c436386eb10e6 0x15242a189390db6 0x6641c3880b0702 0x24dc07785391282) (w 0x2474052854d11ae 0x173e093800107c2 0x3bc27e8bdf1175 0x37942d847df89be)) (q (w 0x24841e2842f087e 0x15c03588670172 0x39040858ed1113e 0x3bc4a081991272) (w 0x2b0426f87df129a 0x21cc3f881990b9e 0x1b6c25886c70dd6 0x14bc49b83e1123a))) (q (q (w 0x235c29c89410a86 0x49c00080a50a9a 0x617082db0272 0x33c052cabb0215) (w 0x1d3422185b08173 0x3443ae8c0e824f 0x4e623d84750192 0xf861d48a050925)) (q (w 0x366c30486391e01 0x6a43d487f88b9f 0x20e61f183be8fbf 0x249a427c3870b85) (w 0x430a86130db6 0x1b1c3758869158a 0x26f2000c4b10db6 0x12c60d981c51996)))))) (q (q (q (q (q (w 0x22e2456c01d1eb5 0x311c2fa49958a3a 0x260c53389c2940b 0x252c27e831506ee) (w 0x2c6447c4a39919a 0x3bc5964a6f8356 0x2d7c4978d769583 0x2cb614982ad16e6)) (q (w 0x3bbc5efca530cc5 0x239406b889a9807 0x2c641bb81f10366 0x30263938a6f11ae) (w 0x29bc4a58ac111d9 0x271a560c0010a9a 0xb2406b83551136 0x6cc5af81dd1112))) (q (q (w 0xa4c1bb8b19055a 0x311e6a78eee9843 0x252a62ac1d51805 0x343e0008a6f1842) (w 0x2ada6a7c64d0061 0x35de16482010462 0x36de1498c591275 0x198c1c387691085)) (q (w 0xc546db82cd03aa 0x270c5d389df09fa 0xa4c00089e1119a 0x14ec4764ba786ee) (w 0x6ec0f84e07989e 0x14bc5d34e09856a 0x38ce000894a974f 0x2b046878ba71295)))) (q (q (q (w 0x28046be4ac18002 0x22341c78021174f 0x11646258c2f1636 0x1bbc09b83771386) (w 0x2c6e0008ab313be 0x2c6c5378b2d1811 0x26fc67589de9637 0x28e42d4859f0b86)) (q (w 0x42c0888a011126 0x124c02b88111666 0x1b841d4838707c2 0x11646db85b90526) (w 0x167e1bb80011386 0x3c8c3b2834115a5 0x2984020878b1452 0x13c4523882b1052))) (q (q (w 0x3aac4db81791c42 0x3340638db70b3e 0x26044e18b1b119a 0x422c848b08e2) (w 0xddc3708ac1056a 0x223c5798c408b3f 0x42cf894a8f17 0x26fe49d887c8b3f)) (q (w 0x16ec36080c106f9 0x25ec43e8ab7173a 0x2c645b981c31c12 0x38cc14983771842) (w 0x11f2060ca6f0b3e 0xddc4e18293186e 0x29722cfc00108b2 0x28e622c8e2109e2))))) (q (q (q (q (w 0x13ec1c6807314d5 0x306060859e94bb 0x1bd432d86591e21 0x3044a5459f8d4e) (w 0x137c51240c18002 0x2a6c2a6878a94d7 0x29be5d78a9a8f17 0x302560ca5b1681)) (q (w 0x2bdc61740c1895e 0x5dc47683a90a9a 0x5de48b87a11b6e 0x7740bb8d7113c1) (w 0x277c4e187a11612 0x27ba0bbc293122e 0x11640bb4ad383aa 0x1b3434c86970002))) (q (q (w 0x2de20bbc4af0da2 0x5dc4a546978382 0x1f22060c0010182 0x276440381779466) (w 0x28ce13f82811162 0x2d7c5198c550401 0x70c4f9806b0602 0x245c07380ed154a)) (q (w 0x299c4c14b1b81ae 0x2332596c31509fa 0x1bbc22c8b2d1636 0x44b18bf911da) (w 0x39c0768aa49637 0x2c6e0608b1a9683 0x16e41d48b710b8d 0x2a9414b82af0366)))) (q (q (q (w 0x2a54085805700d6 0x2e76285890296e3 0x23b40ca838716e1 0x44b1800117f2) (w 0x23b4245847112be 0x4060896317f2 0x2cb44664b1b9636 0x2c6e00084591636)) (q (w 0x3d2410082810c15 0x1ac5af8c0303aa 0x245c5a081c313e6 0x240a4f9c0d70b7a) (w 0xf0a596c4450896 0x205410087ef00ae 0x300c77781b303aa 0x116414083a91136))) (q (q (w 0x1b44584baf870e 0x6cc42f8201100e 0x1f245198bd31106 0x11643538c469467) (w 0x31545194bd3870e 0x2ebc4ec862317a6 0x245c22c830116be 0x6cc44d4a338002)) (q (w 0x28cc15980d7175f 0x2d1c17f4bd381ae 0x28cc15642ff843a 0x23b455280df052e) (w 0x42c5b8806b00ca 0x2f4c1c38001033a 0x28ce00080c112c6 0x27e429d89f311d9)))))))) (q (q (q (q (q (q (q (w 0x122c77f845901ae 0x41c38d4b1022 0x63476749f389de 0x20ac4f9811f16e3) (w 0x11c426483871a96 0x26dc27781370916 0x61452349f38002 0x302606f8bd38a76)) (q (w 0x27ce0608a3313e5 0x1c341d48f9f167d 0x18bc4088843110a 0x2d343dd8d4b1572) (w 0x5642bd8459070e 0x3bba519c31509fa 0xe1c6a58b3f9022 0x28cc47680df08b2))) (q (q (w 0x254400088cd09fa 0x3042458eff12c6 0x28ce00089f31636 0x14c45448337160d) (w 0x221436987630612 0x1f5c3f5882b1086 0x352c55c86310c5e 0x11641c38b4d0f76)) (q (w 0x26dc18a818b09fa 0x122c77f88cd1466 0x3044b189f312a2 0x389c47643378002) (w 0x41ae89de8c5f 0x2c2455346d382f2 0x15842ab80991206 0x38ac3a6844f1746)))) (q (q (q (w 0x290423d4763922e 0x28ce22c838713e7 0x26dc36988cd027a 0x240a09ec4df0002) (w 0x6541ae46d38ac2 0x2c1e26f89b713be 0x116444d892d1805 0x2ebc157492d8502)) (q (w 0x19455282971637 0x245c584892d00d6 0x49e2b08126925b 0x1c9437d863f1206) (w 0x6643a6892d0e42 0x2b5c540847a975f 0x1f5c5018dc914b6 0x226a610c4590faa))) (q (q (w 0x1b42de860b1eb2 0x2764133827b1162 0xcec610836c986f 0x1c741fa85b09843) (w 0x1be43a4856312e6 0xc0461b8c20988f 0x30de1c389d9119a 0x2a454482511cd1)) (q (w 0x20243bf8dc910be 0x50423d880d1006 0x308409f8311060a 0x13ec22c843f04f6) (w 0x70c5a040a989d2 0x22c472081418566 0x13a41c38c370152 0x311c4f089d9119a))))) (q (q (q (q (w 0x26dc26f8199175e 0x4f458380010b7a 0x364a09ec00113be 0x7fc76d412d825a) (w 0xa5c09682af1206 0x42c0358065154a 0x66448b8b090502 0x240a096c9df0e9a)) (q (w 0x1c8439286fb0c7e 0x277c3a68127025a 0x2a44f0412d8332 0x61c09689d9188e) (w 0x23341c38e411162 0x4f406b819906ba 0x3bfc4b1895109be 0x26dc4ef85bd0916))) (q (q (w 0x29045a6413d8002 0x1d8c096477f88b2 0x1a42096c19913be 0x1c6c14087638cd2) (w 0x110c42e8a419612 0x4b428485191206 0x4b64ef89170e9a 0x42c45880571849)) (q (w 0x35c09689d91c82 0x20243f7883d0efe 0x11640cc8387169a 0x4b609e8001136e) (w 0x4f6192814112bd 0x278429789171a0d 0x13c422c8a470a72 0x122c2bd813d119a)))) (q (q (q (w 0x2b045a6414188e2 0x11640a089d910bb 0x4f4466818b09e2 0x4238848b0af6) (w 0x2b060328aa48283 0x2c1e5a6843d1561 0x22c25d7c5691205 0x11647558197160e)) (q (w 0x4f4466818b09e2 0x4238848b0af6 0x3bfc096814101ae 0x4b600089df0916) (w 0x5062a68c19185d 0x29e439089e10dda 0x2782496c74d125a 0x2014297854d1aba))) (q (q (w 0x240c0be84431482 0x14742848519119a 0x1d340008917125a 0x2f2a496c33901be) (w 0x57c3988275082a 0x1e74449836d02c6 0x27e440c8b3303e6 0x2c6a20ac17d0a9a)) (q (w 0x258c47680df1f56 0x2012583c9b70e92 0x10544f08b070a5e 0x122c77f895109f6) (w 0x27644b1833901be 0x245c58482430602 0x23b419288cd02fa 0x2c1e13d8598900b)))))) (q (q (q (q (q (w 0x24b406f88050efd 0x122c77f88ed136e 0x167a402c00112c6 0x30bc1a287310366) (w 0x2ccc50088930566 0x167e2a689f91022 0x192c2af820f1651 0x29c428485191206)) (q (w 0x167c4f0874914f2 0x16f42458eff12a2 0x23b419c80df13be 0x44ec89b712c6) (w 0x3bfc4db892d100a 0x4b447689df0916 0x3dc22cfc00112c6 0x27841a28123017a))) (q (q (w 0xc940c283391a16 0x66c04340bd919a 0x276422088b1064a 0x102c7668791017a) (w 0x23340b1815f1bea 0x1e7452d88291126 0x2ccc26f84f109c2 0x291c40c88111406)) (q (w 0x167c29d818513f2 0x4b447680df0672 0x3bfc4b1895108b2 0xcdc00089df0916) (w 0xa047d040bd8182 0x20045af85d107f2 0x18240e282b3184e 0x284a096c9170247)))) (q (q (q (w 0xcec7778b331126 0x964100433788b2 0x2a943a2806b04be 0x8022cfca9506b2) (w 0x7144588bc104fe 0x6045d9464b9386 0xce416081d50c96 0x29cc40c81f30f9a)) (q (w 0x23b42b1859e8583 0xcdc160c9e10582 0xc045af828d0d72 0x25f40ce82b3055e) (w 0x23344e181c5122e 0x233409689d909fa 0x3bfc4b1847109fa 0x44db89c30916))) (q (q (w 0x11c40918952825b 0x21ea091c703122e 0x1ae416089831eae 0x6745af82af051a) (w 0x25f40e2891708b2 0xc044e1812313b2 0xb062a18a808247 0x17541c08769167d)) (q (w 0x309c14a832d047a 0x1c0c0e28459055e 0x258c09183378602 0x38bc2458eff1386) (w 0x44db812d1386 0x42c0358aa48247 0x6644be812d952a 0x35c06f88ed0b3f))))) (q (q (q (q (w 0x270c4b189b70246 0x132470c41238002 0x1e464af81911682 0x1e440e283370565) (w 0x23b42bd848b08e2 0xcde22c84ef17a6 0x175441583810ed1 0xcb4220823d0b16)) (q (w 0x39044ec82951162 0x254c15982af184e 0x62c2778703038a 0x23b44af88cd062a) (w 0x15ec19b80d701be 0x3bfc4b184710246 0x2f44e180c10916 0xc9415941238002))) (q (q (w 0x2c24569864a866f 0x2242ea464b922e 0x29c0c380a90702 0x4b45a0806b0c96) (w 0x25f419b88cd0332 0x36644ec8c270566 0x137c0e282af0d72 0x23b2044c0011386)) (q (w 0x36644ec8089082a 0xc0458486b90486 0xcec48b82b3055e 0xcdc46684fb09be) (w 0x277c00089c3038a 0x18242e840898002 0xb0423c40a78c72 0x372452d89f915ae)))) (q (q (q (w 0xdb43ea87d71406 0x1164325818704f6 0xc0419d8337119a 0x309c05389d90566) (w 0x277c04489c3038a 0x19143cd40898002 0x157c2aa89030a32 0x1d240e282af1eee)) (q (w 0x254404480a993c2 0x277c2458eff12c6 0x2ac2044c0011386 0xe042e8847507da) (w 0x309c7bb8fbb0e2e 0xcdc46684f10566 0x191c10e42c1838a 0x14e416089e087db))) (q (q (w 0x13c40c58a470a5e 0x3bfc22c8337119a 0x2244db81c50916 0x22600089df1386) (w 0x20ac2ea8a5b1701 0x11046f4858b0c42 0x390405388b113b2 0x23340c584f1184e)) (q (w 0x872160c1c5066e 0x1164160441596f2 0x406b859f136e 0x277c04480df11da) (w 0x258c05e89c30246 0x22625780c10002 0x9ec1b68f570fa9 0x29c4ec864b030e))))))) (q (q (q (q (q (q (w 0x35c1598c270602 0xcdc46684590b3e 0x2f619d89c3038a 0x2f447680df0281) (w 0x122c77f89630152 0x308c20a40a99386 0x8241298b091aae 0x5e46fc40bd840a)) (q (w 0x2a945a080650226 0x35c0bc8a468247 0x48c0358111022a 0x442091c97d0a72) (w 0x5065528b4100ca 0x59c0b48fa50e89 0xacc08881151612 0x278437c814100d6))) (q (q (w 0x245c4be84590246 0x71419b88cd09e2 0x26dc26484f10c5e 0x11c419b88cd0152) (w 0x122c77f896308b2 0x2c22054c9c3038a 0x2a2091c2b31cf2 0x1b4436689df0d32)) (q (w 0x30404484af0002 0x2a607388608113 0x28ea060ca670e19 0x4820a0c06501da) (w 0x20f46be412189de 0x19441041699012 0x62c42e42c180d6 0x13ee5af82b2882b)))) (q (q (q (w 0x2ca220ac4f10829 0xacc18e8c330246 0x167e6b585c68247 0x2f60e28abd0179) (w 0x383a317c1d50409 0x2bd44f3464b8da2 0x88433d47919dde 0xec40ec87ca8f9b)) (q (w 0xa540de821c9003 0x1772402c2ad0566 0x3c7a42ec65703ae 0x94c0f3492d8c52) (w 0x300c0d9862e84a7 0x252a317c4591136 0x11d2044c0010112 0x63444f483b9076))) (q (q (w 0x28ee3538f1092a7 0x314a533c66b0e89 0x110c5204a739a6a 0x1ac032837e9483) (w 0x25f430480bd014e 0x146c5ce40bd838a 0x15542af890294f3 0x2a562b88bae9503)) (q (w 0x20ea558c4d50a51 0x14647c2483b870e 0x296c76e4abd8a12 0x1164777889b1022) (w 0x16e41c384af0daa 0x11ec15085c695a7 0x1b5452d8a010d66 0x6cc0d2847c8543))))) (q (q (q (q (w 0x75410081a58792 0x198c66a80571ada 0x1fac42183c3077e 0x13e42738ad30542) (w 0xe1c1d480c10b72 0x1b5422c8689095e 0x11f600089810112 0x35b40ea81a50409)) (q (w 0xefc3318cd500ae 0xa843f588430786 0x11642dc8ad30752 0xe1c25780890daa) (w 0xa861698962834b 0x30427c84e70349 0x260436a8459095e 0x44f086ef08fa))) (q (q (w 0x224187874b05c6 0x183a060c0011386 0x216c24c8a570756 0x20fc5008a031572) (w 0x170c06480d1106e 0x13e456986a70c96 0x1b5422c83870f76 0x2ae473741a58c46)) (q (w 0x11f636a8bc909fa 0x22418789810349 0x205c42741a58002 0x1a7c35087c91102) (w 0x183e311830f0daa 0x192e4038e3f1161 0x35c441885f033a 0x280442d864a8d13)))) (q (q (q (w 0x40ce83870b86 0x2e2435386230daa 0x183c0d280d70d12 0x1b5422c847d119a) (w 0x44ec86230112 0x270c06081a5895e 0x3c92060c00113be 0xea4659447d81da)) (q (w 0x245c549812c8c1f 0x1b843c5464b81de 0x16742c9864a8d13 0x1a244768e95033a) (w 0x1bbc22c8bc3119a 0x1a2600089df0112 0x5d41658eaf161d 0xd5c2b180ef0332))) (q (q (w 0x4e401b8be48f17 0xefc1e184330ce6 0x1b545c4870d08e6 0x282c52d83a9061e) (w 0x3bbc40a87ef1022 0x8c40ab447388b2 0x7545d6820100fe 0x1a9c49385df0ca2)) (q (w 0x15422efc3a90dda 0x39a41b686550cae 0x1dc458818104f6 0x11ec2a8c3810062) (w 0x2d2c386847309ce 0x16742c985df1f2a 0x2f24466819d0842 0x296c505884710be)))))) (q (q (q (q (q (w 0x2064408881503e6 0x3a4777806b038e 0x1b5422c80d71276 0x22418789171302) (w 0x1d2c3c588ed13b2 0x2a922efc0010dca 0x3b4403581fb1cfe 0x5f43ca47bb8216)) (q (w 0x3a0c2d487ba906f 0x2242ef8837119a 0x43a5878b11da 0xcbc2cc87f28b53) (w 0x9ec21f82cb078a 0x2a94458829b0302 0x166602b806b00da 0x20dc466819d0216))) (q (q (w 0x4476830f0752 0x177c2fa81c11dd2 0x276404489170b52 0x2784000874b0f16) (w 0x44ef80c10d12 0x16742c98a928183 0x65448b810f025a 0x406082a0825b)) (q (w 0x1acc42140c18112 0xcbc35387908b27 0x75442382cf124e 0x116477789ef102a) (w 0x2a22cec6530dc2 0x12bc06040a981da 0x16a63728bd28183 0xa8406b80ef11da)))) (q (q (q (w 0x177e27784ad08b2 0x2954476853b1a3d 0x3a2c4158843172a 0x270c344c4ad070e) (w 0x1d4436a85df0542 0x26dc04489df061e 0x1db2359c0010182 0x82474580570fd6)) (q (w 0xa1c7cc81c10702 0x12b400089170bea 0x177c150876d8c12 0x26dc3a8830f0d66) (w 0x1b5400089df0eaa 0x2c4a060c0c10112 0x177e5e981850d3e 0x14e44c18b3113f1))) (q (q (w 0x14ec2ef46b389de 0x22041ff876a8bbf 0xd8401d89830082 0x13bc18786d508b2) (w 0x1e4629d8e448ed7 0x1aca3f9c18d1bd1 0x1ace18786d50ed6 0x28e23b5cdf70edd)) (q (w 0xffa427c6d5019e 0x11ec24c8cd51bea 0x296c5018ac5105e 0x2db43f587e90fde) (w 0x11641c3843b0752 0x2221ffc5b90daa 0x64430e488385a6 0x295e02b83e093df))))) (q (q (q (q (w 0x18ca56bc1c70401 0x1a9c70146338eb6 0x211c44989a48eb7 0x23b257ac8151666) (w 0x2c3e06b80ef1896 0x2d0a58dc901136d 0xe742cd8a111f32 0x6747838a9314fe)) (q (w 0x1ef434a4a11824a 0x24bc508858d0b22 0x2b2c16587bb03f2 0xa6c092810f0186) (w 0x2c6c032806d154a 0x67430e891708e2 0x203a0fcc8ed136e 0x1b42c8c8b104f6))) (q (q (w 0x7e44ec810b00ae 0x2c3c5e188cd033a 0x277c37789b708b2 0x248409c41f98002) (w 0x296c5798493074a 0x374446888f09ce 0x2a6c2a68a2d01b2 0x1b5422c81f91896)) (q (w 0x277c18789810182 0xa8437080010112 0x170a09cc0010112 0xe1c569877f0e0a) (w 0x204450086d50b72 0x1eba0fcc4591dde 0xb1c14385e1168e 0x81410481d503ba)))) (q (q (q (w 0x7e44e18609038e 0xea47778815108e 0x448b84590dca 0x2d242a841f981ae) (w 0x296c505885f08f6 0x205427c84e703e6 0x3bbc51288191022 0x260436a845908e6)) (q (w 0x45e188cd061e 0x1fe03f8a1a88e7 0x1cf455b85550b1a 0x194449345518e7e) (w 0x1bb435385510dca 0x67470c884708e6 0x20dc77788cd102a 0x27640d289c3038e))) (q (q (w 0x245c044845903f2 0x3bc47680e901ae 0x304000893b00d6 0x4e44f089b713be) (w 0x158c7ce41a58002 0x11ce48088cc83f3 0x16360008551906e 0x18761c388411729)) (q (w 0x3e6434a84490739 0xea430e89c30c7a 0x2a9414d82cd03f6 0x163402b806b00ca) (w 0x245c2fa8471050e 0x163600081f911da 0x16622a8c55111d9 0xc3c2a880650752))))))))) (q (q (q (q (q (q (q (q (w 0x44ec88ed0112 0x7e44ef80890b1a 0x44db813913c2 0x1f1209cc1a50182) (w 0x4e415041a586a2 0xa8209cc0010112 0x35c2ef88ed01de 0xc3c00086d508b2)) (q (w 0x1aca2a8c4ef0112 0x48617189e10242 0x4344876d1385 0xc3c00086d50542) (w 0x1ed22c6c5510112 0x36406e83890eba 0x14ec2ef8e8b14c6 0x272c2c588ed1056))) (q (q (w 0x83410f818d04f6 0x260422c85f5023e 0x15ec26484ef122e 0x276421d84710916) (w 0x276421d8ba50542 0x1b542a881210b1a 0x4860008089061e 0x15464c18a2b1771)) (q (w 0x16362fa820d1395 0x277c06081210271 0x11242da40c18002 0x30625780c08243) (w 0x4e637086531a45 0x23322ccc7a916f5 0x4e2096c0cf025a 0x4b423d8803158a)))) (q (q (q (w 0xe1c36a845901de 0x4b600089d913c2 0xd0409c8bcd1bb1 0x276409688ed0a9a) (w 0x26dc3a4874d13c2 0x4b600080c10112 0xe1c22c8e8507c1 0x3bc09cc5390dc2)) (q (w 0x27843a3860a8bbf 0x13242de80010bbe 0x177e238848b0af6 0x22422c85b90ed5) (w 0x23b429d861d870e 0x409680c10bbe 0x15c06b862e8bbf 0xe1c22c83e10272))) (q (q (w 0x15ec26485390dc2 0xffa09cc4710916 0x27843a389d90dca 0xad409685df0272) (w 0x4b600080c10112 0x1cba09cce191681 0x220c4b143e18d4e 0x279a096c001025a)) (q (w 0x178435381d51ec6 0xea45628a29124e 0x390445843ff8ca6 0x194c1ff88591cd2) (w 0x27643a489e105c6 0x177e07780010e9a 0xb8c1d48af50925 0x302a317c9d913c2))))) (q (q (q (q (w 0xd0431780d71be2 0x27642ef88ed0a9a 0x1d243a682e313c2 0x2e3a2efc00108b2) (w 0x47c3b7818d087a 0x14e422c80ef109e 0x47e00085df136e 0x13b44498be90c35)) (q (w 0x1dbc5308b3309be 0xc0c64d86390752 0xd043a983010616 0x1c9c4c081850076) (w 0x26dc22c85390dc2 0x132408f88ed0c37 0x11c424580010bbe 0x296414d8420823f))) (q (q (w 0x37d2210c0ef0322 0x1084476853b1b86 0x276421d8ba5119a 0x132408f89e10e8e) (w 0x122c23885df136e 0xf0a08fc00108b2 0x47c150401b8036 0x4b404480c11386)) (q (w 0x3bc4af411f8002 0x102c1288d12825b 0x1e7444981630e62 0x27e41f188191666) (w 0x14e422c8c4917a6 0x1b841a081851936 0xf8e322890284a3 0x102e142827f0439)))) (q (q (q (w 0x23b2210c2a71135 0x22e44f0854d0c96 0x67428e852f122e 0x108621080888bbf) (w 0x192e04486d51465 0x1b5455786af0551 0x1086210864a8d13 0x192e28485191205)) (q (w 0x33c46685df0541 0x1a92359c0010d5f 0x61c47688b1050a 0x804133836d02b6) (w 0x233418686890366 0x15c19785b10a3a 0xefc1e182cf085e 0x1dc456287ef172a))) (q (q (w 0x2034401880903e6 0x1b5422c838708f6 0x35c2978001122e 0x1a220adc6b3091e) (w 0xe3c0db847b1556 0x37406c83c90eca 0xc3452e85450a96 0x66446688b111da)) (q (w 0x11640bc819d0342 0xe3e00089810daa 0xa84000815b136d 0x26dc21086b3071e) (w 0x408f80c10112 0x278466482a082b7 0x14ec47680c10a72 0x224000852f023e)))))) (q (q (q (q (q (w 0x2e20adc15b071f 0x338205cc15901de 0x57c2668503054e 0x2e447683410302) (w 0x1dd402f82d312c6 0xeac1d280570eae 0x1fbc5a683bf078e 0x20543ce8a5b1402)) (q (w 0x27844fc88191022 0x1b540f4845905c6 0x3240ad89810e06 0xe1c2d8842f01a2) (w 0x23340ce80c10a3a 0x47c4db8089019e 0x265415040c98002 0x233406089170192))) (q (q (w 0x44db8089019e 0x116452b80b88193 0x11641f08dee8173 0x27e459988931022) (w 0x2e44768341070e 0x27841698963070e 0x346000808905c6 0x281407480811275)) (q (w 0xa840ce851d122e 0x158c2af85551206 0x33c46680c901a2 0x26dc0ad80c10112) (w 0x280c52140c98002 0x11641c3847b1006 0x56c06480890daa 0x34652b810a8193)))) (q (q (q (w 0x6740ad845905c6 0x35c1c380cf119a 0x404489b70192 0x37c50289628757) (w 0x35c48b87fd11da 0x33c46683ab033a 0x44db80c10112 0xbac23d43ab8192)) (q (w 0x1b541718459070e 0xeac0ad808907c3 0x155432489028843 0x147445c8a230abe) (w 0x19ea266c9170bea 0x2764312865104da 0x25d43db83c9068e 0x47408d84030abe))) (q (q (w 0x142428c81431206 0x1d843b28ea509be 0x1a245ca81b7059e 0x1dc43cb8ac510be) (w 0x11ec40688031012 0x260436a8459070e 0x87c10686f90756 0x36406e89170bea)) (q (w 0x23340be8089061a 0x47c06480d7099a 0x1084060821711da 0x2241508001136e) (w 0xc2c12840c98002 0x64447682518076 0x278442788cd1302 0x108613d8dde8757))))) (q (q (q (q (w 0x64447682a50075 0x3aac4f0884f119a 0x56c30e80c88a07 0x30435780888193) (w 0x29c20adc001136e 0xb0c16386471aee 0x15344f08c87156e 0x24ec476806b038e)) (q (w 0x14bc48b896301de 0x2762161c9c305a6 0x137c2cec5cf0b3a 0x296c23d84790702) (w 0x11644f08eef1022 0x29ac752461d8002 0x1be42fa8c87041a 0x258c29789170c3a))) (q (q (w 0x47c04486d50002 0x30400080c91386 0x2240ad82c305a6 0x406080c9023e) (w 0x33c2ef88cc82b7 0x36642248d208587 0xe0c61c4127824e 0x194c3f48859077e)) (q (w 0x10bc09389d907fe 0x270c4c087030b62 0x5d2093c00113c2 0x2b6c345892f0856) (w 0x16c630486390886 0x200c2d883ff13b1 0x142428c84791206 0x150c476812709be)))) (q (q (q (w 0x11644f085490a9a 0x429789c3122e 0x50c5348478824f 0xc340be815d09be) (w 0x83446688ed1d4a 0x17d44ca81f9190e 0x14bc48b86d50df2 0x1534526415d81ae)) (q (w 0xb0c0ae89e1024e 0x436a845912c6 0xb4c247849101ae 0x32408f808902b6) (w 0x49e00089b70182 0x56e6cc86b5014d 0x5761a086530e69 0x1c742af855507c5))) (q (q (w 0x5744f086f9132a 0x14741d4815b13b2 0x26dc48b80cf119a 0x321a0aec00112c6) (w 0x376c4f08ab71502 0x31444ec86450c8e 0x11ec26f838102b6 0x296c48b845917b6)) (q (w 0x27e459988931022 0x2ccc423889302ba 0x71c37289f9102a 0x1b54077893b11da) (w 0x5760008963136e 0x23341c0851d0b39 0x278417180cf0172 0x44db8963042e))))))) (q (q (q (q (q (q (w 0xe042e7862e8173 0x2e45ed847b09be 0xb8c4fc881114b6 0x26dc36a8459042e) (w 0x167205cc00112c6 0x14740ce80d10702 0x258c22c80cf119a 0x2762068c6e10002)) (q (w 0x137c1c085cf1bb6 0x224c0688bdb08f6 0x27e44088b3314b6 0x436a84590dc2) (w 0x137c3728bda81a3 0x191c466871d019e 0x278437c85f5099a 0x57405c88ed01a2))) (q (q (w 0x258c4db89170daa 0x70401e40b98002 0x34631c8d9702b6 0x18ba0aec27b14ed) (w 0xbac23c42178e4e 0x137c28e88cd019e 0x1164370821701a2 0x85e00089170daa)) (q (w 0x280c161c6e51881 0x33c26f84791006 0x133432388cd0e3a 0x85c4f086f90bea) (w 0x11644b180b901ae 0x44db89170daa 0x47c044812705a6 0x406080c91386)))) (q (q (q (w 0x4b2093c38f0173 0x1ee210bc9630916 0x21e410e84350486 0x1bb437e89d90c8e) (w 0x26043908a870e4a 0x35c28142eb922e 0x137c52383eb071f 0xc04185830305d6)) (q (w 0x61401d83411936 0x213c466821711da 0x122c23887270dc2 0x30404486d508b2) (w 0x15ec06489c3023e 0x85e00081270172 0x29640e086bd014d 0xf8e0778f9b0b1a))) (q (q (w 0x24ec12c806b15ad 0x2c942fa8ea103ba 0x15ca1f5c917064e 0x1c843238511156e) (w 0xf8c37c83eb14e2 0x2cf446643eb922e 0x27841f188ed07d6 0x11642458963042e)) (q (w 0x47c48b80c10112 0x15ec00080c91386 0x1a3205cc1270172 0x30618f8b2511ea) (w 0x30469488f51ce9 0x2e2060c6090c72 0x2a205cc08905a6 0x32603688fd02d6))))) (q (q (q (q (w 0xea47b5875b0925 0x19fa08fc6e10ca6 0x15c463b412786d6 0x2c94390416b8ad2) (w 0x6ac0538912842f 0x125c06b89a4814f 0x1b845018ac51452 0x1cfc2138c8686d7)) (q (w 0x97c16743e38df2 0xffe372892687d7 0x2a22213c4d51205 0x196451d44358cb6) (w 0xd14398872f0cb6 0x270c2fd89d8891f 0x24a430089ae8923 0x13364158580892f))) (q (q (w 0x140e0a280731851 0xf22c6c5d71385 0x2b6201ec6b50d2e 0x190410e459d8382) (w 0x18761a8821c8bbf 0x3a82119c2830465 0x18be59283270cce 0x1d0232dc6690d15)) (q (w 0x3a8455b8665084e 0x29c439086410c7e 0x109e3a386f9122e 0x1a2648889750c95) (w 0x24c21a8c3511f4d 0x53a357c94b05be 0xfec5c146b3847e 0x1c9437e83ec8e6b)))) (q (q (q (w 0x1cd21f6cb250e42 0xbbc194473587c6 0x87432487248eb7 0x1bb438e475d964a) (w 0x1db632a8f3c8ed7 0xd5c0778fb91715 0x1ebe2b28ef28eeb 0x2a23dac4c30f8d)) (q (w 0x1d244ba40a981de 0x1eee3708f128f6f 0x3b6a3dec5fb1de1 0x1b5c6aa47c58e9a) (w 0x1dce36187728f8f 0x2c12053c1b1014d 0x15bc68341b186ea 0x1fa61b88b5286eb))) (q (q (w 0x310a3fec6e51a45 0x1b0c6e8480f8bde 0x21e636f8a84906f 0x1e12441c6df1425) (w 0x1b7c7ba478586e2 0x22e63628baa9137 0xd7217fcb5f05fd 0x1b3c736435d833a)) (q (w 0x24463658baa9203 0x21723bfc4af0efd 0x3514402485d8dce 0x18be3a3862e900b) (w 0x3a2a490c1851891 0x1b8456e49278d9a 0x257e3728f529253 0x336240fc6e9103d)))))) (q (q (q (q (q (w 0x12b451c49758db2 0x26961498faa932b 0x30f2006c00d0141 0x184449640a1841a) (w 0x272e3088f64925b 0x1db2400c0e11001 0x30cc0f8476d8c26 0x28163728e0493f3)) (q (w 0x3a8a508c6db1821 0x1b7c2c74a138322 0x92636882488b1f 0x21a519c5f11ed9) (w 0x12cc75d4087864a 0x47e2f8811e9473 0x302251dc74d1481 0x17ac0f54a418dd2))) (q (q (w 0x3260c980c883d7 0x2da2521c17b1801 0xc945474a4d8d8a 0x387c0028d6694af) (w 0x1c8c35f84870b9a 0xacc29182ad0d72 0x17ac3fe4a5d864a 0xd7628e835c8ffb)) (q (w 0x2a2a4bac4bd12e9 0xf540064a69835e 0x28610980a0801b 0x322109c6cb09a5) (w 0x17e452640c981de 0x293616c896689a7 0x177a535c38717c1 0x2c9439087250dfa)))) (q (q (q (w 0x29de1ce85d68bbf 0xb42542c54d1bb5 0x155c36942d18d72 0x82414389d88da7) (w 0x6cc4e1806b0bce 0xa6c1548697154a 0x1dc4409828d0d7a 0x20341ab8f9b14b2)) (q (w 0x213c59c830d13c2 0x11c44db812d119a 0x1b5448b84590916 0x273405c85e51296) (w 0x240a096c0ef0d5e 0x142428c86d30b62 0x17c44ec8d990e9a 0x6642f589c3007a))) (q (q (w 0x179448b80ef025a 0xf64e686af0172 0x389410e8b251a09 0x346a096c747034a) (w 0x245c74687470182 0x252c01e82a08183 0x15341f0894a807b 0x69601e88ed13c2)) (q (w 0xc2c26f861b05d5 0x326c65383010606 0x27344db81850076 0xd042a682e30daa) (w 0x23b44f081a51386 0x173a146c94b007a 0x11e423d84df0702 0x1d34161881114b6))))) (q (q (q (q (w 0x1abc2a686d508b2 0x23b44f081a51386 0x696146894b007a 0x15340d2811f13b1) (w 0xf4476845913c2 0x27342f580b8834b 0x1dba175c6af051b 0x116474684df17b2)) (q (w 0xbac4e181a50daa 0xf447689b70a76 0x17c44ec403d9296 0x1abc05c803d05d7) (w 0x17ac4e1403d939a 0xbac3a4868907c3 0x1abc05c81a5007a 0x2dfc397403d939a))) (q (q (w 0x291c41480d71452 0x13c40c58e210d32 0x116455988cd132a 0x278429c82e3007a) (w 0x3c9c0d2c963136e 0x6941468f268b63 0x56c51d864a851b 0x16c448b81c50f42)) (q (w 0x258c01e828d1386 0x17c405c428d834a 0x27640d289cd1e4e 0x78c49841a5851a) (w 0x4f449488ec851b 0x200c4668a031452 0x270c3688a6b132a 0x122c16c8931017a)))) (q (q (q (w 0x69401e845908e2 0x276209ec9e1136e 0x11644db813d1be6 0x4f64f081a50676) (w 0x2e40d2c0bd07c1 0x2e417585b1939a 0x273409e8f270c37 0x133c750413d807a)) (q (w 0x9c43a38917084e 0x133e6568a70884f 0x1a264e186d11aa1 0x2d5446681cb09e2) (w 0xc8c559853b030a 0xa4c52c887d11da 0x24c479381e3136e 0x4f401e891708b2))) (q (q (w 0x13c429d86888da7 0x233447682f50316 0xa4c5598c4f1276 0x3c9c36981e3136e) (w 0x4f401e84591262 0xf64e6803d0c36 0xf209ec12902e5 0xb6411c403d895e)) (q (w 0xd14134836c8c37 0x1043c287610682 0x2d1452381f31452 0x13c418088351052) (w 0x3340638e210316 0x2acc14988cd055a 0x273401e8459056a 0x78c25685391302)))))))) (q (q (q (q (q (q (w 0x26dc4f082e30d5e 0xc7464440419262 0x21f406b85a884d3 0x23b44668b7309e2) (w 0x11646278ab30526 0x16a648b84ad0d5e 0x1a262b8835914cd 0x24c402085a903c5)) (q (w 0x3a1c5b989be8083 0x4322d4c9170526 0x1044db46d380ce 0x1e164e585c28083) (w 0x3cba020cf270081 0x157c2aa896b002a 0x11c4245838e909f 0x9b43dc438f936e))) (q (q (w 0x2c24402492984ea 0x23b409c8eaa900b 0x27841c782510756 0x13244db8981139a) (w 0xf8209cc4710916 0x33c46681390182 0x273402080b9007a 0x3040d2894a8183)) (q (w 0xbac4e680410172 0x3064e680410172 0x173c0ad802f1275 0x245c2f589c301a2) (w 0x2e4150874d0a3a 0x30406788cd139a 0x2e4175803d0082 0xf64a58041139a)))) (q (q (q (w 0xbac01e85b10081 0x12bc4e680410172 0x235430088e4807b 0x2e635e82ca8083) (w 0x16742fa40c181de 0x17cc00040d198f2 0x6ea01ec03d0273 0x8720adc2b518b6)) (q (w 0x25220d2cb091956 0x119c5cc42518c0a 0xeae37d8972871f 0x167637c896f1445) (w 0x34022d8c33f1b81 0x5ba300c5090a32 0xe4c2ea416f946e 0x147c48148d58c8a))) (q (q (w 0x147c4c4496b8a1a 0x15346dd496f8a1a 0x11146804995985e 0x85e2918216937f) (w 0xf74008801506f1 0x121a51bc3990726 0x2c698801506fa 0x3b4a51dc3dd0022)) (q (w 0x1f8c0ed4a67873e 0x2a2e06b8c3e950f 0x2ddc4c2807b14cd 0x2aa24c2c52302ae) (w 0x147c7c24a678c5e 0x1e0406a4a938a1a 0x23fa06ac3710eae 0xb844db47578326))))) (q (q (q (q (w 0x2be04a80ae8f03 0x3a72555c06b1581 0x541ee837d06f2 0x286422480110016) (w 0x131c28a85b51dae 0x18845ee4aaf8e9a 0x2b4e0f282ce9583 0xa3256bc6bf0591)) (q (w 0x222a146c94b084e 0xbc4360488b8092 0x3a342ce85bb0652 0x1be42b9850d08ca) (w 0x1904118869085e3 0x1c8410b82f08653 0x15cc5c1850d0cce 0x106c19442178df2))) (q (q (w 0x834107835a85e3 0x75406b8eb48ae7 0x28da56cc2c90596 0x173e6cd85cf0df6) (w 0x25cc56dc3f90911 0x85a4b9c6f91446 0xbc45804217956e 0x388a178c6651d42)) (q (w 0x30143314a238ae2 0xea45018ac5092a 0x2324170894095bb 0x1a3410e48c99376) (w 0x1ad437e869711ea 0x28ea346c6090c72 0x1a5e50c8a210c7e 0x325a37ec515098e)))) (q (q (q (w 0x28ee28a84c718da 0x2fb435f8c59073d 0xe7e28a84c71c52 0xee6216888b0771) (w 0xe7e1e5839f1475 0xf541e5809d0771 0xee634685ce813b 0x10b628a84651c51)) (q (w 0x16ac20e8a171c51 0xb0a2e7c55f098e 0xf741be468d88ae 0x2adc2aa8bb487bb) (w 0x365c31f823d1a02 0x180437c89050e42 0x3b8c0d246018f6e 0x38e4511861c9117))) (q (q (w 0x10dc27a858a8c3b 0x234466488bc9447 0x148c4b788d10ae2 0x23e410b893692df) (w 0x16143c68a60842f 0x8723c6c4b50db6 0x1aa41b54a3b8506 0x1aa408f436b978e)) (q (w 0x184085411f9466 0x148c48a8e3a9467 0x19541d78a3c922b 0x25e64bc894895eb) (w 0x1752582c19b1229 0x3ebc24a4b0f8d76 0x2cc616183a90d5a 0x1cc24ffc9ff0585)))))) (q (q (w 0x1f84282434b8696 0x1dbc598845f0f4e 0x4b2282cac51406 0x22840b588bd0192) (w 0x2a4236412d9f36 0x6bc00481ad11fa 0x4b64b7859d025a 0x117c3d4889b0ff1)) (q (w 0x280c3b78b310d52 0x5ae5148ce3158a 0x4b63a38d590259 0x253c3a3859d042d) (w 0x244c4028948835b 0x42f 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,66527433515093),(1,1769950938648330244),(5,119860593524869),(6,8191286701821508419719),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(13,99135754527522178591924229),(18,515044718053547161499015979150),(22,108313439240333),(26,1720444884228005950),(29,572010483016966175),(30,16979255381),(32,8412471989218493407262),(37,113260906135695),(42,64685132155621040228204679),(63,544759510126030430561476165765),(64,544759511306622051278887469189),(67,76473413518672111051473053),(68,6235476935654773530676),(70,1376309),(73,556749474090244277097970156648469169831942),(78,39549036099434466484229870976018645137),(80,9408979010355669123247),(81,549707643026093256057979797638),(82,675614717338959900),(83,1139536611148849264),(84,87421308928054),(85,262463237744553761983627837444),(87,62870046294216368882516103),(92,124807321936022),(93,824254950418931862),(94,1139543212245295273),(96,124807321936031),(98,4685981957011764920358),(100,626464157034196879279943458870),(101,972895731307430022),(104,347128061958816313223491405722987395055668),(105,8191345248616664244371),(106,3099179116718851145732),(114,972895731307700358),(124,959367336615452819),(125,968373436358566035),(140,389300641935207681905832873525591345864708),(143,572019281391976535),(144,77380144799410672119685280),(145,77380661434346622783234212),(147,111225344855152482161500193),(149,986386185466331283),(150,347130055983312058716930379610362824851472),(153,4868370107317572902643869789896850),(156,8120885333),(157,116556286402649),(158,67103463518288104782012566),(160,1013428674756862087),(173,9371770247693405970558),(174,38387564160297588515667985),(180,12581201933008072376356),(181,4605276766547192064081634741801235684874698792),(183,4422035766125953499335997233741966),(187,13614260143428863828028),(196,648584323548848157),(210,77380587498728999716487330),(211,14315123785353289572356),(212,10846928735012546469894),(214,344405802861167255136256545286644195311668),(216,32039670540121858879045636),(220,10773132750418941878276),(221,1143997327339405366),(228,1843241),(232,1026915284316102788),(233,1026919682631049348),(237,11953940565911115702276),(241,1490985),(242,95668787273862),(243,100067236438150),(245,886464203772179343909956427813),(248,1144014922814079126),(249,3547457),(250,13577312602189103489072),(252,1153061707440382111),(261,1769972931565568044),(264,32154452287398636290799854303080767508897197293600),(265,309519165702428384635591819296),(267,9335133460876455968820),(269,1148557008301703358),(270,102266259734690),(273,14020088501504192159789),(275,107598678058756990325727277),(279,1153060604975915181),(281,72845455265533977341075592),(283,139654017433774),(284,1376296),(291,86441664311034065799340054),(292,7221379649562506723196548432937037),(296,1080962874736451636),(297,100067437764742),(298,77380144857966262831538351),(299,299617157098880736327050657830),(308,16980074677),(312,1148557009375109293),(315,13208400242012188352550),(326,9408979020800022478900),(327,126035017979635242799374362),(335,262460819745340580137078677510),(336,12214796341),(352,1135000024628928636),(353,1540282755513507922),(360,1130507972356915350),(362,12215287849),(369,17046626391),(373,16107110505),(374,126035017979635242799349786),(376,633902378470253115977607078050),(378,125906229543045),(381,124258908332187),(382,53199193144132843315757192),(383,77075699505508196780597405),(388,14020088509750529450013),(404,77380587593335930254500013),(405,1135011022027194523),(411,139100368961693),(418,14093884494344268242975),(419,1148557009174143198),(421,14093884489946221633567),(424,1148522919883980959),(430,1139534412930949277),(432,4686035998007800537158),(437,8377581007811196144948183487414359),(439,80273342496835),(440,67),(441,118760477474949),(442,77078356138419626764943519),(443,125906363785385),(444,887298196832829572),(445,896305396087570564),(446,950348591616016516),(447,124804368744580),(455,7859114703555652665491),(456,13503584177088541343790),(461,125358554316997),(462,116561924366468),(463,5132046385739881882798719635538041),(464,125358554259588),(469,77380587588826833874542796),(473,1013428677844263047),(474,14362984647),(475,13826056326),(476,5192923332063693573856379245240482),(478,13577312605488242499632),(484,15053020595190753755202),(486,923326993851793540),(488,106390084249006641502658592),(489,932334193106534532),(491,77078319244940828349309135),(492,986377388634980484),(493,13208422764408774393894),(494,65894242622850078675615876),(496,15301804137),(497,1153061709319626942),(501,1076464776828543126),(502,77380587539282836839481501),(509,131957436039342),(511,1612349146718290007),(517,837766848812695697),(518,9445881521098123239623),(520,562209947727087625842204203496954823041094),(522,34155881083313711586361373),(523,124825649582289029129879566),(528,13577312604388730871825),(531,9408979020801029611640),(534,139103322202325),(538,21103786620225480697445307646606786604),(566,9408663734191356371094),(567,13208400242012188205126),(569,1013392388658233372),(571,12544200349672429617172),(574,1134994527406293116),(575,2352999702199755993894608833871892),(583,2341919588871502902098812046483449289775921500833964130335),(584,131956697137257),(586,12617996333166656798742),(587,8412724196295184293984),(589,9408812373322977894598),(600,107601076428255733926944872),(614,15348127970173423124560),(615,9445881522749269713084),(617,448172077617814169398119465048),(637,815247201072857245),(640,2150173130585465956269840052797468),(641,3166850113202627106908418604445470220431294481),(642,309054618177018262266036559974011136523292498320490524),(680,314474553190431071833931874359),(697,105015575683230),(698,1144037465621446814),(700,1376377),(710,8707908145667604676708),(711,115465624213973144286511142),(712,43526015519615456113254408),(713,108505593847455487841943602),(716,89162190343223924555874370),(718,1153061709319733421),(719,19275915559573569943653939897115901988),(724,1148543811343261816),(728,14093884496544902553647),(733,1868003),(741,1008926177124515936),(743,9445881507354093723855),(748,628946386445513113324024627374),(751,77380587593326032367927453),(762,9408663730893022838934),(766,1724912746170286112),(768,633902378470253125874755231828),(775,1612358493171130455),(780,14020088513050675290157),(781,1376311),(782,77380661380295180246335647),(783,1711436585663037499),(791,77078356138405333248000157),(793,277331515939669825596911108140),(794,13429788193594314162220),(795,13429788191944442740780),(805,1139534415615606904),(806,138554573168781),(807,1135037413527748780),(813,77380144848956864553672879),(817,196819360079910),(822,139654017376430),(823,14430150852),(836,1148555357825917087),(838,1540347077346394199),(843,633901773564562911247472435406),(850,824253300950188191),(855,12080971896),(857,8744603462786767626394),(873,972865490509766789),(894,77380587593330433837408462),(920,1720444884026638398),(921,1589840494832894014),(922,9445881522748598501550),(939,76472675441733133778788497),(940,106389936675054051691593757),(941,860291444757594268),(942,633901772789696058665725083805),(943,93394131665628081068408852),(944,1823994134176776196),(945,77380144848943670346776751),(946,1842008532686258180),(947,945855437886111891),(948,126035128795223068785541180),(949,1153060608667254907),(950,34156249986663390040768556),(951,1540284405183602770),(952,3547445),(953,14020097521899533074524),(954,77078245453455433305161887),(957,7261652348774667755361664387317798),(958,103367843595034403728408646),(959,454914145738465302),(960,15033172021),(961,8264902508340929019956),(962,3969690555134157295794631275832247299990831150),(964,11806488197315359408159),(965,1148549861475803295),(966,299612925157463746132130185248),(967,999917878961954963),(968,12986944727638820446239),(969,3416349),(970,37782141979261094703915037),(971,3547421),(972,13208620922792378695750),(973,1153060608667254963),(974,3547423),(975,3350817),(976,1031427681043259561),(978,3350821),(980,3252519),(982,3350823),(983,1148538315932745878),(984,14352044320389790793794),(985,14499618272979467206722),(986,122060220833975),(987,1148557009375469775),(988,1842030525603495980),(989,1720444884026613847),(990,1603343596529541197),(992,32519705020853701596584455240803633361169395597356),(993,999917878961766535),(994,9335137996365679403184),(995,14093884498194371297374),(996,14020088513050473963580),(997,2109588502523850108951231763628054),(998,111225344864161882049978405),(999,3252537),(1000,14794766178158820032578),(1001,111230030337156604477898832),(1007,17614096554156082120619037040904036358),(1010,3219781),(1011,3252549),(1012,1918587496001439842308),(1014,1153060607123431581),(1015,3481929),(1016,3514697),(1017,34156139369260889183813649),(1018,14942340130748496445506),(1019,126035018123768025208995866),(1020,14610298737421724516418),(1021,8191327264457878585478),(1022,196819964174423),(1023,80273342496875),(1024,31435318328795583142617095),(1026,1139510223205376162),(1027,1657393389933207569),(1029,1026919676791791668),(1031,13577375661930943709232),(1033,104465886945415),(1035,3449189),(1037,1026900988382969956),(1038,954843394345042004),(1039,108211478896878474066583559),(1040,1134987379439861884),(1041,13577312604388730732561),(1042,9297839136966555172918),(1043,1143994578694602878),(1048,3514721),(1049,13208945181965146439718),(1051,13872514559911377379416),(1052,99135754550050072937676868),(1053,2353026940507877405003854155259986),(1054,3481957),(1056,13245230667667914391560),(1058,3449191),(1059,3481959),(1061,123157517115488),(1062,1080944183911415920),(1063,9408852910117267865652),(1066,963850593599782998),(1070,13208377720715113586735),(1071,3481969),(1072,819735405523927094),(1073,37782510954693660795961382),(1074,1008886589873487968),(1075,810728206269186100),(1078,3088753),(1079,77078356066365883635130549),(1083,657604719426961424),(1084,4686036006804832895024),(1086,9408663735841026490518),(1087,544999332895186966),(1089,1720444885033427006),(1092,100617462079638),(1093,77380587593326032837787810),(1101,1720444884831969359),(1102,2535588435190149223542019976560672),(1105,1031448572636463213),(1110,10883889788148015767558),(1115,633902378470293655521213210786),(1116,114852565098913881561800796),(1119,247751485518824757307973573270849391861814),(1124,1008899233720246368),(1130,9335083949870810767524),(1133,13826056359),(1134,711649014467035166),(1140,1148518522441531542),(1145,8892344050210917433480),(1146,1085469776657326242),(1147,104466155495590),(1149,14161453220),(1151,626464157218677832465725497489),(1152,1711436585126035509),(1153,119860593524856),(1158,139103322169557),(1160,14020088513050473963612),(1162,626473226597592426628607377565),(1167,631424986754706913484176875670),(1168,38386973837479377283309590),(1169,887309742778802308),(1170,87970997739653),(1171,126035128817741066922393660),(1172,1842034377115516977),(1173,9408979010355668967581),(1174,309519165997544756919495245870),(1175,860288145685758111),(1178,1148557009375428781),(1181,100615448461432),(1187,1693419988130267224),(1192,1491011),(1193,810727104273874977),(1199,15237479032577959059494),(1205,1139532216055480440),(1209,633902378470248623924932444373),(1210,563016481458921557),(1211,77380587588826834210062549),(1212,9408920403078715703326),(1213,140204578349212),(1214,125906229469331),(1215,9408663734191759048854),(1217,14020097521899197399100),(1218,626470203840253964546456395921),(1219,118761551708229),(1220,981897982155915292),(1221,125358553636981),(1226,945889557857612048679974461462),(1234,77380661434346622716108958),(1241,12987016787982040137816),(1247,68010121088617062100770900),(1253,279807395833728110513388732462),(1255,123705862897680),(1257,107598678058756989453492260),(1259,77077212143019243320033425),(1266,972895731307823254),(1267,1720444884832100414),(1268,8265105215405815439414),(1269,1008923978503233625),(1270,76473782525628768177332277),(1271,761195758737342597),(1272,104465887043734),(1273,287228688692356065496769150996),(1274,14093884498194169839678),(1275,14093884498192558907423),(1276,139650259132566),(1277,779213455983091866),(1278,7708157486397560813708492415868996),(1279,115465033918152339146596414),(1280,3416421),(1281,3383639),(1282,272378244330078866032745299990),(1283,28413003779751312214900744),(1284,14093884498192760234015),(1285,3416445),(1286,14056855885013754445856),(1287,2535603292888878138225496202870816),(1288,299616552193190518949981863958),(1289,67103500285674912744685718),(1290,12215287929),(1291,1153061708313116883),(1292,139102919524565),(1293,66498963579883554308505740),(1294,75325607182385),(1295,8302039248048467902494),(1296,9445872506202152960213),(1297,12986944725439058542621),(1298,4280059004100794302484),(1299,140202162692255),(1300,3383679),(1301,3137917),(1302,38388006981251043833643039),(1303,83021986971678),(1304,12617964806318856790047),(1305,87970997739655),(1306,314474553190503138225203937360),(1307,1031444175731146949),(1308,4169401061505434837074),(1309,8892168410377017901201),(1310,13208400242012188352582),(1311,3137913),(1312,29319845722928921511911455),(1313,389300641935232441916208542080267184160785),(1314,7261830582517546871675697781604358),(1315,2393564522011669832017055712542742),(1316,3137889),(1317,572019281593294880),(1318,139650191573033),(1319,1135026966690889852),(1320,534844504167757660019835174942),(1321,2941271),(1322,1148518521434792086),(1323,139100368904339),(1324,1148518522240098454),(1325,3416405),(1326,139102516584605),(1327,9335137996365948010692),(1328,2393564522011669832017055712854048),(1329,240188780625111996147993804832),(1330,14130642861308592652320),(1331,633902378470253114877692625053),(1332,77077913330979720920457388),(1333,12544240882069076066324),(1334,123709488251039),(1335,314474553264177512983009214495),(1336,1153061709319864508),(1337,77380661380303426583543967),(1338,1720444884831944759),(1339,71335183677954199131553924),(1340,1013431426018943096),(1341,1026943868463816800),(1342,3121511),(1343,8191070527389791600782),(1344,1148541615004549240),(1345,4103816276144165773997616754870209056508084256),(1346,1720444884227907615),(1347,14315123807345938309124),(1348,262470492037476332793191841836),(1349,100609542119447),(1350,968374537145360519),(1351,12617949331),(1352,120960776331477),(1353,9335047913926496256052),(1354,1148540514217484408),(1355,59848580340445931772117127),(1356,9445872513898734067869),(1357,1720444885033213983),(1358,1139529467276443805),(1359,88521223110686),(1360,12617965749),(1361,105015844151461),(1362,80273342496888),(1363,9445872508950931939516),(1364,9445872508949925167261),(1365,92918531563640),(1366,3121529),(1367,1139543211977121952),(1368,8265145769249046364316),(1369,139100503318685),(1370,855784546259771542),(1371,1148522920622260386),(1372,3514709),(1373,88517128732700),(1374,9335065932723052249140),(1375,3449209),(1376,1031448570488528965),(1377,8302007728899599098006),(1378,3383655),(1379,2941285),(1380,14093884494344268505150),(1381,116010759012502),(1382,13171506750565831458854),(1383,1139534415481462938),(1384,77380587521269540660576461),(1385,7010587002410225549446),(1386,14093884496545103724606),(1387,116011228913830),(1388,57430728741722128812539991),(1389,1067474072463122637),(1390,124828343185237705302409303),(1391,77380661434328480908484770),(1392,103367622126017478889357334),(1393,38388007003775639376035900),(1394,37783396443447944108728380),(1395,14020097521897922011165),(1396,14020520860264573075516),(1397,103065538353158300222816316),(1398,954863183070961718),(1399,103915929854108),(1400,812155164661241028682101424198),(1401,3449175),(1402,108203214796074645866602575),(1403,115759001083088888255889478),(1404,3449161),(1405,257520848090868998546137546760),(1406,257520848017082022251433558024),(1407,257520848090868998546271764488),(1408,1153061709319880926),(1409,15532626932808569896968),(1410,626473226597592426628607352977),(1411,15975389308679251820561),(1412,1139514621721690274),(1413,9482765981703577444516),(1414,118761685434515),(1415,1062975420302393508),(1416,15385147574505182036028),(1417,2535603292888472296343975930331168),(1418,2535603292888472287334577115463712),(1419,63145550647122476797166260155119534116),(1420,12282405028),(1421,707147613997039712),(1422,2793801),(1423,1139531116677685405),(1424,1441255788768526368),(1425,12148162621),(1426,1139514621251829917),(1427,2576168112700238546999185020272672),(1428,77380661434346623051677854),(1429,1032474637598514425730978979908),(1430,1013429776952729720),(1431,1126024165750956215),(1432,59489890123403844432558743189734211624),(1433,3514711),(1434,126035128804232467466305562),(1435,1139534965237235890),(1436,102762273731957281459183645),(1437,1026920232789540996),(1440,87421308928120),(1443,1148555905367113890),(1444,14020088513050675388461),(1446,12544240884268300673106),(1447,7708157486397560741648699153154068),(1448,1026920776303419446),(1450,103366375415972),(1451,810727104274112564),(1452,257520848017082022251299340296),(1453,2535603292888287801877792377241620),(1454,940942028867007175288410374204),(1455,851279847053607069),(1456,2292184663456931934276724996833312),(1457,2292179711696774792755625400336416),(1458,257520848017082022251433852960),(1459,34155881083315910609518624),(1461,8458230324885248585012813404741700),(1462,99136086627472197265522758),(1463,9408830389920510238877),(1464,1585320401323098129),(1465,12148162733),(1466,6641530481409864146996),(1467,8117414157133615865989),(1469,119687567288493311217205314),(1470,841834289141892124979080306756),(1473,1153061709319880894),(1474,6715317457704702353462),(1475,1612355193830686758),(1477,9408965508355497320607),(1478,62870636653085369849487502),(1480,240188780625143531241661005846),(1481,1031445275444158597),(1482,196823789379671),(1483,1126024165952250003),(1485,594278926303732229409510375560),(1487,38387564128771290807140383),(1488,14093884491595489198127),(1489,8892267485169968095374),(1491,15385107032211924221988),(1492,1135007172124975158),(1494,77078245444448234050519202),(1496,53199193175658590463164552),(1497,11806425148020893155345),(1498,77380661380303427791585442),(1499,1135012121605980316),(1500,14093884498192760496183),(1501,534854476883373740126638669841),(1502,117661972242521),(1503,118761685950660),(1505,4612235505416387600413),(1506,124825649627329423986966550),(1507,1720444884832100446),(1508,102763306749625409194074141),(1509,2150128559605231334346751075393563),(1510,3137895),(1511,139650795937950),(1512,3121509),(1514,972895730301067411),(1515,881516070503235678486193799188),(1519,188573022871590),(1521,2393581854380998068496594586877974),(1522,272378243961112456061486678038),(1523,109413689344135),(1524,38387490355314592152240172),(1525,13208400238712243929126),(1526,1139534415280120004),(1527,9408852906269715611798),(1528,7785350250207089180806),(1529,118758464290951),(1530,118759538180231),(1531,972877037261029509),(1532,38388006855147505353941023),(1533,13208422764408774393926),(1534,77380144799408473029337248),(1535,855784546461163688),(1539,13208400242012188237862),(1542,1080962875139153972),(1543,119688268305299409180672066),(1545,9408979014206442307691),(1546,38388007003775639510253630),(1547,66497561474192870334038068),(1549,1013431976379195542),(1550,138552693170293),(1551,9445872513900143747260),(1553,124807187701924),(1554,99136086640982995006267400),(1555,15235195044),(1557,4686035992510107934751),(1558,9408852906269715513494),(1559,1720444884831887391),(1560,1144019321397559454),(1561,1482915),(1562,1135011021691650204),(1564,500916249433740747871160036878566971506754),(1565,1139534415280120018),(1567,100615380787239),(1570,972894631594369157),(1573,38388006855147505152417814),(1574,38388006850629059836379167),(1575,140200014946463),(1579,139650191056927),(1581,100617462030469),(1582,8855464076159304409142),(1583,1026907584580100126),(1584,1026920778719633462),(1585,1026937271394050132),(1586,98966516506685),(1587,63777589254200074196631684),(1588,138553766912117),(1589,77380144799411771899838671),(1590,9408924968811891458255),(1591,7859263343234412232836),(1592,8117540287060575830148),(1593,125356406153333),(1594,1026919679208005684),(1597,299617157098894249324284608529),(1598,62644331958875087762681958859585224774),(1599,6493974569610130817105),(1600,77078245444444381531070519),(1601,88512699531280),(1602,99136086640987944151187464),(1603,1153061709319749822),(1605,14093884494344469831742),(1606,1139540462862303411),(1607,1130522268155822230),(1608,106389051208818866430148639),(1609,9335178527112722612397),(1610,1657386792460812336),(1612,2576175540340474259280834415018016),(1613,314472436869243447634991497248),(1614,102762974748767778006278212),(1615,106390158035981287140098077),(1616,9297726534879094947892),(1617,106389051204313617334009887),(1618,1080994217999442092),(1620,9408843898520101027960),(1623,1004420928095117432),(1624,62870636594536924620849285),(1625,1612358493171130438),(1626,1657386792460812368),(1627,115758115495227372037423126),(1628,14020097521898996146236),(1629,1711506404651393116),(1630,1711436585662906427),(1631,14093884496544902029359),(1632,107603142224867673034735652),(1633,307042983687519092713074475052),(1634,3925099953606785422212565201455916912747094048),(1635,1148557009375576286),(1636,9445881522747390484639),(1637,13134604256868827963428),(1638,1148557009375445182),(1639,1139542110049312935),(1640,126034354072504369630814285),(1641,114861087508177387602452557),(1642,13208400238713250177031),(1643,13208400238713451716655),(1645,13208400238713250766927),(1646,9445881522746920722591),(1647,13134604257418583777348),(1650,13208400238713451503623),(1651,138550679928953),(1652,8228216230858358964254),(1654,108312969494662),(1655,1026940575633997924),(1656,1612355194434920486),(1657,12752183459),(1658,7932955736241568268447),(1659,972895727079120967),(1660,107600485893723258083909700),(1661,36574359997423613681319968),(1662,13134604256868827963460),(1663,1720444884563640379),(1664,981901280825409620),(1665,76473007712839731984638121),(1666,9445881522748665594029),(1667,77078356138423475055640735),(1668,62871780364728737918419079),(1669,1148557009375428796),(1670,2271899778577775274351287710793772),(1672,981902380337037398),(1674,1148548762098712766),(1675,77078356138423475190014114),(1676,102763306875729497698246724),(1677,1139532215585316984),(1678,76473265944715673285705885),(1679,106390084249006641569767455),(1681,13208400242012188352599),(1682,1026939476592181380),(1683,125358822826131),(1685,633901773896662832675353378978),(1686,2576175539736011349473519827648544),(1687,1612353545368780879),(1689,8412697201091874013390),(1691,14093884496544365264951),(1692,1148536114761842847),(1693,487779811128841545717303738376),(1694,111225787599528250737033264),(1695,12987503176741796118560),(1696,1080987069898653895),(1697,972894630118334624),(1699,16845807780),(1700,9297978721614351212598),(1702,8458074323888559693652228924153924),(1703,76171182140337893424562309),(1704,2352999702804366491168061698342932),(1705,9445881522748598763726),(1706,14093884498194169970782),(1708,9445881522748665798861),(1709,72845455265533977341075596),(1711,9445818464107209556049),(1712,13023973341919015845950),(1713,631424986680919934991791931550),(1714,13134644787616005505101),(1715,130307430326404),(1716,7261974183562103962291632886898720),(1718,13208400238713250652239),(1719,14462814868921438027822),(1721,106389051190798420002734111),(1722,118209782366374),(1724,1148538315999994054),(1725,59156568563266547544185103954687098884),(1726,13134604255219358924836),(1727,846786653429897554816791928851),(1728,2535600813381616266739538607964192),(1729,16040648838),(1730,981886983952621719),(1731,2454463750953809599533818548191264),(1732,9445818464103182475345),(1733,14757638469841737367558),(1734,12986944728738331623441),(1735,12987052816779059044381),(1736,104465885880343),(1738,107603142224867673034489892),(1739,9335178533710866424028),(1740,9335178533710396661980),(1742,1693419988264583256),(1743,118761685704864),(1744,100617462005910),(1745,103371385356380809277882438),(1746,120960977641668),(1747,792729753027379335),(1748,118761685516447),(1749,1693419988264484949),(1750,8302007728900404330633),(1751,1715941285406056510),(1752,1842030525804879918),(1753,124825428221364543198642231),(1754,1697905443869442070),(1756,7748811437892340124226825084403774),(1758,1540282755513507862),(1759,29319919527920164950769686),(1762,292183169190877665041144496160),(1763,999917878962176183),(1764,15237582624165078949967),(1765,314474553264218049226603929629),(1766,76472749260214831644762166),(1767,309514329740854972839673200669),(1769,118757994406021),(1770,14496825479),(1771,29319919509905216350322720),(1772,1720444884227964990),(1773,1720444884227964959),(1774,1720444884227989535),(1776,2454458795566616722231602266636319),(1777,1032498818955718821412696948821),(1778,9482765963555997745204),(1779,6752080356857969647703),(1781,8892375604550803300525),(1782,855784546461139112),(1786,12986944725439730024479),(1789,8458066897759923964227587458506773),(1790,104465886863399),(1791,307042983687519092713074475045),(1792,945889557857517473087799877654),(1795,77075773323981097345474647),(1797,123709823836373),(1798,61149051897978828111922237476950573104),(1800,7969961830873688367239),(1801,12544240887017348177940),(1802,2393564522011669845528404686012438),(1803,309520676712101926535528972310),(1805,8191327264458147479686),(1806,108314513285254),(1809,9445881516150320652447),(1810,77380661294709194334920854),(1812,123709823819986),(1814,14315015698960621871108),(1815,125906699329705),(1816,8302034753247350358097),(1818,9445881516150522241214),(1819,14020097521899197399069),(1822,972895731106570390),(1823,92919471194257),(1824,92919404085393),(1825,118761551708365),(1827,13208945181965146669126),(1828,1720444885033271351),(1829,86871083065377),(1830,1013428677710028996),(1832,999917878962176135),(1833,9335137996365948010660),(1834,972895731106242695),(1835,139102651064477),(1836,12138502600934768312408),(1837,1153060607929000124),(1838,1130525566757953671),(1839,118209647952019),(1840,13872496543863466139736),(1841,120960776315027),(1842,123709554827400),(1843,1153061706366836926),(1844,1657386792662138897),(1845,999919528296767623),(1848,314470019017617729175188652064),(1849,72845344589573134576918664),(1851,15638233129),(1853,14765711573),(1854,999919528296767638),(1855,100616455241875),(1856,8265145769249180598430),(1857,123709554925718),(1859,125906363785349),(1862,1148557009375502556),(1864,14966907047),(1865,123709554942102),(1866,123709555138719),(1867,959366236768223379),(1868,981889732597473426),(1869,116011228913814),(1871,1148557009039925461),(1872,77380661434355418943291554),(1874,77380587633858430155210914),(1876,12986944728738331615249),(1878,1013431976379072695),(1880,54708505568580830419976277),(1881,1445725307562287135),(1882,3726665689638652657686),(1883,309521886338924840862032855069),(1886,972895731106496695),(1887,35394955179117357827672437754220576856),(1888,1148541614467629239),(1889,107598678058756990325923876),(1890,100617260703879),(1891,99135939067030406135652422),(1892,77077802650529023699435670),(1893,14093884498193632993367),(1894,123314344747336099095494722),(1896,100616656650375),(1898,62870599741582824055120008),(1900,9445872508950931800237),(1903,633901773527669423098173849757),(1904,1148557008368713906),(1905,9445872508950931742893),(1906,10846928735012546469897),(1907,9297726534876007923742),(1911,1540279456911474710),(1914,118761685516435),(1915,1144031963700273247),(1916,299617157098894243276903415839),(1917,139650191532151),(1918,131956697145449),(1919,14362787959),(1921,981897982155816976),(1922,215421516141055859897210675204),(1924,13577312602188096593959),(1925,14020088513050675216429),(1926,972894629648474259),(1927,999917878961578119),(1930,2576128491667288936085707345477676),(1931,1153061708313116795),(1932,12986944728738331992096),(1933,119311306784854),(1934,519972560685230351203679064875734239903775),(1936,12101532535099063140420),(1939,1843368),(1941,2150175606465360032561456914800686),(1942,8264708851355110244382),(1944,972895729294246024),(1945,6678423985497584156700),(1947,1026921332502495364),(1951,8191327264456335212694),(1953,104465886920863),(1957,10773132750418941878293),(1959,14020088509751603454037),(1960,14020097521899197530172),(1962,15385039471619571621970),(1966,4686036005155767066711),(1967,106390158035981836896362576),(1968,118758598508689),(1969,100616455315519),(1971,2454463750954141672455091759284256),(1972,2535603292888878156238794932265042),(1973,314473646385372383421888348230),(1975,13826056335),(1977,54708505568580830420017237),(1980,59157785507842766644410556735099084832),(1981,111225861386504544165945392),(1982,13577312604388730732585),(1983,14647106653327127003140),(1984,14020088509751603486811),(1985,1720444885033427038),(1986,981897982156111924),(1987,99135754586078870158024774),(1988,106389051190801168849281056),(1989,2292174755704676234238832587186220),(1990,933444573054567718107344601165),(1992,7748766872050815147557787527594046),(1993,1085493419445690537),(1995,990910679572619397),(1996,1085493417432424617),(1998,1153061707239055519),(2000,70125519875978382674305188),(2004,9445881522744773222562),(2007,7261830582517546858164898899492887),(2008,7231862353554427674757),(2009,123615801299341883471872004),(2010,139650191573113)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2733669 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f8624489230221 0x284a4b7c0ef1c81 0x52406983d301da 0x2e6c056841b00ee) (w 0x261476a809904fe 0x148c457806d0eae 0x244c46588eb031a 0x22d2069c1790af6)) (q (w 0x52645e889712de 0x8da3abc0c91c81 0x1b45d18ed50136 0x228211bc68f032e) (w 0x1d5a347c8d90eae 0x1eb459848cb8a46 0x7a44ae89138792 0x26165628a0306e2))) (q (q (w 0x15ec245816b0359 0x12c4489416b83d2 0xb0a0d6c37103d2 0x1b6c0d684b18d3a) (w 0x12c625886ea835b 0xabc0d68a0110d6 0x2b144c2816b0526 0xdc42bc86db1406)) (q (w 0x10c478c82e105b6 0x12d42c284df0b12 0x30bc1c8416b82b2 0x2ccc423889307fe) (w 0x1ecc429876f102a 0x30cc40289bd0486 0x1a6c34e8c730d8a 0x5ac43486eb0d32)))) (q (q (q (w 0x3c641b885790db6 0x12d42c484310876 0xf4381850482d7 0x297446341ad83d2) (w 0x21a43758c730d8a 0x1b6c0b584e5035a 0x16142c482db0af2 0x182c103416b896a)) (q (w 0x85c036827f03ba 0x6b62bc8961115e 0xdc40f489451225 0x244a10bcac51406) (w 0x8340ee86a511ce 0x261410b8c33100a 0x2b14501837103d2 0x85c22f82c2842f))) (q (q (w 0x25bc4ad42179406 0x1bac36288ab11ca 0x6b40b5821710d2 0x3c6421d8431087a) (w 0x15e425a86db0b12 0x12c20b5c2e105b6 0x20a44168a03157e 0x5ae25a86db02d6)) (q (w 0x297446b8757113d 0x63417081490a46 0xb6c0c281ad8316 0x27fa0b5c57902d6) (w 0x2b5210bca031452 0x1bac34c869d15ee 0x305c1a0821710d2 0x2f41d4878d09be))))) (q (q (q (q (w 0x12d436d87030ce2 0x2522258c2e10b7a 0x375a282c96106ee 0x141467d843b0d3a) (w 0x1b6c17084b10eaf 0xb6c0b58579096a 0x85c0ea8f628963 0xa2c11b48ab92be)) (q (w 0x10bc21e889f046f 0x305c45588290b12 0xea43c684df1d1a 0x18e405e8a1511ae) (w 0x12d438186710c12 0xb843ab82e10b7a 0x12d436d82db0962 0x61405ec16b0af2))) (q (q (w 0x15e405e82db035a 0x5ae30987fc817b 0x6b630886130fa5 0x12c646b88d31009) (w 0x198c3d9824f1add 0x76a3abc16b0ffa 0x76e1e283bf003a 0xf147bc85991dc9)) (q (w 0x1ff433185b90cae 0x5ac2ccc43b0752 0x23fc45e478d86e2 0x1f4e47e88a1032e) (w 0x236446b88d31a2d 0x23f440289369157 0x1d1c4558cc91c46 0x12c414980a09157)))) (q (q (q (w 0x1e32050c8d911ae 0x21cc5008ac50fe2 0x250c375886b10d2 0x7a425a86db18e6) (w 0x1662258c53b12f2 0x21cc5008ac50fe2 0x1b14375886b10d2 0x12c4627895b12ba)) (q (w 0x7a41b884b50db6 0xb8405088ab12f2 0x2f4297853b05b6 0x313c4ad44b18af2) (w 0x2afc37586c518e6 0xb8405084b1105a 0x14bc2bc84b50db6 0x12c616d80bd0a76))) (q (q (w 0x19c43ab85b91ef1 0x16644ee478d86e2 0x2b143f888310f1a 0x21ac43488731402) (w 0x27544e386c50dd6 0x7a425a86db0962 0x14dc29c83710af2 0x12c616d80bd0a62)) (q (w 0xf9c0ed87e716f5 0xb840504599877e 0x2f429d852f0af2 0xb8445540a185b6) (w 0x9646d388608f1b 0xd6458587450732 0x7144be88050246 0x22ae37c88fd126e)))))) (q (q (q (q (q (w 0x2ad45cb82990265 0x3bc5c580c10596 0x1e3417088ab06ae 0x14bc2bc86f90142) (w 0x12c416d80bd0a76 0x1fc42cc8d868143 0x1b6c25a86eb10e6 0x10f411b88b28183)) (q (w 0x18e41d480c1085e 0x16f41b8803d0c12 0x122c77b853913aa 0x30421d89dc846f) (w 0x16f41b8803d046e 0x30629c83a913aa 0x3043648377129d 0xb6c25880a112ce))) (q (q (w 0x28605e85390af2 0x19c41d48f870ead 0x21cc3f88869158a 0xc2308d7e8183) (w 0xf1400e805f0eee 0xdc41d4881f077e 0x19ac1328b9a80bf 0xc9c5928bad04fe)) (q (w 0x392c45a8b0500da 0x236447288d30182 0x62c37c83710af6 0x195c3d48ee48183) (w 0xe143fe866316f6 0x1dd41df83c512b6 0x2b1429783710752 0x32d443987f110d2)))) (q (q (q (w 0x7a4060812d01a6 0x14c429b85390a5e 0x217c2bf81790a76 0x6340c586f910e2) (w 0xe640e38fb08183 0x1b408580e911ba 0x5e446c8e4b1da2 0x34e0c5818d0292)) (q (w 0x22843e980c913ad 0x52429180d31256 0x15e40c5818d0182 0x5e405e853b0a5e) (w 0x1b2437582db0142 0x22ca060c6db096a 0x62c0c688d11196 0x15e424580c11dee))) (q (q (w 0xb6c05080bd0a72 0x235c495894e8183 0x5242918a5d0d1e 0xb6c060818b031a) (w 0x14e429785790142 0x1baa050c0bd0a76 0x28a41b540bd8d8a 0x18144b040c190d2)) (q (w 0x34e16d895a8193 0xb0a050c5f30141 0x280c617854d0d52 0x1d244b9412d9452) (w 0x11945b741498a2a 0x1ff4394887e846f 0x183c4b042658d8a 0x3c2431287de86d7))))) (q (q (q (q (w 0x1a9442543858cf2 0x4b433188e303aa 0xb844a08805041a 0x1b6c3758869158a) (w 0x12dc36280a11212 0x15e405089af1192 0x21fa258c0a114f6 0x183c478457f8a5e)) (q (w 0xe7c37e459991d6 0x3644132439f8e9a 0x1bac4348ac50cc6 0xd0446c88e50d8a) (w 0x21a2132c6db065e 0x110c34b460f825a 0x145410b852f0b56 0x1a3e43484c70e9a))) (q (q (w 0xa4c62d8bf518e1 0x1b14639890b12b6 0x1b6c132868f0dd6 0x66426385150af2) (w 0x15e41cf84b7155e 0x7c2132c2db0962 0xb8448d894f02b6 0x15e4263814912ce)) (q (w 0x56e13282db0962 0x16641b58b951e85 0x2b1419783410e4e 0x38c41c2436b90d2) (w 0x9dc3dd83b10a5e 0x32cc6ec8af50332 0x25844ae88d90ca6 0x3a542cc42778db6)))) (q (q (q (w 0x4b413b84c70e4e 0x2b14514885f06d6 0x1b6c375886910e2 0x12dc36284c703d2) (w 0x3a5447242778a2a 0x256c25b811f0a9a 0x56c26382771382 0xdc42bc82db04ca)) (q (w 0x36620adc5f30962 0x19c405385150772 0x10b451b8bec814f 0x14543a484c70b9e) (w 0x1b6c06086ea84cb 0x29e3a680a68183 0x9d43d9862d101d 0xfc0d4829f0f4e))) (q (q (w 0xea46e48bc50bc2 0x194c3dd8ac50db6 0x6a619f83351452 0x1e0a01ac03507fd) (w 0x56c17085bd05b6 0xffa050c0a10af2 0x340c4a74275979a 0x21b40d44277898e)) (q (w 0xffc34d86150dd6 0x194c25b86db158a 0x273c1b18e0c8353 0x194c0d488591cd2) (w 0x12dc08f854d0a5e 0x2b1451480348353 0x9d44f340358ca6 0x21a437586990d36))))))) (q (q (q (q (q (q (w 0x141432981a9006a 0x99413b84b705b6 0xdc40f486db098e 0x29c28a85f305c2) (w 0x2862bc815b0142 0x56e10c82151115 0xac20d4c6b71229 0x12cc4db42158b9a)) (q (w 0x99605086ae8433 0xa3213ac539023d 0xdb213bc29d0142 0xcbc3ea8eb503da) (w 0x2fc456c8add01ae 0x10bc0f783c483db 0x20b4345895f15f2 0x1c6c2c286691052))) (q (q (w 0x7b424384df12d6 0xabc676821d0602 0x145b98269055a 0x258c79b8293000e) (w 0x9dc4f0853905b2 0x183410c88cd0316 0xea44db89171386 0x99449885f70fda)) (q (w 0x3ea40f141ef8142 0x245c0c58a4b13c2 0x28446689d91262 0x7bc05089b70fda) (w 0x7b424341ef84ca 0xbc18087190316 0xabc1568005119a 0x270c48b8f371566)))) (q (q (q (w 0x7b614980a11262 0x278429c82d912c6 0x1d1c4db89310432 0x9a605081ef04ca) (w 0x78c0508e0703d9 0x26dc49882190ea6 0x9a405081ef04ca 0x2b2424741ed9e4e)) (q (w 0x99621183fa83df 0x1adc16884a904be 0x3532134c7410e86 0x80213bc5fb070e) (w 0x70c27d827f1762 0x1b40cd800900ee 0x272421d81ac851b 0xac646d82ce835b))) (q (q (w 0x2512168c4bf1399 0xe165b9836b85c2 0x1afc487897f139a 0x257425580f717de) (w 0x27544d182d11362 0xe7e36186ea85a3 0x72c36083231845 0x1be4231829310fa)) (q (w 0x27444c98945137a 0x1b0c36386c90d8a 0x2c3ff43b9921e 0x39f475285190022) (w 0x321c37c890f0f1e 0x321c21183550ab6 0x30b42ad83470e92 0x118c26084a087f7))))) (q (q (q (q (w 0x1be445b82ce885b 0x17bc60989bc891f 0x123c0ea85dd19e2 0x1b6430a8613121e) (w 0x21cc56288311a7e 0x1b641dc8d9d10d2 0x61429780f7139a 0x95a247c56f11ce)) (q (w 0x1b641dc85ef03aa 0x1ce44e689c9059e 0x1854309848f0e8e 0x17bc0d6425781ee) (w 0x6b6438885f1392 0x243c0d68d1706d5 0x37344a241ad92ba 0x6b437582e10bde))) (q (q (w 0x3dc12b86d90772 0x6b64e6895d13aa 0x6b44d884c507f5 0x6b64ae80f713aa) (w 0x2fbc35f838512fd 0x3dc48784c5139a 0x178c53e8cba84af 0x264c1d181d509de)) (q (w 0x184c3da84a71e7e 0x1b644e880f70c2a 0x13bc73d899286d7 0x18440c28a0f09be) (w 0x14bc2b788e70c2e 0x274407b83b906d6 0xdae4e682571362 0x1b643758aad1975)))) (q (q (q (w 0x27342f984ef0d9a 0x26c41b584c31326 0xb440d689d104ae 0x6b64d1895d13aa) (w 0x185430985f30bb9 0xcbc297873084af 0x95a168c2cf1e7e 0x754396888f108a)) (q (w 0xa4c4f882cd065e 0x1b5c07b86130c2e 0xb844e64257939a 0x95e4ae8257128a) (w 0x6b21b5c38719f9 0x2c4a0d6c9a304ae 0x1ab42494257862e 0x84a1c2cd6d080e))) (q (q (w 0x1d246a9421389ee 0xbcc0a3812e8773 0x39f43908165017e 0x14242d786fb159e) (w 0x14240cc85ae828f 0x4bc0ad8a1482cb 0x2b3c73e80bf01ee 0x68422a819d02ca)) (q (w 0x14241ea85ab0b5e 0xb6c4ab412f879e 0x280467c43fb90de 0x255c43581dd0406) (w 0x1b5c16d8dab0af2 0x1a1c34283fb135a 0x3b8c0d2871d0c42 0x17fc1c382e1127e)))))) (q (q (q (q (q (w 0x366409789071342 0xf3c1ea81a108aa 0x14242d785ab0df6 0x26a2097c6c7007a) (w 0x4be097803d028e 0x35c0ad88891a55 0x26741708995127a 0x28a416d89550c02)) (q (w 0x318c37588691406 0x2ef46cc86db1316 0x115446f8905131a 0xf3c1ea81a11432) (w 0x14242d585af0df6 0x51e0a3812f02ca 0x51c4cc84651875 0xf449f412f825e))) (q (q (w 0xf440e4147927a 0x3c483815b8142 0x337a004c0130012 0xe1c66f400f9402) (w 0x59621186908027 0x696688803d1a01 0xfee20c8011076d 0x24f222ac553025d)) (q (w 0x1c72247c6c70d92 0x1a6438844b1991e 0x196439845058e1e 0x143c11b45998a7a) (w 0x17362f88f20846f 0xc4e18983071e29 0x11fa2e7c6d919f5 0x32544e445e38972)))) (q (q (q (w 0x86e2ad821a8c03 0x1c9439186f90ea5 0x28dc28984808c27 0x185e35f8e428c2b) (w 0x1282316c6bf0941 0x2552342c37b06fa 0x7c2343c957007a 0x7c64f88b73156e)) (q (w 0xea347c30d0075 0x1bc44964697861e 0x257c414469b8de6 0x9d2357cdf50a76) (w 0x150c16142758966 0xfc42ec46c988be 0x2844c745d98796 0x15947c246fb807a))) (q (q (w 0x2840a346fd8ad6 0x12cc5c84147927e 0x1c3e29d83a90876 0xb6c4304711830a) (w 0xf9e1f388388e53 0x6bc17082af11f1 0x156c1a341ab8356 0x122426f8504835f)) (q (w 0x6ae0d589168eef 0x1dda072c4c301c9 0xefa2e0c3810b82 0x1e0e6b68777874e) (w 0x307a3c6c6450ba9 0x3b223d4c6f90e8e 0x10ae0ba84250856 0x129c051842502e1))))) (q (q (q (q (w 0x1eee20c83b68147 0x10ec27782770999 0xe0c31489fc84ef 0x1f7e28b84888fa7) (w 0x19ea3f6c55b1835 0x179c32986ef02ee 0x141c2d741778c46 0x145c705467b8aa6)) (q (w 0x13140788ac2901f 0x21b616d8aa49073 0xdf41bd84c50941 0x3c9a445c1ab10df) (w 0x21dc262811500da 0x222c2ae88dd0302 0xb84433488b82f2 0x160437684df1532))) (q (q (w 0x2084514883115aa 0x36ac60a886910e6 0x2a9436b843b0c0a 0x130c4138753103a) (w 0x1294297856f0956 0x172c1be837b0952 0x6ac1ec83cd07a6 0x23744c48a2f0ce2)) (q (w 0x222c2e581850316 0x6ac1e683d307b2 0x139c386488b8916 0xd961b2888a89cf) (w 0x21be0d5855b10dd 0x12a429487391d49 0x222455989f10cde 0xb84430886701ee)))) (q (q (q (w 0xf6437c8aa505b6 0xdf41e6837b06f2 0x173a294c86f0356 0x218407b84a90a5e) (w 0xd941be837b05b6 0xf341e9886f0b96 0x208436181ab07b2 0x12e413b45298a52)) (q (w 0xf4c294890284ef 0x14a60d583d9079a 0x2a922e7c2931dc1 0xeec2e1486f85c2) (w 0x13e627c87d28777 0x207436b86c719f5 0x131426185cb154a 0xf34294882706ca))) (q (q (w 0xd960d583d907a6 0x3dc43082db1205 0xf341be837b094a 0xd940d583d907a6) (w 0x172a3e9c52f06cb 0x1a1451784c50a82 0xf4c1bd83d90952 0x1a16245837d079a)) (q (w 0x14a441387d306ca 0x13bc2c043658356 0x1f4e26f84868a53 0x3da2445c4ab0909) (w 0x194c1ff48ab8d9a 0x117c7c08492915f 0x10ec29885809167 0x1f9c1d481da9193)))))))) (q (q (q (q (q (q (q (w 0x1c242c0862916f6 0x1b0c1b787ff1172 0x21ac50586050002 0x20dc43988310fe2) (w 0x12dc36d815b1042 0xf341e983651a22 0x10ec55281ab07b2 0x20741be83790fa6)) (q (w 0xd9468886050002 0x6ac1ec83cd07a6 0x131c24247e7954a 0xde43f385cb0fff) (w 0x1814000881d06fa 0xf341e983651a22 0x1f9e55281ab07b2 0x49a3efc4c70fbd))) (q (q (w 0x72c17f41278e0e 0x1a6c67782430baa 0x49c28286210c46 0x160429b853b11ba) (w 0x172c295843b0b16 0x219c2428487098e 0xde41b7837f10de 0x1814000881d06fa)) (q (w 0x21cc418886b1416 0x1b6c41b887110be 0x1f9c3778827096e 0x3444552815b1042) (w 0xf641e683d306ca 0x440e87d30356 0xd946888aa50c0a 0xde41e983cd06fa)))) (q (q (q (w 0x32093c1ab07b2 0x1262006c5610332 0x277a0adc69f0d52 0x17320e5c03d0d9a) (w 0x11642578475163a 0x12663a4812e86df 0x1aa435386991075 0x24fa3f3c7090e0f)) (q (w 0xb6c4ab82e118b6 0x3dcc4d5483b8af2 0x25f44bf89a104e2 0x1b64149890701d2) (w 0x215245cc98d133e 0x22e614988b91d8a 0x27e2465c2931d89 0xabc0e1885501d2))) (q (q (w 0x255c170893f0526 0x3b14393857905b6 0x255c170893f0526 0x26aa468c57905b6) (w 0x230c278880509a6 0x25fc44481bd09f6 0x3a436c8293120e 0x22e44be89a71342)) (q (w 0x26b4465883b10aa 0x15e44c689eb11a2 0xb8449f82db12ae 0x3a442a4805933e) (w 0x316c48388cb0bea 0x20ee14982af037a 0x22e607480f310a9 0xed420c809d0345))))) (q (q (q (q (w 0x98c4d58a971566 0x8745518c1504c2 0xbbc2ba8ef70956 0x3b443528111065e) (w 0x241c0f080651026 0xabc0de82ad133e 0x17a441d89ad0526 0xddc4d08c5b1172)) (q (w 0x37746458cc4813b 0x20c41b685c51ad2 0x7cc5008ac51452 0x21d4435886910e6) (w 0x16e436286eb182a 0x238425f81850bd2 0x2ad405d832f1dee 0x215474b82f3043a))) (q (q (w 0x20ec4d688b9013a 0x6cc0de89a10602 0xabc62d8377055a 0x25b4483899f100a) (w 0xb8449f86d90526 0x2762bc82db12ae 0x2ef4693806510a9 0x70c0e284ab0222)) (q (w 0x24fc2bc81c31172 0xabc16d895705c2 0x255c170893f0526 0x1ffc4c643b585b6) (w 0x26840fb8acb070e 0xe040e188b9038a 0x131c1c3898c8aeb 0x28042e385750222)))) (q (q (q (w 0x17a42dc86eb10d6 0x70c4d088b90d8a 0xed458c81b3038a 0x255c170893f0db2) (w 0x27604e857905b6 0x2d6a1dac4fd1d61 0x1d7c15486ab0d62 0x13bc4f145758d9a)) (q (w 0x28044e984748d4b 0x162a355c6d114b6 0x12223afc43709e6 0x107c05647ff805e) (w 0x159c73e4805816e 0x14dc2188b909077 0x234e0c58d8691a3 0x53a090c5130241))) (q (q (w 0x136c09a40bf817e 0x23fe233848491fb 0xc6618c862b0a09 0x5460a8832b02ad) (w 0x259c0e181bb13f1 0x15e417082db129e 0x143c24141bb93c2 0x1fee2ae87fa8657)) (q (w 0x454241802918dd 0x67428b87df1baa 0x250c63a8d22920f 0x34b2485c6db0726) (w 0xfcc7c2490f8a72 0x393220dc4d50836 0x11147c243938726 0x146c04049138896)))))) (q (q (q (q (q (w 0x28ac4884081879e 0x22aa28dc6ef13ee 0x3ac43347078e0e 0x20c441f486781ea) (w 0x22ae2238f84907f 0x244622184491f09 0x28f248ac0ff1835 0x220456288170776)) (q (w 0x337a1ddc5b910f6 0x5fc45d491b8bce 0x24c634f8b109257 0x3e122fec5fd13e9) (w 0x1bf425146158c2a 0x35e473583b692db 0x25ce1a08c1492df 0x24f24bec0ff0951))) (q (q (w 0x1314263893f0002 0x217c6068678930b 0x25243028dab10e2 0x1816310893d0dae) (w 0x1c7c302844712a5 0x5c4254814b0d6e 0x5e420d842f01e2 0x12820a5c41f0832)) (q (w 0x24f220fc4630986 0x12fc25e8941121a 0x3ab450a4605828e 0x254e20c81470836) (w 0x137c21781851b0d 0x254c4a085f30c0a 0x24dc36e80f111ae 0x106c20c84a701ee)))) (q (q (q (w 0xe645df4989828e 0x219c4c48c73091e 0x10640a3841b094e 0x1be45c58a149313) (w 0x52a4cac41b083a 0x22ec22385230ea6 0x15ec0c6818b113e 0x361c4ca894f028e)) (q (w 0x17cc30284df085e 0x24dc37c8b8a8297 0x265636b86dd129e 0x26540a588391281) (w 0x51c20e84190836 0x361c20f848e8297 0x181426f842f030a 0x254c4a084190be6))) (q (q (w 0x181636c841b028e 0x52c24784c31311 0x52e0a3860511ae 0x10bc0c586d91b0d) (w 0x144445d848f09be 0x24f425d83f31f0a 0x52c55e89411526 0xb6c49b414b8be6)) (q (w 0x24fa302cdc7091f 0x31945714953883e 0x1ed42474989929e 0x24fc49e841b132b) (w 0x254a4d1c4b50976 0x141c7c28419096e 0x268c4a083f30836 0x254c25e893c92a7))))) (q (q (q (q (w 0x14404a817092a7 0x25f450a40518f76 0x135c0c288d700a2 0x106c2238f8509b6) (w 0x1b646c3817907e6 0x52c4a686c30be6 0x1464a984df085e 0x149c07884c3094d)) (q (w 0x60c1ea841911ae 0x361c028889f08a6 0x106c26f842f0af6 0x52c4a686c307e6) (w 0x1464a986d90be6 0x166c48884d70c09 0x14602889410836 0x26220b8c7c30f75))) (q (q (w 0x137c28581711af2 0x25344a985f30836 0x126a0b8c5a30296 0x303473444d7942e) (w 0x107444f84d7129e 0x5c47c2891307f6 0x17cc1f9841b0b42 0x252441b887110be)) (q (w 0x253436c895300a2 0x118c25041718296 0x11446a083d50a4e 0x1441f9841b02e2) (w 0x130c29341718296 0x5c42cd845107aa 0x1460a583f300a2 0x5e446b84d90ee9)))) (q (q (q (w 0x15ec6c38de10a56 0x19c436c86c309be 0x399c7c24171929a 0x1c3420e8f1687f7) (w 0x145c2838c651f0a 0xfcc20d84df0b42 0x14449f8001127a 0x17cc375886b1416)) (q (w 0x52c4a686c312a6 0xd5c1fd44d98db2 0x37840b888d70a1e 0x285426c89410eaa) (w 0x106c26f842f0ce2 0x52c4a686c307e6 0x24fc000893d12a6 0x22aa0b8c5f300a2))) (q (q (w 0x235c44f88bb046e 0x361c6f0818d0316 0x1b0c1f984df085e 0x449e89530db2) (w 0x25242f98051127e 0xfee0a5894d02e2 0x250220dc5071221 0x5c44a4841b07f6)) (q (w 0x14449f8001127a 0x9bc78a41718be6 0x227c5e386290cfa 0x244c4a48c0d0612) (w 0x145c283841b1176 0x1dcc1168f5f1282 0x282c514883110be 0x21ac434887310e2))))))) (q (q (q (q (q (q (w 0x253c3778ae30dd6 0x24fc000893d02e2 0x17cc36c895300a2 0x24e40a5894d0d86) (w 0x14626f842f128a 0x52e20e841909ad 0x252a0b8c33b1a6d 0x12ac240422d80a2)) (q (w 0x12dc1df426f8dd6 0x2b145148f9087f7 0x1ed450a441b8ca6 0x24fc760848e883b) (w 0x1db42ed44d78002 0x32f438686a70de2 0x21a45058ac50632 0xe8c36c86eb10d6))) (q (q (w 0x2b8c4a7893909ae 0x2b9457584750706 0x13f43618315097a 0x361c498882a89af) (w 0x250421d818b0b16 0x1b0c27e84bd09ae 0xb5448e44d7862a 0x1a2c3048f2685ab)) (q (w 0x1bb43288d9900a2 0x252c1a08ad50e62 0x3e12028c94d0c72 0x252a26cc5670ada) (w 0x25f449b45278af2 0x5c6354845702e2 0xb1635f82c50951 0xee22b3c0f71429)))) (q (q (q (w 0x2c8454143b98ab6 0x2852220c44104f6 0x1364253459b8596 0x24ac2c245a181e2) (w 0x3e1428885de8b47 0x177e47c8b251552 0x1816332856b198d 0x1ee2455c38316f9)) (q (w 0x1cc439586f7067e 0x10c442883bf081e 0x24e466186350a7a 0x12fc36b8671128a) (w 0x6e2207c7031296 0x25f43d1893705ba 0xe41d188d70ec2 0xefc010852f0a82))) (q (q (w 0x117423b8581078e 0x9242768cd108ae 0x3b0c2e1822b081e 0x28a450081471272) (w 0x21cc41887f110d2 0x1bac4358a5b193a 0x252c25f85ff0dae 0x31cc4a1880b0b72)) (q (w 0x184057422b9296 0x130c5498482815f 0x51c115893d08c6 0x236c25842499296) (w 0x1e6c50a80f7059a 0x2af422a8f850c7e 0x9244a08de5130a 0x252c0a389430bfe))))) (q (q (q (q (w 0x24442d542498ce2 0x261455e855b0932 0xb763a3894b028e 0x20b455f86d91b55) (w 0x24f425f842f0b12 0xf1e4a587471ab2 0x12c42bc8a8d076d 0x252c0a3879b01ee)) (q (w 0x253c3a3863f142a 0x25ba207c94b0492 0x51c2078f850dfa 0x103e124894f1296) (w 0x199c47c8ea51999 0x11763a386f9198e 0x166c55b873b0651 0xf1c3a382db126e))) (q (q (w 0x14bc2b788d7030a 0x252c0a386fd11f2 0x127c31f87250f36 0x51c207845d0dfa) (w 0x253c16e89410e8e 0x252c4a185ff0492 0x2d343518daa8653 0x20ac4168a5b157e)) (q (w 0xf1e25f85ff0b0a 0x235c29288bb02fe 0x51c297856f0dfa 0x103e4a584df129e) (w 0x2cac3558c9d1bfd 0x101c435843714b6 0x62c1e386eb1b0e 0x199c2ef86d91176)))) (q (q (q (w 0x24f4405840f198e 0x12fc19484df1526 0x253c3a382dd1282 0x250c2ff89390492) (w 0x19c4381894b18e6 0x14f421885808493 0x8ee11d808a85bb 0x8b62d9822d0b5d)) (q (w 0xca614d80fd0599 0x19743b78f7f0ff1 0x3e5c69243c78a72 0x154c30a8f850a26) (w 0x130c23189950ab2 0x3dc03582d4881f 0x14842d142d590ce 0x253c251896d0a5e))) (q (q (w 0x21cc51488311412 0x118c36186eb10d2 0x126626f86dd0be6 0x20b45148abf1b71) (w 0x15041a485851052 0x22ec4b6817f129e 0x12644a68e570a3e 0x1b742f984c308c6)) (q (w 0x15b420e417f89be 0xf0a1a4c8d71526 0x118c2d083a3130e 0x31921e1c0570986) (w 0x21cc3f883c30a42 0x17cc25f8ae30dd6 0xb5452888d709be 0x1b0c26184710916)))))) (q (q (q (q (q (w 0x1b741a4c349129a 0x12fc0bf43c3926e 0x5fe49b82d50786 0x130c231848301ca) (w 0x5fc69d84808787 0x3844297843d0306 0x1840248f0f113e 0x17cc02b84c308c6)) (q (w 0x25020bfc3c3097e 0x2a420bfc17f081e 0x1b5c20789410692 0x11c4245817f14a2) (w 0x5fe16a894b0986 0x201c311800f10b5 0x252a007c6cb0bd6 0x17cc4a341838ace))) (q (q (w 0x60c0bf811085ab 0x664116417f8986 0xd262898f848307 0x163a1e1c34111ad) (w 0x3d42207cdd9187e 0x1d1c6ac44998d86 0x3a941318b00893f 0x35ca131c6f90e82)) (q (w 0x1d1c13144b18862 0xd2628383488acf 0x1bbc27b86cf04ad 0x163e78d848284af) (w 0x166e5008a0b16b9 0x2022d0c5fb1cd1 0x32ca040c19d000e 0xb222d1cddb179a)))) (q (q (q (w 0xe122e1c7450d72 0x3a440e4385880a 0x262c730440581e6 0x3ada2efc6d91322) (w 0x33941e346358316 0xb0c24a838b08be 0x2bcc4228d650b8e 0x1b7c446888f1402)) (q (w 0xea42dc86cb0a72 0x6a2e3c5eb1eba 0xfc22f83c70716 0xb0c3fe84951aca) (w 0xea42e385eb0cc6 0x2bcc4468a010a72 0x16e4447884515f2 0x2114255837102d6))) (q (q (w 0x1e6467a401b911e 0x128c25386bf0746 0x1ab47d7416b81fe 0x2b1450184950926) (w 0x49e093884c878f 0x1e3224ac469166d 0x73e0e7800b072e 0x238a0f8c29303e1)) (q (w 0x23da1cbc8a90302 0x26144a545c7956e 0x252c000893e8dfb 0xf44d44725927a) (w 0xa64551472b9332 0x1e360768a328e63 0x1d123ccc74904c5 0x1ee637686a71c8e))))) (q (q (q (q (w 0x14bc2ae8ddb11ad 0x1dcc1f28ec68ff3 0x1fc44358a0b07ce 0x1b0c36b86eb10e6) (w 0x141c2898902900f 0x72e36381ca909b 0x22e210cc4b70431 0x157448a486781ee)) (q (w 0x23de0cd8b769173 0x34121b5c6d106d5 0x15ac0a549118e8e 0x244e3668f4e8297) (w 0xbc2292c5250eb9 0x1b9457a42f18e8e 0x4e36880128ebb 0x10aa05ec5f90179))) (q (q (w 0x1b44761442b8ae2 0x22be2f888ae8ae3 0xd2455c4b91155 0xfe42ec40358be2) (w 0xe16372838487f3 0x1aaa2ecc3a511a1 0x1b7c20d46ab870e 0x7c661981f08837)) (q (w 0xeea342c52f0d09 0x12cc35743bb8bd6 0x1f9e36887e68d5f 0x3420bdc17b0a05) (w 0x1b9402f40d18c12 0x7be66581ee80bf 0x140e0e08fa11f31 0x2ed2095c29b0255)))) (q (q (q (w 0x6ac55b48d1956e 0x24ae0058126922b 0x2182498c20d1869 0x254e1bd837d1d7a) (w 0x150c24c85b11259 0x282c36d86ef0a92 0x25b64348a2910d6 0x132e37884cb0e19)) (q (w 0x26424c2c55b0f31 0x10dc7c44987807a 0x100632184009313 0x11d401182d31e09) (w 0x3544523882b14b6 0x13bc256845907a2 0x88611085c48047 0xf4607580f510c9))) (q (q (w 0x1fea321c55b1ca1 0x13140cc81130092 0x1f1a3fdc0f11072 0x872203c409080e) (w 0x102635e82991f26 0x1f1e46080a1119d 0x233e2b481910279 0x16ca4cac14b0b65)) (q (w 0x27ca4d1c5af07e6 0x12bc53549c188b2 0x6847b049c788b2 0x296c5008bd69393) (w 0x4a428584dc939f 0x13760cc81148253 0x277a285c13913bd 0xb6449949d385b6))))))))) (q (q (q (q (q (q (q (q (w 0xec40708be293ab 0x3a441240e18dd2 0x27e44ebcc5b104b 0x275c4b249e3856a) (w 0x27ae4ef82db13af 0x2dcc17989310439 0x119c14b8767151e 0x2edc409882085e7)) (q (w 0xb6c4b2829318b6 0x27ac4ef891905e6 0x2fda179c50b1336 0x25923b3cc450d7e) (w 0x3ac4104813904a 0x141c714482581ea 0xbcc59d450788ca 0x12244d58395120e))) (q (q (w 0x144c30b83931cf6 0x3c9a4f5c4c71232 0x131c48c890705e6 0x27ce4dc8e7b1356) (w 0x25924fbcf271371 0x26ac2ac8dc713a6 0xbcc4d5846305e6 0x293c4f9851713ee)) (q (w 0x26e4263850713d6 0x45478682c085e7 0x12cc1c08a0693d7 0x26ac47f88ef0a76) (w 0x1d9c412882108fa 0x375408a80d700ae 0x27ac49982f3021e 0x3c34160811088fb)))) (q (q (q (w 0x27540f889648583 0x24c46f642c18582 0xabc3ff814d176e 0x275c4098293055a) (w 0xb6c23e82c112ca 0x9c47d42c193be 0x278c2bc447d988a 0x204e4ef89d312ca)) (q (w 0x85c4af8a8b15c1 0x20961d485391406 0x1b14477c53b10fd 0x25fc6508ee701ae) (w 0xa7448c88130e4e 0x130c4d589df05e6 0x25941498b730582 0x3dc0f842c193a6))) (q (q (w 0xb044cd850b1356 0xbce0cb878c8583 0x36aa160c2c119cd 0xb044ef478d8dae) (w 0x3ac2358bee8583 0x2e1c4a14813898a 0x18c4113849891ff 0x251a48cca0b1402)) (q (w 0x4b4071493384a2 0x215c1c88217057e 0x10dc3e887f50f0e 0x93c63e83850876) (w 0x117c2308cd507fe 0x1dbc570895f0d5a 0xea449e8939128a 0x36744348ac51406))))) (q (q (q (q (w 0x38e36186e5096e 0x253436186d91cb1 0x253215fc48b028e 0x1f446c54385873e) (w 0x201c32e8a75185e 0x1aa425b83a90be6 0x8b21cfc46108be 0x8b23c3c1990ac6)) (q (w 0x1f463a58121109e 0x1a2c30682870be9 0x176c31086510d22 0x115c356870b0c2a) (w 0x21fc16180d70d52 0x1b6c3a588f90752 0x12dc3618139127a 0x282c5018ac51296))) (q (q (w 0x12dc1c2886b10d2 0x15542ca85970a5e 0x319449f86db0abe 0x25340ce82db126e) (w 0x25044a5855b028e 0x252a2aac94b0be6 0x1bb4386455f8be6 0x137c39e8a0b18ca)) (q (w 0x31b4332886b033a 0x1bf43a583850fa2 0x25044a5894d0d86 0x18a43b683fe870b) (w 0x3b043fc894e8b2b 0x25344a581471d5a 0x18561ca84888c1b 0x2c9a144c2891475)))) (q (q (q (w 0x1bb61a081850a82 0x1f9e3f38bd10025 0x84e0c583150425 0x1fe621883a716c9) (w 0x14bc2ae83c313e9 0x1d121e1c94b0dae 0x213e35b84571b46 0x15bc2c4818511ad)) (q (w 0x1ac08849378a5e 0x23e4293894798ce 0x3dc26284a30f1e 0x379402882488a4f) (w 0x15ec33883c3129a 0x156c4a785590a5e 0x1b6425e8d9c80a3 0x223c55f82498d8e))) (q (q (w 0x1464a5852700a2 0x15e40cd80f71c7d 0x1d6475488bb113e 0x36744398831030a) (w 0x1444a084bf0db2 0x3e621e1c94b0d8e 0x384c23b89430702 0x82223bc94b097e)) (q (w 0x250c30480d1039a 0x22ec06681b90d56 0x1b423b810b0336 0x12fc21e857d113e) (w 0xa1c10f8a5b1296 0x2532068c8f90bea 0x162c26f84ef126a 0x15e407b85f501a2)))))) (q (q (q (q (q (w 0x20c443588f905ca 0x12fc36c8d9d10e6 0x2532068c94b0d8e 0x253c26f84ef08ba) (w 0x1504068894e8373 0x12c41e487a50786 0x21cc4188ca31312 0x12fc0c285f31b3a)) (q (w 0x24e44a280511282 0x1464a586c70db2 0x252c02885f30e49 0x13bc7b3405188e2) (w 0x9444a486d9030a 0x346028894b0d8e 0x25040ce84c51b3d 0x22ec238872501a2))) (q (q (w 0x144128894909ae 0x3464a584bd1296 0x6bc30684230771 0x184a0e6c94d1292) (w 0x19445d683270c8e 0xefc5b6880b1872 0x1fc437c893911f2 0x10ec49b887110be)) (q (w 0x94439289411292 0x3674439883108e2 0x1b1c4a684bd0db2 0x66c0aa43c39296) (w 0x4d4309889f047e 0xcbc1a783270882 0x94447c8745175a 0x162c26f86f91296)))) (q (q (q (w 0x4d64a089490876 0x98c09a87370595 0x1ebc25486bf08d6 0x56447c83c30746) (w 0x328c07b887110be 0x137c49b84b11312 0x20c44a4843b0b16 0x7344a0818510e6)) (q (w 0x21d40f988691452 0x1c9436386d91b3a 0x12f4028847104a2 0x2dd44a580d1129a) (w 0x25040c2843b0b16 0x9443928949039a 0x21a4514847100a2 0x1b646ce88731062))) (q (q (w 0x252c36380d1097a 0x14bc756894081a3 0x106c6ec8ddd0746 0x92209ac3411452) (w 0x3444a7813510d2 0x1444a482510e4a 0x252a028c94b08e2 0xcbc0b540d18492)) (q (w 0x1dd44a78c0d0836 0x66441c86b70746 0x1b642628a6d0aba 0x2b144a585ef0ce2) (w 0x1b646fe85e0826b 0x19c4606894b0bde 0x3bc74d897c82ab 0x2b14297840e82d7))))) (q (q (q (q (w 0x3bc06888691452 0x14446b894b0bde 0xef44558f8a839b 0x24bc6458599043e) (w 0x23e40b58171065e 0x296c3638939128a 0x2504438885f10d6 0x11c42f78725026a)) (q (w 0x28a43388c0d19fe 0x14446b80d110d2 0x5ae0e6894b0db2 0xe8c20d832f02a9) (w 0x3444348ac502d6 0x14446b894b0bde 0x1944734889e82ab 0x1be43ba8b8b032e))) (q (q (w 0xd5c2b782690eaa 0x217c09a8155129e 0x1c94068886910e2 0x11c44a586710bde) (w 0x34602888d701de 0x5e40cb8b570b15 0x25f435f8d38826b 0x5562b78665076e)) (q (w 0xedc3a286b712f9 0x227c04a81550856 0x6e409a817516e2 0xd5c068894901de) (w 0x14446b894f0ade 0x1b646ce88731062 0x2564a586c7097a 0x15bc3a584c50305)))) (q (q (q (w 0x4d404a8940826b 0x252402888d7129e 0x1d446c4409581a2 0x202c1158013077e) (w 0x250425f87271286 0xfe428141359296 0x23d409a86091f32 0x11c447c834d125e)) (q (w 0x2ec393866d0746 0x102447f413581de 0x4d41658f4303aa 0x2ec4a588f90746) (w 0x202c23a40bb81de 0x24bc45d8f9309e2 0x11ac63382cb13de 0x25f435f84570d76))) (q (q (w 0x3bc36388f90176 0x250425f84710e4a 0x2b143f885791296 0x21a44398a5b1402) (w 0x250425f86eb10d6 0x235c4a586c70db2 0x254068894900a2 0x3a4a04ac4710e4a)) (q (w 0x235c0778095098a 0x256238872500a2 0x12fc05dc18d1b19 0xa2c2bc41359296) (w 0x1b456941559296 0x55405980b702da 0x113403d8d5b015e 0x22ec0c88135113e))))))) (q (q (q (q (q (q (w 0x1bac43988311b1e 0x157426c8941097e 0x1b6439280950a5e 0x3bc4a586c708e2) (w 0x3444a4805111ae 0x8b2028c94b0be6 0xd204ac1950dfa 0x47c434896d066a)) (q (w 0x1b0c36c84b71b3a 0x24fc49c809518ca 0x24f40bf8147129a 0x242c13740959296) (w 0xd244478abf108a 0x14bc2b08a1f178e 0x1b0c49f86d9012a 0x9444a4894d0dde))) (q (q (w 0x5fc0a3874f181a 0x564393894b127a 0x3b2c51f8932812b 0x30344a586c3097e) (w 0x153425b8c14815f 0x250404a88d70682 0x253449f8251015e 0x252c49e817f028e)) (q (w 0x5fc25b893e812b 0x252c028893d015f 0x1b0c36c8d9d01a3 0x24f40bf8147129a) (w 0xe7a09ac94b00a2 0x21fc16186ad19aa 0x1b0c36c8939128a 0x3b920aac94b096e)))) (q (q (q (w 0xf1444f866300ba 0x16b4217844f03b6 0x1f8c26f86fd0332 0x1fd43d889830f56) (w 0x55429785430626 0x17cc1d484b7100e 0x1b0c15a8939128a 0x51c4a68a9b11ae)) (q (w 0x24f40bf893f1296 0x55632e865f00a2 0x257c3be803f073d 0x367443f88691406) (w 0x24e436c85f30752 0x1b0c49f8539128a 0x5fc0a3894d097e 0xfe4a58051127a))) (q (q (w 0x51c4a686c305a9 0x35520b5c94b097e 0x5ac4348a29007e 0x253449f86d90a72) (w 0x14449e817f028e 0x145c714403f9296 0x24f401f89411176 0x554485416d80a2)) (q (w 0x21cc3f88ac51406 0x21a451484c70902 0xc544c184df127e 0x21ac50586c302da) (w 0x25401f8941026a 0x252c0bf8147129a 0xfea04ac051127a 0x16b421785f30752))))) (q (q (q (q (w 0x12041c08095143e 0x260c26f84c70332 0x2a6c46b816d062a 0x21cc5058a290fe2) (w 0x250409a886b10d2 0x2534361893f007e 0x14449e817f028e 0x23bc46b40959296)) (q (w 0x1b0c49f80d701de 0x24f40bf8147129a 0x15e209ac94b00a2 0x12fc5b8889f1c82) (w 0x5ac43988311296 0x24f40bf813511ae 0x15f4071413580a2 0x51c4a684df127e))) (q (q (w 0x5564a5893d02fe 0x38c1c0857d077d 0x1fc409a84df090e 0x5ac2f983a910e6) (w 0x51c4a6893f097e 0x252c028893d02fe 0x1e440aa8df481c7 0x17cc6ce88731062)) (q (w 0x253436184bf0db2 0x5fc49f894b028e 0x250402880e3127a 0x4d628a879881c7) (w 0x252c26389c90af1 0x12046328ae882ab 0x195c1c0869b0fbe 0x39a41df867f03ea)))) (q (q (q (w 0x1fc442f843f04f6 0x21ac43988711416 0x24e44a482511266 0x24fc1d484c70d86) (w 0x4d44a6894b083a 0x23e404a894f0a5e 0x24f40718155113e 0x10bc578416b80a2)) (q (w 0xd2443985ab0fe2 0x1d2c2af83850dd6 0x131c49f83a902d6 0x1b0c2bd86d9083a) (w 0x38c2978135129a 0x14449e8095129e 0x252c057894b11f2 0x1f42057c051127a))) (q (q (w 0x4d6263857b0aaa 0x10bc001805b0789 0xd241e385ab0f4e 0xafc43480dd01b2) (w 0x235c6ce887f070a 0x1d2c09a87870abe 0x253c36c82b51272 0x131c057857b012a)) (q (w 0x24fc1d482e50d86 0x5fc0a3894d01a2 0x38c0aa889f1296 0x76a001c051127a) (w 0x188c31487a70fca 0x21cc63d83c70fe2 0x24cc13d843f10d2 0x227c001894904a2)))))) (q (q (q (q (q (w 0x1b0c17281550752 0x5fc49f8147129a 0xad407180af01a2 0x14449e894b0db2) (w 0x23e44a3891c8007 0x14449e800308ce 0x24f4263894b05ca 0x36d46ce405b80a2)) (q (w 0x35c04ac6d9096e 0x1b0c49f845700b6 0xc2318147129a 0x16e4a58051127a) (w 0x11b45c581d51065 0x253c297853b11ae 0x280c562803f0ede 0xea404a886901ae))) (q (q (w 0x1adc36c85f31b3a 0x1b0c49f84570d7e 0xc2318147129a 0x250425f8051127a) (w 0x1c22001c94b00b6 0xfe279858107ca 0xe4a58003091d 0x3dba028c0c70155)) (q (w 0x130433d405b884a 0xa441a182ec8157 0x1d3456840af8dee 0x38e050898681a3) (w 0x4d6544826d1a19 0x1baa0a3c56b1951 0x18520aac6db096e 0x25ec001416b8a26)))) (q (q (q (w 0x41c081876682db 0x2ce43548b148207 0x20ac52d86cd062e 0x266a0b8c4ef0b16) (w 0x79a0bfc9ab0a16 0x1aa4593418384b6 0x4a20cac539148e 0xf44cb41298aae)) (q (w 0x38745df41b98142 0x76e0dc89da839b 0x79e08080fd024d 0x26720fac3fd0c9d) (w 0x2302115c9ad0272 0x3402116c8c30272 0x27d211fcd110272 0x13dc46042518a82))) (q (q (w 0x1bec4cf425b89de 0x9be07189a084db 0x27ec2e8823d0d65 0x4f62b4813c8523) (w 0x1c1a15fc4591895 0x7ba161c6230bf6 0x1f54514895118ae 0x230a0f7c7d71402)) (q (w 0x133216ac8c1007a 0x2c5a176c4b90d56 0x188c3658a011416 0x53e47e814e8627) (w 0x193a1a1c6351179 0x1841be4349847a 0x378a030c10d0da6 0xda4011410d8bf6))))) (q (q (q (q (w 0xad44a885390aa2 0x8e27786cd0dd2 0xe664280390361 0xd3e31183870b35) (w 0x692113c2270f81 0x2c008801506ca 0xa1b2c5190a2a 0x119419541cd839a)) (q (w 0x166c2e083128657 0xa1b4ca0b0c46 0xc0449342ad855a 0xf721c2c4ef16d6) (w 0x1afc10a439f8016 0x120c3ff88fa842b 0x54008892a876f 0xf7632c8e708787))) (q (q (w 0x38521cfc011073d 0x16121f2c53109ca 0x1ec454343fb8e66 0x10765158cb88813) (w 0x16ac2d9819d0a59 0x1e22212c3d50796 0x28dc240442b84f6 0xeae1e783aa8883)) (q (w 0x2c02227cd430005 0x11762b5849b0846 0x1712236c3a7082d 0x1eea23bc6270f9a) (w 0x1e45c680ad0092 0x1124068448180b6 0x199c12a873e81a3 0x123e2b78a7284ab)))) (q (q (q (w 0x227224dc9f10005 0x25ba21cc4390c52 0xa1eac3d50aca 0x138c5894297852e) (w 0x296c45544cd8de2 0x1366550800289af 0x264a0b5c4c702d5 0x26fa281c9d10142)) (q (w 0x221c5a745138896 0x51228bc6cd101a 0x149e27e85170f2e 0xa190c3210005) (w 0xaac00141bd837a 0xabe15780028557 0xa159c2b30005 0xa4c00141c38386))) (q (q (w 0xa5614a80028527 0xa18dc31b0005 0x714001431d863a 0x74e14e81d2838b) (w 0xa192c3250005 0x2a6400143238646 0x15565aa80028a5b 0xa2abcb5f0005)) (q (w 0x313c001455f9632 0x8be11780028ac3 0xa2b4cb730005 0x2c240014579976e) (w 0x16064fc80028afb 0xa2cccadf0005 0x2224001459b90fa 0xbd617a80028b5b)))))))) (q (q (q (q (q (q (w 0xa2d9cc230005 0x3ec00145c1984e 0x171662d800281f7 0xa2f0cb6b0005) (w 0x9c400145f59a2e 0xdd61ba800284e3 0xa306cccf0005 0x397c00146159c5e)) (q (w 0x193e75f80028c4f 0xa1bbc3770005 0x3a1c00146599d62 0x19ee14e8aee8cdb) (w 0xa359cf730005 0x23a400146d39566 0x1bee6d080028def 0xa269c4d30005))) (q (q (w 0x29a400146fd934a 0x1c2668380028e0f 0xa17fc2ff0005 0x1e840014725951e) (w 0xd761ae80028e67 0xa043c0870005 0x13ec00147379e66 0x48e091800289f7)) (q (w 0xa19bc3370005 0x29740014427884e 0x1d3e52b80028e7f 0x1d6a2d4c5a90005) (w 0xa340014759853a 0x1d6e5918002851b 0xa0a8c29d02a1 0x173c001429d9196)))) (q (q (q (w 0x7c60f880028b9f 0xa0e7c1cf0005 0xb0400147679bd6 0x1dd66a380028583) (w 0xa3bec8fb0005 0xed4001447d88fa 0x40e0818002876b 0xa086c10d0005)) (q (w 0x8540014385870a 0xe1db8002842b 0x175a1dbc4c507a9 0xfc631d869507e2) (w 0x18ee050803d11bd 0xaca3c3c6bf0559 0xc6c15547898366 0x136c098431b852a))) (q (q (w 0x130423184408263 0x1b344cc884d0883 0x266226dc3cf0796 0x1c3426f84fd0882) (w 0x11061e783cb09b6 0x1b344cc8a370cdd 0x11044db84f70e1a 0x270c1e783cb0dde)) (q (w 0x27d44468a0b1972 0x12143268b0e8797 0x241c10c43cf8062 0x131c48344418956) (w 0xf6e34f83da89b7 0x213221cc4f30871 0x2834573464d8ab2 0x1814395479989ee))))) (q (q (q (q (w 0x1c323d0c64b0a2a 0x18d23d3c3150d9a 0x270a3d5c69d0d52 0x6ac4a940d381a6) (w 0x1f063778f1c8f77 0x3982110c2250441 0x159439e47cd8d8a 0x14ec75a47d18dfe)) (q (w 0xf428547e381be 0x1f9631682ae8a17 0x374a405c0f703e1 0x156c4ca48338342) (w 0x8b611688cc9073 0x55a301c6030d55 0x192c2da414f829e 0x3c46c245b597fa))) (q (q (w 0x220a17dc2fb0952 0x188c3f3441d883a 0x119c69247e78be2 0x13bc25c87e690fb) (w 0x222625c81708fcf 0xe3a44fc3250559 0x2744d4438f852e 0x119c232839e9177)) (q (w 0x1c6432d857c873f 0x1c343398bfa8cb7 0x11bc24948c18a0a 0x19541d78a03158a) (w 0x1ce445b446f8a6e 0x1d2c71a47398df2 0x232e5328dda916f 0x2e823d3c4fd0f4d)))) (q (q (q (w 0x10ec29448d7867e 0x11ac07e84a88a53 0x8e011850a81fb 0x13c40c5843b0bc5) (w 0xd9628483648bc7 0x26a2474c519154d 0x154c48148ef9b7a 0xdae1b589bc8aa7)) (q (w 0x38a247ac2db0e55 0x26a247cc2ad0d7e 0x145447c48fb85b6 0x169c6e948fd91ea) (w 0x6e41b2823b0756 0x23cc222844b0a26 0x102c04c80ad1daa 0x28431d88a500da))) (q (q (w 0xf42be8325063a 0x1cac26389c88133 0x61c04c81b99162 0xdf204cc17902fa) (w 0xc4768e630282 0x50628a84c71c52 0x19cc48d423b8e56 0xf243b2838b0b9a)) (q (w 0x151434e84610f7a 0x3bbc40f87fd0eba 0xad44a883a91b66 0x18045628a0301be) (w 0x1f6c5008af910be 0xdb43ea87d70fb2 0xd9616d89d90672 0xeae3be8c3b0e55)))))) (q (q (q (q (q (w 0xb6c4ec827b06c9 0x2fb46b38a2086cb 0xd943a6872b0a2a 0x8ec0dc83ab0386) (w 0x26416d89c30bd6 0x23f40d588bb0602 0x264263872a8133 0x284466409985b6)) (q (w 0xc9445d809905aa 0x31b4481409991fa 0x2aba11dc515093e 0xb4c04c42d58332) (w 0x120c55781a88133 0x6a60ce851d098e 0x1caa1b2c67700bd 0x2332205c099177a))) (q (q (w 0x144e180830d0352 0x12dc18681a91185 0x23e40d4c3010a26 0xc0404c840b0a2a) (w 0x15340f7842a8817 0x3a7c6cb89e113b2 0x6e46b386b70366 0x23341d58bed02fa)) (q (w 0xd740a080031c52 0x2aac26e41ef8a2a 0xeae61d846711da 0x10aa0a0c2d30281) (w 0x27844ec86991d66 0x61c74f8d9703de 0x2fb46b386b70bd6 0xc71481b9119a)))) (q (q (q (w 0xad40a082d306ba 0x6ac374840b0956 0x22ec25b89c30a2a 0x22ec25b872b0132) (w 0x98a04ccf270132 0x1d2474f86451502 0x29c79341418a2a 0x864245872b0132)) (q (w 0x122449181f0814f 0x12720dcc55f0ffe 0x35c0ea83a917be 0x270c014811115ae) (w 0x18e46b384571d4a 0x122461d867b0e26 0x2abc0ce8e5b1442 0x8ec4f0854d05c6))) (q (q (w 0xb54476874d1432 0x145405389630372 0x122c39584ab0432 0x5f421540a7922e) (w 0x2344e483ab1162 0x8e44e488b0811b 0x6e20f7c27904f6 0x23648b8515011a)) (q (w 0x23411dc4411199 0x1cac2558219122e 0x100c3c2408d8916 0x1a9c37a89c30922) (w 0x5ac00588d70d32 0x153461783451726 0x3c9c55583ab0fc2 0x1f543eb8a291402))))) (q (w 0x12241c089171302 0x30ec23284670a2a 0x27644b1848b0e56 0x1b842558219014e) (w 0x4f3 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,66527433515093),(1,990910679572586548),(4,139102583545977),(5,119860593524869),(6,1013423726283423879),(7,563012082606833681),(8,119860593524871),(9,1603340847951945813),(10,119860593524883),(11,702641815212294172),(13,115762653687054612355096663),(17,4685909891720541560860),(18,515044718053547161499015979150),(22,108313439240333),(26,1860056472676393022),(28,29962043701684232309417782947447225279153581883396),(29,572010483016966175),(30,16979255381),(31,7708187196958725059795520710180941),(32,8412471989218493407262),(37,113260906135695),(40,17613995112392062015314716584002502660),(42,64685132155621040228204679),(45,1630351),(47,59489890207579535273268610724471832592),(48,65289779514860191496683665),(63,544759510126030430561476165765),(64,1013422626704695429),(67,76473413518665513377701940),(68,6235476935654773530676),(70,6490997526141455198940310002131004),(73,556749474090244277097970156648469169831942),(74,544999332425383958),(76,1139536065151549495),(78,14362288214),(80,139102516093015),(81,4503229787093308596941964618891398),(82,675614717338959900),(83,1139543204929675351),(84,87421308928054),(85,9445746396066402181280),(87,15385156547615750807578),(92,124807321936022),(93,1585320401457315857),(94,13872496543863264813144),(95,6936696433976968110220),(96,3711995430812520371103743320195159),(98,4685981957011764920358),(100,1080963974248079414),(101,972895731307430022),(104,9335137992517187469517),(105,15302312036),(106,3099179116718851145732),(112,257521150100958470817928495111),(113,1139536058171293783),(114,118211795673222),(124,959367336615452819),(125,968361341596360756),(126,999917328065290387),(129,959349742952816692),(134,1032498816446948111641245032500),(140,389300641935207681905832873525591345864708),(143,572019281391976535),(144,77380144799408472895103136),(145,77380661434346622783094836),(147,131951194325124),(148,9224385467181551575197),(149,986388934245400723),(150,1860056470998671391),(151,9445872500154973249752),(152,995397782834741403),(153,4868370107317572902643869789896850),(154,18112881625602677411431079099358388268),(156,8120885333),(157,116556286402649),(158,77077101530108795473338518),(160,77078356084381930942120056),(163,1148540514956050552),(164,77078356133923176916386005),(165,9445881502405955821775),(167,56826376431345803499552908),(168,76170443977821177584386101),(170,1693419988130267223),(173,12618126937555850543126),(174,38387564160297588515667985),(178,77380144848943670346965168),(180,12581201933008072376356),(181,123709353992325),(182,140204578144308),(183,4422035766125953499335997233741966),(184,309514329519480530407497400349),(187,4686036006804832878640),(189,386578382959305066761281567924922548912145),(191,138552828133500),(193,105015575634054),(196,648584323548848157),(202,2576158202832879216515097276186646),(210,9335034403677772824780),(211,14315123785353289572356),(212,626466576952119173555432169525),(213,163),(214,7181353014),(215,1148557009174143191),(216,32039670540121858879045636),(220,8117540287061985345588),(221,17047003262),(222,95119098552372),(225,92919806599220),(226,125905424130100),(228,1843241),(229,7852449877),(230,7969961830873016877108),(231,76473007717344430653481012),(232,1026915284316102788),(233,1026915284114505781),(237,1080932088410931287),(241,1490985),(242,95668787273862),(243,1080982120351064196),(245,886464203772179343909956427813),(246,1139536064345866327),(247,1013428671468150833),(248,12282150964),(249,3547457),(250,1135037413527888044),(252,1153061707440382111),(261,1769972931565568044),(264,32154452287398636290799854303080767508897197293600),(265,4612194980717128253469),(266,8744788131264694026292),(267,15237582613719718486078),(268,15033114711),(269,1148557008301646014),(270,102266259734690),(272,107598678058756990325628973),(273,14020088501504192159789),(275,32519705020853701596584455240803633361169597022254),(277,1144031967324389497),(278,117661972529180),(279,1153060604707446836),(281,72845455265533977341075592),(283,1148538315798208669),(284,1376296),(285,7859042624516574076956),(287,8043744303019680432249),(291,86441664311034065799340054),(292,25233924181),(296,115457101809206639527968799),(297,100067437764742),(298,77380661420846272885686447),(299,314474552489441284032781615133),(301,954848891298914397),(305,9445881522747390787746),(306,131957435981998),(308,633902377990552206066352316566),(310,1139533865389334624),(311,1139536064412590180),(312,1148557009375043636),(314,69826572460119),(315,4612194980717128302677),(316,97025631648598417650409526),(324,1085469776657268881),(326,761194658420269108),(327,126035017979635242799374362),(328,70126147164342885387837594),(329,12282388532),(330,12550823988),(331,12013690932),(334,100616656445492),(335,262460819745340580137078677510),(336,12214796341),(341,103366039732276),(342,12617924660),(343,11946721332),(344,927850937397469334),(345,12617809972),(351,38388006855147505353744406),(352,16912449588),(353,37783101282031965873807442),(354,8191322751510859112615),(360,945851479941213921694813511790),(366,12987079838376689074255),(369,17046626391),(373,16107110505),(374,257522057127396105813544796196),(376,77078356138415229255475362),(377,10671497351),(378,125906027847732),(381,68312500144498205773054107),(382,53199193144132843315757192),(383,77075441242078467832651828),(388,14020088509750529450013),(393,126035128889807458127020068),(396,14020088508101261893661),(397,102815344336948),(398,139100906020916),(400,103915459944500),(401,139100905906228),(402,139100905775156),(404,118209782268051),(405,120411020501149),(411,139099228053556),(417,3691784822940294446786204498853942),(419,1148557009174143198),(420,1135037413527748797),(421,14093884489946221633567),(423,126035128889807458127224892),(424,1148522919883980959),(432,4686035998007800537158),(434,3992298951315569400473798934764220645841895440),(436,1032507282617142326724381155388),(437,1603406818850963541),(439,35063018147363904603947076),(440,67),(441,118760477474949),(442,77078356138419625489850420),(443,125906363686964),(444,887298196832829572),(445,896305396087570564),(446,950348591616016516),(447,124804368744580),(450,8458074321168365901035524510482484),(455,7859029134062751211572),(456,13503584177088541343790),(457,1031448024223228109),(459,1008893187614048289),(461,125358554316997),(462,116561924366468),(463,117112150016204),(464,125358554259588),(473,1013428677844263047),(474,37783396506503286492659741),(475,140202833830103),(476,9408979020254092648654),(477,115154538272372861508034641),(478,13577312605488242499632),(481,131956026753228),(483,68627358603005040340807655671644733480),(484,15053020595190753755202),(485,292676899595574607993457340355975836041245),(486,923326993851793540),(487,5111761500558051055118505458335877),(488,1008924524165496928),(489,932334193106534532),(490,140202431152343),(491,77078319244940828349309135),(492,986377388634980484),(493,1612356293946572838),(494,2576145823432560149684795973550112),(496,15301804137),(497,1153061709319626942),(498,292183169080179185646930468886),(499,12101532537847909294150),(501,1076464776828543126),(502,77380587539282836839481501),(504,77380144830940816575168676),(508,76775681921120307311411374),(509,314470019017617731374748778528),(511,1612349146718290007),(512,72845898136035275568423052),(514,954863736451006548),(515,14093884498194371059791),(516,2150183033198864486649485104529412),(518,9445881521098123239623),(519,945894395627069980082441093214),(520,562209947727087625842204203496954823041094),(522,34155881083313711586361373),(523,124825649582289029129879566),(525,15237582624166152552510),(526,4686036006804832895036),(527,122060220833990),(528,13577312604388730871825),(530,633901470742785173434417152207),(531,9408979020801029111860),(533,96718751551104801592041489),(534,1013431976379195590),(538,21103786620225480697445307646606786604),(540,309520072839514951176740634656),(551,972894630118162484),(554,9445872500154771898583),(558,77380661434343326463181007),(566,15237506052525516251150),(567,1022574139930835326979155877967),(569,1013392388658233372),(571,7464808182514804135206361469042733),(574,972894626695389236),(575,2352999702199755993894608833871892),(576,7342596869989313257617),(583,77380661380299578292846751),(584,131956697137257),(586,1139534965237276850),(587,8412724196295184293984),(588,14020097521899533074492),(589,104465886789684),(591,1148557009375371469),(600,12986944725439192760351),(613,14020088509750731038780),(614,309520072249205631669158510624),(615,9445881522749269713084),(617,309521584181328974942174904372),(619,15385107028362559897677),(620,12617965620),(621,123709353640093),(627,114852565098911131306205244),(636,940937193163764750515660562509),(637,783716505988866100),(640,2150173130585465956269840052797468),(641,558512881428783188),(642,1711436585126035516),(643,15101288661),(645,8322211925),(651,130568600618777928190623764),(653,314474553079768622890031177759),(658,77380587431177754084917405),(659,309511609325593316669022961676),(660,106390084321065885277814869),(662,9445872513898733871156),(680,314474553190431071833931874359),(681,8302039254097527931000),(682,103366375276596),(683,851275997957562420),(687,12282265652),(688,140200014766132),(691,9408979020803647176866),(692,11946795060),(696,13134550210374361849892),(697,105015575683230),(698,309512818362206001125912772628),(700,1135012121404473396),(702,1139514621251829812),(703,1004369245142442006),(704,139650258878516),(710,8707908145667604676708),(711,990909030103711830),(712,43526015519615456113254408),(713,108505593847455487841943602),(714,487305120910400206566956807824181626880044),(716,77380661434328480908329012),(717,9408663730892552978484),(718,1153061709319733421),(719,19275915559573569943653939897115901988),(720,1657386792662114321),(721,4685981957011764985887),(724,1148543811342762036),(726,100617059221556),(728,14093884496544902553647),(729,124807187562548),(730,5192923329040788670459903332319352),(733,1868003),(736,15235055668),(737,9408911456361728368806),(738,100616656429108),(739,9408681751339047633058),(741,1008926177124515936),(742,12101573067495709474884),(743,9408979012556504358964),(748,3579064714900919287830),(751,13872978480700976726100),(752,8458230301613315836432163663282228),(753,35063018169880802087903252),(762,77078356138423475189858356),(766,314474553264204520835401515040),(769,126034243351507530726842404),(770,1148557009375387855),(774,1139542110049198132),(775,1697926884413333535),(777,9335133494965008302268),(778,125906699231284),(779,118761551667379),(780,14020088513050675290157),(781,1376311),(782,77380661380295180246335647),(783,1711436585663037499),(787,118207835955252),(790,999917878962077875),(791,77078356138405333248000157),(793,277331515939669825596911108140),(794,37783433390982036238041117),(795,13429788191944442740780),(797,1139497575264215070),(801,9408852906269715611783),(805,1139534415615606904),(806,8302039257396666867832),(807,35394955179116449251730821864546304052),(812,37783396506503286962692148),(813,42041724011790268927789950927698673716),(817,196819360079910),(822,125906363392052),(823,14430150852),(829,103915594154037),(834,64985740206965421769744479),(835,1139528367697477686),(836,1148555357825917087),(838,1540347077346394199),(839,572010482547023901),(843,572025878662783007),(845,37783470270965980770877486),(850,9372080965826292457557),(853,126034354072506568855429156),(855,3837359664329566502943),(857,37783396506503287298236468),(868,1540300897656701015),(873,139100503121972),(886,38387896309796549945917471),(891,1148518521837371444),(893,100616455241780),(894,77380661434346622581719092),(899,77077913330979720786182196),(900,77078356138423473780547636),(903,4169401057653117149206),(904,508960090045538326),(914,12617670708),(916,819735405523927161),(917,139102583947384),(920,860288146155643045),(921,1031427681043161140),(922,9445881522748598501550),(923,5755951634240732643356),(924,77078356057357582922604706),(927,139102516387892),(935,139098758209588),(939,7261414632850847524486697215164482),(940,860291444220592181),(941,11945877556),(942,13208377720715315175503),(943,12987070831177165807648),(944,1823994134176776196),(945,77380144848943670346776751),(947,8892375604550803234868),(948,126035128795223068785541180),(949,1153060608667254907),(950,34156249986663390040768556),(951,1540284405183602770),(952,3547445),(953,14020097521899533074524),(954,16845668404),(955,12101532535098593370180),(957,7261652348774667755361664387317798),(958,14161313844),(959,454914145738465302),(960,15033172021),(961,886464204399440706058775552068),(963,14161510452),(964,12616892453),(965,1148549861475803295),(966,1693423287000694869),(967,999917878961954963),(968,12986944727638820446239),(969,3416349),(970,37782141979261094703915037),(971,3547421),(972,314474552489441279634735104029),(973,1153060608667254963),(974,3547423),(975,3350817),(976,9408979020803848511608),(978,3350821),(979,1711436586065502237),(980,1148557009375502524),(981,4612122919274195607581),(982,3350823),(983,1148538315932745878),(984,14352044320389790793794),(985,14499618272979467206722),(986,122060220833975),(987,1148557009375469775),(988,886442145340542829721786581062),(989,7969961794035753451574),(990,1603343596529541197),(992,63473212974270072630526699582746099743),(993,999917878961766535),(994,9335137996365679403184),(995,5755942663877466685468),(996,14020088513050473963580),(997,2109588502523850108951231763628054),(998,1693419988264460376),(999,3252537),(1000,1153061708313092311),(1001,117112082825309),(1007,123709353918621),(1009,30528956009984285970055199),(1010,8191327264457341829172),(1011,563012082607071317),(1012,1918587496001439842308),(1014,1148541614467752086),(1015,3481929),(1016,3514697),(1017,34156139369260889183813649),(1018,14942340130748496445506),(1019,126035018123768025208995866),(1020,31435650392710207727239200),(1021,123709488218271),(1022,196819964174423),(1024,31435318328795583142617095),(1026,7637744768020833730696),(1027,38388007003775639107510342),(1029,14429904948),(1031,123709488275613),(1033,140202833797267),(1035,3449189),(1037,1026900988382969956),(1038,954843394345042004),(1040,1134987379439861884),(1041,13577312604388730732561),(1042,1022593785491989463809672282199),(1043,1143994578694602878),(1048,3514721),(1049,123709554827397),(1051,13872514559911377379416),(1052,77380661308242536896782496),(1053,986407080079646870),(1054,3481957),(1055,2924897),(1056,13245230667667914391560),(1058,3449191),(1059,3481959),(1061,123157517115488),(1062,1013431426489106552),(1063,6937215505807778477748506111696966),(1066,963850593599782998),(1070,13208377720715113586735),(1071,3481969),(1072,819735405523927094),(1073,37782510954693660795961382),(1074,1008886589873487968),(1075,100615448461398),(1078,80273342496823),(1079,80273342496821),(1083,657604719426961424),(1084,4686036006804832895024),(1086,1026939476591665284),(1087,544999332895186966),(1089,1720444885033427006),(1092,37782510914157413711216669),(1093,117112082825305),(1101,1720444884831969359),(1102,2535588435190149223542019976560672),(1103,139100167577652),(1105,1031448572636463213),(1109,12544308441011288948813),(1110,10883889788148015767558),(1111,1612358493171105879),(1113,63145266693388630247370589502748418118),(1115,1148550411231813822),(1116,1013428127954034847),(1117,1753174),(1119,247751485518824757307973573270849391861814),(1120,517288683208231228818390202810366473846844),(1124,106389641527147773230252119),(1125,314470925711982442346092691487),(1127,9408825870374541697174),(1128,77380661380303427321823394),(1129,2454463750953809599533818548191261),(1130,9335083949870810767524),(1133,13826056359),(1134,711649014467035166),(1140,9445872508951267483836),(1143,12618536782714597212182),(1145,8892344050210917433480),(1146,139102583947319),(1147,990895282651799685),(1149,14362001463),(1152,1711436585126035509),(1153,119860593524856),(1158,139103322169557),(1159,2576175539736011340464121482543136),(1160,1148557009375166637),(1161,1711436585126027349),(1162,140200551833772),(1164,8458079279276121550873565743300653),(1167,631424986754706913484176875670),(1168,38386973837479377283309590),(1169,887309742778802308),(1170,87970997739653),(1171,126035128817741066922393660),(1172,1842034377115516977),(1174,309519165997544756919495245870),(1175,860288145685758111),(1176,138551150108828),(1181,100615448461432),(1192,1491011),(1193,65289927088805083517845558),(1199,15237479032577959059494),(1205,1139532216055480440),(1209,38388007003775639510253599),(1210,563016481458921557),(1211,77380587588826834210062549),(1212,9408920403078715703326),(1215,9408663734191759048854),(1217,14020097521899197399100),(1218,9408979012007419895970),(1220,12986944725439595782176),(1221,125358553636981),(1233,9445746397715736666272),(1241,12987016787982040137816),(1248,35062095787641120336560148),(1251,1531279404482338836),(1253,279807395833728110513388732462),(1255,126034354072504369630445588),(1266,972895731307823254),(1267,1720444884832100414),(1268,8265105215405815439414),(1270,76473782525628768177332277),(1274,14093884498194169839678),(1280,3416421),(1281,3383639),(1282,272378244330078866032745299990),(1285,3416445),(1288,299616552193190518949981863958),(1293,66498963579883554308505740),(1294,75325607182385),(1296,9445872506202152960213),(1297,12986944725439058542621),(1298,4280059004100794302484),(1299,140202162692255),(1300,3383679),(1302,38388006981251043833643039),(1304,12617964806318856790047),(1306,314474553190503138225203937360),(1307,1031444175731146949),(1308,4169401061505434837074),(1312,29319845722928921511911455),(1313,389300641935232441916208542080267184160785),(1314,7261830582517546871675697781604358),(1316,3137889),(1318,139650191573033),(1321,2941271),(1322,1148518521434792086),(1324,1148518522240098454),(1325,3416405),(1327,9335137996365948010692),(1328,2393564522011669832017055712854048),(1329,240188780625111996147993804832),(1331,633902378470253114877692625053),(1333,12544240882069076066324),(1335,314474553264177512983009214495),(1336,1153061709319864508),(1339,71335183677954199131553924),(1340,1013431426018943096),(1343,8191070527389791600782),(1344,1148541615004549240),(1345,4103816276144165773997616754870209056508084256),(1346,1720444884227907615),(1348,262470492037476332793191841836),(1352,120960776331477),(1354,1148540514217484408),(1357,1720444885033213983),(1358,1139529467276443805),(1359,88521223110686),(1362,80273342496888),(1364,9445872508949925167261),(1368,8265145769249046364316),(1371,1148522920622260386),(1372,3514709),(1373,88517128732700),(1375,3449209),(1376,1031448570488528965),(1378,3383655),(1379,2941285),(1381,116010759012502),(1382,13171506750565831458854),(1386,14093884496545103724606),(1388,57430728741722128812539991),(1389,1067474072463122637),(1390,124828343185237705302409303),(1393,38388007003775639376035900),(1395,14020097521897922011165),(1397,103065538353158300222816316),(1398,954863183070961718),(1401,3449175),(1404,3449161),(1405,257520848090868998546137546760),(1406,257520848017082022251433558024),(1407,257520848090868998546271764488),(1409,15532626932808569896968),(1411,15975389308679251820561),(1414,118761685434515),(1418,2535603292888472287334577115463712),(1421,707147613997039712),(1423,1139531116677685405),(1426,1139514621251829917),(1427,2576168112700238546999185020272672),(1428,77380661434346623051677854),(1429,1032474637598514425730978979908),(1430,1013429776952729720),(1431,1126024165750956215),(1433,3514711),(1434,126035128804232467466305562),(1440,87421308928120),(1443,1148555905367113890),(1444,14020088513050675388461),(1446,12544240884268300673106),(1448,1026920776303419446),(1452,257520848017082022251299340296),(1456,2292184663456931934276724996833312),(1457,2292179711696774792755625400336416),(1459,34155881083315910609518624),(1462,99136086627472197265522758),(1464,1585320401323098129),(1473,1153061709319880894),(1474,6715317457704702353462),(1475,1612355193830686758),(1477,9408965508355497320607),(1480,240188780625143531241661005846),(1481,1031445275444158597),(1487,38387564128771290807140383),(1491,15385107032211924221988),(1492,1135007172124975158),(1494,77078245444448234050519202),(1496,53199193175658590463164552),(1497,11806425148020893155345),(1500,14093884498192760496183),(1501,534854476883373740126638669841),(1502,117661972242521),(1503,118761685950660),(1505,4612235505416387600413),(1506,124825649627329423986966550),(1508,102763306749625409194074141),(1509,2150128559605231334346751075393563),(1511,139650795937950),(1514,972895730301067411),(1522,272378243961112456061486678038),(1523,109413689344135),(1524,38387490355314592152240172),(1525,13208400238712243929126),(1526,1139534415280120004),(1527,9408852906269715611798),(1529,118758464290951),(1532,38388006855147505353941023),(1534,77380144799408473029337248),(1535,855784546461163688),(1539,13208400242012188237862),(1543,119688268305299409180672066),(1546,38388007003775639510253630),(1550,138552693170293),(1551,9445872513900143747260),(1554,99136086640982995006267400),(1557,4686035992510107934751),(1559,1720444884831887391),(1560,1144019321397559454),(1564,500916249433740747871160036878566971506754),(1565,1139534415280120018),(1573,38388006855147505152417814),(1574,38388006850629059836379167),(1579,139650191056927),(1582,8855464076159304409142),(1583,1026907584580100126),(1584,1026920778719633462),(1585,1026937271394050132),(1588,138553766912117),(1589,77380144799411771899838671),(1590,9408924968811891458255),(1599,6493974569610130817105),(1600,77078245444444381531070519),(1601,88512699531280),(1603,1153061709319749822),(1606,1139540462862303411),(1608,106389051208818866430148639),(1609,9335178527112722612397),(1612,2576175540340474259280834415018016),(1613,314472436869243447634991497248),(1614,102762974748767778006278212),(1615,106390158035981287140098077),(1617,106389051204313617334009887),(1618,1080994217999442092),(1623,1004420928095117432),(1624,62870636594536924620849285),(1627,115758115495227372037423126),(1628,14020097521898996146236),(1630,1711436585662906427),(1631,14093884496544902029359),(1632,107603142224867673034735652),(1633,307042983687519092713074475052),(1638,1148557009375445182),(1641,114861087508177387602452557),(1643,13208400238713451716655),(1645,13208400238713250766927),(1646,9445881522746920722591),(1647,13134604257418583777348),(1652,8228216230858358964254),(1654,108312969494662),(1656,1612355194434920486),(1657,12752183459),(1658,7932955736241568268447),(1659,972895727079120967),(1663,1720444884563640379),(1668,62871780364728737918419079),(1669,1148557009375428796),(1670,2271899778577775274351287710793772),(1672,981902380337037398),(1674,1148548762098712766),(1676,102763306875729497698246724),(1677,1139532215585316984),(1678,76473265944715673285705885),(1679,106390084249006641569767455),(1682,1026939476592181380),(1683,125358822826131),(1687,1612353545368780879),(1689,8412697201091874013390),(1694,111225787599528250737033264),(1700,9297978721614351212598),(1702,8458074323888559693652228924153924),(1703,76171182140337893424562309),(1711,9445818464107209556049),(1712,13023973341919015845950),(1713,631424986680919934991791931550),(1714,13134644787616005505101),(1715,130307430326404),(1722,118209782366374),(1725,59156568563266547544185103954687098884),(1726,13134604255219358924836),(1728,2535600813381616266739538607964192),(1729,16040648838),(1731,2454463750953809599533818548191264),(1735,12987052816779059044381),(1738,107603142224867673034489892),(1743,118761685704864),(1746,120960977641668),(1748,118761685516447),(1749,1693419988264484949),(1750,8302007728900404330633),(1751,1715941285406056510),(1752,1842030525804879918),(1759,29319919527920164950769686),(1762,292183169190877665041144496160),(1763,999917878962176183),(1765,314474553264218049226603929629),(1767,309514329740854972839673200669),(1769,118757994406021),(1770,14496825479),(1772,1720444884227964990),(1779,6752080356857969647703),(1782,855784546461139112),(1786,12986944725439730024479),(1789,8458066897759923964227587458506773),(1791,307042983687519092713074475045),(1792,945889557857517473087799877654),(1800,7969961830873688367239),(1801,12544240887017348177940),(1803,309520676712101926535528972310),(1805,8191327264458147479686),(1810,77380661294709194334920854),(1812,123709823819986),(1814,14315015698960621871108),(1819,14020097521899197399069),(1822,972895731106570390),(1824,92919404085393),(1825,118761551708365),(1828,1720444885033271351),(1829,86871083065377),(1832,999917878962176135),(1833,9335137996365948010660),(1834,972895731106242695),(1835,139102651064477),(1838,1130525566757953671),(1842,123709554827400),(1844,1657386792662138897),(1845,999919528296767623),(1848,314470019017617729175188652064),(1849,72845344589573134576918664),(1851,15638233129),(1853,14765711573),(1855,100616455241875),(1856,8265145769249180598430),(1857,123709554925718),(1862,1148557009375502556),(1864,14966907047),(1866,123709555138719),(1868,981889732597473426),(1871,1148557009039925461),(1872,77380661434355418943291554),(1876,12986944728738331615249),(1878,1013431976379072695),(1888,1148541614467629239),(1894,123314344747336099095494722),(1900,9445872508950931800237),(1903,633901773527669423098173849757),(1911,1540279456911474710),(1914,118761685516435),(1915,1144031963700273247),(1916,299617157098894243276903415839),(1917,139650191532151),(1918,131956697145449),(1919,14362787959),(1921,981897982155816976),(1925,14020088513050675216429),(1930,2576128491667288936085707345477676),(1933,119311306784854),(1939,1843368),(1941,2150175606465360032561456914800686),(1942,8264708851355110244382),(1944,972895729294246024),(1951,8191327264456335212694),(1957,10773132750418941878293),(1962,15385039471619571621970),(1971,2454463750954141672455091759284256),(1973,314473646385372383421888348230),(1981,111225861386504544165945392),(1982,13577312604388730732585),(1985,1720444885033427038),(1990,933444573054567718107344601165),(1998,1153061707239055519),(2008,7231862353554427674757),(2009,123615801299341883471872004),(2010,139650191573113)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2733669 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x55c49d80610059 0x23345c98647033a 0xc0418681a913da 0x12244b189170372) (w 0x30ec23386b70a2a 0x122c39584ab0432 0x258c13c808c805b 0xb601680a713b2)) (q (w 0x27843a4814112ed 0x122c3958917005a 0xb605382190956 0x5e40cc8b9f11d9) (w 0x278405389d91baa 0x2e4c48b837d0282 0xb404c84670a2a 0x1cac25582191876))) (q (q (w 0xc3411d40618916 0x12241808723042a 0x30ec28a89170d6e 0x122c39584ab0432) (w 0x6845968d08811b 0x99c13d8a1d1162 0xdf4481808d00c2 0x30ec1c9846708ca)) (q (w 0x2e4c05389d9122e 0x86428a802d0132 0xb6255848b0e56 0x1be439a867b0e41) (w 0x23603681ec80c3 0x26a422384290162 0x68455881471d02 0xaaa053c19b032e)))) (q (q (q (w 0xab20a0c2d30dfa 0xac15941a98dfa 0x148c0d480a70116 0x29e302872b032e) (w 0x29c0d4c28b03d9 0xff438d871505a6 0x1cac4d486410c72 0x18e40d440a78c0a)) (q (w 0x22c01581408353 0x9405b809b0852 0x111c04680a70352 0x18e41fe871b0e2a) (w 0x1cac29189a90c82 0x12ac6df40258c0a 0x14ec06f82d3089e 0x9430e88ed0346))) (q (q (w 0x1cac29188cd0316 0x137c48b86051352 0x26dc320871b0e2a 0xbdc24a40258f42) (w 0x33342478b290b76 0x25ac481872b1562 0x245c3d080251a36 0x190431c83fd0e2a)) (q (w 0x17ac0b44025856a 0x22e3688e13070e 0x29e38f8ca50e41 0x3e3467f833f1e29) (w 0x28a432988831f06 0x21ac5058b4910d2 0x152420841418dde 0x28a450184070cba))))) (q (q (q (q (w 0x28a41ed89e682d3 0x1f320d4c653158a 0x1ccc11c41ed896e 0x8ee37884e6842b) (w 0x28b2009c5eb0025 0x35244aa427989be 0xbde5c2895485ab 0xcfe4ce803d1359)) (q (w 0xd164aa813912ad 0x22c21aec4ab023d 0x35c08781a11cd2 0x217c45786ad093a) (w 0x223c4488af3108a 0x17c401689df1f06 0x194c171811f0752 0xb8e4d489e106ba))) (q (q (w 0x131c4d482bf1331 0x208a15fc4ab098a 0x2440b0435d887e 0x32dc39741618a9e) (w 0x82610482388727 0xaba0e2c1c50471 0x374c45843ab852e 0x101e07b85ac87b7)) (q (w 0x12e41c3843d08fd 0x3d4552440b8da2 0x2b14697441181d6 0x227435388290d36) (w 0x1aaa214cb150b16 0x1e1c25244418bd6 0x113e07a81110092 0x1d1c685802514e1)))) (q (q (q (w 0x113c4d440258582 0xb640f8896288cb 0x28046ca448f81ea 0x20ac26f86f90e46) (w 0x9dc2c482ed0582 0x1b444ec84910876 0x20aa13bc9c3070e 0x942778d1f0882)) (q (w 0x270c4b181b304ee 0x8e430a829d0566 0x15bc4768185091e 0x6cc22042778a5e) (w 0xbb630a82b31386 0x180c4e185a903c5 0x1e2468f882b09de 0x347c41582ed0472))) (q (q (w 0x109c4b1444189de 0x7c2012c2c1004a 0x3347d9442781ea 0x2c418a806f0a4e) (w 0x22c40cd8289119a 0x162c5b883c9085e 0x13bc4e683711312 0x20ac176861a80df)) (q (w 0x134085806f0513 0x1afc14a84a90092 0x13bc07a8033055a 0x614220853f0a6a) (w 0x9421389630356 0x22c41448b708067 0x13bc01988ed05e6 0x9dc2138963004a)))))) (q (q (q (q (q (w 0x13144db84c31332 0x964d484650956 0xe8c5b68ba70fd5 0x1afc36883870952) (w 0xab44e184910366 0x276407a86150566 0x944ec843b0c36 0x266413b842712c6)) (q (w 0x12ac26284c3136e 0x1db2012c9a908ca 0xc2402840338632 0xab2028c6cd0632) (w 0x1e7408c406f8d72 0x263c29d88de8233 0xa2629d8dc484ef 0x26a2032c0650471))) (q (q (w 0xbb629785390f6a 0x42102c2050471 0x166a184c51f0a1a 0xff4688442781ee) (w 0x7742ab43fd89aa 0x11061498cf30592 0x237403b80670159 0xb2407980e904ba)) (q (w 0x155c55b844117fe 0x2264156856903e2 0xa4c15a85610e6e 0x6140c681ab0e4e) (w 0x53a056c1790316 0x83c1908079017e 0xa4c0de82ae817f 0x22d414688dc829f)))) (q (q (q (w 0xa2c02588f284bb 0x1b4093886507a6 0x166c16480e90b8a 0x6ac149814f156e) (w 0x12e14e8561015a 0x53e43b818111b9 0x53c146c0e903e1 0x12c14e85610b8a)) (q (w 0x237c09c88ec8097 0x3b04263814f91c2 0x1bec0f2805317e6 0x23b2029c5610b5a) (w 0x131c2f688df0002 0x23743368dd311ca 0x3dc07980e911c2 0x5f4471889900a6))) (q (q (w 0x15840568179030e 0x238a029c04b0472 0x2a9214ec5611e4e 0x1f7c202432187b6) (w 0x3a407980171246 0x10160258f2687b7 0x2ffc1648bb11bd9 0x1dc05f8067156e)) (q (w 0x101446288a910ca 0x6ac14980f301d2 0x14c14e81810ac2 0x14e0bc80ad0096) (w 0x1bec0f280470215 0x5e402580530b5a 0x14e2978ad88097 0x21604284490801))))) (q (q (q (q (w 0x2fe0c581851169 0x79646f813911c1 0x1314116817d029d 0x19c44c414f898e) (w 0xa7645a88dd030e 0x60400b8067112d 0x454074829d02fa 0x53c0bc810f1baa)) (q (w 0x22c409c88a4829f 0x3904793429d914e 0x13141168187053a 0x53c0778e95098e) (w 0xb2607781f0829f 0x237c4708c5f0111 0xa740c088e711da 0x131c164837700da))) (q (q (w 0x3c9c0bc810f098a 0xf6409c890286ef 0x22ec1ed83cd07a6 0x3cc07b81ab0cda) (w 0x604190440181d2 0xf6a190c17911da 0x7921edc8670272 0x19c081829d0302)) (q (w 0x3a4083832107b6 0x6ac1bb80f701e6 0x796164814f026e 0x237c631854d12e5) (w 0x12c115809d0272 0x3dc16486d30582 0x12ac09b810b0802 0x5e40f28115098e)))) (q (q (q (w 0xafc4f0422b829e 0x45406b822b11da 0xb0416481e50216 0x12c0bc814f0da6) (w 0x53c0c289b6829f 0x23720f2c0ef11da 0xe5a115c865030a 0x305416042bf9c96)) (q (w 0x9b42a68341092e 0x6144dd899f0b8a 0x12ac33680f70096 0x8ac15f8dd303ca) (w 0x53c07780f301d2 0x33b4327432182f2 0x284446f84570abe 0x97416080410002))) (q (q (w 0x62c77b863b0d8a 0x23c447188e111ca 0x374c25581e50642 0x3a4115866d057e) (w 0x35c07b80ef01e6 0x53c02581790526 0x10402585808083 0x29c41f183fc8083)) (q (w 0x245468587470bea 0x1d3447440098012 0x53e37c84ce8097 0x7964ab80a10d0d) (w 0x8ae2b2856b0785 0x8e4450819b010d 0x184c3108f7d0842 0x21e2bd8671064a))))))) (q (q (q (q (q (q (w 0xde212ec60914bd 0x132c26642bf8356 0x21540508aa48643 0xdde41082bf0cde) (w 0x17fc11c825d1035 0xafc1bf81270c0e 0xde6285850284bb 0x142a016c4b70059)) (q (w 0x179c3ae436186c2 0xf6e28587c6872f 0x3ec21fec19b1249 0x1b3468c406780ce) (w 0x7b636d81ec8803 0x142a11dc6cd0475 0x2fe428544059786 0x1106615850a8843))) (q (q (w 0x2622232c4b30bb1 0x1b2c30c448f8972 0x132e3088632892f 0x1052267c7950a15) (w 0xc3c3ad44158972 0x139e25789c089bb 0x382281c6c51231 0x184468640e183b2)) (q (w 0xd3e2fd834e8a27 0x11ba28ec4b30fc5 0x12e4294446f8dca 0x10ae0c0842a8a53) (w 0x13e229ac8630a15 0xe7c44544f98d9a 0x166e34f87b88aaf 0x196a0cac6e10329)))) (q (q (q (w 0xebc0b445a78e36 0x3062f780c082d3 0x4d21e3c6e5078d 0x1c146fd4135844a) (w 0x16e4372877f0026 0x1fbc0f582390112 0x16f41b58815108e 0x20445008d7d09ce)) (q (w 0x17ac22c84af1dde 0x2261c3850b0d9a 0x8e20f5c2850471 0x6fc11c4225850e) (w 0x6f60de8238837f 0x8e2142c6090471 0xa0411c42878516 0x9fe13f82388503))) (q (q (w 0x8e20fec1fd0471 0x1ac11c406d80da 0x1a6034823880d7 0x8e2031c0630471) (w 0x7ec11c41c38386 0x7760ee823883f7 0x8e20efc1df0471 0x71c11c41c18382)) (q (w 0x7fe0ff8238838f 0x8e20fbc1f70471 0x80c11c41e183c2 0x80610082388407) (w 0x742103c2070471 0x1b7c3e041d183d2 0x50636f814083d3 0x8e626282db0f75))))) (q (q (q (q (w 0xf341e983d9034a 0x208455283770356 0x173c2bb84a88517 0xdfc436886101ee) (w 0x6941be837b10de 0xf341bb83d307b2 0xdae14588210356 0x1b4c3428d8f002d)) (q (w 0xf341e983d9034a 0x21cc418886f0356 0x9741bb881d0f1a 0xdd441387291042) (w 0x49c14585cb06d6 0xf4c1ec81a510de 0xddc41081ab079a 0x138c6484017954a))) (q (q (w 0x9760e285d2834b 0x2a646e80a90215 0x16e43318ac70ae1 0x23742b087288517) (w 0x1bac43988310f22 0x1b6c00b86c30be6 0x97440d436b896a 0x19bc1b5885486ef)) (q (w 0xdf415f82e10fa6 0x254c42a436b90ca 0xdda1bdc6db0dba 0xafc37581ed0bca) (w 0x1b6c00b86c306fe 0x38041b5882686ef 0x1b408580d70152 0x2dc43c88f031906)))) (q (q (q (w 0x21cc5018a291062 0x4dc172837710d2 0x131c26f852b10ca 0xf4c2ab8485090e) (w 0x21541be83cd07b2 0xafc170866f0356 0x167a054c0170e06 0xe1c2ff86a10d46)) (q (w 0x206c25d86c30d66 0xc0415981b3038a 0x2a440e8865002e 0x976142825c826f) (w 0x17fc3518aeb08e9 0x12ec09b86b3070e 0x2a440e86c310ca 0xdfc12e881b002e))) (q (q (w 0x196209bc127057e 0x4dc11f84c506f6 0xf3400b80a9103a 0x206c0d583d307b2) (w 0x49c15f837f04ba 0x219411c823e826f 0x2a440e813709de 0xf4c1ec83cd002e)) (q (w 0x5e17082e50356 0x2a92054c3150aa1 0xea41e34017802e 0x1ac1948016826f) (w 0x8fe0f080168473 0x97611282810439 0x1ad435b805b05f5 0x4f448f817502e6)))))) (q (q (q (q (q (w 0x4f60c880f10ade 0x5a0b9c4ef1201 0x1ac03281fb1cfe 0xafe2ac855283f7) (w 0xd7217dc74714cd 0x10c05943298c42 0x10844f04043816e 0x26a44cc896311da)) (q (w 0xea45f580948167 0xdde032801686d7 0xdee0f28a9b12c9 0x118c4f28e3d0561) (w 0xdf603681128563 0x5a195c32b0b95 0x5a1bfc0f301d2 0x212a1e3c0ed01ce))) (q (q (w 0x212a1e6c2ad0526 0x267c2b584631b8e 0x390c4c7832b131e 0x12f44c7899f08c6) (w 0xcae4db84b70956 0x26da158c0f70561 0x2f2c0a143d985ca 0x12f44db442182fa)) (q (w 0xb8416d8f2c89cf 0x157a2a8c727136e 0x1b40d145538386 0x4422abc111021e) (w 0x1134058457180d6 0x212c07b85568aef 0x26dc25b899f02b2 0x12ac19583d90aa2)))) (q (q (q (w 0x139e273898e8657 0xb4429781d50ef5 0x194c5628a29081e 0x129c02d817485a3) (w 0x81c14c825c82eb 0x154c00b440f9aea 0x12ac08880e901e6 0x106a2a8c2e105ca)) (q (w 0x106e5148dd919ee 0x212a2cfc3990cdd 0x70c15945518aa2 0x15462a889b68b53) (w 0x2efa024c04913c9 0x11402445c58052 0x21941e88b0c808b 0x154425585c5008a))) (q (q (w 0xf4616d89b68093 0x349c14b81c5055d 0x139e02484e6852f 0x139e2738219133d) (w 0x8122a8c06b0229 0x133a129c20904a6 0x1cc410345cb82fa 0x8722e7c2cf059a)) (q (w 0x2adc14c82cf03ba 0xa6c11f45d392fe 0xaba11fca5914aa 0x7142af45d9852a) (w 0x17be4d782e10bdb 0xba41e2825d1abd 0x29143288be9006e 0x1bbc33187fd092e))))) (q (q (q (q (w 0x18842f780378752 0x282c48483150932 0x21cc3f88ac510d6 0x1eb415a87270ea2) (w 0x5a450186c90792 0x26d41ec83a9100e 0x21a44d889710282 0x139c36186db0dd6)) (q (w 0x122c4db826d1372 0x188401b851285d3 0xba428087731e16 0x1b2440383c90f5a) (w 0x1bbc48482b50752 0x280c4358a0b0002 0x21cc3f88169158a 0x26d4393875110d2))) (q (q (w 0x1b6c37589710282 0x26e436189b109ce 0xf6424589b704da 0x26dc2f989b71096) (w 0x506036810a806f 0x26da0b4c3cd136d 0x33c2174c9af03da 0x2b141b6824b048a)) (q (w 0xba443a886903e6 0xc044db85ed135e 0x3cb419e804102d2 0x26dc1728037056a) (w 0x26dc17089b71096 0x9162bf85c282d3 0x198c3c085ed135d 0x1b6c3758869158a)))) (q (q (q (w 0x122c13689b90d86 0x1bea125c4e7136e 0xba606b89b705c2 0x92e17481d50495) (w 0x21a456281d506d5 0x26e436186db0dd6 0x139c4db848b04da 0x82c1f38cbc85d3)) (q (w 0x2454429821f0f66 0x117c20982450722 0x2f1404a887f0ca2 0x21ac50588690752) (w 0x1b6c37588730fe2 0x25c412582e90d86 0x9b44dc84e71362 0x19c40b4848b136e))) (q (q (w 0x26dc2f980371376 0x7fc1d58016806f 0x212a04ac06500d6 0x26dc17289b7006e) (w 0x7142af884a806f 0xb944d78781136e 0x6cc1894169936e 0xb84149855f09ba)) (q (w 0x1bac43583d112b2 0xdc4da81690bf2 0x9b436d89b90d86 0xde24584e7136e) (w 0x5920b4c5cf0409 0xfcc12a41658832 0x18fc0a7871d0afa 0x1444131414f8df2)))))))) (q (q (q (q (q (q (q (w 0x1ea42dd41ff8aca 0x35f43c18dfe8417 0x822122c5b90026 0x77c023821d037a) (w 0x19940a58692808f 0x2f54748878e8297 0x1ac0848239002e 0xbbc053410980ca)) (q (w 0x5a11cc35b0ae6 0x2e0058011002a 0x31aa008c5190a12 0x3b6446840158ab2) (w 0x1a4473b825c8497 0x89434a42638d16 0x1092136c2850c7a 0x190c70d42e98886))) (q (q (w 0x1d0c21182ef8ab6 0x156c23184c1085a 0x80e02382028627 0x2a19ec4430015) (w 0x13045fe80ab0242 0x1e40f582408157 0xbdc45f41218382 0x2564576895512c2)) (q (w 0x191c0e085d086b7 0xf36035801686d7 0x12fc19543d980ca 0x137c086895a8657) (w 0xc9419b8087038a 0x21ac438835b10be 0x2584124843b0db2 0x21e2f9895912aa)))) (q (q (q (w 0x15f4086c1bd0aa9 0xf9e07b85ad0dee 0x3cc00b81c3055d 0x21c149828d03e2) (w 0x1d54043c32b05c2 0x7840318200851b 0x78408086fa8827 0x436191810c8203)) (q (w 0x29a20cc037133d 0x4362cc810d042a 0x33a427d80f11c49 0x5e40c281c511b2) (w 0x1b646c3895b06b6 0x258416a87e70876 0x6ac195872712aa 0xb0460e828d0be6))) (q (q (w 0x202c4ac82e1010e 0x44ab421585c2 0x3d9c4d3428d92aa 0x237a1adc00109de) (w 0xd6c4cb898d1df2 0xa342b080410832 0x307416082150db2 0x17cc19582e1010e)) (q (w 0xd5c07f8268810f 0x1be408640ff8ade 0x24a41e4410d8356 0x9a632a846c842b) (w 0x13ea1adc7750e79 0xb6c0434425837a 0x39746c184a0810f 0x11b63a087430d6e))))) (q (q (q (q (w 0x2ca4360831d0415 0x2c2b284690dfa 0xf9c3a38375029e 0x82e0d586f90c0a) (w 0x8221f3c0f70935 0xa140e2828700da 0x202c234c95b1142 0x1b1c3598d87087a)) (q (w 0x27410582c109de 0x126636c82e10002 0x22122cc9d0489 0x9c410581e50b32) (w 0x1262004c1ab0e8e 0x1aca24cc0870656 0x2b416084690db2 0x12640c682e10012))) (q (q (w 0xb6c2f980870002 0x80c1e682088013 0xa1427d831b0502 0x2552056c1c50756) (w 0xb84405820385b6 0x38a234c0090637 0x17d41498ab700a6 0x80c029c2710bda)) (q (w 0x38e4c6890505c2 0x15844c8827715b9 0xb8410185ed0526 0x38c60e86eb10d2) (w 0x21c1958469131a 0x2600485f30db2 0x6f41da84fb1189 0x17b42138407135e)))) (q (q (q (w 0x82c160884b1212 0x44cf86d905c2 0x21c004898f0be6 0x20e40cc82388013) (w 0xee410d81af0cd6 0x21e26287490df2 0x21c21181c50fc9 0xb0440583b9035e)) (q (w 0x4e404e855b098a 0x452071c2e10012 0x13140ce87c3079a 0x17044518504835f) (w 0x1da40e28a0b0702 0x92427e895b10d6 0x25845d488bd12ea 0x6bc16d8703097a))) (q (q (w 0x38c17088131016 0xf0a071c0090ab6 0x10c05a807b012e 0x112c22283c28087) (w 0x38c04e40438086 0x38e18d80978272 0x25520d7cd2f1259 0x4363a482db021a)) (q (w 0x7540ad80d70df5 0x17b44c886630f92 0x280c4358a0b0752 0x80c0aa8869158a) (w 0x30744cd8bbd132e 0x263400482e1021a 0x86e2f9809701c6 0x188c32b88b3044d)))))) (q (q (q (q (q (w 0xea43fe83970b72 0x26440e282b2844f 0x86c1838301044e 0x28045058a03158a) (w 0x266c0aa886b10d2 0x2634170810d183a 0x265c36c80e3177a 0x17cc04b899312d2)) (q (w 0x34400540978012 0x6744d1800a81c7 0x1d2c26283b705d2 0x82c160410d8ab6) (w 0x15e2105c2e1012e 0x11b417482ef0d7e 0x25c3a584c5021a 0x1c0c004855b05c2))) (q (q (w 0x26c005410d8416 0x4e4086809c8137 0x24141708052813b 0x1d5a029c955131a) (w 0x2b746b285450a96 0xa4c2f689910b72 0xb8456289690e4e 0x55443588691402)) (q (w 0x237c0298c1d1336 0x1d2c338895503f2 0xbfa029c98d0be6 0xb6c029420b884a) (w 0x25c04e810d177a 0x1dc63f40098012 0x25e31e8a7680a7 0x2c2b285110495)))) (q (q (q (w 0x1d1c30282fb0c5e 0x4363238120813b 0x48631085b30ba1 0x82210dc19d0229) (w 0xb6c1a242278502 0x9262b2800a8473 0x1142125c3010241 0x2dc402824107ea)) (q (w 0x324146424180f2 0x44e1ec811284e3 0x9de26280f71e7d 0x39e08a80e707b1) (w 0x1d1c0a787d10015 0xa54155428d8c0a 0x9c616d82708557 0x2eb217dc55b04ed))) (q (q (w 0xbfe106835507d6 0xb2c3a282650589 0x1ae4132c2ff059e 0x261728008858b) (w 0x244a17fc6f30ed9 0x282c52d84011582 0x123c25887f4860f 0x53c124431b9946)) (q (w 0x9263a38ccd0c0a 0x38a195c3e90995 0x156c3a587b7025e 0x249c65e832a81c7) (w 0xc3c50584ef02e6 0x1c6422781cc825f 0xb840b9c4c31cf6 0xb02195c0090eaa))))) (q (q (q (q (w 0xf0c6c3845d0d86 0x19bc73d83f709be 0x236421d818505c2 0x1b64231896112b2) (w 0x130c1ea85f3144e 0xb5e16b832b0012 0x39442118ced06b5 0xa5c11583c3083e)) (q (w 0xb5c3378e7b07ee 0x130c23183d50656 0x1a4093422b8012 0x130c158406380c6) (w 0x3dc022811080d3 0x8ac00480e50986 0x8ae286800a824f 0xac624f86050ace))) (q (q (w 0x5c0a685c50229 0xa5c1fb852b039a 0x19bc73d83d51ca2 0xac417084630986) (w 0xb5e00481270356 0x25845d488c1077d 0x282c56287f105b6 0x1bac435886910e6)) (q (w 0x1b0c40785f30db2 0xe0424184df0582 0x242608463177e 0x79e2a981e68657) (w 0xe8c1a382e10656 0x1304177842d0846 0x2423181270fda 0x6ac16282ca824f)))) (q (q (q (w 0x74e0e98200858b 0x12600484bf0091 0x11f42cf860b04a5 0x124409801719da) (w 0x128c17081e7090a 0x118c09384ab1ca2 0x12416b41278012 0xa142b981f48093)) (q (w 0x1c0412e814b02ca 0x199463681670e7a 0xac423182ef0626 0x2ac21684c10fda) (w 0x1243da81ab0e96 0x1261728009024e 0x2ae23184c31c85 0x1242b585650016))) (q (q (w 0xe8c07e40498012 0x3f602b83d9078a 0x2d2093c0f70215 0x26e0c98e730136) (w 0x2a05ac06d050e 0xa1c739809b088e 0x52e1ec81268137 0xf620b2c2cb0536)) (q (w 0x2a220a9c153024a 0x51a0f3cbe90696 0x1be430982650c92 0x902132c1ab0ba6) (w 0x273c45881b30336 0x20ac02b826704f6 0x14fc2588afb14c6 0xe1c21d84b90af6))))))) (q (q (q (q (q (q (w 0x1e40ab4241830a 0x55e13d88b10336 0x29ac0db803916d9 0x1f6452d89cf15f2) (w 0x12e4120836d0fae 0xe60c283870876 0x12e4415885b1505 0xa8c4e741b78876)) (q (w 0x184a01cc4b90072 0xe415385c90c42 0x6140ab81b71402 0xcbc1ab838711da) (w 0xc9c64982651386 0x15ec37c80f70ba6 0x6ac27684df0daa 0x55e1ec81108073))) (q (q (w 0x258c4f0803913b1 0x13bc4ef848b035a 0x174c19382648073 0x14f41ee41b78356) (w 0x2c941f68ede8483 0x9960c8816506a6 0x992120c2410869 0x39c2132c1ab01ee)) (q (w 0xc2c18183410482 0x23b42a0803b030a 0x137c21d875304ca 0x6b427684e10af6) (w 0xe439384b90916 0xa844ec8371056a 0x64e0c9809a8073 0x23b40368b1f0135)))) (q (q (q (w 0x5e40c681851162 0xd0454f81648137 0x39c2120c0f7065e 0x99629e84310cba) (w 0xd4c5928153024d 0x6ac07b819102ca 0x18e40868d1c82a7 0x273a086c1ab1386)) (q (w 0x10f4458810d054a 0x79c1218e71111a 0xc2c1818db117d2 0x150401d83010546) (w 0x994766815311da 0x27844c089cd0482 0xe425c82a1013a 0x6ac26f84e109da))) (q (q (w 0xf8201cc0390136 0x2d4458410d9d1a 0xea05ac42f087a 0x90447682651e56) (w 0x26c4c089cd02a6 0x2744f084b909be 0xdaa0f3c1ab0542 0x18e43918d1d0d6a)) (q (w 0x17ac0d58b251386 0x179426f81e70486 0x17c401c41e78072 0x51a01cc1e713b2) (w 0x79e0d58567093e 0xe672b80391331 0x118c241848b1e35 0xac63da82a0854f))))) (q (q (q (q (w 0x13c4153c2a71331 0xe601c84df119a 0x258c0728be71c21 0x122c4cc8f1b05a6) (w 0x277c27782a685af 0xb2a01cc4df0072 0x6ac497821d0532 0xe616f8038854f)) (q (w 0xc4e17983fd002d 0x36a2193c3590279 0xd1e476832b8322 0xa9a1a5c3410839) (w 0x2e4167836b03ba 0xa9e35489e68173 0x20140218077002d 0x2a021c063033e))) (q (q (w 0x2cb402180b700f6 0xafa021c063033e 0x1d342da85af0892 0x1ee6cf82a080c7) (w 0x26dc05bc4c5033a 0x2f3c3ac419f8072 0x115400a800a86ab 0xa82068c74d01a2)) (q (w 0xd6e31f879b0596 0xd6c1b5c0f70541 0x157415f804b06aa 0x1c9c26280d10e9a) (w 0xdf60d0837c86b7 0x7241be815d1161 0x2764262830d06d6 0x23b41a0817d0a5e)))) (q (q (q (w 0xac44cc415d8aba 0x23341ad815d0773 0x1e3c0e481568787 0xdac26282d312c6) (w 0x233426f835b02ba 0x55e01c89b7033e 0x17f4142826703a5 0x236c5e786df081e)) (q (w 0x1c9c0e480691b5a 0x2794476834108c6 0x1a60d584c50822 0x5ac0be82d312c6) (w 0x15642ae82bf11da 0xc3401c89b70a5e 0x55c4ef84fd1332 0x2664158819f119a))) (q (q (w 0x23340ab89df09fa 0x1b7c1e5415d833e 0x157415f88ed0682 0xac44ec830d0a5e) (w 0x277c27e899902ba 0x26dc0cf88cd02ae 0x6ac4c241578072 0x277c27e83b882bb)) (q (w 0x55c4f0855b02ba 0xe44db819f119a 0x9fc17e403989be 0x576352899c82af) (w 0x99c458806d040d 0x1ac208419f83aa 0x1ec4716814483a7 0x14f43cb8437087a)))))) (q (q (q (q (q (w 0x95c4438b150a66 0xc5c3678ae70dde 0x1484287800a8563 0x18144b581e685fb) (w 0x8760d5821c83cf 0x2c9218bc1ab168d 0x6ac2be436b8356 0xf2e0d583d28773)) (q (w 0x3a821bac1ab06e9 0x6ac38443d38356 0xf860d5892e87bb 0x14921f5c1ab09f5) (w 0x6ac31743ed8356 0xbc60d582f087eb 0x159a1a8c1ab06a1 0x6ac46843f78356))) (q (q (w 0x10060d584da87fb 0x169a207c1ab0e71 0x6ac0dc44258356 0x109e0d584268373) (w 0x53a056c1ab0159 0x6ac04e414f8356 0x82e0d5820a813b 0x98a12ec1ab04b9)) (q (w 0x6ac0ff42638356 0x10b60d585d283ff 0x11a21ac1ab0b8d 0x6ac14640478356) (w 0x6ae0d58248851b 0x296c51482a708f1 0xa9e16888588493 0xd8c36a80cf0491)))) (q (q (q (w 0x2d844cc882b1052 0x122c2558f1b0b16 0x926329818b0072 0x161c25c82ed1331) (w 0x258c16888290b16 0x23b4078824905a6 0x62c01c868f0dbe 0x69a124c5f10876)) (q (w 0xaa469787b1043e 0x1ab422d80f7085a 0x11e44b186b10d46 0xb4c1c383890706) (w 0x11fc3b88a5b158a 0x20ac41486d5019e 0x3c6c2c58999106a 0x273401c848b0956))) (q (q (w 0x10ec186818b1302 0x2a4471e8308834f 0x3dc4cc846301ca 0x129446d8d7485a3) (w 0x175422b86bd1c7a 0x296c32381c108f2 0xe041c3882b1386 0x33c25c847f0b16)) (q (w 0x3dc21682d10daa 0x62c01c82d312c6 0x9244f081a70876 0x104a168c9d9136e) (w 0x68c30581eb0382 0x1940f0811502d2 0x26620b4c0f701ca 0x10b407f81691112))))) (q (q (q (q (w 0x1d54169896301ee 0x27840d382d113be 0x10ec466818b0492 0x3fe16f89b713b2) (w 0x194c36f82a70cf9 0x5ec32b8e6882d3 0x1f5c3ed879310be 0xcbc20180cf1766)) (q (w 0xb1447688db1332 0x1e2c76082fb0fda 0xe40b489e10ab6 0x17c41868981139a) (w 0x22c421f827b030e 0x276426280f706fa 0x233407f82d312c6 0x278207fc0ff0392))) (q (q (w 0x3fc07185150786 0x163a0b4c471098a 0x5ee24584630612 0x22c467a819702dd) (w 0x372c21e883b065e 0x1a3c36f879911da 0x13472a88cd0316 0x5ec4ef852f13ca)) (q (w 0x118c2458f1b1c7a 0x258c07287b501ee 0x1f42bb416f85a6 0x3cc421681a3044a) (w 0x289c0a382df01ee 0x114026816f13c2 0x3c6c07287b513ca 0x258c07b80ff0916)))) (q (q (q (w 0x337a022c9b705a6 0x20f441584370422 0x202452d847f0ff2 0x384c1c385eb036a) (w 0x13625c86d50116 0x175c03583f90739 0xf8411281c10412 0x18e414280b906a6)) (q (w 0x1f402689c280fb 0x266433889810e06 0x7c158404d93c2 0x277c29385750452) (w 0x1a3c47682df009a 0xc344c089cd13c2 0x266425c80cf0316 0xfcc0368452809b))) (q (q (w 0x3a3413681c10412 0x3963a38225050a 0x330c0b7c4310eed 0x51466f811d07de) (w 0x1e5c3f7883d0286 0xe1c2f5880d1012 0x23b407289c31c26 0x1c0c3a3860519ba)) (q (w 0x26dc25c86711302 0x39607b842d043e 0x50c3bc84d10f61 0x10f400f879700ea) (w 0x373c28b84370862 0x277c0b885270aea 0x2734216821f01ca 0x1b540c5830d1302))))))))) (q (q (q (q (q (q (q (q (w 0x1344cc84b9019e 0x258c07b89b7008a 0xe446680ff05a6 0x2b34009401f85be) (w 0x270c31085b90bd6 0xb2c1aa8c1f0e3e 0x1adc35f83a303aa 0x38f475682770332)) (q (w 0xd6c325855917fa 0x5a44f089990dbe 0x3dc07f874d01c6 0xb4c4b1801f098a) (w 0x14bc03489e08027 0x22e43f685711c7a 0x131407b84630f6a 0xd0408d81e8808b))) (q (q (w 0x6646ea80a2809b 0x1cc02688ed0aba 0x50c0a2811700e2 0x221c43d87971452) (w 0xc344c080391306 0x1b3c4588187098a 0x1364668999019e 0x3b0417d82e911b5)) (q (w 0x1344f0855b0e96 0x61c00989df008a 0xc3407f837d1162 0xb4c4b180f7119a) (w 0x4e16f801f098a 0x494254805b14fd 0x52c00fc0f108d6 0xd341f68caf008b)))) (q (q (q (w 0x644078816506a6 0x36bc4c1404d8026 0x90402689df061e 0x130c4cc86d50542) (w 0x27844ec80130072 0x1d4c009819100f6 0x6142a088ca809b 0x23b416f804c80b7)) (q (w 0x10ec01c89e100b6 0x9a2026c9b713b2 0x16e21d853f0122 0x4c09e83570541) (w 0x11fc1c1863680d3 0xa8c15288510116 0x7cc36a8bb31b62 0x39a432b87f3106a))) (q (q (w 0x162c417885f0be2 0x15ac68d40718876 0x502039c2c5036e 0x1ca03ac0130336) (w 0xe44ef8071065e 0x26dc4ec8013139a 0x1c607b842d043e 0xc3c65e83211259)) (q (w 0x1fcc02d865700e2 0x3dc03a88b11cd2 0x282c42f82d312c6 0x20ac414882f0daa) (w 0x12ac261858b1332 0x10ec2f889810072 0x1a4476818513b2 0x1ed2026c9b7009a))))) (q (q (q (q (w 0xb5c4b18617028e 0x44202dc99905a6 0x258c07b8d9f0212 0x13616f804d05a6) (w 0x1a644d8a4905b9 0x15b409385eb01f9 0x54c03e8d1b1386 0x20b457c82d312c6)) (q (w 0x26c58f80b50b16 0x64426184ab0072 0x112038c0f10026 0x90451489f50a5e) (w 0xb4c4c1896310f6 0x64403889df061e 0x278436f80130072 0x11626189990daa))) (q (q (w 0x20ac32f84d71511 0xc2c18182650d52 0x1bb464d858507f6 0x6142a0803b0682) (w 0x112038c6d50dbe 0x266403888ed05be 0x260401c84ab0986 0xd1a022c9e1139a)) (q (w 0x4c72b89df0d2e 0x23b40c8807a80e7 0x1cc4cc84b900e2 0x4c4e689810072) (w 0x258a022c9e1008a 0x7c1ec82d3024e 0x11400981910ade 0x2b1457c8244803f)))) (q (q (q (w 0x20a44168a5b1402 0x10bc29785831056 0xdac18f82551652 0xf7c554863f070e) (w 0x3a3448186e71386 0x346c0ff8963021a 0x1be43028747013a 0x1c6338898113be)) (q (w 0x19841d3853f082d 0x2d340978513011e 0x1aa43788a5b1156 0x2c5444e882b1052) (w 0x61436a843d16e2 0x20144814073861e 0x120403c8e730f5e 0x1cc458806d0336))) (q (q (w 0x3dc216821f044a 0x61403882d312c6 0x260401c801f11da 0x12ac02286710026) (w 0xb7c26189990daa 0x1d61958012803f 0x16e022801f00b5 0x66c10f80731161)) (q (w 0x258c07b8d9f085a 0x1b5425c807105a6 0x1d4476818500b6 0x19c400989810072) (w 0x13416f801f008a 0x4e00980b7136e 0x14a200fc4c50765 0x3d471e40399ac2)))))) (q (q (q (q (q (w 0x6640ba40458796 0x3daa026c0f10aba 0x22c202dc3af0a92 0x2764133827b0086) (w 0x1c61fa8d0a8087 0x42a039c6ff1205 0x1d603688f71276 0x2e4442384370ead)) (q (w 0x11941d483e5102a 0x26a44c0821911de 0xf6408540798af6 0x1b40c48afc80f7) (w 0x17dc57f407d80ae 0x9d44ec408b8752 0x2460cb8140811f 0x26e41480bb1162))) (q (q (w 0x8644f08539042e 0x2e44e1409d8af6 0x2b144af86630bca 0x26c07782cf03aa) (w 0x277c077809d065e 0x62c347825711da 0x26a410c89e10a72 0xb4c4b1857b0026)) (q (w 0x64407c807a8137 0x66c03a409d81de 0x20a429180bb1162 0xec09689df0602) (w 0x266404e88ed0d2e 0x278429c83a906c2 0x15ec00989a90432 0x26c46682d312c6)))) (q (q (q (w 0x17421e808a8077 0xee16f803a80bb 0x4cc11286810411 0x1ae42168f9d1716) (w 0xd5c165829b0532 0x1d60778a5503ba 0x20c4cc83950061 0x1d42978a950a6a)) (q (w 0x10b40ea806b037e 0xc60778a55047e 0x26a401d82a105be 0x22b203ac30d0026) (w 0x4dc57f846101ba 0xea43b788ef0b9a 0x14ec2bd82191302 0x20e501843b1352))) (q (q (w 0x20a44168af905d6 0x8644ec843b1bea 0x23b4169818b0af6 0x22e00989a900ea) (w 0x62c27b87ab14c1 0x1cf4332896a8137 0x2de3a386f907ee 0x270c21680d700f1)) (q (w 0x19c43938e8d0b3a 0x24441e940b98e8e 0x2e44b582f10cca 0x266404d89df0e8e) (w 0x22c37283a9099e 0x62c2bd82190076 0x23b416989630a76 0x1d600989a900ea))))) (q (q (q (q (w 0x16742dd8b2f0439 0x25ac1cf86671d1a 0x1d1c37c83e31706 0xb7c03a408b893e) (w 0x20b457c808280eb 0x23b40c28df51052 0x864395809d0107 0x1d4466857b1352)) (q (w 0xbac15a89d90876 0x20a05cc0130542 0x2e44ef830f0062 0xec15082b505d6) (w 0x15ec00989a90432 0x20e16f89d90876 0x1c205cc06d0325 0x75435740718a46))) (q (q (w 0x33e10482010bca 0x3542f5838b1af9 0x6cc0e082a91386 0xe042f5858c81ab) (w 0x15c0fd83c115fe 0x1c2c31080d5019e 0x124c11286b10d52 0x282c5018af9085a)) (q (w 0x36406e87711402 0x20ac414882d01ae 0x10f47548b91106a 0x1b3c238857b0432) (w 0x1b9403889df061e 0x14ec01d80830752 0x1d4466809d11da 0x1c600989a90542)))) (q (q (q (w 0x35c49d80531721 0x66c03682870216 0xea429d80711162 0x26a410c809d11da) (w 0xa84041857b0026 0x14e16f8075119a 0xc4372828911d9 0xa842bd82190076)) (q (w 0x142c18784ef08b2 0x4c4d480531332 0xb7c05c403185be 0x23b41ab80ef119e) (w 0xc40c681851162 0x1d446680830542 0xbc44b540318076 0x22c48a840f1222))) (q (q (w 0x47459a403b816e 0x1ac5a040538a8a 0x131c74a4071821e 0x27841a0803480eb) (w 0x3a7a01ac0131352 0x217c01a82eb0652 0x23b44ec87d50fb6 0xc44db82a100ea)) (q (w 0x27843a48060806b 0xd45d9842b065e 0x5f418689d90a2a 0x266403a88ed119a) (w 0xd601889b70542 0x24ec1cc81c7079d 0xc44db84c70222 0x2eec4e140618542))))))) (q (q (q (q (q (q (w 0xd44ef82eb00c2 0x276408a81a11162 0x2664466830d098e 0x120a01ac031136e) (w 0x2784216820f0262 0x30c4ef8c4d00c3 0x3a414d81ef1876 0x5f401a83d908ce)) (q (w 0x4c4d488cd061a 0x1d447684c713b2 0xc44db82a11332 0x45407483d8806b) (w 0x131c01a819d021e 0xa8401889b71332 0xc642ca8900806b 0x2ae4562888505d6))) (q (q (w 0x1a9c37886f31006 0x260427e84051792 0x142c257845913b2 0x20e00989a9006a) (w 0xa8407780311635 0x15c03685908117 0x4c4d484af0116 0x23b42a682e28117)) (q (w 0xc44db89e10116 0x2c0a045c0131352 0xcbc5d987d90752 0x22c41658181087e) (w 0x15c1ec806d0536 0x142c18784af0216 0x26dc0ce80131352 0xc5a04ec2a10062)))) (q (q (q (w 0x1d1426f86ff00fe 0x2f942cd86510e1a 0x35c0ea81dd058e 0x18ac199876c80ff) (w 0x6041ae8e691766 0x9fc21a821c816f 0x80405b88b103d6 0x217c27c823b00fe)) (q (w 0x7cc52d8a0b108e 0x3bbc40c8811102a 0x11644c081c70752 0x23b44d484af0a16) (w 0x6fc0a8407f81ae 0x137c458806700ee 0x188c161885b06ba 0x1fc4e1839b069e))) (q (q (w 0x3a403580811502 0x1e2c476809d1276 0x23340ce808b05d6 0x142c257830f0106) (w 0x11c436a8459007a 0x26dc00989a9006a 0xd64ec82a10062 0x2062033c4c70221)) (q (w 0x24ec47780190232 0xdb4139806701ae 0xd042a682170faa 0x260401d802d13c2) (w 0xd400989a9139a 0x22c40bc807511da 0x674466830d0342 0x26dc15084c7022a))))) (q (q (q (q (w 0x19c4db40198062 0x1e74521403b8062 0x313444a84ff04e6 0xd0454d854d145a) (w 0x22dc039874080cf 0x8940df8201058e 0x27843a58a8107fa 0x35c49d816b00ce)) (q (w 0x644ef86cf0076 0x67445888cd061a 0x260408a81790342 0xd400989a9139a) (w 0xa8403a88ed098e 0x2a2200cc031136e 0x9cc3ce8161051e 0x223427584ff04d6))) (q (q (w 0x28b43778c4d112a 0x1b3c0c083411536 0x6744668061061e 0x30c08789df022e) (w 0x3a414d88b11876 0x641ec806d08ce 0x2604263807511da 0x26dc00989a9139a)) (q (w 0x29200cc2a10062 0xc43778a6f080a 0x2664257850b08b2 0x26a41d486e50032) (w 0x172c239403b8026 0x27843a581f911da 0xa8401889b70076 0x26a400c8999006a)))) (q (q (q (w 0x8941fe403b8026 0x71c04082091502 0x172c4e188cd050a 0x312c4f0874b0112) (w 0x35c077893b11da 0xa8401889b70076 0x12bc2858459006a 0x4c4d480191332)) (q (w 0x17ac42086628077 0xf8414889c3070e 0x2b2c0fd82cb03aa 0x233409280c30d76) (w 0x29bc20288ed1576 0x142c22c80310dde 0x15c00c8999095e 0x3a41d486e50536))) (q (q (w 0x26a4150803b07b2 0xfc404b40618026 0x29e4042890280cf 0x4ac03383a107ae) (w 0x8940fb85cb119a 0x10b40fd82cd11da 0x1844f0874b03f2 0xf6403580e90536)) (q (w 0x644cc872b0076 0xc44db80131352 0x26dc0e480350542 0x145439540138062) (w 0x301c15c88828033 0x194c3728ac51452 0xd6073810e8063 0x22201dc8590cfd)))))) (q (q (q (q (q (w 0x1134005406181ae 0x1ce29884cc80cf 0x1d5a03ac87d002d 0x4a03bc5310a6e) (w 0x138c464401385c2 0x255c024896680ff 0x267c02489ba8103 0x216224833c8107)) (q (w 0x301a045c1e512c9 0xfa428240978ca2 0x27621b84f3077e 0xcfa052c51f0455) (w 0x244ce40c38012 0x1b461288a0819f 0x8dc05c405780ae 0x12d42f988248173))) (q (q (w 0x1ff43648be881ab 0xa142e08e5281b3 0x11206ec013038a 0x167c23184c3052e) (w 0x2940f180458026 0x38e00982c11cf6 0x38c072c0f70b01 0x38f2024c0130092)) (q (w 0x167c05280490822 0xb0426184631cf6 0x28445d40498026 0x38e00980490582) (w 0x9642e880950401 0x321c3a287170c1a 0xc8c0e28351152a 0x1c3a073c0130772)))) (q (q (q (w 0x278407388ed01be 0xcdc466818b04ea 0x38a2073c013038a 0x258c07389b70a2a) (w 0x17043ba88d513b2 0x3742af877d0566 0x37616c8013038a 0x39e336893b03e1)) (q (w 0x26a406e89630026 0x4c160804901c6 0x5c26a8e6a8093 0x39ec2cf83ab0016) (w 0x4c0e280450986 0x1d9c19640458156 0x3760098285015a 0x194100804f0221))) (q (q (w 0xcb41cc8231002e 0x10041d58485052a 0x131c159877d055e 0x4c0e280490e06) (w 0x38e009838e809f 0xa5406e82db011d 0xacc15788bb0832 0x714022804f0b82)) (q (w 0xad4024870303c6 0xc4434408f8026 0x28dc17e848681d3 0x1df411b83eb0d12) (w 0x14a07bc0130eea 0x1c42029c45f09d6 0x2b1404b40f981be 0x14bc41481d50e7a))))) (q (q (q (q (w 0x26c118858b0402 0xcb40c584f700fa 0x3e447680f7119a 0x27642f8843b0752) (w 0x3743aa82db13c2 0x1b9c20c8219052a 0xabc3ba82b30b82 0x714022804f1176)) (q (w 0xad4024870303c6 0x102203ec013011e 0xf142e6809d003a 0x10ec237807f0752) (w 0x3744ae89610192 0x170420c82950602 0x13c2af82af0566 0x12438184710b7a))) (q (q (w 0x282c43484b7038a 0x21cc41887f110d6 0x11445d83710026 0x742f98154803b) (w 0x12436180451176 0x11600980e4803b 0x7603e82e50039 0x7403e80e712c5)) (q (w 0x92c3b9401d8026 0x7425f813a8093 0x8242ec825c809f 0x4c14281c500ca) (w 0x5c035825280fb 0x25e16d8080811f 0x7141d5807d011d 0x87203ec013050a)))) (q (q (q (w 0x8bc0ef83b90556 0x4c0328209040a 0x27600983ab011e 0x327c511843b1871) (w 0x258416e86530316 0x217c16d82f7117a 0x1bac43988711062 0x742de82030d8e)) (q (w 0x37677d809712a2 0x20a410081d50351 0x62c5b0858b04ce 0x194c19d843b09e2) (w 0x258c4f089d9119a 0x179404a80dd1332 0xb0419b804f013a 0x1f43a981c5003a))) (q (q (w 0x260a06ec0130af6 0x25c00986c30092 0x17cc375886b1416 0x7412d8efb0d86) (w 0xc540c58b148093 0x233436686ef0876 0x1244cc89e113b2 0x8140ef83eb04b6)) (q (w 0x7141d5808f00ca 0xb52024c013003a 0x3963818ae305b6 0x26cc49686a719b5) (w 0xc1c65e870d0a0a 0x3944ce815d13ba 0x170415982430602 0x1c0c4a8801d07d6)))))))) (q (q (q (q (q (q (w 0x21a4562886b1416 0x1b0c37588731062 0x2ea2072c0131df6 0x25c3818ae305b6) (w 0x39600e80e504b6 0x217c65e81350779 0x223444885331416 0x1a432989e70072)) (q (w 0x1bbc21d8a350c52 0x1b34277833b0dc6 0x27344b189e113b2 0x1242f280e51332) (w 0x742de80dd009e 0x4c03e81c512a2 0x18ac37882fe8073 0x227421c8b1516c2))) (q (q (w 0xfac46683150316 0x824102826703be 0x4c4a8808f00ca 0x23b40c284288093) (w 0xacc12183270602 0x4c4ec843b07d6 0x2b1442e81ae809f 0x20a435386f10de6)) (q (w 0x62c44e858b162a 0x1b9c02788cd062a 0xb0436684ef0be2 0x12e44ec843b038a) (w 0x4c00e80091332 0x2d8c1dc8120809f 0x824102826703be 0x7141d5808f00ca)))) (q (q (q (w 0x17040e740698026 0x5c3a2856b0aca 0x99c10081df0306 0xeac33c867f0ca2) (w 0x37600986f9038a 0x16dc2b58565039d 0x60c2ee80170e8a 0x8040ea81df04be)) (q (w 0x1be40e282670cea 0x194464040e58026 0x3740728b6106da 0x1be41d583010772) (w 0x20a4562883503e6 0x1b9c2c5882f10be 0x62c034809512c6 0x71419b88cd09e2))) (q (q (w 0xacc009801d1332 0x266425c81c50be2 0x13c009843b003a 0xe4004896313b2) (w 0x22ec03e8951003a 0x77c102403983c6 0x19411383b8809f 0xa14729808f0b66)) (q (w 0x1a600981c50756 0x14e416d86ef0685 0xb0460e8fb5096a 0x7400480ad00d2) (w 0x37617280130072 0x374245801d04e1 0x62c64c40dd8072 0x12b429c833b0046))))) (q (q (q (q (w 0x442011c50b09de 0x1324047806501da 0x15ec0e282850756 0x12b422c8a4111da) (w 0x26644b1850b09de 0x37401c848b003a 0x1d02072c1e30026 0x4443ba811502ce)) (q (w 0x28e4024852f012a 0xeac264843b0be2 0x290447681cb038a 0x142c27784ad08b2) (w 0x26644b1802313c2 0x1cac3aa89d91dfe 0x4c2bd801d0916 0xe406e80e503c6))) (q (q (w 0x37546e980168073 0x4c15940498336 0x39616d899881bb 0xab2073c013055d) (w 0x4c17340f78026 0x3fe009829281fb 0xc72084c0130529 0x4c192410d8026)) (q (w 0x466009852c822f 0x1362090c0130abd 0x4c2b041258026 0x4ae0098568824f) (w 0xee2096c0130af1 0x4c2d6412f8026 0x4ce00982f48263 0x3ea09ac0130b81)))) (q (q (q (w 0x4c2f040fb8026 0x4ee009816c826f 0x183209ec01306e9 0x4c31341438026) (w 0x52e00987e8828b 0x1b4a0a8c0130cd9 0x4c4bc41538026 0x57600984d282ab)) (q (w 0x1bf20b0c0130b01 0x4c38341658026 0x5a600983dc82cf 0xfaa0b5c0130e49) (w 0x4c091416d8026 0x5c600983368247 0x1cfa0bac0130e9d 0x4c0f841798026))) (q (q (w 0x60600982c882f7 0xb020c1c0131af5 0x4c3ba41898026 0x69e009877c8327) (w 0xed20d4c01308f9 0x4c0e641af8026 0x40e0098102836b 0xa0dbc0130709)) (q (w 0x4c3f240038026 0x706009889e837f 0x7120e3c0130849 0x4c03741c58026) (w 0x70e00981c280df 0x102012c0130049 0x4c0dc40418026 0x73600984268373)))))) (q (q (q (w 0x101a0dec0130379 0x4c1d541cf8026 0x2b600980ac83c3 0x53a04ac0130129) (w 0x4c2d4414f8026 0x7a6009820a83cb 0x4020f5c0131e95 0x4c2a941018026)) (q (w 0x11e009804683df 0xa320d5c0130355 0x4c0b941f18026 0x7de009880a82e7) (w 0x13a009c01307cd 0x374047812f00ca 0x2762027c1c503c2 0x424073408f85b6))) (q (w 0x23c16c807c83f3 0x12f42f98ae280fb 0x62445e8ba909fa 0x744aa8069015a) (w 0x72403e896112c6 0x1a603e803912b2 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,66527433515093),(1,120960776315013),(4,17114497145),(5,14631420108),(6,1013423726283423879),(7,563012082606833681),(8,139103322218702),(9,14429962423),(10,77380144799410672119767247),(11,9798992004),(12,1139534415615672440),(13,115762653687054612355096663),(14,1876181),(15,123709488226439),(17,4686004472810408943671),(18,1148521268133167190),(22,16979271767),(24,124826276911217267322839095),(25,63140865380791960386330352171419648029),(26,118757994520616),(27,15033172055),(28,15369420897),(29,15200626082875171274800),(30,16979255381),(31,7708187196958725059795520710180941),(32,1499169),(33,594279228977823416393920815144),(34,17047412919),(35,8560127016500154392616),(36,118757793087633),(37,1139543211977056444),(38,1013428677844123807),(39,1139538264442978344),(40,4237311747681774469810101278292298413587349508),(41,15385147557460805148701),(42,64685132155621040228204679),(43,6653081001581926531859213617381416),(45,38387896287273603671146575),(46,29319919509905213598466065),(47,59489890207579535273268610724471832592),(48,83019906605141),(49,626470505961059944355738157176),(50,9195020328),(51,1085487370991157393),(52,125906296234096),(53,9195003944),(54,9731907624),(55,2056380),(56,7969714103203274883112),(57,309520072249192119220941848608),(58,1026939476591558788),(59,7261414632850847556016293257248834),(60,291302643859438277290768327954688622436374),(61,87970997747752),(62,125906296111159),(63,106390084321065885076488279),(64,819724409534857270),(65,1008875593884500054),(66,132506252427473),(67,77078356133923176916377782),(68,55531176370198),(69,963870384137904182),(70,9335079439119793856599),(71,16107044919),(72,87421241925672),(73,556749474090244277097970156648469169831942),(74,15637487656),(75,100064014835798),(76,1139536065151549495),(77,309520676712115437334411395101),(78,9445872504000579141672),(80,139102516093015),(81,4503229787093308596941964618891398),(82,139103053717710),(83,77380587633869427754631340),(84,314474553190431071833931833373),(85,14430150861),(87,15385156547615750807578),(89,76774685706855687446790232),(90,596752991259494036349741834280),(91,500948815763033821193732939580993486184465),(92,77077913290430280233001000),(93,1585320401457315857),(94,13872496543863264813144),(95,86871888371745),(96,453124442237856490612578779223),(97,1139528367697019001),(98,4685981957011764920358),(100,1080963974248079414),(101,972895731307430022),(103,116556689252436),(104,76473450434700800018809047),(105,15302312036),(106,15237834833443007766615),(108,59489889709926732786181027044857954348),(110,1540260),(112,31435687268183407082266631),(113,959354142341644435),(114,14227767351),(115,1458340),(116,113945944534685604750483511),(123,1540274),(124,508960090045734943),(125,118208171581587),(126,171531867439144),(127,1499315),(128,118209782013992),(129,117108122919045),(132,1532083),(134,16980091067),(137,972865490509774888),(139,16980091037),(140,1153060609606779037),(143,572019281391976535),(144,1499300),(145,9445881522747390476452),(146,1540279),(147,17114259615),(148,9224385467181551575197),(149,1458349),(150,138551284351132),(151,16980091054),(152,12282355862),(153,15369388165),(154,1859748),(155,1032498816114906718314473103428),(156,8120885333),(157,17114816668),(158,1148557009375387807),(160,87970997739560),(161,139104261480615),(162,14429667475),(163,1148540514956050552),(164,77078356133923176916386005),(165,126112335646474244),(167,1153061709319905485),(168,15369429125),(169,16980041885),(170,1148549853891444766),(171,52896408282395678191190056),(173,12618126937555850543126),(174,37783396506509884636495960),(176,17047150742),(178,9445881522747390451870),(179,9408924967160610447532),(180,1148557009375445151),(181,1540243),(182,11678285981),(183,12101532540046932566084),(184,16979886237),(185,141304224473301),(186,16979828883),(187,4686036006804832878640),(188,16980287645),(189,1499286),(191,138552828133500),(192,1499295),(193,7221260810945623479514783197495300),(196,2064508),(201,2056356),(202,314466089824209518744547098646),(207,8559829709097235963920),(210,106390084249004992301891615),(211,1728676),(212,118761551110277),(213,1148557009375387838),(214,7181353014),(215,4612231018860264464413),(216,32039670540121858879045636),(218,972895731307741318),(219,1032479775533247790653750550596),(220,120960776315063),(221,17047003262),(222,11611185192),(223,999917878962077860),(224,16980000925),(225,11074052136),(226,15369281576),(227,76473450466225446849208509),(228,1843241),(229,7852449877),(230,140202162446508),(231,14429905071),(232,1026915284114505769),(233,968356942207451176),(237,1080932088410931287),(238,100617059360808),(239,96218475716648),(240,1343635),(241,1490985),(242,12617556008),(243,9408979020803177357432),(244,1148513573162688552),(245,1315075283132653589),(246,206716307021911),(247,12282011688),(248,1148557009375576279),(249,3547457),(250,1135037413527888044),(251,1761463),(252,1532068),(254,128104984256552),(256,792724804889280552),(257,116560447348820),(259,1044931881714384936),(260,1044931881580167208),(265,4612194980717128253469),(266,279806488733480985624857493553),(267,15237582613719718486078),(268,15033114711),(269,123709554925704),(270,12483674284),(272,107598678058756990325628973),(273,14020088501504192159789),(278,117661972529180),(281,72845455265533977341075592),(283,1148538315798208669),(284,117661972742265),(291,86441664311034065799340054),(296,115457101809206639527968799),(297,8560108995502494761000),(302,132503634845736),(305,77380144857966264173854906),(306,4685909892269894778912),(311,1139536064412590180),(314,69826572460119),(316,66797837569716715063312415),(319,97318524297256),(320,132503030849576),(323,132503030603816),(325,3837377678728411529252),(334,117661972430864),(335,262460819745340580137078677510),(351,1013432526134935672),(366,12987079838376689074255),(372,633901471333094497890808266959),(375,9408852906269715611854),(377,10671497351),(379,7822239228153448603702),(387,1032511212105847067167311986773),(393,716158662482215057),(397,8215247431306696713913639419248671),(418,963886880704634934),(420,1135037413527748797),(421,4686036006804832878623),(430,1657386792527921169),(434,3992298951315569400473798934764220645841895440),(436,1032507282617142326724381155388),(439,35063018147363904603947076),(440,67),(441,118760477474949),(443,80273543823400),(444,68177841971287),(445,945850874260566779193022922783),(446,1013428673481678888),(447,12282159236),(456,13503584177088541343790),(457,2576168112700127722386565512773654),(459,1612350795784314959),(475,140202833830103),(477,115154538272372861508034641),(483,10671546500),(484,15053020595190753755202),(486,80273543839784),(488,15033172023),(490,140202431152343),(493,702629719711604764),(496,105015642783903),(498,292183169080179185646930468886),(511,1612349146718290007),(512,15101239453),(517,30528956027997583424258065),(518,9445881521098123239623),(520,118207634505848),(522,4169419077552741957661),(525,1022603762376758858507896029246),(526,4686036006804832895036),(527,122060220833990),(528,3166850113202627131669033295454389267786342420),(544,572004987136565279),(554,9445872500154771898583),(562,436896997912608790),(566,9445881505704557863102),(571,7464808182514804135206361469042733),(584,131956697137257),(586,1139534965237276850),(587,1711436586065633325),(591,1148557009375371469),(600,12986944725439192760351),(622,11946401853),(627,15033172057),(636,114860497212371975826743373),(641,1032480380771010924905849700397),(642,1711436585126035516),(643,15101288661),(645,8322211925),(653,314474553079768622890031177759),(654,3726679199885631471647),(680,118757994307624),(683,8265114209413279957032),(713,108505593847455487841943602),(720,1657386792662114321),(721,4685981957011764985887),(728,14093884496544902553647),(733,1868003),(742,12101573067495709474884),(751,13872978480700976726100),(753,35063018169880802087903252),(770,1148557009375387855),(775,1697926884413333535),(783,1711436585663037499),(790,999917878962077875),(794,37783433390982036238041117),(797,1139497575264215070),(806,8302039257396666867832),(817,196819360079910),(823,14430150852),(836,1148555357825917087),(838,1540347077346394199),(853,126034354072506568855429156),(886,38387896309796549945917471),(917,139102583947384),(939,7261414632850847524486697215164482),(943,12987070831177165807648),(944,1823994134176776196),(945,77380144848943670346776751),(948,126035128795223068785541180),(949,1153060608667254907),(971,3547421),(974,3547423),(975,3350817),(978,3350821),(979,1711436586065502237),(990,1603343596529541197),(994,9335137996365679403184),(997,2109588502523850108951231763628054),(999,3252537),(1011,563012082607071317),(1015,3481929),(1016,3514697),(1019,126035018123768025208995866),(1020,31435650392710207727239200),(1021,123709488218271),(1022,196819964174423),(1024,31435318328795583142617095),(1033,140202833797267),(1035,3449189),(1048,3514721),(1049,123709554827397),(1051,13872514559911377379416),(1055,2924897),(1061,123157517115488),(1062,1013431426489106552),(1063,6937215505807778477748506111696966),(1071,3481969),(1084,4686036006804832895024),(1105,1031448572636463213),(1117,1753174),(1120,517288683208231228818390202810366473846844),(1129,2454463750953809599533818548191261),(1143,12618536782714597212182),(1146,139102583947319),(1149,14362001463),(1158,139103322169557),(1159,2576175539736011340464121482543136),(1162,140200551833772),(1167,631424986754706913484176875670),(1168,38386973837479377283309590),(1176,138551150108828),(1192,1491011),(1217,14020097521899197399100),(1221,125358553636981),(1251,1531279404482338836),(1253,279807395833728110513388732462),(1268,8265105215405815439414),(1280,3416421),(1281,3383639),(1282,272378244330078866032745299990),(1285,3416445),(1293,66498963579883554308505740),(1296,9445872506202152960213),(1297,12986944725439058542621),(1298,4280059004100794302484),(1300,3383679),(1302,38388006981251043833643039),(1304,12617964806318856790047),(1318,139650191573033),(1321,2941271),(1325,3416405),(1335,314474553264177512983009214495),(1346,1720444884227907615),(1348,262470492037476332793191841836),(1354,1148540514217484408),(1357,1720444885033213983),(1358,1139529467276443805),(1372,3514709),(1375,3449209),(1378,3383655),(1386,14093884496545103724606),(1388,57430728741722128812539991),(1389,1067474072463122637),(1401,3449175),(1404,3449161),(1411,15975389308679251820561),(1427,2576168112700238546999185020272672),(1429,1032474637598514425730978979908),(1433,3514711),(1440,87421308928120),(1446,12544240884268300673106),(1448,1026920776303419446),(1452,257520848017082022251299340296),(1459,34155881083315910609518624),(1464,1585320401323098129),(1475,1612355193830686758),(1480,240188780625143531241661005846),(1492,1135007172124975158),(1497,11806425148020893155345),(1500,14093884498192760496183),(1502,117661972242521),(1522,272378243961112456061486678038),(1526,1139534415280120004),(1527,9408852906269715611798),(1543,119688268305299409180672066),(1546,38388007003775639510253630),(1559,1720444884831887391),(1560,1144019321397559454),(1574,38388006850629059836379167),(1579,139650191056927),(1582,8855464076159304409142),(1584,1026920778719633462),(1585,1026937271394050132),(1588,138553766912117),(1606,1139540462862303411),(1614,102762974748767778006278212),(1624,62870636594536924620849285),(1628,14020097521898996146236),(1631,14093884496544902029359),(1632,107603142224867673034735652),(1641,114861087508177387602452557),(1643,13208400238713451716655),(1654,108312969494662),(1674,1148548762098712766),(1682,1026939476592181380),(1683,125358822826131),(1689,8412697201091874013390),(1694,111225787599528250737033264),(1702,8458074323888559693652228924153924),(1703,76171182140337893424562309),(1713,631424986680919934991791931550),(1714,13134644787616005505101),(1715,130307430326404),(1726,13134604255219358924836),(1728,2535600813381616266739538607964192),(1729,16040648838),(1731,2454463750953809599533818548191264),(1746,120960977641668),(1749,1693419988264484949),(1770,14496825479),(1772,1720444884227964990),(1779,6752080356857969647703),(1786,12986944725439730024479),(1791,307042983687519092713074475045),(1803,309520676712101926535528972310),(1812,123709823819986),(1819,14020097521899197399069),(1828,1720444885033271351),(1842,123709554827400),(1844,1657386792662138897),(1851,15638233129),(1853,14765711573),(1857,123709554925718),(1866,123709555138719),(1868,981889732597473426),(1911,1540279456911474710),(1914,118761685516435),(1917,139650191532151),(1918,131956697145449),(1933,119311306784854),(1962,15385039471619571621970),(1981,111225861386504544165945392)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2733669 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x258a056c34512c5 0x1f403489670012 0xe41e84069803a 0x3d4099801680fb) (w 0x176c1d184a70c5a 0x3764396852f0d4e 0x7ee5628a290ca6 0x22c4419841106f9)) (q (w 0x17940fd88591cd2 0x714262804f03c2 0xb6c19d80690ca6 0x13e03e86e30312) (w 0x2334024c0491161 0x21ec42c87a71cd2 0xcec32985f103f6 0x7426281e11332))) (q (q (w 0xb6c37781c50dc6 0x724027807d00d2 0x46c057404f80fa 0x4743fb40af860a) (w 0x1bd42a384e908b6 0x7fe2198f7a823b 0x20da102c72b02fd 0x1b8c4cc8bbd01d2)) (q (w 0x10c1b640e98be2 0x8b40c781290602 0x39a40d3819301ba 0xe40f0833b0f4e) (w 0x1c9c0598441038a 0x1e7c42c87d50ca6 0x21ec40184f90792 0x47c2a185f10062)))) (q (q (q (w 0x1bbc22c805b12a2 0x3a409c89cd095e 0x1a447a817f0ce2 0x13c0e488fb003a) (w 0x33c4cc403180fa 0x13e04189b68087 0x67410d81d3021d 0x1d24091405b898a)) (q (w 0x4d4451407d8ab6 0x282c3b485050702 0x2fba041c4fd0fae 0x358a059c4c5034e) (w 0x24c4084862d1b06 0x3d40f281330276 0x156c0ac80b30822 0x278403e805b098a))) (q (q (w 0x71401c804f11f6 0x28a03ec03105b6 0x1fec74c837d001a 0x23b402680f10332) (w 0x204c02d83b700fa 0xb6c4f0855b098a 0xe4018804f11f6 0x1b413f8200801b)) (q (w 0x217c27c80b7053a 0x7cc52d8a0b060e 0x2064408881503aa 0x37c19c8a310f96) (w 0x122c285845912a2 0x1a41d485f1095e 0x374180813502da 0x740188043001a))))) (q (q (q (q (w 0x1ac100407d838a 0x247c12f8259078e 0x23b42b183590e8a 0x6740b6819300fa) (w 0x4e44f089b7038a 0xc4021800d0072 0x1ae00e80690ce2 0x3340eb8a0b00a1)) (q (w 0x289440087cb1022 0x116406f83391462 0x142c27e83a9095e 0x1f60c38bb280a3) (w 0x1fbc44288c100bd 0x202455c8a03158a 0x17e1d486e91006 0xe042ea8d4f078d))) (q (q (w 0x17c23a81350216 0x122c0e2829d00da 0x12bc0e5850b08b2 0x74338803d0be2) (w 0xc1c019403d8332 0x19444088d151416 0xaec1c18be51dde 0xdbc19783310572)) (q (w 0x158c01e843f00fa 0xc54041805111da 0xea4035822d09fa 0x1a44a884af0be2) (w 0x142c22c848b038a 0x27844e689b70396 0xe4021800d0272 0x13a006c031003a)))) (q (q (q (w 0xb640064031806e 0x315c02688d8801b 0x1bac43481fb065e 0x20436380c9097a) (w 0x7844b180091df6 0x25540348671038a 0x2564262848b003a 0x25640e48039001a)) (q (w 0x740568039001a 0x12ec2734009801a 0x761728998801b 0xce058844700cd) (w 0xe60bf80c30409 0x54401ec37f02f5 0x111c0e340098012 0x349400280ca809b))) (q (q (w 0x98a002c00908c6 0x1c6c0d18669088e 0x454097810d0e32 0x118c69281a903ca) (w 0x1460048e7b014a 0x71c08a84470345 0x349473b81b50352 0x294028800501ea)) (q (w 0x1600484631cf6 0x14636b86e312c5 0x6a40f2814d0229 0x39ec26184631a4a) (w 0x2ea44c1405f8012 0x19e00482db18d2 0x270c46686cb1c6d 0x942033c00900ce)))))) (q (q (q (q (q (w 0x23b2034c72718ae 0x28a403488d905b6 0x137c028806710f6 0x78c02f406b9cf6) (w 0x12035c18900d6 0x118c261806b153a 0x140478960800b 0x1ae47d8956800b)) (q (w 0xf444ac4005800a 0x2662002c0050103 0x1600280838406 0x130c07883731a49) (w 0x28e00484630cde 0x6440e183770215 0x2b6078817101f6 0x2662058c0a30405))) (q (q (w 0x1403580b10146 0x2c63938044800b 0x39a059c1e5002d 0x11400240b78386) (w 0x256a002c8bb0e4e 0x10ec6c382db0d8a 0x17c05f8efd097e 0x19c473d84df0146)) (q (w 0x1402881e30012 0x624305809c808b 0x3d4075851b19da 0x28c47685570a82) (w 0x1c9c338875300be 0x137c33789c312c6 0x3c6c16c80091cf6 0x20c002804512c6)))) (q (q (q (w 0x22ec058808100d6 0x6cc6608c8c800b 0xbdc0b881c1022e 0x16140c486a709be) (w 0x315c2a0806915aa 0x28044ad8727030a 0x20c44348a2910d6 0x11600486eb10e6)) (q (w 0xb740c58a231bfd 0xbdc45e8b2b0d56 0x32740db8189015a 0x20c402288d916a2) (w 0x1bac435887314b6 0x256c363895108e2 0x78c16d8c610012 0x24002800d00a2))) (q (q (w 0x234c45e40699096 0x10ec0c480ad05ee 0x21ac46c8b511a9a 0x256462e80bd008a) (w 0x19c40f182db12b6 0x34028847100d2 0x3600480050d8e 0x4da022c7a30305)) (q (w 0x1aa47aa40698602 0x12e459385851056 0x3c407d831280d7 0x2060c688ed1162) (w 0x5c403781bd014d 0x258c16c8009022e 0x11c10340838ce2 0x46412e868300ca))))) (q (q (q (q (w 0x1bc0848c8d002e 0x45c0e0817503ca 0x11e26f84ef0312 0x20a040c1850101) (w 0x11c0c489d90ea6 0x11e4db872709de 0x3c407d819100f5 0x11c035854111da)) (q (w 0x270c02880050102 0x344db89630676 0x112023c00903c6 0x1aac59587610b7e) (w 0x33406380591402 0x2dc42058b591056 0x62c27886d1087a 0x22c42f583870972))) (q (q (w 0x2407889c30122 0x62c035854111da 0x78c02388cd09e2 0x258c19d805112a2) (w 0x344db80051386 0x6f410e40058012 0x5c0a280dd05f2 0x7dc002400d83ca)) (q (w 0x5ac05940059176 0xe343128b2a808b 0x359441f875e808f 0x1a6034876880b3) (w 0x1ae00482db1385 0x7641e4879d0125 0x10f440c8a05049e 0xea42f5851d04ca)))) (q (q (q (w 0x13d410c892111de 0x254429c848b09ca 0x62c4e685b9056a 0x23b406f833b119a) (w 0x8640ca4083800a 0x1ac47680df0106 0xcec0bc88cd0316 0x112041c0050142)) (q (w 0x65c1798233025e 0x2ec21788b1011a 0x86410b88290b12 0x23340c5833b0106) (w 0x1429c81790142 0x62428580e50012 0x2ec0244083800a 0x12600482191a4e))) (q (q (w 0x12446684f70151 0xb6c449801b1062 0x1b2c00285391772 0x20c16d80231332) (w 0x23c002806b0dc2 0x177c06a88688037 0x28404584b50a16 0x1260c480090916)) (q (w 0x4941bf8131025d 0x624024896303de 0x256a024c01b000a 0x362041c0091bce) (w 0x280c5628831007e 0x21cc19a8a0b0a06 0x1bac60a886b10d2 0x14e437085e90b72))))))) (q (q (q (q (q (q (w 0x20c36184b50dde 0x7bc01e403f86e2 0x12401f8963007b 0xb3a00dc01b000a) (w 0x2b6201fc1dd06a6 0x3fc6d2803304c2 0x13405240338506 0x17473b88b10066)) (q (w 0x284092812f1386 0xac01382190012 0x48409581d1005e 0xb644b180ff0082) (w 0x14e40c480a113b2 0x7400480050036 0x76002801b0a16 0x286a013c2190009))) (q (q (w 0x36940bd8181020a 0xbc01584df0912 0x13740e8890f000e 0x3fc02081210256) (w 0x18d446682d912c6 0x9c17289c30d96 0x2437780050a72 0x23b2003c01d0036)) (q (w 0x8c37689630302 0xb944cc84ef095a 0x1c37780050dc2 0x258a003c01b003a) (w 0x76c4ec401b8116 0x8e35f8d24803b 0x244e1826f1389 0x1413a8006804f)))) (q (q (q (w 0x1c01b8004800f 0x1ac058895a800b 0x9a003c0091342 0xf32019c0070916) (w 0x67410d8ef51baa 0x137c51688e4806f 0x231c0dc8e95062a 0x131c16d840112b6)) (q (w 0x4e44c880330d86 0x1e0048007000a 0x5a019c0091386 0x7940b5800b003e) (w 0x13143a684550096 0x3c477a8112802f 0x1d8a00fc4c50332 0x1d34008871b0886))) (q (q (w 0x10440884011825e 0x2540a182010386 0x165c31f87c50d22 0x4403180d1057e) (w 0x1d3400b812f0502 0xda024c4c513b2 0x1401bc1c9098a 0x2b5431f876a8097)) (q (w 0x34400a852f0016 0xa0443480111452 0x115409783411b56 0x243400b895511b2) (w 0x7243a682db098a 0x12436b80b1000a 0x98a008c0050392 0xd2408485a50846))))) (q (q (q (q (w 0x79405b8115037e 0xbc2218559002b 0x2ac6998d250052 0x118c2838e7b0cde) (w 0x131445e81af12aa 0x240c481c905b6 0xbc2218014802f 0x34cc692864d0052)) (q (w 0x141c73d866f0156 0x13140e4899908c6 0x1e940f540158012 0x359411084210792) (w 0xc5436585b91afa 0x392465f854f0a8e 0x1e5c514881706da 0x221c43d888103e6))) (q (q (w 0x5427e838700ce 0x258c0be8341062a 0x5c4e688ed119a 0x12c00281c900a2) (w 0x62437783710066 0x30c400640118022 0x360808013039e 0x140e487270022)) (q (w 0x22ec00281c9003e 0x4e2f580328023 0xb6c4b040118022 0x724393801f001a) (w 0x276400889a7000a 0xdec46c40118022 0x131c01a40158916 0x4bc07b40178332)))) (q (q (q (w 0x3bc01f80ff02fe 0x28840018d668053 0x131c3a6801917da 0x40c03a40038012) (w 0x66408a8dd5021e 0x6a00cc009098e 0xbe245850b01ca 0xd624580a10005)) (q (w 0x544478abf03d9 0x56008803305b6 0x115c54483a50939 0x2bcc7148247092e) (w 0x13fc08d879d1416 0x223444784df09d6 0x28b46268393112a 0x153406f8a9b02fa))) (q (q (w 0x2334476833b062a 0x1b2c00a89cd12c6 0x100401a81890dde 0x7243708033002e) (w 0x560088951000a 0x198a01ac0710229 0x22415e82b70b26 0x258c4cc84590b72)) (q (w 0xbc11c86ef0d96 0x1b842458033002a 0x3cc0bd40158022 0x3fc05b84c700ea) (w 0x5400280090392 0xb430781ec805f 0x624014899911be 0x4424580330a16)))))) (q (q (q (q (q (w 0xf82016c0050392 0x2e1c0ea82cf0256 0x21a456280ff0752 0x1b8401986cb0dd6) (w 0x30bc46f80ef0022 0x2ef437588691452 0x1b84245813918c6 0xcc36586ef0022)) (q (w 0x303c034403f8012 0x2a6c537888d074a 0xdc437088ed0026 0xcc1c384af139a) (w 0x1f3c0c0801108b2 0xb401f80fd1332 0x5415a80050392 0x560478013805e))) (q (q (w 0x6e426e827911d5 0x544b080ff0032 0xcc362801d098e 0x144ec8139132e) (w 0x11ea008c0130022 0x2a22009c475027e 0x7fc35487bd0b62 0xd9c18883050026)) (q (w 0x21ac5008a5b097a 0x21c442f88691452 0x2282009c0111b56 0x15c0098bb31cca) (w 0x21cc0f9811d0fe2 0x36ac25e887510d6 0x31741a0817d16a2 0x256c45e88d912aa)))) (q (q (q (w 0x19c416d898b035a 0x7c26283710022 0x140c4890d0392 0x21642d040138012) (w 0x22c400886530836 0x7240f2841106fa 0x12444e18005098a 0x5600480110ce2)) (q (w 0x3bd408985510821 0xd740ff89ca805b 0x1f6c08e80af10be 0x22c413d8bb30fae) (w 0x4bc121802d0342 0x5f424880150602 0x233447689990676 0x243400989c312c6))) (q (q (w 0xdc400886710312 0x7c262803700a2 0x4e00480050392 0x256c5d4834b11b1) (w 0x1c0c002801f0022 0x2c1c44340158012 0x5f40d08cb91162 0x2334476802d062a)) (q (w 0x5416d833b1386 0xdc262801f0026 0x2400281c90022 0x4c00f800c8027) (w 0x22ec00281c90e4e 0x21e41b3841c801b 0xd8c0bb40138022 0xd9c1af8878802b))))) (q (q (q (q (w 0x54009402f8022 0xa7a009c02f0022 0x57c23b824d0236 0x1e74500885f02c6) (w 0x224406283b1091a 0x3042d18895111a 0x18ec2a68a850682 0x54c1ed81c90052)) (q (w 0xde400281890142 0x4432985f90d8a 0x22c02080270b72 0x46006848b05b6) (w 0x1e0088013000d 0x34245809912c5 0x360048005000e 0x344ef80130065))) (q (q (w 0x2dc1bf4007800e 0x1c9c003816101fe 0x34a002c0050392 0x1404b40078012) (w 0x27640f389e0801b 0x1404b80051352 0x233429d80788023 0x37c0bc8031017e)) (q (w 0x7400d88ed0006 0x4424586e50142 0xe0028189000e 0x51c360817302c9) (w 0x278423180ab0df2 0x142dd800d1352 0x3e401840118012 0x1400880a111da)))) (q (q (q (w 0x4c26381488027 0x122c050801b13c2 0x62400186710022 0x26a2001c0050012) (w 0x2a52008c00d0146 0x144f08169093e 0x3dc0f280228027 0x1a2402a40158012)) (q (w 0x6f410e809f03be 0x37407680650212 0x2d02011c04501ee 0x5040ab82090056) (w 0x9ec4588197011a 0x9e00480a104ce 0xe0426f884f090d 0x1ff42e6858b0ca2))) (q (q (w 0x280c5628af91062 0x10ec3ea87d90fba 0x272c01d40298752 0x198c23283e5158a) (w 0xdb415c82bb0662 0x90c1ac80270052 0x10ec0118301025e 0x742f382190c16)) (q (w 0xc4466818b0026 0x644f081790276 0x122c37280a10036 0x1c4a880030022) (w 0xe00280090312 0xc021850b012d 0x59424a4011800a 0x18140a7873b0016)))))))) (q (q (q (q (q (q (w 0x4e0f881ab0e8e 0x45c0ba80250165 0x6c200cc00513c2 0x3341d6882b008e) (w 0x178c5b387f90b16 0x179c36884f1082a 0x6e21d84b9070e 0x5f400d8087009d)) (q (w 0x4c4ec8019119a 0x273400385bb11da 0x4e002800913c2 0x23344ec818b0035) (w 0x7c056813d0062 0x444e689e10026 0xc02180390a16 0xe00280070312))) (q (q (w 0x17c73d83d50a55 0x1042008cf1b0156 0x162c085842f1962 0x242009c0810336) (w 0xeec111401981e2 0x335c13e83910c62 0xc6c1b687bf10ae 0x162c00c88ed0672)) (q (w 0x4c46683150316 0x2dc4458828700da 0x1fac415884302de 0x12e44ec81b70fae) (w 0x10c3f384ef070e 0x25442bd85eb0022 0x1c00186cb0e06 0x1b9c4d489e1139a)))) (q (q (q (w 0x46002800d12c6 0x4ec00585a50819 0x156c0558e7b083e 0xbbc35f812c8017) (w 0x27643a582e908da 0x2c0218387001e 0xb40d088b1076e 0x13c02d855b098a)) (q (w 0x344f089a90022 0x1400380030e06 0x2e405d88a08017 0x259c4a8815500ee) (w 0x852006c00511b2 0xe5c03f8d3d0c3e 0x36006843b0c46 0x694258843b0ead))) (q (q (w 0x340028df5030a 0x2b14418885f1aca 0x21cc4388a011416 0x27a4375886b10d2) (w 0x16e44a884010062 0x1b9424580030d96 0x1c2f480010086 0x1416d895d0016)) (q (w 0x2b146698756801b 0x21a429b8a011416 0x361c0ae8d8110d6 0x62c27b86eb00e6) (w 0x17a43658951096a 0x1a34699400f800a 0x35943ab84030a96 0xda40298a03158a))))) (q (q (q (q (w 0x7b443588691402 0x141c00b88d9096e 0x2ea40078031098e 0x254416d800d117a) (w 0x1b9400187030b72 0x1c2f480010086 0x600280090016 0x100474180610085)) (q (w 0x7d456d400d800a 0x3e0048349047a 0x115c599852f0939 0x213469988490b56) (w 0x1b94328866507fe 0xea404289e10e96 0x94a008c0050012 0x4e0768b410386))) (q (q (w 0x6629b83af0135 0x1ea00dc06f0045 0x59a00ec19101c6 0x22c40c68b910a5e) (w 0xd6410680b9016a 0x144f0823703d2 0x2d0400980b70c16 0xd400e80d7020e)) (q (w 0x7e2009c0090322 0x1a2c348826303fa 0x27843a580850022 0x4600280090a0e) (w 0xdb403e819f0cc5 0x182c1b487d71086 0xce40be801113b2 0xc54476800f01be)))) (q (q (q (w 0x10c4668017002a 0x8642f584af001a 0x1c0c00385b90956 0x44b1800b0006) (w 0x1d5a006c0050012 0x119402c88ef14a6 0x61429d80f91c2e 0x1b9424585b901be)) (q (w 0x24200ec0050bd6 0x2dc40ad88b101ae 0x282c59988310e1a 0x1643ab88431092) (w 0x640c5821300e6 0x6c466830109ee 0x254400e88ed0026 0x122c00186cb0b72))) (q (q (w 0x344b189e10dca 0x2c1d480070bd6 0xffa009c0050002 0x210c5d9836d06ca) (w 0xda43eb87eb1022 0xce40be801113b2 0x3c476831501be 0x131c00b88cd002a)) (q (w 0x16e400980310802 0x258c00580030e06 0x1c00085eb001a 0x13f40a5400f800a) (w 0x296c4e38b4d0042 0xaf4331828b1086 0x116404480e101b6 0x342f5800f0086)))))) (q (q (w 0x2c00180070b72 0xf4002800112c6 0x2001c1e30003 0x14526400785ca) (w 0x140dd81210002 0x12cc29d8ad88017 0x270c48a81cd1352 0x49411a88ed0062)) (q (w 0x2407f8121024e 0x2c0018007000a 0x10392 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2189 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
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
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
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
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2825 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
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
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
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
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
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
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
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
  intro h28 h32 h36 h51 h64 h74 h76 h100 h115 h122 h123 h124
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u92 := (R u28 Z1394 28)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2733669 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3680,(R u1 Z3 1),(R u1 Z3 1)⟩,(R Z1036 u92 92),Z1957,Z2662⟩,⟨⟨Z291,Z3876,Z291,Z291⟩,Z1215,(R Z2164 u122 122),Z2890⟩,⟨⟨Z558,Z3991,Z558,Z558⟩,Z1500,Z2351,(R u121 Z3144 121)⟩,⟨⟨(R u32 Z785 32),(R Z4097 u124 124),(R u32 Z785 32),(R u32 Z785 32)⟩,Z1712,(R Z2456 u64 64),Z3412⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3743,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1077 21),(R u101 Z1995 101),Z2753⟩,⟨⟨Z344,Z3902,Z344,Z344⟩,Z1296,(R Z2217 u123 123),(R u57 Z2920 57)⟩,⟨⟨(R Z639 u5 5),Z4020,(R Z639 u5 5),(R Z639 u5 5)⟩,Z1543,Z2373,(R Z3207 u122 122)⟩,⟨⟨(R u76 Z821 76),Z4125,(R u76 Z821 76),(R u76 Z821 76)⟩,(R Z1762 u100 100),Z2475,Z3488⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3784,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1128,Z2031,Z2794⟩,⟨⟨(R u65 Z447 65),Z3950,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1367,Z2250,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z691,Z4041,Z691,Z691⟩,(R u32 Z1563 32),Z2392,(R Z3260 u123 123)⟩,⟨⟨Z922,Z4144,Z922,Z922⟩,(R u36 Z1840 36),Z2560,Z3563⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3830,(R u76 Z172 76),(R u76 Z172 76)⟩,(R u85 Z1169 85),(R u57 Z2080 57),(R u51 Z2825 51)⟩,⟨⟨Z532,Z3971,Z532,Z532⟩,(R u32 (R u28 Z1407 28) 32),Z2330,(R u57 Z3011 57)⟩,⟨⟨Z748,Z4061,Z748,Z748⟩,(R u32 Z1609 32),Z2417,Z3325⟩,⟨⟨Z970,(R Z4166 u124 124),Z970,Z970⟩,(R u37 Z1906 37),(R u51 Z2619 51),Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3712,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1041 u92 92),(R u37 Z1961 37),Z2686⟩,⟨⟨(R Z297 u69 69),Z3880,(R Z297 u69 69),(R Z297 u69 69)⟩,Z1224,(R (R Z2169 u74 74) u122 122),Z2903⟩,⟨⟨(R u76 Z609 76),Z4000,(R u76 Z609 76),(R u76 Z609 76)⟩,Z1510,Z2358,(R Z3179 u64 64)⟩,⟨⟨Z792,Z4101,Z792,Z792⟩,(R u36 Z1727 36),(R Z2460 u64 64),Z3428⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3758,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1082 21),(R u101 Z1999 101),Z2767⟩,⟨⟨Z377,Z3909,Z377,Z377⟩,Z1313,(R Z2222 u123 123),(R u57 Z2924 57)⟩,⟨⟨Z648,Z4025,Z648,Z648⟩,(R Z1547 u96 96),Z2377,Z3231⟩,⟨⟨(R u21 (R u1 Z842 1) 21),(R Z4130 u124 124),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,(R u51 (R u36 Z1773 36) 51),Z2480,Z3501⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3791,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1132 21),Z2051,Z2799⟩,⟨⟨Z469,Z3956,Z469,Z469⟩,(R (R Z1389 u92 92) u123 123),(R (R Z2270 u100 100) u124 124),(R u57 Z2950 57)⟩,⟨⟨Z705,Z4046,Z705,Z705⟩,Z1572,Z2399,Z3293⟩,⟨⟨Z926,Z4154,Z926,Z926⟩,(R u37 (R Z1888 u5 5) 37),Z2567,Z3570⟩⟩,⟨⟨⟨Z179,Z3858,Z179,Z179⟩,(R u32 Z1187 32),(R u121 Z2102 121),Z2842⟩,⟨⟨(R u76 Z541 76),Z3976,(R u76 Z541 76),(R u76 Z541 76)⟩,Z1447,Z2336,(R u57 Z3015 57)⟩,⟨⟨Z757,Z4081,Z757,Z757⟩,(R u32 (R u28 Z1618 28) 32),Z2424,Z3331⟩,⟨Z989,(R u37 Z1911 37),(R u51 Z2649 51),Z3652⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3718,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1064 85),(R u37 Z1971 37),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z309,Z3884,Z309,Z309⟩,(R u57 Z1248 57),Z2189,Z2909⟩,⟨⟨(R (R u76 (R Z615 u74 74) 76) u92 92),Z4008,(R (R u76 (R Z615 u74 74) 76) u92 92),(R (R u76 (R Z615 u74 74) 76) u92 92)⟩,(R u32 Z1514 32),Z2365,(R Z3184 u64 64)⟩,⟨⟨(R u76 Z804 76),Z4116,(R u76 Z804 76),(R u76 Z804 76)⟩,Z1737,Z2466,Z3449⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3762,(R Z87 u74 74),(R Z87 u74 74)⟩,(R u85 Z1104 85),(R u36 Z2016 36),Z2771⟩,⟨⟨Z402,(R Z3915 u124 124),Z402,Z402⟩,(R (R Z1339 u74 74) u122 122),Z2226,(R u57 Z2928 57)⟩,⟨⟨(R Z668 u69 69),(R Z4031 u124 124),(R Z668 u69 69),(R Z668 u69 69)⟩,(R u32 Z1554 32),Z2383,(R Z3235 u64 64)⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4135,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,(R u51 Z1785 51),Z2485,Z3517⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3817,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1145 21),(R Z2058 u100 100),Z2806⟩,⟨⟨Z479,Z3960,Z479,Z479⟩,(R Z1393 u123 123),(R u37 Z2291 37),(R u57 Z2954 57)⟩,⟨⟨(R Z719 u74 74),Z4051,(R Z719 u74 74),(R Z719 u74 74)⟩,Z1595,Z2406,(R (R Z3313 u96 96) u124 124)⟩,⟨⟨Z932,Z4158,Z932,Z932⟩,(R u101 Z1892 101),(R Z2589 u122 122),Z3591⟩⟩,⟨⟨⟨Z261,Z3862,Z261,Z261⟩,(R u32 Z1193 32),Z2117,Z2859⟩,⟨⟨(R u76 Z545 76),Z3980,(R u76 Z545 76),(R u76 Z545 76)⟩,(R u85 Z1478 85),Z2342,(R u57 Z3111 57)⟩,⟨⟨Z772,Z4085,Z772,Z772⟩,(R u37 (R u1 Z1666 1) 37),Z2428,Z3339⟩,⟨(R u28 Z1003 28),(R u101 Z1932 101),(R u51 (R u36 Z2653 36) 51),Z3658⟩⟩⟩,⟨⟨⟨⟨Z35,Z3724,Z35,Z35⟩,(R u85 Z1069 85),(R u101 Z1985 101),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z334,Z3897,Z334,Z334⟩,(R u121 Z1274 121),Z2194,(R u57 Z2915 57)⟩,⟨⟨Z619,Z4014,Z619,Z619⟩,Z1520,Z2369,Z3200⟩,⟨⟨(R u76 Z810 76),(R Z4121 u124 124),(R u76 Z810 76),(R u76 Z810 76)⟩,Z1758,Z2471,Z3460⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3776,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1109 85),Z2025,Z2790⟩,⟨⟨Z406,Z3943,Z406,Z406⟩,(R u28 Z1346 28),(R u36 Z2234 36),(R u121 Z2941 121)⟩,⟨⟨Z677,Z4036,Z677,Z677⟩,(R u32 Z1559 32),Z2388,Z3247⟩,⟨⟨Z904,Z4139,Z904,Z904⟩,(R (R Z1815 u100 100) u115 115),(R u57 (R u51 Z2490 51) 57),Z3525⟩⟩,⟨⟨⟨(R u36 Z148 36),Z3826,(R u36 Z148 36),(R u36 Z148 36)⟩,(R u85 Z1159 85),(R u57 Z2067 57),Z2814⟩,⟨⟨Z525,Z3965,Z525,Z525⟩,(R u32 (R u28 Z1399 28) 32),(R u101 Z2310 101),(R u57 (R u51 Z3001 51) 57)⟩,⟨⟨Z724,Z4056,Z724,Z724⟩,Z1599,Z2413,Z3318⟩,⟨⟨(R u51 Z956 51),(R Z4162 u124 124),(R u51 Z956 51),(R u51 Z956 51)⟩,(R u101 Z1898 101),(R u51 Z2601 51),Z3616⟩⟩,⟨⟨⟨Z287,Z3868,Z287,Z287⟩,(R u32 Z1200 32),Z2140,(R Z2880 u64 64)⟩,⟨⟨Z550,Z3984,Z550,Z550⟩,(R u85 Z1487 85),Z2346,(R u121 Z3132 121)⟩,⟨⟨Z777,Z4092,Z777,Z777⟩,(R u101 (R u65 Z1692 65) 101),Z2433,Z3372⟩,⟨Z1021,(R u101 Z1937 101),Z2658,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3707,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1037 u92 92),Z1958,(R u36 Z2663 36)⟩,⟨⟨Z292,Z3877,Z292,Z292⟩,Z1218,(R (R Z2166 u74 74) u122 122),Z2896⟩,⟨⟨(R u76 Z596 76),Z3992,(R u76 Z596 76),(R u76 Z596 76)⟩,(R u32 Z1501 32),Z2353,Z3158⟩,⟨⟨Z786,(R Z4098 u124 124),Z786,Z786⟩,(R u36 Z1723 36),Z2457,Z3420⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3746,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1078 21),(R u101 Z1996 101),Z2764⟩,⟨⟨(R Z349 u69 69),Z3905,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u28 Z1299 28),(R Z2219 u123 123),(R u57 Z2921 57)⟩,⟨⟨(R Z643 u5 5),Z4021,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1544,Z2374,(R Z3209 u122 122)⟩,⟨⟨(R Z827 u96 96),Z4127,(R Z827 u96 96),(R Z827 u96 96)⟩,Z1765,Z2476,Z3495⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3786,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1129,Z2045,Z2795⟩,⟨⟨(R Z455 u74 74),Z3951,(R Z455 u74 74),(R Z455 u74 74)⟩,Z1379,(R u76 Z2253 76),(R u57 Z2947 57)⟩,⟨⟨Z694,Z4042,Z694,Z694⟩,Z1566,Z2394,(R Z3262 u123 123)⟩,⟨⟨Z923,(R Z4145 u124 124),Z923,Z923⟩,(R u36 Z1842 36),Z2562,Z3564⟩⟩,⟨⟨⟨Z173,Z3832,Z173,Z173⟩,(R u85 Z1170 85),(R u121 Z2093 121),Z2830⟩,⟨⟨(R Z533 u12 12),Z3972,(R Z533 u12 12),(R Z533 u12 12)⟩,(R u28 Z1409 28),Z2332,(R u57 Z3012 57)⟩,⟨⟨Z749,(R Z4062 u124 124),Z749,Z749⟩,(R u32 (R u28 Z1611 28) 32),Z2418,Z3326⟩,⟨⟨Z983,Z4167,Z983,Z983⟩,(R u37 Z1907 37),(R u51 Z2620 51),Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3713,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1962 37),(R (R (R Z2694 u100 100) u115 115) u124 124)⟩,⟨⟨(R Z298 u69 69),Z3881,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1227,Z2170,Z2906⟩,⟨⟨(R (R u76 (R Z612 u74 74) 76) u92 92),Z4002,(R (R u76 (R Z612 u74 74) 76) u92 92),(R (R u76 (R Z612 u74 74) 76) u92 92)⟩,(R u32 Z1511 32),Z2359,(R Z3180 u64 64)⟩,⟨⟨(R u32 Z793 32),Z4102,(R u32 Z793 32),(R u32 Z793 32)⟩,(R u36 Z1728 36),(R Z2461 u64 64),Z3430⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3759,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1083 21),(R u101 Z2000 101),Z2768⟩,⟨⟨Z379,Z3910,Z379,Z379⟩,(R (R Z1336 u92 92) u122 122),Z2223,(R u57 Z2925 57)⟩,⟨⟨Z651,Z4026,Z651,Z651⟩,(R Z1548 u96 96),Z2379,(R Z3232 u64 64)⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4131,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,(R u36 Z1774 36),Z2482,Z3505⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3810,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1133 21),Z2052,Z2802⟩,⟨⟨Z476,Z3957,Z476,Z476⟩,(R (R Z1390 u92 92) u123 123),(R u37 Z2278 37),(R u57 Z2951 57)⟩,⟨⟨Z707,(R Z4047 u124 124),Z707,Z707⟩,Z1573,Z2400,Z3298⟩,⟨⟨Z927,Z4155,Z927,Z927⟩,(R u101 Z1889 101),Z2583,Z3578⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3859,(R u76 Z181 76),(R u76 Z181 76)⟩,(R u32 Z1190 32),(R u121 Z2106 121),Z2852⟩,⟨⟨(R u76 Z542 76),Z3977,(R u76 Z542 76),(R u76 Z542 76)⟩,(R u21 Z1449 21),Z2339,(R Z3073 u64 64)⟩,⟨⟨Z761,Z4082,Z761,Z761⟩,(R u32 Z1620 32),Z2425,Z3333⟩,⟨Z992,(R u37 Z1913 37),(R u51 (R u36 Z2650 36) 51),Z3653⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3719,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1065 85),(R u37 Z1972 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R Z323 u5 5),Z3885,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u121 Z1265 121),Z2191,Z2910⟩,⟨⟨(R (R u76 Z616 76) u92 92),Z4010,(R (R u76 Z616 76) u92 92),(R (R u76 Z616 76) u92 92)⟩,(R u32 Z1515 32),Z2366,Z3193⟩,⟨⟨Z805,Z4118,Z805,Z805⟩,Z1755,Z2467,Z3452⟩⟩,⟨⟨⟨Z88,Z3763,Z88,Z88⟩,(R u85 Z1106 85),(R u36 Z2017 36),Z2776⟩,⟨⟨Z403,Z3917,Z403,Z403⟩,(R (R (R Z1340 u74 74) u92 92) u122 122),(R u36 Z2228 36),(R u57 Z2929 57)⟩,⟨⟨(R Z669 u69 69),Z4032,(R Z669 u69 69),(R Z669 u69 69)⟩,(R u32 Z1556 32),Z2385,(R Z3236 u64 64)⟩,⟨⟨Z883,Z4136,Z883,Z883⟩,Z1809,Z2486,Z3519⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3820,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1156 85),(R Z2059 u100 100),(R u51 Z2811 51)⟩,⟨⟨(R Z480 u12 12),Z3962,(R Z480 u12 12),(R Z480 u12 12)⟩,(R u32 (R u28 Z1395 28) 32),Z2299,(R u57 Z2955 57)⟩,⟨⟨(R Z720 u74 74),Z4052,(R Z720 u74 74),(R Z720 u74 74)⟩,Z1596,Z2409,(R (R Z3315 u96 96) u124 124)⟩,⟨⟨Z934,Z4159,Z934,Z934⟩,(R u101 Z1894 101),(R Z2591 u122 122),Z3613⟩⟩,⟨⟨⟨Z262,Z3863,Z262,Z262⟩,(R u32 Z1196 32),Z2135,Z2862⟩,⟨⟨(R u76 Z546 76),Z3981,(R u76 Z546 76),(R u76 Z546 76)⟩,(R u85 Z1481 85),Z2343,(R u57 Z3112 57)⟩,⟨⟨Z773,Z4086,Z773,Z773⟩,(R u37 (R u1 Z1672 1) 37),Z2430,Z3341⟩,⟨Z1012,(R u101 Z1933 101),(R u51 (R u36 Z2655 36) 51),Z3660⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3735,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1073 85),(R u101 Z1986 101),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z335,Z3899,Z335,Z335⟩,(R u121 Z1277 121),Z2195,(R u57 Z2916 57)⟩,⟨⟨Z621,Z4016,Z621,Z621⟩,Z1532,Z2370,Z3204⟩,⟨⟨(R u76 Z814 76),Z4122,(R u76 Z814 76),(R u76 Z814 76)⟩,(R Z1759 u100 100),Z2472,Z3463⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3778,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u85 Z1110 85),(R u36 Z2028 36),Z2791⟩,⟨⟨(R u1 Z408 1),Z3944,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u28 Z1347 28),Z2235,(R u121 Z2942 121)⟩,⟨⟨Z678,Z4037,Z678,Z678⟩,(R u32 Z1560 32),Z2389,Z3257⟩,⟨⟨Z906,Z4140,Z906,Z906⟩,(R u36 Z1819 36),(R Z2537 u115 115),Z3546⟩⟩,⟨⟨⟨(R u36 Z154 36),Z3827,(R u36 Z154 36),(R u36 Z154 36)⟩,(R u85 Z1166 85),(R u57 Z2070 57),Z2815⟩,⟨⟨Z528,Z3967,Z528,Z528⟩,(R u32 (R u28 Z1401 28) 32),(R u101 Z2311 101),(R u57 Z3002 57)⟩,⟨⟨Z731,Z4057,Z731,Z731⟩,(R Z1600 u96 96),Z2414,Z3319⟩,⟨⟨Z957,Z4163,Z957,Z957⟩,(R u101 Z1901 101),(R u51 Z2615 51),Z3617⟩⟩,⟨⟨⟨Z288,Z3873,Z288,Z288⟩,(R u32 Z1202 32),Z2141,(R Z2881 u64 64)⟩,⟨⟨Z551,Z3985,Z551,Z551⟩,(R u85 Z1490 85),Z2347,(R u121 Z3137 121)⟩,⟨⟨Z779,Z4093,Z779,Z779⟩,(R u101 (R u65 Z1698 65) 101),Z2435,Z3390⟩,⟨Z1025,(R u101 Z1938 101),(R u36 Z2659 36),Z3666⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3708,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1039 u92 92),(R u37 Z1959 37),(R u36 Z2664 36)⟩,⟨⟨Z293,Z3878,Z293,Z293⟩,Z1220,(R (R Z2167 u74 74) u122 122),Z2897⟩,⟨⟨(R u76 Z598 76),Z3996,(R u76 Z598 76),(R u76 Z598 76)⟩,(R u32 Z1503 32),Z2354,Z3166⟩,⟨⟨(R u32 Z787 32),Z4099,(R u32 Z787 32),(R u32 Z787 32)⟩,(R u36 Z1724 36),(R Z2458 u64 64),Z3424⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3752,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1080 21),(R u101 Z1997 101),Z2765⟩,⟨⟨(R Z352 u69 69),Z3907,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u28 Z1300 28),(R Z2220 u123 123),(R u57 Z2922 57)⟩,⟨⟨Z645,Z4023,Z645,Z645⟩,Z1545,Z2375,(R Z3210 u122 122)⟩,⟨⟨Z830,Z4128,Z830,Z830⟩,(R u36 Z1770 36),Z2477,Z3496⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3787,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1130 21),Z2046,Z2796⟩,⟨⟨Z465,Z3952,Z465,Z465⟩,Z1381,(R u76 Z2256 76),(R u57 Z2948 57)⟩,⟨⟨Z697,Z4044,Z697,Z697⟩,Z1569,Z2395,(R Z3263 u123 123)⟩,⟨⟨Z924,Z4146,Z924,Z924⟩,(R u36 Z1843 36),Z2563,Z3566⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3835,(R u76 Z175 76),(R u76 Z175 76)⟩,(R u85 Z1171 85),(R u121 Z2096 121),Z2840⟩,⟨⟨(R Z536 u12 12),Z3973,(R Z536 u12 12),(R Z536 u12 12)⟩,(R u32 (R u28 Z1412 28) 32),Z2333,(R u57 (R u51 Z3013 51) 57)⟩,⟨⟨Z751,Z4063,Z751,Z751⟩,(R u32 (R u28 Z1612 28) 32),Z2420,Z3327⟩,⟨(R Z985 u115 115),(R u37 Z1908 37),Z2647,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3715,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1060 85),(R u37 Z1969 37),(R (R (R Z2697 u100 100) u115 115) u124 124)⟩,⟨⟨Z305,Z3882,Z305,Z305⟩,Z1235,Z2179,Z2907⟩,⟨⟨(R u76 (R Z613 u74 74) 76),Z4006,(R u76 (R Z613 u74 74) 76),(R u76 (R Z613 u74 74) 76)⟩,(R u32 Z1512 32),Z2361,(R Z3181 u64 64)⟩,⟨⟨(R u32 Z797 32),Z4114,(R u32 Z797 32),(R u32 Z797 32)⟩,Z1729,Z2462,Z3446⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3760,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1085 21),Z2009,Z2769⟩,⟨⟨Z400,Z3913,Z400,Z400⟩,(R (R (R Z1337 u74 74) u92 92) u122 122),Z2224,(R u57 Z2926 57)⟩,⟨⟨Z657,Z4029,Z657,Z657⟩,(R Z1550 u96 96),Z2380,(R Z3233 u64 64)⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4132,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,(R u51 (R u36 Z1775 36) 51),Z2483,Z3506⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3811,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1141 21),Z2053,Z2803⟩,⟨⟨Z477,(R Z3958 u124 124),Z477,Z477⟩,(R (R Z1391 u92 92) u123 123),(R u37 Z2285 37),(R u57 Z2952 57)⟩,⟨⟨Z713,Z4048,Z713,Z713⟩,Z1591,Z2401,Z3304⟩,⟨⟨Z928,(R Z4156 u124 124),Z928,Z928⟩,(R u101 Z1890 101),Z2586,Z3579⟩⟩,⟨⟨⟨(R u76 Z184 76),Z3860,(R u76 Z184 76),(R u76 Z184 76)⟩,(R u32 Z1191 32),(R u121 Z2109 121),(R Z2855 u115 115)⟩,⟨⟨(R u76 Z543 76),(R Z3978 u124 124),(R u76 Z543 76),(R u76 Z543 76)⟩,Z1470,Z2340,Z3105⟩,⟨⟨Z770,Z4083,Z770,Z770⟩,(R (R u32 Z1630 32) u64 64),Z2426,Z3335⟩,⟨(R u28 Z994 28),(R u37 Z1914 37),(R u51 Z2651 51),Z3654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3721,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1066 85),(R u37 Z1974 37),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z331,Z3886,Z331,Z331⟩,(R u121 Z1268 121),Z2192,Z2911⟩,⟨⟨(R (R u76 (R Z617 u74 74) 76) u92 92),(R Z4011 u124 124),(R (R u76 (R Z617 u74 74) 76) u92 92),(R (R u76 (R Z617 u74 74) 76) u92 92)⟩,(R u32 Z1516 32),Z2367,Z3198⟩,⟨⟨Z807,Z4119,Z807,Z807⟩,Z1756,Z2468,Z3454⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3764,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1107 85),Z2019,Z2777⟩,⟨⟨Z404,Z3940,Z404,Z404⟩,Z1341,Z2229,(R u121 Z2939 121)⟩,⟨⟨(R Z670 u69 69),Z4033,(R Z670 u69 69),(R Z670 u69 69)⟩,(R u32 Z1557 32),Z2386,Z3237⟩,⟨⟨Z901,Z4137,Z901,Z901⟩,(R (R Z1812 u100 100) u115 115),Z2487,Z3521⟩⟩,⟨⟨⟨Z139,Z3823,Z139,Z139⟩,(R u85 Z1157 85),(R Z2060 u100 100),(R u51 Z2812 51)⟩,⟨⟨(R Z481 u12 12),Z3963,(R Z481 u12 12),(R Z481 u12 12)⟩,(R u28 Z1396 28),(R u101 Z2304 101),(R u57 Z2956 57)⟩,⟨⟨Z721,Z4054,Z721,Z721⟩,Z1597,Z2411,(R (R Z3316 u96 96) u124 124)⟩,⟨⟨Z936,Z4160,Z936,Z936⟩,(R u101 Z1895 101),(R Z2592 u122 122),Z3614⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3864,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u32 Z1197 32),Z2138,Z2863⟩,⟨⟨(R u76 Z547 76),Z3982,(R u76 Z547 76),(R u76 Z547 76)⟩,(R u85 Z1482 85),Z2344,(R u57 Z3117 57)⟩,⟨⟨Z775,Z4087,Z775,Z775⟩,(R u37 (R u1 Z1677 1) 37),Z2431,Z3351⟩,⟨Z1016,(R u101 Z1934 101),(R u51 Z2656 51),Z3661⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3737,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1987 101),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z336,Z3900,Z336,Z336⟩,Z1288,Z2196,(R u57 Z2917 57)⟩,⟨⟨Z622,Z4017,Z622,Z622⟩,Z1533,Z2371,(R Z3205 u122 122)⟩,⟨⟨(R u76 Z816 76),Z4123,(R u76 Z816 76),(R u76 Z816 76)⟩,(R Z1760 u100 100),Z2473,Z3467⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3780,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u85 Z1111 85),(R u36 Z2029 36),Z2792⟩,⟨⟨(R u1 Z411 1),Z3945,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u28 Z1349 28),(R u36 Z2237 36),(R u121 Z2943 121)⟩,⟨⟨Z684,Z4039,Z684,Z684⟩,(R u32 Z1561 32),Z2390,(R Z3258 u123 123)⟩,⟨⟨Z920,Z4142,Z920,Z920⟩,(R u36 Z1830 36),Z2541,Z3547⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3828,(R u36 Z160 36),(R u36 Z160 36)⟩,(R u85 Z1167 85),(R u57 Z2074 57),(R u51 Z2823 51)⟩,⟨⟨Z530,Z3968,Z530,Z530⟩,(R u28 Z1403 28),Z2325,(R u57 Z3003 57)⟩,⟨⟨Z737,Z4059,Z737,Z737⟩,(R Z1603 u96 96),Z2415,Z3321⟩,⟨⟨Z967,Z4164,Z967,Z967⟩,(R u101 (R Z1904 u69 69) 101),(R u51 Z2616 51),Z3618⟩⟩,⟨⟨⟨Z289,Z3874,Z289,Z289⟩,Z1205,Z2142,(R Z2884 u64 64)⟩,⟨⟨Z554,Z3986,Z554,Z554⟩,(R u85 Z1493 85),Z2348,(R u121 Z3138 121)⟩,⟨⟨(R u32 Z780 32),Z4094,(R u32 Z780 32),(R u32 Z780 32)⟩,(R u101 (R u65 Z1703 65) 101),Z2437,Z3395⟩,⟨Z1028,(R u101 Z1939 101),Z2660,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3710,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1040 u92 92),(R u37 Z1960 37),(R u36 Z2667 36)⟩,⟨⟨(R Z296 u69 69),Z3879,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1221,(R (R Z2168 u74 74) u122 122),Z2901⟩,⟨⟨(R u76 Z600 76),Z3998,(R u76 Z600 76),(R u76 Z600 76)⟩,(R u32 Z1504 32),Z2356,Z3167⟩,⟨⟨(R u32 Z791 32),Z4100,(R u32 Z791 32),(R u32 Z791 32)⟩,(R u36 Z1726 36),(R Z2459 u64 64),Z3427⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3756,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1081 21),(R u101 Z1998 101),Z2766⟩,⟨⟨Z353,Z3908,Z353,Z353⟩,(R u28 Z1302 28),(R Z2221 u123 123),(R u57 Z2923 57)⟩,⟨⟨Z647,Z4024,Z647,Z647⟩,Z1546,Z2376,Z3211⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4129,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,(R u51 (R u36 Z1771 36) 51),Z2478,Z3500⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3789,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1131 21),Z2047,Z2797⟩,⟨⟨Z466,Z3953,Z466,Z466⟩,Z1384,(R u76 Z2262 76),(R u57 Z2949 57)⟩,⟨⟨Z700,Z4045,Z700,Z700⟩,Z1571,Z2398,Z3292⟩,⟨⟨Z925,Z4147,Z925,Z925⟩,(R u36 Z1844 36),Z2565,Z3569⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3854,(R u76 Z178 76),(R u76 Z178 76)⟩,Z1182,(R u121 Z2100 121),Z2841⟩,⟨⟨(R u76 Z539 76),Z3975,(R u76 Z539 76),(R u76 Z539 76)⟩,(R u28 (R Z1418 u12 12) 28),Z2335,(R u57 (R u51 Z3014 51) 57)⟩,⟨⟨Z756,Z4064,Z756,Z756⟩,(R u32 (R u28 Z1617 28) 32),Z2421,Z3328⟩,⟨(R Z988 u115 115),(R u37 Z1910 37),(R u51 Z2648 51),Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3716,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1062 85),(R u37 Z1970 37),Z2700⟩,⟨⟨Z308,Z3883,Z308,Z308⟩,(R u57 Z1242 57),Z2188,Z2908⟩,⟨⟨(R (R u76 (R Z614 u74 74) 76) u92 92),Z4007,(R (R u76 (R Z614 u74 74) 76) u92 92),(R (R u76 (R Z614 u74 74) 76) u92 92)⟩,(R u32 Z1513 32),Z2362,(R Z3182 u64 64)⟩,⟨⟨(R Z799 u12 12),Z4115,(R Z799 u12 12),(R Z799 u12 12)⟩,Z1732,Z2465,Z3447⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3761,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1103 85),Z2011,Z2770⟩,⟨⟨Z401,Z3914,Z401,Z401⟩,(R (R (R Z1338 u74 74) u92 92) u122 122),(R u36 Z2225 36),(R u57 Z2927 57)⟩,⟨⟨(R Z665 u69 69),Z4030,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1553,Z2382,(R Z3234 u64 64)⟩,⟨⟨(R u85 (R u65 Z873 65) 85),Z4133,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,(R u51 Z1782 51),Z2484,Z3515⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3816,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1142 21),Z2057,Z2804⟩,⟨⟨Z478,Z3959,Z478,Z478⟩,(R (R Z1392 u92 92) u123 123),(R u37 Z2290 37),(R u57 Z2953 57)⟩,⟨⟨(R Z718 u74 74),Z4049,(R Z718 u74 74),(R Z718 u74 74)⟩,Z1592,Z2402,(R (R Z3312 u96 96) u124 124)⟩,⟨⟨Z929,(R Z4157 u124 124),Z929,Z929⟩,(R u101 Z1891 101),(R Z2588 u122 122),Z3583⟩⟩,⟨⟨⟨Z247,Z3861,Z247,Z247⟩,Z1192,Z2112,(R Z2858 u115 115)⟩,⟨⟨(R u76 Z544 76),Z3979,(R u76 Z544 76),(R u76 Z544 76)⟩,(R u85 Z1475 85),Z2341,(R u57 Z3106 57)⟩,⟨⟨Z771,Z4084,Z771,Z771⟩,Z1659,Z2427,Z3337⟩,⟨(R u28 Z997 28),(R u37 Z1915 37),(R u51 Z2652 51),Z3656⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3722,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1068 85),Z1983,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z333,Z3896,Z333,Z333⟩,(R u121 Z1271 121),Z2193,(R u57 Z2914 57)⟩,⟨⟨Z618,(R Z4012 u124 124),Z618,Z618⟩,Z1519,Z2368,Z3199⟩,⟨⟨(R u76 Z808 76),Z4120,(R u76 Z808 76),(R u76 Z808 76)⟩,Z1757,Z2470,Z3458⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3775,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1108 85),(R u36 Z2022 36),Z2778⟩,⟨⟨Z405,Z3942,Z405,Z405⟩,(R u28 Z1344 28),(R u36 Z2231 36),(R u121 Z2940 121)⟩,⟨⟨Z671,Z4034,Z671,Z671⟩,(R u32 Z1558 32),Z2387,Z3246⟩,⟨⟨Z903,(R Z4138 u124 124),Z903,Z903⟩,(R (R Z1814 u100 100) u115 115),Z2488,Z3524⟩⟩,⟨⟨⟨Z141,Z3824,Z141,Z141⟩,(R u85 Z1158 85),Z2064,(R u51 Z2813 51)⟩,⟨⟨Z512,Z3964,Z512,Z512⟩,(R u28 Z1398 28),(R u101 Z2307 101),(R u57 Z3000 57)⟩,⟨⟨(R Z723 u74 74),Z4055,(R Z723 u74 74),(R Z723 u74 74)⟩,Z1598,Z2412,Z3317⟩,⟨⟨(R u51 Z954 51),Z4161,(R u51 Z954 51),(R u51 Z954 51)⟩,(R u101 Z1896 101),(R Z2593 u122 122),Z3615⟩⟩,⟨⟨⟨Z284,Z3866,Z284,Z284⟩,(R u32 Z1199 32),Z2139,Z2869⟩,⟨⟨(R u76 Z548 76),Z3983,(R u76 Z548 76),(R u76 Z548 76)⟩,(R u85 Z1484 85),Z2345,(R u57 Z3118 57)⟩,⟨⟨Z776,Z4088,Z776,Z776⟩,(R u37 (R u1 Z1678 1) 37),Z2432,Z3352⟩,⟨Z1018,(R u101 Z1936 101),(R u51 (R u36 Z2657 36) 51),Z3663⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3742,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1076,(R u101 Z1988 101),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z343,Z3901,Z343,Z343⟩,(R u28 Z1290 28),Z2203,(R u57 Z2919 57)⟩,⟨⟨Z630,Z4018,Z630,Z630⟩,Z1536,Z2372,(R Z3206 u122 122)⟩,⟨⟨Z818,Z4124,Z818,Z818⟩,(R Z1761 u100 100),Z2474,Z3475⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3782,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1112 85),(R u36 Z2030 36),Z2793⟩,⟨⟨(R u65 Z443 65),Z3948,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1358,(R u36 Z2240 36),(R u121 Z2944 121)⟩,⟨⟨Z690,Z4040,Z690,Z690⟩,(R u32 Z1562 32),Z2391,(R Z3259 u123 123)⟩,⟨⟨Z921,Z4143,Z921,Z921⟩,(R u36 Z1839 36),Z2548,Z3550⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3829,(R Z162 u12 12),(R Z162 u12 12)⟩,(R u85 Z1168 85),(R u57 Z2076 57),(R u51 Z2824 51)⟩,⟨⟨Z531,Z3970,Z531,Z531⟩,(R u32 (R u28 Z1405 28) 32),Z2329,(R u57 (R u51 Z3010 51) 57)⟩,⟨⟨Z747,Z4060,Z747,Z747⟩,(R u32 (R u28 Z1607 28) 32),Z2416,Z3322⟩,⟨⟨Z968,(R Z4165 u124 124),Z968,Z968⟩,Z1905,(R u51 Z2618 51),Z3619⟩⟩,⟨⟨⟨Z290,Z3875,Z290,Z290⟩,Z1214,Z2143,(R Z2885 u64 64)⟩,⟨⟨Z557,Z3990,Z557,Z557⟩,Z1496,Z2349,(R u121 Z3143 121)⟩,⟨⟨Z781,Z4096,Z781,Z781⟩,(R u101 (R u65 Z1704 65) 101),Z2444,Z3399⟩,⟨Z1031,(R u101 Z1941 101),(R u36 Z2661 36),Z3670⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
