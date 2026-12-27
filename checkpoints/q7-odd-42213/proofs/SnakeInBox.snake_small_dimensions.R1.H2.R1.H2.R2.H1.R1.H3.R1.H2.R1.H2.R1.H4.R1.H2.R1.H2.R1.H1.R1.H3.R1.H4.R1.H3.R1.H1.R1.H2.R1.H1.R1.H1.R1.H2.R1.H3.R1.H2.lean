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
private def s2753261 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3277149) (lf 155655) (lf 155655)) (lf 819750800901554310) (lf 6241787981) (lf 15638241449)) (node (node (lf 95118293082253) (lf 117657408552976) (lf 95118293082253) (lf 95118293082253)) (lf 11745419407) (lf 14295916691) (lf 141303419314353)) (node (node (lf 100615985488019) (lf 16912449571) (lf 100615985488019) (lf 100615985488019)) (lf 1531963) (lf 68725718605909) (lf 141304224653501)) (node (node (lf 7010483411371519295630) (lf 139652204838996) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 499761) (lf 8265145767599913156766) (lf 3440927))) (node (node (node (lf 2483101701) (lf 3359079) (lf 2483101701) (lf 2483101701)) (lf 8560081976655523119240) (lf 6376005711) (lf 68727060930605)) (node (node (lf 113810124955783) (lf 117658213859356) (lf 113810124955783) (lf 113810124955783)) (lf 132503030849705) (lf 120960574963908) (lf 811091)) (node (node (lf 118757994446984) (lf 139649252048936) (lf 118757994446984) (lf 118757994446984)) (lf 4094074925) (lf 139103053766869) (lf 1153061709118554302)) (node (node (lf 10805829789) (lf 131956697071716) (lf 10805829789) (lf 10805829789)) (lf 6778691653) (lf 123709890961617) (lf 3375413))) (node (node (node (lf 2617368583) (lf 3506545) (lf 2617368583) (lf 2617368583)) (lf 1417261) (lf 8781650092566125265038) (lf 9298226494919463764140)) (node (node (lf 10403111059) (lf 117658348077086) (lf 10403111059) (lf 10403111059)) (lf 12550856883) (lf 53332287348821) (lf 7852433461)) (node (node (lf 981886983952629915) (lf 117659958689846) (lf 981886983952629915) (lf 981886983952629915)) (lf 851282596235411612) (lf 1826911) (lf 3227907)) (node (lf 1466531) (lf 712775) (lf 107598678076773038304280612) (lf 3506497))) (node (node (node (lf 1140924421) (lf 3383707) (lf 1140924421) (lf 1140924421)) (lf 15906218125) (lf 132506252353741) (lf 1974385)) (node (node (lf 47832446984211) (lf 1335363) (lf 47832446984211) (lf 47832446984211)) (lf 4228309015) (lf 8255168603) (lf 8389615675)) (node (node (lf 990895282853224602) (lf 1925187) (lf 990895282853224602) (lf 990895282853224602)) (lf 140200551866551) (lf 105784551419033653416149022) (lf 3326217)) (node (lf 99517413499013) (lf 12101532535098593296452) (lf 13208400242012188327974) (lf 3359055)))) (node (node (node (node (lf 1106053) (lf 3408225) (lf 1106053) (lf 1106053)) (lf 3288670245) (lf 7315496973) (lf 909419)) (node (node (lf 918828891648401540) (lf 131951059927056) (lf 918828891648401540) (lf 918828891648401540)) (lf 16040452239) (lf 8043744303020015894674) (lf 9445818464107209818288)) (node (node (lf 118208171532423) (lf 98967321215016) (lf 118208171532423) (lf 118208171532423)) (lf 12685107355) (lf 68725987057749) (lf 1153060609606779068)) (node (node (lf 8191210140627843072142) (lf 15772336214) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 1597507) (lf 1843297) (lf 3326245))) (node (node (node (lf 78582687194285503361908741) (lf 3506535) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 385069) (lf 5302181903) (lf 110016824881924623630434348)) (node (node (lf 114908697059465) (lf 15771861020) (lf 114908697059465) (lf 114908697059465)) (lf 132503030833297) (lf 103366625961301253300994070) (lf 2056419)) (node (node (lf 32437673631771) (lf 116560312827956) (lf 32437673631771) (lf 32437673631771)) (lf 8389107741) (lf 139103322218701) (lf 17249067261)) (node (node (lf 15100813471) (lf 16108052592) (lf 15100813471) (lf 15100813471)) (lf 55531042021381) (lf 8302034753247350751392) (lf 3506485))) (node (node (node (lf 10134560903) (lf 3252619) (lf 10134560903) (lf 10134560903)) (lf 4094009381) (lf 62128917192783) (lf 7584210991)) (node (node (lf 14161240211) (lf 15771877406) (lf 14161240211) (lf 14161240211)) (lf 29140480991253) (lf 123709622509781) (lf 974935)) (node (node (lf 33537051025429) (lf 15772074038) (lf 33537051025429) (lf 33537051025429)) (lf 4228341815) (lf 53332690001999) (lf 3326211)) (node (lf 55528088969221) (lf 5839052807) (lf 130307766132933) (lf 3375433))) (node (node (node (lf 9731907719) (lf 3506559) (lf 9731907719) (lf 9731907719)) (lf 3288719375) (lf 1080987069898670284) (lf 62129722499121)) (node (node (lf 10256632915856606773254) (lf 14362001443) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 105015642841255) (lf 14832853203) (lf 16980598971)) (node (node (lf 52228882915351) (lf 16107724912) (lf 52228882915351) (lf 52228882915351)) (lf 140200551833759) (lf 123710025162959) (lf 3211543)) (node (lf 8412490009117514285188) (lf 12101532535098593280008) (lf 13208400242011785445414) (lf 3473749)))) (node (node (node (node (lf 1204359) (lf 3514795) (lf 1204359) (lf 1204359)) (lf 97318121824393) (lf 15906513101) (lf 1958123)) (node (node (lf 43432789811215) (lf 10469269532) (lf 43432789811215) (lf 43432789811215)) (lf 7583703087) (lf 102762089264516544363790356) (lf 958563)) (node (node (lf 10805764233) (lf 116559507521576) (lf 10805764233) (lf 10805764233)) (lf 12550824091) (lf 68725987057693) (lf 14093884496544902529086)) (node (node (lf 2214846493) (lf 125359358771296) (lf 2214846493) (lf 2214846493)) (lf 811075) (lf 106389051217826615441096736) (lf 3326247))) (node (node (node (lf 13221601413) (lf 3342701) (lf 13221601413) (lf 13221601413)) (lf 1532077) (lf 14027448519) (lf 132507057823917)) (node (node (lf 7674638247921714299016) (lf 10603487262) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1080961229026328720) (lf 103367511432038389123694614) (lf 1859763)) (node (node (lf 10404369013426366930962) (lf 12080472116) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 95509714816837451367415836) (lf 121510330736797) (lf 17249067233)) (node (node (lf 1008894837821505680) (lf 17047576702) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 125908377182341) (lf 1859683) (lf 3522871))) (node (node (node (lf 11208351879) (lf 3375485) (lf 11208351879) (lf 11208351879)) (lf 12685025453) (lf 53331750395921) (lf 8523735087)) (node (node (lf 46732801122323) (lf 11274616867) (lf 46732801122323) (lf 46732801122323)) (lf 93091568025196665124454420) (lf 15101272279) (lf 17181769944)) (node (node (lf 85837127663781805736230924) (lf 14227767363) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 8523341879) (lf 69825498701855) (lf 3449251)) (node (lf 88253503491431971867082756) (lf 117661100425350) (lf 1062977070778040516) (lf 3490121))) (node (node (node (lf 92918464454789) (lf 9663963152) (lf 92918464454789) (lf 92918464454789)) (lf 7449468967) (lf 1728595) (lf 13577312605488242360368)) (node (node (lf 12282159251) (lf 15301640227) (lf 12282159251) (lf 12282159251)) (lf 104465887019174) (lf 14967070875) (lf 2072701)) (node (node (lf 105014166282395) (lf 17047249022) (lf 105014166282395) (lf 105014166282395)) (lf 1144019321196298398) (lf 140202699612375) (lf 3244315)) (node (lf 3691372583) (lf 1794253) (lf 925801) (lf 3408215)))) (node (node (node (node (lf 1597587) (lf 3424613) (lf 1597587) (lf 1597587)) (lf 128104447385737) (lf 15906611405) (lf 68727060930661)) (node (node (lf 96217938927759) (lf 100066027552796) (lf 96217938927759) (lf 96217938927759)) (lf 7583703081) (lf 102762974726248130400518164) (lf 974899)) (node (node (lf 10738647176) (lf 11275165736) (lf 10738647176) (lf 10738647176)) (lf 4094124085) (lf 68725718491165) (lf 115457101795695841518534718)) (node (node (lf 6509830175) (lf 138553498501216) (lf 6509830175) (lf 6509830175)) (lf 1859779) (lf 12986944727638820388896) (lf 3260715))) (node (node (node (lf 1543577607) (lf 3408241) (lf 1543577607) (lf 1543577607)) (lf 1925295) (lf 16040714439) (lf 130307497500845)) (node (node (lf 1204243) (lf 100066161770526) (lf 1204243) (lf 1204243)) (lf 3959873587) (lf 972895731106496662) (lf 8389566549)) (node (node (lf 102814874558611) (lf 139650057355316) (lf 102814874558611) (lf 102814874558611)) (lf 103915996946589) (lf 8265136760400524181660) (lf 1157564759124345056)) (node (lf 417827) (lf 1026937276495052932) (lf 59930162520101) (lf 3350935))) (node (node (node (lf 13356032135) (lf 3473789) (lf 13356032135) (lf 13356032135)) (lf 11611185293) (lf 62128917192721) (lf 140203773255855)) (node (node (lf 46732801122309) (lf 12214255651) (lf 46732801122309) (lf 46732801122309)) (lf 12148162724) (lf 1777877) (lf 17181769944)) (node (node (lf 121508719763613) (lf 15033172035) (lf 121508719763613) (lf 121508719763613)) (lf 69823216705567) (lf 69825364418639) (lf 3383707)) (node (lf 125905692598437) (lf 5973352519) (lf 1062977070777794724) (lf 3260747))) (node (node (node (lf 1155085) (lf 100065222246416) (lf 1155085) (lf 1155085)) (lf 12819243183) (lf 6107619411) (lf 132507192074449)) (node (node (lf 14429708439) (lf 1335403) (lf 14429708439) (lf 14429708439)) (lf 450613) (lf 1810525) (lf 14020088513050675347516)) (node (node (lf 122608365609119) (lf 14227955796) (lf 122608365609119) (lf 122608365609119)) (lf 4228358193) (lf 122609976598687) (lf 3440925)) (node (lf 96218610196615) (lf 1925327) (lf 7047258153) (lf 3539287))))) (node (node (node (node (node (lf 286727) (lf 3211615) (lf 286727) (lf 286727)) (lf 1384489) (lf 7315529805) (lf 16175145129)) (node (node (lf 112710479126669) (lf 123154966773776) (lf 112710479126669) (lf 112710479126669)) (lf 16040452263) (lf 14698602707) (lf 9445818464107210014928)) (node (node (lf 118208171532435) (lf 16912769148) (lf 118208171532435) (lf 118208171532435)) (lf 4228358203) (lf 51133398294557) (lf 141304224522429)) (node (node (lf 8191075032088930599054) (lf 123159664394326) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 499745) (lf 9371954918371161194654) (lf 3522847))) (node (node (node (lf 4630585349) (lf 3408231) (lf 4630585349) (lf 4630585349)) (lf 1044928033423917192) (lf 7449747535) (lf 68726792429645)) (node (node (lf 927837190414786694) (lf 123155772080156) (lf 927837190414786694) (lf 927837190414786694)) (lf 132503030849681) (lf 120960776315076) (lf 811059)) (node (node (lf 14496825480) (lf 100067638165556) (lf 14496825480) (lf 14496825480)) (lf 4094074909) (lf 121510733455517) (lf 1153061709118423230)) (node (node (lf 88521357631633) (lf 138553766936676) (lf 88521357631633) (lf 88521357631633)) (lf 5704818693) (lf 141302345474257) (lf 3391797))) (node (node (node (lf 2617434119) (lf 3539313) (lf 2617434119) (lf 2617434119)) (lf 3288703013) (lf 1712209) (lf 1957999)) (node (node (lf 12013723795) (lf 123155906297886) (lf 12013723795) (lf 12013723795)) (lf 12282388627) (lf 5973401685) (lf 1040503)) (node (node (lf 981886983818403986) (lf 123157516910646) (lf 981886983818403986) (lf 981886983818403986)) (lf 1135011022429913260) (lf 53332690034775) (lf 3252619)) (node (lf 1859747) (lf 5839052807) (lf 107598678058756990325784612) (lf 3522881))) (node (node (node (lf 2751537157) (lf 3408255) (lf 2751537157) (lf 2751537157)) (lf 1433647) (lf 123709085556881) (lf 62129856946257)) (node (node (lf 47830836371463) (lf 1597603) (lf 47830836371463) (lf 47830836371463)) (lf 3691307031) (lf 6107586587) (lf 8523833435)) (node (node (lf 990895282651873420) (lf 1597547) (lf 990895282651873420) (lf 990895282651873420)) (lf 140200551866527) (lf 105785658228184424664121374) (lf 3178773)) (node (lf 125906229502117) (lf 12101460473105837752328) (lf 13208364209916231598118) (lf 3375445)))) (node (node (node (node (lf 1204357) (lf 3440993) (lf 1204357) (lf 1204357)) (lf 97318121824421) (lf 100344827939109294114897932) (lf 876643)) (node (node (lf 918828892453707908) (lf 138548129792016) (lf 918828892453707908) (lf 918828892453707908)) (lf 8781505959783715618958) (lf 1744981) (lf 9445818464106941382832)) (node (node (lf 118209782210711) (lf 100066832859176) (lf 118209782210711) (lf 118209782210711)) (lf 16845873339) (lf 53332555767837) (lf 1139548160517701820)) (node (node (lf 8191210140077751713934) (lf 131955757547606) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 565315) (lf 53332690051153) (lf 3211559))) (node (node (node (lf 11074084997) (lf 3539303) (lf 11074084997) (lf 11074084997)) (lf 483373) (lf 7449862223) (lf 110016824868412175078228012)) (node (node (lf 114909770817673) (lf 131951865233436) (lf 114909770817673) (lf 114909770817673)) (lf 132503030800529) (lf 103367511432038939215151126) (lf 2056403)) (node (node (lf 50029859676187) (lf 117659824472116) (lf 50029859676187) (lf 50029859676187)) (lf 68723570810925) (lf 123709890863261) (lf 141304359002353)) (node (node (lf 10805813393) (lf 16912449643) (lf 10805813393) (lf 10805813393)) (lf 97926681115943859833552900) (lf 9445746397716005191840) (lf 3408183))) (node (node (node (lf 11208302727) (lf 3449251) (lf 11208302727) (lf 11208302727)) (lf 7315234853) (lf 6510223437) (lf 69826572574799)) (node (node (lf 945853788618670227) (lf 131951999451166) (lf 945853788618670227) (lf 945853788618670227)) (lf 4094074917) (lf 14564384981) (lf 974903)) (node (node (lf 51129237069845) (lf 131953610063926) (lf 51129237069845) (lf 51129237069845)) (lf 8523341883) (lf 69825498701911) (lf 3350935)) (node (lf 55528894341157) (lf 118211393151111) (lf 130307766132901) (lf 3408201))) (node (node (node (lf 92918464454791) (lf 3539327) (lf 92918464454791) (lf 92918464454791)) (lf 7449485359) (lf 1080978823360118928) (lf 13577312605488510992464)) (node (node (lf 10256777031044682629126) (lf 14362632278) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 105015642841239) (lf 16846135515) (lf 17114816731)) (node (node (lf 86441664369572614550798358) (lf 16912449603) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 140200551768223) (lf 140202833862871) (lf 3277079)) (node (lf 8412526040113556504708) (lf 12175328519692063703106) (lf 1908841) (lf 3490133)))) (node (node (node (node (lf 1335431) (lf 3539297) (lf 1335431) (lf 1335431)) (lf 128104984289447) (lf 14027432077) (lf 1925347)) (node (node (lf 87420906365063) (lf 10940022812) (lf 87420906365063) (lf 87420906365063)) (lf 3288702993) (lf 102762974726248130400632852) (lf 958547)) (node (node (lf 14563942551) (lf 117659019165736) (lf 14563942551) (lf 14563942551)) (lf 16845856923) (lf 68725718556749) (lf 14093884496544902398014)) (node (node (lf 53328528793629) (lf 15033262176) (lf 53328528793629) (lf 53328528793629)) (lf 1614019) (lf 12986944728738600517664) (lf 3162411))) (node (node (node (lf 13221798021) (lf 3211631) (lf 13221798021) (lf 13221798021)) (lf 1925293) (lf 14966989007) (lf 139104396091565)) (node (node (lf 7674638256168252850316) (lf 10940039198) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1466419) (lf 122609976533143) (lf 1728691)) (node (node (lf 87421711769747) (lf 15772057652) (lf 87421711769747) (lf 87421711769747)) (lf 103916399665309) (lf 139103053717661) (lf 17249050865)) (node (node (lf 1335331) (lf 138554572243056) (lf 1335331) (lf 1335331)) (lf 1026937276964839618) (lf 827491) (lf 3227961))) (node (node (node (lf 13355835527) (lf 3391869) (lf 13355835527) (lf 13355835527)) (lf 11879686285) (lf 7584096337) (lf 110621361578709332567638062)) (node (node (lf 29139004465157) (lf 11275624488) (lf 29139004465157) (lf 29139004465157)) (lf 103915996995749) (lf 1777879) (lf 2097384)) (node (node (lf 103914654638235) (lf 14228676692) (lf 103914654638235) (lf 103914654638235)) (lf 8523341871) (lf 69825364451415) (lf 3482023)) (node (lf 88255274378863047984037892) (lf 5436399685) (lf 1062977070778040484) (lf 3162443))) (node (node (node (lf 11342520453) (lf 10939924496) (lf 11342520453) (lf 11342520453)) (lf 7449600047) (lf 5839167571) (lf 13577312604388730732592)) (node (node (lf 14429642899) (lf 15302156388) (lf 14429642899) (lf 14429642899)) (lf 104465887019158) (lf 14698569883) (lf 68727732019293)) (node (node (lf 122606352326811) (lf 117661971955796) (lf 122606352326811) (lf 122606352326811)) (lf 1144019321196232862) (lf 122610245099679) (lf 3277083)) (node (lf 3691307015) (lf 1925325) (lf 7584161833) (lf 3424599)))) (node (node (node (node (lf 873787397950718084) (lf 3457381) (lf 873787397950718084) (lf 873787397950718084)) (lf 128104984289417) (lf 15906480269) (lf 62129722662989)) (node (node (lf 113810124972175) (lf 10469531676) (lf 113810124972175) (lf 113810124972175)) (lf 7583703057) (lf 990910679573217476) (lf 1007715)) (node (node (lf 118757994446984) (lf 15771959336) (lf 118757994446984) (lf 118757994446984)) (lf 4094124061) (lf 105181121531399715726917660) (lf 141304358985951)) (node (node (lf 2214830097) (lf 139653010145376) (lf 2214830097) (lf 2214830097)) (lf 1613893) (lf 123710025212121) (lf 3309867))) (node (node (node (lf 2617319431) (lf 3441009) (lf 2617319431) (lf 2617319431)) (lf 1532067) (lf 13893165199) (lf 139104127393965)) (node (node (lf 1543675923) (lf 10603749406) (lf 1543675923) (lf 1543675923)) (lf 12282405043) (lf 999917878962077846) (lf 8389566517)) (node (node (lf 120407060603027) (lf 12214362166) (lf 120407060603027) (lf 120407060603027)) (lf 139100905971885) (lf 9298167940976811344028) (lf 3162371)) (node (lf 811043) (lf 1630279) (lf 59930430971973) (lf 3375425))) (node (node (node (lf 1122313) (lf 3506557) (lf 1122313) (lf 1122313)) (lf 15906218149) (lf 132506252353743) (lf 1144046262788374734)) (node (node (lf 10182836931262867980292) (lf 12215148598) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 12617949348) (lf 1843417) (lf 2056315)) (node (node (lf 121508719730829) (lf 15033983072) (lf 121508719730829) (lf 121508719730829)) (lf 69823216672815) (lf 52232641437727) (lf 3211529)) (node (lf 99517145063557) (lf 7047094343) (lf 7449944103) (lf 3293515))) (node (node (node (lf 15944059559941) (lf 9664225296) (lf 15944059559941) (lf 15944059559941)) (lf 11879702671) (lf 5839151123) (lf 141303419347177)) (node (node (lf 12282159239) (lf 1925283) (lf 12282159239) (lf 12282159239)) (lf 450601) (lf 53332555817045) (lf 14020088513050675216444)) (node (node (lf 105014032031895) (lf 15772319828) (lf 105014032031895) (lf 105014032031895)) (lf 4228358177) (lf 140202699579551) (lf 3522845)) (node (lf 100616656707719) (lf 1794243) (lf 7584161833) (lf 3391835))))) (node (node (node (node (node (lf 286739) (lf 3318163) (lf 286739) (lf 286739)) (lf 22542605918217) (lf 7315497029) (lf 131957033566376)) (node (node (lf 95118293049477) (lf 125353990062096) (lf 95118293049477) (lf 95118293049477)) (lf 12819226767) (lf 14430134419) (lf 9445818464107210014896)) (node (node (lf 118209782145171) (lf 17046683683) (lf 118209782145171) (lf 118209782145171)) (lf 94905178124558541550665754) (lf 68725718605853) (lf 1153060609606910172)) (node (node (lf 8191210140627843104918) (lf 125358687682646) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 401441) (lf 9371954918371161129118) (lf 3227941))) (node (node (node (lf 2483200005) (lf 3424615) (lf 2483200005) (lf 2483200005)) (lf 1044931881915957384) (lf 6375989319) (lf 68726792429613)) (node (node (lf 927837191354310790) (lf 125354795368476) (lf 927837191354310790) (lf 927837191354310790)) (lf 97318390276241) (lf 1761367) (lf 679987)) (node (node (lf 1269787) (lf 12080144436) (lf 1269787) (lf 1269787)) (lf 8389107765) (lf 139103322218709) (lf 1153061708313116862)) (node (node (lf 123705863954589) (lf 139653278580836) (lf 123705863954589) (lf 123705863954589)) (lf 6778560517) (lf 141302345474209) (lf 3424565))) (node (node (node (lf 4764917767) (lf 3359091) (lf 4764917767) (lf 4764917767)) (lf 3288702989) (lf 6510223439) (lf 8523751535)) (node (node (lf 14161207443) (lf 125354929586206) (lf 14161207443) (lf 14161207443)) (lf 6863008549520194945170) (lf 6510288983) (lf 8523800663)) (node (node (lf 981886983952621714) (lf 125356540198966) (lf 981886983952621714) (lf 981886983952621714)) (lf 1135011022429847708) (lf 69825498701915) (lf 3260675)) (node (lf 1351717) (lf 581639) (lf 107598678076771388835266596) (lf 3547567))) (node (node (node (lf 2751602697) (lf 3441023) (lf 2751602697) (lf 2751602697)) (lf 3288719399) (lf 132505178579089) (lf 62129856716849)) (node (node (lf 47832447049751) (lf 14227767331) (lf 47832447049751) (lf 47832447049751)) (lf 30239992635415) (lf 104576584825608357357961242) (lf 8523833403)) (node (node (lf 990895282853224588) (lf 1925315) (lf 990895282853224588) (lf 990895282853224588)) (lf 105015642808479) (lf 123710025195735) (lf 3227925)) (node (lf 125905692565637) (lf 12101532535097922191368) (lf 13208400238713250562086) (lf 3391829)))) (node (node (node (node (lf 1335429) (lf 3473761) (lf 1335429) (lf 1335429)) (lf 92919941079177) (lf 14027432133) (lf 1007723)) (node (node (lf 1171471) (lf 139647641436176) (lf 1171471) (lf 1171471)) (lf 1450033) (lf 51132995510293) (lf 974965)) (node (node (lf 118209782145159) (lf 11274838056) (lf 118209782145159) (lf 118209782145159)) (lf 12819325083) (lf 68725987057741) (lf 2089087)) (node (node (lf 1318945) (lf 138552827412566) (lf 1318945) (lf 1318945)) (lf 581699) (lf 53332690051105) (lf 3227943))) (node (node (node (lf 13221568645) (lf 3178861) (lf 13221568645) (lf 13221568645)) (lf 10994736881380318609442) (lf 7449731087) (lf 139104396091621)) (node (node (lf 6493974569610265067656) (lf 138548935098396) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 797232803100295312) (lf 103367511405016791359471638) (lf 2056371)) (node (node (lf 10404224882845128286226) (lf 123157382692916) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 68723570810909) (lf 139103322218653) (lf 141304359002337)) (node (node (lf 15100813469) (lf 16913358972) (lf 15100813469) (lf 15100813469)) (lf 125908377247941) (lf 9445746397715736690848) (lf 3473719))) (node (node (node (lf 13355786375) (lf 3187075) (lf 13355786375) (lf 13355786375)) (lf 7315365933) (lf 7583965261) (lf 69826572574767)) (node (node (lf 29139004465171) (lf 138549069316126) (lf 29139004465171) (lf 29139004465171)) (lf 4094074901) (lf 14564384981) (lf 7986667575)) (node (node (lf 85837127663781805736280084) (lf 138550679928886) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 4228309039) (lf 53332690001951) (lf 3391749)) (node (lf 55528357404677) (lf 963883583311200390) (lf 128108474179749) (lf 3424585))) (node (node (node (lf 11342520455) (lf 85771570872336) (lf 11342520455) (lf 11342520455)) (lf 4228243495) (lf 1080987069898670224) (lf 13577312605488510992432)) (node (node (lf 10256777044238822162438) (lf 15033172003) (lf 10256777044238822162438) (lf 10256777044238822162438)) (lf 100617327796375) (lf 14832853147) (lf 17114816699)) (node (node (lf 86441664369572614550798350) (lf 16913031292) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 860289795624386718) (lf 123710025162911) (lf 3326231)) (node (lf 1368103) (lf 1695949) (lf 7584161893) (lf 3539285)))) (node (node (node (node (lf 1597575) (lf 3375461) (lf 1597575) (lf 1597575)) (lf 128104447402121) (lf 14832738501) (lf 2056427)) (node (node (lf 96216999387271) (lf 92369446043676) (lf 96216999387271) (lf 96216999387271)) (lf 7583703085) (lf 102762974708232082422267924) (lf 1007735)) (node (node (lf 14563860617) (lf 123156577386536) (lf 14563860617) (lf 14563860617)) (lf 9224227824150620029082) (lf 51132995575837) (lf 14093884496544365527102)) (node (node (lf 2214846481) (lf 15772418144) (lf 2214846481) (lf 2214846481)) (lf 1630403) (lf 12986944728738600452128) (lf 3195179))) (node (node (node (lf 882795696314450053) (lf 3285391) (lf 882795696314450053) (lf 882795696314450053)) (lf 1433763) (lf 16040730831) (lf 139104127590605)) (node (node (lf 7674638256168252850312) (lf 92369580261406) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 3691421747) (lf 999917878962176198) (lf 137454121795762)) (node (node (lf 102815008792731) (lf 131953475846196) (lf 102815008792731) (lf 102815008792731)) (lf 139100906021045) (lf 139103053652125) (lf 17249050849)) (node (node (lf 303139) (lf 139654083887216) (lf 303139) (lf 303139)) (lf 954875284410613892) (lf 1053967672365564066) (lf 3391803))) (node (node (node (lf 11208417415) (lf 3416479) (lf 11208417415) (lf 11208417415)) (lf 15906250925) (lf 6510223377) (lf 140203907735727)) (node (node (lf 46731190509573) (lf 12080021539) (lf 46731190509573) (lf 46731190509573)) (lf 103366241173668) (lf 15101272277) (lf 2097368)) (node (node (lf 121506840682651) (lf 14362001475) (lf 121506840682651) (lf 121506840682651)) (lf 8523341855) (lf 52232909938719) (lf 3514795)) (node (lf 99517413531813) (lf 5973270597) (lf 1044961022799544484) (lf 3195211))) (node (node (node (lf 11342585993) (lf 92368640737296) (lf 11342585993) (lf 11342585993)) (lf 7449468943) (lf 6107603027) (lf 132507192107241)) (node (node (lf 10671546503) (lf 876579) (lf 10671546503) (lf 10671546503)) (lf 100617260679318) (lf 16846119067) (lf 68727731888189)) (node (node (lf 105014166282391) (lf 123159530176596) (lf 105014166282391) (lf 105014166282391)) (lf 1144019320927797406) (lf 140202699612319) (lf 3293467)) (node (lf 88858040197222780681601030) (lf 1695939) (lf 860201) (lf 3473751)))) (node (node (node (node (lf 1089541) (lf 3506533) (lf 1089541) (lf 1089541)) (lf 792726454291169416) (lf 8707854109071898083468) (lf 62129722662957)) (node (node (lf 113811198713999) (lf 13087506460) (lf 113811198713999) (lf 113811198713999)) (lf 91882494582086001678942224) (lf 120960776315090) (lf 1007699)) (node (node (lf 14496825494) (lf 131952670539816) (lf 14496825494) (lf 14496825494)) (lf 8389107771) (lf 105181121517887267174711324) (lf 141304358756543)) (node (node (lf 6509830173) (lf 15301697636) (lf 6509830173) (lf 6509830173)) (lf 5704884293) (lf 141302345490653) (lf 3326251))) (node (node (node (lf 4764803079) (lf 3457393) (lf 4764803079) (lf 4764803079)) (lf 1925307) (lf 14966972559) (lf 8855504637150434525356)) (node (node (lf 1812111379) (lf 13087522846) (lf 1812111379) (lf 1812111379)) (lf 12550840499) (lf 999917328870719638) (lf 7852564565)) (node (node (lf 120407194820755) (lf 13087719478) (lf 120407194820755) (lf 120407194820755)) (lf 139100905971869) (lf 9298167940976811278492) (lf 3187075)) (node (lf 1351843) (lf 5839118407) (lf 59930162274341) (lf 3408193))) (node (node (node (lf 1140924423) (lf 3539325) (lf 1140924423) (lf 1140924423)) (lf 12684992653) (lf 123709085573265) (lf 1080995317913600174)) (node (node (lf 1237015) (lf 548899) (lf 1237015) (lf 1237015)) (lf 1499191) (lf 6376104027) (lf 8523849851)) (node (node (lf 846764701413228684) (lf 15301640259) (lf 846764701413228684) (lf 846764701413228684)) (lf 69823216672799) (lf 69825364418591) (lf 3227913)) (node (lf 125906229469349) (lf 5973352517) (lf 7449894951) (lf 3342667))) (node (node (node (lf 24740957921293) (lf 13087408144) (lf 24740957921293) (lf 24740957921293)) (lf 16040468655) (lf 14430150867) (lf 141303419347121)) (node (node (lf 14429642887) (lf 16107044899) (lf 14429642887) (lf 14429642887)) (lf 434217) (lf 68725987057755) (lf 14020088513050138345532)) (node (node (lf 122606218076311) (lf 131955623329876) (lf 122606218076311) (lf 122606218076311)) (lf 516145) (lf 140202699514015) (lf 3359007)) (node (lf 819750800968704162) (lf 1925339) (lf 16175145189) (lf 3440987))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3375457) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 2751782921) (lf 7315628109) (lf 893035)) (node (node (lf 112710479093893) (lf 15771762704) (lf 112710479093893) (lf 112710479093893)) (lf 16040583343) (lf 14698569875) (lf 8892402629997261095088)) (node (node (lf 100615985488007) (lf 17046986878) (lf 100615985488007) (lf 100615985488007)) (lf 12819341499) (lf 53332555767885) (lf 1153060609606910140)) (node (node (lf 8191210140627843104910) (lf 14362173526) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 1441185969645944864) (lf 9371954918370892693662) (lf 3309861))) (node (node (node (lf 4630683653) (lf 3457383) (lf 4630683653) (lf 4630683653)) (lf 1044931881915941000) (lf 7449731143) (lf 110016382146554406048989228)) (node (node (lf 1187857) (lf 10469859356) (lf 1187857) (lf 1187857)) (lf 132503030833321) (lf 103367511432038939215151174) (lf 111830139851395718072385586)) (node (node (lf 17044376608787) (lf 13087703092) (lf 17044376608787) (lf 17044376608787)) (lf 8389107757) (lf 123709890928797) (lf 1148555359906676926)) (node (node (lf 10805829777) (lf 16107044971) (lf 10805829777) (lf 10805829777)) (lf 55531042086981) (lf 9445746397716005191888) (lf 3473717))) (node (node (node (lf 4765048839) (lf 3391859) (lf 4765048839) (lf 4765048839)) (lf 7315267629) (lf 7583965263) (lf 7584211023)) (node (node (lf 12013756563) (lf 10604077086) (lf 12013756563) (lf 12013756563)) (lf 1482805) (lf 6510288981) (lf 8523800631)) (node (node (lf 1286173) (lf 12214689846) (lf 1286173) (lf 1286173)) (lf 1564735) (lf 53332690034719) (lf 3293443)) (node (lf 55528894308389) (lf 5839118407) (lf 107598678076773038304034852) (lf 3227973))) (node (node (node (lf 9740061023700435124228) (lf 3473791) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 4228259887) (lf 132506252353681) (lf 62129722695761)) (node (node (lf 47832446984199) (lf 14228414548) (lf 47832446984199) (lf 47832446984199)) (lf 93696104730988573316399126) (lf 14967087323) (lf 17114833147)) (node (node (lf 1302559) (lf 16107044931) (lf 1302559) (lf 1302559)) (lf 140200551833775) (lf 140202833862875) (lf 3326229)) (node (lf 125906229436549) (lf 12101532535098593296392) (lf 13208400242012188098598) (lf 3424597)))) (node (node (node (node (lf 1597573) (lf 3490145) (lf 1597573) (lf 1597573)) (lf 128104447402149) (lf 14832771277) (lf 1941739)) (node (node (lf 25840603766799) (lf 86871887822876) (lf 25840603766799) (lf 25840603766799)) (lf 3288719377) (lf 102762974726248130400632900) (lf 1007733)) (node (node (lf 7896026205551422750854) (lf 13087604776) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 16845889723) (lf 53332555702301) (lf 14093884496544902529118)) (node (node (lf 18144022470673) (lf 139652339056726) (lf 18144022470673) (lf 18144022470673)) (lf 680003) (lf 12986944728738600517712) (lf 3309863))) (node (node (node (lf 11074117765) (lf 3309933) (lf 11074117765) (lf 11074117765)) (lf 1433773) (lf 100949364644900102929432590) (lf 132507057823949)) (node (node (lf 7674566190327676371080) (lf 139648446742556) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1080961229026328744) (lf 103367511432038939215052822) (lf 1859795)) (node (node (lf 10404368998033204142098) (lf 125356405981236) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 68723570745373) (lf 139103053717709) (lf 17249067249)) (node (node (lf 15100813457) (lf 17046683755) (lf 15100813457) (lf 15100813457)) (lf 125907840311429) (lf 9445746396616225063072) (lf 3506487))) (node (node (node (lf 10134610055) (lf 3219847) (lf 10134610055) (lf 10134610055)) (lf 11879686309) (lf 62128917192781) (lf 8523735119)) (node (node (lf 46731190509587) (lf 139648580960286) (lf 46731190509587) (lf 46731190509587)) (lf 3557072917) (lf 15101272279) (lf 17248887001)) (node (node (lf 85837127663781805736280076) (lf 139650191573046) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 4228309023) (lf 69825498701903) (lf 3416479)) (node (lf 55528894275589) (lf 113263053914246) (lf 130307497435301) (lf 3457353))) (node (node (node (lf 9731907717) (lf 86871082516496) (lf 9731907717) (lf 9731907717)) (lf 3154436111) (lf 1080987069898653840) (lf 13577312605488510795824)) (node (node (lf 10671546515) (lf 15033720928) (lf 10671546515) (lf 10671546515)) (lf 105015642742935) (lf 14967070931) (lf 9372081034554964132026)) (node (node (lf 86441664369572614550765582) (lf 17046683715) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 1144019321196298414) (lf 140202833862815) (lf 3162395)) (node (lf 3691323431) (lf 1679555) (lf 860261) (lf 3359063)))) (node (node (node (node (lf 1335443) (lf 3391845) (lf 1335443) (lf 1335443)) (lf 128104984289445) (lf 15906480325) (lf 1941613)) (node (node (lf 113809185431687) (lf 98966515908636) (lf 113809185431687) (lf 113809185431687)) (lf 3288670225) (lf 102762974726246480931749908) (lf 974931)) (node (node (lf 14563942537) (lf 125355600674856) (lf 14563942537) (lf 14563942537)) (lf 1548349) (lf 68725718556701) (lf 14093884494345342271550)) (node (node (lf 53328528793617) (lf 131956428636256) (lf 53328528793617) (lf 53328528793617)) (lf 1728707) (lf 12986944728738332016672) (lf 3244331))) (node (node (node (lf 1105927) (lf 3375473) (lf 1105927) (lf 1105927)) (lf 1532079) (lf 14966972615) (lf 139104127590573)) (node (node (lf 7674638256168252833928) (lf 98966650126366) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3959857203) (lf 999917878962176150) (lf 8389566565)) (node (node (lf 120407194837147) (lf 138550545711156) (lf 120407194837147) (lf 120407194837147)) (lf 139100906021021) (lf 9298167940976811344076) (lf 17248952545)) (node (node (lf 319523) (lf 139654889193596) (lf 319523) (lf 319523)) (lf 1026932878448541828) (lf 1876069) (lf 3277117))) (node (node (node (lf 13355901063) (lf 3441021) (lf 13355901063) (lf 13355901063)) (lf 12684992677) (lf 7583965201) (lf 132507191861423)) (node (node (lf 46732801187861) (lf 12080930868) (lf 46732801187861) (lf 46732801187861)) (lf 12617949362) (lf 15101272277) (lf 1900760)) (node (node (lf 103914654638221) (lf 14362894422) (lf 103914654638221) (lf 103914654638221)) (lf 69823216705591) (lf 69825364451359) (lf 3547567)) (node (lf 95119098552453) (lf 7047012421) (lf 1062975421309026468) (lf 3244363))) (node (node (node (lf 756683911430455428) (lf 98965710602256) (lf 756683911430455428) (lf 756683911430455428)) (lf 11879702695) (lf 5704933395) (lf 141303419363565)) (node (node (lf 12282224791) (lf 1925155) (lf 12282224791) (lf 12282224791)) (lf 104465886920854) (lf 9224371956933029675162) (lf 14020088513050675347548)) (node (node (lf 122606352326807) (lf 125358553464916) (lf 122606352326807) (lf 122606352326807)) (lf 516157) (lf 140202699579599) (lf 3326235)) (node (lf 100617059377319) (lf 1794255) (lf 7584161893) (lf 3490135)))) (node (node (node (node (lf 1409359877) (lf 3539301) (lf 1409359877) (lf 1409359877)) (lf 1044931881915957412) (lf 5436465223) (lf 68727060930637)) (node (node (lf 96217938911367) (lf 116558702215196) (lf 96217938911367) (lf 96217938911367)) (lf 97318524493969) (lf 118761551708356) (lf 1007667)) (node (node (lf 14496743560) (lf 138549740404776) (lf 14496743560) (lf 14496743560)) (lf 68723570860085) (lf 123709890978005) (lf 1153061709118554334)) (node (node (lf 6509830161) (lf 15772450916) (lf 6509830161) (lf 6509830161)) (lf 6778626117) (lf 141302345490593) (lf 3211569))) (node (node (node (lf 1543626759) (lf 3482023) (lf 1543626759) (lf 1543626759)) (lf 1053944579064430754) (lf 16040714383) (lf 9298240007368015970476)) (node (node (lf 1812127763) (lf 116558836432926) (lf 1812127763) (lf 1812127763)) (lf 12148170899) (lf 1777753) (lf 7852564533)) (node (node (lf 981871590655615122) (lf 116560447045686) (lf 981871590655615122) (lf 981871590655615122)) (lf 139100905906333) (lf 9298167940976408625308) (lf 3195139)) (node (lf 1368227) (lf 647239) (lf 107598678076773038304280644) (lf 3440961))) (node (node (node (lf 2751537159) (lf 3359103) (lf 2751537159) (lf 2751537159)) (lf 15906349229) (lf 132505178595473) (lf 1144045712696787118)) (node (node (lf 47830836371475) (lf 1597475) (lf 47830836371475) (lf 47830836371475)) (lf 3691405335) (lf 6376087635) (lf 8389615707)) (node (node (lf 990879889489084556) (lf 15302418532) (lf 990879889489084556) (lf 990879889489084556)) (lf 105015911309471) (lf 69825364353055) (lf 3293449)) (node (lf 125905424130181) (lf 7047094341) (lf 13208400242012188328006) (lf 3391821))) (node (node (node (lf 86321394720901) (lf 116557896908816) (lf 86321394720901) (lf 86321394720901)) (lf 12819226791) (lf 14698586323) (lf 141303419314385)) (node (node (lf 14429905047) (lf 16107462768) (lf 14429905047) (lf 14429905047)) (lf 171527438237736) (lf 53332555816989) (lf 14020088509751603462204)) (node (node (lf 122608365592727) (lf 138552693194836) (lf 122608365592727) (lf 122608365592727)) (lf 516129) (lf 9371954918371161194702) (lf 3408159)) (node (lf 783718705347707014) (lf 1053962173398220994) (lf 132506789388457) (lf 3178845))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26e61e084c5094d 0x26ee1e38549094d 0x26f6034806f0035 0x7860f0833905b5) (w 0xb6a4dfc2bb05e5 0x1b7438949c183b6 0x2716363835d1387 0x5724e3c4730955)) (q (w 0x123a4e4c25704b2 0x1fa44e5c6f70d3a 0x206c3a8875310ae 0xe842fb85c71032) (w 0x1a7438947538c32 0x215440b49cd8d2e 0x12a24e8c839139f 0x12d2254c4af0d2e))) (q (q (w 0x21843f744af8aee 0x12a44eac7c913a7 0x275e1e085f507ca 0x214a4ecc5511389) (w 0x277640489db90aa 0x27862c989df8dee 0x1c42051c2890145 0x25c05849e38c8a)) (q (w 0x1c7a04bc3ff0116 0xc240a249e58d56 0x12724f3c15f02ca 0x1c124f4c7050d56) (w 0x130c24949eb8dce 0x3e425b49ed88e6 0x27c6430885e93df 0x1bec38989f390a2)))) (q (q (q (w 0x27d636e86c50aba 0x27de07780f50035 0x130c4fcc0e50959 0x20e24fdc4730d9a) (w 0x19ac37b89fd93b6 0x280639489ea93ff 0x177a501c9371272 0x21843f14a058b66)) (q (w 0x21543de4a078fde 0x282e42787d49413 0x201a506c6e70e11 0x284642f8a0f90c2) (w 0x281c24a4a138b2e 0x1d6442286a6942b 0x285e1b5823e908b 0x2866413883f0fe9))) (q (q (w 0x1b5250dc36905ed 0x1a842e14a1d8e5e 0x28861b482f2943f 0x2024511c8550fc9) (w 0x283e50787ee944b 0x283c2534a278b22 0x203e408880e9453 0x28ae1c385970f82)) (q (w 0x21a4516c80f0b29 0x28c642587e6945f 0x125e0a884970ef2 0x28ce253869d0e1d) (w 0x8fa51ac6e70e0d 0x6f40ea81dd133e 0x28e61a88712946f 0x214251dc8610f75))))) (q (q (q (q (w 0x1da40744a3d90c2 0x29060d08180947f 0x462521c1d5047d 0x6840c14a458342) (w 0x292620d870a948f 0x2084525c861106d 0x293e2bd84ba949b 0x19ca528c6ad0e0d)) (q (w 0x201c2cb4a5393a2 0x1e6c40287da94ab 0xb5a52bc22d07d6 0x10b45194a59857e) (w 0x1a4c24c44298852 0x1d2c3ce44918922 0x11f424e479d845a 0x296e0fd82f69467))) (q (q (w 0xbca52ec8090b31 0xcf43844a5f8586 0x27be2bd89ee94c3 0x298e2ca8a111389) (w 0xb5a532c5330939 0x1d2c3b64a678576 0x1e8e42a87a28edb 0x206c534c83f0fd1)) (q (w 0x29b62e1849514d7 0xb5a537ca250b31 0x7dc17b4a71867a 0xd861b0823e94e7) (w 0x126251dca3b10bd 0x20443f5449994de 0x29de39486d294eb 0x29e60d681a11185)))) (q (q (q (w 0x29ee0de81bf0445 0x208253ec56d0975 0x2a0640a8a7f90c2 0xbd2541c6e30e25) (w 0x1e6c1164a858d66 0x292e525885e8f37 0x14b45304a878e22 0x121c09d84f69513)) (q (w 0x1b0c51d89e28277 0x3cc00d4487870e 0x22f400d44f781fa 0x3f407988b39166) (w 0x27dc46048bd81f2 0x22f645e88eb12ae 0x254c47389f7117d 0x70417a88da9517))) (q (q (w 0x3fc46d4a8d837e 0xaec53844f789ee 0x3ec078801a951f 0x2a4e4b8894f1523) (w 0x1bea54ac84b10ad 0xa5c4404a978a22 0x2a6e02d81229533 0x25fa54ec3b1093d)) (q (w 0x131c4944a9f898e 0x2a8e2e989769543 0x1b7436389f31471 0x2a9e263893e954b) (w 0x214a554c4c71221 0xbe449f4a099412 0x2ab639789809557 0x18fa557c2fd1221)))))) (q (q (q (q (q (w 0x12fc36b4ab1882e 0x15fe278857e9567 0x2ad637d875710b9 0x1fca55bc39b07c1) (w 0x2aee4328ab99096 0x212c3e64abd894e 0xf9c560c80b157f 0x1c7a562c5971587)) (q (w 0x21243a04ac78dce 0x2b2e00387971593 0x17442ea825b0c7d 0x2b3e12d8226959b) (w 0x1ad2568c63f04aa 0xcec11f4ad38dde 0x2b5e16b8ad5866a 0xfac0038ac90fad))) (q (q (w 0x2b6640785969593 0x1c9a4efc9df0b1d 0x214c37d4adb8d5a 0x277437d4add8e9e) (w 0xb62570c59915bf 0x21243eb4a439486 0x2b9634d85c095c7 0x129a573c2bb05b1)) (q (w 0x2bae3628ae98a96 0x2bb63f288550f95 0x18d42e94aef87c2 0x2bc618b82d68c6b) (w 0xcde19b833f047d 0x1c4a579c1c70b85 0x15442cb8af59422 0x1d2c3a44af786aa)))) (q (q (q (w 0x95433e8ab08e93 0x7742e982270baa 0x123c35085be8cfb 0x1d2e3a787e5102e) (w 0x8fa40bc329070d 0xb6416b835f04ae 0x163a558c2bb137e 0x27642a88869101e)) (q (w 0x2bee4e9885095f3 0x1ebc57ec8110fed 0x2bfe160823e8f5f 0x164c37d837b1385) (w 0x1d44403885110ca 0x129c3f787f30eb2 0x1ae436e84730d8a 0x35c249437b8a12))) (q (q (w 0x16623acc6c10a16 0x28a42c94b0193ba 0x2c0e36684a69453 0x2c164a286191295) (w 0x1662581c4731605 0x2b7c2c94b0788a6 0x2c26507859295bf 0x1be2585c6ed047d)) (q (w 0x20443e84b0d8c42 0x2c4622c8596961f 0x215a589c3a1091d 0x1bdc2488b159462) (w 0x174c2ea86170736 0x1a742494b178d72 0x215c3f58b198df6 0x1e943d487510eaa))))) (q (q (q (q (w 0x1d0c3a080068eab 0x1d0e35c87548e83 0x1d463a887e70925 0x1b142498a0715d1) (w 0x110c341475588e6 0x1a2c20886408f4b 0x4d40c246418d0a 0xdee2a5837a8fd7)) (q (w 0x2512574c3a1125d 0xaec16a4b1b8742 0x2c7e22a8876963b 0x1ec2590c2bb1265) (w 0x2b041f147578eae 0xafc00d47b18b32 0x2c9630c891c9647 0xf9a593c3470e21))) (q (q (w 0x8b2594c4530bf6 0x1f2c1f04acb9596 0x2cb60f18b1c9657 0x1ec2597cac10b31) (w 0x114c1f047b188aa 0x1e5e3cb822c9663 0x16fa599cb150925 0x17e44d04b358d36)) (q (w 0x1f5e3eb83ea966f 0x2ce619c8333047d 0x1854356830b1485 0x123c34e86fa9487) (w 0x1d3e3a787e510a6 0x203441ec83f1079 0x2cf62cc86731677 0x2cfe2cc8ac107c1)))) (q (q (q (w 0x2d0622983a10bee 0x170c5a1c1c505b5 0x17dc1f04b458d42 0x1ca44d24b478742) (w 0x1cbc4d94b499346 0x1ccc4da4b4b8e52 0x12625a6cb4b136e 0x273c3e54b4f8a16)) (q (w 0x2d4e12b82d696a3 0x1f3a5aac7330da5 0x31c1624b57907e 0x2d6e576849496b3) (w 0x12525aec6370ba5 0x1c4a5afc5d50736 0x141c2474b618d3e 0x1cf439d800696c7))) (q (q (w 0x1cf606286b48e77 0x2baa585c6151615 0x1c82584c54b1612 0x11cc5754b658dce) (w 0x2da6285889896cf 0x1b5a5b5c02d0035 0x2ad43e14b6d8996 0x2dbe05a887e956b)) (q (w 0x1be25b8c70d0e71 0x2dd635d8b73864a 0x1dba5bbc541096d 0x283c2cb476f909a) (w 0x24825bdc4a916f3 0x32a5bec9130a96 0xbec45a4b7f8266 0x21843e44b819172))))))) (q (q (q (q (q (q (w 0x2de62298b789707 0x2e164a782fb1241 0x2e1e48982fb1281 0x244a5c4c2fd123d) (w 0x134c36b4b8b85fa 0x2e3e03780ae971b 0x4e6099813906e5 0x242a5c8c4d90dad)) (q (w 0x6ac4404b9385f2 0x2e5e399868a972b 0x25325ccc2f9129d 0x29bc3ac4b9b85f2) (w 0x482537c4730a16 0x16c1f34b9d834e 0x2e863a182d0973f 0x2b7a5d1c3550e25))) (q (q (w 0x2e9635d832d0326 0xf325d3c6190ded 0x11f425b43cd886e 0xe5425983cc9753) (w 0x2eae507858e879b 0x2c1a5d6cab9094d 0x282c4014baf9012 0xa040564a0b87d6)) (q (w 0x2e3e03f8b8e9763 0x252a5d9c29b070d 0x1ebc2564bb585f2 0x24a23d7c6cd05ce) (w 0x69c05a4bb79722 0x2eee17d89229773 0xd125dec85b174d 0x3142444bbf84ae)))) (q (q (q (w 0x152c36e8a389783 0x13643684bc38d8a 0x2f1e26d86d6978b 0x16fc5e4c39b0945) (w 0x2f3634d84f91797 0x2f3e37f8b15091d 0x185c2e94bd18742 0x2f5623e849e97a7)) (q (w 0x2e8a5ebc8611029 0x3dc1794ba38aba 0x27b458a86fa97b3 0x1aec19680d70a2e) (w 0x1a2c208868497b7 0x2f7614080a48823 0x1c62543ca870cd9 0x1ad238cc5df0d36))) (q (q (w 0xff430989651782 0x1a842ef4bc18c2a 0x27b25f0c4ad17bf 0x133c36a4be38a2e) (w 0x2f9e04c80b497cb 0x124a5f4c6450e1d 0x4ac52b4beb8a2e 0x2f5c42f4bed8252)) (q (w 0x2fc6525867097df 0x212c4324bf38e1e 0x2fde26a86d497eb 0x2fe6117823106e5) (w 0x20625fdcaed07d1 0x2ff637c8a95952a 0x159425a4bff8b8e 0x121425c4c018906))))) (q (q (q (q (w 0x281c2494105820a 0x20444144c03938e 0x301e22b8876980b 0x2082604c6bd0929) (w 0x2ccc37d4a3d947a 0x1b74605c5171667 0x28642564c0d8d72 0x1f42608c5e7181f)) (q (w 0x30162f287d1980a 0xbd2609c8551045 0xf9260ac05700b2 0x194452b4c1796a2) (w 0x1a842f24c198c9e 0x30764ea83e49837 0x7fa41dc84b1075 0x2a141798c1f84fe))) (q (q (w 0x1a842584c218d66 0x482611c3c10bbe 0x305460f4c258096 0x3fc25c82f505e6) (w 0x309e025811e983f 0xbd4179827f03fe 0x27b450384ac9853 0x11cc36483c10986)) (q (w 0x48c01582d89857 0x30be2ae89c4985b 0x30c60d48c2d13ed 0x19b2619ca810b81) (w 0x20a42f24c3593a2 0x1a8e3fb86a31022 0x177a103c2070bc9 0x1a8c3d747f78d36)))) (q (q (q (w 0x2062351c6c9095a 0x29ac2df47af9096 0x206630b87069023 0x2fca5facbf51049) (w 0x20fc4134bf38dba 0x304e60987e4904f 0x130c24a4c378bca 0x2a3261cc47315d2)) (q (w 0x307e60f8c3b81fe 0x6fc13b80fb03fd 0x2fb261ec2f105e6 0x186437c408f811e) (w 0xe8430c8bfe987f 0x26dc2ae88cc97ff 0x37417a4c41931a 0x20fc40d4c4383da))) (q (q (w 0xb5c1838bbe9037 0x20ec3e6483f85b2 0x1c2435682d68f9b 0x171a41dc48f09f2) (w 0xb5c0e286ad1032 0x306c256481985b6 0xc5609a8314977f 0xb6a622cabb138d)) (q (w 0xfec5694c478056 0x127a569c3970732 0x2dae35982bf16d6 0x262a624c64512f9) (w 0x2f5c3f74c4b8782 0xe8425685c317af 0x30ba626c5b30782 0x1b34072855d188a)))))) (q (q (q (q (q (w 0x313e4fe8672988b 0x311c5914c518dee 0x1ac416a4b2385ae 0x315635882d898a7) (w 0x31123a4c749000d 0x29a42474c578986 0x1941f447cf8f9e 0x31664de812294d3)) (q (w 0x232a62dc3c10d45 0x316262ec94b01ca 0x1b145d14c5981e6 0x3186183837298bf) (w 0x1de425381690299 0x1f9c42a884b0fe2 0xd544fa41698fca 0xd861b383608ef3))) (q (q (w 0xb623f2c2370689 0x52c0b547e783ce 0x1f8c3c08495091e 0x1fbc3f988611096) (w 0x11cc26183a10956 0xa0c17847818d7a 0x1b9c1b387210fdf 0x26fc13f82f498c7)) (q (w 0x28ec38b4c658576 0xf9a51dc645070e 0x115c32286710f9a 0x31a62d985e098cf) (w 0x31ae4df8c6518c1 0x43a5a9cb5305b1 0xf92636c00b0012 0xd1c17b4b5b96b6)))) (q (q (q (w 0xb5a638c1ed18df 0xaec08e81a918d6 0x31d62cf812098e7 0xd825a1c3171685) (w 0x222263bc9bf16a6 0xbc214bc299052e 0xd1411b830703fe 0x3ec39a8203035a)) (q (w 0x31e615d82d716a6 0xe64569830b0d69 0x30b45488965072e 0x1cc415d82d718f2) (w 0x1ae43bc430b8e6a 0x1b52569c3290a2e 0x1b543988c730616 0x19142f98c228617))) (q (q (w 0x1de2611c55d0d8a 0x308a639c5170652 0x219442587f3104a 0x80c6188b8118be) (w 0x1b7439b894b127a 0xbec4a78735129a 0x37418586d50e62 0x130c1e08c668fe7)) (q (w 0x26f45b58879127e 0x31b40d4812300b6 0x12944a5893d0012 0x26f636b85eb057e) (w 0x218444c87bb102d 0x48c42f818d035a 0x2e04024835518be 0x80c4de89f70036))))) (q (q (q (q (w 0x1cd44a686dd127a 0x252c14c8731129e 0x1b54185873705f6 0xe1a3f9c7f3057e) (w 0xc5c35b86f91412 0xb5c4a28b05031a 0xe1a40bc7e7185a 0x22641948517156a)) (q (w 0x217e35c818d035a 0x1be430b85d71609 0xe1c3de885510a6 0xb443c8317032a) (w 0x48c62c8b230056 0x205c35886b910be 0x214e49e84f701fa 0x12744dec5a50245))) (q (q (w 0x1acc429893f16d6 0x13dc5c08355102e 0x1fcc4a080fd01f2 0x253436e893d0406) (w 0xa64398894f0e6a 0xc2c39b82fb1296 0x1f143e144f78daa 0x21ac3f9c3870f87)) (q (w 0xd5462f8329102f 0x6a40d68b811132 0x214e08e86dd031a 0xd5423e885f127d) (w 0x6a42cf8b81096e 0xd541c3485f8dba 0x250442f811c93ef 0x252c14c84f710a6)))) (q (q (q (w 0x1cdc17d894f129a 0x1b5418587310e6a 0xa040c4430b8406 0x19ca27bc36505ee) (w 0xd844df485388ae 0xf042d985e490bf 0x2c8e0c88780956b 0x15745d18abb0955)) (q (w 0x31aa5b5c6c50dba 0xaec16b8c651562 0xaec5a9885f1703 0x2ad63648ab49847) (w 0xc2a618c6dd0df5 0xf041f2430b89b6 0x19141e08c1098b3 0x318c56a4c798d8a))) (q (q (w 0x2e0c1f24c638576 0x208655a83a11042 0x2ffa5c1c05505e1 0x2fd438b4bff8d72) (w 0x1b141e086450bce 0x31f626189c698f7 0x3082412c84b1049 0xb7461d484b982a)) (q (w 0x7040de82d89877 0xd2185c30b18ff 0x35c5f54c818736 0x11cc6014c838d82) (w 0x32161e084a69807 0x174a643c02d093d 0x15745d64c8984aa 0x136c36a4bad90ca)))))))) (q (q (q (q (q (q (q (w 0x1b7440b8ba29917 0xca4646c6c506aa 0x225c49b8939052e 0x1cd439b82fd116e) (w 0x6b40d78c8b0e62 0xa5e185818d0352 0x4723c1c7c50f05 0x2dac45b4c8f81ee)) (q (w 0x130c08e80dd01ee 0x136c18589371272 0x322c39a8731052e 0x301a648c2fd08e6) (w 0x15740918bf300de 0x249c07b8a91116e 0x17ac322811d0d8a 0x24e449a8b910532))) (q (q (w 0x136c18589371252 0x1cdc39a8731052e 0xa5e17e8c911916 0x136c25b86b31851) (w 0x167c08e4a9181fe 0x3fc5f28a9117e7 0x136c18582031256 0xc2c5dd82fd052e)) (q (w 0xeec25c429785fa 0xa5c17e88d69523 0x1b745d142978616 0x253419488988617) (w 0x1c8c32a8b0a9747 0x2b8c3e34c078e4a 0x3dc51047c787d6 0x301a614c2bb15c7)))) (q (q (q (w 0x3944a64a17942e 0xd8c3914c91919a 0x268a649cb0b047e 0xafc0874c958742) (w 0x9640f44c978576 0x10fc0514c99805e 0x2f760288bdc8147 0x7f264cc1bd1931)) (q (w 0x70416241fd837e 0x1bbe30a86ee858b 0x196a32fc6110cbd 0x184432e465b8c22) (w 0xf3e1ca83ce8cbb 0xeca2dac3990b69 0xe5c24443b38726 0xed61c983b48913))) (q (q (w 0xee21dbc393076d 0x6fc10043b98726 0x7fe0df81fe8403 0x18f21e8c39507a1) (w 0x183c31f463d8c1e 0x7a60de81e88c7f 0x2d620f5c1bd03d5 0x13345ea4b598622)) (q (w 0x18ae303862a9937 0x189a314c6070c51 0x6dc0fa46278c0e 0xeae1c583aa83eb) (w 0x194a0e8c1b503a1 0x6d40e946538c12 0x2a4e4838a9283a7 0x2e3a5b3c4c116cd))))) (q (q (q (q (w 0x17bc55a4b8f8356 0x26e636489b8956b 0x26ea64ec6c313c5 0x1b1c51c49bb8d92) (w 0x2fae35c8bea9473 0x1d52185c6c50615 0x183c56847558982 0x29be2608a6e95a3)) (q (w 0x10a23a9c6b70ea5 0x131c5a044298ab2 0xdee260837a9683 0x30425d2c5111749) (w 0x1b0c38c4c118d92 0x2ffe2fb8bfe8e33 0x31ea51dc6c31475 0x17c463c4c7b8be2))) (q (q (w 0x30663048c1898f3 0x319a558cc651561 0xb7460f4c678be2 0x25e00a8096983f) (w 0x1a626c6c91899 0x1cfc00347478e8e 0x1e3a280068e7f 0x8b2014c74d0051)) (q (w 0x1e5411647458f26 0x8b63cc822c8e9b 0xfaa182c7b50609 0x1f541f547938fa6) (w 0x1e663ec83ea8f2b 0xfaa3dac7db07d5 0x1f7c20543eb8fba 0x10be3f0842e8817)))) (q (q (q (w 0x13923e9c7fb09c9 0x211c35344e58ffa 0x1df6430877c8d4f 0xa2217c861085d) (w 0x2154182402990aa 0x102e42a840a860b 0x1a9a3e9c8550fa5 0x1f143bd46a790aa)) (q (w 0x1d1642687448ef7 0x1cfa3c9c84d0f25 0x213c3a6473f909e 0x1e5642787948e9b) (w 0x1d923aec8490eb9 0x21243c247659092 0x1e36424878c8f0b 0x1a3d9c8490f65))) (q (q (w 0x20d41164007906a 0x1e6641a8798845b 0x1dd23afc8050ebd 0x20143a34775900a) (w 0x1ed640287b48e8f 0x1dda3c4c7b90f11 0x1ee43c847778f72 0x1d863dc87608f23)) (q (w 0x6a3b3c7b90ecd 0xfd400d47b992ca 0xe5e1cb801a87eb 0x6a1c9c3930035) (w 0x258c00d47c591be 0xe261c4801a8fab 0x6a1cac3950035 0xfbc00d43998732)))))) (q (q (q (q (q (w 0xfee1fd801a87df 0x6a3ecc90f0035 0x254c00d47db92be 0x1f7e4b6801a8fbb) (w 0x6a3f0c9710035 0x255c00d47fb92d2 0x201649e801a8ffb 0x6a41ac95b0035)) (q (w 0x21f400d4847924e 0x6e44e801a9093 0xffa00cc01907fd 0x3c1ff484d91c6) (w 0x5600a83fe801f 0x1ee21ffc8fb1099 0x70c2da47b991f6 0x21360e08b588b6b))) (q (q (w 0x1f523e2c1b30f89 0x23841c447d591f2 0xe660e183988713 0x1f6a3ecc8d30fb1) (w 0x239c3ee47db91e6 0x1f7e48187de8fbb 0x1fea3f0c9070fc1 0x23ac3fe47fb91fe)) (q (w 0x201646d88048ffb 0x211a41ac8ef1069 0x21cc424484791ae 0x6e449801a9093) (w 0x2bda214c6c50851 0x180433e484f8332 0x25e00480968cfb 0x22b242ac5ef1899)))) (q (q (q (w 0x7a2430c323064a 0x21ce16c8b530056 0x21f607d80f10725 0x47a449c6b7187d) (w 0xbc244ec02d18da 0x18c41a248df907e 0xb6c16c85d3057a 0x238e2ff81dd18aa)) (q (w 0xcb464181691855 0x145c1e0847301ae 0x23ee12f870882d3 0x9e4158490f8c7a) (w 0x24f612781ea924f 0x1bb45a9834505ad 0xafc16c46ed8d5a 0xbca4abc1dd12a7))) (q (q (w 0xe6c24f495b86c2 0xa6c30c885292bf 0x91c2028a5690a7 0x258e2e085c30c0e) (w 0x2b1c391828706d9 0xf0c3a049658dce 0x25a625584a908f6 0x25b62ad85550f69)) (q (w 0x26924b8c6451269 0x76c16c4af78742 0x225a61fc2bb16b3 0xe5a626c3250652) (w 0x1c1264fca8503f6 0x12041c9490f921e 0x328e251849d1943 0x1af41d4807b092d))))) (q (q (q (q (w 0x130c3648168892f 0x1bfc5e6889282d3 0x186441c89cf13b6 0x5ba5e6c6b710a6) (w 0x5bc048816b011e 0x3ec07887d8811f 0x3ec0788846994b 0x9e414280ac994f)) (q (w 0xb6c64c81649953 0x170434d86f69957 0x32b635b89cf13b6 0x32be23b84751591) (w 0xfa2658c45307d1 0x2d142474b2f965e 0x2d1651189cf0d7a 0x1c8a659c4cb0da9))) (q (q (w 0xaf416b4cb58dce 0x32e62a28a82996f 0x32ee224844f07d5 0x1c2a05fc0bf025d) (w 0x151c2c9412f8d5a 0x32f615e83148a8f 0x32fe32185410e3d 0x330630386090cd9)) (q (w 0x40e24281030195 0x330e3da882f0c55 0x32e4662ca110b25 0x123a663c4fb0a8a) (w 0x185c51a4cc989f6 0xe444ae896f0b7e 0x13ec2a34ccb8716 0x27c44e684928a8f)))) (q (q (q (w 0x164c40488071446 0xcc411687b6999b 0x1ede01983b68663 0x1c22667c1ef0bc9) (w 0x1f341f44cd18832 0x334e03f80b68f9b 0x33562d986450bbd 0x29266bc3590e25)) (q (w 0x17044784cd9887e 0x5aa66dc1b50376 0x18642df4cdd8f06 0xe444ae896b19bf) (w 0x1b744494ce18716 0x33964bf897719c7 0x1bea673c60d0ded 0xe2c2474ce98dc2))) (q (q (w 0x20b43144ceb871e 0x91c314c6070f26 0x33be30585c099db 0x33a2673c60719cd) (w 0x1142f24cf1863a 0x109421585de99e7 0x33ce0218cf299eb 0x5b267bc5b30b7d)) (q (w 0x101c6764cf98262 0x1834304870e99f7 0x33fe20385be99fb 0x1c12680c5b319e5) (w 0x181c6774d038c2e 0x341659a86f899df 0x2112683c0330725 0x9a467c4d098b66))))))) (q (q (q (q (q (q (w 0x6400a87da84d3 0x6f46834cf9801e 0x342e2a084ba9a0f 0x182c2df4d0d8776) (w 0x1b943884d0f8c0e 0x127c20a853c9a23 0x26c22f80b29a27 0x1ed441786268167)) (q (w 0x3c00a87fc905f 0xfa268ac9890032 0x1662560c5971582 0x11d42474ac39586) (w 0x1c5c34a87149a2f 0x1c2a38bc9f10e2b 0x2fd438a4d198dd2 0x347654a85be9a37))) (q (q (w 0x179268fc35b0f35 0xeec25d4d219046 0x349620a83b69a47 0x2c693c49d093e) (w 0x331666289c29a53 0x299a695c6dd15bd 0x1d5c4154c6b98d6 0x153c2a287b49a5b)) (q (w 0x153c2a287d69a5f 0x332623a8cc89a63 0x201a699c6c70e21 0x132c24e47178e2e) (w 0x273c6874d3588fa 0x25bc2bd88ba9a6f 0x34ee3948a349a73 0x11a259bc5fb166d)))) (q (q (q (w 0x14442c94d3d8862 0x185438f89b09a7f 0x7040de82d49a83 0x35063088d409a87) (w 0x25326a2c6ad05b1 0xc5c3a74d478a12 0x18643a54d49968a 0x16fa6a5c6bd0a12)) (q (w 0x1b2c6674d4d939e 0x19cc59d85949a9f 0x16d630985b49aa3 0x12d41cc871b0d69) (w 0x2894249471b820a 0x19726aac5931aa7 0x32d45638d57850e 0x33466688d3a9ab3))) (q (q (w 0x13e42858a611131 0x164c508870e9ab7 0x357636e870e9423 0x2c2c11f83630e41) (w 0x1c826afc2a90546 0x299a6b0c65506d6 0x1ce436a4d6398c6 0x358e3948d629acb)) (q (w 0x1b426afcd5f0d15 0x14243a94d678e5e 0xe7c31185be9ad3 0x105c1db4d6b8d6e) (w 0x35be67a85969adb 0x35c6211841f0bbd 0xeec1f04d6f9ade 0x194e41986529ae7))))) (q (q (q (q (w 0x20ce1c6838b07c1 0x8926a4c6b71a91 0x7dc1784d7583da 0x35e62b884b49aef) (w 0xf326bdc24b03a1 0x3040a243cd80ae 0x35fe26986d49afb 0x14fe29f83f10a75)) (q (w 0x27fa6c0c4550b2d 0x2e4a6c1c6450dba 0x1a9c4314d8586ca 0x362632e87209b0f) (w 0x224a6c5c7350da9 0x24226c6c86313b6 0x8dc1ba4d8f9726 0x1cc436a437186e2))) (q (q (w 0x186436e8a8686eb 0x15743628780950f 0x364e02587d89b23 0x362a6cac2bb05e9) (w 0x3fc08e4d9789b6 0x17262e4890e9b33 0x366e25682e31569 0x2f944908c731225)) (q (w 0x247c26d86b906ea 0x22540d488b51b2e 0x32944df4d9d835a 0x367e15d883f0fce) (w 0x36766ce8bf71221 0x121a6d0c9f11939 0x247436e83550536 0x121e39887371242)))) (q (q (q (w 0x225443a83291b3a 0x6a40d681af116a 0x36766cb891f031a 0x368e48488730245) (w 0x28e26d2c3c10959 0x13e44fa4da78a82 0x12c448886931946 0x21941e08ab913f6)) (q (w 0x22d4489855d185e 0x234c3ec80ef01e6 0x30be363804901ba 0x328e15d8c2d1949) (w 0x185c30c85d7122d 0x175c62786f88baf 0x1ae448e84570536 0x2f1c48887370bd6))) (q (q (w 0x21d418b849f0daa 0xac01686b10d66 0x1b74616806f188e 0x24241ba81231242) (w 0x30c5784c4f89b6 0xd4462787d9185e 0x48c0248ca31216 0x24241ba8921023a)) (q (w 0x9fc0ff4c2f89b6 0x329417982f50096 0x32743228bf0989f 0x21d41a384570536) (w 0x1f64025806905ee 0x1b7448e8c4f0586 0x1b5c49087370bd6 0x329426d83750daa)))))) (q (q (q (q (q (w 0x313e26d8ca50242 0x1f3622b87cd10a5 0x21d40ca84870da9 0x3412243c4db00de) (w 0x121c0914da98c32 0x313c08e80f7116a 0x30bc17c83251216 0x36746cb891f09b6)) (q (w 0x179c6388710890f 0x30be1e086dd0c8a 0xf3a627c3c118cd 0x12dc25c8569009a) (w 0x11ae037846a98cf 0x17626c9c2c31b25 0x3c03b4d9d8c2e 0x36ae2338461002a))) (q (q (w 0x17926d6c4db06e9 0x129c25486a105c6 0x2b126d7c9d314fe 0xf045bd4db18782) (w 0x131422a81971b67 0x1bc45a88750a9a 0x366465280f71226 0x36d608e80dd0246)) (q (w 0x36de24389151726 0xf946dcc5eb1721 0x12a406e811f00b6 0x202c4e98abf0782) (w 0x6342628593100e 0x127c24e84f90736 0x36ee6db8487122a 0x3294613cc2705e9)))) (q (q (q (w 0x1acc24087d91726 0x364c50d4dbd9b76 0x242c6528a21023e 0x15345be88b505f2) (w 0x364e2528487122a 0xe5421b84e70031 0x47c25c84b7009a 0x105417c890b194a)) (q (w 0x244c69a847d093e 0x36f6469891b1b7a 0x12dc07e80f30fb1 0x15046c9891308fa) (w 0x3fc5c94d939b7a 0x150423e84b71b7b 0x47c3598c869b7f 0xbe448580f71442))) (q (q (w 0x244c5be854d116a 0x364c24389151b7e 0x1afc1928da89b7f 0x274c1e084a89b53) (w 0x36fc6dd4dc1900e 0x1b1439489209b77 0x274c6d484ab123e 0x202440389cf13b6)) (q (w 0x36a626284530b2e 0x1ccc4908b6b123d 0x22d46d4891d0e5e 0x245c26280dd01ee) (w 0xe6c01683b1023e 0x186468e86fe9b53 0x26e26e1c6bf064a 0x371e4038dc593a6))))) (q (q (q (q (w 0x372e2628dc98b26 0x37362c98a0f0955 0x372a6e7c3c11451 0x242c6d484a309f2) (w 0x634243891505f2 0x11c46df8d931b6e 0x36ec36a8b910bd6 0xb46de811e9b53)) (q (w 0x36a4489847d093e 0x19fc69e4d939b26 0xfc404582790162 0x16145fc81b106e6) (w 0xb0417b871d02f2 0x30541e5805900a6 0x22e23e84b9096e 0x244c6d4c0ff096d))) (q (q (w 0x218a6dbc5410a9a 0x2b7a6ddc6dd15ba 0x320c1968dbd8d3a 0x164c4048a230d82) (w 0x1bc0914dbf8a12 0x374603487d89b97 0x1f8a6e9c4c11b65 0x375e2398dd59b8a)) (q (w 0x245c6ecc5fd0dad 0x11cc26384950742 0x4740378ca49bb7 0x1d6444a81ab0246) (w 0x374c22a88751bae 0x165a6e9c473098e 0x377622a8dd79b8e 0x47444a81ab10ea)))) (q (q (q (w 0x377e23984c701ae 0x376c48e84531bad 0x377c6ea8473098e 0x1b042398dd301ba) (w 0x376e39986d49ba7 0x1424229891f123a 0x377e26385930b2e 0x1b0428483251631)) (q (w 0x378e32287149bc3 0x1ca44908de586aa 0x247c6ed86d5123a 0x276c51184c71bc2) (w 0x377c40389f11012 0x27dc4904de18332 0x1b5448e87290536 0xf145644de79bb6))) (q (q (w 0x1b5c2f58ac5077e 0x1bfc3a786df080a 0x379c48f85090df6 0x6ac02d887508aa) (w 0x36408e811f112a 0x378406b82cd01a2 0x204c40487c313b6 0x374c48980ff1bbe)) (q (w 0x246448688d1098e 0x6646c989110d82 0x2c92564c487122a 0x276c49086ff0e5e) (w 0x164c56f88090dba 0x3fc54284b8964b 0x3fc42584ba9ba7 0x15346db89130d66))))))))) (q (q (q (q (q (q (q (q (w 0x24544698ac90a82 0x10dc1e74ac9890e 0x1646108db7896e 0x4726f0c0f711a6) (w 0x1acc5ec8de782f2 0x3dc6f084bb0972 0xbdc6f384b69bc3 0x378607b8de1150a)) (q (w 0x225443a845514dd 0x323c0c681a1034e 0x2b2445a8de11226 0x364c4888487122a) (w 0xe845a24ac99726 0x2c942c983171012 0x244a6c9c5090d7a 0x37862a0854d096e))) (q (q (w 0x247422c83a11581 0x37846c9891f1bb6 0x1b5c36a85eb1552 0x21cc45a88750d66) (w 0x6340d081ab00b6 0x121c48a811d023e 0x244448b8ac91212 0x12462387d89b27)) (q (w 0x9bc30e83309bcf 0x273c173816f0b82 0x204c40487570f06 0x1a6c3728a2b0b2e) (w 0x2aa41a886c7109e 0xa6c22c818d0aa2 0x6840d588b510ea 0x24744908de70246)))) (q (q (q (w 0x1b546ed85eb0e52 0x71415982bf0dae 0xcf448582db05ae 0x2464468891f151e) (w 0x244435e8909028e 0x116459e426f81ba 0x352452e43318536 0x17ac28483a108aa)) (q (w 0x1bc15f87d89bcf 0x6ac091804910e6 0x67c6f386d69bd3 0x2424488826f1552) (w 0x37ae284891e84df 0x364c6f4826f10e9 0x24242438915122e 0x1f9c652426f9592))) (q (q (w 0x191c3da4ca58576 0x1bec338879b0dbe 0x187c4ed883d19e2 0x2cf4404880d0c42) (w 0x2474229829b0b32 0x1b5c2f585fd1552 0x247c13185090d72 0x246c18b833d1672)) (q (w 0x234c48c890d11a2 0x36ca6c9c19f1222 0x244c2298de98a9a 0x3f4554891d116a) (w 0x1b5c3ec85fd01ea 0xb6c16b81e7057e 0x245406e819f1b26 0x9bc5648909090e))))) (q (q (q (q (w 0x1346858a2a9b27 0x1f9c16b8077062e 0x12e41dd8ac49a17 0x16c68586b31bc2) (w 0x244c0728de89a17 0xd82685c34f1a16 0x26fc5738b8103c6 0x114c14d8d0b1216)) (q (w 0x17ac2fe8aa9123a 0x29c469891b0dae 0x68445a811f033e 0x121c48a8d93023a) (w 0x29e564890904de 0x153419e8deb1b99 0xb5c0cc84730d9a 0x3cc15f88b51226))) (q (q (w 0x242c3ec8aa901de 0x328c06e804900de 0x21d40d5811d0246 0x24242438915014e) (w 0x2b2a053c9111592 0xe1c0f881f3052a 0xb6c159831705ce 0x1f6400e81e70fce)) (q (w 0x4a409380f301fa 0x234463e816b1226 0x1b2c06e8919121a 0x49e652890b069e) (w 0x1bfc62a839b0bad 0x79c19486b90e9e 0x3f439487d9123e 0x1544489892101e6)))) (q (q (q (w 0x276c4e981270a9a 0x201c3e187570f06 0x114c2cc88131012 0x1b542fe8aa9123a) (w 0x674488850b0dae 0x37842428912824f 0x36dc25c426f8a9a 0x3722565c4850baf)) (q (w 0x9bc565891308e6 0x1a40378aa90fb2 0x24442858127023e 0x1bc3ec4127833a) (w 0x47409180ef01ea 0x31f645a826f834e 0x3d40904127824e 0x177a651c069034e))) (q (q (w 0x2472652c647077e 0x154422989210e5e 0x213a685cddf0b32 0x1ca448e892108a6) (w 0x247c34b869d1bb6 0x20245118d49091e 0x1af455483a11a16 0x15446f14d0b9222)) (q (w 0x17ac6854d9386aa 0x6742858d7f0dae 0x225443a8127122e 0x24545648909014e) (w 0x2c4a685c911090e 0x15342c988091446 0x342c48984730982 0x245c35e819d0a16)))))) (q (q (q (q (q (w 0x29c44a8875024e 0x121c48a8ac91212 0x49e43a8c7d1222 0x24845be86451421) (w 0x1b543998729123a 0x1a3c34689130982 0x166263ec6b9123e 0x1914685c6711676)) (q (w 0x2484554829b08b2 0x376c39485eb123a 0x247c63e8d7f0dae 0x674488850b0d72) (w 0x29c44a8487122a 0x379c48f4c7d824e 0x17f46ed8aa9122e 0x37408f4db79222))) (q (q (w 0x6746db86d69bbf 0x24841dd8a4e9bc3 0x47c02d86451586 0x377a527c5eb01f2) (w 0xf0456184ad00b6 0x166440389d30d92 0x244c2398de78bd6 0x20f42f58671149e)) (q (w 0x116414d8599101a 0x378448e8aa90dae 0x24540ce89110a16 0x24240538895090e) (w 0x295a527c1271592 0x188430f86fb0dbe 0x1ca448f832919e2 0x191c6c986491242)))) (q (q (q (w 0x276c4f8883d0ce2 0x2cf44048807101a 0x246448688d10b32 0xa6c22c8aa9033a) (w 0x1b542f58db7123a 0x31f452788b50dae 0x142c5648909024e 0x121c48a819d1222)) (q (w 0x3732053c0a7112a 0x17345c8412789f2 0x127429787b7149f 0xb5c16d86b3093e) (w 0x2aa65648909014e 0x293e0198a4f03d1 0x127425186b305b2 0x1b5455487030676))) (q (q (w 0x2aa65648909014e 0x31f601985cd03d1 0x2c9448e872f16f9 0x1adc48984c5179a) (w 0x31b41378b2590ea 0x21cc0f4818d023e 0x247c48a89171b46 0x13e423e83170bd6)) (q (w 0xb645a98c7d0946 0x22d26d1c9090d66 0x6340cc811d01ea 0x247426284531bce) (w 0x368c3f385fd0fb2 0x244c63e84a309f2 0x120423e82d916a6 0x242448a86b308e2))))) (q (q (q (q (w 0x63407a811c9b47 0x20342a68599116a 0xf843e48b571b5e 0x121c48a84c50782) (w 0x127427c849f0736 0x47a6d7c6cb014e 0x36de07e84b9009a 0x114c3ec8daf1226)) (q (w 0x17f416c891d057e 0x121c48a83b10b9a 0x242424f8b910bd6 0x11a26d7c0a71592) (w 0xfdc05280b10cfe 0xd1429e822f04a2 0x3e40ac82bd0362 0xc408f812305b2))) (q (q (w 0xedc004802d0066 0x3f408f4de1882a 0x12746f0849e9bcf 0x37a654a86fe9bc3) (w 0x48c137818d1649 0x37841db802d113a 0x13e420a8daf122e 0xc5c6d1849f093a)) (q (w 0x2b244848487122a 0x17ac4858aa9123e 0x3492137c0a71722 0x127c24e8daf0066) (w 0x9bc16b82db0d66 0x2b2448480a71216 0xbc400481fe84df 0x367c41f823703d2)))) (q (q (q (w 0x31f42518159068a 0xb5c48a8b911b6a 0x9bc15d8b5305b2 0x2b2448480a7090e) (w 0x12409140a79552 0x32fc2ef426f823a 0x47244ec3c11372 0x29c36a4aa981f2)) (q (w 0x2b2662a85d4814f 0x1c9a580cb010dfd 0x2d4c0f44b258146 0x30a445a4d2585b2) (w 0x367e4898b7d0a9a 0x109c32686e514ad 0x27c425387150e26 0x29342f34da393a6))) (q (q (w 0x2c963568b249b5f 0x26e260dcc1b1371 0x1b1438988651572 0x11cc36d86e71242) (w 0x37862398dc69b6b 0x24245c781e905b5 0x18b411f8d85050a 0x247444a88b50c66)) (q (w 0x114c0ce819910ea 0x163c2c9844308aa 0x121c48a88d31236 0x13e46f080a7097e) (w 0x24446da87070e12 0x245426984d91226 0x7a61a380a7090e 0x22d41af8cb71b1d))))))) (q (q (q (q (q (q (w 0x121c48a85930332 0x13e46f080a7097e 0x136448989110e12 0x24540f4830f09a6) (w 0x123a0f4c0a7090e 0x361635e83a11baa 0x24743168d8f922e 0x13e46f0858f08a6)) (q (w 0x1c1e23987070e12 0xd4445a8bd91215 0x1b9c6da892106aa 0x244c48887070d5a) (w 0x121c48a84d309b2 0x7a60f480a7097e 0x1af41d0874b1071 0x18dc22989170cd6))) (q (q (w 0x190c33a823f123a 0xd8c1b584f90bd6 0x1c24369871f0c2e 0x1b9c69d8723116a) (w 0x244c5be89110a9a 0x234c48d84d309b2 0x24540f48541097e 0x29ba0f4c0a7090e)) (q (w 0x1bc43a4707833a 0x36d60c6819f0232 0x375624a82cf0b85 0xbd41a381ed18f5) (w 0x244c4908b7d05e6 0x245448e80a709a6 0x66452a4de1890e 0x3dc25588b513a6)))) (q (q (q (w 0x11cc6e24deb81ba 0x185c322866e9bdb 0x163c1c284f90e16 0x37b440388370b2e) (w 0x12fc6f58de10d5a 0x1364488847316fa 0x244c39489210d8a 0x247422980a709a6)) (q (w 0x121c48a81e90e66 0x36d46e88118870b 0x19be0c6819f10ea 0xb5c23982bf1bae) (w 0x29c25f8487122a 0x378a6dac2f91212 0x12ac6e8cafd10d2 0x12fc1a88db501ba))) (q (q (w 0x114c3628473014e 0x26e26dac487122a 0xdfc52a4dd19ba2 0x114c4dc8dd113a6) (w 0x288c4e78dd49bc3 0xe144854dd58d7a 0x24845be891d1b6a 0x1ca439989131222)) (q (w 0x24540f484d309b2 0x165a0f4c0a7090e 0x2f621c2c1990a9a 0x1af45894db586ca) (w 0x37be1b587229bdb 0x15343738729116a 0x37c6252854116fa 0x2b5440389d31372))))) (q (q (q (q (w 0x1d640ce89090b32 0x37ce469891b0a16 0x245405384bf1bc1 0x1b246f54df5890e) (w 0x1ca4390828305ee 0x37d449086e706c2 0x24246f882f91216 0x225419e8337067e)) (q (w 0x12fc469891b1be6 0x245422980a703d2 0x26e26f5ca23090e 0x121c48a8deb0fe2) (w 0x242438388949bd7 0x37ac6f88ad5066e 0x2454469891b08a6 0x2e4a6f5c48703d2))) (q (q (w 0x2b54391890906d2 0x15346f886e7116a 0x234c48d854116fa 0x12940f48487122a) (w 0x2e4e6ea87f096fb 0x245c4dc83a10b66 0x245436985eb0bfa 0x37c60538487097e)) (q (w 0x2c226c7c5fd1b1d 0x363c3694df38782 0x242419e88950a16 0x24743998b7d1be2) (w 0x12fc24389151bd6 0x24420f4c1e9014e 0x29c0f48b7d89b2 0x7a42398b7c83d3)))) (q (q (q (w 0x134c48941e9814e 0x12aa0f4c0a703d2 0xf041bd4b7d93a6 0x11143b383ea9b1f) (w 0xe8c2c780db0dbe 0x2e424986fb073a 0x288c4ed874f100e 0x274c1c1819d0cde)) (q (w 0x24344dc8a290fe2 0x11cc35c84bf1232 0x245426c89110a12 0x1b240f4891f090e) (w 0x29c26989130782 0xdac59c4deb858e 0xafc09982d7030a 0x67433788951be3))) (q (q (w 0x19be469891b031a 0x1f64393802b1a89 0xdac0c4809f0512 0x11542f78ac2813f) (w 0x1a40f18875122e 0x311c15e87d9047e 0x27c59c82d705b6 0x68408c805b1be2)) (q (w 0x1d0204fc8d31236 0x12b406787d701ce 0x274c5f5839d0746 0x20244038a230e9e) (w 0xf0436484730d72 0x1fc44118d9a91a7 0x17f448b83a10e9e 0x114c48e872f0da6)))))) (q (q (q (q (q (w 0x225419488d30b32 0x150c45a866f013e 0x37ac2a0854d0a92 0x12fc48c890d11a2) (w 0x1b2428484730d72 0x244c1e0837b1242 0x247c243891509a6 0x29c26c891103d2)) (q (w 0x19be2fe86d2813f 0x7cc03348958e5e 0xdfc1f586a30ec2 0xf9c2a48543033e) (w 0x114c2f8858f0b32 0xe741d18895123a 0x201c6f6848f122e 0x1fd44e98a2316ae))) (q (q (w 0x27c06e84ad0fe2 0x1ae425f8919121a 0x2484364850908e6 0x134c48983c106f6) (w 0x7a448f8487122a 0x27e05384d91222 0x22d4469c1991451 0x27c4858c291b3e)) (q (w 0x1b242848473097e 0x244c1e0837b1242 0x247c243891509a6 0x29c26c891103d2) (w 0x1a6c1ef85e4813f 0x209c40386fb0b1e 0x1fd44e989db0e9e 0x11cc35c89b90fe2)))) (q (q (q (w 0x24661e086c90a12 0xa0404d872f0cb9 0x15040c487230e4e 0xbdc35681ed1232) (w 0x21d41b480f71442 0x6340cc819f116a 0x21d61e0837b1242 0x241da8acd122d)) (q (w 0x24740ff83ed1682 0x1b3c39782830cba 0x1ab435887230e4e 0xda407b8a2105ee) (w 0x28a42a0854d116a 0xc9417c890b10ea 0xdec490809f1212 0x12fc48d86c90782))) (q (q (w 0x1364488850908e6 0x247c05384d31226 0x27e243891503d2 0x270a053c06f0231) (w 0xa1c3f741e98d8a 0x1fbe23e84b8890f 0x34d243ac6c9138d 0x2ad245accb30e06)) (q (w 0x114c6d9490b83da 0xaec5c189be922f 0x366e399866e9707 0x213c403869d16f9) (w 0x2ad2427c6c50b2e 0x1540ff4b7d94fe 0x37ae0f682f69b3f 0x18a257acaf50b25))))) (q (q (q (q (w 0x10a4217424b8496 0x27c44e9864b077a 0x10be50c85de8853 0x1b0c5f446298952) (w 0x16cc35b8cde97d3 0x12a450c85e499bf 0xbcc17880dd03da 0x14e61f685389be3)) (q (w 0x2fa4525ca4b0cd5 0x1b146014df58c8a 0x1c8c2438b0a9bef 0xbc26fcc3610e4a) (w 0x37ee5c182bb03fe 0x17bc6fec3a114d9 0x2f826ffc6bd0b66 0x1c425f0c9d314fe))) (q (q (w 0x204424a4e0197ea 0x381619c8b2c9c07 0x214263cc47318f1 0x4343f74da19b42) (w 0x368636e8da09c0f 0x382626383a10921 0x382e2d985ed0b81 0x13f42a184791b99)) (q (w 0x137426f84929c1b 0x383e12f834489bf 0x48a708c2fb1275 0xf3c25a4e1380e6) (w 0x13cc1fb84d31c2b 0x2d5c5a34e1789e2 0x142435c8cea9c33 0xb5c15f8d069c37)))) (q (q (q (w 0x387e2508e1d85b6 0x259c3018ccf1219 0xe342f583e108a6 0x209c5ab83910716) (w 0x1b343fa86d31c43 0x37bc45d4e23898a 0x12b457580e512de 0xc2411f84c51c46)) (q (w 0xe34382870904be 0x13d41c7896111c2 0x37be36684ed09e2 0x38844a887e91c35) (w 0x388e36a86d309b2 0x37bc4b586cd098a 0x37be49d8e1712aa 0x259c44d819d160d))) (q (q (w 0x25bc45d872f026e 0x20242568aeb01ca 0x14243f18a2313a6 0x1b341c7838d1c36) (w 0x13cc26c849c9c4b 0xbe449244f389da 0x16a423581229c4f 0x22ec639889a88d7)) (q (w 0x1ae423581a9035a 0x1cdc39a896f12d6 0x3940b5446b8e62 0x226c09b88bb0332) (w 0x28e4347848f0a16 0x2bf43c18a2310d2 0x152c1a887f90fe2 0x25ac394896f15d6)))))))) (q (q (q (q (q (q (q (w 0x11ac4ac84c11c4a 0xe2c1c7838d0daa 0x13c41f883f7024a 0x13cc4a8895509da) (w 0x3742235c93b1c2e 0x259c4b7854b06a2 0x38944b587330e52 0x12fc26d89591bde)) (q (w 0x13cc4a88955071e 0x2c222d4c93b1c2e 0x226c639c50b033a 0x11ac4b783890276) (w 0x1304712896b0e52 0x13d41c7838d1bde 0x25444aa84ed09e2 0x16a449d8e1709e6))) (q (q (w 0x226c56988ba9bdf 0x4ec09e896f12d6 0x1b541c487310e6a 0x25444aa84f508d6) (w 0x385c6f7895909e6 0x4ee27884ed0b52 0x152c285819d0b25 0x145c675446b8982)) (q (w 0x65c58844f38d72 0x15340c98dcc89eb 0x135c24e419381ca 0xe3c1c689f88b53) (w 0x37be0ee82da93f3 0x25ba66eccdd0ff1 0x6a409f4e178ad6 0x33742584e25835a)))) (q (q (q (w 0xe2266ec38f071a 0x226a714c019001e 0xe346674e2b8266 0xafc1c44ccf8722) (w 0x38b616d82d703ce 0x3372715ce2b1175 0xd3c66ec0e50a9a 0x48c0c681a11176)) (q (w 0xb5c4924e2f8d9a 0x38ce1848e3185f2 0x274c5b34e358286 0x134c24789550fc6) (w 0xe2c1c7838d097e 0x38d45388e269c6f 0x38e671087e894e3 0xe3c36684c1091e))) (q (q (w 0xe2c5794e3b8716 0x114c4b34af38722 0x2bcc4ae85fd1066 0x123c3f48b571036) (w 0x17ac360838b071e 0x38fe33287149c7b 0x67c0b2807f10f5 0x4ec5384e41831a)) (q (w 0x1cd45444a719276 0x257435e8e3a9513 0x35fc71686d312aa 0x298427c853312a2) (w 0x29865448959067a 0x48c4ae86bd1c6d 0x5544a88e2d188e 0x256419e84f90a66))))) (q (q (q (q (w 0x2984394896f1512 0x27046554a618d5a 0xcf453081a11c5a 0x213418881450286) (w 0xe2409d893b14e2 0x21363f184948623 0x298625b84370971 0x38c2538c4cb096d)) (q (w 0x5cc08e40c7818e 0x6640ce8e2a9513 0x32ae3668cdc988f 0x161266ecbef0b7d) (w 0x34d2715c4b9086e 0x1d408c4e2d8a5e 0xe345844e31834e 0x37b44ae4b09871e))) (q (q (w 0x388448687e90c02 0x25bc39486d305f6 0x2544623850b1612 0x12fc26d84d912b2) (w 0x4cc44d86cd071e 0x38de3948cb4988f 0x38ee260850b1611 0x127427c84c51611)) (q (w 0x38dc4b78e3b12a2 0x6a40b9817112b2 0x324623811d031a 0x5c6099889b0182) (w 0x5c40a0833d1c4d 0x2a240a041718612 0x30406484d3096e 0x3040a9811c8283)))) (q (q (q (w 0x5c44aa814109a6 0x24ec18880c70612 0x105424f40c78276 0x344c24e4141893a) (w 0x21ec26287b082a7 0xe2c1c6805b00de 0x1acc0648e3482e3 0x21ea0b9c4d902a6)) (q (w 0x5c60378171033e 0x68445d834f1955 0x5c47174311831a 0x255426c8389024a) (w 0x48a0b8c93b08fa 0x13e425187b1805a 0x11f44aa831102e2 0x13641c481251276))) (q (q (w 0x127c0aa87b082e3 0xe2426c8171093a 0xc46667890c82e3 0x4ec063817102e5) (w 0x29c20b8c9591276 0x30408e47b18aee 0x32426c849d02aa 0x4ec49d817302e2)) (q (w 0x17d46674171818e 0x134c25b41738d96 0x2bc44924a898aee 0xacc584c2b50df6) (w 0x29d4422885b188f 0xe3c2638e1b0fc6 0x1b1c35c85090722 0x2a26544896f0dba)))))) (q (q (q (q (q (w 0x25bc0be89d91175 0x21120bec4af096a 0xe3c36386dd188e 0xc343934c478722) (w 0x4ec4f781450626 0x311c4b74cab8182 0x5f41e684391956 0x29d44f8885b09a6)) (q (w 0x2a242638e1b0fc6 0x1ae44ac85091276 0x31c4b5817112a2 0x211442d8b0882fb) (w 0xf3670d87e314ea 0x24ec07c8e330289 0x5f424286b30276 0x1fa45ab88329513))) (q (q (w 0x259c70d84530be2 0x10e44f2872f098e 0x134c25d4b098aee 0xf32584c5771612) (w 0x25bc36386dd098e 0x5f43598a891612 0x142449d8391071e 0x5c44a886b912b2)) (q (w 0x5f64aa80c712d6 0x216c3f18c4712d5 0xf3c25e43cd94ea 0xebc20e40c98192) (w 0x199c03c844319c2 0x1bfc0a785990c2e 0x1cbc4b38329033a 0x50c11882371926)))) (q (q (q (w 0x2584470889b0a76 0x1dec35c8509024a 0x20243f4881b0fda 0x386c53a885b1446) (w 0x1e64a8896b12b2 0x53e1c68b4712b9 0x18e40f383431c81 0x1abc2e885d50832)) (q (w 0x106626983af096e 0x53c20c85eb1065 0x2d5c28484530b32 0x386c51188090fd2) (w 0x358411f414f92d6 0x17442ec86a903ca 0x23841d7862f0bfa 0x285a20cc72f12c2))) (q (q (w 0x104220ec96111c2 0x177c4868643054e 0x1b2c1c8838d199e 0x180c18844118bde) (w 0x257420e84110bd6 0x259c39786cb0832 0x29fc03c8135029e 0x25ac4ac8e1b0fc6)) (q (w 0x3241c4800f12a2 0xf344b780f912c2 0x386c4aa86b90a12 0x1e64a8896b12b2) (w 0x1cbc4b38199160d 0x4d6189830d0e46 0x4d40a28d7d0191 0x1e445d89d912de))))) (q (q (q (q (w 0x1f8c4f889550a12 0x256470d8a231012 0x164a03cc95112d6 0x142445d80c98332) (w 0x256470d8a231012 0x34e209ac54112d6 0x1e409a8167079a 0x1ae44ac85091c36)) (q (w 0x131c4aa896b12a2 0x256409d893b02fa 0x1e6063817112a2 0x17c44ae889512cd) (w 0x63409041358bde 0x53e2f586d68277 0xe345b3813512dd 0x130470d87e313a6))) (q (q (w 0x2544063896b12b2 0x177a0bec07902e2 0x1cbc6af83118c86 0x114c22a896710f6) (w 0x38840be88330886 0x2d9c4fc896f1176 0x1fa44e98a7f16ae 0x1b342608e1b0fc6)) (q (w 0x25640b8895100f2 0xe444b088e1071a 0x1e6063896b1276 0x5c6189830d0e45) (w 0x2f1a0bec6dd1471 0x36b403c43138bd6 0x10465fa85de879b 0xe441c68645193a)))) (q (q (q (w 0x322c39b89670833 0x25bc36386dd06a2 0x25ac03c8313079a 0x338203cc93b018e) (w 0x1062063c95d0d6e 0x2fa2189c96b0dba 0xe441c686450822 0x1cc45f243cd8dba)) (q (w 0x12f639886d28823 0x14ee25a8057096d 0x14242638e3919d5 0x3894090462f8d72) (w 0x120c026862f12b2 0x3f4008853b0976 0x16ba333c95109a6 0x259c0368dab0e6e))) (q (q (w 0x541e6852b0242 0x15b42b4896f027e 0x444b0856b1c4a 0x13c42a084d301fa) (w 0x14ac31789588a57 0x25ac33389510bd6 0xf2c0a080148a57 0x11f429d84b909e2)) (q (w 0x258407e84d30a56 0x52295c0791276 0x3f425c83cb1c5a 0x132c23e853b09e2) (w 0x13c64b080790a56 0xe2c1c684c71661 0x4241e584ba8c5f 0x14b4294813f002a))))))) (q (q (q (q (q (q (w 0x38942d541098022 0x120c00889610212 0x256439a84cf0a76 0xd446f141098c5e) (w 0xf2e6ed8967027f 0x1b541e5872912dd 0x14a617d890c8797 0xf2e43384d30795)) (q (w 0x18bc66a8e1712b1 0x15041e58b57104e 0x18044ae85eb071a 0x332a1e5c60312ce) (w 0x177c19f8823139e 0xfdc321823f0286 0x5c46ac871f050e 0x25bc39486e7196a))) (q (q (w 0xe444b088e1071a 0x20a458781088ccf 0x1af41e5866719aa 0x1804301895d12ce) (w 0x14ac27889510a52 0x4449d838d0bd6 0x132c29d410980f2 0x17cc20c43cb88fa)) (q (w 0x14ae68d85de89e3 0x2e32333c3510831 0x131c70d41098212 0x285e39b86d093b3) (w 0x2a2631a83b50ba9 0x42649d86cb0211 0x27462df89d10cd5 0x3382584ca071c35)))) (q (q (q (w 0x25742fb83e116a2 0x25aa598c38b071a 0x17c43334b099612 0x25bc4b589670dba) (w 0x199e39887350e6e 0x1b4a623c6030da5 0x136c4ac4cab8c02 0x1b3433386d49997)) (q (w 0x199e4aa89591996 0x1c8a1e6c55d0799 0x1062665c71f1aae 0x4243334419829e) (w 0xbf449246679276 0x5c4129841c999f 0x24c0d380af016a 0x22ec4b7887b12ce))) (q (q (w 0x1154229805b0a82 0x26e44fc8aeb0886 0x2c3c57e83e107ca 0xe342fa81731052) (w 0x1314366838b071e 0xaac0498bb882e3 0x1154229887b12ce 0x1b4a129c06d0886)) (q (w 0x388c4b5441d8bd6 0x1f2453f889d0dce 0x25bc129841d07c2 0xe344fc8aeb1176) (w 0x1b341c8838b071e 0xaac3454253898a 0x114c321887b12ce 0xf842ef844308aa))))) (q (q (q (q (w 0x2ee61c8838b071a 0x1a2c3218d750bd1 0x115443d82ab00d6 0x259c1c8838d0886) (w 0x209c7108bb90be2 0x131412987f516ae 0x152c2cb406b8d9a 0x21ec0cf813512de)) (q (w 0x17c44b384c50556 0x89c0ee8e26826b 0x16c09a85ef12ba 0x201c5dc806b07c6) (w 0x274c5ab88271c42 0x5c448682530fea 0x1e41c5838d098a 0x24ec08489550d9a))) (q (q (w 0x2f0c4b7406b8cce 0x25ac5758abb0e5e 0xe34397873312de 0x214c4ae4135871e) (w 0x2e44651860110f6 0x25ac4ec895109b2 0x2bac4b741718e52 0x21044fc88bb02e2)) (q (w 0x1f245878a2313a6 0x17c422983e10f96 0x1b341c5838f071a 0x14a4262813512ce) (w 0x4244aa866700d6 0xb5a035c0791276 0x127c25186b30e06 0x11f42668a6480f3)))) (q (q (q (w 0x5c6221858e8213 0x1a9a129c6ab0a75 0x121406542b5856a 0x12721f1c0f3057e) (w 0x5471445298902 0x98431f45e992c2 0x1a2e1938b0c8ccf 0x276614d84570ce1)) (q (w 0x25ac36e841912cd 0x1cdc4b786c706a2 0x24ec36a87310e6a 0x27e6241853a8833) (w 0x2c3639b86030db1 0x1062063c0c712d5 0x32cc4aa441989b6 0x18bc4198951098a))) (q (q (w 0x10644ac84531773 0x2ee2670cb570bd6 0x24ec0b98829161e 0x10644ac84530bd6) (w 0x31c373889c9773 0x1f2c3e489cf14fe 0x1314575883312de 0x18043658d7f12aa)) (q (w 0x1fd42298bb9121a 0xe3c1c685eb19c2 0x10644ac893b0722 0xa643384bb98da6) (w 0x344e19286fe99c3 0xd442a5838f1ba1 0x34e649d841912b2 0x17c46abc9d51065)))))) (q (q (q (q (w 0xe3c22984c51372 0x2d5c2f883e09abf 0xe2c1c68e1b0fd2 0x34e44b7872912d6) (w 0x256426284531772 0x5cc4864d618832 0x273c53f80c70c02 0x17ac41987cb0f92)) (q (w 0x35845c8895082e7 0x256422984c502e6 0x34e44b787290832 0x255269cc93b1772) (w 0x1bc40b98d39171a 0x216c68941739276 0x256422981729ac3 0x1f442ef41738832))) (q (q (w 0xe3432285f11066 0x284c38a4d758722 0x35d62298d749b57 0x25ac394896f0d8e) (w 0x10644ac893b02e6 0xbe449d41739772 0x186435b8de89c2f 0x1c0c4b580c71c43)) (q (w 0xedc0048e1d062e 0x127424f84f9082a 0x131c2fb895108fa 0x2ee420c895912ba) (w 0x5cc25f8d3912aa 0xe225dcce17124a 0x127c1f183b11b6e 0x1ac263895108fa)))) (w 0x34e44aa841912b2 0x385c4928173097e 0x6b9772 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,14794586003383372529668),(7,1053962173398220933),(10,1053962173398220935),(12,1053962173398220947),(13,702641815212294172),(20,126033025614159698469126149),(53,12214739011),(60,9482765983353985859765),(69,23477968391372151219535215084577625337630391591044),(71,26125523834744210752942738446213621525698821931025),(75,38884340957047103400135936313234882695),(79,1376296),(81,131401304367238),(83,87970997739653),(89,72845418376549429549342860),(95,10404368998033204142103),(99,13135216812939207835715),(100,12986944728738600517663),(129,968371787091099795),(130,972895730301067411),(132,139102651064477),(147,4482704705576210023342435077455894),(151,1139540462862303411),(154,77682375677781000684331063),(156,9371806272641328963731),(157,118757323243553),(159,1720444884227964983),(160,118761551708365),(167,1769577),(169,76170591758970140204089500),(180,309520071880230196903841882141),(184,12987449133546267705432),(190,1720444885033271351),(201,2393564521407059343750801230389277),(232,10773132750418941878276),(233,10773348923201055662084),(240,99517413433477),(244,14093884498192559169598),(245,1026919682631049348),(250,10846928735012546469894),(254,100067236446375),(255,95668787273862),(256,100067236438150),(259,108203214755538948604633097),(278,14794766160564486242338),(293,307042983687519092713074475045),(297,1130525566757953671),(308,3189390417520020448685580660267959151621275666),(311,14496825479),(331,1843241),(346,1032478869355459468289500438581),(354,837769598330101906),(386,126035017979635242799349786),(389,1720444885033213983),(392,13208945181965146669126),(393,76167012640203245649158206),(394,75564874335441879278280861),(408,279807093712985204193801535505),(411,9335106447525364908189),(432,9408893424920318804130),(440,139650796011678),(442,17114603736),(445,4686035998007800537158),(450,12986944725439730024479),(452,80273342496835),(457,887298196832829572),(458,896305396087570564),(459,950348591616016516),(460,124804368744580),(469,11953940565911115702276),(473,125358554316997),(474,116561924366468),(475,125358017388676),(476,125358554259588),(485,122060220833927),(486,314474553264290112319877832735),(487,13826056326),(488,14362927238),(497,118209647952019),(501,15053020595190753755202),(503,923326993851793540),(506,932334193106534532),(509,986377388634980484),(511,119860593524899),(517,126034501605920164077404172),(520,17114603735),(524,15100985411),(526,2097257),(532,1022576860013884418950655770703),(535,12654997919800901779526),(565,12987079838376353505309),(579,131403921899695),(580,981902380739747986),(584,12544200349672429617172),(587,16783369638942690720659733891573227525),(588,2352999702199755993894608833871892),(596,12617996333166656798742),(599,9408812373322977894598),(606,17114661089),(623,102762974739760578751537172),(626,126941712488478997090025498),(632,38387896309805344361005097),(633,12544348968460132835357),(634,106389641527148872540086289),(635,8191178623676855869590),(660,120960776315027),(661,314472437348917345844757839934),(668,8265136760400524206236),(669,999917878962176135),(671,1135030266232471708),(675,106389051204313617334009887),(703,9371954918370892693659),(724,123709823819986),(730,1868003),(740,5192923331761425261500518847054021),(747,972895731106103430),(756,119860593524803),(787,13429734148748914294828),(788,2393596711475227188891808397049878),(789,13429788191944442740780),(791,12101573076292473626691),(794,9335097462319832735908),(798,1080994217999302828),(799,1135039063399170220),(800,5192920853161189796119410466226348),(809,14462814868921438027822),(813,139654084813006),(814,131957436039342),(815,139654017433774),(819,1135039063399170189),(823,17181843685),(830,636377351153428858003856367752),(837,14020088513050675388461),(849,2109588502523850108951231763628054),(851,126035018231867610875183154),(886,1148556460290384028),(887,1144052860663316666),(899,3579060210201847570461),(906,1720444884026638398),(907,1589840494832894014),(908,945894393560854487196217425982),(909,42706621913894438075605797736637579396),(925,14351864145614343290884),(926,1126024163603177619),(927,14499438098204019703812),(928,14647012050793696116740),(929,93394131665628081068408852),(930,14352044302795457003554),(931,14942159955973048942596),(932,15089733908562725355524),(933,8458052039456695282286245492465732),(934,14499618255385133416482),(935,1032479775975929111078129664060),(936,127243722573444371188432916),(937,37783101282031965873807396),(938,314471832406338143370275766292),(939,3547447),(940,102762273731957281459183645),(942,3252489),(943,3318025),(944,3350793),(946,3252501),(947,3350805),(950,3350807),(951,3186971),(954,3318043),(955,3350811),(956,38388006981251043833643039),(957,3547421),(958,3383583),(960,19608161693956502602497815978887585814),(961,3547423),(962,3252517),(964,3350821),(966,3252519),(968,3350823),(969,14352044320389790793794),(970,14499618272979467206722),(971,14610298719827390726178),(972,14794766178158820032578),(973,14905446625006743552034),(974,15089914065743839068194),(977,3416373),(978,9445818464107210014801),(983,3449189),(984,9408807868623838896278),(985,3252537),(986,14942340130748496445506),(987,125358017388709),(988,129202415255684),(993,3547457),(994,80273342496803),(995,11990861078954968186946),(998,309519165813126861275992825864),(999,99438428722307900170190916),(1000,2941257),(1001,126035018123768025208995866),(1002,80273342496875),(1003,14610298737421724516418),(1004,756685010740740136),(1005,1026900988382969956),(1006,954843394345042004),(1007,1134987379439861884),(1008,1143994578694602878),(1010,1135011021691650204),(1011,125906229543045),(1013,67102393593621030745907350),(1015,972895731307823254),(1017,1950092727538810912),(1019,13208422764408774393926),(1021,1080944183911415920),(1022,963850593599782998),(1026,819735405523927094),(1031,3514721),(1032,103065206253218178899132484),(1035,1724912746170286112),(1036,7221171720671603667238291109617732),(1037,3481957),(1040,257522056795323183440083599368),(1042,3449191),(1043,3481959),(1047,2271899778577775274351287710793772),(1049,1477237858288402499),(1050,1008886589873487968),(1053,56497382744171945496208457852261122116),(1054,3481969),(1055,1135012121605980316),(1058,124826092412252981700476978),(1059,810728206269186100),(1060,657604719426961424),(1061,63778179613069624986583190),(1062,124523639461295407566979092),(1063,2576106208444387287372540024184854),(1065,13577366650333038419985),(1066,287232617738172310038467870742),(1071,77077654900917355112841366),(1072,138548934582325),(1081,1026920232789541001),(1082,12617996333166656921622),(1086,887309742778802308),(1097,14020088513050473963580),(1098,17114734821),(1102,487341179120531968350199874008776645992530),(1113,711649014467035166),(1114,139102651064509),(1118,83021986971678),(1129,2393564522011669832017055712854047),(1135,9297983271399171866780),(1137,9298244506566039773340),(1149,9445872513899875238061),(1157,196823789379671),(1159,77380587633869427754893516),(1163,34155733495850323161645078),(1164,309514329740854973941332541478),(1171,1080968925809049744),(1182,1026919682966593668),(1193,12148048019),(1195,125906229469331),(1197,77077654900915705845399702),(1199,118761551708229),(1201,32519705015408352836630375904680141983094006906914),(1202,77380661434346623051677854),(1204,65969876167093161339265910414778744836),(1206,122407650373614628820762655),(1208,1080962875139153972),(1244,1540284405183602770),(1245,12618009843965539008591),(1246,1157548814125170824),(1247,104465887043734),(1248,103366241099909),(1249,14093884498194169839678),(1250,14093884498192558907423),(1251,103367511432038939215175702),(1252,779213455983091866),(1253,7708157486397560813708492415868996),(1254,1720444882952806462),(1255,3416421),(1256,2353039321721917269672125079879748),(1257,3383639),(1258,2810185),(1259,28413003779751312214900744),(1260,1657386792662138897),(1261,3416445),(1262,3121505),(1263,2535603292888878138225496202870864),(1264,2535603292888878138225496202870816),(1265,14093884496544902553662),(1266,1153061708313116883),(1267,66498963579883554308505740),(1268,9445872506202152960213),(1269,1153061709319864540),(1270,12544308438262644121620),(1271,1148536666665402527),(1272,3383679),(1273,3137917),(1274,314474553190408551085338230815),(1275,11806488197315359408159),(1276,999919528296767623),(1277,12617964806318856790047),(1278,3121521),(1279,2535603292889062664220725840937040),(1280,140204713017564),(1281,8707854093673433104436),(1282,13208400242012188352582),(1283,2810197),(1284,3121473),(1285,12950091770787864870978),(1286,1153061709319733436),(1287,2892119),(1288,2576168112700718175857000131002400),(1289,14130642861308324216864),(1290,103669669072943054303297556),(1291,132506722246872),(1292,2941271),(1293,1148518521434792086),(1294,17114734808),(1295,107598678058756989319151652),(1296,1148518522240098454),(1297,3416405),(1298,2892117),(1299,103668968123693699798007840),(1300,2393564522011669832017055712854048),(1301,240188780625111996147993804832),(1302,15827743316089871400992),(1303,14130642861308592652320),(1304,3449173),(1305,120960776331477),(1306,1153061709319864508),(1307,6863004042621361627236),(1308,1720444884831944759),(1309,38387564160297588515799072),(1310,3121511),(1311,14462490564662384541702),(1312,7010478906672380297358),(1313,9261116804849248575650),(1314,87421711728776),(1315,8191070527389791600782),(1316,9335178522163913654413),(1317,14130714927699797540944),(1318,3023207),(1319,959375034069352613),(1320,1153060608666992819),(1321,13171484234767120597040),(1322,15200554017583478210592),(1323,2150158270771006118241827568320546),(1324,12617949331),(1325,855784545856962695),(1326,15348127969073642995744),(1327,104465886789779),(1328,972895731106570390),(1329,2576175533993503016825790451154975),(1330,1139529467276443805),(1331,12617965749),(1332,99135754527527676150095889),(1333,2924885),(1334,19275915559573569796066474858350149652),(1335,29319661241973535297241117),(1336,999917329072144534),(1337,855784546259771542),(1338,3514709),(1339,17114833128),(1340,88521222914078),(1341,127554691555464),(1342,8302007728899599098006),(1343,3383655),(1344,2941285),(1345,14093884494344268505150),(1346,116010759012502),(1347,2576175540341064627155385100779568),(1348,76473118411324070242320516),(1349,954846142989500446),(1350,10939973686),(1351,139100503318685),(1352,972895731106103367),(1353,1143997327339405366),(1354,3121509),(1355,114852565098911131708653597),(1356,963849490866249769),(1357,14496825353),(1358,1031443076219551877),(1359,1135023662652203097),(1360,954862083559333940),(1361,71335183664443397564563540),(1362,1715941285405900855),(1363,954863183070961718),(1364,118761685516447),(1365,116560447045685),(1366,1157557609613475924),(1367,116559507521589),(1368,8633900484744554209430),(1369,1900633),(1370,196819360079910),(1371,12101951378660568727622),(1372,3449175),(1373,3137879),(1374,115759001083088888255889478),(1375,3449161),(1376,257520848090868998546137546760),(1377,257520848017082022251433558024),(1378,257520848090868998546271764488),(1379,1153061709319880926),(1380,1044961020786155684),(1381,972895727079547014),(1382,623994323983129723818510745796),(1383,8744801622820511883400),(1384,76171182140357687318487176),(1385,4686035992510107738141),(1386,9335106447525834768546),(1387,9335106443127586930850),(1388,15827743316089602965536),(1389,1148548761762906291),(1390,15385147574505182036028),(1391,2535603292888472296343975930331168),(1392,2535603292888472287334577115463712),(1393,140200014921887),(1394,107598936367221066481573924),(1395,12282405028),(1396,1026919676791791668),(1397,103367843486943064869191750),(1398,2793801),(1399,12581147881015041638468),(1400,12148162621),(1401,107598678058756988245286953),(1402,2576168112700238546999185020272672),(1403,1144039658134085701),(1404,314474552489432276835339001887),(1405,3121495),(1406,3514711),(1407,8633900483645847994530),(1408,2535588435190149223542019976560672),(1409,103366625961301253502320695),(1410,8855464076159572877366),(1411,12987016787981905887264),(1412,12655601395003069997123),(1413,1148555905367113890),(1414,132506252411049),(1415,3514697),(1416,106389641527148872540094481),(1417,102762974766782726271574098),(1418,3121493),(1419,38552257109160264874569080884609851412),(1420,7708157486397560741648699153154068),(1421,1026920776303419446),(1422,103366375415972),(1423,810727104274112564),(1424,129204898652212),(1425,2393574425531799634093971609985046),(1426,77077212210583682084364422),(1427,14094172729670101811310),(1428,99136086609457797749088264),(1429,15348159492071474380868),(1430,1031427681043259565),(1431,257520848017082022251299340296),(1432,76170738873498934650208323),(1433,2535603292888287801877792377241620),(1434,107598936367221066481573956),(1435,131956697014313),(1436,8633927506343123763357),(1437,3023201),(1438,2292179711696774792755625400336416),(1439,257520848017082022251433852960),(1440,34155881083315910609518624),(1441,12147204133),(1442,8458230324885248585012813404741700),(1443,99136086627472197265522758),(1444,1157550457016516708),(1445,141304357945456),(1446,141295700902000),(1447,2352999700990719471290939779293204),(1448,2924873),(1449,12148162733),(1450,16980517096),(1451,3481929),(1452,99517749076101),(1453,2353017032151269475623089549246472),(1454,9335097462319832473764),(1455,56496895906931820138517070394107248660),(1456,14093884494344268267571),(1457,841834289141892124979080306756),(1458,1153061709319880894),(1459,12618144956902162473030),(1460,6715317457704702353462),(1461,38388006855147505152417814),(1462,15571017941),(1463,524949447293595765234907906064),(1464,1157563658807279743),(1465,14020088513050675347509),(1466,1711436586065690677),(1467,972895731106103391),(1468,12654975394655268175904),(1469,240188780625143531241661005846),(1470,227055929843750),(1471,7748434239113395355795),(1472,9371999932374718890134),(1473,104465887043719),(1474,139650191917182),(1475,117659959361622),(1476,138549740404789),(1477,117659019165749),(1478,1900759),(1479,936835043887792261),(1480,1900757),(1481,6957124016109687217982421898657845),(1482,963858841480118288),(1483,9335137999664684073136),(1484,139650191573045),(1485,138550679928885),(1486,972864940753952904),(1487,12101681162682926497862),(1488,20771540421460900840649393269991833620),(1489,1135007172124975158),(1490,309521885637935051961304080413),(1491,114852565098911132782731356),(1492,999917878962200726),(1493,12654903335411828588624),(1494,948300457841202021045948170271),(1495,15348200029416728494112),(1496,53199193175658590463164552),(1497,11806425148020893155345),(1498,131953610063925),(1499,127555429105716),(1501,100067638149161),(1502,129359674934286682879205468),(1503,7261949424761318209644639864274966),(1504,1058463574404776087),(1505,14093884498192760496183),(1506,17181769941),(1507,1900769),(1508,120960776314949),(1509,7221082577807133332888490158628962),(1510,534854476883373740126638669841),(1511,2535588435189964738085235238404156),(1512,2535588435190296797494609988698172),(1513,1044961022799282285),(1514,118761685950660),(1515,2924887),(1516,104465887019167),(1517,4612235505416387600413),(1518,113260906135695),(1519,13208400242012188205126),(1520,1022574139820154857589028995094),(1521,102763306875727298473205780),(1522,17181712599),(1523,62870636662092569238446216),(1524,1720444884832100446),(1525,102763306749625409193877524),(1526,17613853160286055090968586459025743899),(1527,3137893),(1528,14130714927699528908848),(1529,1157548814259388566),(1530,3137895),(1531,17181712597),(1532,139650795937950),(1533,12581147881015041622024),(1534,13171538285660035973180),(1535,37783433377473435774976036),(1536,1013430327178879174),(1537,2393611563733162676467502080507924),(1538,12138489082438096568358),(1539,77380661380303427791585442),(1540,102762421305909871135719444),(1541,2535603292888140214412753074626580),(1542,314474552157359355011298205716),(1543,108505446138378965351972886),(1544,272378243961112456061486678038),(1545,2941269),(1546,109413689344135),(1547,13171443691373076185096),(1548,314470320990737138911151489058),(1549,7261949424761318250180885942419494),(1550,12654934857309208739848),(1551,7969961829223414251688),(1552,7785350250207089180806),(1553,1053942930266669206),(1554,972869339471593607),(1555,972878136772575367),(1556,140200014946463),(1557,4280059004100794302484),(1558,972877037261029509),(1559,63477898354499234011889299005895409751),(1560,14020097521899197399100),(1561,108505372441484010185310244),(1562,13171484235866900856880),(1563,12581210940207125807142),(1564,841868142127126952721036771348),(1565,14429905059),(1566,855784546461163688),(1567,100617462030469),(1568,9372081014208897974367),(1569,100617259638807),(1570,38388006855147505353941023),(1571,17181843625),(1572,1080980467325198420),(1573,131955757547591),(1574,98966516506685),(1575,38387564133289733841362952),(1576,2535603292889062655211326757535792),(1577,124807187701924),(1578,15235195044),(1579,4686035992510107934751),(1580,12101532535099063042056),(1581,257518127749493417104319496214),(1582,8855256897381701705751),(1583,1720444884831887391),(1584,1144019321397559454),(1585,633902378470221580884208165026),(1586,100617462079638),(1587,8302007728900404330633),(1588,13208400242012188352550),(1589,1144014922814046358),(1590,963870386419851397),(1591,100616455241791),(1592,100615380787239),(1593,314466089676631061457074176029),(1594,9482639886412911132808),(1595,77077654900917355515494550),(1596,38387564133289736324562966),(1597,4685981953163004461094),(1598,1049447026616762533),(1599,1482915),(1600,738667313830600773),(1601,102763306749625409194074141),(1602,12618104422856315822162),(1603,972894631594369157),(1604,8560320698772593418404),(1605,2097377),(1606,38388006850629059836379167),(1607,118759538032799),(1608,9297978755151536250903),(1609,633902377769191254640641196191),(1610,1135032458745126981),(1611,7896021713497137275014),(1612,125355601207437),(1613,14430150852),(1614,1720444884832100414),(1615,63777589254200074196631684),(1616,7859263343234412232836),(1617,118757927297159),(1618,13208400243661455769679),(1619,824257697989820468),(1620,7047444454062500708488),(1621,17181745321),(1622,126035128867289459990429732),(1623,2150145892881844370974053398265860),(1624,99136086640987944151187464),(1625,17181630677),(1626,1153061709319749822),(1627,12617998517),(1628,14093884494344469831742),(1629,123314603042287727034376258),(1630,75564874335441879479607453),(1631,1153061709117513823),(1632,1657386792460812336),(1633,2515288693821595319438654726225964),(1634,2576175540340474259280834415018016),(1635,314472436869243447634991497248),(1636,102762974748767778006278212),(1637,9445881521099331322062),(1638,21103847432788343848839105142306635796),(1639,12080144425),(1640,9445881522749269713084),(1641,62870636594536924620849285),(1642,108203546859990918779150406),(1643,115457101795695840444506143),(1644,1076455979057537158),(1645,13135108664975164244003),(1646,115758927359171785233547332),(1647,13134644792564009181252),(1648,13577312605488242360361),(1649,14020097521898996146236),(1650,940910600596194861120471334972),(1651,1711436585663029340),(1652,14020088509750529458235),(1653,12544308438262711230531),(1654,307042983687519092713074475057),(1655,13134604256868827963428),(1656,1711436585662906427),(1657,13208400238713250177031),(1658,13208400238713250766927),(1659,13134604257418583777348),(1660,8634103167071704154212),(1661,307042983687532610109160570929),(1662,1720444884563615838),(1663,881448370657337264750505599044),(1664,13208400238713451503623),(1665,1153060609606778989),(1666,7708197100478817945883887129886780),(1667,108312969494662),(1668,124826092412252981901803570),(1669,2292184663456931934276724996833312),(1670,972895727079120967),(1671,13134604256868827963460),(1672,14093884494345342009403),(1673,14020088509751603462197),(1674,981902380337037398),(1675,102762974726249779869425732),(1676,1139540462862303419),(1677,1616862092597116990),(1678,115154464449364470646194244),(1679,1000293939048353528887267131426),(1680,15348222551263558549542),(1681,999917878961684551),(1682,1026920232789540996),(1683,1026939476592181380),(1684,1026939476592181395),(1685,2576175539736011349473519827648544),(1686,2941239),(1687,122408425186410819356295234),(1688,119688342092277903713206338),(1689,14093884496544365264951),(1690,14765711573),(1691,15385107033861393260612),(1693,140204713017532),(1694,1080987069898653895),(1695,106390084249006641569333277),(1696,140753260757118),(1697,12617949347),(1698,16845807780),(1699,9297978721614351212598),(1700,8458212976799737115084156371116100),(1701,8458074323888559693652228924153924),(1702,126034796825896133218549828),(1703,13208337185018053320745),(1704,2292179711696774801765023678332960),(1705,106691983639995675218427924),(1706,2352999702804366491168061698342932),(1707,1544791852698959939),(1708,9445881522748598763726),(1709,5192923331759285186911614091829302),(1710,14093884498194169970782),(1711,508960090515759171),(1712,15790975940827720417333),(1713,9408979016952738914466),(1714,1144052859925168344),(1715,140203907678424),(1716,37783101282034714652876836),(1717,13134644787616005505101),(1718,130307430326404),(1719,7261974183562103962291632886898720),(1720,13208400238713250652239),(1721,12101960385859823468612),(1722,4686004481607173079107),(1723,855784546461147305),(1724,9408825884671951388870),(1725,10773389459995748507652),(1726,981886983952621719),(1727,2097367),(1728,12986944728738331623441),(1729,314474553190503138225203937360),(1730,250093207855174735694574297170),(1731,115759148765143262890180658),(1732,77380661420845721116459182),(1733,16980386008),(1734,14130768977492731273276),(1735,572025878663061589),(1736,2576116109848970593008316873678870),(1737,1720444884227989535),(1738,100617462005910),(1739,2072801),(1740,118761685704864),(1741,16980517093),(1742,1044961020786016365),(1743,95668787273879),(1744,1715941285406056510),(1745,2531777676972748910353812396277695066994422363388094283810),(1746,12618104419557713788950),(1747,1720497661725851703),(1748,999917878962176183),(1749,314470019017617729175188652064),(1750,2089185),(1751,13614228611633798234150),(1752,257520848090869002395233550344),(1753,29319919509905216215711766),(1754,100617260753055),(1756,1745001),(1757,14130777986341454708796),(1758,2535588431865492539137347690135584),(1759,309514329740854972839673200669),(1760,1589822351414583318),(1761,309519165813126866775161995317),(1762,1860039978726907986),(1763,1589824001084678226),(1764,29319919527920164951179296),(1765,118757994406021),(1766,2393564522011669832017055712542742),(1767,292183169190877665041144496160),(1768,38387564173825981396172862),(1769,972895730301067430),(1770,8458022326779910829354518493823029),(1771,29319919509905216350322720),(1772,16175112408),(1773,16980517080),(1774,29319919509905216349929489),(1775,14496628759),(1776,38387564173825981463322706),(1777,1720444884227964990),(1778,1720444884227964959),(1779,118761685319815),(1780,13171538282360964087868),(1781,104465886789671),(1782,12544240884268300673106),(1783,125906699329705),(1784,31572877021591541371791181231407423558),(1785,38386973855494326018785312),(1786,38387896287284599928373328),(1787,2576153250166027710283027342082068),(1788,633902377769191259588846256290),(1789,855784546662465704),(1790,2353017036080758031746395856470036),(1791,3726638666391285432340),(1792,13245334269154263154750),(1793,19275996696640531701773557191911440404),(1794,1031424932129906845),(1795,7969961830873688367239),(1796,12544240887017348177940),(1797,13134604260167631282212),(1798,309520676712101926535528972310),(1799,1135037410910355612),(1800,12214362153),(1801,118758598508677),(1802,8191327264458147479686),(1804,128452537753126954752147526),(1805,12544348973408136634435),(1806,108314513285254),(1807,8117526774614171492486),(1808,13171538280711226884156),(1813,5152286703870782334873201594843286),(1816,92919404085393),(1819,140204712902846),(1822,576909378152710135923985522729),(1823,115457101755150248786247729)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753261,get4 s2753261 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753261 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x259c3018e111219 0x24320b9c6d700d6 0x255409a8e11188e 0x2564035896709a6) (w 0x24ec0b984bf0832 0x4d66a687f080d7 0x2a7407e80f30711 0x5ce266847d096e)) (q (w 0x106603680730711 0x47a49dc483096d 0xb0c17a4a9d81fe 0x10642428c669773) (w 0x22ea20cc06b01fe 0x68469cc9590a9a 0x77416c4d4d835a 0x25bc2a58d5e9b6f))) (q (q (w 0x38466cb872912b2 0x357a613c0fb184d 0x25bc1ba89590a9a 0x308407b88bb079a) (w 0x1b24708896b184e 0x127c359847d12aa 0x385e03586d511c2 0x385a045c08b0241)) (q (w 0xdd44ac4e178bd6 0x30bc317896f1c47 0x1fa453f89f116ae 0x30be364806b0fc6) (w 0x2564712c1ad0239 0x30bc2798e1b1136 0x386c7114c2f8986 0x1fc41e68a2312de)))) (q (q (q (w 0x37407b84ad1176 0x3844261896b185e 0x1b541c7838d0d92 0xaec6674c2f80d6) (w 0x333e035890d183e 0x25bc32286c30a55 0x12ec1a3871d0a82 0x30843598c1505e6)) (q (w 0x30bc4aa80ff199e 0x1b544b38e1712a2 0x23841c685fd0c02 0x1b5c2f5806b0722) (w 0x385e15d87e68a57 0x34e60d781a71a71 0x25ac6cd8d5f12cd 0x25644a88e1b0a9a))) (q (q (w 0x1fc451184db09b2 0x12fc1c7838d095a 0x3fc4aa852b01ba 0x388e03580f71176) (w 0x1534229819916f5 0x136c44a895912ce 0x22ec71186c512de 0x37407f80f712aa)) (q (w 0x14ac25f806b071a 0x389e36489549c47 0x1742714c52b09a6 0x1ac439187270cee) (w 0x22ec1b48a210d5a 0x129c4b785410a9a 0x1ac1c7838d15d6 0x25bc1bd896a8cef))))) (q (q (q (q (w 0x17c44b388951b36 0x2c2433b4e2d871a 0x179233bc5fd1b36 0x29fc50d8b0983da) (w 0x15343e4896f1176 0x259c6af862f0a96 0x25544a88e2d0cee 0x136c26984d912b2)) (q (w 0x14ac25f8e231c52 0x14ae0358391071a 0x13e430b8a0112dd 0x274c6f685bf15d6) (w 0x1f245988a23139e 0x17dc31784530f96 0xe441c5838f071a 0x19de260895d0d7a))) (q (q (w 0x12c2598c7290da9 0xda406e88bb0a9a 0xe3c1c682f105ea 0x13e46e14d5f80d6) (w 0x1acc15d849b124a 0x1b242f281ed1abe 0x31c40a89d314fe 0xe2c1c68b3112d6)) (q (w 0x1ac2f5895d0722 0x114c6ab84a69abf 0x25bc362854b098a 0x13645c885eb1abe) (w 0xe3c1c6867712a2 0x286c45d4d578a56 0x25bc2a680dd03da 0x388e26c86d49abf)))) (q (q (q (w 0x340e2df84f91a05 0x25ac37386bd19d6 0x1cbc71189511c36 0x20543f183910716) (w 0x38be16486a69c53 0x2b9c38289250db6 0x13e44b58617038a 0x125470d85bf0b86)) (q (w 0x388c4a886bd19d6 0x1ac1c8838b071e 0x1a9c1598df099d7 0x1adc0f486dd068e) (w 0x21a4675873312d6 0x152c57587f115fa 0x1f8c40a8e2912de 0x1ac1c8838f071a))) (q (q (w 0x357c2f24ceb8d92 0x29fc57584a7095a 0xe3c1c68ceb13a6 0x17bc364806b0722) (w 0x1cbc3694ceb898a 0x37c667589669abf 0x355e295895d1aae 0x10dc714c059079d)) (q (w 0xbcc35984b70972 0x1ac07f82f71c67 0x14244b54e3589a6 0x24343028e3d1bb6) (w 0x38e410a811e9c73 0x134c03580ff0dae 0x38ee6ab89550a56 0x38f6035820f15cd)))))) (q (q (q (q (q (w 0x31ac25d81790241 0x7fc3978c150096 0xba426980ff0c0a 0x249471e8e4184fe) (w 0x1ac36a86d71c76 0x14ac4a88e3509a6 0x35d271dcd5712aa 0x38e430189670d86)) (q (w 0x1b5c492871d12de 0x2a1415d84b70daa 0x254471a8e3b05ea 0x134c295806b01fe) (w 0x25526bacd5712aa 0x35d26abcd571936 0x355e6ab8951098e 0x224c1928b811249))) (q (q (w 0x1b74063881b10b2 0x1cdc2f5896f12ce 0x3fc36a86d706ea 0x14ac4ae896111c2) (w 0x25646cb896b09b6 0x4726bac06b1aae 0x38e607b8e358352 0x20544f8830b1176)) (q (w 0x17ac4b78967018e 0x1b5436b83750e6e 0x365c4b584db0a56 0x25540358d5712b2) (w 0x130c1f2452b9aea 0xe340d6812300b6 0xb408f4d578716 0x6bc20c80769aeb)))) (q (q (q (w 0x3fc6ba811f023a 0x374a20cc06b0a56 0x161271dc04b009a 0x38ec0454e3d87e2) (w 0x50427385e88117 0x12dc25c84371a6a 0x25544a880ff08fa 0x12fc4ac84c5098e)) (q (w 0x319c0904e4380d6 0x319e36a84b70b3e 0x24341a386c309e1 0x1acc2428c9f05e6) (w 0x25bc4b386dd18ce 0x238436a83750e6e 0x35d47218d9712d6 0x14ac25f806b01fe))) (q (q (w 0x13c617e890c890b 0x12144aa84c312a1 0xc2c5f780c698cf 0x3dc43e88bb0762) (w 0x365c4b5852b11c2 0x2e442f5848512aa 0x259c25f837512de 0x1ac6338bf70e6e)) (q (w 0x38d445d4e459c86 0x259c3628e45079a 0xdd439b85eb12de 0x25546338bf71722) (w 0x390c6cb896b090a 0x317c45d43cd897e 0x10640d489f112aa 0x5541f281530f92))))) (q (q (q (q (w 0x1274065805b09da 0xb0c240811f023a 0x1ac1c5838d0712 0x32e29583b1079a) (w 0xbdc36283470625 0x47c71d804b12aa 0x1b7437880cb00d6 0x35344aa40cb89b2)) (q (w 0x150428881731136 0x4740c685970b32 0x114c4198b57101a 0xf3426c8dad12b2) (w 0x32e6dc80cb12de 0x1bdc27c8d351c4d 0x55630c86b70d2a 0x17ac1c8838d1611))) (q (q (w 0xe342a684a682e7 0x12dc4aa4313871e 0x22ec189871d0833 0x25bc1ba836912b2) (w 0xbd415988450dba 0x5540b98a8505ee 0x206c4e98a7f10b2 0x388c2f580c7102a)) (q (w 0xe441c784d91722 0x1adc37883cd00d6 0x2e42065c0cb12ba 0xbf448681558c06) (w 0x2492065c0cb12ce 0x258447080cb1846 0x17f45c840cb80d6 0x12164e984a68627)))) (q (q (q (w 0x17a2611c2bb1b6d 0x12740a084370a42 0x133423e84b70972 0x13c22f4c0cb12d6) (w 0x35d4161838903f6 0x1ac15d89250a56 0x152c20c44f189b2 0xa6c22c8a2b0a82)) (q (w 0xd1c5fc8ca310f6 0xc8c0ce84f105ee 0x299449283891136 0xf3435982bb0586) (w 0x365c4ac852b1aea 0x376c4b38b3112de 0x32c4b5806b09b2 0x1fd441381728833))) (q (q (w 0xe3c1c68aeb0d8a 0x25520b9cb91079a 0x365c4ac81730bd2 0x25ac26c8b3112de) (w 0x38fc1c241738196 0x1f0c4038869070e 0x2bac3fc89d315fa 0x22ec2a8808b12aa)) (q (w 0x8fc191819d06ca 0x106444d89250712 0xd1c15d82c10586 0x2a1417b82f514ca) (w 0x25644b7896702e6 0x2cc47118ddb1aea 0xe3426c8b911b2e 0x1ac1c7896111c2))))))) (q (q (q (q (q (q (w 0x32c4b583cd0a56 0x12b45eb80c68117 0x5544b386c91c22 0x3741e6838f071a) (w 0x21f41d880ff12aa 0x388c29588e10116 0x31e0358b910bd6 0xf9469c806510f5)) (q (w 0x20744e98b0f0952 0x31c4868af3102a 0x48c49285eb0d7e 0x257426c8ae71722) (w 0x255468383b1005a 0x3fc07d80f110fa 0x23841c6808b01ba 0xf34295806b0716))) (q (q (w 0x1cc426d85a68117 0x25bc27c858b12b2 0x1a343628541091e 0xe3c1c684ad0952) (w 0x22c4a883cd0716 0x30bc4b340c78886 0x35d41dc86d70bfa 0x32e04589510a56)) (q (w 0x259c6cd8ceb12b9 0x5ce70d862f12d6 0x37406584db12b2 0x2c3c53a8833018e) (w 0x31e0458951079a 0x25444ae86771be1 0x1b2444e44198116 0x386c4b587290dce)))) (q (q (q (w 0x259c31787cb1446 0x2bac4b78419112a 0xf341c8838f071a 0x31c414808b12a2) (w 0x37436484ac818f 0x31c4ac84db0196 0x31e1e6838f071a 0x22c4a883cd02e5)) (q (w 0x13cc6ab889a8197 0x25646cb84db12d6 0x1fd45118b570196 0x25441e680c70fe2) (w 0x167c2c240c78116 0x12ec090871d02f2 0x30841798c150096 0x180466786b3150a))) (q (q (w 0xfb41f886d70daa 0x134c6ba83b50772 0x2384063895501fe 0x31e035808b0a56) (w 0x38b44ae40cb829e 0x136c4aa89590bde 0x254406380cb09a6 0x6b408c408b8116)) (q (w 0x32e2b5871e818f 0x5ce4c684c312fd 0x1f721c6c6c91309 0x25ec00a800f0032) (w 0xee61b18cbc8723 0xb521e6c5fd1719 0xf9220cc1dd057a 0x13c655a83c1040a))))) (q (q (q (q (w 0x177c2f2827103e9 0x14ae2f88ca489e7 0x162e0cf819910dd 0x17a611f83371a31) (w 0x18be06880d90e91 0x50a33bc5090e9d 0xd845b24833861a 0x2276183823e90f7)) (q (w 0x22ee384870504be 0x60a470c4831af1 0xcb454b48339066 0x65c2cb490d8dba) (w 0x134425d419788aa 0x10fc32e496181fe 0x134c55442898512 0x1cc56587c492df))) (q (q (w 0x6dc63d4a9780da 0x23a4229884e95e7 0x6642a884bf09a6 0x215623988549843) (w 0xf0455a8a190951 0x319e1948ade985f 0x7dc56b4c7b8a22 0xaec47b81b305e2)) (q (w 0x32f60db8c2e994b 0x30fc07d80f10f89 0x239445a88e8999f 0x23b416b84c7098a) (w 0x22d615d84bf1b16 0x3ec07887e70f89 0x364447447e78576 0x362c26a8be511ca)))) (q (q (q (w 0x11544384ceb8e6a 0x2b9c439802f0162 0x23a43e2884f0886 0x154407f80fb01e2) (w 0x22440c88ceb11da 0x22d43f388f1151e 0x3744588905199e 0xd94142827906ce)) (q (w 0x2b5c1a382bb18ca 0x21c615d88f70366 0x2b5e43887e7137d 0x9dc01784430161) (w 0x21cc42781b10502 0x22d46168ad515ce 0x15446108a67151e 0x22c447487c50332))) (q (q (w 0x23f407b80ff01e2 0x2e0c39a873311da 0x26fc06e82bb05e2 0x6cc56b8d63120a) (w 0x22d64388ca511ee 0x23b44748551185d 0x3dc6cb80ff1162 0x23c44df80dd036e)) (q (w 0x6cc56b8d63120a 0x1b5425f887111ee 0x303c2f24871916a 0x2b5e2298ac2916b) (w 0x26e41d08d490fe1 0x14242f5889511e2 0x371c2c74c0f88e6 0x303c47e8c2188a6)))))) (q (q (q (q (q (w 0x23a428484730a9a 0x388c6bf84bf11ca 0x21c448086d30daa 0x31da607cc291162) (w 0x14243a988f10fce 0x6cc25f84d911ca 0x240415d81b511ee 0x303c39788fd10e2)) (q (w 0x1b241e085e48fcf 0x29fc652c1bb036e 0x13141c28807199f 0x31da675c4530bd6) (w 0xaec47b81b301fe 0x6cc67588e88367 0x1cbc47e87e70dae 0x6ce61488b1181e))) (q (q (w 0x6ce0d98dad11d9 0x1f9e458834717b1 0x209c433830b0e22 0x6ec0db86450bc2) (w 0x26fa47bc6c50dba 0x209c07f8867164e 0x191447b85e111d2 0x17ac39b88fd0d86)) (q (w 0x6dc26d8bc70daa 0x241436e82bb0376 0x23de43889010366 0x2fa438885510fcd) (w 0x19142f0882710ce 0x1f9e36181bb036e 0x2394593c4d9093d 0x170c238839b0742)))) (q (q (q (w 0x6d40dc89cf0d4e 0x39044df4c0f8376 0x134c6bf80ff1ba6 0x32942f288e90776) (w 0x23c435b8c0f1046 0x1f9c47e86030bfa 0xaec0dd81b70bd6 0x23b443889010dba)) (q (w 0x6cc48286c311ee 0x23946c788e88fcf 0x1f9c36b8b9109a6 0x6cc48288711202) (w 0x170a0d9c8f711da 0x6ec0da87e78742 0x7ec07d82f490e3 0x119c0d780b491ef))) (q (q (w 0x236417d88d0981f 0x17ac6524c778366 0x346635982d899d7 0x3740728e351161) (w 0xb9a69cc1b311b2 0x20ac71b8757068e 0x15042a58ab5120a 0x32f60dc81b7197a)) (q (w 0x16c6a6c4d9023d 0x2c3c5a383e711ca 0xf0422980dd1052 0x23f42628cbd156a) (w 0x17ac300860311e2 0x23a46cb88ed036e 0x6cc46c86cb1afe 0xbec46c4cbd8da6))))) (q (q (q (q (w 0x32f463b4d578366 0xf826bcc729197b 0x32ec1dd866b080a 0x1da43b684bb0f2a) (w 0x153c47480eb09a6 0x364c06e85410a96 0x219c17387151972 0x209c3ab8b0f106e)) (q (w 0x1784415882914fe 0xd4439988fd0c8a 0x1400181b9036e 0x241447a88dd0376) (w 0x23b40d988d91af2 0x23f2001ccbd1b2e 0xc65e87330be2 0x1668d85e08007))) (q (q (w 0x105470e8009076d 0x2db469a86010e06 0x131c47488e51936 0xc6ab88d1098a) (w 0xe65e8d9711da 0xc36387291209 0xe0d988d9197a 0x3ae0d986cb11b1)) (q (w 0x13e42848d3511c9 0x1d5e3018d5e882b 0x19cc1c084150dfd 0x241420888ed08a6) (w 0x20e442c85e10c8a 0x20544e7881b14fe 0x23c435b86190b82 0x17ac301860111fa)))) (q (q (q (w 0xbec46884d30dae 0x23640dd81b5036e 0x3ac00189010366 0xd4469c82e6882b) (w 0x6dc26d8375120a 0x3ac0d988d90372 0x2f1a3b6c41511d2 0x1db43d6882719d6)) (q (w 0x1a9a3b6c41511d2 0x6ec0dc86b908e6 0x1adc6198ca48f5b 0x180447e88f10c32) (w 0x17ac6ab88d10c06 0xc48081bb036a 0x23920ddc41511d2 0x13146b488dd9722))) (q (q (w 0x23b40dd841511d2 0xc48081b50eda 0x123c1cd8ac891eb 0x2b2466787e29593) (w 0x1ae4260850908e6 0x24040dd841511d2 0x7743b688ed0006 0x6ec46e88f511e2)) (q (w 0x152c38748f598ee 0x17c447a4ac98dba 0x1eb44318a3891eb 0x1cbc48286dd0a96) (w 0x3ac0d988d90da6 0x23f40dd841511d2 0x24043b688ed11ea 0xe0dd88dd0006)))))))) (q (q (q (q (q (q (q (w 0x1662075c0730f89 0x1b408c41b388aa 0x186447e41bb81f6 0x180430188f119b6) (w 0xc46a86bb0bd6 0xc17e88d4882b 0x234420a8b908edb 0x89a3b6c9cf0eda)) (q (w 0x23923d6c07303ae 0xbf4468476d8eda 0x1db44118ca48f8b 0x23523b6c8e51b72) (w 0x21c247ac00305f2 0xb0417848719502 0x35c28b8ba09867 0x1aec0da81b9065a))) (q (q (w 0x20520dac00311aa 0x1f142f58415199e 0x22c42a689188373 0x6d444881b70342) (w 0x12fc19284db11da 0x105600188d50eda 0x61408c813301d5 0x2414458836901ee)) (q (w 0x24641bd85410a9a 0x234420a81bb0782 0x6d4476889105fa 0xc940db84bf09b6) (w 0x23643b6800311aa 0x6e436b40eb91ea 0x3ae00188d501d6 0x180447888711949)))) (q (q (q (w 0xc46a86c10bd6 0xc46a87c50da6 0x6de2a58de0836b 0x1ccc476890511fa) (w 0x11cc0da87350e52 0x23b20dac0eb1202 0x3ac48084c11b2e 0x6e646e81b5836a)) (q (w 0x33ac2cb880f1051 0x2bcc1bf84c508a6 0x241447e854b0372 0x13644768b311bb6) (w 0x24040da88e51b2e 0x10cc2d740eb81d6 0x6e6200851c836b 0x126a18ac2c10629))) (q (q (w 0x2a5c08f44158a42 0xbf446c88d101fe 0x3ac47486cf05f2 0x23a2001c00311aa) (w 0x1b5c00180eb1afe 0xe07588e909a6 0x1712075c0330769 0x106c333476d8736)) (q (w 0x199e23e8a708837 0x33523d8c47d0f61 0x17dc42947c58bda 0x1bb637386ec90a7) (w 0x3342438c0111595 0x1aec48648918dce 0x23462638d689163 0x1d3a42ac4c310a9))))) (q (q (q (q (w 0x181c661474f8d72 0x1d2e35e874a91ab 0x2f8246cc4c318f1 0x35424b48dd8d92) (w 0x5a63608168892f 0x1f32472c6b71a09 0x156421447cd8bee 0x213e2a5884e8853)) (q (w 0x3782474c4c51231 0xfb423648ed898a 0xfdc2c3446d88de 0x1b0c3e2446f8b06) (w 0x161e2408d288b07 0x2b223e2c7291121 0x1af442a48918d8a 0x23c62a58dd090ab))) (q (q (w 0x23b2214c4470851 0x2a3464f48ed8a96 0x1247ac1050972 0x141c1f540058d86) (w 0x1afc2e148fd89f6 0x12520e3c5b3038e 0xc0c60c49019c5e 0x1bdc0f4870f049a)) (q (w 0x2bf44ed87d310d2 0x38405e89c70fe2 0x1ae436382dd00d6 0x347a482c00308e6) (w 0x1bdc0f4824d0606 0x2bf44ed886919ce 0x3214486c0030fe2 0xb7403580e70e8e)))) (q (q (q (w 0x4b248cc0030d8e 0x192c3da84e50292 0xd6c3a2882d0c4e 0x7a4387824d0606) (w 0x21a43ba8ce70dee 0x2bf455c890d13b6 0x241448c89c70fe2 0x1ae436382dd00d6)) (q (w 0xe842618c4508e6 0x4b6001839d0746 0x1b1c0a4c9d31909 0x1bec09684928607) (w 0x1ae418188510fc6 0x1f8a096c4730986 0x1b1c096848f0292 0x4b623984c30d72))) (q (q (w 0xe840a4cbfb091d 0x2d52181c4730986 0x304c55a44e58c06 0x1c3e27885c28c4f) (w 0x1fa453f8b571036 0x130c2398ded0fc6 0x23f23a2c6bd0b66 0x1b046f684950c5e)) (q (w 0x180410f482d8006 0xcc2e683b6920b 0x114c30c8b00921b 0x177e1e085de9233) (w 0x267c67c4a718b66 0x2b2601d81f4952f 0x2b2e03681fb0445 0x2bce07e80f30fc1)))))) (q (q (q (q (q (w 0x158e3ca88030ac5 0x16fa401c6c91b49 0x1a84349839f0c36 0x62c0d081429743) (w 0x1d8c06d41438312 0x4720c5c0030e76 0x15344c7473b81e6 0x152c46747638aa2)) (q (w 0x12a23b1c7631182 0x2b944494be1941e 0x3d4077883495cb 0x31de6f48e0a97f7) (w 0x212263cc6430515 0x221c00a800f0032 0x6d60da85aa993f 0x271a652c729158d))) (q (q (w 0x1424260858f141e 0x384073818a997b 0x99413886709987 0x19c412388d484cb) (w 0x284c5f448d58cd6 0x333e39c8e229427 0x584142825d1139 0x6160c28a4702be)) (q (w 0x12ea44ec9570b0d 0x12ea523c05500b2 0x1c52668c049009a 0x187452b4bf197e2) (w 0xc2e185c1080a 0x165c200859299ab 0x339e39986d099b7 0x30625f6c00317d9)))) (q (q (q (w 0xc4b14c198006 0x1e001800692c7 0x32ba39fc0030e7d 0xc3a44caf8006) (w 0x1d0600187408e93 0x1e6a3a3c0030e8d 0xc047479b8006 0x1e76001879c811f)) (q (w 0x1d323cbc0030f2d 0xc116474d8006 0x25a60018968845b 0x368a52bc00314ad) (w 0xc3174ceb8006 0x18be34c8b608007 0x268434cc6010dad 0x11f46ed898a96c3))) (q (q (w 0x180c5cb4cf9893a 0x33e40aa89b2972f 0x325267cc4f909b2 0x25fc4d98495079a) (w 0xe842e24d05931a 0x1a3c5cb8b6112fa 0x134c4c54b618d36 0x1a3c6828b9716c2)) (q (w 0x295c12189b919f2 0x110c332842319f6 0x190c2c9859719b6 0x9ac146808b0c12) (w 0x1e7447e859496c3 0x182414a86650c96 0x7ec112466584d6 0x148424e4cf980da))))) (q (q (q (q (w 0x22ac28785949a37 0x306468fc1090896 0x131c121898b12fa 0x26843278963098a) (w 0x17ac30186011366 0x9ac5b08d931566 0x29d440787bd070e 0x1ea43d189d31036)) (q (w 0x27340cc87a10f4e 0x1a3c65c89c30e2a 0x154438986e50d36 0x22aa3d0c08b06aa) (w 0x262c4be850f0212 0x306426284c70b2a 0x1e7c045829d08aa 0x364c13586090e9a))) (q (q (w 0x1c4c3728cb90332 0x1e8e2a883550e2a 0x22aa3d3cd931365 0x424203840902a2) (w 0xe7c4c5897d0b7e 0x268460c84c5098e 0x20243bd89cf1b26 0x18043d387a31026)) (q (w 0x1c540cc85eb0c06 0x1a6c3478cb91386 0xd542a887130dca 0x101e25f86d70116) (w 0x25ca204c4d312e5 0x23f466647a39372 0x136426987a28f53 0x25fc399897c8f47)))) (q (q (q (w 0x1ea43d186d696c3 0x306466d880713a6 0x32e44e681990c9e 0x9ac3ce808b0d1e) (w 0x1c4c37287150c12 0x2a423d1c3550aa2 0x262c1f0847d01fe 0x268422a89b9073e)) (q (w 0x2afc6c9829d1296 0x201c40584d913a6 0x295c3d48cdb1892 0x17ac30186010c9e) (w 0x1e743cf84070f46 0x273413582430e9a 0x1b9465c87150c12 0x27c3d082d10116))) (q (q (w 0x18bc0cc82f905fa 0xd542a887130d1e 0x262c68f8a56853b 0x268432889b90396) (w 0x1eec4e9808b0c12 0x28ec32787c1101e 0x180c30087a71892 0x32e44e18715139a)) (q (w 0x27c3d082d10dca 0x1c4c347862f05fa 0xd5414e83870aa2 0x114c51544078332) (w 0x25f23a6c6d7097e 0x2d84369479f89b2 0x1d343d1c6d709b2 0x6642a889c3080e))))))) (q (q (q (q (q (q (w 0x2d9a203c29d06aa 0x122c68287a787a6 0x262a3d4c4bf092a 0x1ea45aa84d30f4e) (w 0x274c25f8a2b092a 0xe1c3de8a230f76 0x1a3c4e189cd0dae 0x30623a6c74d0e26)) (q (w 0x336c22989a10396 0xe1c3e0880f1456 0x1d343018601098e 0x32e438a829d080e) (w 0x1e84168808b0dca 0x18bc0cc82fd013e 0xd542a887130d1e 0x6e43cc8800853b))) (q (q (w 0x5b401f8748880f 0x34c0a580cd02d6 0x5ac01f816c819b 0xc317c131007f) (w 0x3340dc80d10e9b 0xfac3c987770ffe 0x164c2cb8cdb0846 0x203c3dd877d0c12)) (q (w 0xbf404f41b98f82 0x1e9e27385848f43 0x7d23d4c7470f35 0x33cc51dc7470f1e) (w 0x10451d4a918176 0x2a440b5816f017a 0x38ac33340418bb6 0x2f40b545db88fa)))) (q (q (q (w 0x10b40b640bd8176 0x52c06683eb085b 0x1d32066c6090a1e 0x10b20a5c3eb0eee) (w 0x1ffc3b787930262 0x5aa216c6090a3a 0x1dc43b4813101da 0x3b604587410e7e)) (q (w 0x34d407f85210bb5 0x26cc262851d9316 0x1b5c301897d1296 0x364c26384bf0b12) (w 0x59c38682f90f42 0x1d361aa85511386 0x10441683c50bc9 0x20743c18a7f14ea))) (q (q (w 0x258c1d0881f102a 0x180c300864f1342 0x9ac30485510bd6 0x108c0a5404181b2) (w 0x1e0c403859719b6 0x35c30487f913a6 0x26e44c5414b81a2 0x23f23b4c6d709a6)) (q (w 0x201c2c985970846 0x182400180ed0efa 0x36406880d70116 0xe74205880881db) (w 0x91c1228cdb0896 0x1ddc116879911fa 0xf344d1422d8ee6 0x110c2e28b97131a))))) (q (q (q (q (w 0x164c2cb848d19f6 0x1dfc3be89cf100e 0x193c1168131007e 0x190c4e689b901da) (w 0x35c135828d0c12 0x1c54045814b01a2 0x273402087690aa2 0x52c34d868f1386)) (q (w 0x32e438986e50116 0xd542a881990e2a 0x1dd43178746807f 0xa54409879b0f06) (w 0x34406c803f0cca 0x32e4304819901ae 0x9ac04587130dca 0xfe2a883550e2a))) (q (q (w 0x312a020c4d90811 0x129457587a30c06 0x336c066842c81db 0x1e0c40380bd0b26) (w 0x26ca05ec7f913a6 0x180c4be894b0a3a 0x2f407680410dae 0x6e41c3803f1b26)) (q (w 0x22c17c82fd0f42 0x6642c481670e1a 0x32e44e18715139a 0xd542a887130dca) (w 0xa74167874d053a 0x1d410e403f8d86 0x31a443c80bd83da 0x252c4a286450536)))) (q (q (q (w 0x2db42f586030c02 0x1b0c55384c51282 0x180c11340cd851a 0x21e422980751296) (w 0x154406681970b2e 0x252a066c28d0332 0x2d544a640ed82aa 0x180c076893f0a12)) (q (w 0x164c2cb84531296 0x2db44a040ed8aa2 0x170a098caa7098a 0x1afc2d9858307aa) (w 0x18044a589450297 0x3b409885eb0c06 0x218c4e780cd038a 0x21a44078865104a))) (q (q (w 0x1f0c3d082f9070e 0x6641aa803f10d6 0x218c4e7814a819b 0x25da076c865104a) (w 0x165427c89851a6a 0x21a4407845301da 0x71426284c70bd6 0x176c1cd841481db)) (q (w 0x32cc07f85c30e72 0x25f435f85b308fa 0x71407689a11316 0x218c4e785890e1a) (w 0x131426384bf0bd6 0x1ce468d85da81db 0x25f423e8cb301fe 0x31a2098c6031316)))))) (q (q (q (q (q (w 0x261444080bd817a 0x25dc05e887e8297 0x165427c814b1466 0x4c4229829b0c8a) (w 0x131c26286c301da 0x20942c4870d097e 0xa34434880f10ca 0x2f630086030bd6)) (q (w 0x14241d08ced0b7d 0x7143b640ed8a8e 0x11e410e849b19da 0x2ad44dc81ed08e2) (w 0x26842d9828d0262 0x388c39c86f10c02 0x1e7c301858912fa 0x1d435f85b301da))) (q (q (w 0x111422988891342 0x165c66d819709f2 0x59c38680bd0b26 0x2ae443189cf0aa2) (w 0x21a44078865104a 0x17ac066808b070e 0x1f0c3d086010c06 0x6641aa803f10d6)) (q (w 0x4c65598592817b 0x22b444581ab0231 0x1f7c28580f108aa 0x11cc4c5414b92fe) (w 0x114c0dcc76912fa 0x52c5aa86d709a6 0xa3411281fb1722 0x1b5c26981b88297)))) (q (q (q (w 0x17bc2d980ec8373 0x25fc4d186c1088a 0x77c22981b916aa 0x2ae44e782270296) (w 0x218c098808b10ca 0x203c2cb8cdb1722 0x33405e855110d2 0x1f0c1c3828d0f42)) (q (w 0x6641aa803f10d6 0x3b622a888a819b 0x52e22a84531111 0x33403a80ed16aa) (w 0x1544434880f0b2e 0x66401f87a1017a 0x2d421f8bdc819b 0x1a1c03a81ab044a))) (q (q (w 0x19a422a897d10fe 0x142437c889f0c2e 0x33435d86dd174a 0x1e8409885970886) (w 0x21a44078387051a 0x59c2a8886313b6 0x21ac3e180bd1722 0x2acc0cc8355007e)) (q (w 0x11f42eb403f817a 0x197c34340bd81fe 0x1ab40fb82f4819b 0x1a1a098c70b0bd2) (w 0x120dcc25b049e 0x8b62d986450bda 0x1d043cd877104d1 0x1d409042458e8e))))) (q (q (q (q (w 0x311c4d9424f8356 0x1e5c3c681f484d3 0x9ae2ac871483eb 0x2fc214ec4cf1b15) (w 0x114c33843cd88a6 0x102e6ea88228813 0x1b242d98a710742 0x10b60368120882b)) (q (w 0x20d221fc5b31bf9 0x265400c800f002a 0x14763a483ea8937 0x171622283bd07c1) (w 0x295a2ebc19d1a7d 0xac10f45db8c46 0x1adc5e845e9844a 0x98412f81648c5f))) (q (q (w 0x197e60b85be84c3 0x1762332c0ff1751 0x1cfc51f41e583ca 0x1a1e05d818a8cd3) (w 0x1d362a485430fad 0x2bfa3b4c6c51971 0xbdc179876d83ee 0xbdc3b6895a8edf)) (q (w 0x1dc61b087268edb 0x3223b9c39d0a39 0x3ac2e947758a12 0x184c30783f30ba2) (w 0x3874359849e81d7 0x1a8a3bec26f05ae 0x152c09646a381ca 0x1b744f1412d8dba)))) (q (q (q (w 0x1e4e3228a868eff 0x1e5e1e5847d1c29 0x123a3d1cd230bcd 0x188452b47ff9446) (w 0xbc46cf82f2903f 0x258e1e083e0905b 0x278e30786150e09 0x4402b80530285)) (q (w 0x15e14b809e80a7 0x47a519c0551849 0x119c3414a3b81e6 0x48251fc9950e6e) (w 0xda44644a8781fe 0x18542a0854d0e4e 0x6ac08d4aff8c22 0x2d8615d8d248237))) (q (q (w 0x62c28185150fad 0x28dc2e94b978e82 0x183c11e8239133e 0x2a1425b4a378c26) (w 0x2ea607b82f6974b 0x17025e8c02503a1 0x1ee2124c249049a 0x32a126ca3b1bce)) (q (w 0x3862065c6110c2a 0x37b44d487e908a6 0x1ee63698a370e5e 0x66446483691751) (w 0xbe44a48aff1452 0x11cc1e087b91266 0x25ec4c485090d92 0x12f44ca8b9109a6))))))))) (q (q (q (q (q (q (q (q (w 0x1b5c25f8a77135a 0x26a45aa89ac8f73 0x11cc1e088ed06f6 0x2e44269897b1312) (w 0x26523dcc7b91362 0xbd23dcc7b909b6 0xbda476c2bb1782 0x278c4d64a3b8216)) (q (w 0x1e4e2f6879295ff 0x5c23dcc7b90dad 0x1ccc4f1868309f2 0xdec4e989ad100e) (w 0x152c23983c11372 0x1364269897b1312 0xabc25f860f0c22 0x1ee436b82390466))) (q (q (w 0xab43078611147e 0x8e411987b9055e 0x71e1d081c682e3 0x2efa156c3c11835) (w 0x2bfa341c3c901ce 0x26c251fc4f90a12 0x1ee415781711abe 0x16020b8c2390466)) (q (w 0xff41fc83691afe 0x184430a871f0e42 0x2bfe17d89488f73 0x4623dcc5890f72) (w 0x6340cc88c902fe 0x185438f87210436 0x5c43dc891b0c22 0x2efe25f86d482ff)))) (q (q (q (w 0x19cc5e0c6191359 0x203418b883d1a76 0x5fc5df85971456 0x26a41a3854108a6) (w 0x180c4cf87210e3e 0x18543dc891b0c02 0x17ac146860f0c22 0x2f044cf417f82e2)) (q (w 0x25ea3dcc6010e52 0x13e428489cf1796 0x2cf42d986b71072 0x1ee44cf89ad0ce6) (w 0x114c30087290d9e 0xabc4d485eb051a 0x8cc0b8817f0d02 0xca44544bc18472))) (q (q (w 0x48c3e181ab070e 0x26b422986731086 0x17ac14687290f72 0xabc10d82b11352) (w 0x12fc11c82330d02 0x2f060b8817f1782 0x4625e5c0ef1c61 0x1b3c0914bf181ea)) (q (w 0x305a60dc18d182f 0xac40d582af0436 0x8e40b8817f0d02 0x14446a84c178466) (w 0x1ee439389ad0a82 0x184430a84530e52 0xd1c4d485eb051a 0xabc10d8c1b1782))))) (q (q (q (q (w 0x5fc34082330472 0x5fe60b88a902e2 0x86e0bf87311329 0xf041d08b93094d) (w 0x130c23989330b66 0x18044bd88ed133e 0x1b242f5805717ee 0x15042b7836d1312)) (q (w 0x86c06587210e3e 0x184430a817f132a 0x32e0b8823d0472 0x1e844998e2311d9) (w 0xbec4a484a50d02 0x5c411c8233055e 0x35fc4c4417f9236 0xabc340817f0437))) (q (q (w 0x5fe0b882390466 0xd444648a3b1291 0x2c4a1b6c34706aa 0x25ec35e84c308e6) (w 0x278c27c85258a4a 0x265430c89ad0e6a 0x288c41b84090cda 0xa342ef882314fe)) (q (w 0x267c2d986c30bd6 0x180c4d486450c02 0x32c4d8817102fe 0x134c07c84ba91db) (w 0x29fc46485830776 0xf3441b85410aa2 0x26b414e89950812 0x23b44c4836d0f26)))) (q (q (q (w 0x180c4cf89a90c8a 0x17ac146817f0c02 0x32c4d886c302e2 0x12c10881fe8197) (w 0x7f402c8e0682e3 0x29fc156405983fe 0x82c2e9417f93a6 0x32c309860f0426)) (q (w 0xab63248a568423 0x82c11c8ae70401 0xb8440148ed8196 0x20a43e18afd070e) (w 0x6342398ab51056 0x134c08c897b1312 0xb6c18b86d71722 0x1540fd89491566))) (q (q (w 0x7b41468a3711da 0x82c109823902e2 0x13042c941718196 0x84c5c6420b8a12) (w 0x84c36b482b8196 0x16cc20548ed8196 0x267c2f783a1156a 0x11cc47684bf0422)) (q (w 0x2e444bd882b1312 0x24cc065821303da 0x8463d0817182e2 0x1222109c5f50e89) (w 0x185415d86b51afe 0x84449981fd0c26 0x8e40b881ff0022 0x102e24583fd0196)))))) (q (q (q (q (q (w 0x122420586811719 0x84449982bb0d6a 0x184c1fe86150916 0x7fc0088233055e) (w 0x32c11c817103fa 0xabc3408b908197 0x8e4065897b0466 0x132c02c417182e2)) (q (w 0x25ec0b88e2280b3 0x2eac58140cb8196 0x267c4ea8b4682e3 0x3ac22983c11372) (w 0x26a44bd84730982 0x2e344c4854b0e66 0x1cd44ca87291362 0x177a0fecb910da6))) (q (q (w 0x284c403869b14fe 0x1b0c22985f10b2e 0x1f2a108c54b0c8a 0x2d1c30c83a10e96) (w 0x114c1e085f1133e 0x2e3425f898901d6 0x1b4c39789a90dae 0x26b45c8897b0a12)) (q (w 0x363c4bd40eb83fa 0x26240fe89ad1722 0x3ae07589b1171a 0x3ae0758bc71329) (w 0x2dea0fec9d31005 0x102e22983c101ba 0x25ea415c7470f1d 0x206c2df48ed9c46)))) (q (q (q (w 0x142469a897a93c7 0x1a842ef4a3789f2 0x219455c88251372 0x2246361854b1122) (w 0x25ec4c483c1168d 0x18044cf8e231afe 0x2afc07586031352 0x2654229858f1016)) (q (w 0x2cc42a084bf0b36 0x180c4d483f91996 0x183c38284f901d6 0x152c2c7459b8c2a) (w 0x265251dc453098a 0x288c4078a3b0a4a 0x13e453888231052 0x26c410d86450d86))) (q (q (w 0x183c30a87050b36 0x26a4300899f0bd6 0x163a10dc0eb0c06 0x15042298bbf147e) (w 0x203c1fc86151996 0x25ec1d085bf103a 0x180c4d486191c46 0x86c4d686b70bd6)) (q (w 0x3ac300899f0b66 0x14946d689948a4b 0x19b41bc8c9c8a4b 0x276c41b88671126) (w 0x18644118a7f104e 0x33721bcc6dd0c8a 0xdb44bd877f0742 0x31a44c481ed1966))))) (q (q (q (q (w 0x1b0c322837914e2 0x1adc30c85251362 0x26a42f5821b135a 0x18044cf85b30c06) (w 0x1a746e2421b81d6 0x13142c789df100e 0x22a40d188868a4b 0xc5c194829b0efa)) (q (w 0x221a2cdcb01167a 0x6340cf812300ea 0x306a2cdc59b13bf 0x2c4e0cf888700ea) (w 0xc94464859b1265 0x114c2928b010a9a 0x2d441f04525898a 0x13e4251459b8b7e))) (q (q (w 0xe844bd85251757 0x1314589859b0736 0x16cc48d85eb0782 0x267c35b89a908a6) (w 0x2efe36f8a568a4b 0x20244e7895f0b7d 0x11f43cb85410b2e 0x16cc07585eb07f2)) (q (w 0x2f064d686b7132a 0xe842848d4b14b9 0x3ac2f58bc112f6 0x2f064ca8453135a) (w 0x8741ea86951611 0x1d42df86f7038a 0x273c4ed8cad14fe 0xa6c4048807110e)))) (q (q (q (w 0x16cc0658d510b2a 0x34d2443c6b708a6 0x15044438b0989f2 0x2f04263897b0f2e) (w 0x26b429289891626 0x1cc459887b9132a 0x18044cf85eb07f2 0x86c36786031352)) (q (w 0x48a292c0eb1236 0x131410847b980ea 0x1c540f6836c8423 0x201c53f89f118d2) (w 0x2d1a443c6c30b2e 0x12ec1dd85830fa2 0x1e5c464897b01f2 0xfe444385410aa2))) (q (q (w 0x1914300899f0bd6 0x277c108898908a6 0x26c439a89950d9e 0x180c4d4821b0a4a) (w 0x9323e8c0eb1236 0x12e41e7804d0012 0x11f43cb858501f2 0x26243e884c712f6)) (q (w 0x1cd44ca89df0422 0x180c4d483fd07f2 0x3ac48d821b0d9e 0x19aa10dc5251362) (w 0x273c41e85bf07a6 0xdb43bf886310ce 0x29c4634898903da 0x1adc30c83790b06))))))) (q (q (q (q (q (q (w 0x1b0c322821b135a 0x26a42d985251362 0x246c3008603133e 0x2bfa10dc0eb0bd6) (w 0x1c8438f858106d2 0xff41fc86110c2a 0x23b2126c5890436 0x149640389d316ce)) (q (w 0x14942c78a3f11d9 0x131412689b10a96 0x183c30886890886 0x26a44c483c10196) (w 0x93602b89948197 0x35fc10d82030196 0x149653389328197 0x1ccc4d68317064a))) (q (q (w 0x58a2c0c9a90196 0xc41a180f71afa 0x31f41db8ae71aea 0x13e428888a90946) (w 0xff41f9823d0466 0xdec4bd86cf0406 0x26c41e082fb1292 0x265439989ad0e5e)) (q (w 0x26a42fe80cb0e6e 0x2322018c0eb0436 0x2b7c3bc818d191e 0xbec4a485810062) (w 0x1b3c10d854b098a 0x26c436e8737132a 0x1ccc4d686b70e5e 0x26a42fe899f0196)))) (q (q (q (w 0x684454403181d6 0xf3c02685d70246 0x3e443484b9101e 0xdb42a085850e26) (w 0x8e423e80590f2e 0x86c10183fd07f2 0x1b0c39b89950d9e 0x1cbc4d886dd01d6)) (q (w 0x26a40658733135a 0x24ca0b1c0311312 0xc5c1928809168a 0x142435b8adf0b26) (w 0x30541b780528467 0x12dc25d86b3079e 0x15042a888c901f2 0xff41fc823d0472))) (q (q (w 0x2aa446440539362 0x3ac367818d0332 0x26a40658737132a 0x8ca11ec0311312) (w 0x17ac0b1897b0742 0x26c436e85fd133e 0x26240298733135a 0x1cbc39b89950062)) (q (w 0x3ac4d480cb0d9e 0xbdc4a44163847a 0x179409181ef02f2 0x20941dd83cf009a) (w 0x1c4c07c88650972 0x1643cb836d0b0a 0x58c263897b08fa 0x1b74018898900a6))))) (q (q (q (q (w 0x26c44ca89ad0d86 0x1b3c39787370e66 0x17f44cf85b30196 0xff41fc82391352) (w 0x86c10180eb0bd6 0x1661a38ba88063 0xd1c2a083171455 0x1ca45b28ca5146a)) (q (w 0x86c14c860f0c22 0x28aa065c03108a6 0xaec6fd834715e2 0xbec17e89491266) (w 0x86c14c82030472 0x128a0b1c03108a6 0x26244bd83c1156e 0x166427c8a370a12))) (q (q (w 0x1efc3e08abf101e 0x2522119c0eb0bd6 0xbec17e83170a4a 0x1b3c1a38233070e) (w 0x58c2a08d410e4e 0x184430a80cb135a 0xc4229821b0532 0x2522065c0eb0e1a)) (q (w 0x1ad417d82fd1642 0x13144bd898908fa 0x18540658163898e 0x7fa065c21b0c26) (w 0x1c8450d86cf1466 0x184430a836901ee 0x86c10180eb0472 0x6340cc88c915fe)))) (q (q (q (w 0x2b62065c21b0196 0x1024269884100a6 0x17ac10886451312 0x114c10d829901d6) (w 0x14e06589b10062 0x8ce30e861b14ad 0x184c30a816300a5 0x6344b740538436)) (q (w 0x58e02981991192 0x25240bf80f71bd5 0xf3417d8837068e 0x3ac2f586450812) (w 0x2324018821b0532 0x152c36280530332 0x32c4d881631312 0x14e58a8dec8063))) (q (q (w 0x2af45f440cb8dee 0x20942ef40eb8d86 0x2fa407588650d42 0x58e1e086450d86) (w 0x86c10180310499 0x86e1d084948063 0x8e62e18d7b0b7d 0xe8411ec5011a2d)) (q (w 0xb0c0808b7e849b 0x7241d485c286db 0xea61a58d1086df 0x1d021f9c2990ce5) (w 0x1b845df43f988f6 0x149636e8be887fb 0x1e6a15bc2b70609 0x32722c0c3530696)))))) (q (q (q (q (q (w 0x1a6c2f0460f8fee 0x184e3228be90c23 0x58230ac0730231 0x39c3a0468989f2) (w 0x1a0e0f986828f7f 0x9b613682730bc1 0x287a139c4530b1d 0x3643a047c18742)) (q (w 0x10ac21086708fa3 0x22a61e484ac910f 0x23261d38cff091d 0x146e3cc88010a35) (w 0x9363a4824d07d5 0x1be23ccc6250df1 0x191446a48018dc2 0x246e33589a691db))) (q (q (w 0x1e62499c29b0ce5 0xc744004327864e 0xe8c1de851c8f33 0x22bc547894e9293) (w 0x140c28a851c92f7 0x109c335451581aa 0xe741f5441f883e 0x26263728cd6884f)) (q (w 0x265628985010fad 0x2522213c427091d 0xa4cfc39d0786 0x267c1f584ad01c6) (w 0x267e0688473073a 0x19ca4d4c1a9111d 0x101665d83eb080a 0x26b60e081bf05e1)))) (q (q (q (w 0x12b24d8c0e10959 0x1dac212855b01d2 0x11cc001800707d6 0x1e06880d90116) (w 0x1f7a074c1ef0bcd 0x33c28a476b81f6 0x8fe018823e8a2b 0x2ac204bc031012d)) (q (w 0xc433e49df8062 0x190601886408cfb 0x2ce219bc031066d 0xc45664a1f8062) (w 0xd860188360946f 0x324a51fc03115a9 0xc45c04ab18062 0x2b360188c62956f))) (q (q (w 0x256a42fc03110bd 0xc4007495b8062 0x560188014801f 0x358a00cc0310031) (w 0xc46fc4ad58062 0x22ee01888ba95ff 0x61243dc03110f5 0xc43b741858062)) (q (w 0x4c601881308edf 0x1db23b8c0310ee1 0xae442240318062 0x22c05d86688edb) (w 0x2c4e07787de8cd3 0x1b843b64b21823a 0x200c05d80da8edb 0x2ce600788468177))))) (q (q (q (q (w 0x22ba5c0c10705ed 0x2efe44c888f1852 0x2f0604580e30d0d 0x22e21a6c34d0f35) (w 0x37b260bca8f0342 0x10841f04c1b9446 0x281c4014421884a 0x6400a8b38884b)) (q (w 0x76431885d8940f 0xda40184b398bfe 0x1ab43914c2581ee 0x318e07b83691442) (w 0x1a6c2708cf50ac5 0x38c45928188991f 0x6ec07b83691442 0x324e1b5823e964b))) (q (q (w 0x622656cacd14cd 0x28607a80a11066 0xd2419ccf309e5 0x6845924cbb80fe) (w 0xa5430e8672964b 0x17fc31685d8999b 0x335e2d985c28c5b 0x18f266ec36b1969)) (q (w 0x59438580810106 0x33d607388a899db 0x26a653c89a91145 0x33ee0d081a710d9) (w 0x33ec44781ab10dd 0x171e30c85c699ff 0x296a682c3671175 0xa9c11f4a5b81f6)))) (q (q (q (w 0xfdc0a14d178542 0x346e14481438cba 0x2c72454c0e31151 0xd7c11f4d1f83ba) (w 0x16cc279436586ca 0x2bbe57784949a47 0xb6c35681dd19d9 0x19a2676c33d05ae)) (q (w 0xd840184d2981b2 0x6400a801a8063 0x15f46c44d39801e 0xda45108c630d5a) (w 0x61609981849a7f 0x1cc44289571091 0x25326a0c06d00ea 0x142c457476b8ed6))) (q (q (w 0x2243568a489aa3 0x59416b8ced03aa 0x3a044c9c105b6 0x7ec5c04a49810e) (w 0x28fc1b28a729703 0x109a6abc33b19db 0x2fc2213c5150e92 0x3bc0c24bf180da)) (q (w 0x3540678426830b 0x7e4036821c884f 0x1dce1d187729ac7 0x33b408081071069) (w 0x23bc61f8a6716a6 0x355c68f4ced8576 0x355e00b81849a3f 0x32725d4c3651751)))))))) (q (q (q (q (q (q (w 0x16cc4644d698d36 0x462464c9cf1446 0x8fa6bcc0d71352 0x1fae59c83650fd6) (w 0x18b60de862d1205 0x26526bdc64d0cd9 0x34406c89958e82 0x362624a848f1afb)) (q (w 0x30761e08c1d094d 0x1782316c62d11fd 0x3646305860903da 0x3dc6cfc4db0239) (w 0x8640914da3835a 0x22dc26d8bc715ce 0x237a6d1c1ad1b46 0x2f1c573820f0576))) (q (q (w 0x1bc426d8e39116e 0x6f457388d6841f 0x368e6d1820e91bf 0x230c6d2c0f713bd) (w 0x368e46f8da3125a 0x2d4c50f83651aed 0x37b26bbc2bb05ae 0x241442b892f1462)) (q (w 0x13e418b82511862 0x2724042815f02ba 0x211c178836502f6 0x2ad24e4c1070202) (w 0x25c26dbc8031432 0xf043698c110e6e 0x36dc4974db98c02 0x7b46dccdb91b8b)))) (q (q (q (w 0x237c23980dd1392 0x37442a41a5834a 0x308c55b81c5118a 0x1c3446f88b715ce) (w 0x15742a58da29ba3 0x33b667689989b47 0x23326eacd97126d 0x237c6ea8da51b2e)) (q (w 0x24b467688c29bc3 0x152c2ae8da31bc2 0x368e42a89a499db 0x319417880dd06ce) (w 0xb5c0e28a1f03ee 0x378615d8c2315ce 0x6b426d8e13194d 0x281450c88029bcf))) (q (q (w 0x200a6f4c3c10d92 0x2ba430c85b3026a 0x311c3008935125e 0x1cc423980dd097a) (w 0x367e0d68d9e826b 0x367a6f5c6010979 0x237c6f08939026a 0x26dc3988afe826b)) (q (w 0x37c615d8a8f16a6 0x1cb4373852d1a09 0x37c449c89371c6e 0x266a09ac8df026a) (w 0x7dc17883670ec6 0xaec6bb82d7143e 0x1cb634c892e8a5b 0x1c9c24483f70cb9))))) (q (q (q (q (w 0x106c01a4d058d6a 0x2cec3384df18bb2 0x153459288b69bf3 0x4d42968939125a) (w 0x4d62a088df094a 0x14b616e8a93156d 0x121c2da873d1a09 0xd8457f87710e5e)) (q (w 0x76c29686ed10be 0xaec6118ae716a6 0x121e2a084a50916 0xb0c39380a30285) (w 0x8c4718872f0d5a 0x3dc63182f314e6 0x22dc1b48c251702 0x24e46d6892d0a9a))) (q (q (w 0x15046768135090e 0x32542e140a391be 0x7a438989a30d36 0x287c0fb82f1068e) (w 0x308c36288df151e 0x2b9c0e282bb05ae 0x2e0c080801a8287 0x30c441f8dd10a2e)) (q (w 0x76c23986f116d6 0xaec16b831715ce 0x237c3868ab701ba 0x3c46cb87de83d3) (w 0x2b9c0ed81e901f6 0x2bf4434814313b6 0x3744e387f1139e 0x1b1446f870d156e)))) (q (q (q (w 0x22b4235899883d3 0x223c23588c2890f 0x20d4235801a8e7b 0x50c0f480fb01e2) (w 0x2bf44e7880710d2 0x3744e387f113a6 0x237c5738ab703b6 0x50e362870d0146)) (q (w 0xacc35385dd1b71 0x374443481a51aba 0x271c5b587f115fa 0x1b74362847301ba) (w 0x219455c8c8483d3 0x28c0f48d9e8bbb 0x28642c141e98286 0x18041e0892f094e))) (q (q (w 0x139439a89350da6 0x28c23981e9126e 0xe120f4c1430d8a 0x201c07b88b708a6) (w 0x1b1406e89c713a6 0x29ce49b84e5126a 0x2bfe02d819f1b61 0x684718811910ee)) (q (w 0x7c0138cb0964b 0x213c4058bc1157e 0x2c9445b8199070a 0x24d4539814708a6) (w 0x24b46c7893709ca 0x7a60a180a303d2 0x225c6ea8ad3041d 0x142c0ce8df2841f)))))) (q (q (q (q (w 0x7a444b820f125a 0xe5a0f4c4730286 0x3162da86b5018a 0x1bb442f83611706) (w 0x2b9c5a981db0a5a 0x83e15d8c231bc2 0x1dd2539cdad1271 0x245c49a4ad39b82)) (q (w 0x664569893709ca 0x245e06e80f7116e 0x2c967188b1f1649 0x2f0440480270ffd) (w 0x11cc2848ad30eea 0xf045a0892e8fff 0x1b4c384860109f2 0x1ca4373833f126a))) (q (q (w 0x6643ff893709ca 0x245c0188b25116e 0x24b40a3893911be 0x28c0f4820f14e6) (w 0x186449a47ff91be 0x24bc36c86030c5e 0x1cc426d8c4d0a2e 0x245e44b8dd51bd6)) (q (w 0x24b4285819d1b91 0x24e43ff8897122e 0x11cc05181e9041e 0x142c6a940a391be) (w 0x302a0f4c47308d6 0x1f82107c6dd0652 0xd9c3b588b316d6 0xbc406e80f101f6)))) (w 0x35dc0ed81f718ca 0xb5c46f8ae7143e 0x1ffe15d82dd151e 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,15089819494550180372486),(2,38387453524888936023310374),(3,31240913386210273165931736363987632555997047988230),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(20,126033025614159698469126149),(24,9408663730893022838934),(31,572010483016966175),(32,14563328084),(41,14056873898312483905618),(43,1843368),(44,100616455315519),(53,1491011),(60,9482765983353985859765),(68,626470203544993465528732614813),(69,67),(71,3189150858733424164177580376726053472253952017),(75,4422080338314117699579800034803847),(79,1376296),(80,549711271537550549223010877575),(81,3712099416264220234071442211635221),(83,87970997739653),(89,72845418376549429549342860),(93,6937267453950134949216130187829252),(94,972895731307700358),(95,10404368998033204142103),(98,75566276242941739223007364),(99,123705595445384),(100,12986944728738600517663),(101,2535603292888878156238794932265042),(102,628946386445513113324024627374),(116,108203214782563844903854121),(117,314473646385372383421888348230),(118,1134986279256858705),(129,968371787091099795),(130,972895730301067411),(132,139102651064477),(141,972863841242325128),(147,4482704705576210023342435077455894),(150,38388006895682650913808439),(151,1139540462862303411),(152,42041622560114869826175201392704331926),(154,249114775712188215328903597435122388475956),(156,9371806272641328963731),(157,118757323243553),(159,1720444884227964983),(160,118761551708365),(161,30409761938180332498365666194809856052),(164,2353017033360305989219557738840072),(165,131951059804241),(167,1769577),(169,76170591758970140204089500),(170,16174981289),(177,38387896287282400233979991),(180,37782141979261094703915037),(184,1967626492090138552567910504120375),(185,1135024768069632089),(190,1720444885033271351),(191,124825944775239551612018726),(194,67103500285675462634741907),(197,19949194611137382822494212),(201,2393564521407059343750801230389277),(203,12986944728738331615249),(210,11299905045140191192309473458776031678412759180094693014413364),(217,12986944727638819995665),(218,9445746396616225054880),(219,4685981954812339216466),(220,8892402627796626940069),(221,100616656650375),(227,13134550210373489172521),(232,10773132750418941878276),(233,10773348923201055662084),(240,99517413433477),(242,8707908163811694452869),(244,314471832406320128971765948436),(245,1026919682631049348),(250,262460819745340580137078677510),(254,1860035030454779926),(255,95668787273862),(256,100067236438150),(259,108203214755538948604633097),(261,106390084249006641502658592),(263,314474553190390535588659044372),(264,572019281593294880),(265,3726656681889508130857),(269,102762974766780527046967316),(278,4685981957011764920358),(281,2292182188181463838263381710028846),(284,59156568563266547544185103954687098884),(286,102763306875729497698246724),(287,102266259734690),(290,1753254225954763819422961832527388271059811970501207703556),(292,107598678058756990325727277),(293,307042983687519092713074475045),(294,31058303747765227746775518968219488925451905187844),(295,972870438781894801),(297,1130525566757953671),(304,1067474069577007261),(306,13577312602188096593959),(308,1153060054414360688),(309,14093884489945752133694),(310,13208400238713250504751),(311,14496825479),(313,12987016787982040137816),(324,16108085391),(331,1843241),(334,16980386007),(342,2292187139941215097370564656316460),(346,1032478869355459468289500438581),(347,126035017979635242799374362),(354,837769598330101906),(385,287233524912174886024647409672),(386,126035017979635242799349786),(389,1720444885033213983),(392,13208945181965146669126),(393,16175112405),(394,75564874335441879613825181),(403,14020088513050675290157),(408,279807093712985204193801535505),(411,1139514621251829917),(422,14905446627756328017964),(432,1148522920622260386),(434,860288145685758111),(438,945856537733341331),(439,881448370657337264749968433157),(440,139650796011678),(442,17114603736),(444,13245334270803195002981),(445,4686035998007800537158),(450,12986944725439730024479),(452,80273342496835),(454,125358687838308),(456,981901280825409620),(457,887298196832829572),(458,896305396087570564),(459,950348591616016516),(460,124804368744580),(468,1720444884563640379),(469,11953940565911115702276),(473,125358554316997),(474,116561924366468),(475,125358017388676),(476,77078245219249011094184093),(485,122060220833927),(486,314470926191642827008533577776),(487,13826056326),(488,14362927238),(497,118209647952019),(501,15053020595190753755202),(503,923326993851793540),(505,13577312604388730732585),(506,932334193106534532),(508,14647106653327127003140),(509,986377388634980484),(510,309522188201359284755134529580),(511,119860593524899),(514,555401969594952438438998576675246869856304),(515,20605184100368234344513846969725632540),(516,13577312605488242499632),(517,45641119091513756511559712),(520,17114603735),(522,272378244440732308327348453429),(524,1031427681311695017),(525,138554573168781),(526,2097257),(527,13577312604388730724423),(528,12101532538947420938308),(530,1535775857284104214),(531,3791284592382553828425722691992752995136872454),(532,15237582624165078949967),(534,972870438983221383),(535,12654997919800901779526),(543,287233524912156870526424612884),(565,12987079838376353505309),(566,131956429430928),(567,1144037465621446814),(578,124825944730198607066185798),(579,871585958248387411558049439829),(580,981902380739747986),(584,12544200349672429617172),(587,2048751176628746425861783922286597),(588,2352999702199755993894608833871892),(589,1008926177124515936),(596,12617996333166656798742),(599,9408812373322977894598),(606,17114661089),(623,102762974739760578751537172),(626,16980517033),(632,7261914758208867169881298185822245),(633,7261830582517546858164898899492870),(634,106389641527148872540086289),(635,8191178623676855869590),(650,262471398990104467994314973190),(653,2515281263158786803703400460992540),(654,262470492037476332790507159556),(658,1720444885033427038),(660,120960776315027),(661,1612353545368780879),(662,9371770247692936052862),(668,8265136760400524206236),(669,999917878962176135),(671,1135030266232471708),(675,106389051204313617334009887),(689,2555846082366163931527589801771038),(703,9371954918370892693659),(704,1819524075560099884),(705,1612358493171130438),(707,125358822826131),(709,86871083065377),(717,2353026940507877405001654595010628),(724,123709823819986),(730,1868003),(738,99135754568064472118321220),(739,881451091183207301929778053156),(740,5192923331761425261500518847054021),(747,12987070831177568550941),(749,20771398479259925572409333558976823340),(750,14130737436900499054674),(751,13208400242012188328023),(756,1044931881915957381),(775,7748766872050815147557787527594046),(776,13208422764408774393894),(777,945894393560890520941710000166),(778,92919471194245),(787,187473511243814),(788,2393596711475227188891808397049878),(789,13429788191944442740780),(790,8449491584205611565168),(791,309517654545131346151762182204),(794,9335097462319832735908),(798,1080994217999302828),(799,1135039063399170220),(800,633901471333153050184327233708),(809,14462814868921438027822),(813,139654084813006),(814,131957436039342),(815,2353026940507877405001653923905544),(818,999917878962200759),(819,122060220833942),(820,1992383480595245744132),(823,17181843685),(827,1032479775975951629076266516540),(830,77682782100701645718757512),(833,886468435639809351763261579271),(835,19949194611138482535448580),(836,846764701413228637),(837,14020088513050675388461),(844,15369699497),(849,2109588502523850108951231763628063),(851,126035018231867610875183154),(886,140204578349212),(887,1144052860663316666),(899,3579060210201847570461),(903,487343506729513891958556758219345277517865),(906,1720444884026638398),(907,1589840494832894014),(908,945894393560854487196217425982),(909,42706621913894438075605797736637579396),(918,972876486900744244),(925,118761685516435),(926,871577493332679891421682638878),(927,1769950938648330244),(928,1787965337157812228),(929,93394131665628081068408852),(930,31435797966662248050491433),(931,1823994134176776196),(932,1842008532686258180),(933,1032474637598514425730978979908),(934,119687567288493311217205314),(935,126035128795223068785541180),(936,127243722573444371188432916),(937,37783101282031965873807396),(938,314471832406338143370275766292),(939,17114734761),(940,102762273731957281459183645),(942,3252489),(943,3318025),(944,3350793),(945,1144031963700273247),(946,3252501),(947,3350805),(948,14093884482799195054142),(949,9297839136966555172918),(950,1022576255735541137062188507191),(951,7010587001310781128854),(952,77078245444448234050519202),(953,262470492295739758674184388614),(954,106390084249006641569767455),(955,3350811),(956,38388006981251043833643039),(957,3547421),(958,972894630118334624),(959,14093884498194169995326),(960,19608161693956502602497815978887585814),(961,3547423),(962,3252517),(964,3350821),(966,3252519),(968,3350823),(969,38388006990269788900016176),(970,14499618272979467206722),(971,999917878962200782),(972,1711436585663037499),(973,1819512527466643500),(974,1842030525603495980),(975,131955958874196),(976,1376309),(977,7261652348774667755361664387317798),(978,9445818464107210014801),(979,9371954918371362455710),(980,262463237744553761983627837444),(982,1044931882184417413),(983,3449189),(984,1148536116775346326),(985,3252537),(986,14942340130748496445506),(987,125358017388709),(988,118758598508689),(991,119989097627488584571437060),(992,107598678058756989453492260),(993,3547457),(994,140204712763580),(995,11990861078954968186946),(998,37783101282029765507817480),(999,99438428722307900170190916),(1000,119989023840511190087385094),(1001,126035018123768025208995866),(1002,80273342496875),(1003,14610298737421724516418),(1004,756685010740740136),(1005,1026900988382969956),(1006,954843394345042004),(1007,1134987379439861884),(1008,1143994578694602878),(1010,1135011021691650204),(1011,107598678058756990325923876),(1013,2687551531961092356639966590809859652427423894),(1015,972895731307823254),(1017,1950092727538810912),(1019,13208422764408774393926),(1021,1080944183911415920),(1022,963850593599782998),(1023,453140764507493353022911299636),(1024,14020088509751603200059),(1025,1540279456911474710),(1026,819735405523927094),(1031,3514721),(1032,103065206253218178899132484),(1035,1724912746170286112),(1036,7221171720671603667238291109617732),(1037,3481957),(1039,20771479616327491572077834781940203566),(1040,257522056795323183440083599368),(1042,3449191),(1043,3481959),(1045,1328598175166021636),(1046,855784546461139112),(1047,2271899778577775274351287710793772),(1049,7261830582517546858164898899492887),(1050,1008886589873487968),(1053,56497382744171945496208457852261122116),(1054,3481969),(1055,1135012121605980316),(1058,124826092412252981700476978),(1059,810728206269186100),(1060,657604719426961424),(1061,63778179613069624986583190),(1062,124523639461295407566979092),(1063,314466089676631058704939343894),(1065,1657393389933207569),(1066,454911396824776726),(1071,9408663735841026490518),(1072,138548934582325),(1080,118761685434515),(1081,1026920232789541001),(1082,12617996333166656921622),(1085,77380661434355418943291554),(1086,887309742778802308),(1091,13577312602189103489072),(1096,4686036005155767066711),(1097,14020088513050473963580),(1098,17114734821),(1102,972894629648474259),(1108,103367511405016791359152135),(1112,14020097521897922011165),(1113,711649014467035166),(1114,2393581854380998068496594586877974),(1117,77380587633858430155210914),(1118,83021986971678),(1124,1032477055450153652790103785549),(1128,4612194980717128228900),(1129,2393564522011669832017055712854047),(1130,500916249433740747871160036878566971506754),(1132,4685981949314579349526),(1134,124825649627329423986966550),(1135,12282257460),(1136,1148538315999994054),(1137,9298244506566039773340),(1138,940942028867007175288410374204),(1140,37782510954693660795961382),(1142,500916748117353100495016462751283735527490),(1144,4685981954812272066622),(1146,534855084039823469914153320502),(1147,100617260703879),(1149,9445872513899875238061),(1150,123314344747336099095494722),(1152,4650168178185767948605416452004964240816775205),(1154,1031421083033845924),(1157,196823789379671),(1158,128106796458149),(1159,77380587633869427754893516),(1164,2535588436701454094533093818335264),(1165,111230030337156604477898832),(1171,1080968925809049744),(1177,13577312604388730732561),(1181,999919528296767638),(1182,1026919682966593668),(1188,17614096576441723279861470218716069894),(1193,12148048019),(1195,125906229469331),(1197,9408663734191759048854),(1199,118761551708229),(1200,1013431976379072695),(1201,12101532535099063140420),(1202,77380661434346623051677854),(1204,8052963399303364421297108204830724),(1206,122407650373614628820762655),(1207,14429716639),(1208,1080962875139153972),(1213,9372085499664435429404),(1220,14093884494344268242975),(1226,2535563671855448907461399987404804),(1231,31240913386209442357867075099463960325193229131797),(1236,88517128732700),(1238,12752183459),(1240,846786653429897554816791928851),(1244,1540284405183602770),(1245,12618009843965539008591),(1246,1157548814125170824),(1247,104465887043734),(1248,103366241099909),(1249,14093884498194169839678),(1250,14093884498192558907423),(1251,103367511432038939215175702),(1252,75290873615207434323963664633952793781565171846898769933376307252),(1253,7708157486397560813708492415868996),(1254,1720444882952806462),(1255,3416421),(1256,2353039321721917269672125079879748),(1257,3383639),(1258,2810185),(1259,28413003779751312214900744),(1260,1657386792662138897),(1261,3416445),(1262,3121505),(1263,824258248484053142),(1264,2535603292888878138225496202870816),(1265,128452648465125391567962180),(1266,1153061708313116883),(1267,66498963579883554308505740),(1268,9445872506202152960213),(1269,1153061709319864540),(1270,12544308438262644121620),(1271,1148536666665402527),(1272,3383679),(1273,3137917),(1274,314474553190408551085338230815),(1275,11806488197315359408159),(1276,999919528296767623),(1277,12617964806318856790047),(1278,3121521),(1279,2535603292889062664220725840937040),(1280,140204713017564),(1281,8707854093673433104436),(1282,13208400242012188352582),(1283,981897982156111924),(1284,3121473),(1285,12950091770787864870978),(1286,1153061709319733436),(1287,2892119),(1288,2576168112700718175857000131002400),(1289,314473646385385897519372435488),(1290,103669669072943054303297556),(1291,132506722246872),(1292,2941271),(1293,1148518521434792086),(1294,17114734808),(1295,851279847053607069),(1296,1148518522240098454),(1297,3416405),(1298,2892117),(1299,103668968123693699798007840),(1300,2393564522011669832017055712854048),(1301,240188780625111996147993804832),(1302,15827743316089871400992),(1303,14130642861308592652320),(1304,3449173),(1305,118758464290951),(1306,1153061709319864508),(1307,76171182117838041390874820),(1308,1720444884831944759),(1309,12987079847173117673559),(1310,3121511),(1311,1139514621721690274),(1312,7010478906672380297358),(1313,9261116804849248575650),(1314,87421711728776),(1315,999917878961823879),(1316,981897979001675909),(1317,14130714927699797540944),(1318,3023207),(1319,959375034069352613),(1320,1153060608666992819),(1321,13171484234767120597040),(1322,15200554017583478210592),(1323,262470492037476332793191841836),(1324,12617949331),(1325,104465886945415),(1326,15348127969073642995744),(1327,104465886789779),(1328,972895731106570390),(1329,2576175533993503016825790451154975),(1330,1139529467276443805),(1331,12617965749),(1332,99135754527527676150095889),(1333,2924885),(1334,19275915559573569796066474858350149652),(1335,29319661241973535297241117),(1336,13208400242012188352599),(1338,3514709),(1339,17114833128),(1340,88521222914078),(1341,127554691555464),(1342,8302007728899599098006),(1343,3383655),(1344,2941285),(1345,14093884494344268505150),(1346,116010759012502),(1347,972895729294246024),(1348,76473118411324070242320516),(1349,954846142989500446),(1350,10939973686),(1351,139100503318685),(1352,3991994021096120010059119876585417107373727748),(1353,1143997327339405366),(1354,3121509),(1355,1026940575633997924),(1356,963849490866249769),(1357,14496825353),(1358,118761685704840),(1359,1135023662652203097),(1360,954862083559333940),(1361,71335183664443397564563540),(1362,1715941285405900855),(1363,954863183070961718),(1364,118761685516447),(1365,116560447045685),(1366,1157557609613475924),(1367,116559507521589),(1368,77380661294708645384437919),(1369,1900633),(1370,196819360079910),(1371,1144014922814079126),(1372,3449175),(1373,3137879),(1374,115759001083088888255889478),(1375,3449161),(1376,257520848090868998546137546760),(1377,257520848017082022251433558024),(1378,257520848090868998546271764488),(1379,1153061709319880926),(1380,10846928735012546469897),(1381,1044935730206638215),(1382,77380661434328480908484770),(1383,8744801622820511883400),(1384,76171182140357687318487176),(1386,1148557005482795170),(1387,279805884528888652334325039112),(1388,15827743316089602965536),(1389,1148548761762906291),(1390,15385147574505182036028),(1391,2535603292888472296343975930331168),(1392,2535603292888472287334577115463712),(1393,140200014921887),(1394,63145550647122476797166260155119534116),(1395,12282405028),(1396,1026919676791791668),(1397,103367843486943064869191750),(1398,2793801),(1399,2353017032151269475628587241996308),(1400,12148162621),(1401,1144032512986611838),(1402,2576168112700238546999185020272672),(1403,1144039658134085701),(1404,314474552489432276835339001887),(1405,3121495),(1406,3514711),(1407,339227006414595912729878986769),(1408,2535588435190149223542019976560672),(1409,103366625961301253502320695),(1410,8855464076159572877366),(1411,12987016787981905887264),(1412,14430150749),(1413,1148555905367113890),(1414,132506252411049),(1415,3514697),(1416,106389641527148872540094481),(1417,9297875168512487489660),(1418,3121493),(1419,38552257109160264874569080884609851412),(1420,7708157486397560741648699153154068),(1421,1026920776303419446),(1422,103366375415972),(1423,810727104274112564),(1424,76170296349824841080143996),(1425,2393574425531799634093971609985046),(1427,14295908548),(1428,99136086609457797749088264),(1429,15348159492071474380868),(1430,1031427681043259565),(1431,257520848017082022251299340296),(1432,17114833112),(1433,2535603292888287801877792377241620),(1434,107598936367221066481573956),(1435,131956697014313),(1436,1085493417432424617),(1437,3023201),(1438,2292179711696774792755625400336416),(1439,257520848017082022251433852960),(1440,34155881083315910609518624),(1441,12147204133),(1442,8458230324885248585012813404741700),(1443,99136086627472197265522758),(1444,1157550457016516708),(1445,141304357945456),(1446,141295700902000),(1447,2352999700990719471290939779293204),(1448,2924873),(1449,12148162733),(1450,16980517096),(1451,3481929),(1452,99517749076101),(1453,2353017032151269475623089549246472),(1454,9335097462319832473764),(1455,56496895906931820138517070394107248660),(1456,1026921332502495364),(1457,841834289141892124979080306756),(1458,1153061709319880894),(1459,12618144956902162473030),(1460,6715317457704702353462),(1461,38388006855147505152417814),(1462,15571017941),(1463,524949447293595765234907906064),(1464,1157563658807279743),(1465,14020088513050675347509),(1466,1711436586065690677),(1467,972895731106103391),(1468,12654975394655268175904),(1469,240188780625143531241661005846),(1470,227055929843750),(1471,7748434239113395355795),(1472,855784545857036423),(1473,104465887043719),(1474,139650191917182),(1475,117659959361622),(1476,138549740404789),(1477,117659019165749),(1478,1900759),(1479,936835043887792261),(1480,1900757),(1481,6957124016109687217982421898657845),(1482,963858841480118288),(1483,17614157418716658088526419101206233092),(1484,139650191573045),(1485,138550679928885),(1486,972864940753952904),(1487,12101681162682926497862),(1488,13134590744420476936269),(1489,1135007172124975158),(1490,8191327264456335212694),(1491,114852565098911132782731356),(1492,824253300950188191),(1493,118761551593565),(1494,948300457841202021045948170271),(1495,15348200029416728494112),(1496,53199193175658590463164552),(1497,11806425148020893155345),(1498,131953610063925),(1499,127555429105716),(1500,100616455241875),(1501,100067638149161),(1502,129359674934286682879205468),(1503,6678423985497584156700),(1505,14093884498192760496183),(1506,17181769941),(1507,1900769),(1508,120960776314949),(1509,92919404060817),(1510,534854476883373740126638669841),(1511,2535588435189964738085235238404156),(1512,10773132750418941878293),(1513,1044961022799282285),(1514,118761685950660),(1515,2924887),(1516,104465887019167),(1517,4612235505416387600413),(1518,113260906135695),(1519,13208400242012188205126),(1520,13023824702788266934294),(1521,102763306875727298473205780),(1522,17181712599),(1523,62870636662092569238446216),(1524,1720444884832100446),(1525,102763306749625409193877524),(1526,2150128559605231334346751075393563),(1527,3137893),(1528,92919471267975),(1529,1157548814259388566),(1530,3137895),(1531,17181712597),(1532,139650795937950),(1533,1008893737839919200),(1534,13171538285660035973180),(1535,37783433377473435774976036),(1536,1013430327178879174),(1537,2393611563733162676467502080507924),(1538,12138489082438096568358),(1539,77380661380303427791585442),(1540,102762421305909871135719444),(1542,314474552157359355011298205716),(1543,8892344050210917433480),(1544,272378243961112456061486678038),(1545,2941269),(1546,109413689344135),(1547,9334867741350809747486),(1548,38387490355314592152240172),(1549,15385039471619571621970),(1550,292185284811043975693599277064),(1551,7969961829223414251688),(1552,34155733495852522252460114),(1553,125906363785385),(1554,9408663730893022838943),(1555,118759538180231),(1556,140200014946463),(1557,4280059004100794302484),(1558,972877037261029509),(1559,3726665689638652657686),(1560,14020097521899197399100),(1561,104466155495590),(1562,13171484235866900856880),(1563,12581210940207125807142),(1564,841868142127126952721036771348),(1565,14429905059),(1566,855784546461163688),(1567,100617462030469),(1568,9372081014208897974367),(1569,100617259638807),(1570,38388006855147505353941023),(1571,17181843625),(1572,1080980467325198420),(1573,131955757547591),(1574,98966516506685),(1575,38387564133289733841362952),(1576,2535603292889062655211326757535792),(1577,124807187701924),(1578,15235195044),(1579,4686035992510107934751),(1580,12101532535099063042056),(1581,257518127749493417104319496214),(1582,8855256897381701705751),(1583,1720444884831887391),(1584,1144019321397559454),(1585,1153061707239055519),(1586,100617462079638),(1587,2535603292888472296343975930101789),(1588,13208400242012188352550),(1589,1144014922814046358),(1590,963870386419851397),(1591,100616455241791),(1592,100615380787239),(1593,314466089676631061457074176029),(1594,9482639886412911132808),(1595,309520072839564497920473923620),(1596,7010555477762455486575),(1597,309521886338924840862032855069),(1598,1049447026616762533),(1599,1482915),(1600,738667313830600773),(1601,102763306749625409194074141),(1602,12618104422856315822162),(1603,972894631594369157),(1604,8560320698772593418404),(1605,2097377),(1606,38388006850629059836379167),(1607,487305287266746059243349059646680442880030),(1608,9297978755151536250903),(1609,9408699767386824523935),(1610,1135032458745126981),(1611,7896021713497137275014),(1612,125355601207437),(1613,14430150852),(1614,1720444884832100414),(1615,981897982155816976),(1616,7859263343234412232836),(1617,118757927297159),(1618,140204713033950),(1619,824257697989820468),(1620,7047444454062500708488),(1621,17181745321),(1622,9445881522744773222562),(1623,262468981064678267941168398340),(1625,17181630677),(1626,1153061709319749822),(1627,12617998517),(1628,14093884494344469831742),(1629,7231862353554427674757),(1630,309520676712115436784521445398),(1631,1153061709117513823),(1632,1657386792460812336),(1633,215421516141055859897210675204),(1634,2576175540340474259280834415018016),(1635,314472436869243447634991497248),(1636,102762974748767778006278212),(1637,9445881521099331322062),(1638,13577312602189506150445),(1639,1144052859925168341),(1640,999917878961578119),(1641,62870636594536924620849285),(1642,32519705027659348935003224510071125509804759826468),(1643,13134604255219358924836),(1644,1076455979057537158),(1645,12986944728738331992096),(1646,9445881522747390419103),(1647,13134644792564009181252),(1648,13577312605488242360361),(1649,14020097521898996146236),(1650,940910600596194861120471334972),(1651,139104396050648),(1652,14020088509750529458235),(1653,309054892208587513470924364779992073607717573655773228),(1655,13134604256868827963428),(1656,1711436585662906427),(1657,13208400238713250177031),(1658,103367511405016791359348743),(1659,13134604257418583777348),(1660,1044935730676441223),(1661,88521356574736),(1662,1720444884563615838),(1663,88512699531280),(1664,13208400238713451503623),(1665,59155838735760513194089333094957686852),(1667,108312969494662),(1668,124826092412252981901803570),(1669,2292184663456931934276724996833312),(1670,972895727079120967),(1671,13134604256868827963460),(1672,14093884494345342009403),(1673,14020088509751603462197),(1674,981902380337037398),(1675,1085469776657326242),(1676,14161453220),(1677,4868370107317572902643869789896850),(1678,115154464449364470646194244),(1679,626466877633898932049064222870),(1680,15348222551263558549542),(1681,7261830582517546871675697781604358),(1682,1026920232789540996),(1683,1026939476592181380),(1684,25691666153878105062809606),(1685,2576175539736011349473519827648544),(1686,2941239),(1687,122408425186410819356295234),(1688,119688342092277903713206338),(1689,14093884496544365264951),(1690,14765711573),(1691,15385107033861393260612),(1692,981897982155915292),(1693,140204713017532),(1694,1080987069898653895),(1695,77380661375778386613624982),(1696,815244450481340432),(1697,12617949347),(1698,16845807780),(1699,9297978721614351212598),(1700,8458212976799737115084156371116100),(1701,8458074323888559693652228924153924),(1702,14295416968),(1703,13208337185018053320745),(1704,9371648620262064889941),(1706,2352999702804366491168061698342932),(1707,8191345248616664244371),(1708,9445881522748598763726),(1709,5192923331759285186911614091829302),(1711,17114734824),(1712,15790975940827720417333),(1713,792729753027379335),(1714,1144052859925168344),(1715,140203907678424),(1716,1720444884228005950),(1717,13134644787616005505101),(1718,130307430326404),(1719,7261974183562103962291632886898720),(1720,13208400238713250652239),(1721,12101960385859823468612),(1722,118760477474949),(1724,45339736182328940078284821),(1725,111225861386506744799559727),(1726,2535563671855448907461402336337926),(1727,2097367),(1728,12986944728738331623441),(1729,314474553190503138225203937360),(1730,250093207855174735694574297170),(1731,115759148765143262890180658),(1732,3791296844209622495495210641335163622158409734),(1733,16980386008),(1734,14130768977492731273276),(1735,572025878663061589),(1736,1612380483739279464),(1737,1720444884227989535),(1738,100617462005910),(1739,2072801),(1740,118761685704864),(1741,16980517093),(1742,1044961020786016365),(1743,15100780694),(1744,1715941285406056510),(1745,76775201828327951658418198),(1746,100617461973151),(1747,1720497661725851703),(1748,999917878962176183),(1749,314470019017617729175188652064),(1750,2089185),(1751,13614228611633798234150),(1753,29319919509905216215711766),(1754,100617260753055),(1755,3726638667490797076502),(1757,14130777986341454708796),(1758,2535588431865492539137347690135584),(1759,309514329740854972839673200669),(1761,309519165813126866775161995317),(1762,564555062823034878890791452694),(1763,1589824001084678226),(1765,118757994406021),(1766,2393564522011669832017055712542742),(1767,292183169190877665041144496160),(1769,972895730301067430),(1770,123707138736180),(1771,29319919509905216350322720),(1772,16175112408),(1773,16980517080),(1774,29319919509905216349929489),(1775,14496628759),(1777,1720444884227964990),(1778,1720444884227964959),(1779,68008829672394720969678900),(1780,33249297417081580606341142),(1781,140203102314665),(1782,12544240884268300673106),(1783,125906699329705),(1784,623994323909329218578687262853),(1786,38387896287284599928373328),(1787,2576153250166027710283027342082068),(1788,13023910283276955811888),(1791,3726638666391285432340),(1792,13245334269154263154750),(1793,19275996696640531701773557191911440404),(1794,1031424932129906845),(1796,12544240887017348177940),(1797,13134604260167631282212),(1798,309520676712101926535528972310),(1799,1135037410910355612),(1801,118758598508677),(1802,8191327264458147479686),(1803,125906363785349),(1806,108314513285254),(1807,8117526774614171492486),(1808,13171538280711226884156),(1809,2097365),(1810,123709554925718),(1812,13826056359),(1815,8458066897759923964227587458506773),(1816,92919404085393),(1817,7969961818228297883798),(1819,140204712902846),(1820,123709555138719),(1821,972895729294057607),(1822,9371954918370355814558)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753261 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x245e1b0843f1349 0x11cc3ff4a739706 0x7dc52180c495a7 0x290e39b8c46818b) (w 0x19143bf8bf50bcd 0x11cc48b82f0964b 0x71415d8b531846 0xb5c61180c515ce)) (q (w 0x29cc57381db0576 0x308c5738b53038a 0x28c15d847311be 0x28fc41f40c58286) (w 0x319417a81bf05ae 0xaec56980c5137e 0x18642d9865e818b 0x180c49a8ae90782))) (q (q (w 0x5d44e4414380b6 0xcfc5fc8937122f 0x1c3417582ef11ae 0x664229884e9393) (w 0x22dc49a8de7125a 0x27241a1836509ca 0xc1c06e88d708e6 0x87c0a1892e9393)) (q (w 0x94449b8905043a 0xd840a1c33f04ae 0x235c17789c91272 0xd5447842ef818a) (w 0x3dc6f388b7125a 0x18040ef8b5e9393 0x37a446e892f0fc6 0x24d2539c4730782)))) (q (q (q (w 0xd0c4e4c4e51392 0x2b4e16080c508e6 0x180c49789711bd1 0x95c128821f120a) (w 0x37423982f115a6 0x37da569c2ef018a 0x694496854b0a12 0x24dc0d2cb6b116e)) (q (w 0x2b4c0fb82ed066e 0x31446b80a308e6 0x37a44974ad381ba 0x1b4c43d86010c86) (w 0x50c46b83430e52 0x50e23982f10582 0x12545afcdeb15d1 0x14245c1ca23125a))) (q (q (w 0x1b2443a8c030fe2 0x50c0fb8337126e 0xbbc56981351272 0x31446b80a308e6) (w 0xa240c3414381ba 0x2b4e3008dc485df 0x11cc5b58917116d 0xbae17580dd11ae)) (q (w 0x2bf443489710e29 0x1394362855d138e 0x2140ae4917926e 0x5ec0ba8847010b) (w 0x22dc083810106ca 0x235c1a382eb122e 0x4060a180dd018a 0xdec4b88a431259))))) (q (q (q (q (w 0x41c42383c114e6 0x3742398b6b116e 0x24da083c2c30d62 0x40417881071392) (w 0x40606280a308e6 0x24dc083c7291419 0x12545af892d0a12 0x300c3f884f91446)) (q (w 0x24e423986c910ea 0x28c0808135826a 0x4060a180dd018a 0x69606e84730349) (w 0x2bf441388690c25 0x24b42a588750fea 0x1b4c2728735126a 0x2b4c36481a5126e))) (q (q (w 0xbb409a847301ba 0x314051810103da 0x6ea080c14301ba 0x367c49641358342) (w 0x31408083c106f6 0x69623988f08287 0x24d40d28d971259 0xc2a0d2c34709ca)) (q (w 0x50c49b41bb975a 0x40417b80c5034a 0x24dc31b8c388287 0x13e42848a231406) (w 0x26e40cc8a290fe2 0xf046d6892d0a9a 0x22dc49c84730d92 0x24e40d2c0311436)))) (q (q (q (w 0x31446b80a30286 0x189c61c41438202 0x2f1c49642eb925e 0xf04175837b0c02) (w 0xbb606281ed0146 0x2bf439a8b671259 0x179c30088290da6 0x1b240f683c105d6)) (q (w 0xbb449b84e512e2 0xbb606281430146 0x179434d85b1162d 0x142424987e314fe) (w 0x1b4c4968729126e 0xbac3008deb03b2 0xbae36484730782 0x7b417689390062))) (q (q (w 0x235c05181010286 0x304c2c14101818a 0xf044978c390287 0x290c36989350c02) (w 0x83c49689370e6a 0x692176c47303d2 0x1fc20d2c93911ae 0x30ac401850b1706)) (q (w 0x7b4175487588e6 0x21d406e8031034a 0x225c176893911ae 0x28e05180c50202) (w 0x28a062ca23175d 0x209c2ef40a38986 0x268440186450fea 0x6963008bc68203)))))) (q (q (q (q (q (w 0x3742398a430202 0x142c0ce8dcc8203 0x11cc45289910a96 0x40461186bd0d1a) (w 0x1a3435e869101ba 0x26cc68f88ca8203 0x290c24342eb9342 0x3274175860316aa)) (q (w 0x209c407886718be 0x6fc1e085e51052 0x26fc17a834703da 0xaec34887ff0202) (w 0x1a3434786b90d7a 0x32b44d2410188e6 0x308c4d18b4911e6 0x130c35e86b90202))) (q (q (w 0xbae0ec8b5c8203 0x24e42a585dd17d1 0x12fc39a8729125a 0x180449a86d70da6) (w 0x40449b892f09ca 0x1a3434786b90d7a 0x224a051c4730146 0x14c618410193fa)) (q (w 0x2152176c3290a2e 0xee2243c0dd038a 0x6ca1dcc23f1616 0xa8411341b3833e) (w 0x15340cc8dcc8bbb 0x2c0a3ffc0e50d1b 0x109424a4875991e 0x11cc2128dec922f)))) (q (q (q (w 0x3160628dec884b 0x272619e81ab0111 0x200c57e88690efd 0x2142506c47306a2) (w 0x80410e41fd83fa 0x2b4e67a842694e7 0x1fda585c33d05b5 0x2d7411f47f78c8a)) (q (w 0x9dc51f841918a6 0x1dca20cc223044e 0x337451f4b1781c2 0x3bc4024b5d85b6) (w 0x6a46cf8bf116bf 0x14e02986fa9707 0x136c0d48e131705 0xb641378c969707))) (q (q (w 0x136c5c181ad1b3e 0x2eb617688989707 0x253c23984a51706 0x86436b4baf9b5a) (w 0x2f0626d81ad0246 0x253c4a68baf175a 0x1fea5d6cdad08e6 0x327c30183a10f9a)) (q (w 0xfbc36b87df07f6 0xafc02d807507ea 0x31fc16c812304de 0x1f3626d81ad1c26) (w 0x9bc15f80730035 0x16244d482d90246 0x136c2398c4505da 0x300e30186d6975f))))) (q (q (q (q (w 0x36b426d8ba7136a 0x302e6f68a7510b6 0x302c3f4869b13c5 0x26d428b86191bda) (w 0x11cc1d08baf115e 0x278e26d8b0d1b5a 0x125467a826b0a29 0x288c57e88671bda)) (q (w 0x160c4118829104e 0x9ae1a883c10c8a 0x32544db88ad1366 0x16dc23987cd13c6) (w 0x136c58686cd1b5a 0x9bc077801a8a2b 0xbb44d4888f023a 0x11cc62284db0b12))) (q (q (w 0x26d428b87528f9b 0x136c58687cd115e 0x6a45f88b208f9b 0x31041ae8b2293c7) (w 0x22b44f188cd1922 0x76c5e087cd136e 0x2eb43668515038a 0x1ac25284db1b5a)) (q (w 0x18942ed45158146 0x18bc13186df0dc2 0xb6c18b8a1f00a6 0x1f3623982ec8bb7) (w 0x2c144f1cb35174d 0x335a582c5b71296 0x236c03585db038a 0x206c6a487cb0b8a)))) (q (q (q (w 0x14242398ded0fd2 0x1d5c4a74b218146 0x2c1459088990f9a 0x1fa453a881b10b6) (w 0x2c6c4a185091bda 0x16dc0518473129a 0x180c2ee47cd8a2a 0x265c0fe88928bbb)) (q (w 0x1cc08c80dd0bba 0x29e44618bf1106a 0xc5c23980530a12 0xafc63f82db143e) (w 0x7f662286dd05b2 0x13e40c285411839 0x46418b805b00a6 0x2fc441a80ef14b2))) (q (q (w 0x76c2398a791186 0x14240964b058742 0x1b743668b05025b 0x1f3428a81fd188a) (w 0x27ec43a41fd98fe 0x20544e98a7f108a 0x144c2d983c10b7e 0x1d5c4cb86190c5e)) (q (w 0xe8436684731336 0x176c3e585c490eb 0xe8443a85090cee 0x31fc16d831708e6) (w 0x28c03582d90566 0x2c161598d088bb7 0x265c5ff831705ae 0x1bd443a4b218eae))))))) (q (q (q (q (q (q (w 0x171c40a8b210d3e 0x266c3ab89970ea6 0x1bd61d086cd08e6 0x37b43f4881b19ad) (w 0x11cc1d086f50a12 0x1ac0fe85db038a 0x7f63e685150146 0x11cc09682ed1145)) (q (w 0x206c42d89e285db 0x37b430c87e914ea 0x228c3ab8517132e 0x1f822edc3a11336) (w 0x1d5c68b822700da 0x2c1416a46f58c06 0x37b43f18053062e 0x7440108c5890eb))) (q (q (w 0x170c1f586250f12 0x1a6c36f85bf1ad6 0x28c035820310ea 0x11cc6f687e91036) (w 0x14246a487cb0b8a 0xca445741d18742 0xca445548758eae 0x170c34d805310ea)) (q (w 0x206c0e881c50ea6 0x176c2848ded0fd2 0x7f417684730742 0x7463e686cd0a2a) (w 0x7f6039806d0fbd 0x7f42ee88f11365 0xb6450f82bf06a2 0xbb64cc890305b6)))) (q (q (q (w 0x10fc60e801f1985 0x714366847310aa 0x1ac239854b05da 0x51c4cc85b7192a) (w 0x200c0128cc285db 0x273c4e984950b86 0xf843e587c91446 0x176e23985b30782)) (q (w 0x26dc3ab89b308a6 0x3254035814705da 0x312176c9990b6e 0x1d5c4d980c5833a) (w 0x288c404846b136e 0xbb4456850b1bda 0x14543e681d11332 0x2f3a0e8c0a308e6))) (q (q (w 0x174c284839b0c2e 0x315418b89430baa 0x18040ee8def1706 0xbb623984a5128a) (w 0xb6415f8a0d0ff5 0x3bc46245158d9a 0x77428a47538fb6 0x145606e8c450ea6)) (q (w 0x14544d289570fc1 0x367c586826f1c26 0x145626d8dad035a 0x20d4039867d0da5) (w 0x7744ab8bf118aa 0x264453c88c30c02 0x18fa3e6cc45025a 0x18fe2ea85d3082e))))) (q (q (q (q (w 0x26444cd8601112a 0x1bd403985dc90eb 0x278e33b8b2a8deb 0x22142a0819f1451) (w 0x9f413c829f0e4e 0x1c84367822684fb 0x55c141827f0246 0x1f6c0398035043a)) (q (w 0x278c1cd827d1ac6 0x26944d084530782 0x1424356831708e6 0xccc16c82bf0dea) (w 0x9f663f82db143e 0x1bd413e86010c7d 0xccc19c82bf10ea 0xb6c62a82d9143e))) (q (q (w 0x67c561427d98fe 0x1bd602d8d410c7f 0x21d606e868d0ea5 0x684514854d1189) (w 0x2fc44624a0d831a 0x37443a868d160b 0x21d437a811890eb 0x268422983c1141a)) (q (w 0x26944c885090eae 0x11cc13e81dd03b6 0xbb436685150f9a 0x383a13ec1d10146) (w 0x315416c85d3057a 0xbb60ee86011bde 0x27c43bf4515928a 0x1b7437d835110a2)))) (q (q (q (w 0x36b458689a51342 0x2b4c5f546f589b6 0x150c2a48a2313a6 0x16645148809100e) (w 0x1f3628b86cd08e6 0x2fac37d86df084d 0xef41e18a2313b6 0x6742cc87cd1012)) (q (w 0x26943ab89a108a6 0x145c37a8991025a 0xb6c1768317114a 0x268237ac6cd08e6) (w 0x20243ab819d160e 0x2fac0968a23134a 0x11cc45289910a2e 0x145403586f490eb))) (q (q (w 0x1bd605181d104fa 0x23145f887530239 0x311446281a915a7 0x2c1e26d8dad134a) (w 0x109c2a186df18cd 0x20241de83c31446 0x268422985990f9a 0x4b44d28757033a)) (q (w 0x145c58388751322 0x1bd40ee81db114a 0x1ac239827d0a2a 0xb6a13ec1d10146) (w 0x9dc1768427943e 0x255c0fe82270446 0x240c4d1860103ba 0x7460e8827d05db)))))) (q (q (q (q (q (w 0x74435c86bd05d9 0x252c0ce821083a3 0x9aa13ec8991286 0x11cc45189970742) (w 0x312135c6c50d7a 0x160c12540c58a16 0x33242e185bf0b8a 0x273c4648b57104e)) (q (w 0x26e43f887f51446 0x11cc1d085b30782 0x9f4135854b0d7a 0x3144a5426b80d6) (w 0x205213ec8991286 0x332c2df8541090a 0x243c38283ed0c2e 0x15045ae42ed8e52))) (q (q (w 0x3944e988c31606 0x13e46f684250fc6 0x16cc1e0872905da 0x1af4239899b0742) (w 0x1b3416c86ad18fe 0x142c17688ae890b 0xbb635e847309f2 0x150c331844b0495)) (q (w 0x29c41f085c30b7e 0x2d5c40d8b031376 0x1f8c3f489d314fe 0x16cc1e082ed1bda) (w 0x1af437884730742 0x2d744b242ed8d9a 0x145616d833518fe 0x9ac13e82ed0909)))) (q (q (q (w 0x1ac239860304d7 0x365c3568b0b0de2 0x2d54135427d85b2 0xb643568d9704fa) (w 0x2c2c378806b08e6 0xf040a1849484d7 0x1af42398b1b1296 0xf842a18b168287)) (q (w 0xf044dc89bb1006 0x9f623986cd19ea 0x201c40589d3157e 0x142c0ce84530b32) (w 0x365c27289911342 0x210a176cb0b114a 0xbb44a244858f86 0x2d1a135c06b04d6))) (q (q (w 0x16cc1e085c316a2 0x250c4a584530d7a 0xbb62728d971636 0x1af440c8a6b1075) (w 0x108400f8b968deb 0x29d458183e51bda 0x205440e89d3161e 0x21542e180e101ce)) (q (w 0x11cc2d983c1087e 0x1ac210c3a10d7a 0x34ea3e6c1c50146 0x64a3e2c7c50c7a) (w 0x1f3417641938d9a 0x28c0e8826b038a 0x11ac5128dec85db 0x1f3623988ab0a16))))) (q (q (q (q (w 0x273c67588391999 0x289451d4819902a 0x634582483b9bda 0x1f6c478821106ba) (w 0xb5c3e282bf134a 0x26440ed81d5067a 0x21d627289a11b2e 0x26ee51d8a0f15d5)) (q (w 0x28fc2a0836b1c6d 0x26940ce87c51452 0x23141e089a11376 0x1b34239850b0326) (w 0x21d4452419389ca 0x11cc6cb89910326 0x27620c9c1d5037a 0x64c4a24875906e))) (q (q (w 0x744051826b05da 0x315438085d28327 0x29ec20c426b85b6 0x18d41da42ed83ba) (w 0x1b41cc8a888833 0x7744ab82ed00e6 0x74424581930c02 0x1af470141938986)) (q (w 0xbb650c8a7083a3 0x18d622986190b35 0x1c064cb85090849 0x29c41f086430f49) (w 0x2aec64e47a58782 0xcf437a49bb9006 0x28663018ce68deb 0x1b9415c8d871a21)))) (q (q (q (w 0xaf40ea823e944b 0x287c51dc2d705b6 0x19240f885e094d7 0x207e30f881e8bc3) (w 0x115c09181af10ed 0x197c2cd805b14f7 0x2ba449783c10b66 0x3bc4234a8989b6)) (q (w 0x24d430c8a889577 0x1ae449684db161a 0x114c13e4a89925e 0x802582c603126a) (w 0x88c1138b0784ee 0x242e4858222962f 0x16c03a8b1f0605 0x10840e2890a9643))) (q (q (w 0x1fa45ab8b0514fe 0x11cc6f687e313a6 0x2c84051806b1246 0x2a240c986b90a12) (w 0x64c49b8193125e 0x6a406e811c8843 0x31141a888b71376 0x2c3449c89350dba)) (q (w 0x242e23984db1b5a 0x1fa44e98b5704f9 0x1ae4239848f0fc6 0x19a13ec4530a12) (w 0x6740cf80db0002 0x1d743b283e70b32 0x274c3a68b57100e 0x200c65e8c2b0fea)))))))) (q (q (q (q (q (q (q (w 0x628486b908e6 0x39c3a0874d02e1 0x1b341e0800101c2 0x9f41ce83a30a12) (w 0x24e444a893508a6 0x80c485892d025a 0x24dc051892300d6 0x123a000c1930842)) (q (w 0x1a6c5de40db9022 0x1ae424780db14ea 0x365c000412d8c32 0x139409f893482e3) (w 0x1b344e38afd10d2 0x152c00080a31246 0x4fe0c98171125a 0x2b0413ec19f10ed))) (q (q (w 0x3352210c01f1c62 0x8a40e687418d36 0x27c46758a390456 0x1d242108c390fc6) (w 0x37457486bd11fa 0x39445b80e701c2 0x114c27d8819027e 0x24b428383510a96)) (q (w 0x24bc49186cd02e2 0x11cc051806b0326 0x10a43e485c4827f 0x73409f883a839b) (w 0x423984e5126a 0x2ba44978171125a 0x142c60d413f8326 0x114c5a385db0f96)))) (q (q (q (w 0x24e43ab89350782 0x1ac2398ae9027e 0x5c449680a31246 0x4fe0c9892f0d7a) (w 0x2d9a0e6cd9b1269 0x177a114c9390782 0x21a45f4869b12e2 0x8a43fa8afd104e)) (q (w 0x248c36689390a96 0x180453b81cd0cc2 0x24b400080a3027e 0x123a000c19302e2) (w 0x2051c6bd1a06 0x216c37b40018986 0x123c06d8a750d36 0x4fe35e8623074e))) (q (q (w 0x1c9a0b8c55b1329 0xed451b41938cb2 0x311c64589968453 0x265c6d689b48457) (w 0x36e1d080da8843 0x2402092c12502d5 0x200c42a87f11446 0xe8426186c108e6)) (q (w 0xb242e1416b8b66 0x288c4e786a7092a 0xc21f42c98d82 0x7b411183eb038a) (w 0x2ad4679805b1ae2 0x1f2c41183e507c2 0x16cc0b583c10592 0x130c00086c108e6))))) (q (q (q (q (w 0x10a628985010742 0x12b420f83c30499 0x273c4e98a751072 0x34406c8815103a) (w 0x5ac34d81d10b7e 0x11cc1d0862f0a26 0x3582126c6190d82 0x1b04641851714ea)) (q (w 0x367c06e8b6a8787 0x35c71c88ab1196 0x86a21fc4db08e6 0x232c62f88631446) (w 0x1b04239843f1c72 0x3bc3fd443f89b6 0x26d421f8bb48bb7 0xc941678bfe887f))) (q (q (w 0x28c423986c10436 0x4192889310ae 0x19661488d7a8437 0x86e000821b087d) (w 0xbe47098a930239 0x18641e188af035a 0x136c10d86dd136a 0x1cdc398800108e6)) (q (w 0x1ebc57b85be8437 0x191420a443f90ae 0x105600089b708e6 0x160a3aec0f51625) (w 0x10544d947658782 0x86e398821b0e6e 0x367c13780f10fb5 0x229426d81ad1c26)))) (q (q (q (w 0x384c569441581ae 0x25242534811835a 0x14045118ab9092a 0x38c43188650a26) (w 0x2dac3bc855d01be 0x257426d881118be 0x83c45286dd0d8a 0x269420a832508e6)) (q (w 0x83e00086c10e62 0x83c408c2f91289 0x130c10d89a30002 0x86e1cd8d9c841f) (w 0x624179828915b5 0xda42b780f70352 0x362401d8c108513 0xf841f284470cc6))) (q (q (w 0x1b045b986fb091a 0x276c51183c1064a 0x200c3fa8b570fe2 0x6440b4456f88e6) (w 0x76464482209033 0x125458a8b728443 0x17542e9839b0c2e 0x1a9c411483b8d82)) (q (w 0x13ce3c684f28d4f 0x83a47ec3650edd 0x3d45af41a5834a 0x3d407787e0841f) (w 0x266c5b588c29203 0x66434a8ade9217 0x2bec4e349498d1a 0x233c362895d9862)))))) (q (q (q (q (q (w 0x242c28487631292 0x250a485c473094a 0x152c4ae499585f2 0x1b045cc895d8a12) (w 0x1b344a749bb864a 0x26544dd8a398d8a 0x1b04397890b01ee 0x26ee06e8001064a)) (q (w 0x404583250499 0x2a264c889970d92 0x1a34462824d1195 0x22c000832508e6) (w 0x15344a44ac18a12 0x252402988c49293 0x2a242848ac10d2a 0xc94360847301ee))) (q (q (w 0x2a264dd80dd0002 0x934560cbb50001 0x204400083250116 0x2512569c00101ba) (w 0x2b4c34a86cd00a6 0x26ec54489950a12 0xc940d286c108e6 0x1b740b549bb8002)) (q (w 0x2692544c9911336 0x2a24284895d084a 0x10a2544c6c1064a 0x266c36e80530116) (w 0xc9436084731322 0x2ad2214c6c90002 0x171452b85df04e2 0x19dc31287cb1046)))) (q (q (q (w 0x18bc34d86df0dc2 0x436080530742 0x11cc284813f0d92 0x215c694875095a7) (w 0xdec01f8c31008a 0x142419286c108e6 0x2b6e0f68c368ea3 0x1d444d2808b15a5)) (q (w 0xb743648a890852 0x10a63018001064a 0x25746188aa50ea1 0xc943608b990a96) (w 0x265451c85090002 0x69400087390852 0x111c53a8d888853 0x16fc2cd8039103a))) (q (q (w 0xe842d983c10cbe 0x22c00086c108e6 0x28e639789970c32 0x265c51c86c90499) (w 0x22c00083251322 0x9343804a398e5e 0x22c00083250002 0x312c419424d8e5e)) (q (w 0x208c2e283eb0f22 0x19dc34d86df0f96 0x12941d08053025a 0x1cbc00086c10406) (w 0x11cc284813f05ba 0x3262a680c8827f 0x4192813f0499 0x1f6a09fca390116))))) (q (q (q (q (w 0x288450d82c303f6 0x17162a688d2849b 0x283430a824d118a 0x114c38388a50782) (w 0x4fc39789a108e6 0x4fe51c85090002 0x28c424783a10719 0x4fc34a86fb10ae)) (q (w 0x11cc2528a390a12 0x4fe00083250d82 0x2126c7cb168d 0x4b4560438d932a) (w 0x1c0628484730742 0x344a198c19f0661 0x1c04408479193b6 0x1cbc09f838d0002))) (q (q (w 0x4fe0d289bb0852 0x2572214ce0118d1 0x1c0619286c10ea2 0x1c54211827514ad) (w 0x141c27d884f02de 0x1e0c43483210632 0xfc346819906aa 0x271c46687f915fa)) (q (w 0x25ac23980dd01ee 0x2e4c4dc42758a96 0x268c2d984730742 0xbb44dc44238a96) (w 0x1d4660a839485db 0x204636080d703d1 0x26da4aec4731b09 0x6944cc80010846)))) (q (q (q (w 0x2de44e34423827e 0x3dc466854d0332 0xe1469449bb81ba 0x203424a84ad19e6) (w 0x2d5c51189d314fe 0xf045a387cb0f92 0x1b0423983a108a6 0x108c5a58a0d8b66)) (q (w 0x6944cc800105ba 0x4fc5cd813f1346 0xbe4000413f8002 0x1b2409f4423929a) (w 0xe8450a89b8827f 0xf045774a1588e6 0x28e623983a108a6 0x242e06e80f71215))) (q (q (w 0x1a6c2d8856f1075 0x1fd40f688270bca 0x77c1e088030446 0x45407d80f1106a) (w 0x180436b800108e6 0x22544cb80dd12b2 0x419286c11216 0x20d241dc1a5027e)) (q (w 0x29e409a81850c2a 0x23bc2a0855d1186 0x21a41858d78830b 0x129c60e8afd00b6) (w 0x11cc27c848d030a 0x13dc3f5490b8782 0x129c24785410736 0x230c53c89d31462))))))) (q (q (q (q (q (q (w 0x30c43bc885110ae 0x1dba27bc8ef08e6 0x1c4c1cd83471672 0x2bf45118869092a) (w 0x242c0c284a70fe2 0xf0445184f709f2 0xc94360847317b6 0x1ce44cd86dd11de)) (q (w 0x18541618834830b 0x13de4618a791442 0x1a6c1f2803b0bc9 0x1fd42b78b57104e) (w 0xf0423988a901c6 0x129c4ea83e08adf 0x1d241f5855b088e 0x144c280848d0ade))) (q (q (w 0x36406883c108e6 0xf842268006891b 0x1d3c2b787cb0fe2 0x155424683c1064a) (w 0x1fc430b8790800f 0x1c1cd899f0bb2 0x1234360855b0aaa 0x86e10d8d12800f)) (q (w 0x129c3f889db0e9e 0x228c27b848d000e 0xc94360847301ae 0x2b2c4ac82dd0002) (w 0xf04477803103b2 0x1ac45e983c2800f 0x230c27b8a211146 0x23bc01881d91596)))) (q (q (q (w 0x98408b8ad08787 0x2b6c24a42618c72 0x1ac42d8839b05ea 0x57227bc5d30bb2) (w 0x14dc56884ed022e 0x106c31c825f04c2 0xf0c40c88a309ee 0x11cc24583c1000e)) (q (w 0x7644cb80010d82 0x61444a88ef0062 0x180436b80011076 0x1e36481a5027e) (w 0x77c4ed821b0ced 0x3c440188b30fe2 0x252430080f701f6 0x1b04192850901ba))) (q (q (w 0x7b4690418588e6 0x174c48286770b62 0x2ce431881d90736 0x234a10dc601054e) (w 0x86c47e88cf0ec6 0x129439c89070782 0x185210dc50908e6 0x1cc568425f8342)) (q (w 0x17542e98393082e 0x98656586b10586 0x185c2f28a3d1a25 0xe6c2ea85d90b62) (w 0x232c22983c113c6 0x76428483250d82 0xf0e16e8a8d0062 0xe1c24980270489))))) (q (q (q (q (w 0x1f0c3c18a230cee 0x37c07186df0dc2 0x36fc56f88131012 0x15340cc87750d1a) (w 0x28840f683470786 0x76413082f505e6 0x225454680310482 0x180436084730436)) (q (w 0x6140458509064a 0xb7438081a5027e 0x1e3648001000e 0x1c00081a51329) (w 0x77c17c820e830b 0x86e00080f5162e 0x86c122c2f91171 0x180436b81150002))) (q (q (w 0x14244a48007027e 0x3740c2832508e6 0x253a10dc0010d82 0x4621e1c2f90e02) (w 0x200c3fa8b57173e 0x21e220dc3c108e6 0x19a471880390c7e 0x1a6c27944f782ce)) (q (w 0xf9c37d874d0072 0x29fc5ab885b094e 0x1f8c3f48a7513a6 0x68420d84f713da) (w 0x1424035820308e6 0xe741d187071132 0x1b0419283c113c6 0x171445c441b8002)))) (q (q (q (w 0x142423983c10836 0xf0c397894b08a6 0x1b2400082f90002 0x1e00381850436) (w 0x1b2413a89bb1699 0x89c02d8c1c830b 0xa9c59c81d90736 0xc8460c421b8d92)) (q (w 0xfc4c4827599b6 0x23343b487150332 0x86c3b788fd068e 0x274c57e880710d2) (w 0x1ce44db854b15d6 0x25ac48189990c02 0x201a10dc3c10d92 0x23342a6838502fe))) (q (q (w 0x98417a8a2103da 0x2d2c018845303b2 0x1804364821b0e5e 0x11cc0c289031332) (w 0x6944cc813f0002 0x40038b9b000e 0x140452b40078986 0xe84096413f8a26)) (q (w 0x61634d842e825b 0x152c0b183c11372 0xa6c62741a58c8a 0x109437985be8437) (w 0x1b042d983a102d6 0x11cc40187f1139e 0x30c44f98bc284c3 0xc41178d3e8787)))))) (q (q (q (q (q (w 0x10be0038c468837 0x1236239848d0259 0x29c2279c0071915 0x1c0227bc6c50c8a) (w 0xf042e245558d8a 0xde427b456f918a 0x26d231cc701132e 0x1b2431c899b141a)) (q (w 0x186424681d08c73 0xe8423989971186 0x1534465448d8b66 0x1424506895d0c7f) (w 0x374546841b091a 0x22c16e800104c2 0xb7400086390d92 0x2312130c42f000e))) (q (q (w 0x30842a0854d18c6 0x26842848555134a 0x11cc21782611322 0x1c65582dd0002) (w 0x180c3d2426189e6 0x1f2c41182f91296 0x4b431786770c2e 0x1c36084730742)) (q (w 0x14243648001064a 0x32ac4a2412d871a 0x4b4000800705f2 0x26ca096c26109e6) (w 0x268c364842f141a 0x266400082dd1956 0x108c096800709e6 0x180436c4007825a)))) (q (q (q (w 0x1e2618006825b 0x1a6c0f680591939 0x29fc4f885df0bce 0x87202cc6450782) (w 0x1d45d481d9054a 0x15346e3838484c3 0x8601083e48847 0x1c2c09886a905d5)) (q (w 0xf0455e8de28263 0xa9414f823e885f 0x59c07b8d78891b 0xd261a4834c89e7) (w 0x28d21a6c6c91909 0x7644c845558c6e 0x125436783a1044e 0x69c15284f30242))) (q (q (w 0x20dc4ec888300ea 0x23f402c86450fc6 0x23bc360847301ee 0x4279c99b0d8a) (w 0x15744618733132e 0x1c39a87291336 0xe360038735071a 0x13cc4618355085d)) (q (w 0x44cd86c508e6 0x1cd43948733132e 0x44ca838d000e 0xed21c6c0070e6a) (w 0xcfc2ec81310a6a 0x18040ec863704be 0x28343838b49115e 0x1b2407b88fd08a6))))) (q (q (q (q (w 0x2d3425287630916 0x1ca44a789070de2 0x1c1c680010a96 0xf9a098c00105f2) (w 0x222402d83c108aa 0x3dc0d08e310232 0x10be4a588ab1196 0x1c62279c19f1621)) (q (w 0x262466d83211832 0x66401f83550a8e 0x201c434842f0a6b 0x274c57e8b57104e) (w 0x129462584a70fea 0x18e6362808b08e6 0x18e2380c6c50349 0x37e427946399022))) (q (q (w 0x18e222cc4590536 0x1ccc0008473034a 0x1b14098838d000e 0x18e60cc8db289e7) (w 0x38c408c8aff1119 0x18e446780f70342 0x114c38388af0262 0x41c686f1169a)) (q (w 0x13cc4a780070e52 0x46231cc0070e52 0xf9c2cb805b031a 0x1fd44e98b57100e) (w 0x18e406e83c11372 0x11cc2798b4d08a6 0x4c41c680070de2 0x8ac098c00105f2)))) (q (q (q (w 0x146a279c54b071b 0x1f241f0848f089a 0x136c2d6451b8fc6 0x264413088828b5b) (w 0x16b447788c31286 0x146c1ce88d50886 0x20dc41389d909ee 0x236446e87f503da)) (q (w 0x1bc436084731006 0x154c2ac85410116 0x406b855d1352 0x4c41e084f30c8a) (w 0x220a130c0070a96 0xe426d80750436 0x374334811d1af2 0x36406b89a904c2))) (q (q (w 0x13cc2ae854b0002 0x129a10dc00105f2 0x19141e080eb030a 0x86c23980eb8d8a) (w 0x13942174185871a 0x11cc4dc87f516ae 0x209c40388690a6a 0x26e43fa89d315fa)) (q (w 0x22c36284730782 0x406b800705f2 0x61210dc1850436 0x11cc362821b034a) (w 0x139465589a0830b 0x43608a150437 0x152c00381850262 0x1644264261871a))))))))) (q (q (q (q (q (q (q (q (w 0x365c4c888c30742 0x16636284731956 0x1b6430081431289 0x198402c894309b6) (w 0x4c40c282610aba 0x3ac00086c1000e 0x9840d2826108e6 0x417c84730d8a)) (q (w 0x288c4e780a280b3 0x200c0b587f10db6 0x16cc1d086c908e6 0xb2436d80a28287) (w 0x2a42051ca23139e 0x208c55a8a050c92 0xe842d981430146 0x3641e086c908e6))) (q (q (w 0x32ac20a899082d7 0x6146cb8942830b 0x8ac045820302d6 0x2d1c3318a04830b) (w 0x74405187cb1046 0x2642130c3a10b66 0x98465589a51b5a 0x1b241e0822b030a)) (q (w 0x4c402c818588e6 0x106a115c001000e 0x18fc4dc42c981ee 0x23fc4da87f10836) (w 0x50c0b580a301ba 0x80c23983a10b66 0x108c46240a38d92 0x23cc4d284530592)))) (q (q (q (w 0x50e65584e50436 0x15344da8c631195 0x28c50a8a390a82 0x1b0423984e50286) (w 0x25140b582608147 0x253c3ab8cab1296 0x80c239808b0146 0x8ac051c3c10d92)) (q (w 0x16409880070002 0x19ac59d8596800f 0x417c800680b3 0x86e22a8a688287) (w 0x8ae4a285fd1295 0x273c5ab88270e1d 0x1af42d987f10fea 0x24b44978ae915d6))) (q (q (w 0x9861e084731212 0xb6c16b85cb14a1 0x24b40d28934871b 0x24bc5748744834b) (w 0x69636281a4882b 0x1dca20dc6af16fd 0xa0c17b44238716 0x28fc2aa8ab08507)) (q (w 0x742217ccb506d6 0x13ce4ce81d18742 0xad227bc6c90bbd 0x193452b42b58d82) (w 0x193432587408a37 0x14d64c487150e26 0x184a2aac8090b1d 0x18b22efca7f13e2))))) (q (q (q (q (w 0x6f40e188f30832 0x2f9a20cc6f1001a 0xc5411f462d8546 0xcfc32a887a862b) (w 0x19d443d4639866e 0x13bc24446338c66 0x329400b81c10d6a 0x1b9c39986750c66)) (q (w 0x13be0998a408913 0x24e427c84891405 0x16d417e8261082a 0x129424586d30bd6) (w 0x9862c487330de2 0x2eea1b1c3631925 0x24b2130c26105fa 0x98417e841580ae))) (q (q (w 0x98604f87330cde 0x482244cc351c15 0xd9418a45b581ee 0xd0218ac70b0c6e) (w 0x185c1f94341860e 0x2cdc07589a087e7 0x8fc1608bd88c6f 0xfcc501463f86ca)) (q (w 0x30843fa84f9107a 0xf0422985fb094e 0x29fc07443f38d92 0xda46708923106e) (w 0x329471b88b70c86 0x1b241f985410a9a 0x24e42fd86f10782 0x105449a847308a6)))) (q (q (q (w 0xfce13087a11212 0x17ec23985890349 0x24241f98415126a 0xab20d2c2610f42) (w 0x133433242618c8e 0x83e07b820e855b 0x32ba1f9c5f71741 0x22c0c5438f871e)) (q (w 0x10563648a708317 0xde2332c6c30f25 0x1b0c3bf43798bda 0x19d626587968cd3) (w 0x1a1a0e3c5f9038d 0x1b2c07446878116 0xdbe35e836e81d3 0xee22e3c6b70b8d))) (q (q (w 0x1aec68943b9943e 0x1c3e35b8ba68e0f 0x109238cc6cd19e9 0x1b2c2f044258986) (w 0x1d0663f8a6a8bc3 0x28ea27ac55109e9 0x1cac31c47459a86 0x18ce33d86328c73)) (q (w 0x213a33dcc7f13bd 0x1ae433b472b8332 0xc0e35e83028cef 0x5fa3b4c2dd11e9) (w 0x1b34341417f8d92 0x7a626081e88d07 0x2572050c0110141 0x181c40f47738982)))))) (q (q (q (q (q (w 0x8ce30382328eff 0x9822efc6c30bbd 0x31fc55b42618c12 0x18a636486288f23) (w 0x184a3c9c6bd14d9 0x17c40b146138d86 0x22619e808882c7 0x3aa3cbc4c51841)) (q (w 0xd5c51240eb8be2 0x1fae36687fe8f4b 0x13c2244c5ed0911 0x63c04744f18bde) (w 0x63e1c58404811f 0x35b21c5c33d14b1 0x12842e78e1f0012 0xb5c356870b0d66))) (q (q (w 0x101619e82db0a66 0x1052250c73517ed 0xe8410944158bde 0x2861fb80a08427) (w 0x1e922e7c4c50e01 0x1adc48c47a58d8e 0xc5619b83148fff 0x253a0c7ccc1031d)) (q (w 0xe84604481185f6 0xb1c46f8ad49033 0x1f8c1028b7c903f 0x1af440c8dff16b6) (w 0x11cc4d28af71077 0x18fa426c5f50782 0x28fc3b18b1d03c6 0x2a4c2858c650f2e)))) (q (q (q (w 0x365c70b897b1336 0x24844268d9b136a 0x129416e881f120e 0x2592426c1a508e6) (w 0x1e5c2a0842f885e 0x2514115838d066a 0x29dc4a18d5b0426 0x1b9c23988db1b5a)) (q (w 0x2062115c2fb0e52 0x1a8a313c4730c4e 0x8ac5c246a3869e 0x8ae0d2884d013e) (w 0x48a426ca4d18d1 0x814313484f8356 0x2292102c4731bfe 0x189e239899118e6))) (q (q (w 0xf0431383a11075 0x11cc36985eb151e 0x3072313cd9b0e66 0x2c6c2a585f9040a) (w 0x366c3138943128a 0x265a313c6c508e6 0x142c6e747cd8f9a 0x265c455854b033a)) (q (w 0x2cb241dc6c508e6 0x2f646da8365147e 0x11cc0db894291a7 0xf045ad41b79296) (w 0x8161d086bd040a 0x7423e6c7cd1341 0x193434d86e30466 0x1f8c4f887150e26))))) (q (q (q (q (w 0x18c28e41d19032 0x2c2c3e64063889a 0x1b943c981d1038a 0x129c38983bd0d36) (w 0x20643f189d313e2 0x6da0e8c6c508e6 0x274c25580dd137e 0x1b1423988190fc6)) (q (w 0xd1c02b82fb0c4e 0x11cc10289908a3b 0xe8428e81d0840b 0x2cdc102854b0c6e) (w 0xbec313808b08e6 0x2a3c41d41d180ae 0xaec46942059296 0x15744a188ef1186))) (q (q (w 0x74410280eb0a96 0x11cc17d80570c4e 0x7460d2822b013e 0x1aa437482eb047d) (w 0x1cd43694205862a 0x181c30584f28457 0x343c0a143158286 0x26d42fb814289e7)) (q (w 0x17ac279451d935e 0x1fa440d851d14ee 0x11cc1d086bd1032 0x18de2f881428c4f) (w 0x50a326c9af136a 0x29dc65585eb133a 0x1394313864d0e52 0x1aa62f781428c4f)))) (q (q (q (w 0x252a313c62703a1 0x180418a46e99b36 0x268218ac4730bd6 0x2644272854b01d6) (w 0x23f411782048e27 0xf7c1c288cb01ee 0x13e45118807092a 0xd343aa87f113a6)) (q (w 0x152c0f488ab0782 0x73420c89970d82 0x122c6cd831508e6 0x11cc2f787130be2) (w 0x7342f8894a839b 0x17bc23987131b36 0x264a0e6c3150456 0x13946cb89a70e02))) (q (q (w 0x73623981cd0286 0x1fa440d85ef09e5 0x11cc1d086bd1032 0x366c17c892e83d3) (w 0x81417c8934840b 0x189c2f881e9039a 0x218c67e420583a2 0x24c44c982b50a96)) (q (w 0x8140a1860d0c16 0x189c0e686c508e6 0x74418a822b03a2 0x816272851c839b) (w 0x9ae0ee826b1955 0x1c4a102c2051349 0x9ac102847303d2 0x734115831514ee))))))) (q (q (q (q (q (q (w 0x250a0e6c1d1062a 0x130c0e641d185f6 0xf8403183e4839b 0x1b8c52b40638bf6) (w 0xad617d809e83d3 0x229218ac1d11229 0x274c403846b10aa 0x366c6d186c50956)) (q (w 0x37457381c508e6 0x385c4d244f38f22 0x26d44bd852d018a 0x22aa28ecc7f05ba) (w 0x11ac39e838508a6 0x1b1425589d3100e 0x12943b184f30a3a 0x3dc06e8a8f08e6))) (q (q (w 0x1e044c8446b8f22 0x64470b855d06aa 0x228c41a88c30d8a 0x3ec07b846b1336) (w 0x2a3c3c880dd01e2 0x1bd45b444f3834a 0x251458d85f50426 0x27c28ec2fb08e6)) (q (w 0x14b626187331b36 0x14b417d84c3036d 0x13cc18a8b85013e 0x32da0dbc4c3034a) (w 0x130428e4315866a 0x13ce3948c7f195a 0x252a217c729085d 0xbec2398d5b0f2e)))) (q (q (q (w 0xcd4566842f0a82 0x31fc2798895071a 0x13040d286e70da6 0xcd604f81b70e52) (w 0x64e2be836b0325 0x24540d2881f03a1 0x69626181b7066a 0x6de0f785f518b5)) (q (w 0x20d2c0570349 0x107400043358bde 0x28c0c2438d9262 0x1932051c6d30bd6) (w 0xbe427280a30e52 0x5ac4d340a3834a 0x180430180070e26 0x73423986d30bd6))) (q (q (w 0xbe40d2808b0406 0xb0c20d416b8146 0x185447e87fb05d6 0x6160d0813501ee) (w 0x151c4c482750e29 0x232c1aa8199007e 0x2bf44038869030a 0x22ac2a58aeb13a6)) (q (w 0x252c4d08419132e 0x122c1e085f10bde 0x35c04581a508e6 0x1ccc05186c5039a) (w 0x292c67e418582d6 0x264c4d3854b08a6 0x1b1400386070c12 0x1c2f58184800f))))) (q (q (q (q (w 0x5ac39980a3034a 0x17c449a40a385f2 0x366c2f7892e82d7 0x28c498800102d6) (w 0x28e2618d97034a 0x17dc4a5846b132d 0x1c4c3698733000e 0x29dc135820508e6)) (q (w 0x2682003c1a50146 0x11cc47889a7066a 0x2d540038351058e 0x28c53b826b040a) (w 0x17dc0004007834a 0x1c4c989971322 0x28c163826b16aa 0xe842cd4007834a))) (q (q (w 0x267422983c10d7a 0x181c3058993134e 0x17ac30086030286 0x8ac003c1a5000e) (w 0xe8469b88228147 0x18244ce84150d7a 0x32ac05185eb0286 0x130c0d280070e6a)) (q (w 0xa54148879c800f 0x61651f87448147 0x24ba0d2c0f51575 0x165a0e6c9090bf2) (w 0x120453242059bf2 0x1b9c47d89ea8457 0x7040df82f484d7 0x62421980b4837f)))) (q (q (q (w 0x9e411f409b8136 0x11e41f987d684eb 0xe4a175c4ab12d2 0xeb41ff80150032) (w 0x24c05743358762 0x5fc62184a8875b 0x106635982f087ff 0x26c0c0857f0311)) (q (w 0x374617409b8132 0x106e17882f303da 0x2ad220ec4d91431 0x310c55a442f83de) (w 0xf044e98a7f0952 0x12ae238880288d7 0x13ce2fa85f11239 0x60228ec2ab0449))) (q (q (w 0xa8c11f41818612 0xc061808a568547 0x3ae0b1869d01d5 0x28120b1c0690231) (w 0x12a2184c647078e 0xd341e086a11066 0x27c44e6834c8a5b 0x3843df454793a6)) (q (w 0x15fe30484148afb 0x189e30386091235 0x2ad43ca82710ca5 0xeaa2bfc57f082a) (w 0xeae1f383e10046 0x1d6c39f847b1361 0xf841f3802300ce 0x193604583c10d06)))))) (q (q (q (q (q (w 0x1574329c69d0699 0x1a0e4f889d318be 0x20ca37ac443012d 0x35a427b47019056) (w 0x1c4e3228a7f13e2 0x181439ec4d91bb5 0x152c07547459722 0x190c2a082048eab)) (q (w 0x6740cf886c8eb7 0x1e4e07b88c28f03 0x1eda29aca830a69 0xb5c359849f0282) (w 0xb623cac4d905b6 0x127425186b318fa 0x13643ca833b0e06 0x1ede67f81228677))) (q (q (w 0x176a19dc33b1721 0x328c091811d00de 0x18401445db834e 0x73c1d280d300f6) (w 0x17dc1d08d4a8053 0xa7c5d8821c80f7 0x3403f81db084e 0x189a069c0750356)) (q (w 0xbda0e7c9a708a6 0x1c7425c86279c52 0xab423e8e230f62 0x3fc25f84c712f2) (w 0x1efe4d78947130e 0x261c3df84111325 0x114c4ff47bf935e 0x269c35c85090be2)))) (q (q (q (w 0x181c394872f1356 0x34ea3e6c6090c1a 0x18345ba482b867e 0x234e4ed883b8c0e) (w 0x132623e84c90969 0x26bc46dc4d31661 0x142469a897891bf 0x1c744df48f189f2)) (q (w 0x278435d8d7f1262 0x15042bd88c70332 0x23c407f860d0c0e 0x25e43e68d7e918f) (w 0x264c4d588c7055a 0x26bc3df88df0822 0x73a3dfc987128e 0x364463747cd8bd6))) (q (q (w 0x17ac30686c3193a 0xd1c2a08714918f 0x231a38ac2f7174a 0x1f3441b8a7f13e2) (w 0x376c4c986d7134e 0x1f3626980ff1b2e 0x231e26980ff1c65 0x182430585eb0009)) (q (w 0xd1c0f684d30dae 0x38042f14005918e 0xeec36b85eb0d86 0x183400285410976) (w 0x134c07f860b0c12 0x16463834703da 0x24c438a88d310c5 0x26ac00282f50576))))) (q (q (q (q (w 0x3fc30484d30f9a 0xe846874005928e 0x182606e8ab68bc7 0x164c380050f7d) (w 0x26ca305c32d15bd 0x10223dfc9990e6e 0x151c52a44098bf6 0x25d422a854b033e)) (q (w 0x25cc179834709b6 0x4cc51081031302 0x4743ee84bf0586 0x21fc0d0825f026a) (w 0x25fa081c0f71c62 0x290c27289751162 0x21441c3829b12fa 0x4d6191819b0f76))) (q (q (w 0x12fc020854b0a8d 0x12e42bc83ce8f9b 0x3dc08f4579896e 0xbd410a86d6918f) (w 0x1b43ee82c311a7 0x231e07b88c700e6 0x1f7416180f111a5 0x359a469c07300da)) (q (w 0x14443ff48df8c06 0x3fc469811e91e3 0x1ffc25f84c512e6 0xbaa47ac19d0a22) (w 0x20f420f86f90d2a 0x2dec4e789db13a6 0x744048807101a 0x22fc3ee83850a9a)))) (q (q (q (w 0x37407b80fb01e2 0x1adc2fb895112f2 0x1be2175c4530c32 0x201c4ed89d30ca6) (w 0x186435b85971012 0x22fa329c45312ee 0x25d4329854d0206 0x40e25f804109b6)) (q (w 0x25d4175c4c505d5 0x3fc4b98123035a 0x25dc08188d3023e 0xc2c4f98ce48207) (w 0x7c421446538de2 0x15a1adc6c706b6 0x1c49544299486 0x172c0f546c79252))) (q (q (w 0x33da0f5c225043a 0xe8467b4225939e 0x345400383908b97 0x10c400a83ce8723) (w 0x1bf434786fe8df3 0x1bfe2f889628dfb 0xd3247dc4c70931 0x11cc26185cb17ae)) (q (w 0xe541cb84b4920b 0x2504003893e920f 0x1e74418862a9217 0x20c617e89288c57) (w 0x110c439811316dd 0x376c0cb8279050a 0x25f440383730e56 0x844341841b01ba)))))))) (q (q (q (q (q (q (w 0x1d8c63584c50332 0x207c18a89751302 0xaec0b384a51b2e 0x32a450f427992ee) (w 0xb6416b88731932 0x175c43f889f0356 0x106c2358807032e 0xaec47384c50a9a)) (q (w 0x10a4302419792ee 0x25fc0cb8975178e 0xde43b2419784f2 0xa5c488860112ee) (w 0x26046cb897f178e 0x9e6214897d1b5a 0x9e44b980ff0f21 0xd8455b42799b5a))) (q (q (w 0x3fc142c9bf16a6 0x106e15d88e712e6 0x1f7470b82eb12ed 0x25f44bf80f10332) (w 0x1cbc394885f117e 0x9e44ba88e715c6 0x309c5a986d50836 0xbae15d82d7062e)) (q (w 0x385c0ed81970835 0x3dc07888bf0fba 0xb6461382eb156e 0xffa175c2bb11ce) (w 0x201c4e983c10be2 0xffe0cc84530b2e 0x1a0e2a6872f12fa 0xffe2a682bb07fd)))) (q (q (q (w 0x25f430185fd032d 0x22fc34186d307fe 0x9e44ba82bb15c6 0xffe17584bf0836) (w 0x219455c86090951 0x18261e0854b0616 0x25fc6cd84e5032d 0x106c13c89750c12)) (q (w 0xbac1ff8981097e 0x3dc33d419791ce 0x1d544be8197117e 0x9e44ba8981097e) (w 0x65e17583ff0836 0x9e60cb8aaf1251 0x20c2175c323007d 0xc9401f43ff832e))) (q (q (w 0x28a2304c8bf0837 0x2734222844b080e 0xd54185872b1972 0x12a457e88690332) (w 0x18cc69d44078a9a 0x15fa319ca770c72 0x25fc6b58e0d1ade 0x25dc2f785b30c66)) (q (w 0x201c2038981112a 0x1fd44e989cf104e 0x15340cc84a90fe2 0x12fc26d89750782) (w 0x1984473897912a2 0x1b2407b88bf01ba 0x101e44f80ff12e6 0x3c43ee8e13155d))))) (q (q (q (q (w 0x65c494840701f6 0x18e646f8aae8c67 0x6b44ba803f1302 0x376c4bf83250c66) (w 0x65c494889f080e 0x24a2203c0f7117e 0x175a319c1970c72 0x25d41e0854d17c2)) (q (w 0x37431984bf09b6 0x3dc45f80ff12e6 0x13945574633880e 0x24a4319863992fe) (w 0x10a44ba4633832e 0xc8c3198981007e 0x22fc0cb8929080e 0x18e4494440781ee))) (q (q (w 0x318c4c04633832e 0x152c55685410a96 0x5fc63885468c73 0xa9c3d687dc8cf7) (w 0x296c179876f0586 0x1a0e301840711ce 0x345c67c85e90fb9 0x239c16182c105d2)) (q (w 0x1f3444a898085d3 0x165c2f7880712ee 0x17a63418347158a 0x18e62a68639117d) (w 0x17a630185e90dad 0x2dc05881a719b1 0x1d411381b904b2 0x6e6221845510fe)))) (q (q (q (w 0x11ac11381d912ed 0x165c2f4880700b6 0x6e431c84c50782 0xba417a81fb03ee) (w 0x244430184070d06 0x2f2c43f41b987fe 0x9660cc819f117e 0x23f44c0803f117d)) (q (w 0x65c49488e70062 0x96430a87dc88d7 0xa9c0dc4259831a 0x24a4192846b04b2) (w 0xbd40fd8633032e 0x101c301868305d2 0x10a44ba83ff1222 0x231c30489808373))) (q (q (w 0x6e4020827911be 0x24a4319842912ea 0x23d444f41b9832e 0x1b5c30089770206) (w 0x25f40cb8929064a 0x234c090818d0372 0xa6c0d5887e8207 0xd5417583cd113e)) (q (w 0x26042f58c490aa2 0x40c4bf8b310dae 0x6e44be81971252 0x4d2081c8d30242) (w 0x31241aa871113e2 0x65c49486c30dba 0x36b44c041358372 0x227c43f813504b3)))))) (q (q (q (w 0x365c0d681af12fe 0x234c090810312ea 0x1b8436f877e8207 0x40e0818278826b) (w 0x40c45f88c704f1 0x17cc6d784088207 0x15340bf880684f3 0x95455142e9870a)) (q (w 0xc94113889f11ea 0x25fc03981d704be 0x7ec39486cf0fba 0xbf448882c9184a) (w 0x22fc57186b10586 0x24a447381ed05d2 0x260422985f1032e 0x25f425f80410eaa))) (w 0x40c26d89750372 0x593 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,6235476935654773530676),(1,15089819494550180372486),(2,7181353014),(3,16979255381),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(16,99135754527522178591924229),(20,15385039450175134900229),(24,9408663730893022838934),(31,572010483016966175),(32,14563328084),(41,2535603292888619861287167127601212),(43,1843368),(44,2292184664666116030829683314130976),(49,3657476037802967038312830758910354279329054726),(53,1491011),(60,9482765983353985859765),(61,126035128889805808591372373),(66,6936754982421794078853),(68,76473413518672111051473053),(69,67),(71,389300641935232441916208542080267184160785),(75,4422080338314117699579800034803847),(77,345764107516461582118808967110381446242440),(79,1376296),(80,8191286701821508419719),(81,1842034377115516977),(83,87970997739653),(89,72845418376549429549342860),(93,6937267453950134949216130187829252),(94,972895731307700358),(95,10404368998033204142103),(98,34155881083313711586361373),(99,123705595445384),(100,12986944727638820446239),(101,2535603292888878156238794932265042),(102,628946386445513113324024627374),(105,815244451823886469),(109,2353026940507877405003854155259986),(116,13208364209914352427049),(117,572019281391976535),(118,1134986279256858705),(128,13614260143428863828028),(129,972894080026722388),(130,972895730301067411),(131,140204712886460),(132,139102651064477),(141,972863841242325128),(146,86443915016481287933517846),(147,4482704705576210023342435077455894),(150,140752858054825),(151,1139540462862303411),(152,77679719387175579315527765),(154,37783470270965980770877486),(156,9371806272641328963731),(157,118757323243553),(159,2535563671855448907461402672087084),(160,118761551708365),(161,6235476935654840655957),(164,2353017033360305989219557738840072),(165,131951059804241),(167,1769577),(169,76170591758970140204089500),(170,16174981289),(177,87970997739655),(180,37782141979261094703915037),(181,131953475788852),(184,170158797658472577358491870530887147896836),(185,1135024768069632089),(190,1720444885033271351),(191,15237479032577959059494),(192,57430950143215849929097358),(194,1139510223205376162),(197,1918587496001439842308),(199,8276134276314787336632057165553712),(201,1148555357825917087),(203,116560514949204),(210,810735354235617332),(217,1585320401323098129),(218,9445746396616225054880),(219,26599578134319925301682198),(220,132505379725396),(221,314474553264177512983009214495),(223,12282257558),(227,1603336998385786921),(230,1026919682362122292),(231,1657456611449176161),(232,123157516910633),(233,10773348923201055662084),(240,99517413433477),(242,8707908163811694452869),(244,2576170584952838601561957374214188),(245,586837986777181534616590286980),(250,262460819745340580137078677510),(254,1135000024628928636),(255,95668787273862),(256,100067236438150),(258,2292184663456931943283924251574304),(259,108203214755538948604633097),(261,106390084249006641502658592),(263,87421308928054),(264,572019281593294880),(265,454914145738465321),(269,99135754568064470842941457),(272,70126147164342885991891080),(274,15385107034411149074500),(276,623994323909329235074583462020),(277,1139529467276009619),(278,4685981957011764920358),(281,279807395833728110513388732462),(284,59156568563266547544185103954687098884),(286,102763306875729497698246724),(287,102266259734690),(290,100066161762334),(292,107598678058756990325727277),(293,307042983687519092713074475045),(294,125732454658994039109058630),(295,972870438781894801),(297,1130525566757953671),(300,123709286236244),(303,761195758737342597),(304,34156249986663390040768556),(306,13577312602188096593959),(308,1153060054414360688),(309,1153061709319733421),(310,13208400238713250504751),(311,14496825479),(313,12987016787982040137816),(314,860289795288826018),(316,292188005484474442016463593510),(318,810727104273874977),(321,1076464776828543126),(322,824258249557819542),(324,1148549861475803295),(331,1843241),(334,16980386007),(337,8892168410377017901201),(342,122060220833975),(346,1376311),(347,126035017979635242799374362),(354,837769598330101906),(356,954863737524895828),(372,31435650374695259528806431),(373,572010482547023901),(374,292187098568766831405071786066),(375,72544367720448565267652762),(384,463021614547717266309927780396),(385,31435797966662248050589704),(386,126035017979635242799349786),(388,108203214796074645866602575),(389,1720444885033213983),(392,13208945181965146669126),(393,16175112405),(394,16980074677),(403,14020088513050675290157),(408,34156139369260889183813649),(410,1031444175731146949),(411,1139514621251829917),(413,9482765989951055503528),(416,860291444757594268),(420,1819512527802261548),(422,1540282755513507922),(429,38387896273771601821360175),(432,1148522920622260386),(433,1148522919883980959),(434,860288145685758111),(438,945856537733341331),(439,107598235323386772274356229),(440,139650796011678),(442,17114603736),(444,1616862093603905637),(445,4686035998007800537158),(450,12986944725439730024479),(452,80273342496835),(453,139100368904339),(454,9445543706586788831284),(455,32039670540121858879045636),(456,9335034403677772824780),(457,887298196832829572),(458,896305396087570564),(459,950348591616016516),(460,124804368744580),(468,1720444884563640379),(469,6653432566578965880630885573296198),(470,62870046294216368882516103),(473,125358554316997),(474,116561924366468),(475,125358017388676),(476,77075699505508196780597405),(481,314474553190431071833931874359),(485,122060220833927),(486,314470926191642827008533577776),(487,13826056326),(488,14362927238),(497,118209647952019),(501,15053020595190753755202),(503,923326993851793540),(505,1603343596529541197),(506,932334193106534532),(508,14647106653327127003140),(509,986377388634980484),(510,309522188201359284755134529580),(514,139102516584605),(517,45641119091513756511559712),(520,17114603735),(522,196819964174423),(524,116011228913830),(525,572025878662783007),(526,139104395894953),(527,13577312604388730724423),(528,131949851967584),(529,32039855016569794759639046),(530,454914145738465302),(531,815247201072857245),(532,1974497),(534,972870438983221383),(535,1612344197774762025),(543,63309635595834689328913831062437380181),(556,34156213156237184156237841),(566,131956429430928),(567,1144037465621446814),(578,3023169),(579,743176958422736981),(580,35063018228440243842187300),(582,837766848812695697),(584,12544200349672429617172),(587,2048751176628746425861783922286597),(588,2352999702199755993894608833871892),(589,1008926177124515936),(592,16980386005),(596,12617996333166656798742),(597,1540347076943732758),(599,9408812373322977894598),(606,17114661089),(612,1013431976379195590),(623,102762974739760578751537172),(626,16980517033),(631,7010478906672111837326),(632,886464203772179343909956427813),(633,16107503721),(634,106390158108042179712901137),(635,1612349146718290007),(650,77380661434346622783234212),(653,21103786620225480697445307646606786604),(654,8892375571561427640456),(658,1720444885033427038),(660,120960776315027),(661,1612353545368780879),(662,59489890123403844432558743189734211624),(666,285878856063415881603858892392999180880836598174089247),(668,8265136760400524206236),(669,999917878962176135),(671,1135030266232471708),(675,15237582613719718486078),(682,15348127970173423124560),(689,2555846082366163931527589801771038),(695,4624780614351996501172891276730450),(700,7969961829221803409542),(702,14647106643980540108804),(703,7261414632850847524486697215164482),(704,1819524075560099884),(705,1612358493171130438),(707,125358822826131),(709,86871083065377),(717,2353026940507877405001654595010628),(724,123709823819986),(726,1153045214564843680),(730,972878135564689544),(738,292183169117072673797705351199),(739,107599010140684363212816420),(740,5192923331761425261500518847054021),(741,13134604257418583777365),(743,4685981958661233893458),(747,12987070831177568550941),(749,1080982668496216176),(750,1085463728806461576),(751,15237582624166152749094),(752,13208377720715113586735),(753,13134604256868827963477),(773,20771662175342365051649850820803166237),(775,7748766872050815147557787527594046),(776,13208422764408774393894),(777,115465624213973144286511142),(787,927850937397469334),(788,272378244330078866032745299990),(789,307042076882518952194490089516),(790,72845455265533977341075592),(791,309517654545131346151762182204),(794,20771540473459218784380794668805832772),(795,6235508461951743877205),(798,1080994217999302828),(799,824254400864469151),(800,633901471333153050184327233708),(806,487341180580526220115456653188176839770128),(809,4624914314597244825634026493018143),(812,13577375657532561621039),(813,139654084813006),(814,131957436039342),(815,2353026940507877405001653923905544),(818,4686036006804832895024),(819,122060220833942),(820,1720444885033427006),(823,17181843685),(826,122060220833998),(827,126035128817741066922393660),(829,8377088297701922511241838007615575),(830,77682782100701645718757512),(835,1918587497101152796676),(836,846764701413228637),(837,14020088513050675388461),(838,292183169117072673797705031702),(844,15369699497),(849,257518127749493421502366007327),(851,108505593847455487841943602),(852,6235476934005573214293),(867,1139528367697461300),(884,1139536612020846646),(886,140204578349212),(887,1144052860663316666),(890,4422070426331175033218964986585169),(892,119860794851527),(894,1711436585126035516),(895,12101573067495709474884),(896,3991994021096120019966267263475199577014976516),(899,1711436585126035509),(903,14020088513050473963612),(905,15237582624166152691774),(906,945851479941213921694813511790),(907,1589840494832894014),(908,12617969311018801094663),(909,42706621913894438075605797736637579396),(917,38386973837479377283309590),(918,972876486900744244),(925,118761685516435),(926,16980517077),(927,1769950938648330244),(928,99517480640669),(929,93394131665628081068408852),(930,139103523479720),(931,1823994134176776196),(932,1842008532686258180),(933,1032474637598514425730978979908),(934,119687567288493311217205314),(935,126035128795223068785541180),(936,7342628397935618048132),(937,8412395414831426732062),(938,572019281593303127),(939,17114734761),(940,102762273731957281459183645),(941,4848048050686262274704151574609952),(942,1134994527406293116),(943,3318025),(944,3350793),(945,1144031963700273247),(946,1612358493171130455),(947,3350805),(948,65289927250955013417255044),(949,9297839136966555172918),(950,1022576255735541137062188507191),(952,77078245444448234050519202),(953,3726679203736405598293),(954,106390084249006641569767455),(955,3350811),(956,38388006981251043833643039),(957,3547421),(958,972894630118334624),(959,309519165997544756919495245870),(960,85771571437601),(961,3547423),(962,3252517),(964,3350821),(966,3252519),(968,139650259132566),(969,1008906931979157534),(970,125358621294773),(971,4169401061505434837074),(972,1711436585663037499),(973,1819512527466643500),(974,1842030525603495980),(975,131955958874196),(976,1376309),(977,7261652348774667755361664387317798),(978,38387674912839417496821815),(979,9371954918371362455710),(980,262463237744553761983627837444),(983,3449189),(984,1148536116775346326),(985,3252537),(986,14942340130748496445506),(987,972852288316211216),(988,118758598508689),(991,1157563651021733984),(992,107598678058756989453492260),(993,3547457),(994,9408979020254293754028),(995,11990861078954968186946),(999,99438428722307900170190916),(1000,119989023840511190087385094),(1001,126035018123768025208995866),(1002,80273342496875),(1003,14610298737421724516418),(1004,756685010740740136),(1005,1026900988382969956),(1006,954843394345042004),(1007,1134987379439861884),(1008,1143994578694602878),(1010,1135011021691650204),(1011,107598678058756990325923876),(1013,29319845722928921511911455),(1015,972895731307823254),(1017,1950092727538810912),(1019,108203546882511666299076678),(1021,1080944183911415920),(1022,963850593599782998),(1023,309519165702428384635591819296),(1024,14020088509751603200059),(1025,1540279456911474710),(1026,819735405523927094),(1031,3514721),(1032,139650191573033),(1035,1724912746170286112),(1036,12544240882069076066324),(1037,3481957),(1040,257522056795323183440083599368),(1042,3449191),(1043,3481959),(1045,1148557009039499421),(1046,855784546461139112),(1047,2271899778577775274351287710793772),(1049,7261830582517546858164898899492887),(1050,1008886589873487968),(1053,208915598762037),(1054,3481969),(1055,1135012121605980316),(1058,124826092412252981700476978),(1059,810728206269186100),(1060,657604719426961424),(1061,63778179613069624986583190),(1062,13614228611633798488102),(1063,118757793079432),(1065,1657393389933207569),(1066,454911396824776726),(1071,9408663735841026490518),(1072,138548934582325),(1080,118761685434515),(1081,1026920232789541001),(1082,1855545176266440721),(1085,77380661434355418943291554),(1086,887309742778802308),(1091,13577312602189103489072),(1096,4686036005155767066711),(1097,14020088513050473963580),(1098,17114734821),(1102,972894629648474259),(1108,103367511405016791359152135),(1112,14020097521897922011165),(1113,711649014467035166),(1114,2393581854380998068496594586877974),(1117,77380587633858430155210914),(1118,83021986971678),(1124,1032477055450153652790103785549),(1128,4612194980717128228900),(1130,500916249433740747871160036878566971506754),(1132,4685981949314579349526),(1133,17114833111),(1134,124825649627329423986966550),(1135,140203907547305),(1136,1148538315999994054),(1137,9298244506566039773340),(1138,940942028867007175288410374204),(1140,37782510954693660795961382),(1142,500916748117353100495016462751283735527490),(1144,309519165702428382434689286173),(1147,100617260703879),(1149,287231408959917638049996210196),(1150,6752283043033209102486),(1152,1144001726661034110),(1154,35062833733974060222308437),(1155,67103352950414751847989380),(1157,1139528367697477686),(1158,128106796458149),(1159,77380587633869427754893516),(1163,287228688692356065496769150996),(1171,1080968925809049744),(1177,13577312604388730732561),(1181,999919528296767638),(1182,1026919682966593668),(1193,12148048019),(1195,125906229469331),(1197,9408663734191759048854),(1199,118761551708229),(1200,1013431976379072695),(1206,122407650373614628820762655),(1207,14429716639),(1208,1080962875139153972),(1226,123157516910645),(1238,12752183459),(1244,1540284405183602770),(1246,1157548814125170824),(1247,104465887043734),(1248,103366241099909),(1249,14093884498194169839678),(1250,14093884498192558907423),(1251,103367511432038939215175702),(1252,76473413518672111051448465),(1253,7708157486397560813708492415868996),(1255,3416421),(1256,2353039321721917269672125079879748),(1257,3383639),(1259,28413003779751312214900744),(1260,1657386792662138897),(1261,3416445),(1262,3121505),(1266,1153061708313116883),(1267,66498963579883554308505740),(1268,9445872506202152960213),(1270,12544308438262644121620),(1271,1148536666665402527),(1272,3383679),(1273,3137917),(1274,314474553190408551085338230815),(1275,11806488197315359408159),(1276,999919528296767623),(1277,12617964806318856790047),(1278,3121521),(1280,140204713017564),(1282,13208400242012188352582),(1283,981897982156111924),(1284,3121473),(1285,12950091770787864870978),(1287,2892119),(1288,2576168112700718175857000131002400),(1289,314473646385385897519372435488),(1291,132506722246872),(1292,139104395919529),(1293,1148518521434792086),(1294,17114734808),(1295,851279847053607069),(1296,1148518522240098454),(1297,3416405),(1299,103668968123693699798007840),(1300,2393564522011669832017055712854048),(1301,240188780625111996147993804832),(1302,15827743316089871400992),(1303,14130642861308592652320),(1305,118758464290951),(1307,76171182117838041390874820),(1311,1139514621721690274),(1313,16175079593),(1314,87421711728776),(1315,999917878961823879),(1316,981897979001675909),(1317,14130714927699797540944),(1319,959375034069352613),(1321,13171484234767120597040),(1322,15200554017583478210592),(1323,262470492037476332793191841836),(1324,12617949331),(1325,104465886945415),(1326,15348127969073642995744),(1327,104465886789779),(1328,972895731106570390),(1329,2576175533993503016825790451154975),(1330,1139529467276443805),(1331,12617965749),(1335,29319661241973535297241117),(1336,13208400242012188352599),(1337,55012618830098828113281158),(1338,3514709),(1339,17114833128),(1341,68010047157485440904863796),(1342,8302007728899599098006),(1343,3383655),(1344,2941285),(1346,116010759012502),(1347,972895729294246024),(1349,954846142989500446),(1351,139100503318685),(1353,1143997327339405366),(1354,3121509),(1355,1026940575633997924),(1356,963849490866249769),(1357,14496825353),(1358,118761685704840),(1359,1135023662652203097),(1360,954862083559333940),(1363,954863183070961718),(1364,118761685516447),(1365,116560447045685),(1369,1900633),(1370,196819360079910),(1372,3449175),(1375,3449161),(1377,257520848017082022251433558024),(1378,257520848090868998546271764488),(1379,1153061709319880926),(1380,10846928735012546469897),(1381,1044935730206638215),(1383,8744801622820511883400),(1386,1148557005482795170),(1387,279805884528888652334325039112),(1388,15827743316089602965536),(1390,15385147574505182036028),(1391,2535603292888472296343975930331168),(1392,2535603292888472287334577115463712),(1393,140200014921887),(1394,63145550647122476797166260155119534116),(1395,12282405028),(1396,1026919676791791668),(1398,2793801),(1400,12148162621),(1401,1144032512986611838),(1402,2576168112700238546999185020272672),(1403,1144039658134085701),(1404,314474552489432276835339001887),(1406,3514711),(1408,2535588435190149223542019976560672),(1409,103366625961301253502320695),(1411,100067437764742),(1412,14430150749),(1413,139100368961693),(1414,132506252411049),(1415,3514697),(1418,3121493),(1420,7708157486397560741648699153154068),(1422,103366375415972),(1423,810727104274112564),(1426,314474553264290112318736941094),(1427,14295908548),(1428,99136086609457797749088264),(1431,257520848017082022251299340296),(1432,17114833112),(1433,2535603292888287801877792377241620),(1438,2292179711696774792755625400336416),(1439,257520848017082022251433852960),(1440,34155881083315910609518624),(1441,12147204133),(1442,8458230324885248585012813404741700),(1446,141295700902000),(1447,2352999700990719471290939779293204),(1449,12148162733),(1450,16980517096),(1451,3481929),(1452,99517749076101),(1456,1026921332502495364),(1457,841834289141892124979080306756),(1458,1153061709319880894),(1459,12618144956902162473030),(1460,6715317457704702353462),(1461,38388006855147505152417814),(1462,15571017941),(1464,1157563658807279743),(1466,1711436586065690677),(1467,972895731106103391),(1469,240188780625143531241661005846),(1472,855784545857036423),(1475,117659959361622),(1476,138549740404789),(1477,117659019165749),(1478,1900759),(1479,936835043887792261),(1480,1900757),(1482,963858841480118288),(1484,139650191573045),(1485,138550679928885),(1486,972864940753952904),(1489,1135007172124975158),(1490,8191327264456335212694),(1493,118761551593565),(1496,53199193175658590463164552),(1497,11806425148020893155345),(1498,131953610063925),(1499,127555429105716),(1500,100616455241875),(1501,100067638149161),(1503,6678423985497584156700),(1505,14093884498192760496183),(1506,17181769941),(1507,1900769),(1508,120960776314949),(1510,534854476883373740126638669841),(1512,10773132750418941878293),(1514,118761685950660),(1516,104465887019167),(1517,4612235505416387600413),(1518,113260906135695),(1519,13208400242012188205126),(1521,102763306875727298473205780),(1522,17181712599),(1524,1720444884832100446),(1526,2150128559605231334346751075393563),(1527,3137893),(1529,1157548814259388566),(1530,3137895),(1531,17181712597),(1532,139650795937950),(1533,1008893737839919200),(1534,13171538285660035973180),(1536,1013430327178879174),(1537,16175005865),(1538,12138489082438096568358),(1539,77380661380303427791585442),(1542,314474552157359355011298205716),(1543,8892344050210917433480),(1544,272378243961112456061486678038),(1546,109413689344135),(1547,9334867741350809747486),(1548,38387490355314592152240172),(1549,15385039471619571621970),(1551,7969961829223414251688),(1555,118759538180231),(1556,140200014946463),(1557,4280059004100794302484),(1558,972877037261029509),(1559,3726665689638652657686),(1560,14020097521899197399100),(1561,104466155495590),(1565,14429905059),(1566,855784546461163688),(1567,100617462030469),(1573,131955757547591),(1574,98966516506685),(1576,2535603292889062655211326757535792),(1577,124807187701924),(1578,15235195044),(1579,4686035992510107934751),(1582,8855256897381701705751),(1583,1720444884831887391),(1584,1144019321397559454),(1586,100617462079638),(1588,13208400242012188352550),(1589,1144014922814046358),(1590,963870386419851397),(1592,100615380787239),(1594,9482639886412911132808),(1595,309520072839564497920473923620),(1596,7010555477762455486575),(1597,309521886338924840862032855069),(1598,1049447026616762533),(1599,1482915),(1600,738667313830600773),(1603,972894631594369157),(1605,2097377),(1606,38388006850629059836379167),(1610,1135032458745126981),(1611,7896021713497137275014),(1612,125355601207437),(1613,14430150852),(1614,1720444884832100414),(1616,7859263343234412232836),(1617,118757927297159),(1618,140204713033950),(1619,824257697989820468),(1620,7047444454062500708488),(1621,17181745321),(1625,17181630677),(1629,7231862353554427674757),(1631,1153061709117513823),(1633,215421516141055859897210675204),(1634,2576175540340474259280834415018016),(1635,314472436869243447634991497248),(1637,9445881521099331322062),(1639,1144052859925168341),(1640,999917878961578119),(1641,62870636594536924620849285),(1643,13134604255219358924836),(1647,13134644792564009181252),(1648,13577312605488242360361),(1649,14020097521898996146236),(1652,14020088509750529458235),(1655,13134604256868827963428),(1656,1711436585662906427),(1660,1044935730676441223),(1661,88521356574736),(1663,88512699531280),(1664,13208400238713451503623),(1667,108312969494662),(1669,2292184663456931934276724996833312),(1670,972895727079120967),(1672,14093884494345342009403),(1674,981902380337037398),(1676,14161453220),(1677,4868370107317572902643869789896850),(1678,115154464449364470646194244),(1681,7261830582517546871675697781604358),(1682,1026920232789540996),(1683,1026939476592181380),(1684,25691666153878105062809606),(1685,2576175539736011349473519827648544),(1686,2941239),(1687,122408425186410819356295234),(1688,119688342092277903713206338),(1689,14093884496544365264951),(1690,14765711573),(1692,981897982155915292),(1693,140204713017532),(1694,1080987069898653895),(1698,16845807780),(1699,9297978721614351212598),(1702,14295416968),(1703,13208337185018053320745),(1704,9371648620262064889941),(1706,2352999702804366491168061698342932),(1707,8191345248616664244371),(1708,9445881522748598763726),(1711,17114734824),(1713,792729753027379335),(1714,1144052859925168344),(1715,140203907678424),(1717,13134644787616005505101),(1720,13208400238713250652239),(1721,12101960385859823468612),(1722,118760477474949),(1724,45339736182328940078284821),(1726,2535563671855448907461402336337926),(1727,2097367),(1728,12986944728738331623441),(1729,314474553190503138225203937360),(1733,16980386008),(1734,14130768977492731273276),(1735,572025878663061589),(1737,1720444884227989535),(1738,100617462005910),(1739,2072801),(1740,118761685704864),(1741,16980517093),(1743,15100780694),(1744,1715941285406056510),(1746,100617461973151),(1747,1720497661725851703),(1748,999917878962176183),(1749,314470019017617729175188652064),(1750,2089185),(1753,29319919509905216215711766),(1754,100617260753055),(1755,3726638667490797076502),(1757,14130777986341454708796),(1758,2535588431865492539137347690135584),(1761,309519165813126866775161995317),(1765,118757994406021),(1766,2393564522011669832017055712542742),(1769,972895730301067430),(1770,123707138736180),(1771,29319919509905216350322720),(1772,16175112408),(1773,16980517080),(1774,29319919509905216349929489),(1775,14496628759),(1777,1720444884227964990),(1778,1720444884227964959),(1782,12544240884268300673106),(1784,623994323909329218578687262853),(1786,38387896287284599928373328),(1791,3726638666391285432340),(1794,1031424932129906845),(1796,12544240887017348177940),(1798,309520676712101926535528972310),(1801,118758598508677),(1802,8191327264458147479686),(1803,125906363785349),(1806,108314513285254),(1808,13171538280711226884156),(1809,2097365),(1810,123709554925718),(1815,8458066897759923964227587458506773),(1816,92919404085393),(1820,123709555138719),(1821,972895729294057607),(1822,9371954918370355814558)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2753261 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e2c0c782990a59 0x8c295873f0e92 0xd3437f86a108f2 0x2afc41e803b01be) (w 0x2b145bd89d314fe 0xba4403880b101a 0x22fc1c2854d0332 0xb744a882c91436)) (q (w 0x114c1e086c90be2 0x25f402087551302 0x136c4ba84bf0372 0x13143aa403b8206) (w 0x6642a6840a8207 0x25cc0dc897d098a 0xec07b88bf01fe 0xb2630087a0831f))) (q (q (w 0x63c4ba84db0dae 0x962174c1971252 0x25fc19282e90ca6 0x22fc0c789751b2e) (w 0xec07f80f712e6 0x65c49481b912fa 0x237465f84a88077 0x154c1a6418f93a6)) (q (w 0x133c586419788f2 0xfb420680cc8373 0x15dc2b88a06819b 0x30ec17c880485d3) (w 0x211c009800d002e 0xbe442343ff98fe 0x3400b83fe880f 0x31fc20343ff8026)))) (q (q (q (w 0x6fc1078372880f 0x3400b8805135a 0xbe411d82350026 0x4c63f8847046b) (w 0x1e8211dc017001a 0x17bc1b9c4c30286 0x211c47c8e2311ce 0x1cbc00b800d0026)) (q (w 0x31fc1ff88eb0476 0x345c883b48477 0x17f42ea85d3082e 0x8ec47981c3037a) (w 0x211c38682348387 0x5c006801318fe 0x3400b8406846b 0x1b7c130423b8026))) (q (q (w 0x239c2f88372880f 0x2dea1b9c8f91c46 0x10261e08453098a 0x10360cc840b8a9a) (w 0x3741b9873111de 0x201457181bf1166 0x70411a87e10476 0x31fc42383ff11d6)) (q (w 0x23fc00b800d0026 0xcd41db400d8386 0x5e50585608027 0x6fe25184f90df9) (w 0x6fa05ec4cd0179 0xf820dfc39b0b7a 0x1f420e0cd71077e 0x1ec2aa41c381a2))))) (q (q (q (q (w 0x235211ac4530a12 0x187c4e5423b907a 0x149c2514335873a 0x1b74080866c86e7) (w 0x40630c85ed0c8a 0x29f21ffc60100ad 0x12d2235c4d101f2 0x14b61cb839509a2)) (q (w 0x1bea2b0c4d30971 0x15ac29645bd8a02 0xaec38d452d801a 0x3fc3b445e98daa) (w 0xbe43d084d3100a 0xe5c26985e88c13 0x341ca8609108e 0x8d626382348bd3))) (q (q (w 0x18043ee85410fb6 0x134c36b8c9b096a 0x17a440282fb0fb2 0xe541c988db0fbe) (w 0xfd4296849b072e 0x14b600683fb07de 0x165c40389f11bc9 0xf4e1e985be8bd3)) (q (w 0x1adc2c185b31bea 0x17ac30087db0c32 0x144c19a45bf8dba 0x273c41285be866b) (w 0x1f7c4318865178e 0x161402b8d8b1bc6 0xe5c1ca84b901f2 0xfec1fa852d0fc2)))) (q (q (q (w 0x16fe2a084d3001a 0xe5c1ca84d30969 0x15822dfc5bf001a 0x1f842df8355117a) (w 0x341cb83950a5a 0x132c24f452d894a 0x459387dc8ac3 0xfbc1fa852d1a2a)) (q (w 0x17c416387d507f6 0x16fe0068393072e 0xe4c304c397164d 0x30a44594615801a) (w 0x173c3cb87e10a9a 0x345423985f10a12 0xfec1f783f50a5a 0xc3c4164633801a))) (q (q (w 0x36b4377430f846e 0x16fc319849b061e 0x18541c887df0fba 0xfd41f783fb0a5a) (w 0x341cb82bb0d6a 0x1ae4065430f8732 0x367c06e88d88197 0x34e4319cdad0fc2)) (q (w 0x1f7c28485170936 0xc3c40281ef0722 0x18543ee85bf0fb2 0xfd41f7852d1a2a) (w 0x18ca31cc00d07f6 0x1f64187880503de 0x345430a87dd0b7e 0xfec1fa83ef0a5a)))))) (q (q (q (q (q (w 0x1b3c54d4633801a 0x190c5ab87251652 0x6dc60887f5068e 0x194e0f783c11006) (w 0x464211805b0291 0x194c06e80e701c2 0x15342a188b30342 0x1e5c3f085410a92)) (q (w 0x18cc24d84530b9e 0x1f7c35c84730faa 0x130c2f8830f100a 0x18e41098a97146e) (w 0x1f742df87d91a2a 0x14b430a83910726 0x19841cc83f507f6 0x18a319c00d07de))) (q (q (w 0x39c07084230f9e 0x1c9a031c4c308e6 0x30441a386430dda 0x15242a18063036e) (w 0x173c3cb87e10a82 0x1ae423983890faa 0xf040f783910fbe 0x16fc3ec830f100a)) (q (w 0x18543ee84c30be2 0xfd41f7852d1a2a 0x18cc31c800d07f6 0x15642a9806281c3) (w 0x36b43f080eb11b2 0x7bc31c80e10936 0x1ae418788050782 0x1f741c884c30fbe)))) (q (q (q (w 0x1f542df87d90c2a 0xfd42968d150712 0x18e00683fb07de 0x932070c1430fb1) (w 0x382075c45300f6 0x345426187d505fa 0xfec1f783f50a5a 0x28da070c5f7001a)) (q (w 0xe4c1cc86610592 0x34540038063108e 0xfec1f783f50a5a 0x3843ed41b7801a) (w 0x18e0318847036e 0xe4c03186090fb9 0x191427b4063801a 0x6de26b837281c3))) (q (q (w 0x12b2126c5650a75 0x1bfa164c6950d3a 0x11cc261848f15da 0x1a6c34780da861f) (w 0xdce37b80db8d3a 0x1ff21c4c2bb11ed 0x1ff21ccc0f101f6 0x1ff229dc06f00d2)) (q (w 0x127a2a9c06d00e6 0xb6c2acc141121a 0x1a7c3528b328b7f 0xb4635c874305a2) (w 0x3222e7c2f91525 0x1a6c37d40c98982 0x18ce28489b68c13 0x17243684639800e))))) (q (q (q (q (w 0x128c4f486ab082e 0x1f0424745c9893a 0x194e35e8a23139e 0x134c36b8219023d) (w 0x1c4c78af30d07 0x1d8c204469f83b6 0x67408f80dd1202 0x13645c8899b0432)) (q (w 0x34d44c784a1169a 0x1bc4381869f1302 0x388c0ed833d115e 0x110234fc1dd0f2a) (w 0x173419d444188de 0x1a7c7118b9100f2 0x169439c407989b2 0x1acc2df86d68677))) (q (q (w 0x36da237c4d905ae 0x20b44a781ef098a 0xd14238898f046e 0x326c06e899b107e) (w 0x47c2d28159093e 0x34944398c2d0066 0x248403c84d9134a 0x11bc16982571c46)) (q (w 0x17f419d826e83df 0x136424086d70fc2 0x8dc5278b26846f 0x388c03c81ef03ce) (w 0x1b5a0f7c46f04ae 0x95c0f784a318fa 0x349a0f7c4d908de 0x6bc446423789b2)))) (q (q (q (w 0x20e436a873910a6 0x48c30c85c1139e 0x17ac3018219136a 0x269435b85b31722) (w 0x1e44db81ef03ba 0x24e44c081c509b2 0x112c286859880f3 0x95e01984a283df)) (q (w 0x136436a802b137a 0x8642e7811e85a7 0xb4e26c82d31722 0xcee0aa86f1199d) (w 0x37407f840b131d 0x10744da8b99023e 0x13640cc833b136e 0x1e8446782d31336))) (q (q (w 0x11be2628db28677 0xcec2e7c2191721 0x283c2cc433b8f42 0x131427c869f9006) (w 0x374480898f04ae 0x47c238847d031a 0x26d422985590246 0x173c26c8b910c06)) (q (w 0x1e8419d82d31336 0x15242228b7a85a7 0x11f401985608677 0x260416980788067) (w 0xb4e56c881c80f3 0x512060c0c102b9 0x120424f414589da 0x15860d08d5689db))))))) (q (q (q (q (q (q (w 0x116e22d87370b4d 0x300a2e7c7a11271 0xaec2e746a5897e 0x11f417d894f183e) (w 0x1a9449084c5131e 0x173e2638981097e 0x472352c5230939 0x9644ba46b589b2)) (q (w 0x2cc41ba899884b3 0x266c25089b68da3 0x96612c84d90da2 0x20943b283ff1345) (w 0x1b5c3df8de310ca 0x9642ae83550daa 0x31d212cc4a109b6 0x1bbe26d86671c76))) (q (q (w 0x328238dc1fd0245 0x9bc091849d005a 0x149e0d68527036e 0x263407f86ef0179) (w 0x1b5471c88cd04b2 0x136c2c482f9129a 0x2632377c4a10916 0x16944668d3504b2)) (q (w 0x22740fe81230352 0x24dc26d85890daa 0x15c24584a10dde 0xfb41fb853c84b3) (w 0x1c962a58d2a8ddf 0x139c219840f140d 0x1da627c849c8e87 0x1dbe6268dbb02f9)))) (q (q (q (w 0x1b1a3cac213125d 0x1eb649b8d7f04b2 0x136c1ffc3ff0dad 0x1f0603980568f7f) (w 0x19a23e6c4291269 0x24a41a885cb17de 0x24ac4b084c91246 0xde42c187650776)) (q (w 0x24bc30c86b70bd6 0x24e45e38dd50f7e 0x29ec6fa44c99b5a 0x24e436e84c90a82) (w 0xa5c48480731b5a 0x1efc49784db0c32 0x1f346ea8bc70bd6 0x388c00089288993))) (q (q (w 0x12f42f580571262 0x12f649589390e62 0x12f2065c0db0195 0x242225ec9390ad6) (w 0x24a43b2c0010426 0x322a3e7c5eb1262 0xf3c082459d8b3a 0x322a082ce3b108e)) (q (w 0x136c08281210b3e 0x248c2b484c9194e 0x15a65f98e22820b 0x4144958bc70f9e) (w 0x132426d8923194e 0x15043b787bf125e 0x1efc49786b7097a 0x24ac1818928820b))))) (q (q (q (q (w 0x21dc2b281b700ca 0x119c0e68a07076e 0x16bc0da844308c2 0x136c52187371212) (w 0x167426487bf125e 0x27c46d341b5835a 0x6d449a870f10a2 0x24bc25e86dd020a)) (q (w 0x329c6cf41b58f7e 0x4140da81b79246 0x13240db41058992 0x145c2b48928836b) (w 0x248c65381b5112e 0x6d608284c909b6 0x1b740be8c4d1b19 0x12f42a087bf125e))) (q (q (w 0x235c29341b7836a 0x19aa0dbc1b709b6 0xc7409f864b088e 0x20f4449868b0cb2) (w 0x2714431886713b6 0x4495856d116e 0x1adc2a08931124a 0x24242fb86190dba)) (q (w 0x6d40db8929052e 0x41425e87bf125e 0x1eb2082cdd50f9a 0x17ac339413f8de2) (w 0x1bf442c883d0db2 0x24dc30c8c4d0a2e 0x21dc44b829b027e 0x169c0d781ad0886)))) (q (q (q (w 0x1efc49784db0b56 0x6d64948935020a 0x1bf442c883d10a5 0x6bc0d68877189a) (w 0x6de3df892f0c32 0x110c6d68d831271 0x1b642f581b70b5a 0x24a435e810509b6)) (q (w 0x24dc30c81b509f2 0x4fc49a87bf125e 0x3cc423413f97ee 0x4fe214813e836b) (w 0x160a0dac0fd0369 0x12ec1dd81b786f2 0xde453841cd836a 0x24ac36289710bda))) (q (q (w 0x24d439a8937039a 0x24bc26481050e6e 0x1cc449c84db0f7e 0x3fc5dd4105827e) (w 0x7361a8822c827f 0x8b626c8b31126d 0x8b449b88db0d8d 0xede07c88b6845b)) (q (w 0x172a233c80f1039 0x1af4263845305a6 0x3e409042d38bda 0x132617d8908897b) (w 0x366c2b2c7551269 0x24dc262822d1272 0x1d1427285648ad3 0x131411689390ad2)))))) (q (q (q (q (q (w 0x159649b84a50d8e 0x199a2b4c2990799 0xede2a08551076e 0x21a440787690b29) (w 0x225c0ce83b71bc6 0x8b449c847d0212 0x132c50c893508a6 0xede49b85651256)) (q (w 0x22dc0858b810af1 0xd1c1a883551246 0x24e4265847d076e 0xede2b2892b045a) (w 0xbcc35984d30af1 0x248c45b810b1702 0x24ac1a3835106aa 0x42e11689390aca))) (q (q (w 0x97c2b0842d120d 0x13e426980f90342 0x15042b2892b11ae 0x42c6d58551116e) (w 0xedc55084530c8a 0x123a216c22d1272 0x1a3c34e8a57073a 0x288c4f88c9d1a22)) (q (w 0xa541488809100e 0x331c2f88d0b0b32 0x19146d5854f0d86 0x10b444b456d88a6) (w 0x24c4492856d0a16 0x2a84494822d1272 0x93a085c10b076e 0x22dc43b84d301f2)))) (q (q (q (w 0x6740cc819f112e 0x42c2728934876f 0x15944958937076e 0x25c42298ce08217) (w 0x2dda1dbc5f5126a 0x35fc495442d88e2 0x7b438a45798aca 0x167617d86131246)) (q (w 0x3a40f68ba51245 0x150425d83bb0bce 0x364c45b80f90b3a 0x20dc2698a7f13e2) (w 0x1ccc49a8971076e 0x24dc2b2892b0af2 0x17d411689390d86 0x24b2074c10b1212))) (q (q (w 0x2812074c0e91baa 0x215c53f87af07a6 0x2fa2085c5b310a2 0x1b74116c80713e2) (w 0x82462843b781d2 0x17ec28488d101b6 0x36e30c86b708a6 0x1b74284822d0b1d)) (q (w 0x1e52104c45301d2 0x2a84104422d912a 0x1a8468e42099252 0x17dc6f6870f07a7) (w 0x1ae44978ae90c32 0x15e640b89c28acb 0x167647089f9079d 0x60c09e81330a79))))) (q (q (q (q (w 0xf04561413d834a 0x13e422181990307 0x211a2cfc92d098a 0x1bc0558069027a) (w 0x2a620787430152 0x67c49684c50305 0x24b427c844310ee 0x2a42cf88b68157)) (q (w 0x3a4378805b0156 0x2ae1d88bd48153 0x271c01380450d0d 0x274c249848f094e) (w 0x163c40488071446 0x298a022c4730a96 0xbbc393413d8aa2 0xbbe4f284ae8307))) (q (q (w 0x1b522cfc47d0969 0x168649685a10b46 0xbbe21a843105dd 0x11a22d1c28f0f39) (w 0x1d0c369871f0cf2 0xfdc2d08589081e 0xd4469944eb89d6 0x27c436189c28b57)) (q (w 0x15441aa8595100e 0x1b4c3e7892e8b5b 0xedc49a8e230cde 0x2be445b43b78a96) (w 0x36a449d892301f2 0x16641db892b09a6 0x16b445b45af81d2 0x179e074893b01f2)))) (q (q (q (w 0x24ac2a583b70b29 0xede2d784bf0bce 0x24ac2cac0f91275 0x16522d7c4bf0982) (w 0x1b14022459589a6 0x1ae42d785951256 0x225c45b85231252 0x24e41db819d0332)) (q (w 0x13e422184e909d6 0xede07485a10e86 0x16241db8e230a6d 0x3a4378840f0b42) (w 0x13a6265859e876f 0x1364054884f08d9 0x2e4433f85eb0dde 0x16842c483f70a6e))) (q (q (w 0xedc07486f1081e 0x162420784688153 0x51c022446d8b42 0x24a429f86b90982) (w 0x19fc49c8b910d8a 0x110c054846d0e5e 0x16842c486f109f2 0x14da022c3b701d2)) (q (w 0x34f41fb80a989d2 0x2a2236c40f08d2 0x2a620783f70862 0x16b4274c595116d) (w 0x11b4397893901d2 0x281c22184f9076e 0x1bc42d085890152 0x24ac207874301d2)))))))) (q (q (q (q (q (q (q (w 0x66427443b7808a 0x2a450383b708db 0x16842c480451256 0x1d0c20780e90de2) (w 0x29fc4f8860e808b 0x15cc45b40a98c8a 0x103e1f68e3c876f 0x1f9c2e588c90495)) (q (w 0xe745b1424b939e 0x1c60388cd289d3 0x193c4dc83f90fad 0xb464d43f98a96) (w 0x139c00944eb836a 0x298469a8c9b0282 0x133423e8667190e 0x89441c401389d6))) (q (q (w 0x17bc4298619044b 0x1cbc65944eb8d6e 0x4f449c84eb126a 0x10ec5c7887708aa) (w 0x248c07e83cf0dde 0x13e41cd86f101fe 0x133423e849d008a 0x414496819901d2)) (q (w 0xec449780f9116e 0x2c7a291c1b51936 0x24e421e813d171e 0x139c17485850a7a) (w 0x1140cc8523096a 0x1bc40a0892d09f2 0x11f40748105093a 0x3e445b81b5099a)))) (q (q (q (w 0x1c3a022c0ff1246 0x128c12484f907fa 0xe6c4ed89cf037e 0x114009811e827b) (w 0x1e0c0924013899a 0x49602683ac808b 0x6d66f18c710c25 0x2b1a124c6eb1995)) (q (w 0x1b9c39188bb050e 0x144435d860a850f 0x276c47242e98dba 0x89433643ad939e) (w 0x2762112c6450bda 0x2fd42c143fd8bee 0x94413a443d9bca 0x67463d4275860e))) (q (q (w 0x11e468083f88a47 0x170c1a684a9074a 0x273c55c88251ad6 0x152c361886310ca) (w 0x22441e085b30d6e 0xe9401045378bde 0x35ac021847907f2 0x2ad41a684150952)) (q (w 0x152c1e085370bde 0x2afc55c8863139e 0x862d98865104a 0x20ca1d2c0750a39) (w 0x274c25484a70d42 0xca444f43f994fe 0x14de03187fa8a3b 0x230a142c2bb0509))))) (q (q (q (q (w 0x30ca29fc883032a 0x58a2cfc23f06c2 0xafc031416381ea 0x168616d81e705ae) (w 0x1b6c34d83110e4d 0x16b65048c308623 0x16521ccc0ff0731 0x1af42f145738ae6)) (q (w 0x936241824c8b2b 0xe92177c57705dd 0x1b2418443a58c06 0x16be35e85ca8613) (w 0x18aa03dc4c700f5 0x1af43f345c38c0e 0x3ae26380ea8b97 0x13a2070c5f101c1))) (q (q (w 0x17c438944e9898e 0x179e35e89048bc7 0xcea066c4170199 0xe84329433b877a) (w 0x36e26380da877b 0xa12054c6c30151 0x1b24176428598fe 0x42e2f7810a85db)) (q (w 0x19321b9c6bd06e5 0x33bc29a460b8d92 0x2bc13d80a48a6b 0xd8460340a5816e) (w 0x9ee0078536815f 0x36aa307c22f0fc9 0x330a1aec55106ba 0x288c247802705f2)))) (q (q (q (w 0x82c6aa8dcd1012 0x82e28484c108e6 0x1c3a121c2430b81 0x3f441a46138dba) (w 0x6dc4a2462b81e6 0x3852326c94d129e 0x94e35583ed04a6 0x245a1b8c17506e1)) (q (w 0x130c40c465388e6 0x5cc31b465988e6 0x290c12c89b312fe 0x5ce4c6891f1356) (w 0x1ee2270c4e10465 0x13846f2466d835e 0x253446685e10b56 0x7b41dd8dd308d6))) (q (q (w 0x31a42c1852b0752 0x20dc1128a7f13e2 0x1b0c4b589d90536 0x222a235c5b30c8a) (w 0x325435e846b0cda 0x18044d1825912fe 0x1b5c4db89b30bd6 0x5cc26784110372)) (q (w 0x2f620b9c297123e 0x2b8c46644118586 0x13140818385136e 0x11ae0b9899908a6) (w 0xd1c1aa8bd91199 0x19e651088cc89c3 0x247a343c2fb123d 0x4dc0c1468b8bea)))))) (q (q (q (q (q (w 0x39c45a41838dd6 0x2b9a363c6cd0792 0x19bc4d18285090e 0x121e343894d01d2) (w 0x1fc432784fb0495 0x26e417682130d7a 0x25ac2fe89a30b66 0x1a2c48f84c108e6)) (q (w 0x5cc4cc854b0cc2 0x1fe40cc80448497 0xbc4e388cd02be 0x3dc078876b0226) (w 0x22b41428ae701ba 0x266426084f90a16 0x116343894d02e6 0x37407b868d1199))) (q (q (w 0x1b5c2708045050a 0xaec26084730496 0x1b14343894d01d2 0x19842438b4d0a96) (w 0x247c17e81731332 0x274c403846a808b 0x1144d98687129a 0x3742a6867882bf)) (q (w 0x11cc0af88031372 0x25340b989990982 0x3a415d89b70d0e 0x57e343894d1712) (w 0x2664125c1031365 0x1160b9804502be 0x1144d584c10285 0x17c40afc1731332)))) (q (q (q (w 0x4640788b9a85db 0x121e2f789a288d7 0x26ac260813103be 0xaac11381731332) (w 0x1144d9860300ea 0x1f7c0fd8b9a8263 0x1d41d2846b0262 0x4c617689b3008a)) (q (w 0x152c26084731bb9 0x11cc0768dd688d7 0x4c40b989990982 0x5cc4cc8b4d0a96) (w 0x9a4022413185da 0x2d9c1ed859084d3 0x1f8c51189d31012 0x2d9a1edc54b0982))) (q (q (w 0x123c1eb83df144e 0x152c260847307b6 0xbb4098826887af 0x225435489a28263) (w 0x5cc4cc84c11356 0x9a617689b3008a 0x22b40d5846b1115 0x5cc4cc83d70a16)) (q (w 0x9a44db815f0d82 0x18dc4d941318262 0x266402284c11356 0x23f45cd426982e6) (w 0x268c0ef81d90eba 0x1140a189030bde 0x66446684c11356 0x89c0b989990262))))) (q (q (q (q (w 0x67c44580750556 0x9a40b98999008a 0x17ac0af41318262 0x255c24341318262) (w 0x3a44d5800103fa 0xa120a1c131008a 0x3c43b5415f822a 0x121a1edcc3f05db)) (q (w 0xf5a1efc5dd03ba 0x142c0ce89a30d7a 0xf7c3a088ad11c6 0x9a43ab89b70286) (w 0x11409880e90002 0x1164d581731332 0x190c24e84f91a15 0x222c39386b30536))) (q (q (w 0x1d740d3817516b2 0x10242058541119a 0x47c09186ed01ba 0x17c410881fd136e) (w 0x26cc44e84c508a6 0x13644cc819d02aa 0x22b4022897f02e6 0x50e1ed894c8263)) (q (w 0x84664386b31859 0x1f7a134c2ed1299 0x16a2176c0fd01e6 0x26621ebc47f0a3e) (w 0x22740fe43db82e6 0xe6c4eb43df8246 0x13b4466854d098a 0xbb43ef875d131a)))) (q (q (q (w 0x48c06e805b0422 0x247c1ed811d04de 0x7f408f43df87be 0xa144a6446b913a) (w 0x20b2235c46b0d0e 0x95c0ac883f0c1e 0x9a415d82d705b2 0xf7c235894d0286)) (q (w 0x54c27386748287 0x3f470e81590dde 0x162469a8c9b08fa 0x9a61ef846b07b6) (w 0x50e48f82fb0285 0x4c40d580ed08dd 0x50c134898d0a9a 0xf6c466846b01ba))) (q (q (w 0x1a1a076c3df031a 0xac68c41318262 0x6840984143990e 0x2532098c3df01da) (w 0x3b448181311b4a 0x11f42b981528263 0x3b40d08131131a 0x13641ed858907be)) (q (w 0x4c607f828481db 0xbb2134c1a702c5 0x254c0fe43df83b6 0x123453941fd823e) (w 0x3852235c1b10c1e 0xecc51583ed0a82 0x55c44580350536 0x23341a7846b01a6))))))) (q (q (q (q (q (q (w 0xaf407e82ed0222 0x7f44a6831713de 0x2b9c16d8d1905b2 0x114c54f86011206) (w 0x26645c686031366 0x263426989b702e6 0x634076897f008a 0x26341ef868281a7)) (q (w 0x7f6076897f008a 0xb6406982bf0e35 0x1144c684d303fa 0x180c5b880ed12fe) (w 0x26340b98b8d1afe 0x34e076897f008a 0x263417d81311299 0x247c076897f008a))) (q (q (w 0x71463b40d381a6 0x186416b82d9062e 0x273c4f8853481db 0x4c627a8809100e) (w 0xe8403285f9165d 0x12fc0cf898508aa 0xbb636d86fa83fb 0x2eda1d9c26109ed)) (q (w 0x16dc074860501b6 0x80c02b892d0cc2 0xf7e009892881b7 0x294c6b5446b8a12) (w 0x24ba237c619089a 0xaa415144878bee 0xaa623884b68547 0x184a0dcc1b900ad)))) (q (q (q (w 0x24bc36e8565162a 0x11b40cc83b6891b 0x123439c812c876f 0x142438686f10cc2) (w 0x4b6082892d01d2 0x11b60cc855115e9 0x24a40968c031269 0x41449680131542)) (q (w 0x225c07c825e825b 0x24b40cc819d116e 0x1804497448d820a 0x237c36b893501d6) (w 0x123e082892d01d2 0x1664404807b0e59 0x41449680e908a6 0x24e446f893507be))) (q (q (w 0x2a8203dc48d025a 0x11ac074412d8026 0x11b21efc105125a 0xf7c03d446b86aa) (w 0x1ee082892d025a 0x16ba236c47d1a4d 0x24a41b9c373152a 0x24d4497861908da)) (q (w 0x1b5c2f586030c02 0x4b403d83df01d2 0x132403dc105125a 0x9fc61381fe88db) (w 0x374c25c86b305e6 0x11b4491807b01fe 0x1b5438e862684ff 0x24245dd843708db))))) (q (q (q (q (w 0x123613f84b300f6 0xf9423b805f0315 0x2afc6f68e090392 0x20244058a23077a) (w 0x2ba42fc85930a46 0xf7c082892d025a 0x24242db80e90d72 0x9fc1dd854100f6)) (q (w 0x24e400989290dba 0x57202fc0e9091a 0x1f2c099874f062e 0x16c03783e5108e) (w 0x4941dd80e90236 0x20c0968ae90bf2 0x161443b889708ca 0xedc0cf819d140e))) (q (q (w 0x36c49a805f031a 0xf7c082892d0b6e 0x12cc21b807b1212 0x1234009892904fe) (w 0x20e6ec893480bf 0x1504082892d0412 0x24bc24689390026 0x9f4561405f80be)) (q (w 0x21c41cb83bb00de 0xf7c46b84b70976 0x16c082892d025a 0x242409f805f19a2) (w 0x414496845300f6 0x24d409f85eb023e 0x248a06dc07b1212 0x1f8c53f8d4f1096)))) (q (q (q (w 0x1acc23883bb1bda 0x24a409f84b70976 0x17f449785b30026 0xf7c46b85eb01b6) (w 0x4b402f807b1212 0x4e36b8105125a 0x22dc44b81a10b69 0x1b142a5846b0a46)) (q (w 0x24ac262805b0dba 0x3a428486b90026 0x242202fc105125a 0x4c49588df045a) (w 0x41449680e90a12 0x434c848680f7 0x36e009892b1262 0x153445b81a70b69))) (q (q (w 0x242403288770f2e 0x24e403d893501b6 0x142402d892300be 0x11cc082892d01d2) (w 0x2a6a02fc0131256 0x22dc0328877034e 0x1314239805f0fd6 0x24b4009892b0a12)) (q (w 0x202fc0e9020a 0x24c402f8909029e 0x2edc02fc0131256 0x148c62f87b681b7) (w 0x24e436e854b0042 0x24bc35b8e230e5e 0x24c403280db0bfa 0x131402d80e9124a)))))) (q (q (q (q (q (w 0x41449680131256 0x242206dc05f1252 0x17c49480db02aa 0x13e43f588b681b7) (w 0x48c25184710342 0xe6c02d8897093e 0x131422986190b36 0xf042d980e90d6e)) (q (w 0x2e44300892f0be2 0x41449680db126a 0x17c49480131256 0xca4478411b9212) (w 0x1a3445b4125833a 0x11c406e80f709f2 0x127c08f84a31246 0x166c1cd81250236))) (q (q (w 0x24bc35b86190b66 0x1b242f88b910c02 0x16c07489090782 0x24a4009892b098a) (w 0x36c49a845300be 0x225a02fc105125a 0x1a44103411b909e 0x191c09a8a7f15c2)) (q (w 0x342c59e88070c92 0x67419485110b32 0x24941e086c90236 0x24ac262805b01d2) (w 0x41449684530026 0x19443b85fb0532 0x17e06d893500be 0x248c07b81a10d69)))) (q (q (q (w 0x8462f8bc3116e 0x3a449289310dba 0x4c49584c5112e 0x864948105125a) (w 0x2ad418482650279 0x273c53f88410b82 0x1f2c3e48b0f073e 0xf042d983e70cbe)) (q (w 0x1cbc49a84530c32 0x24e45c88e230bd6 0x249449889290042 0x4c49584c500be) (w 0x3a435b8105125a 0x1b5c2f587648043 0x3a449880210a12 0x41449680131256))) (q (q (w 0x2ec4f64021925e 0xfac51189d30ece 0x1f2c3e4839d0746 0x2ca40a485490a86) (w 0x13cc48484530f2e 0x24e403d848f126a 0x1ae4284847306f6 0x17c07489251262)) (q (w 0xf04082892d098a 0x321a03dc0131256 0x3740d2880308e2 0x22dc0d08123023a) (w 0x2d5c4e9880d070a 0x114c2f883e70f92 0x24b4262889700be 0x4c49583c1020a))))) (q (q (q (q (w 0x84041807b1252 0x17c0a78ac28043 0x3a40108511033a 0x24b4009892b098a) (w 0x1a7456e405f820a 0x24e435b872480f7 0x1b542fe872f125e 0x674009892b0dae)) (q (w 0x3a401085110652 0x24ac2628105125a 0x86082892d0026 0x24d422983c100bd) (w 0x24ac082892d0042 0x190c13c40138026 0x286c35681ed0e4e 0x22dc57180f706d2))) (q (q (w 0x1b243cb85410a9a 0x8b449a82990782 0x3a428482fb1246 0x24a42398105125a) (w 0x4c269892b09b2 0x24b46c780e88043 0x24ac26c8929020a 0x5aa02fc01309a6)) (q (w 0x24241c680010e5e 0x24a402f89390042 0x24c426984d91256 0xefc59f40138026) (w 0x11e45144021888a 0x1adc31a405f8a86 0x2ee3248d0a8107 0x360206dc4531ae5)))) (q (q (q (w 0x100c37b40e9833e 0x295a082c50d0b1e 0xfdc124411b99e2 0x4ce2ec8984825b) (w 0x104c23484330141 0x24c03480b5015a 0x385c1cc89be80d3 0x4f61c78dec8143)) (q (w 0xc1209fc6450409 0x52637282b906ae 0x33e20a7c50b12fd 0x20ba0b5cacb127a) (w 0x2fa20d2ca570522 0x1bb400941c98fee 0x4540888210840f 0x1d6434e8ae08413))) (q (q (w 0x202451186b9065a 0x14da108c5090b32 0x1144bf422d81de 0x15c40964249931a) (w 0x9f6284849284f3 0xbda13fce1d17a9 0xe5a024c04b0092 0xae624e852904ae)) (q (w 0xc162848511113d 0x3a1abc54d1171 0x1c4c14385875e 0x18642fb80ca871b) (w 0x150423884b48197 0x3ac11a80cb0776 0x130406540eb8a12 0x228211ac4730a12))))))))) (q (q (q (q (q (q (q (q (w 0x36aa1d7c89f000e 0x1bc03143b786aa 0x18e091826f01e2 0xf7e26c81ab0d6a) (w 0x1552031c0630239 0x2b92201c4c7077a 0x186435b89cf13b6 0x5160a2815c8827)) (q (w 0x10ce35c86b712ed 0x1ae423984c104f9 0x47213ec007008a 0x1ae4029422d845a) (w 0xf4511813c80a7 0x202430d864b00c2 0x2d0459e8d0b165e 0xe842fb84530366))) (q (q (w 0xeba01ec29b033e 0x122c27c850b1392 0xf0c1c1820a80c3 0x1b3416e806b0a96) (w 0x16aa09ec5090d72 0x19ac34d883713e2 0xe344ba420b93a2 0x18641d083ac8707)) (q (w 0x9fe13f8012871b 0x1a92075c4c701d5 0x6fc20943c388fe 0x6fe4ed8619075a) (w 0x11aa16bc2d70025 0x372c11643ad8dba 0x14b2116c1a71946 0x134c39d8dcb04de)))) (q (q (q (w 0x2d1418b8676886f 0x1ca414344658a12 0x10de0d5843688ef 0x61a23cc19d169d) (w 0xee20c3c09906d6 0x5760c3815d0102 0xdae24e82571a31 0x9ea243c3291141)) (q (w 0x32a13dc019002a 0x186435e861307a6 0x111c20f83e087a7 0x36aa20fc8390f96) (w 0x2d0c2e3448d8c96 0x17dc1d089cf071a 0xe842fb83d2891f 0x124e38b859287a7))) (q (q (w 0x9ea259c3f3071d 0x338a25bc5210a5e 0x138629284c993e6 0x370a273c29b13ed) (w 0x1222276c5b30bda 0x122614a861d0396 0x13ce0038be30089 0x29e0d180f7014d)) (q (w 0x4b20f2c25503c9 0x187c1d5412d8ace 0x1df400943ab8c32 0x147e2f68cde89eb) (w 0x28421aec64506b9 0x3b400945218d3a 0x17e27e805e81db 0x2c02292c9bf0025))))) (q (q (q (q (w 0xeb2227c44f0c3e 0x2d4c05743ad8d86 0x1672057c72f0576 0x4a296c3f70ae2) (w 0x36f451442bf857e 0x1b5c2e68d248a5f 0x1acc251836b1a32 0x13f456f4535893a)) (q (w 0x288c27444fd8dbe 0x188c2288b0089d3 0x1556533801288a3 0x1ae43f6885d1631) (w 0x15943bd81508acb 0xce400941518a2e 0x7560ea80128673 0x4a162c2c70589))) (q (q (w 0xb6400942d585aa 0x7860f0801285b3 0x4a16dc2db0025 0x76c00945679382) (w 0xaee15d801283b7 0x4a15ec2bd0025 0x77400943338666 0x78e0f1801283bb)) (q (w 0xd0a0f3c1e70025 0xcf40094343858e 0x15ce58e8012867b 0x4a2c8c67d0025) (w 0x2b9c009459d943e 0x173661480128b8f 0x4a2eecb530025 0x28fc00945f9907e)))) (q (q (q (w 0x18d63c880128bf7 0x4a31bc85f0025 0x30b4009465f98ca 0x19e662980128cdf) (w 0x4a33ecc550025 0x325c0094683987e 0x1a2e43980128d0f 0x4a348cc6b0025)) (q (w 0x381400946a595aa 0xf8e1f180128d53 0x4a366cb590025 0x227400946db92ae) (w 0x1bb65b080128dd7 0x4a37bce170025 0x3654009470f951e 0xee61dc80128e27))) (q (q (w 0x4a38bca590025 0x2efc00940898112 0x1c7e60b80128e37 0x4a213c4270025) (w 0x2c2c00945158a2a 0x101620280128e4b 0x4a1c5c38b0025 0xb1c1a04315862a)) (q (w 0x6160c280128683 0x7aa396caf10025 0x16fc00941eb858e 0xe261c480128b7f) (w 0x4a142c2850025 0x168400947359b4a 0x34e06980128b43 0x4a39bcd450025)))))) (q (q (q (q (q (w 0x57c009473b9a32 0x50e0a1801282bf 0x4a050c0a10025 0x82400947418e82) (w 0x5ae163816a8413 0x4a030c0610025 0x57400942c788ca 0xdae1b5801282bb)) (q (w 0x4a232c48f0025 0x14d400940af815e 0x123e1cc81188027 0xb5a24acd7d0929) (w 0xccc16a45358d66 0xa6c2bc4743857a 0x19f42ea474586aa 0x1d7626b85268eab))) (q (q (w 0x1672308c6950c21 0x113a0aec15d030e 0x1ae437d41878a1a 0x1a74291444f8652) (w 0x91c12146938d26 0x11600380448487 0x1d9635e850901d9 0x1a1a0a2c14502c9)) (q (w 0xb64091811f0352 0x15c00484db03b6 0xe840df897282cb 0x220442984eb1072) (w 0x261419285f10cda 0x5946cb8699131a 0x136c02b8a431316 0x19b619188a082cb)))) (q (q (q (w 0x7a20b2c7c102c9 0x11344f88c9d1a22 0x20541488295088e 0x1af42d7822513a2) (w 0x17bc36185b30742 0x149c24341e98c8a 0x89626d88eb04b2 0x1864226cd8b1319)) (q (w 0x261c112897303d2 0x263c4c284db12aa 0x896521898b1b5a 0xaec1a38da116e9) (w 0x31a40f682f505ee 0x1b0c32286dd06f2 0xdd44c745278c32 0x365c1cc898d0a4e))) (q (q (w 0x262c2f7816509b6 0x132433441659486 0xd44112844d0993 0x5944a08dad131e) (w 0x136c02b8a431316 0x154c2c84165930a 0x592112c2f90db6 0x8920b2c4db07fe)) (q (w 0x77416c42258de2 0x89611286b105f2 0x89c0ed88bd0231 0x220403a82ab034e) (w 0x230416388090366 0x12fc1d685ef0742 0x25cc28482f90dae 0x180c0b289831722))))) (q (q (q (q (w 0x121c2d6838687ff 0xa844408741033e 0x48a226c28d0556 0xffc4c24527834e) (w 0x1c340b28739044a 0x2b3c32042258de2 0x220432180750d0a 0x202443181b30e22)) (q (w 0x262c1638603089a 0x26141e985ef0742 0x32ac28486b9098e 0x89417c8e2312e6) (w 0x1bc436583510dba 0xdca112c1651306 0x12fc02086190a12 0x17c465586d5130a))) (q (q (w 0x17c430c837287a7 0x154c33e859086e7 0xdcc4c286db03ba 0xf4c3788509098e) (w 0x22021e9c1651306 0x31b41cd822d09d6 0x26144c58237164e 0x22845d98b9487ff)) (q (w 0x6fc288834f0f7a 0x1b3439680ed117a 0x1adc0c683ff0d66 0x154c4c28123023e) (w 0x1045c886eb0c02 0x262c2f883d312e6 0x5944c182dd0eae 0xffe2408d2687a7)))) (q (q (q (w 0x8944c782f907a5 0xf4e1a8856c844b 0xfcc1e28025071d 0x2d041de8e090a56) (w 0x18044c285b3018a 0x29fc1e9898f14ee 0x20244038a23139e 0x25544c3819d0b32)) (q (w 0x962f884530d96 0x22043b1818d02c5 0x263c01e840307a6 0x7540ee87c5130a) (w 0xcf42b387fd038a 0x94450838b0e4a 0x261c25f84530be2 0x260c272898b12aa))) (q (q (w 0x22f408e416382ca 0x6340cc833d0ace 0x131c01283d31142 0x5944c18955130e) (w 0x2cc44c784e51316 0x131c098402582c6 0x17b41a888c10ec6 0x26144c781a10d7a)) (q (w 0x7140ee81070112 0x22844408725067a 0x9427c850b00c2 0x1b2c0b2898312aa) (w 0x263417c84e51316 0x1d42934025844a 0x11fc1f6809680c3 0xa2c693865b086a))))))) (q (q (q (q (q (q (w 0x358c0fc809503ba 0x18414f810f18da 0x1bac2a9811f045e 0xdac38182da8113) (w 0x6c40b388bd03b6 0x48c08f83710112 0x388c37581850aa6 0x59447582f9080a)) (q (w 0x2cc44b9841d05ba 0x8944c680250082 0x6cc7188880804b 0x23043a780f71012) (w 0x106c28484c70742 0x237c0aa898f12e6 0x944a08699130a 0x22619281651306))) (q (q (w 0x25628484c706e5 0x6745f682cf0299 0xf7c03088a11182 0x72c44086490c8e) (w 0x20f42e088530cd6 0x215c42c877b0f5e 0x370c37e839f10ba 0x17bc2d98955130e)) (q (w 0x114c30c83250d7e 0x2244c5809512e6 0x944a08699130a 0x214a04bc1651306) (w 0x2f34440410f9072 0x25c28888a107be 0x2244c5809512e6 0x17bc0b28983064a)))) (q (q (q (w 0x944a08699130a 0xe1c532866c8113 0x7d407b826d150a 0xea41e281ed1182) (w 0x27c42c18c691b26 0x210c41b87c314fe 0x261c14d819f13b2 0x17bc2d982031306)) (q (w 0x263c32284890d86 0x1a644c286bf1316 0x2244c684e51662 0x25e0b280251282) (w 0x18445082eb1181 0x260c04b888107be 0x2504272898b02ca 0x2634598898f004a))) (q (q (w 0x384c1cc40618112 0x48204bc24f0356 0x158407b81a10aa6 0x220422c85410ec6) (w 0x13e428588a1012e 0x228406b84788263 0x4c401e8881012e 0x1844b984c70742)) (q (w 0x262c4c784530c8a 0x2244c684e51662 0x1a644c285ef0d7e 0x25040b28983130e) (w 0x23b44c7403d804a 0x1a5c3508a770a56 0x5343ac860109c6 0x288c53f883d130a))))) (q (q (q (q (w 0x26341d0839d0ef6 0x204c4048807101a 0x17c42cc82110932 0x142c360895508a6) (w 0x18606b8323033a 0x263411381c505a1 0x262c27286030556 0x142c19180d700c2)) (q (w 0x2b422f8bdc8113 0x123c0178071014e 0x180c15583a5044e 0x1d404488a10356) (w 0x250401e84bf0082 0xbe0b28983004a 0x230433b819914b9 0x77c65d80a70736))) (q (q (w 0x14240d58075091e 0x22841928095130a 0x12fc02080750112 0x114c0128941007a) (w 0x5944c1802f1316 0x6ac03a848e80e3 0x4c60cc8498812f 0x32ec053839b1182)) (q (w 0x4c204bc075012e 0x29c4c288c10742 0x1b0404b848f03be 0x1d404488a10356) (w 0x250401e84bf0082 0x5944c18453004a 0x12ca04bc02f1316 0x2d046f68021078a)))) (q (q (q (w 0x29dc30089850742 0x273c4f88d93131e 0x166440488071446 0x123c05388c10332) (w 0x6ac4c3809701b2 0x10403a80891142 0x944a0803d097e 0x17c40b2898308a6)) (q (w 0x1c44c6802f1316 0xfc423480a480e3 0x29c03f89e707ee 0x2e0d5800b0012) (w 0xbc03884f9091e 0x1d404488a10356 0x944a081651306 0xbe01e8041097e))) (q (q (w 0x1c2431d827503d5 0x5ac367890f0e0a 0x1c652d81fb09ca 0x1804110892719f1) (w 0xbd435686b100e2 0x1c627281fb14b6 0x263c3b186451b55 0x7dc1a38337020e)) (q (w 0x1ff416182f505e6 0x23ac24781a100e2 0x220422a819f097e 0x2634272898b0732) (w 0x5944c180410a12 0x250401e802f09f2 0x4e40b04071804a 0x7dc10a833714ee)))))) (q (q (q (q (q (w 0x45c16182f505e6 0x14244c680710aa6 0x5944c188eb09f2 0x25041cc803d0082) (w 0xe6c0994071804a 0x2024511874f1bda 0x2c040d9869d0c2e 0x67c360832515c2)) (q (w 0x20ac018408988aa 0x342c30b8645131e 0x262c2f8829b0662 0xf425f88eb09ca) (w 0xbc4408455033e 0x25041cc81651306 0x22204bc071004a 0x37b44c2860103b2))) (q (q (w 0x20244c78a230062 0x2b840d9869d0dba 0x1c404b898d064a 0x944a088eb0732) (w 0xf402086c1097e 0xbc4408455033e 0x222018c1651306 0x37b44c2860103be)) (q (w 0x6cc34e88091446 0x1b04192850915c2 0x21ea038c455033e 0x263c3948d3b067e) (w 0x342c30b86430c8a 0xa6c0cf88eb0662 0x26142a082d28113 0x280430082870c2e)))) (q (q (q (w 0x25e4758a770e52 0x11643b180f704bd 0x13e404b898f0c8a 0x13944c585f10112) (w 0x25040188071131a 0xf402084bf004a 0xbc4408455033e 0x2632018c1651306)) (q (w 0x1844c584e50422 0x67c22a80311142 0x12fc020802f1102 0xbe0b28983007a) (w 0x1a0c018c3990509 0x960128941005e 0xbe01282fb1225 0x22040d582eb1141))) (q (q (w 0x71c40e8b0f0436 0x17ac4c283a10c6a 0x366c25f80410226 0x5944c18ddb16aa) (w 0x250438680251226 0xd542b4403d805e 0x9448985f30aa2 0x1860b289830c8a)) (q (w 0xf601e80719316 0xad44a08b8b0d49 0xf4012898f11d6 0x945c5403d931a) (w 0xa1437b83988113 0x25e01282b51282 0x3b4052c2bb170d 0x13e404b89850d6e))))) (q (q (q (q (w 0x25e01284d90026 0xbc4a082bb01d9 0x25c4b985090d72 0x5944c1803d0112) (w 0x121c3f98812814f 0x114c26386a90b32 0x23ac050834706c2 0x142401289130532)) (q (w 0x26145c381651306 0x22404b8973014e 0x25e01e818d004a 0xaec08985dd12b5) (w 0xbc4a08b8b0daa 0x23ac04b898b0e5e 0x1dd4020402f804a 0x2c454c4097897e))) (q (q (w 0x23418b8c990af2 0x4440b785550b8e 0x19fc340869101ba 0x25c36a86d70bfa) (w 0x21ac4348783101e 0x9448983551386 0x1b0c0b38763031a 0x5944c1802f131e)) (q (w 0x263c0388089007a 0xbe0128b87005e 0x9447587a10e69 0x945c3802f1182) (w 0x10428581fc805f 0x1c66ed898c807b 0xef404bc1c505b1 0x17ec2b940a7898e)))) (q (q (q (w 0x1d8c05b862d1932 0x20242cc85930886 0x250415d815f014e 0xf444082a3056a) (w 0xbc475819d0a16 0x17d47118973098e 0x9418a89851226 0x2246cd81651306)) (q (w 0x1c3c5c3403d8e66 0x2282058c0250112 0x263403880b1007a 0x1a945c3403d9316) (w 0x94475898d007a 0x104009403d8112 0x260c27c850912e6 0x1102038c02502ca))) (q (q (w 0x2cc22f809d0cae 0x1dc1e88d150546 0x1674298815b0412 0x48c137872f0666) (w 0x13d41e18013023a 0x23ac4b980411c46 0x4e017802502ca 0xeb446080f7170d)) (q (w 0x1c40b28983004a 0x28744c740778112 0x262c017811d00ee 0xafc29d4077807a) (w 0x2164176409d8d16 0x1954654881b0e42 0x326418b859d19ae 0x29416c82d7038a)))))))) (q (q (q (q (q (q (w 0x7f41d08881013a 0x23ac3978895130a 0x244c2fa8071005e 0x260c2638077004a) (w 0x262c00986b902ca 0x2e1a03bc089007a 0x23ac16b859d1b6a 0x1c41d688c1004a)) (q (w 0x5944c184c70112 0x4c03b898f014a 0x9401e898b0112 0x9404480a48027) (w 0xad4057894080ef 0x29c40485d70a82 0x1b544c28973097e 0x23ac39788951c46))) (q (q (w 0x17d404480711316 0x228401e80251226 0x1dc0b289830026 0x25e04b85ca813b) (w 0x25c020866f0dd9 0x1adc61888570f5e 0x1c401789850b66 0x9448985f50112)) (q (w 0x1c42fc80a080e3 0xf424380890de2 0x2744c780770026 0x2e1a009c025170e) (w 0x1d944c2403d804a 0xbc33786f70082 0xaec0b289830026 0xf40188089007a)))) (q (q (q (w 0x1cd4460402f8112 0x23ac352898f00c2 0xbc4c680130112 0xbe19e82d68027) (w 0x4e0128013170d 0x9644c832d1299 0x129a018c3610e41 0xf1c4e98a7f17be)) (q (w 0x379201ec5490c8e 0x11c0fa4061945e 0x8fc0f18572808f 0x113a038c65f0bf6) (w 0x9341e740778a2e 0xf82044c4cf1802 0x1be204bc39d0896 0x1aac25a85a704a6))) (q (q (w 0x155c2af83ea813b 0x2261fb8088814b 0x11da053c13d0089 0x1ca413c8d590a72) (w 0x67422988fa815f 0x16544ce40b18a16 0x2de250897c8167 0x10f2083c4a1075d)) (q (w 0x21f414241118aba 0x44e2e382570946 0xc2a034c1a700d1 0x3272098cce313e6) (w 0x191453f89f10c22 0x4f636f85bc8267 0x16ba0aac3070685 0x13e43bc415b8bde))))) (q (q (q (q (w 0x5866a3893e82bf 0x53e182814f1159 0x263a0b1cb69127d 0x272a0b2c981000e) (w 0x27a0b5ca2313b6 0x14846aa418589ca 0x78e5258710838f 0x5b20f5c4571265)) (q (w 0x27a048c55f0122 0x77404f416d844e 0x7d615f82d883bb 0xb9a0fec0ff0cbd) (w 0x115424c42119a5a 0x86e35e84c70742 0x47c02685350971 0x1ab416b404d81fa))) (q (q (w 0x89634c809e8443 0x9bc091802b0a6d 0x1b6036809e844f 0x3ce26980f310e1) (w 0x1672111c223013d 0xaec4d682f103ee 0x1fc03780ac849b 0x3ec07882811166)) (q (w 0xd841268c3d05e2 0xb5c2ee82850b3a 0xb742e6871b10de 0x67c006870d0576) (w 0x2b60c6819d0332 0xce404080c10289 0x75416c40818462 0x2f7460740c18576)))) (q (q (q (w 0x14dc41a83f50556 0xbc4078868300ea 0xaec06083610c6e 0xe242e680ad001a) (w 0x21240ca88b28183 0x5140788284828b 0x3041c485cd0d06 0x7fc26d8a328183)) (q (w 0x372a0a2c65f0e26 0x3ec07888b309b6 0x644461886f028a 0x1734056818d0336) (w 0x15c46141458182 0x30402b424d8b9a 0xbc45d8882c80af 0x2040378361187a))) (q (q (w 0x228c441883500fe 0xaec07d80f100ae 0x9340ca85cd001a 0x63405680c1028a) (w 0x7fc025811880af 0x30402b865f0e26 0x6644474057831a 0x1bc437407f833a)) (q (w 0x20644788b30336 0x65400d806f10d9 0x48c07880810322 0x136c0c6811d04de) (w 0x2061948c0c8037 0x367c00d84db1c71 0x10a433785368037 0x3ec07881150576)))))) (q (q (q (q (q (w 0x48a00dc18d0036 0x6e0c6801b09b6 0x13645b5847312e9 0x228c4cd870f07b6) (w 0x6c02b81910332 0x215446240ad897e 0x171c37b803b038a 0x37405688b309b2)) (q (w 0x4c07880fb01ee 0x66445940ad81fe 0x162c29f40c1906a 0x5140568dca828b) (w 0x3dc07d80f10182 0x18d200dc01b031a 0x9ea00dc01b00ae 0xe4a02bc5710aee))) (q (q (w 0x1ccc6bf40ad801a 0xfec30a83910183 0x1f7c00683f507de 0x1cc4096419b8a6e) (w 0x9361bd8044825b 0x32ea127c5ed0611 0x1ae411e406f80de 0x4f635c813c847b)) (q (w 0x112083c29d020d 0x315c022425397b6 0x9b62f785e684bf 0xc9a13cc4c50675) (w 0x6f415c427b8d6e 0x25e2638096837b 0x3120b4c1690089 0xc9439640c5898e)))) (q (q (q (w 0xa1e328835a8503 0x1b1a145c4c30ca5 0x17dc23741f383e6 0xad62fb838c8547) (w 0xf215cc6bf0911 0x654273403d8d92 0x5ae35c816a859f 0xcd2169c8e90089)) (q (w 0x1a5418842ed8d72 0x60e2ba8182860b 0x722041c5f70105 0x68c0ae41c98d86) (w 0x68e0ca874482bb 0x692183c6c907f1 0x1adc07641a5848e 0x56c3798e2e81db))) (q (q (w 0x42d986c9084a 0x209c5ab84f1013e 0xa2c2db80b30fea 0x200c3f889cf19ae) (w 0x1ae42f784730986 0x27a000c3a1008a 0xa9404f40b38c06 0xa2e153809e848f)) (q (w 0x27a0ebc1d7013d 0x180404f41d583aa 0xa9e2ff809e854b 0x27a155c2ab013d) (w 0xa7c04f42a18542 0x85e10b809e853f 0x27a03ac075013d 0x76c04f407380e6))))) (w 0x85610a809e83b7 0x27a0fbc1f7013d 0x76404f41f983f2 0x3b3)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,55531176370198),(1,15089819494550180372486),(2,7181353014),(3,16979255381),(5,594278926820272588670769365125),(6,163),(7,119860593524869),(9,1753174),(10,119860593524871),(11,2150173131189928875084353894891550),(12,119860593524883),(13,12281348129),(16,31435650392710207727239200),(18,9297978754047796494389),(20,15385039450175134900229),(23,139100167577652),(24,77380661420844620061180066),(25,118211795525765),(29,14228578388),(30,124825760307798814113849423),(31,572010483016966175),(32,14563328084),(34,8322211925),(35,262464748901864310168371920935),(36,104465886683271),(38,972895729629585460),(41,309521885785499997353873653820),(43,1148549861341847756),(44,2292184664666116030829683314130976),(47,309520676712101926535529283616),(48,314470925711982442346092691487),(49,972878135564574833),(52,72543814110943728423280775),(53,1491011),(54,9195020328),(55,882795697455374469),(56,76473007537181201152524340),(57,9195003944),(58,9731907624),(59,1711436586065502237),(60,139649050722388),(61,15385147571205036466236),(63,86871888371745),(64,38388006855146405640773652),(65,309519165702432890983998341188),(66,6936754982421794078853),(68,15101288663),(69,67),(71,389300641935232441916208542080267184160785),(72,708140088780875086135868735505),(74,563012082607071317),(75,12101532540046731223110),(77,345764107516461582118808967110381446242440),(78,633901168511330271976549449943),(79,1376296),(80,1031428780554108980),(81,1842034377115516977),(82,123315119551120690450546719),(83,4685909891720541560860),(84,15237582624166152552510),(85,1031443076353794181),(86,108311694327940),(87,5172640919134868678665749400928412),(88,35063018169880802087903252),(89,16175145000),(91,1139542662220480596),(93,2292169806060655839928289352605728),(94,118211795673222),(95,10404368998033204142103),(96,16980517079),(98,4169419077552741957661),(99,123705595445384),(100,12986944727638753320991),(101,37783101282031965873807442),(102,76775681921120307311411374),(105,16912449588),(109,99139259521504867735240772),(112,1612358493171105879),(116,1585320401457315857),(117,65289926922153753148399701),(118,6567603902323207405620),(121,1761427),(128,4686036006804832878640),(129,69826572460119),(130,7708187196958725059795520710180941),(131,139103321686044),(132,139102651064477),(133,115154538272372861508034641),(135,1873566172046991377),(136,4685981957011295223839),(137,8117540287061985345588),(141,517249969260282588895380411470059869159468),(146,4612194980717128253469),(147,4482704705576210023342435077455894),(150,140203840512219),(151,1139540462862303411),(152,38388006967745192753856543),(153,15237582624166152486950),(154,37783470270965980770877486),(156,9371806272641328963731),(157,118757323243553),(158,1711436583985127484),(159,2576145825548291041500835164323872),(160,118761551708365),(161,972894626695389236),(162,123155906691105),(164,15385156547615750807578),(165,131951059804241),(167,1135023664799686749),(168,309511609325593316669022961676),(169,76170591758970140204089500),(170,1135012122142801973),(173,195720318328917),(174,631416521395993790662394912820),(175,66797837569716715063312415),(176,9298113876332685008950),(177,7822239228153448603702),(178,1144053407936053374),(180,3210116303932994347037),(181,126035128867282862048190532),(182,1044931881580167208),(184,170158797658472577358491870530887147896836),(185,16913277052),(190,1720444885033271351),(191,15237479032577959059494),(192,57430950143215849929097358),(193,77077876423980773209792669),(194,16980516904),(195,309520072839514951176740634656),(197,1918587496001439842308),(199,8377269068686498840683173393252374),(201,1148555357825917087),(203,1540300897656701015),(205,80273342496892),(209,314474553264290106820507459601),(210,2211045120312826832450082897870897),(217,1585320401323098129),(218,945894395627069980082441093214),(219,572025879736918086),(220,16175079639),(221,314474553264177512983009214495),(222,990910679572848774),(223,1032507282617142326724381155388),(224,886464204399440706058775552068),(225,14647097636781151133702),(227,172883050861806457100675712488001159561236),(228,115465624213973144286511174),(230,4685981957011764863014),(231,1657456611449176161),(232,123157516910633),(233,10773348923201055662084),(234,95118829191208),(235,95118829854760),(236,125905692565544),(237,90718635196456),(238,125905154768936),(240,95118292983860),(241,2576168112700828914875934930763838),(242,8560320682279919001733),(243,125905155432500),(244,314470926117864860111369420862),(245,1657386792527921169),(247,12987070831177165807648),(249,31435687268183407082266631),(250,11007057972),(251,100617059360808),(252,96218475716648),(254,118209782341684),(255,95668787273862),(256,100067236438150),(258,2292184663456931943283924251574304),(259,140204578144308),(260,959349742952816692),(261,21103847472407261399617609205822292023),(263,87421308928054),(264,108505446021267780706549782),(265,454914145738465321),(266,128104312938536),(267,128104984256552),(269,30528956027997583424258065),(272,16845865012),(273,1044926384022028328),(274,15369699368),(275,1080982668898992274),(276,623994323909329235074583462020),(277,1139529467276009619),(278,131955892150417),(281,279807395833728110513388732462),(282,4612194980717128245333),(283,125358621474948),(284,59156568563266547544185103954687098884),(285,578500629091714717540809447373010123718722),(286,12544348970109601751108),(287,102266259734690),(289,107598678058756990325628973),(290,100066161762334),(291,97318390079528),(292,138552828133500),(293,9298239946887493591127),(294,572010484829167686),(295,1612350795784314959),(297,549486988999696413),(299,990910679572848773),(300,15101239420),(303,572004987136565279),(304,34156249986663390040768556),(306,13577312602188096593959),(308,10671497351),(309,1153061709319733421),(310,486444291402162261),(311,14496825479),(313,12987016787982040137816),(314,105016045478050),(316,436896997912608790),(317,1711436586065633325),(318,1531277205459083284),(319,7969961830873016877108),(320,11946401853),(321,1076464776828543126),(322,12282150964),(323,4686022491058148401199),(324,1148549861475803295),(325,132503030833192),(331,1843241),(334,16980386007),(335,97318524297256),(336,132503030849576),(337,4612194980717195272240),(338,15638241320),(339,132506789388328),(340,999917878961684563),(341,132503030603816),(342,122060220833975),(346,15385147569556373020732),(347,126035017979635242799374362),(348,508967237810823213),(349,12282388532),(350,12550823988),(351,12013690932),(354,837769598262722613),(355,8458074321168365901035524510482484),(356,12618126937555850543126),(359,11806488226453222842385),(360,309512818362206001125912772628),(361,3579091736499086393382),(362,103366039732276),(363,12617924660),(364,11946721332),(365,12617809972),(372,314474552489441284032781615133),(373,572010482547023901),(374,114860497212371975826743373),(375,9445881502405955821775),(384,463021614547717266309927780396),(385,31435797966662248050589704),(386,108208269694890482143658054),(387,8377363106486779382922672066707496),(389,1720444885033213983),(391,35063018147363904603947076),(393,16175112405),(411,1139514621251829917),(412,103915459944500),(414,139100905775156),(416,860291444220592181),(420,1819512527802261548),(422,1540282755513507922),(427,6715326464904091328566),(430,314470925711955414149580980255),(432,1148522920622260386),(433,1148522919883980959),(434,860288145685758111),(437,990910679572586548),(438,945856537733341331),(439,107598235323386772274356229),(440,1144019320927690903),(441,4612194980716792709205),(442,17114603736),(444,1616862093603905637),(449,1139533865390080096),(450,1031444175261311109),(453,139098758209588),(455,32039670540121858879045636),(458,896305396087570564),(459,950348591616016516),(468,1720444884563640379),(469,54504919637412299927881261193955508294),(470,4686035998008136106015),(471,1139528367697264668),(473,59485244981181348125948715801910919212),(474,116561924366468),(475,314470019017617729175188406303),(476,77075441242078467832651828),(478,126034354072506568855429156),(485,122060220833927),(486,314470926191642827008533577776),(487,13826056326),(491,15101288661),(493,16912449632),(495,959367336481136753),(497,118207835955252),(501,15053020595190753755202),(506,932334193106534532),(509,986377388634980484),(510,1657386792662114321),(511,1026939476591665284),(514,139102516387892),(515,309522188459762320574771576876),(516,4169401061505098842134),(517,4169401057653117149206),(518,508960090045538326),(519,1144037465621373086),(520,104465886863507),(521,126035128889807458127020068),(522,196819964174423),(524,116011228913830),(527,125732454690528032794992708),(528,131949851967584),(529,32039855016569794759639046),(531,783716505988866100),(532,1974497),(534,972895727079120979),(535,1612344197774762025),(537,125358553669749),(539,118208037265521),(542,4685981957011764985887),(543,63309635595834689328913831062437380181),(552,20771540443746541889260902150129844241),(556,34156213156237184156237841),(557,8892344075504718643407),(562,15385147569556373020724),(563,2924897),(565,38387896309796549945917471),(566,77077249221180266913390742),(571,1148557008100360354),(578,3023169),(582,2576145823432560149684795973550112),(584,12544200349672429617172),(585,314470019017617731374748778528),(586,31058303747765227584516242139153708494765559291910),(587,2048751176628746425861783922286597),(588,2352999702199755993894608833871892),(589,1008926177124515936),(592,16980386005),(596,12617996333166656798742),(597,1540347076943732758),(599,9408812373322977894598),(603,1139542661952872654),(606,972895727750733960),(612,4686036006804832895036),(623,102762974739760578751537172),(624,4686036006804833157180),(628,15385107028362559897677),(629,563012082606833681),(630,4612194980716792545333),(631,7010478906672111837326),(633,12544308435513730375700),(635,1612349146718290007),(638,309520072249205631669158510624),(650,77380661434346622783094836),(653,21103786620225480697445307646606786604),(654,954848891298807869),(655,1603350194404761668),(657,37783433390982036238041117),(658,104465886789684),(659,118757927297160),(660,120960776315027),(661,1612353545368780879),(662,140202431152343),(663,170160791926406762045179126039183645704224),(667,131951194325124),(675,15237582613719718486078),(682,12617965620),(684,1049457474729033893),(688,999920074226901139),(689,2555846082366163931527589801771038),(690,130568600618777928190623764),(695,4624780614351996501172891276730450),(700,314474553264204520835401515040),(702,14647106643980540108804),(703,7261414632850847524486697215164482),(704,1819524075560099884),(705,1612358493171130438),(707,125358822826131),(717,2353026940507877405001654595010628),(718,851275997957562420),(719,9408663731992735826082),(720,1031427677754368052),(721,15089914065744040394769),(724,123709823819986),(725,1720444884832075831),(730,972878135564689544),(735,8597155632980245839924),(737,37480722248663321169739820),(738,292183169117072673797705351199),(739,12282265652),(740,9445872508401176215765),(741,13134550210374361849892),(743,1144046804959764569),(749,1080982668496216176),(750,11946795060),(751,15237582624166152749094),(752,13208377720715113586735),(753,1860056472676393022),(756,314470925711982440147069435935),(764,1135012121404473396),(765,1139514621251829812),(772,14020088509750999482428),(773,59489890207579535273268610724471832592),(775,138551150108828),(777,14020097521898996146268),(787,927850937397469334),(788,272378244330078866032745299990),(789,1008924524165496928),(791,309517654545131346151762182204),(793,9372080965826292457557),(794,139650258878516),(796,9371513496330056687701),(798,1080994217999302828),(799,824254400864469151),(806,76776087731462880390332470),(812,1531279404482338836),(814,131957436039342),(815,100617059221556),(818,4686036006804832895024),(819,122060220833942),(820,1720444885033427006),(826,122060220833998),(827,126035128817741066922393660),(828,124807187562548),(829,8377088297701922511241838007615575),(830,15235055668),(836,846764701413228637),(838,292183169117072673797705031702),(841,4612122919274195607581),(847,240188176162233725027256369174),(849,257518127749493421502366007327),(851,108505593847455487841943602),(852,1031424931592904756),(858,14295498902),(872,140202229071968),(884,1139536612020846646),(887,1135030266232430748),(890,4422070426331175033218964986585169),(891,125906363392052),(894,1711436585126035516),(895,12101573067495709474884),(896,3991994021096120019966267263475199577014976516),(899,1711436585126035509),(905,100616455241780),(906,945851479941213921694813511790),(907,12617670708),(908,12617969311018801094663),(911,9334777667152326852638),(914,139099228053556),(917,38386973837479377283309590),(922,100616186880052),(923,16845668404),(925,14161313844),(926,16980517077),(927,1769950938648330244),(929,102815344336948),(931,1823994134176776196),(932,1842008532686258180),(933,1032474637598514425730978979908),(934,119687567288493311217205314),(935,126035128795223068785541180),(936,7342628397935618048132),(937,8412395414831426732062),(938,1044961020786016308),(941,4848048050686262274704151574609952),(942,123709353640093),(943,3318025),(944,3350793),(945,1144031963700273247),(950,1022576255735541137062188507191),(952,77078245444448234050519202),(953,3726679203736405598293),(955,3350811),(956,38388006981251043833643039),(957,3547421),(959,309519165997544756919495245870),(960,85771571437601),(961,3547423),(962,3252517),(964,3350821),(966,3252519),(969,1008906931979157534),(971,4169401061505434837074),(972,1711436585663037499),(973,1819512527466643500),(974,1842030525603495980),(975,131955958874196),(977,7261652348774667755361664387317798),(978,38387674912839417496821815),(979,9371954918371362455710),(980,262463237744553761983627837444),(983,3449189),(984,1148536116775346326),(985,3252537),(986,14942340130748496445506),(993,3547457),(995,11990861078954968186946),(1001,126035018123768025208995866),(1003,14610298737421724516418),(1005,1026900988382969956),(1006,954843394345042004),(1008,1143994578694602878),(1013,29319845722928921511911455),(1015,972895731307823254),(1022,963850593599782998),(1023,309519165702428384635591819296),(1024,14020088509751603200059),(1025,1540279456911474710),(1031,3514721),(1032,139650191573033),(1037,3481957),(1040,257522056795323183440083599368),(1042,3449191),(1043,3481959),(1049,7261830582517546858164898899492887),(1050,1008886589873487968),(1053,208915598762037),(1054,3481969),(1058,124826092412252981700476978),(1062,13614228611633798488102),(1065,1657393389933207569),(1072,138548934582325),(1082,1855545176266440721),(1091,13577312602189103489072),(1096,4686036005155767066711),(1097,14020088513050473963580),(1098,17114734821),(1108,103367511405016791359152135),(1112,14020097521897922011165),(1133,17114833111),(1152,1144001726661034110),(1155,67103352950414751847989380),(1157,1139528367697477686),(1197,9408663734191759048854),(1199,118761551708229),(1206,122407650373614628820762655),(1207,14429716639),(1226,123157516910645),(1244,1540284405183602770),(1246,1157548814125170824),(1255,3416421),(1256,2353039321721917269672125079879748),(1257,3383639),(1260,1657386792662138897),(1261,3416445),(1262,3121505),(1272,3383679),(1273,3137917),(1274,314474553190408551085338230815),(1277,12617964806318856790047),(1278,3121521),(1280,140204713017564),(1282,13208400242012188352582),(1289,314473646385385897519372435488),(1291,132506722246872),(1293,1148518521434792086),(1294,17114734808),(1296,1148518522240098454),(1297,3416405),(1300,2393564522011669832017055712854048),(1301,240188780625111996147993804832),(1302,15827743316089871400992),(1314,87421711728776),(1315,999917878961823879),(1316,981897979001675909),(1322,15200554017583478210592),(1323,262470492037476332793191841836),(1327,104465886789779),(1328,972895731106570390),(1330,1139529467276443805),(1335,29319661241973535297241117),(1338,3514709),(1339,17114833128),(1343,3383655),(1344,2941285),(1347,972895729294246024),(1349,954846142989500446),(1358,118761685704840),(1359,1135023662652203097),(1363,954863183070961718),(1364,118761685516447),(1365,116560447045685),(1369,1900633),(1370,196819360079910),(1372,3449175),(1375,3449161),(1378,257520848090868998546271764488),(1380,10846928735012546469897),(1387,279805884528888652334325039112),(1391,2535603292888472296343975930331168),(1392,2535603292888472287334577115463712),(1393,140200014921887),(1401,1144032512986611838),(1402,2576168112700238546999185020272672),(1403,1144039658134085701),(1406,3514711),(1408,2535588435190149223542019976560672),(1409,103366625961301253502320695),(1411,100067437764742),(1412,14430150749),(1415,3514697),(1426,314474553264290112318736941094),(1427,14295908548),(1431,257520848017082022251299340296),(1432,17114833112),(1438,2292179711696774792755625400336416),(1440,34155881083315910609518624),(1446,141295700902000),(1451,3481929),(1458,1153061709319880894),(1461,38388006855147505152417814),(1462,15571017941),(1466,1711436586065690677),(1469,240188780625143531241661005846),(1478,1900759),(1479,936835043887792261),(1480,1900757),(1484,139650191573045),(1486,972864940753952904),(1489,1135007172124975158),(1493,118761551593565),(1497,11806425148020893155345),(1498,131953610063925),(1500,100616455241875),(1506,17181769941),(1507,1900769),(1508,120960776314949),(1512,10773132750418941878293),(1514,118761685950660),(1522,17181712599),(1526,2150128559605231334346751075393563),(1531,17181712597),(1532,139650795937950),(1533,1008893737839919200),(1534,13171538285660035973180),(1538,12138489082438096568358),(1544,272378243961112456061486678038),(1546,109413689344135),(1548,38387490355314592152240172),(1549,15385039471619571621970),(1555,118759538180231),(1557,4280059004100794302484),(1559,3726665689638652657686),(1560,14020097521899197399100),(1573,131955757547591),(1582,8855256897381701705751),(1584,1144019321397559454),(1588,13208400242012188352550),(1590,963870386419851397),(1596,7010555477762455486575),(1600,738667313830600773),(1606,38388006850629059836379167),(1613,14430150852),(1614,1720444884832100414),(1617,118757927297159),(1618,140204713033950),(1625,17181630677),(1633,215421516141055859897210675204),(1634,2576175540340474259280834415018016),(1635,314472436869243447634991497248),(1637,9445881521099331322062),(1639,1144052859925168341),(1643,13134604255219358924836),(1648,13577312605488242360361),(1652,14020088509750529458235),(1661,88521356574736),(1663,88512699531280),(1667,108312969494662),(1669,2292184663456931934276724996833312),(1670,972895727079120967),(1672,14093884494345342009403),(1677,4868370107317572902643869789896850),(1681,7261830582517546871675697781604358),(1683,1026939476592181380),(1684,25691666153878105062809606),(1687,122408425186410819356295234),(1688,119688342092277903713206338),(1690,14765711573),(1702,14295416968),(1704,9371648620262064889941),(1711,17114734824),(1714,1144052859925168344),(1715,140203907678424),(1717,13134644787616005505101),(1722,118760477474949),(1724,45339736182328940078284821),(1727,2097367),(1729,314474553190503138225203937360),(1733,16980386008),(1739,2072801),(1740,118761685704864),(1741,16980517093),(1748,999917878962176183),(1749,314470019017617729175188652064),(1750,2089185),(1754,100617260753055),(1765,118757994406021),(1766,2393564522011669832017055712542742),(1769,972895730301067430),(1773,16980517080),(1775,14496628759),(1777,1720444884227964990),(1782,12544240884268300673106),(1784,623994323909329218578687262853),(1791,3726638666391285432340),(1798,309520676712101926535528972310),(1808,13171538280711226884156),(1809,2097365),(1810,123709554925718),(1820,123709555138719),(1821,972895729294057607)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2753261 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x27a0efc1df013d 0x83404f42198432 0x7ee0fd809e841b 0x27a10fc21f013d) (w 0x80c0ff409f843a 0x87610182ae83ff 0x1752101c2030c09 0x2a042e542af83ba)) (q (w 0x285a184c5b3156a 0x1b5a188c0b309b6 0xc9e29b83158166 0x1f82198c0970afd) (w 0x1ff41e0824d1abe 0x2c9c3ee832709a6 0x14dc0598311106a 0xc9e0068397015a))) (q (q (w 0x84c3f088950fb5 0x1f741e08509049a 0x136c26c87fd106a 0xc9c29b819b09a6) (w 0x161219ac6d70667 0x6e448384b901f2 0xfec1ca83970a6e 0x6e6199800d07ea)) (q (w 0x84c21485091069 0x1f7450e81b90ffa 0xe5c056819b164e 0x1f6c1998327001a) (w 0x2b629b83350bfa 0xc1a0cdc0b30db1 0x7ec05641b98782 0x5ec19c8084860f)))) (q (q (q (w 0xee2042c17506c6 0x5ee0f087370326 0x64e14582a1047d 0x72643488290391) (w 0x2b20f0c5090e0d 0x1cc03682151772 0x48c02480ac842b 0x1fbc53086268093)) (q (w 0x1d4090432788fa 0x3ec07880ac8667 0x3d407780ac866b 0xcfe64084ea8677) (w 0x48c16d899102ae 0xbec03981db054a 0x220c4cc82f9171a 0x18ac4a18b8f194a))) (q (q (w 0x36a4218843b0872 0xd0e2bb84af14c2 0xd44c8839b09d5 0x220c5c681db054a) (w 0x1cc09181ab05f2 0x3fc3158943010e 0xf3c036811e810f 0x2cc44cc80870972)) (q (w 0x21e29683430936 0x3fc6d4846d0971 0xd0c04381d106b7 0x21c50e8996810f) (w 0xd0e25f8a1c810f 0x266427584371105 0xd0c4cb86d50e52 0x11f44ba89910742))))) (q (q (q (q (w 0x7fa1bdc4bf010e 0xa941b3871d148e 0x1b545c682f505e6 0xa945c6438981fe) (w 0x250c1c8c2fb071b 0x21c359837b0712 0xa945b64087897e 0xe2603a812286f7)) (q (w 0x80c27588830356 0x1b444c88343132e 0x89c04f4343897e 0x220c14681ab00ea) (w 0x2ad4429867303da 0x6fc30c88231072 0x25d40598281132e 0x287410143938bd6))) (q (q (w 0x127c35984810726 0x26441a1839b07ba 0x260c26189750da2 0x1221a1c4bf010e) (w 0x6f41b080f102b2 0xa142aa86f7184e 0x12615d85c70d52 0xc5c14086b30b7d)) (q (w 0xbf402481d0837b 0x25d44778343054a 0x12fc04389830986 0xc9a024c4bf0dae) (w 0x309c056408781fe 0xbc2193c6b30902 0x309c2fc860f03fe 0xbec4a182bb0aaa)))) (q (q (q (w 0x12fc17e86d50e52 0x2fb40a641ff8092 0x56c4c8414d8322 0x1ebc0ad42f1854a) (w 0x264430c86fd10ae 0x145c0ff84bf044a 0x56e02488a30652 0x7fc05984bf1acd)) (q (w 0xd0c0ad89968687 0xe0c2bd80ae82b7 0x122c1a1815b1332 0x7aa057c04911de) (w 0x56e0df88831072 0x8b64cb8619045a 0x2cc36889910652 0x228c25f8b91054a))) (q (q (w 0x2bc4ba81ff0092 0x17b44cb40af9186 0x17ac1128d671322 0x2be0ff84bf015e) (w 0x54a1c9c1db0b8d 0x54e598847d0a5a 0x6c21cac215023d 0xe5e08f811d00ea)) (q (w 0xa54180439982ce 0x17841a285050a32 0x17740768387049e 0x1acc3de882305ae) (w 0xbe46368237037e 0x6440b382dd069e 0x1062076c3290b66 0x75e2ac81d706c2)))))) (q (q (q (q (q (w 0x27c123829f0b3d 0x2ad40d881ed03ae 0x6fc03988230246 0x250c07d80f1015a) (w 0x54c4c1839901da 0x264436889970652 0xa9459885eb0166 0x264c47789591722)) (q (w 0x47a076c1671146 0x3b4057415380e6 0x2be25f804903fe 0xe8428b8e210a3d) (w 0x89459889911332 0x228c25f8343132e 0x2bc4ba81ff0092 0xca45988998815f))) (q (q (w 0x12445184bf015e 0x15040f687a28093 0x29fc4f881b50e2a 0x343405440af8c8a) (w 0x26420dac9f11bc6 0x191425f8415044a 0x75e53f80491336 0x27420cdc7330335)) (q (w 0x6dc30c83d507b2 0xa944c885b30d6e 0x198432287390db2 0x1244cd86f1097e) (w 0x93e2fe8d6483ff 0x265a180c5271185 0x26442648343862a 0x1244cd84bf044a)))) (q (q (q (w 0xd0a1ccc2fd064a 0xc941cc837d0202 0x8944c880491336 0xff21a1c4bf05fa) (w 0xbdc44181ed109a 0x230c07b85b5034e 0x2644361834706aa 0x265c32285eb044a)) (q (w 0x1b5c024899b0336 0xbe44a183431332 0xff21ccc2fd097e 0x6344418bb3090a) (w 0x8944c885b5034e 0x266c0cd89970c8a 0x250c1a189990092 0xe6417e84bf05f2))) (q (q (w 0x7b46e98982874b 0x2a409981d70776 0x1b5c2f580491336 0xf040884133897e) (w 0x75e54e89828223 0x26441d288c30222 0x265c024899b044a 0xd0c4cc84bf0336)) (q (w 0xe9617e82f91286 0xe0466b83dd0ce1 0x205441b83a50596 0x17ac32283990266) (w 0x26640cd86d7132e 0x8944c883430d7e 0x12fc17e82f91286 0x260a099c0491336))))) (q (q (q (q (w 0x197c46180ff0222 0xaec024899b1b6a 0x66c2fd85548337 0x12fc47786d50e72) (w 0x47a0cdc6610092 0x76c16d42cb897e 0x260c31582ca8687 0x2b465188c30222)) (q (w 0xbec25f87170686 0x220c099819b1286 0x1244cd864513b2 0x84463442cb8be2) (w 0xb6404f82b303da 0x47c06e862b03b6 0x260c08883008423 0xb2c2fd829f0422))) (q (q (w 0x12fc47789d91106 0x266c1a886450d86 0xbec0ff89990092 0x17c4099819b1286) (w 0x1b8c119820a8423 0xea41ea83d90d1e 0x2a42f0852b0b56 0x84441b8a7f13e2)) (q (w 0x16cc0cd894306a2 0x191409986c312b2 0x2a62f880491336 0xe344cc8b910705) (w 0x15620cdc1ff054a 0x7fe36b85c7064e 0x338410e86f50361 0x8c41af8483081e)))) (q (q (q (w 0x1c425c84bb106e 0x1d44056865f015e 0x11407980ff0142 0x1bc40ff89750706) (w 0x1bdc127802f0246 0xbec4a186d70576 0x17c405489910336 0x4cc36184bf11de)) (q (w 0x1244cd86450cc2 0x1c6381849c805f 0x265c25f82fb0629 0x57c4c140a1805e) (w 0xa04461803304ae 0x23bc39a85c703fe 0xaec024899b097e 0x25d426181d68067))) (q (q (w 0x26644c886b70066 0x250c36b8ddb0bfa 0x4cc01789970142 0xb45ea402f897e) (w 0x2860ee82d8805b 0x1b417d8e3b1285 0x171a054c02f097e 0xac03981d105fa)) (q (w 0x2a401780f3015a 0x25d41278b908057 0x12425f86f10986 0x12601589911306) (w 0xbf4054c6f703fd 0x1244cc8383097e 0x1260e8802b1322 0x388c5c887330405))))))) (q (q (q (q (q (q (w 0x16dc01583830267 0xbf4019415f8092 0xac4c184c312ea 0x1240af89990d6e) (w 0xffc4ba403383a2 0x1b403988350986 0xac4c1802f097e 0x12fc01982250066)) (q (w 0x7b441089748057 0xb0c10a82f51722 0x1b4039883501e2 0x17bc1e0802b00b6) (w 0xbc6ef8000805f 0x47a019c2251322 0x1261128991005e 0xf7c30c832502b5))) (q (q (w 0x4444cd80ed0da2 0x3dc05688c30726 0x265c02480fb01e2 0xcc4ba8b910166) (w 0xce11289910bde 0x31b43f884ab1a4d 0xbe40de822d037e 0x129401586d11722)) (q (w 0x17bc2db80331286 0x16aa024c66101ba 0x209c57e88670592 0x266c07086451052) (w 0x250c02483c10056 0x12606e85b30066 0x265c070c0b31721 0x120405640498092)))) (q (q (q (w 0x54c08f8d2700da 0x2e42024c9910092 0x12602480ed854a 0x1374289841f0ac5) (w 0x1864065846504da 0x1b5c0598997036e 0x17bc00083a101ca 0x264c4ac82251322)) (q (w 0xcc4a183c10056 0x1244ba8473008a 0xce019894305f2 0x1260b68b070445) (w 0x3dc07a8bfb03be 0x1a6c3318b748223 0xe6c2f28c1107c2 0x1bdc1118df103da))) (q (q (w 0x1b242528c6d03be 0x2d5c3f889db0782 0x37440187f5104e 0xbe4050415b8be2) (w 0x28607880c31286 0x250c11182f903b9 0x28405680fb00aa 0x266c44a899702b6)) (q (w 0x21a408888c30616 0x200c4c88afd054a 0xac06e81150002 0x11cc02284a50706) (w 0x28601984d912ea 0x16c1f2839b0ea9 0x17c435181ed0446 0x225417c899703ba))))) (q (q (q (q (w 0x26444cd8b57054a 0x27ec0008b6b0fea 0x1141e0802b01ca 0xcc26c897508e6) (w 0x27d40aa86888187 0x22544cd8bf90272 0x7dc1a38bb3132e 0x5a417a82f31146)) (q (w 0x20d444181450586 0xe0c08b806d00ea 0xa1419286b9094a 0x28446180c31286) (w 0xcc26c8975008a 0x20d41a38a5e81f7 0x63414681fb070e 0x3ec08c816d0446))) (q (q (w 0x250c1428325054a 0x11405088c30186 0x3ee01984d912ea 0x156c21184950e9d) (w 0x200c1a6813d01be 0x274c51189db1152 0xc9407d87bb0f7a 0xac4c98959050a)) (q (w 0x11435c84730d92 0x28401984d912ea 0x3ee46180c31286 0x8fa088c19102d1) (w 0xd8416082f703ee 0x76407d411592b6 0x11cc0dd899b022a 0xcc26c8975008a)))) (q (q (q (w 0x250c01586c90782 0x23bc05088c30186 0x45e3c5883281f7 0x205406c8a7f0e01) (w 0x7140ea85cb1bfe 0x5b206cc5ef0b66 0x348a09cc0b30516 0x144c4b6878f14fe)) (q (w 0x147c065826d102a 0x36409c89970c32 0x41d080e301be 0x3ec4c885ef005e) (w 0x250c0dd899b022a 0x23bc4ac88c30186 0xf04364802b1326 0x13644ba8473008a))) (q (q (w 0xc1a06cc0a10066 0x3ee5108a1b0586 0x174c15784170451 0x145c1b98991054a) (w 0x1ac416284271146 0x8bc4ba802b11de 0x4e44cb80110462 0xbe416a401180da)) (q (w 0x556152816d04a2 0xe8455a8a810a3d 0x265c00881551322 0x7b4100806d0272) (w 0x25d402284a50706 0x250c117803309b2 0x2cc145821e8023 0xc94013818a82ab)))))) (q (q (q (q (q (w 0x4f411e84df00ee 0x221c2b18649026a 0x2c0c38c89d903d6 0x276c4e9884105da) (w 0x1f2c3e48b0f1446 0x2e414d845707ce 0x1b403a88351106 0xac4c9895900b6)) (q (w 0x59c35c84730782 0x25d402285f101b2 0x13aa013c03309b2 0x264444180b98742) (w 0x88c04f82a5048e 0x440aa8997004e 0x11438680fb1286 0x28401984d912ea))) (q (q (w 0x1dc451402781b2 0xbe42f1842710a2 0x441a88155132e 0x1b7411788ef1286) (w 0x25d402280271336 0x2642008c03309b2 0x1ce436981b7054a 0x4f64cd8155132e)) (q (w 0xdb20aac5f11649 0x18c445185d30d5e 0xbc2e3899104a6 0x5544cb80b30272) (w 0x7ec41a8411068e 0x1b74008813d03da 0xf0436480271336 0x25d402284a50706)))) (q (q (q (w 0x4606c803309b2 0xafc11f81f90159 0x9e47782d9057a 0x9a017c1f70c7d) (w 0x44017894305f2 0xb62013c8ef01b2 0x6dc2b1413d857a 0xa8c136841f0a02)) (q (w 0xe8430c80cb08ca 0xa344cb89910b66 0x27c2f580b3054a 0x7d4056806d0446) (w 0xf04015899312b2 0x13644ba8473008a 0x9c06c81670066 0xd9417b415585f2))) (q (q (w 0x4401381551286 0x4606c80a111de 0xdc0008d291bfd 0xb0c0ec80ad1322) (w 0xbdc17a83650576 0x11cc01588ef1286 0x158a013c1c502ce 0xf840e08ded0802)) (q (w 0x29d458186dd0dbe 0x274c53f8845161e 0xc2440a881d05ca 0x17bc00083a10b96) (w 0xbe40ee89910b66 0x1b24015899312b2 0x11435c84730782 0x59c01984d912ea))))) (q (q (q (q (w 0x55600881c501b2 0x7646bc8dff1321 0x9c106802f03aa 0x440e281551286) (w 0xac47780d902ce 0xcc26c897508e6 0x29fc08b40118142 0x2054021873f0186)) (q (w 0x172c18480d11af2 0x16cc2f780011bfe 0x7140ed81df1322 0xf04364802b12b2) (w 0xcc26c897508e6 0x44039801d0142 0x16c460286fe804f 0x220c2e9839b08ae))) (q (q (w 0x7b4123825503ca 0xac152822302da 0x265c2f883c10d92 0x5c413640438272) (w 0x186406580e301be 0x265c02189910002 0x6ec4cd81150272 0xac4c988ef12b2)) (q (w 0x11cc02283c10d92 0x111c2b1401d803a 0x9b42cd85130a02 0x25640db86190196) (w 0x11cc1e0802b1326 0x17bc2d980450d72 0xbc11140cb8742 0x3460598139005f)))) (q (q (q (w 0x26441528043005d 0x230c06889970196 0x13644ba88ef003a 0x4403980a10066) (w 0x32c4c8401d804e 0x12405982a5132e 0x9c00e89430186 0x25d4008800900e6)) (q (w 0xbec008c03309b2 0x2e443978202803b 0xbf400840279c46 0x406e8284805f) (w 0x16dc008802712ea 0x145c6614033805e 0x84c000865906de 0x288c2d985f5008a))) (q (q (w 0x10e2178823139e 0x250c021802712e9 0x25642db802f0066 0xcd414240278022) (w 0x264400e89430dee 0x7600882fd004e 0x1c0c2388b6b1331 0x230c1b5855901ba)) (q (w 0x7fc2e385550c6a 0x388c5c884d90e6a 0x744cd802b11de 0xa140dd8792804f) (w 0x9c4ba804508e6 0x266c1e086c90056 0xbf400881d1003a 0x1d408c40118022)))))))) (q (q (q (q (q (q (q (w 0x8640fa80ac804f 0x1bf2017c06d00e6 0x2cc6af40338b76 0x18940e585c08087) (w 0x18945fe80a18d76 0x5b2061c6bb0656 0x7e4025823f03aa 0x5400c80ac8097)) (q (w 0x12c10f400f801e 0x6603980ac802b 0x96c0b6404b80da 0x85409040cb84aa) (w 0x7ec086871281a3 0x436008898281b3 0x109a051c0a307d5 0x91c04f411783aa))) (q (q (w 0x55607f85248273 0xa8400a801902d9 0x7d415384270e86 0x77416d401583ba) (w 0x45e08b83b88033 0x174a04fc1ed013d 0x6b4091415b8cf2 0x59e025812082bf)) (q (w 0x12a0b4c461001d 0x5aa077c12301de 0x1dc20b5c6170736 0x5c611783670506) (w 0x4de2ba813702b9 0x9fa0aec31f19d1 0x133469a8703009a 0x21e26680868317)))) (q (q (q (w 0x50623e84cd0281 0x253a0cdcd511301 0x12c08f41bd91b6 0x6fe26980f301fe) (w 0x6fc4a641c1837a 0x1620e0c5090382 0x160452b8d2f0c96 0x8fc38582410c2e)) (q (w 0x1ab416081f7066e 0xd2c1a382f305ee 0x12320e5c00d06a6 0x12c2da41d78a9e) (w 0x79626980f30342 0x34441b89d919fd 0x134c5c68645036a 0x146a0fbc14701fe))) (q (q (w 0x36ac190831903ae 0x7dc2a8803f0332 0xb74002850709f6 0x114c04584c7094a) (w 0xdfc07f81ca83af 0x141c27d84f903ae 0x131c25282dd000a 0xb740e084530116)) (q (w 0x52c60c8daa8397 0x6640d583210632 0x3442a88355007e 0x3fc0f28b8d1196) (w 0x70404581cb09a6 0xb7428384fb098e 0x75e17c81c08397 0x134c0b3c0f302cd))))) (q (q (q (q (w 0x12f20f2c1a101f2 0x6646d541f78342 0x12c0fb88b90aa2 0xbe426980f30c8a) (w 0x22e20fbc453098e 0x7dc1a8835503ca 0x72c5da81cb03ae 0x11143278daa8397)) (q (w 0x6140e541d78a9e 0x72c2f58b8c8397 0x7de01d8aaa8397 0x223a084c1090396) (w 0x4820e5c07f076e 0x11640e580f919f6 0x12ec3e480da8397 0x223c2c080f9036a))) (q (q (w 0x72c2a085511a5e 0x114c26383a10096 0x66c32280f30572 0xe3445288db0bda) (w 0x229c44d850709a6 0x36e0c2850b1156 0x36c01d82f902c5 0x36e27c8d350212)) (q (w 0x142401d82f902c1 0x1b4a084c0db1612 0x15442f4419b854a 0x25fc0cc82f90382) (w 0x26cc2298b09153e 0x23320e0c0db0212 0x4240a781c103ca 0xbca06dc0db1612)))) (q (q (q (w 0x341b2823f0582 0x7060598b8c8213 0x4fa06dc2fd01b6 0x4fe2fa829908a6) (w 0x7da0e5c4d31b31 0x2240b441e59a6a 0xbbc04e8cca8113 0x1cc4096856b0b4e)) (q (w 0x4b627c81e4813b 0x2bc0b4c8751105 0x1b0c54380ff0356 0x3cc02589950c8a) (w 0x264446d85ed1336 0x265c26982fd071a 0x30614e80db0182 0x2e3405980b9132d))) (q (q (w 0x26440e581ab1106 0xf6c17e8995071a 0x2e609680db0182 0x3e22e8463001d) (w 0x3061a883551171 0x48a04ec4cf0139 0x6b4079812d8096 0x2e426782fd0397)) (q (w 0x169c22d80888173 0x133c398856b013a 0xbe454e89428113 0xbf4079804b013b) (w 0xd5400b41f989a6 0xde426484e10a56 0x22ac45286c30b66 0x140428988a7115e)))))) (q (q (q (q (q (w 0xa741ed88610a2e 0x22417e8311071a 0x2e404581e503f2 0x5e06d84f9094a) (w 0xcca044cbf90681 0x19140f140b9835e 0x14244be40db8d86 0x11c0e441e39366)) (q (w 0x18cc4c041e58bbe 0x187413381e483f3 0x36ac403880f0dca 0x165c5098059040a) (w 0xd7402cc5ed0c8a 0x3411f41e58aa2 0x816006859c83f7 0xd92105c00d0bf5))) (q (q (w 0x34213420d801a 0x85600683628423 0x1d7210cc00d04e9 0x34018421d801a) (w 0x87e00684768063 0x52089c00d0225 0x3408b4015801a 0x64e0068192822f)) (q (w 0x2120bdc00d02f5 0x3408a4085801a 0x5c60068170822b 0xed2006c00d026d) (w 0x5b42ec8073019a 0x154403040cd83b2 0x13a452b40618332 0x75c34e88090ca2)))) (q (q (q (w 0x164c24983210632 0xfc1aa846b198e 0x1b0436181990aa2 0x153c2a2823a807f) (w 0x71c1d0839d101a 0x4de22985990932 0x144d7835101b5 0x11a002c6070c1a)) (q (w 0xbe463485830752 0x201c1488a7f13e2 0xae436185991a16 0x42c6c140478c8a) (w 0x186430986450d86 0x63451681c881b7 0x15043f781210776 0x912085c4d30cce))) (q (q (w 0x42c07c80ff00c2 0x22431e812e8217 0x305425b8bf9081e 0x2a1c3f78a6102f2) (w 0x3fc04380bd055a 0x42a043c47d14ca 0x21c5cc8bb508a6 0x3cc025838d002e)) (q (w 0x21e26986d70bd6 0x22e402380f90275 0x18417c8aa7128a 0xe3426984a5000a) (w 0x2a7422980f30096 0x11e079804b09a6 0x5c02381bf1731 0x11e26986d70bd6))))) (q (q (q (q (w 0xfc46580f9023d 0x269c4da897d098e 0x134c00b8087008e 0x3594079804b0116) (w 0x12c269809d09a6 0x257c276403f81e6 0xe34269894d128a 0x1ec41ad404788fa)) (q (w 0x21e23e84d301fe 0x134c59882f9008d 0x11e0438bb5010e 0x24fa044ca9d1289) (w 0x2a744a6409d8076 0xbe4044809d01d6 0x2cc4079804b071a 0x2a744a5408989a6))) (q (q (w 0x11c04480bd85f2 0x11e26980f30096 0xdcc4ba80871329 0xac4cb899107b6) (w 0x5c01f8b31008e 0x34d201fc38d09a6 0x134c5fb8047937a 0x13b2043c0f30096)) (q (w 0x2264d2898115ee 0x251442880ff015d 0x36c17c8c310d86 0x1aec2f883250112) (w 0x3cc025838d017a 0x134c6c5858907b6 0x5c01f8dad010e 0x80c36b401785fa)))) (q (q (q (w 0xa2c31880cc807f 0xbf40e04087845e 0x112452a4017802e 0x2774139403d807a) (w 0x1f1a044c5111162 0x19cc33883ab0c8e 0x26e03a809a815f 0x163c3cb807b1011)) (q (w 0x17d4562407b88a6 0x69c01340bd8782 0x19422a80bc819b 0x91c10a4065833e) (w 0x69c04980690312 0x14443498a2880d3 0x135c71c4093833a 0x48c078804a81b7))) (q (q (w 0x1e0c04740f1823a 0x323443585190526 0xd54185855d0ef2 0x24415b8a56811f) (w 0x146414782930f06 0x323443588630a0a 0xd5418587790dba 0x24619286bb032a)) (q (w 0x1aec196851115c1 0x22ac08188ae8217 0x223408188828243 0x2b5a097c8811112) (w 0x224450413b8a22 0x26d2044c98b131e 0xcb428882e900f6 0x1aec00b80890242))))))) (q (q (q (q (q (q (w 0x2284229810a82f3 0x2242a586dd1316 0x92a044c98f131a 0x5c044854b02f2) (w 0x626081879e8113 0x5c00981030021 0x17ac33d8806832b 0x4bc5c880f701d2)) (q (w 0x25f417c81a71296 0x152c00381951196 0x4c008812105d6 0x3dc1ca40e9802e) (w 0x253c5c881b105fa 0x3a40b284d905f2 0x1e2c0dc412f802e 0x1bfc011873f05fa))) (q (q (w 0x38c403880b157e 0x10242cb8ac501be 0x4bc0d38763119e 0xf0422985f105f2) (w 0x22c0c680e9136a 0x131400b80130022 0x3a600b80130022 0x4d430f81a50175)) (q (w 0x42c58085490dc2 0x1aec0bc851100be 0x114c2f88323024a 0x26d44db86c90782) (w 0x13140908089135e 0x4404580e90113 0x2ee00b818d0026 0x34607b82fd01a1)))) (q (q (q (w 0x3a600b81030025 0x17ac02d814b1589 0x252c5c885b50bb6 0x312c4be88cb05f2) (w 0x152c0c482eb01d2 0x5c00984c5000e 0x2b14068876281d3 0x253c5c8812300b6)) (q (w 0x114c2f884d905f2 0x3a44da81650782 0x5c00984c50242 0x5c0098121033a) (w 0x22c090819d0112 0x5c05d80130022 0xbe4711890a8113 0x2ee04480170e52))) (q (q (w 0x1c05d8e230075 0x5c00980890e52 0x34600b80128177 0x3a603a84d90245) (w 0x69441e82610ce1 0x203437086210c3e 0x4942cc810b1602 0x1ec2a18549033a)) (q (w 0x114c2f886bb0a22 0x251c4a5894d004a 0x1ac06884c505f2 0x54c07d40258176) (w 0x3741cb40fb81ee 0x136407d88cd0816 0x29bc04e808905fa 0xb7405d80d108a6))))) (q (q (q (q (w 0x20f405740fb804a 0x203430f81a5157e 0x183437085491016 0x17c04985991602) (w 0x1aec28887ff0216 0x1314537832301f6 0xf0436484530116 0x3ee0ce80d10be2)) (q (w 0xb0c39381711a35 0xda407b86ad0582 0x153446580f795c6 0x312c36480930a82) (w 0x34426280fb1366 0x2ec0448017004a 0x153407b888e804b 0xa6456440f78a82))) (q (q (w 0x1f5c05782650f1a 0x20340bf8abf107a 0x2b142cb88071016 0x114c262805f007a) (w 0xf62f883c10d92 0xf40c680630f01 0x53c286850909b2 0xbe444c80f700f6)) (q (w 0x229c26286bb064a 0x228445588ad1136 0x2ec0448017004a 0xf60d380e8804b) (w 0x9601280170219 0x2604467803d1119 0x17e250803a807b 0x18e2c48d9707b5)))) (q (q (q (w 0x1c3417c80ed0c99 0x253a044c3c10de2 0x224057c2f91b5a 0x1b74129893e8113) (w 0xa5c04480af05f2 0x5c009802500c6 0xf6c022805e8113 0x17e00b80130b12)) (q (w 0x2214057c1af0711 0x36c462855d0346 0x281205dc6c9036e 0x2844498799080e) (w 0x20dc4e789db14fe 0xa6c0f582a31072 0x16cc30c80af111a 0x8941ba80bb134a))) (q (q (w 0x1b2435d808b09aa 0x1dfa050c5f10782 0x1794295870704e2 0x1b8453f885b09ee) (w 0x1f8c53a869b0dbe 0x35c28b84f304a6 0xf042f880a10076 0x4c04583230d92)) (q (w 0x17c14b86bb002e 0x2da01dc0250112 0x17e2c483db008a 0x4a4014828f0f51) (w 0x218c2bc80df01c6 0x64404780910186 0x1b742ae830b06aa 0x2bc21088cb1112)))))) (q (q (q (q (q (w 0x269c191858901b6 0x16cc2f786bb0d92 0xa626d82251342 0x20446582891369) (w 0x11cc26180d70222 0x252c14b802912fa 0x4c01d805f05f2 0xa601280170116)) (q (w 0x942c4810707b5 0x6dc457403b8052 0x13541128375114a 0x17e00b88a10782) (w 0x37427580b910d9 0x89445280010742 0x228402f889f09b6 0x22ac012803b002e))) (q (q (w 0x9601282970052 0x13642b081a10259 0xa6299821f119e 0x40c20584090a82) (w 0xc410a88b88077 0x20dc335864316ca 0x28040c7826b0c2e 0x67c01e86e70e52)) (q (w 0x131417c803b0332 0xf042f8810308a6 0x153401440318a66 0x8c39f40298a82) (w 0x26e43c586ff08f6 0x202c4e981b9157e 0x2b142cb8039100e 0x131422985f10782)))) (q (q (q (w 0x8c0c686b48047 0xc406e82f90052 0x4c022808b0206 0xa600b810d004a) (w 0x684018c0ef0239 0x102c17c80228077 0xec46681990a9a 0x22c086802909b2)) (q (w 0xbf400b8013004a 0x4c02281f68053 0x1caa014c029002e 0x6ac06e84c50296) (w 0x12c09188cb023e 0x17245a682fd0076 0x25f4299879f0456 0x9401489971366))) (q (q (w 0xa600b8013008a 0x114014825903ed 0x1022014c0170026 0x27f40e740238046) (w 0x1924564403d9076 0x105455a860b07ce 0x215c4e98a7f157e 0x67c2c6870710a2)) (q (w 0x17e30c84530782 0x1ffa040c03b1189 0x1d343c6805f1756 0x16cc041839b073e) (w 0xc9404582250102 0x13642f8803d0782 0x5c009810d0a9a 0x4342628029004a))))) (q (q (q (q (w 0x8a02fc0170026 0x8e045819905f2 0x20a040c2250101 0x13e404085b31792) (w 0x1aec011807b0782 0xa40098025064a 0x136402f8017021a 0x5c0868013098a)) (q (w 0x52c5bd402385fa 0xc9c08f800b01ba 0x13e4294849d0096 0x153417c852f1296) (w 0x1aec01d88cb0332 0xc94364848b0f3e 0x131462580250052 0x5c08680130046))) (q (q (w 0x874012400b85fa 0xb34304400b8016 0x70c3f881f313b6 0x1aec2be8c2b095a) (w 0x8e36484730782 0x74c42d862103c1 0xc9413e82d114ea 0x1a6c1d9403b8a12)) (q (w 0x78437d815d0c42 0x1fc43fa89db104e 0xc3c1ce85f1064a 0x1e5c2a186bb08a6) (w 0x20ca025c50908e6 0x276c53f86fb0d36 0xe41f387cb0f92 0xec001804b1006)))) (q (q (q (w 0xfac3c2878d0046 0xe8c2a185490e9a 0x14241878797073a 0x131401e81f708e6) (w 0x1aec2f883c108a6 0x2c364808b064a 0x5c009810d0052 0x2c04a81f68007)) (q (w 0x5c08680030052 0x2c0fb400385fa 0x222467f80268047 0x200c06481b301ba) (w 0x130423987f11012 0x76419a8114804f 0x268415285d903be 0x7841cd86171bda))) (q (q (w 0x9c51189db0cee 0x9344da82f91296 0x78c01281471896 0x262c4be84c108e6) (w 0x1bc44cb8325002e 0xbf4001800b0052 0x37400089448007 0x136c0d6811d044a)) (q (w 0x6b426d80f08017 0x34401182f90016 0xc14b80250006 0x2e2a184fc8007) (w 0x2cc17c8b910139 0x7b463c40238006 0x16cc1e08c2f0c52 0x9e17d809c804b))))))))) (q (q (q (q (q (q (q (q (w 0x2b2011c2fd0045 0x209c2bf402987fe 0x29fc5ab83308073 0xb4a01dc5430a92) (w 0xbd410681ed0ec6 0x77c358833505e6 0xe6c30b85d90ba2 0x14244ed874f0e0e)) (q (w 0x122c0438045064a 0x9344a780030166 0x8c00b80130782 0x69c04d403d85f2) (w 0x2234084820d0556 0x200c0d9876301ba 0xf43f888091372 0x11cc4d2894f010e))) (q (q (w 0x11400180b30a12 0xbe400983c1049a 0x5c011848b0b12 0xf600180b31abe) (w 0x152431188230afd 0x1dcc31786770a86 0xf04126803d0742 0x22c0018661064a)) (q (w 0x4c022850908e6 0x8e17e8023002e 0x5c01183110219 0x8c08682970006) (w 0x13140154023802e 0x285c00b80130046 0xc0598023097e 0x3fc31a400385fa)))) (q (q (q (w 0xc0c58d7e802f 0xf600180d30047 0x12e00184d90151 0xbec02581031295) (w 0xb6a02fc0ed0e7a 0x2cc403c873b00e2 0x122c02f84d91c46 0x43202fc0030026)) (q (w 0xf4076805f052e 0x103201ec00301a6 0xc00b405f81ca 0x2b402b83ca802f) (w 0x2f202bc0f30282 0x16c0c681a106ae 0x1c6262811f023a 0x1ce203dc37b0025))) (q (q (w 0x32cc5b685fd00ae 0x122c02080130156 0x22e202bc03d0de2 0x20606e820f081a) (w 0x16c0c6813b1131 0x131408f811d00e2 0x1c622983c10bea 0x79c1d8873b164d)) (q (w 0x252c26c80710102 0x15c07682fb0626 0xf60018589007a 0x89403d84d50021) (w 0xa5c0e84057807a 0xf6025803d00ae 0x1b40b6813d0325 0x12e00182a703ba))))) (q (q (q (q (w 0x15e05680730091 0xa9c0ee81f50096 0x674662404b8006 0x13042a58351014e) (w 0x56a038c0450a12 0x7740b682510196 0x5ac2e9407b8006 0x11400940818baa)) (q (w 0x366c4be8b8d010f 0xc069803d054a 0xc06986e905f6 0x54049889e8113) (w 0x9c26283c10a96 0x2e34009803d1302 0x5600188950bfa 0x932025c2fb0095))) (q (q (w 0x54025894f0782 0x2e3400988950d92 0x24a00ac5fd0112 0x22ac025c0690a82) (w 0x88c13b81170562 0x232c19d816d00f6 0x1fac004806d0e72 0x312c02b86d308e6)) (q (w 0xa941c681f50026 0x1bc40f1858903ba 0x131c4a586cb0112 0xc01e801512fa) (w 0x9bc6e580ac80d3 0xbec03440898356 0x25ca00ac0151296 0x1a601e81030722)))) (q (q (q (w 0x260439482fb0335 0xc069803d00d2 0xac4025889e811f 0x88c45f8277022e) (w 0x17c545816d00f6 0x12fc004806d0782 0x8940fa80570026 0x16240ee82a5071a)) (q (w 0x5404786cb0cc2 0x260417d8003007a 0x2600a803d00d2 0x4a025c00305b5) (w 0x2417d8045071a 0x202433e808080d3 0x89425f84530b32 0x142400a81dd054a))) (q (q (w 0x1a417d80818006 0x10dc0a240098012 0x62034c58900fe 0x60403f40198006) (w 0x14402a821103f6 0x1ec111821904ee 0x7d402b806d02da 0x6340ee82a50032)) (q (w 0x2aa403440198006 0xe12028c18d09a6 0x340f3806f02f6 0xcec277400d8006) (w 0x85404c800d015a 0x9a42d08339040a 0xbec00c400d8006 0x89c39240098012)))))) (q (q (q (q (q (w 0x15440b1871f0006 0x6f4322813f1a16 0x114c01e8aa70cc2 0xa6407984d30be2) (w 0xc0048015071a 0xc5c02685a08033 0x1924323813515c2 0x58435c8d0b167a)) (q (w 0x24fc035801901a6 0x17c4229803d154e 0x541c6829909a6 0x5402880030012) (w 0x1924310811a8033 0x20246858b3d13b6 0x1ac04085990532 0x15242f88aa7128e))) (q (q (w 0xe7423987970a86 0x1ae44858161061e 0x114c00c8013008a 0x2401e893f002a) (w 0x2264006887880a3 0x22e4028819d033e 0x40c0b085c5129e 0x242c36484730782)) (q (w 0x24fc55380190026 0x2600a803d0012 0x36001833d0e71 0xb5a00ac00305b1) (w 0xc17f40198006 0x14600182ba807b 0xcf202ac0030579 0xc2e340578006)))) (q (q (q (w 0x1ee001820a80df 0xf8a03fc003040d 0xc37b40818006 0x2460018634811f) (w 0x145204ac0030e2d 0xc1c540998006 0x28600184048137 0xa12053c0030b7d)) (q (w 0xc11c40a98006 0x2de00180d28157 0x50a05cc0030e75 0xc10440bb8006) (w 0x30e00182c6817b 0x882064c00306d5 0xc02640cb8006 0x34600181da809b))) (q (q (w 0x44a00dc0030035 0xc0ea40d38006 0x36e00181fe81af 0x7d206fc00303f9) (w 0xc01740e38006 0x3a60018342805f 0x5ea076c00317a1 0xc06c40ef8006)) (q (w 0x216001808481b3 0x62a078c0030725 0xc0aa40f78006 0x3ee1528bc68007) (w 0xc6c07fc1290291 0x11d409587d2820f 0x42637185570a06 0x241c680fb0219))))) (q (q (q (q (w 0x3ea085c2fb01f7 0x240858943052e 0x2b7c18b80188013 0x2a619a80a881f7) (w 0x3442004c009011e 0x564091408f86b2 0x349c05d80e90217 0x2469a84cd08fa)) (q (w 0x3e46ba8d268223 0x2423e8c9b099a 0x45638680168227 0x5208bc0e90159) (w 0x1e1c055411b81a2 0x202434e8c1a8157 0x4862638af50b26 0x1d2c3a385b90155))) (q (q (w 0x33c02e89cf077a 0x86c597880901aa 0x142c35e84550366 0x1761d084c7033a) (w 0x12c18680d703f5 0x20607480ad0102 0x542055c0dd0121 0x1d2a03ec32f00fa)) (q (w 0x7ba094c3a70c36 0x3ea095cd6b08ce 0x4a07dc0510dba 0x1ecc01e412d8382) (w 0x35fc009403d9a62 0x4b6386812d0e72 0x4be09680230025 0x15c08b84d30099)))) (q (q (q (w 0x7c033409b8136 0xfa424883c5003f 0x1e6c1ce80970ebe 0x20f41d4866b0b86) (w 0x203451189f1157e 0xa5440488071016 0x342c2cc829b0522 0x26c452819d0a16)) (q (w 0x191426385f108a6 0x26744bb89a10d86 0x19e00481850de2 0x4a04bc0cb0e15) (w 0x2e72065c12d0136 0xd54090411781f2 0x222408b88cb0aa2 0x67402e850b005e))) (q (q (w 0x22ac2698b8d0bde 0x176361808b12fa 0x45c52b8107117d 0xa54412887f0a56) (w 0x7c443188650536 0x1b0c0e68de3079a 0xd4432285ed0b66 0x21fa083c50f09fe)) (q (w 0x3e408b81b510ea 0x41c03041218c8a 0x227c09088bf0aa2 0x1861a884530bda) (w 0x150407c82a90f49 0x75c6d5888f14ae 0x114c32285b303ca 0x63425e8068820f))))))) (q (q (q (q (q (q (w 0x98c03d406989a6 0x13e42858097020e 0x187430d86170d7a 0x131c1a88cc703d2) (w 0xa6c00f40978d86 0x342c5978137078a 0xfac3b080971682 0x7a430d81d7198e)) (q (w 0x18435e83a1098e 0x1b0c04586f106a2 0x7e22986450bda 0x274402c861b0079) (w 0x27435e83a1098e 0x2e340178069003e 0x17b42d9808b09a6 0x61402e84530c8a))) (q (q (w 0x1742f68453000a 0x4bc03381850e1a 0x16065812d0026 0x218c1df80ff14ad) (w 0x7e1a88de3087a 0x1e7407f8863011d 0x1914361801f014a 0x45c0da8168803f)) (q (w 0x19144c885f701f2 0x134056403d8012 0x218c64e404d81d2 0x98c00f86e30212) (w 0x230c026831700f6 0x7a430d861d007a 0x264c4ac899106a2 0x1ec040401f8012)))) (q (q (q (w 0x250c06c800301be 0xbc04d88a3003e 0x134c5c680f312ea 0x140c289970046) (w 0x19d2002c12d0026 0x349a00fcd350dde 0x8e004847d0996 0xb45b6810b014d)) (q (w 0x132c23e849d0046 0x34d437787a68047 0x7e386801f0226 0x7c5b68ddb0405) (w 0x2426580050046 0x8e0d0896e803f 0x131c28483ad1171 0x1ccc05b82fb013a))) (q (q (w 0x8c5c682031afe 0x14004870d002e 0x3e42164023803e 0x251445c80530a46) (w 0x131c05b8ba31132 0x1c341d680170012 0x27426380b70dba 0x10cc0a784d305f6)) (q (w 0x80c6bf8733016e 0x140118009171a 0x5c0e8401f803e 0x16002801f0e1a) (w 0x4a00fc2031719 0x3c40544005800a 0x13c1b880248047 0x85c03d811f01ba))))) (q (q (q (q (w 0x64113806d0bd6 0x1acc05c80ad1722 0x268424e85290192 0x151c40340258012) (w 0x67401284f90b26 0x614455879f06a2 0x1c3405b80a1098a 0x1425280870a96)) (q (w 0x6144be402585ba 0x129404380250492 0x1ccc5e24025800a 0x36a016c0b70166) (w 0xb44a5879f01e2 0x12940438025013a 0x3846674025800a 0xb601286f10e1a))) (q (q (w 0x2fa01ec0b31565 0xc740a480e50eee 0x193c60c84a907d6 0x22441e0819704f6) (w 0x1c44bb89790bde 0x276c55c880f020a 0x148c431886510d2 0x1b742a586c502fa)) (q (w 0x2421982dd00d6 0x25f201ec005007a 0x1b14016803d00e2 0x148a01ec025000a) (w 0x244a288990d6e 0x243b98944809b 0x13c00d80fa809f 0x130428484330a96)))) (q (q (q (w 0x3732029c009013a 0x1c3423985090156 0x1202cc54b0d8a 0x9401e802d00a6) (w 0x11c406e8126804b 0xb6251849f023e 0x9405b80090265 0x2240328878807b)) (q (w 0x2ec016404d809a 0x1bc61380db1a0e 0x161c02680510036 0x131417d800909b2) (w 0x94002854b0d8a 0x9a016c03d0dba 0x9a01ec4a5010e 0x6c02c404d8982))) (q (q (w 0x9c2848071009e 0x152c362803d009a 0x6e0168025000a 0x6a012c6b31a4d) (w 0x1200dc0050206 0x2682002c01b0022 0x4600480050852 0x13440d480f902cd)) (q (w 0xa5c26881ca8037 0xfac3c480ec805b 0x335c6b58243029a 0x155c19486b70b66) (w 0x37c6308080807b 0x12001c0d90006 0x10ac01e404d8852 0x1ebc1c3817d0b56)))))) (q (q (q (q (q (w 0x215c3e1877b13e2 0xe84618885d10a2 0xa1c023897d0a2e 0x252c0c883550652) (w 0xc01788cb1156 0x259c386801b005a 0x133c36b8be5134e 0xa740b986b70dba)) (q (w 0x1414b898b0bde 0xc2001c04d0022 0xa2018c1a909ae 0x48c137811d017a) (w 0xa600484d70352 0x2ad201ec001117d 0x417182df0d4e 0x12c2027c4730b66))) (q (q (w 0x34c2388c5d1896 0x219427c8ab90b52 0xca42ae830b0ef2 0xa435b88ab1196) (w 0x12940088259043a 0x135402680030d8a 0x38e44654029800a 0x130c02781bb1296)) (q (w 0x129400284db1896 0x4435e84730d8a 0xa44be80450dba 0x2512001c003009a) (w 0x7a2008c00905f6 0x1864194851d114e 0x27cc03b40298006 0x22944bb83510cd2)))) (q (q (q (w 0x2436e8003128a 0xc01484c8809b 0xbc023804d0182 0xa5c08a801b005a) (w 0x1b5c14e81730daa 0x132200dc005099e 0xa600186650702 0x6e045801b0025)) (q (w 0x1992016c37d0201 0x13e001838106ee 0x13c001802d0051 0xb618b81308053) (w 0x6bc00780750169 0x5bc1468885011a 0x6440728c8d059e 0x229446283290aba))) (q (q (w 0x6c10e83d70062 0x19a443587830f86 0xd4400284a102e6 0x251400880090006) (w 0x1284002400f8012 0xf6c014800e8023 0x3e00285890022 0x1d4a008c0630009)) (q (w 0x3894137807304be 0x25dc26d81ad02be 0xc6004801b000a 0xcec04a802d0079) (w 0x9bc03980dd015a 0x136c0d6815f1c4a 0x4400d8003000a 0x4401480308007))))) (q (q (q (q (w 0x6c00189448037 0x42001c009001e 0x44001804d0052 0xe0028297001e) (w 0x244028811b0669 0x1414b870d0006 0x6407480248007 0x4a41c740058012)) (q (w 0x166406a83c51012 0x3140588b410042 0xe842f686bd0a16 0x14f2007c453098e) (w 0x5040888d350a5a 0x344024401189b2 0x15241e380928033 0x1db42d183868037))) (q (q (w 0x15943f183490f86 0x1d24067827d00fa 0x114424b83eb0f6a 0xca4005850908e6) (w 0x19da005c6b7033a 0x12b43f889db0066 0x16cc07383c903e6 0x2232010c50908e6)) (q (w 0x22bc00d800b019a 0xdc036800b948a 0x3a404a8901015a 0x21c2d986cb135e) (w 0x11cc3f588cf134a 0x5940fc85cf1302 0x266c0598b8d1722 0x6e00480030622)))) (q (q (q (w 0x1154012c5ef0605 0x269402d8075111a 0x2a014c0090006 0x1fac46785b3135e) (w 0x6c18b802108e6 0x269404386cb0b9e 0x2e340b281f90052 0x266c0598b911302)) (q (w 0x2e00480030622 0x2c19d80f50031 0x11cc3f588cf0052 0x2e444c0816503f2) (w 0x266c5c685cf0026 0x253c03583110166 0x134c08f400b8006 0x6e5c6802f0033))) (q (q (w 0x8607b80470e71 0x2232006c15f0019 0xa7405789b709d6 0x34457800f1336) (w 0x634010898115ee 0x6c57980e90246 0x2e346bf84d3005e 0x26d44d289af0026)) (q (w 0x2602006c0090006 0x1faa007c0031a9a 0x266c46784c103f2 0x1c24580c7148a) (w 0x1bf2003c00308e6 0x22bc28b8329087e 0x1af40438619000e 0x17b42d9894f001e)))))))) (q (q (q (q (q (w 0x3425289a5136a 0x1e00480030016 0x12742d287030e71 0x48c05c804b0daa) (w 0xc4c0807909b2 0x269400380dd0002 0xc004800b001a 0x21c57b84ea800f)) (q (w 0xbc4468b911302 0x34252800700ea 0xc4d2800b136a 0x10408f40078012) (w 0x22fc522889e8017 0x25dc25f805f024a 0x1b5c04e897d0492 0x742528b9114ee))) (q (q (w 0x28aa006c0091b5a 0xc5c2a0840905c2 0x1314229804b0132 0x1d6c390400f8536) (w 0x3c06b82150e46 0x4640d3887f0536 0x1ca4373819d08a6 0x291444f81250492)) (q (w 0x10c4be805f117e 0x25dc6d6801d098a 0x2740048d4d094a 0x2c00685eb1a9a) (w 0x4a005c0070086 0x13645988dad0022 0x1c9c377865c801b 0x3e03f860f0192)))) (q (q (q (w 0x15040d0833b02ea 0x268402f8409118a 0x240c680dd128a 0x1fd420980388023) (w 0x383409588030fe2 0x2e40e284c504f2 0x1ac636823708e2 0x16cc36484a501ba)) (q (w 0x3a00dc0090006 0x68419d817502ee 0x17ac00d8010801f 0x740c683171722) (w 0x36b426c8b31001e 0x2cc409180b7001a 0x1c02184d9000a 0x55c19f887e800b))) (q (q (w 0x360048977086e 0x6c41a282010271 0x5402a800d0c1e 0x2b407480d10246) (w 0x3cc07e80f9016e 0x36b4009804111b6 0x10c005800512fa 0x146a6400d800e)) (q (w 0x3e00c8012800b 0x1d340ce857d0d3d 0x29141d1839d114a 0x1e5c22988c5061e) (w 0x26744a289a10fd6 0x114284847300d6 0xec3b940118012 0x312c3f187e90bde))))) (q (q (w 0x10cc00882351bda 0x11423984c30a12 0x2c00784a5003a 0x1c6d6804300d6) (w 0x2e0048003000a 0x2640ce85410811 0x129402b83af0e52 0x60c0778a48801f)) (q (w 0x227c01a80850342 0x2dc04181250736 0x2a2c07480d1001e 0xf04262840d117e) (w 0x25f44ba89770b66 0x1c6d68043001a 0x2400580dd000a 0x1b))))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,55531176370198),(1,127),(2,117110203285544),(3,17047142440),(4,229),(5,100065625571368),(6,100064685621288),(9,1753174),(10,1458340),(11,17047412919),(15,131956697915433),(17,1499176),(18,3726656681889508229128),(19,14227767337),(21,15033172057),(23,15637487656),(31,131956697923625),(33,17114734632),(40,1499315),(53,1491011),(54,9195020328),(55,1499300),(57,9195003944),(58,9731907624),(60,139649050722388),(67,14362312789),(74,1540243),(79,792723703497818151),(81,279806488733480985624857493553),(86,9798992004),(91,2064508),(97,1032479775533247790653750550596),(104,11074052136),(113,1343635),(116,12617556008),(117,65289926922153753148399701),(121,1761427),(134,15034138720),(135,1873566172046991377),(165,131951059804241),(195,309520072839514951176740634656),(265,454914145738465321),(266,140200551743647),(282,4612194980717128245333),(331,1843241),(346,15385147569556373020732),(376,107602995137306041801941032),(386,108208269694890482143658054),(391,35063018147363904603947076),(413,10671546500),(441,4612194980716792709205),(521,126035128889807458127020068),(527,125732454690528032794992708),(528,131949851967584),(537,125358553669749),(661,1612353545368780879),(695,4624780614351996501172891276730450),(796,9371513496330056687701),(838,292183169117072673797705031702),(971,4169401061505434837074),(993,3547457),(1024,14020088509751603200059),(1025,1540279456911474710),(1032,139650191573033),(1037,3481957),(1043,3481959),(1133,17114833111),(1261,3416445),(1294,17114734808),(1339,17114833128),(1343,3383655),(1387,279805884528888652334325039112),(1392,2535603292888472287334577115463712),(1393,140200014921887),(1478,1900759),(1480,1900757),(1727,2097367),(1750,2089185)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2753261 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (q (q (w 0xe1c146809f05cd 0xd3c06187bd0f56 0x232c1d084c70d96 0xc4d084211296) (w 0x14ac051400f8012 0x1b843e18a7f070e 0x204c403869b0dbe 0xd3c0c3859915c2)) (q (w 0x1b2c263850908a6 0x26744a28991118a 0x28a008c00900d6 0x216428085131002) (w 0xdcc20f834f070e 0x264c46187bd1036 0xad44a182f10056 0x441d080eb0c32))) (q (q (w 0x540c682b3001e 0x3a40688123062e 0x17ac05b80ad0866 0x134c07980fd01f2) (w 0x10c0358b8d11b6 0x37400280071b5a 0x3e004800d0016 0x600480011341)) (q (w 0x97437d82150609 0xd44ed8827062e 0x1fd42a080e901a2 0x1e5c19d839b0fe2) (w 0x231418783c11006 0x411a85f108a6 0x130c28484330d1a 0x43404386c908e6)))) (q (q (q (w 0x374006800f0026 0x36b402180050016 0x43a000c009000e 0x25dc43f85ef0826) (w 0x2682002c00912fa 0x2b5a005c009004a 0x17c444283c1033e 0x14284800b046a)) (q (w 0x12fc18b81c50296 0x38c009810d016e 0x2e4453b86d7012a 0x1d401780ad171a) (w 0x402d807300da 0x2400380431b5a 0x1617d80018046 0x1bc00080031021))) (q (q (w 0x2872003c00300f2 0x4013800709b2 0x2e26c803e800f 0x1c4be80010012) (w 0x1c330800a800f 0x401380090002 0x1400b894e800f 0x1cbc6bf400b8006)) (q (w 0x24000801f0016 0x266c31c82128017 0x1c00589a5131e 0xe00480030002) (w 0x25140288ae30add 0x2436484730982 0x4342848213000e 0xc00580870026))))) (w 0xa5c0008007000a 0x2 0x0 0x0))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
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
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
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
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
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
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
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
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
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
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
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
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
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
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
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
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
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
  have u60 := (R u124 Z3052 124)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2753261 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3746,(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z988 u115 115),(R u37 Z1907 37),(R u124 Z2688 124)⟩,⟨⟨Z287,Z3908,Z287,Z287⟩,(R u85 Z1167 85),(R u121 Z2100 121),Z2903⟩,⟨⟨Z550,Z4013,Z550,Z550⟩,Z1447,Z2335,Z3199⟩,⟨⟨Z771,Z4123,Z771,Z771⟩,(R u32 (R u28 Z1617 28) 32),Z2430,Z3463⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3784,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1038,(R u37 Z1960 37),Z2768⟩,⟨⟨Z344,Z3951,Z344,Z344⟩,Z1215,(R (R Z2168 u74 74) u122 122),(R u57 Z2926 57)⟩,⟨⟨(R (R u76 Z616 76) u92 92),Z4033,(R (R u76 Z616 76) u92 92),(R (R u76 Z616 76) u92 92)⟩,(R u32 Z1511 32),Z2361,(R Z3259 u123 123)⟩,⟨⟨(R u76 Z804 76),Z4144,(R u76 Z804 76),(R u76 Z804 76)⟩,(R u36 Z1726 36),Z2472,Z3563⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3831,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1076,Z2009,Z2804⟩,⟨⟨(R u65 Z443 65),Z3971,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u121 Z1274 121),Z2224,(R u57 Z2956 57)⟩,⟨⟨(R Z668 u69 69),Z4055,(R Z668 u69 69),(R Z668 u69 69)⟩,(R Z1547 u96 96),Z2382,Z3321⟩,⟨(R u85 (R u65 Z873 65) 85),(R u51 (R u36 Z1773 36) 51),Z2563,Z3618⟩⟩,⟨⟨⟨(R u36 Z154 36),Z3881,(R u36 Z154 36),(R u36 Z154 36)⟩,(R u85 Z1112 85),Z2051,Z2859⟩,⟨⟨Z528,Z3991,Z528,Z528⟩,(R u28 Z1347 28),(R u37 Z2290 37),(R u57 Z3112 57)⟩,⟨⟨(R Z720 u74 74),Z4092,(R Z720 u74 74),(R Z720 u74 74)⟩,Z1592,Z2404,Z3359⟩,⟨Z926,(R u36 Z1839 36),(R u51 Z2616 51),Z3680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3759,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u28 Z1000 28),(R u37 Z1915 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R Z296 u69 69),Z3914,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1171 85),Z2112,Z2909⟩,⟨⟨Z556,Z4017,Z556,Z556⟩,(R u85 Z1481 85),Z2341,(R Z3207 u122 122)⟩,⟨⟨Z775,Z4128,Z775,Z775⟩,Z1659,Z2435,Z3496⟩⟩,⟨⟨⟨Z61,Z3791,Z61,Z61⟩,(R u21 Z1044 21),(R u37 Z1971 37),Z2777⟩,⟨⟨Z386,Z3956,Z386,Z386⟩,Z1224,Z2192,(R u121 Z2939 121)⟩,⟨⟨Z621,Z4039,Z621,Z621⟩,(R u32 Z1516 32),Z2369,(R u124 Z3291 124)⟩,⟨⟨(R u76 Z810 76),Z4155,(R u76 Z810 76),(R u76 Z810 76)⟩,Z1732,Z2483,Z3569⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3854,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1081 21),Z2019,(R u51 Z2813 51)⟩,⟨⟨(R u65 Z450 65),Z3976,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1296,Z2250,(R u57 (R u51 Z3013 51) 57)⟩,⟨⟨Z677,Z4060,Z677,Z677⟩,(R u32 Z1554 32),Z2387,Z3327⟩,⟨Z899,(R u51 Z1785 51),Z2579,Z3652⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3885,(R u76 Z172 76),(R u76 Z172 76)⟩,(R u21 Z1132 21),(R Z2058 u100 100),Z2875⟩,⟨⟨(R Z533 u12 12),Z3997,(R Z533 u12 12),(R Z533 u12 12)⟩,Z1378,(R u101 Z2307 101),(R u121 Z3138 121)⟩,⟨⟨Z737,Z4096,Z737,Z737⟩,Z1598,Z2413,Z3424⟩,⟨Z932,(R u36 Z1844 36),(R u51 Z2620 51),Z3712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3763,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1021,(R u101 Z1934 101),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z309,Z3941,Z309,Z309⟩,(R u32 Z1191 32),Z2139,(R u57 Z2916 57)⟩,⟨⟨(R u76 Z596 76),Z4023,(R u76 Z596 76),(R u76 Z596 76)⟩,(R u85 Z1490 85),Z2345,(R Z3233 u64 64)⟩,⟨⟨(R u32 Z780 32),Z4133,(R u32 Z780 32),(R u32 Z780 32)⟩,(R u37 (R u1 Z1678 1) 37),Z2457,Z3506⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3817,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1062 85),(R u101 Z1985 101),Z2792⟩,⟨⟨Z402,Z3961,Z402,Z402⟩,(R Z1232 u96 96),Z2196,(R u121 Z2943 121)⟩,⟨⟨(R Z643 u5 5),Z4044,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1525,Z2373,(R u124 Z3296 124)⟩,⟨⟨(R Z827 u96 96),Z4161,(R Z827 u96 96),(R Z827 u96 96)⟩,Z1758,Z2488,Z3579⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3873,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1104 85),Z2026,(R u51 Z2824 51)⟩,⟨⟨Z469,Z3981,Z469,Z469⟩,Z1313,(R u76 Z2256 76),(R u124 (R (R Z3099 u122 122) u123 123) 124)⟩,⟨⟨Z697,Z4081,Z697,Z697⟩,(R u32 Z1560 32),Z2392,Z3333⟩,⟨Z904,(R (R Z1815 u100 100) u115 115),(R Z2588 u122 122),Z3658⟩⟩,⟨⟨⟨Z179,Z3898,Z179,Z179⟩,(R u21 Z1142 21),Z2064,(R Z2884 u64 64)⟩,⟨⟨(R u76 Z541 76),Z4001,(R u76 Z541 76),(R u76 Z541 76)⟩,(R (R Z1389 u92 92) u123 123),(R u101 Z2317 101),Z3158⟩,⟨⟨Z753,Z4102,Z753,Z753⟩,(R Z1602 u96 96),Z2420,Z3445⟩,⟨(R u51 Z954 51),(R u101 Z1891 101),(R u51 (R u36 Z2653 36) 51),Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3778,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1031,(R u101 Z1939 101),Z2764⟩,⟨⟨Z334,Z3945,Z334,Z334⟩,(R u32 Z1200 32),Z2143,(R u57 Z2922 57)⟩,⟨⟨(R (R u76 (R Z612 u74 74) 76) u92 92),Z4028,(R (R u76 (R Z612 u74 74) 76) u92 92),(R (R u76 (R Z612 u74 74) 76) u92 92)⟩,(R u32 Z1501 32),Z2349,Z3237⟩,⟨⟨(R u32 Z787 32),Z4139,(R u32 Z787 32),(R u32 Z787 32)⟩,(R u101 (R u65 Z1704 65) 101),(R Z2461 u64 64),Z3522⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3827,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1068 85),(R u101 Z1996 101),Z2798⟩,⟨⟨Z406,Z3965,Z406,Z406⟩,(R u57 Z1248 57),(R Z2220 u123 123),(R u57 Z2952 57)⟩,⟨⟨Z650,Z4049,Z650,Z650⟩,Z1543,Z2377,(R Z3314 u96 96)⟩,⟨(R u21 (R u1 Z847 1) 21),(R Z1762 u100 100),Z2548,Z3613⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3877,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1108 85),Z2031,Z2852⟩,⟨⟨Z479,Z3985,Z479,Z479⟩,(R (R (R Z1338 u74 74) u92 92) u122 122),(R u124 (R u76 Z2265 76) 124),(R u124 (R (R Z3104 u92 92) u122 122) 124)⟩,⟨⟨Z713,Z4085,Z713,Z713⟩,Z1569,Z2399,Z3341⟩,⟨Z922,(R u36 Z1823 36),(R Z2593 u122 122),Z3666⟩⟩,⟨⟨⟨Z247,Z3902,Z247,Z247⟩,(R u85 Z1157 85),(R u57 Z2076 57),Z2891⟩,⟨⟨(R u76 Z545 76),Z4007,(R u76 Z545 76),(R u76 Z545 76)⟩,(R u32 (R u28 Z1395 28) 32),Z2329,(R Z3180 u64 64)⟩,⟨⟨Z760,Z4118,Z760,Z760⟩,(R u32 Z1608 32),Z2426,Z3454⟩,⟨Z968,(R u101 Z1896 101),(R u36 Z2663 36),Z3724⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3752,(R u1 Z10 1),(R u1 Z10 1)⟩,Z989,(R u37 Z1908 37),(R u124 Z2691 124)⟩,⟨⟨Z288,Z3909,Z288,Z288⟩,(R u85 Z1168 85),(R u121 Z2102 121),Z2906⟩,⟨⟨Z551,Z4014,Z551,Z551⟩,(R u21 Z1449 21),Z2336,Z3200⟩,⟨⟨Z772,Z4124,Z772,Z772⟩,(R u32 (R u28 Z1618 28) 32),Z2431,Z3467⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3786,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1039 u92 92),(R u37 Z1961 37),Z2770⟩,⟨⟨(R Z349 u69 69),Z3952,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1218,(R (R Z2169 u74 74) u122 122),(R u57 Z2927 57)⟩,⟨⟨(R (R u76 (R Z617 u74 74) 76) u92 92),Z4034,(R (R u76 (R Z617 u74 74) 76) u92 92),(R (R u76 (R Z617 u74 74) 76) u92 92)⟩,(R u32 Z1512 32),Z2362,(R Z3260 u123 123)⟩,⟨⟨Z805,Z4146,Z805,Z805⟩,(R u36 Z1727 36),Z2475,Z3564⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3832,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1077 21),Z2011,Z2806⟩,⟨⟨(R u65 Z446 65),Z3972,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u121 Z1277 121),(R u36 Z2225 36),(R u57 (R u51 Z3010 51) 57)⟩,⟨⟨(R Z669 u69 69),Z4056,(R Z669 u69 69),(R Z669 u69 69)⟩,(R Z1548 u96 96),Z2383,Z3322⟩,⟨(R u85 (R u65 Z875 65) 85),(R u36 Z1774 36),Z2565,Z3619⟩⟩,⟨⟨⟨(R u36 Z157 36),Z3882,(R u36 Z157 36),(R u36 Z157 36)⟩,Z1129,Z2052,Z2862⟩,⟨⟨Z530,Z3992,Z530,Z530⟩,(R u28 Z1349 28),(R u37 Z2294 37),(R u57 Z3117 57)⟩,⟨⟨(R Z722 u74 74),Z4093,(R Z722 u74 74),(R Z722 u74 74)⟩,Z1595,Z2406,Z3412⟩,⟨Z927,(R u36 Z1840 36),(R u51 Z2617 51),Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3760,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1016,Z1931,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R Z298 u69 69),Z3916,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1180,Z2117,Z2910⟩,⟨⟨Z557,Z4018,Z557,Z557⟩,(R u85 Z1482 85),Z2342,(R Z3209 u122 122)⟩,⟨⟨Z776,Z4129,Z776,Z776⟩,(R u37 (R u1 Z1666 1) 37),Z2437,Z3500⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3792,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1046 21),(R u37 Z1972 37),Z2778⟩,⟨⟨Z397,Z3957,Z397,Z397⟩,Z1227,Z2193,(R u121 Z2940 121)⟩,⟨⟨Z622,Z4040,Z622,Z622⟩,Z1518,Z2370,Z3292⟩,⟨⟨(R u76 Z814 76),Z4158,(R u76 Z814 76),(R u76 Z814 76)⟩,Z1737,Z2484,Z3574⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3861,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1083 21),(R u36 Z2022 36),Z2814⟩,⟨⟨(R Z455 u74 74),Z3977,(R Z455 u74 74),(R Z455 u74 74)⟩,(R u28 Z1299 28),(R u124 Z2252 124),(R u57 (R u51 Z3014 51) 57)⟩,⟨⟨Z678,Z4061,Z678,Z678⟩,(R u32 Z1557 32),Z2388,Z3328⟩,⟨Z901,Z1809,Z2580,Z3653⟩⟩,⟨⟨⟨Z173,Z3886,Z173,Z173⟩,(R u21 Z1133 21),(R Z2060 u100 100),(R Z2880 u64 64)⟩,⟨⟨(R Z534 u12 12),Z3998,(R Z534 u12 12),(R Z534 u12 12)⟩,Z1379,(R u101 Z2310 101),(R u121 Z3143 121)⟩,⟨⟨Z747,Z4099,Z747,Z747⟩,Z1599,Z2414,Z3427⟩,⟨Z934,(R u37 (R Z1888 u5 5) 37),Z2647,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3764,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1022,(R u101 Z1935 101),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z331,Z3942,Z331,Z331⟩,(R u32 Z1196 32),Z2140,(R u57 Z2917 57)⟩,⟨⟨(R u76 Z598 76),Z4024,(R u76 Z598 76),(R u76 Z598 76)⟩,(R u85 Z1493 85),Z2346,(R Z3234 u64 64)⟩,⟨⟨Z781,Z4135,Z781,Z781⟩,(R u101 (R u65 Z1692 65) 101),(R Z2458 u64 64),Z3517⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3820,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1064 85),(R u101 Z1986 101),Z2794⟩,⟨⟨Z403,Z3962,Z403,Z403⟩,Z1235,Z2214,(R u121 Z2944 121)⟩,⟨⟨Z645,Z4045,Z645,Z645⟩,Z1532,Z2374,(R u124 Z3301 124)⟩,⟨⟨Z830,Z4163,Z830,Z830⟩,(R Z1759 u100 100),(R u57 (R u51 Z2490 51) 57),Z3583⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3874,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1105 85),(R u36 Z2028 36),Z2830⟩,⟨⟨Z476,Z3982,Z476,Z476⟩,Z1319,(R u124 (R u76 Z2259 76) 124),(R u124 (R (R (R Z3100 u92 92) u122 122) u123 123) 124)⟩,⟨⟨Z700,Z4082,Z700,Z700⟩,(R u32 Z1562 32),Z2394,Z3335⟩,⟨Z906,(R u36 Z1819 36),(R Z2589 u122 122),Z3661⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3899,(R u76 Z181 76),(R u76 Z181 76)⟩,(R u21 Z1144 21),(R u57 Z2067 57),(R Z2885 u64 64)⟩,⟨⟨(R u76 Z542 76),Z4002,(R u76 Z542 76),(R u76 Z542 76)⟩,(R (R Z1390 u92 92) u123 123),(R u101 Z2320 101),Z3166⟩,⟨⟨Z754,Z4114,Z754,Z754⟩,(R Z1603 u96 96),Z2421,Z3446⟩,⟨(R u51 Z956 51),(R u101 Z1892 101),(R u51 Z2654 51),Z3719⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3780,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1034,(R u101 Z1941 101),Z2765⟩,⟨⟨Z335,Z3947,Z335,Z335⟩,(R u32 Z1202 32),(R Z2164 u122 122),(R u57 Z2923 57)⟩,⟨⟨(R u76 (R Z613 u74 74) 76),Z4029,(R u76 (R Z613 u74 74) 76),(R u76 (R Z613 u74 74) 76)⟩,(R u32 Z1503 32),Z2353,Z3240⟩,⟨⟨(R u32 Z791 32),Z4140,(R u32 Z791 32),(R u32 Z791 32)⟩,Z1712,Z2462,Z3524⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3828,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1069 85),(R u101 Z1997 101),Z2799⟩,⟨⟨(R u1 Z408 1),Z3967,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u121 Z1265 121),(R Z2221 u123 123),(R u57 Z2953 57)⟩,⟨⟨Z651,Z4051,Z651,Z651⟩,Z1544,Z2378,Z3317⟩,⟨(R u21 (R u1 Z849 1) 21),Z1765,Z2553,Z3614⟩⟩,⟨⟨⟨Z141,Z3878,Z141,Z141⟩,(R u85 Z1109 85),Z2045,(R Z2853 u115 115)⟩,⟨⟨(R Z480 u12 12),Z3986,(R Z480 u12 12),(R Z480 u12 12)⟩,(R (R (R Z1340 u74 74) u92 92) u122 122),(R u124 (R u76 Z2268 76) 124),Z3105⟩,⟨⟨Z717,Z4086,Z717,Z717⟩,Z1571,Z2400,Z3352⟩,⟨Z923,(R u36 Z1824 36),(R u51 Z2601 51),Z3668⟩⟩,⟨⟨⟨Z258,Z3904,Z258,Z258⟩,(R u85 Z1158 85),(R u57 Z2080 57),Z2896⟩,⟨⟨(R u76 Z546 76),Z4008,(R u76 Z546 76),(R u76 Z546 76)⟩,(R u32 (R u28 Z1399 28) 32),Z2330,(R Z3181 u64 64)⟩,⟨⟨Z762,Z4119,Z762,Z762⟩,(R u32 Z1609 32),Z2427,Z3458⟩,⟨Z970,(R u101 Z1898 101),(R u36 Z2666 36),Z3735⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3756,(R u1 Z15 1),(R u1 Z15 1)⟩,Z992,(R u37 Z1911 37),(R (R Z2696 u100 100) u115 115)⟩,⟨⟨Z290,Z3910,Z290,Z290⟩,(R u85 Z1169 85),(R u121 Z2106 121),Z2907⟩,⟨⟨Z554,Z4015,Z554,Z554⟩,Z1470,Z2339,(R Z3205 u122 122)⟩,⟨⟨Z773,Z4125,Z773,Z773⟩,(R u32 (R u28 Z1623 28) 32),Z2432,Z3491⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3787,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1040 u92 92),(R u37 Z1969 37),Z2771⟩,⟨⟨(R Z352 u69 69),Z3953,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1220,Z2170,(R u57 Z2928 57)⟩,⟨⟨Z618,Z4036,Z618,Z618⟩,(R u32 Z1513 32),Z2367,(R Z3262 u123 123)⟩,⟨⟨Z807,Z4147,Z807,Z807⟩,(R u36 Z1728 36),Z2477,Z3566⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3833,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1079 21),(R u36 Z2016 36),(R u51 Z2811 51)⟩,⟨⟨(R u65 Z447 65),Z3973,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1282,(R u36 Z2228 36),(R u57 Z3011 57)⟩,⟨⟨(R Z670 u69 69),Z4057,(R Z670 u69 69),(R Z670 u69 69)⟩,(R Z1550 u96 96),Z2385,Z3323⟩,⟨Z883,(R u51 (R u36 Z1775 36) 51),Z2566,Z3620⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3883,(R u36 Z160 36),(R u36 Z160 36)⟩,(R u21 Z1130 21),Z2053,Z2869⟩,⟨⟨Z531,Z3995,Z531,Z531⟩,Z1355,Z2299,(R u57 Z3118 57)⟩,⟨⟨(R Z723 u74 74),Z4094,(R Z723 u74 74),(R Z723 u74 74)⟩,Z1596,Z2409,Z3415⟩,⟨Z928,(R u36 Z1842 36),(R u51 Z2618 51),Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3761,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1018,(R u101 Z1932 101),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z300,Z3917,Z300,Z300⟩,Z1182,Z2135,(R u57 Z2914 57)⟩,⟨⟨Z558,Z4020,Z558,Z558⟩,(R u85 Z1487 85),Z2343,Z3211⟩,⟨⟨Z777,Z4131,Z777,Z777⟩,(R u37 (R u1 Z1672 1) 37),Z2439,Z3501⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3810,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1974 37),Z2790⟩,⟨⟨Z400,Z3959,Z400,Z400⟩,(R Z1229 u96 96),Z2194,(R u121 Z2941 121)⟩,⟨⟨(R Z639 u5 5),Z4041,(R Z639 u5 5),(R Z639 u5 5)⟩,Z1519,Z2371,Z3293⟩,⟨⟨(R u76 Z816 76),Z4159,(R u76 Z816 76),(R u76 Z816 76)⟩,Z1755,Z2486,Z3577⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3866,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1085 21),(R u36 Z2023 36),Z2815⟩,⟨⟨Z465,Z3979,Z465,Z465⟩,(R u28 Z1300 28),(R u76 Z2253 76),(R u57 Z3015 57)⟩,⟨⟨Z694,Z4063,Z694,Z694⟩,(R u32 Z1558 32),Z2389,Z3330⟩,⟨Z902,(R Z1813 u100 100),Z2583,Z3654⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3896,(R u76 Z175 76),(R u76 Z175 76)⟩,(R u21 Z1140 21),(R Z2062 u100 100),(R Z2881 u64 64)⟩,⟨⟨(R Z536 u12 12),Z3999,(R Z536 u12 12),(R Z536 u12 12)⟩,Z1381,(R u101 Z2311 101),(R u121 Z3144 121)⟩,⟨⟨Z748,Z4100,Z748,Z748⟩,(R Z1600 u96 96),Z2415,Z3430⟩,⟨Z936,(R u101 Z1889 101),(R u51 Z2648 51),Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3775,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1025,(R u101 Z1936 101),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z332,Z3943,Z332,Z332⟩,(R u32 Z1197 32),Z2141,(R u57 Z2919 57)⟩,⟨⟨(R u76 Z600 76),Z4025,(R u76 Z600 76),(R u76 Z600 76)⟩,Z1496,Z2347,(R Z3235 u64 64)⟩,⟨⟨(R u32 Z785 32),Z4136,(R u32 Z785 32),(R u32 Z785 32)⟩,(R u101 (R u65 Z1698 65) 101),(R Z2459 u64 64),Z3519⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3823,(R Z87 u74 74),(R Z87 u74 74)⟩,(R u85 Z1065 85),(R u101 Z1987 101),Z2796⟩,⟨⟨Z404,Z3963,Z404,Z404⟩,(R u57 Z1239 57),(R Z2217 u123 123),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z647,Z4046,Z647,Z647⟩,Z1533,Z2375,(R u124 Z3302 124)⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4164,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,(R Z1760 u100 100),(R Z2537 u115 115),Z3591⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3875,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1106 85),(R u36 Z2029 36),Z2841⟩,⟨⟨Z477,Z3983,Z477,Z477⟩,(R (R Z1336 u92 92) u122 122),(R u124 Z2261 124),(R u124 (R (R (R Z3101 u92 92) u122 122) u123 123) 124)⟩,⟨⟨Z701,Z4083,Z701,Z701⟩,(R u32 Z1563 32),Z2395,Z3337⟩,⟨Z920,(R u36 Z1820 36),(R Z2591 u122 122),Z3663⟩⟩,⟨⟨⟨(R u76 Z184 76),Z3900,(R u76 Z184 76),(R u76 Z184 76)⟩,(R u21 Z1145 21),(R u57 Z2070 57),Z2886⟩,⟨⟨(R u76 Z543 76),Z4005,(R u76 Z543 76),(R u76 Z543 76)⟩,(R (R Z1391 u92 92) u123 123),(R u101 Z2322 101),Z3168⟩,⟨⟨Z756,Z4115,Z756,Z756⟩,(R Z1604 u96 96),Z2424,Z3447⟩,⟨Z957,(R u101 Z1894 101),(R u51 (R u36 Z2657 36) 51),Z3721⟩⟩⟩,⟨⟨⟨⟨Z35,Z3782,Z35,Z35⟩,(R Z1036 u92 92),Z1957,Z2766⟩,⟨⟨Z336,Z3948,Z336,Z336⟩,Z1205,(R (R Z2166 u74 74) u122 122),(R u57 Z2924 57)⟩,⟨⟨(R (R u76 (R Z614 u74 74) 76) u92 92),Z4030,(R (R u76 (R Z614 u74 74) 76) u92 92),(R (R u76 (R Z614 u74 74) 76) u92 92)⟩,(R u32 Z1504 32),Z2354,Z3247⟩,⟨⟨(R u32 Z793 32),Z4142,(R u32 Z793 32),(R u32 Z793 32)⟩,(R u36 Z1723 36),Z2464,Z3525⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3829,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1073 85),(R u101 Z1999 101),Z2802⟩,⟨⟨(R u1 Z411 1),Z3968,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u121 Z1268 121),(R Z2222 u123 123),(R u57 Z2954 57)⟩,⟨⟨Z657,Z4052,Z657,Z657⟩,Z1545,Z2379,Z3318⟩,⟨(R u85 (R u65 Z862 65) 85),(R u36 Z1770 36),Z2560,Z3615⟩⟩,⟨⟨⟨(R u36 Z148 36),Z3879,(R u36 Z148 36),(R u36 Z148 36)⟩,(R u85 Z1110 85),Z2046,(R Z2855 u115 115)⟩,⟨⟨Z512,Z3989,Z512,Z512⟩,Z1341,(R u37 Z2278 37),(R u57 Z3106 57)⟩,⟨⟨(R Z718 u74 74),Z4087,(R Z718 u74 74),(R Z718 u74 74)⟩,Z1572,Z2401,Z3353⟩,⟨Z924,(R u36 Z1829 36),(R u51 Z2607 51),Z3670⟩⟩,⟨⟨⟨Z261,Z3905,Z261,Z261⟩,(R u85 Z1159 85),(R u121 Z2093 121),Z2900⟩,⟨⟨(R u76 Z547 76),Z4009,(R u76 Z547 76),(R u76 Z547 76)⟩,(R u32 (R u28 Z1405 28) 32),Z2332,(R Z3182 u64 64)⟩,⟨⟨Z763,Z4120,Z763,Z763⟩,(R u32 (R u28 Z1611 28) 32),Z2428,Z3460⟩,⟨(R Z984 u115 115),(R u101 Z1901 101),(R u124 Z2684 124),Z3737⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3758,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u28 Z997 28),(R u37 Z1913 37),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z291,Z3913,Z291,Z291⟩,(R u85 Z1170 85),(R u121 Z2109 121),Z2908⟩,⟨⟨Z555,Z4016,Z555,Z555⟩,(R u85 Z1475 85),Z2340,(R Z3206 u122 122)⟩,⟨⟨Z774,Z4127,Z774,Z774⟩,(R (R u32 Z1630 32) u64 64),Z2433,Z3495⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3789,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z1041 u92 92),(R u37 Z1970 37),Z2776⟩,⟨⟨Z353,Z3955,Z353,Z353⟩,Z1221,Z2191,(R u57 Z2929 57)⟩,⟨⟨Z619,Z4037,Z619,Z619⟩,(R u32 Z1515 32),Z2368,(R Z3263 u123 123)⟩,⟨⟨(R u76 Z808 76),Z4154,(R u76 Z808 76),(R u76 Z808 76)⟩,Z1729,Z2482,Z3568⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3835,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1080 21),(R u36 Z2017 36),(R u51 Z2812 51)⟩,⟨⟨(R u65 Z449 65),Z3975,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1288,(R u36 Z2234 36),(R u57 Z3012 57)⟩,⟨⟨Z671,Z4059,Z671,Z671⟩,Z1553,Z2386,Z3325⟩,⟨Z898,(R u51 Z1782 51),Z2567,Z3635⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3884,(R Z162 u12 12),(R Z162 u12 12)⟩,(R u21 Z1131 21),Z2057,Z2871⟩,⟨⟨Z532,Z3996,Z532,Z532⟩,Z1367,(R u101 Z2304 101),(R u121 Z3132 121)⟩,⟨⟨Z724,Z4095,Z724,Z724⟩,Z1597,Z2411,Z3420⟩,⟨Z929,(R u36 Z1843 36),(R u51 Z2619 51),Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3762,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1019,(R u101 Z1933 101),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z308,Z3940,Z308,Z308⟩,(R u32 Z1190 32),Z2138,(R u57 Z2915 57)⟩,⟨⟨Z564,Z4021,Z564,Z564⟩,(R u85 Z1488 85),Z2344,(R Z3232 u64 64)⟩,⟨⟨Z779,Z4132,Z779,Z779⟩,(R u37 (R u1 Z1677 1) 37),(R Z2456 u64 64),Z3505⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3816,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1060 85),Z1983,Z2791⟩,⟨⟨Z401,Z3960,Z401,Z401⟩,(R Z1230 u96 96),Z2195,(R u121 Z2942 121)⟩,⟨⟨(R Z640 u5 5),Z4042,(R Z640 u5 5),(R Z640 u5 5)⟩,Z1520,Z2372,(R u124 Z3295 124)⟩,⟨⟨(R u76 Z821 76),Z4160,(R u76 Z821 76),(R u76 Z821 76)⟩,Z1757,Z2487,Z3578⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3868,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1103 85),Z2025,(R u51 Z2823 51)⟩,⟨⟨Z466,Z3980,Z466,Z466⟩,(R u28 Z1302 28),(R u124 Z2255 124),(R u124 Z3095 124)⟩,⟨⟨Z695,Z4064,Z695,Z695⟩,(R u32 Z1559 32),Z2390,Z3331⟩,⟨Z903,(R (R Z1814 u100 100) u115 115),Z2586,Z3656⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3897,(R u76 Z178 76),(R u76 Z178 76)⟩,(R u21 Z1141 21),(R Z2063 u100 100),(R Z2883 u64 64)⟩,⟨⟨(R u76 Z539 76),Z4000,(R u76 Z539 76),(R u76 Z539 76)⟩,Z1384,(R u101 Z2313 101),Z3155⟩,⟨⟨Z749,Z4101,Z749,Z749⟩,(R Z1601 u96 96),Z2418,Z3441⟩,⟨(R u51 Z945 51),(R u101 Z1890 101),(R u51 (R u36 Z2650 36) 51),Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3776,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1028,(R u101 Z1937 101),Z2753⟩,⟨⟨Z333,Z3944,Z333,Z333⟩,(R u32 Z1199 32),Z2142,(R u57 Z2921 57)⟩,⟨⟨(R u76 Z609 76),Z4026,(R u76 Z609 76),(R u76 Z609 76)⟩,Z1500,Z2348,(R Z3236 u64 64)⟩,⟨⟨Z786,Z4137,Z786,Z786⟩,(R u101 (R u65 Z1703 65) 101),(R Z2460 u64 64),Z3521⟩⟩,⟨⟨⟨Z88,Z3826,Z88,Z88⟩,(R u85 Z1066 85),(R u101 Z1995 101),Z2797⟩,⟨⟨Z405,Z3964,Z405,Z405⟩,(R u57 Z1242 57),(R Z2219 u123 123),(R u57 Z2951 57)⟩,⟨⟨Z648,Z4048,Z648,Z648⟩,Z1536,Z2376,(R u124 Z3307 124)⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4167,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,(R Z1761 u100 100),Z2541,Z3602⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3876,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1107 85),(R u36 Z2030 36),Z2842⟩,⟨⟨Z478,Z3984,Z478,Z478⟩,(R (R (R Z1337 u74 74) u92 92) u122 122),(R u76 Z2262 76),(R u124 (R (R (R Z3102 u92 92) u122 122) u123 123) 124)⟩,⟨⟨Z711,Z4084,Z711,Z711⟩,Z1566,Z2398,Z3339⟩,⟨Z921,(R u36 Z1821 36),(R Z2592 u122 122),Z3665⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3901,(R Z190 u100 100),(R Z190 u100 100)⟩,(R u85 Z1156 85),(R u57 Z2074 57),Z2887⟩,⟨⟨(R u76 Z544 76),Z4006,(R u76 Z544 76),(R u76 Z544 76)⟩,(R (R Z1392 u92 92) u123 123),Z2325,(R Z3179 u64 64)⟩,⟨⟨Z757,Z4116,Z757,Z757⟩,(R u32 (R u28 Z1607 28) 32),Z2425,Z3449⟩,⟨Z967,(R u101 Z1895 101),(R u36 Z2659 36),Z3722⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3783,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z1037 u92 92),(R u37 Z1959 37),Z2767⟩,⟨⟨Z343,Z3950,Z343,Z343⟩,Z1214,(R (R Z2167 u74 74) u122 122),(R u57 Z2925 57)⟩,⟨⟨(R (R u76 (R Z615 u74 74) 76) u92 92),Z4032,(R (R u76 (R Z615 u74 74) 76) u92 92),(R (R u76 (R Z615 u74 74) 76) u92 92)⟩,Z1507,Z2356,(R Z3258 u123 123)⟩,⟨⟨(R u32 Z797 32),Z4143,(R u32 Z797 32),(R u32 Z797 32)⟩,(R u36 Z1724 36),Z2471,Z3546⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3830,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z2000 101),Z2803⟩,⟨⟨(R u1 Z417 1),Z3970,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u121 Z1271 121),Z2223,(R u57 Z2955 57)⟩,⟨⟨(R Z666 u69 69),Z4054,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1546,Z2381,Z3319⟩,⟨(R u85 (R u65 Z868 65) 85),(R u51 (R u36 Z1771 36) 51),Z2562,Z3616⟩⟩,⟨⟨⟨(R u36 Z151 36),Z3880,(R u36 Z151 36),(R u36 Z151 36)⟩,(R u85 Z1111 85),Z2047,(R Z2858 u115 115)⟩,⟨⟨Z525,Z3990,Z525,Z525⟩,(R u28 Z1344 28),(R u37 Z2287 37),(R u57 Z3111 57)⟩,⟨⟨(R Z719 u74 74),Z4088,(R Z719 u74 74),(R Z719 u74 74)⟩,Z1591,Z2402,Z3357⟩,⟨Z925,(R u36 Z1830 36),(R u51 Z2615 51),Z3672⟩⟩,⟨⟨⟨Z284,Z3907,Z284,Z284⟩,(R u85 Z1166 85),(R u121 Z2096 121),Z2902⟩,⟨⟨(R u76 Z548 76),Z4010,(R u76 Z548 76),(R u76 Z548 76)⟩,(R (R u28 (R Z1418 u12 12) 28) u60 60),Z2333,(R Z3184 u64 64)⟩,⟨⟨Z769,Z4122,Z769,Z769⟩,(R u32 (R u28 Z1612 28) 32),Z2429,Z3462⟩,⟨(R Z985 u115 115),(R u101 (R Z1904 u69 69) 101),Z2686,Z3742⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
