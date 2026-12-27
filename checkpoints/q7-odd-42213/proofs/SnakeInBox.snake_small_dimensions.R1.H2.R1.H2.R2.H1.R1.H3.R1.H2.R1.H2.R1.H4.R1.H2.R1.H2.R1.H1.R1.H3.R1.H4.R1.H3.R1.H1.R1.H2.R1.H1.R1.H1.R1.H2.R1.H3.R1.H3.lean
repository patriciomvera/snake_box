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
private def s2748101 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 125354929586206) (lf 155653) (lf 155653)) (lf 12819226791) (lf 103367511432038939215151126) (lf 811059)) (node (node (lf 927837191354318991) (lf 14227767363) (lf 927837191354318991) (lf 927837191354318991)) (lf 12685107355) (lf 139103322218709) (lf 1153061709118554334)) (node (lf 837756402579759250) (lf 1859779) (lf 141302345490593) (lf 3506497)) (node (lf 125906229469349) (lf 7449731143) (lf 62129722662989) (lf 3482023))) (node (node (node (lf 2483134469) (lf 14362632278) (lf 2483134469) (lf 2483134469)) (lf 91882494582086001678942224) (lf 6510288983) (lf 8389566517)) (node (node (lf 1728659) (lf 16913031292) (lf 1728659) (lf 1728659)) (lf 8389107741) (lf 53332690001999) (lf 3293443)) (node (lf 1302559) (lf 1630279) (lf 1053967672365564066) (lf 3293515)) (node (lf 1384489) (lf 1712209) (lf 139104127393965) (lf 3441021))) (node (node (node (lf 11208417415) (lf 123156577386536) (lf 11208417415) (lf 11208417415)) (lf 1482805) (lf 8255135771) (lf 8523849851)) (node (node (lf 47832447049751) (lf 131955757547606) (lf 47832447049751) (lf 47832447049751)) (lf 4228309023) (lf 123710025195679) (lf 3277083)) (node (lf 53328528793629) (lf 12101532535098593296392) (lf 13208400242012188098598) (lf 3440987)) (node (lf 1532079) (lf 132506252353681) (lf 1144046262788374702) (lf 9664225296))) (node (node (node (lf 24740957921293) (lf 131953475846196) (lf 24740957921293) (lf 24740957921293)) (lf 104465887019158) (lf 68725987057741) (lf 139104127525053)) (node (node (lf 1319063) (lf 1925240) (lf 1319063) (lf 1319063)) (lf 1144019321196298414) (lf 9371950412022486253726) (lf 3326251)) (node (lf 1008894837821505680) (lf 7315628109) (lf 8121098345) (lf 3359079)) (node (lf 11611185293) (lf 14430134419) (lf 9445818464107210014896) (lf 123155772080156)))) (node (node (node (node (lf 9518817198302440767492) (lf 138549069316126) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 16040583343) (lf 119311441748119) (lf 2056403)) (node (node (lf 82209907429036952849055752) (lf 15033172035) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 12550824091) (lf 139103322218653) (lf 1148555359906676926)) (node (lf 33537319477275) (lf 6778691653) (lf 123709890896033) (lf 3195205)) (node (lf 8412490009117514285188) (lf 100949364644900102929432590) (lf 62129722466349) (lf 3375481))) (node (node (node (lf 1613957) (lf 1925283) (lf 1613957) (lf 1613957)) (lf 97318390276241) (lf 66526963769429) (lf 8523817079)) (node (node (lf 1745043) (lf 123159530176596) (lf 1745043) (lf 1745043)) (lf 139100906021021) (lf 53332689936415) (lf 3449251)) (node (lf 86441664369572614550765582) (lf 5839052807) (lf 107598678058756990325784612) (lf 3391829)) (node (lf 128104984289447) (lf 6510223437) (lf 7584211023) (lf 3383707))) (node (node (node (lf 1122313) (lf 11275272232) (lf 1122313) (lf 1122313)) (lf 12685058213) (lf 16846135515) (lf 8523833403)) (node (node (lf 12282159251) (lf 15033262176) (lf 12282159251) (lf 12282159251)) (lf 8523341855) (lf 140202833862863) (lf 3522845)) (node (lf 2214830097) (lf 1695949) (lf 8121032805) (lf 3318163)) (node (lf 3288703013) (lf 1080987069898670224) (lf 62129856946257) (lf 123154966773776))) (node (node (node (lf 95118293082253) (lf 12214362166) (lf 95118293082253) (lf 95118293082253)) (lf 450613) (lf 51132995575837) (lf 1139548160517701820)) (node (node (lf 1777825) (lf 16107110512) (lf 1777825) (lf 1777825)) (lf 516145) (lf 12986944728738600517712) (lf 3375413)) (node (lf 1351843) (lf 14832771277) (lf 16108036324) (lf 3178861)) (node (lf 15906218125) (lf 12544200349672429731908) (lf 974965) (lf 10469965852)))) (node (node (node (node (lf 1204359) (lf 12080021539) (lf 1204359) (lf 1204359)) (lf 7583703087) (lf 999917878962176150) (lf 1728691)) (node (node (lf 7674638256168252850316) (lf 1925187) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 4094124061) (lf 9298167940976811344076) (lf 141304224686305)) (node (lf 10478164998020038606860) (lf 55531042021381) (lf 9445746397716005191888) (lf 3424585)) (node (lf 3691307015) (lf 14027448463) (lf 110016824881924623630434348) (lf 3473785))) (node (node (node (lf 4764803079) (lf 16912769148) (lf 4764803079) (lf 4764803079)) (lf 1080961229026328720) (lf 14564384981) (lf 1040503)) (node (node (lf 1482885) (lf 131955623329876) (lf 1482885) (lf 1482885)) (lf 139100905906333) (lf 69825364451359) (lf 3211529)) (node (lf 7010483411371519295630) (lf 118211393151111) (lf 1062977070778040516) (lf 3539285)) (node (lf 792726454291169416) (lf 7583965201) (lf 8523735119) (lf 3506559))) (node (node (node (lf 9731907719) (lf 12080144436) (lf 9731907719) (lf 9731907719)) (lf 4228309031) (lf 53332555817045) (lf 17114816731)) (node (node (lf 14429708439) (lf 139653010145376) (lf 14429708439) (lf 14429708439)) (lf 105015911309471) (lf 122610245099679) (lf 3211559)) (node (lf 10805829789) (lf 1794255) (lf 7584161833) (lf 3473761)) (node (lf 3020201997) (lf 6107603027) (lf 13577312605488510992432) (lf 10940022812))) (node (node (node (lf 17043571204103) (lf 123157516910646) (lf 17043571204103) (lf 17043571204103)) (lf 434217) (lf 105181121517887267174711324) (lf 14093884496544902529118)) (node (node (lf 17044376608787) (lf 139654889193596) (lf 17044376608787) (lf 17044376608787)) (lf 1597507) (lf 12986944728738332016672) (lf 3522869)) (node (lf 1351717) (lf 13758931085) (lf 876643) (lf 3211631)) (node (lf 4228259887) (lf 12544308438262711230532) (lf 1007735) (lf 92369580261406)))) (node (node (node (node (lf 1597587) (lf 1597475) (lf 1597587) (lf 1597587)) (lf 7583703085) (lf 1777753) (lf 8121131093)) (node (node (lf 1812127763) (lf 16107724912) (lf 1812127763) (lf 1812127763)) (lf 4094074909) (lf 1826911) (lf 141304157569248)) (node (lf 121508719730843) (lf 125908377182341) (lf 9445746397715736690848) (lf 3162443)) (node (lf 100616656707719) (lf 16040845519) (lf 139104396091597) (lf 3219847))) (node (node (node (lf 11208302727) (lf 11274838056) (lf 11208302727) (lf 11208302727)) (lf 12550840499) (lf 6376104027) (lf 974903)) (node (node (lf 1237015) (lf 123159664394326) (lf 1237015) (lf 1237015)) (lf 4228341815) (lf 69825364353055) (lf 3457297)) (node (lf 8191210140077751713934) (lf 7047094341) (lf 1062977070777794724) (lf 3473751)) (node (lf 1044931881915941000) (lf 132505178595473) (lf 140203907735759) (lf 10939924496))) (node (node (node (lf 92918464454789) (lf 123157382692916) (lf 92918464454789) (lf 92918464454789)) (lf 105015642841239) (lf 51133398294557) (lf 14020088513050675347516)) (node (node (lf 118209782145171) (lf 138553766936676) (lf 118209782145171) (lf 118209782145171)) (lf 140200551833775) (lf 140202699579551) (lf 3162411)) (node (lf 15100813471) (lf 6241787981) (lf 66528037642341) (lf 3375461)) (node (lf 11879686309) (lf 14430150867) (lf 132507057856721) (lf 10469531676))) (node (node (node (lf 113810124972175) (lf 131953610063926) (lf 113810124972175) (lf 113810124972175)) (lf 8254873627) (lf 139103053766869) (lf 14093884494345342271550)) (node (lf 10404369013426501148690) (lf 811075) (lf 123710025179345) (lf 3375425)) (node (lf 99517413531813) (lf 5436465223) (lf 1925347) (lf 3375473)) (node (lf 7449468943) (lf 52232641372183) (lf 1007715) (lf 13087522846))))) (node (node (node (node (node (lf 548869) (lf 10604077086) (lf 548869) (lf 548869)) (lf 11745419407) (lf 103367511405016791359471638) (lf 679987)) (node (node (lf 927837191354310790) (lf 14228676692) (lf 927837191354310790) (lf 927837191354310790)) (lf 16845873339) (lf 123709890928797) (lf 1153061709118554302)) (node (lf 981886983818403986) (lf 1613893) (lf 123709890961617) (lf 3522881)) (node (lf 125905424130181) (lf 5302181903) (lf 62129722662957) (lf 3539313))) (node (node (node (lf 1122437) (lf 15033720928) (lf 1122437) (lf 1122437)) (lf 97318524493969) (lf 66526963769431) (lf 7852564565)) (node (node (lf 10403111059) (lf 17046683715) (lf 10403111059) (lf 10403111059)) (lf 68723570810909) (lf 69825498701911) (lf 3326211)) (node (lf 52229017165847) (lf 5839118407) (lf 1876069) (lf 3342667)) (node (lf 3288670245) (lf 6510223439) (lf 8855504637150434525356) (lf 3506557))) (node (node (node (lf 13355901063) (lf 125355600674856) (lf 13355901063) (lf 13355901063)) (lf 3557187621) (lf 104576584825608357357961242) (lf 8389615707)) (node (node (lf 47832446984199) (lf 14362280022) (lf 47832446984199) (lf 47832446984199)) (lf 8523341879) (lf 123710025162959) (lf 3326235)) (node (lf 2214846481) (lf 12101532535098593280008) (lf 13208400242011785445414) (lf 3178845)) (node (lf 1532067) (lf 1080987069898670284) (lf 1080995317913600174) (lf 13087408144))) (node (node (node (lf 42333143965709) (lf 12080578612) (lf 42333143965709) (lf 42333143965709)) (lf 100617260679318) (lf 53332555702301) (lf 1153060609606910172)) (node (node (lf 1237129) (lf 16912449643) (lf 1237129) (lf 1237129)) (lf 1144019321196232862) (lf 1843297) (lf 3211569)) (node (lf 1335331) (lf 6241755149) (lf 7584161833) (lf 3408231)) (node (lf 15906218149) (lf 8043744303020015894674) (lf 8892402629997261095088) (lf 125354795368476)))) (node (node (node (node (lf 1106053) (lf 139648580960286) (lf 1106053) (lf 1106053)) (lf 16040452239) (lf 122610110881991) (lf 2056371)) (node (node (lf 6493974569610265067656) (lf 15033983072) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 16845856923) (lf 139103053717709) (lf 141304359002353)) (node (lf 51131384569869) (lf 5704818693) (lf 141302345474209) (lf 3227973)) (node (lf 8412526040113556504708) (lf 14027448519) (lf 68726792429645) (lf 3408249))) (node (node (node (lf 1105927) (lf 16107462768) (lf 1105927) (lf 1105927)) (lf 132503030833321) (lf 8120901717) (lf 991351)) (node (node (lf 1286277) (lf 125358553464916) (lf 1286277) (lf 1286277)) (lf 103915996946589) (lf 69825498701855) (lf 3514795)) (node (lf 88521357615255) (lf 581639) (lf 107598678076773038304034852) (lf 3424597)) (node (lf 128104447402121) (lf 62128917192781) (lf 7584210991) (lf 3408255))) (node (node (node (lf 1140924421) (lf 138549740404776) (lf 1140924421) (lf 1140924421)) (lf 103366241173668) (lf 14832853147) (lf 17114833147)) (node (node (lf 14429642899) (lf 15772418144) (lf 14429642899) (lf 14429642899)) (lf 69823216705567) (lf 123710025097375) (lf 3522847)) (node (lf 53328528777233) (lf 1679555) (lf 860261) (lf 3375457)) (node (lf 4094042157) (lf 1080987069898653840) (lf 62129856946225) (lf 9664659472))) (node (node (node (lf 112710479126669) (lf 13087719478) (lf 112710479126669) (lf 112710479126669)) (lf 8120623157) (lf 68725718556701) (lf 1153060608667254972)) (node (node (lf 1777801) (lf 139654083887216) (lf 1777801) (lf 1777801)) (lf 516129) (lf 106389051217826615441096736) (lf 3391797)) (node (lf 1368227) (lf 15906513101) (lf 15638233256) (lf 3195245)) (node (lf 8707709976289488437388) (lf 12544308438262711230546) (lf 1007733) (lf 138548935098396)))) (node (node (node (node (lf 1335431) (lf 12080930868) (lf 1335431) (lf 1335431)) (lf 62125695688721) (lf 972895731106496662) (lf 137454121795762)) (node (node (lf 7674638256168252850312) (lf 1597547) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 8389107771) (lf 8265136760400524181660) (lf 141304291885296)) (node (lf 10478164998020239958028) (lf 97926681115943859833552900) (lf 8302034753247350751392) (lf 3457353)) (node (lf 88858040197222780681601030) (lf 14966972615) (lf 110016824868412175078228012) (lf 3506553))) (node (node (node (lf 2617434119) (lf 17046986878) (lf 2617434119) (lf 2617434119)) (lf 1466419) (lf 15101272279) (lf 8523800663)) (node (node (lf 1745029) (lf 14228062292) (lf 1745029) (lf 1745029)) (lf 851282596235411612) (lf 69825364418639) (lf 3293449)) (node (lf 8191075032088930599054) (lf 117661570228418) (lf 1062977070778040484) (lf 3359063)) (node (lf 1044931881915957412) (lf 62128917192721) (lf 8523735087) (lf 3539327))) (node (node (node (lf 92918464454791) (lf 13087703092) (lf 92918464454791) (lf 92918464454791)) (lf 4228309015) (lf 68725987057755) (lf 17114816699)) (node (node (lf 12282159239) (lf 15301697636) (lf 12282159239) (lf 12282159239)) (lf 140200551866551) (lf 140202699612319) (lf 3227943)) (node (lf 88521357631633) (lf 1794243) (lf 991337) (lf 3490145)) (node (lf 7315234853) (lf 5704933395) (lf 13577312605488242360368) (lf 92369446043676))) (node (node (node (lf 25840603766799) (lf 125356540198966) (lf 25840603766799) (lf 25840603766799)) (lf 991285) (lf 123709890978005) (lf 14093884496544902529086)) (node (lf 32437673631771) (lf 565315) (lf 12986944727638820388896) (lf 3359035)) (node (lf 55528894341157) (lf 15906611405) (lf 1007723) (lf 3260783)) (node (lf 7449485359) (lf 990910679573217476) (lf 974947) (lf 98966650126366)))) (node (node (node (node (lf 873787397950718084) (lf 1335363) (lf 873787397950718084) (lf 873787397950718084)) (lf 3288670225) (lf 53332287348821) (lf 8121131061)) (node (node (lf 10109185075051814371347) (lf 983107) (lf 10109185075051814371347) (lf 10109185075051814371347)) (lf 8389107765) (lf 53332690034775) (lf 3195139)) (node (lf 12684894365) (lf 954875284410613892) (lf 9445746396616225063072) (lf 3195211)) (node (lf 100617059360903) (lf 14966972559) (lf 139104396091565) (lf 3375485))) (node (node (node (lf 13355786375) (lf 13087604776) (lf 13355786375) (lf 13355786375)) (lf 12550856883) (lf 8255152219) (lf 7986667575)) (node (node (lf 47830836371475) (lf 125358687682646) (lf 47830836371475) (lf 47830836371475)) (lf 4228341791) (lf 105785658228184424664121374) (lf 3522833)) (node (lf 1318945) (lf 12101532535098593296452) (lf 13208400242012188328006) (lf 3490135)) (node (lf 10994736881380318609442) (lf 132506252353741) (lf 140203907735727) (lf 92368640737296))) (node (node (node (lf 11342520453) (lf 125356405981236) (lf 11342520453) (lf 11342520453)) (lf 100617327796375) (lf 53332555767885) (lf 14020088513050675216444)) (node (node (lf 100615985488007) (lf 139653278580836) (lf 100615985488007) (lf 100615985488007)) (lf 140200551833759) (lf 140202699514015) (lf 3195179)) (node (lf 10805813393) (lf 7315529805) (lf 7584161893) (lf 3391845)) (node (lf 12685025453) (lf 14698586323) (lf 132507057660081) (lf 13087506460))) (node (node (node (lf 96217938911367) (lf 12214796342) (lf 96217938911367) (lf 96217938911367)) (lf 94905178124558541550665754) (lf 121510733455517) (lf 141304358887615)) (node (lf 87421711769747) (lf 1614019) (lf 141302345490649) (lf 3408193)) (node (lf 95119098552453) (lf 6376005711) (lf 2056427) (lf 3408241)) (node (lf 11879702695) (lf 65427317907479) (lf 1007699) (lf 116558836432926))))) (node (node (node (node (node (lf 548871) (lf 131951999451166) (lf 548871) (lf 548871)) (lf 16040452263) (lf 103367511432038939215052822) (lf 111830139851395718072385586)) (node (node (lf 1187857) (lf 14362001475) (lf 1187857) (lf 1187857)) (lf 12819325083) (lf 139103322218701) (lf 1153061709118423230)) (node (lf 981886983952621714) (lf 5704884293) (lf 141302345474265) (lf 3547567)) (node (lf 125906229502117) (lf 7449862223) (lf 68727060930637) (lf 3391859))) (node (node (node (lf 1155205) (lf 15302156388) (lf 1155205) (lf 1155205)) (lf 132503030849705) (lf 8120901719) (lf 7852564533)) (node (node (lf 1286291) (lf 17047249022) (lf 1286291) (lf 1286291)) (lf 68723570745373) (lf 53332690001951) (lf 3350935)) (node (lf 52228882915351) (lf 647239) (lf 107598678076773038304280644) (lf 3359055)) (node (lf 3288670217) (lf 7583965263) (lf 1957999) (lf 3539325))) (node (node (node (lf 13356032135) (lf 15771959336) (lf 13356032135) (lf 13356032135)) (lf 4094074917) (lf 14967087323) (lf 8389615675)) (node (node (lf 10256632915856606773254) (lf 138552827412566) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 4228243487) (lf 140202833862871) (lf 3391773)) (node (lf 53328528793617) (lf 647235) (lf 1908841) (lf 3277149)) (node (lf 1053944579064430754) (lf 1008921229322190992) (lf 1144045712696787118) (lf 116557896908816))) (node (node (node (lf 9887797121270329483268) (lf 138550545711156) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 104465886920854) (lf 68725987057693) (lf 1153060609606910140)) (node (node (lf 1777815) (lf 17046683755) (lf 1777815) (lf 1777815)) (lf 516157) (lf 53332690051153) (lf 3244337)) (node (lf 303139) (lf 7315496973) (lf 8121032745) (lf 3424615)) (node (lf 12684992653) (lf 1744981) (lf 9445818464107209818288) (lf 10469859356)))) (node (node (node (node (lf 1335429) (lf 11274616867) (lf 1335429) (lf 1335429)) (lf 1450033) (lf 122610110881943) (lf 1859795)) (node (node (lf 7674566190327676371080) (lf 15301640259) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1548349) (lf 139103053717661) (lf 141304359002337)) (node (lf 10478164998020239958042) (lf 6778560517) (lf 141302345441489) (lf 3375433)) (node (lf 1368103) (lf 14966989007) (lf 68726792429613) (lf 3424633))) (node (node (node (lf 1543577607) (lf 983075) (lf 1543577607) (lf 1543577607)) (lf 132503030800529) (lf 8120967257) (lf 8121147479)) (node (node (lf 1482909) (lf 14227955796) (lf 1482909) (lf 1482909)) (lf 139100905971885) (lf 69825364451415) (lf 3547567)) (node (lf 122608365609119) (lf 5839118407) (lf 130307497681061) (lf 3473749)) (node (lf 128104984289445) (lf 7584096337) (lf 69826572574799) (lf 3441023))) (node (node (node (lf 2751602697) (lf 139649252048936) (lf 2751602697) (lf 2751602697)) (lf 1499191) (lf 9224371956933029675162) (lf 16980599003)) (node (node (lf 10671546503) (lf 15033368672) (lf 10671546503) (lf 10671546503)) (lf 69823216672799) (lf 140202833862815) (lf 3178789)) (node (lf 6509830173) (lf 1794253) (lf 8121098345) (lf 3408225)) (node (lf 7315267629) (lf 1728595) (lf 62129856716849) (lf 139647641436176))) (node (node (node (lf 112711552868493) (lf 116560447045686) (lf 112711552868493) (lf 112711552868493)) (lf 450601) (lf 105180088500219139439820828) (lf 2089087)) (node (node (lf 118757994446984) (lf 16912449656) (lf 118757994446984) (lf 118757994446984)) (lf 499761) (lf 12986944728738600517664) (lf 3424565)) (node (lf 1466531) (lf 14832738501) (lf 893035) (lf 3309933)) (node (lf 1433647) (lf 12544308436063486623812) (lf 958563) (lf 139648446742556)))) (node (node (node (node (lf 1597575) (lf 12214255651) (lf 1597575) (lf 1597575)) (lf 3288703017) (lf 999917878962077846) (lf 8389599349)) (node (node (lf 7674638256168252833928) (lf 1925315) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 68723570860061) (lf 9298167940976811278492) (lf 141304291885280)) (node (lf 10805813403) (lf 125908377247941) (lf 9445746397716005191840) (lf 3490121)) (node (lf 100617059377319) (lf 16040714439) (lf 139104396091621) (lf 3539321))) (node (node (node (lf 4764917767) (lf 98967321215016) (lf 4764917767) (lf 4764917767)) (lf 3959857203) (lf 15101272277) (lf 8523800631)) (node (node (lf 1745077) (lf 138552693194836) (lf 1745077) (lf 1745077)) (lf 1135011022429847708) (lf 52232641437727) (lf 3178765)) (node (lf 8191210140627843104918) (lf 113263053914246) (lf 1044961022799544484) (lf 3408215)) (node (lf 1044928033423917192) (lf 132506252353743) (lf 7449731119) (lf 85771570872336))) (node (node (node (lf 11342520455) (lf 116560312827956) (lf 11342520455) (lf 11342520455)) (lf 3691307031) (lf 53332555816989) (lf 2072701)) (node (node (lf 14429642887) (lf 131956697071716) (lf 14429642887) (lf 14429642887)) (lf 140200551866527) (lf 140202699579599) (lf 3309863)) (node (lf 123705863954589) (lf 1053962173398220994) (lf 8121032745) (lf 3514795)) (node (lf 7315365933) (lf 6107619411) (lf 13577312604388730732592) (lf 98966515908636))) (node (node (node (lf 87420906365063) (lf 12214689846) (lf 87420906365063) (lf 87420906365063)) (lf 8120606761) (lf 139103322218715) (lf 14093884496544902398014)) (node (lf 50029859676187) (lf 581699) (lf 123710025212121) (lf 3391803)) (node (lf 55528894275589) (lf 8707854109071898083468) (lf 1941739) (lf 3285391)) (node (lf 3154436111) (lf 1761367) (lf 974931) (lf 100066161770526)))) (node (node (node (node (lf 1089541) (lf 1597603) (lf 1089541) (lf 1089541)) (lf 7583703081) (lf 5973401685) (lf 8389566565)) (node (node (lf 1237139) (lf 1597560) (lf 1237139) (lf 1237139)) (lf 4094009373) (lf 69825498701915) (lf 3227907)) (node (lf 14832378013) (lf 1026932878448541828) (lf 1859683) (lf 3244363)) (node (lf 783718705347707014) (lf 16040714383) (lf 139104127590605) (lf 3391869))) (node (node (node (lf 11208351879) (lf 116559507521576) (lf 11208351879) (lf 11208351879)) (lf 12282388627) (lf 8255168603) (lf 13872496543863466164312)) (node (node (lf 47832446984211) (lf 14362173526) (lf 47832446984211) (lf 47832446984211)) (lf 8523341883) (lf 123710025195735) (lf 3490067)) (node (lf 18144022470673) (lf 12101532530699875680264) (lf 13208400242012188327974) (lf 3539287)) (node (lf 1433773) (lf 123709085556881) (lf 132507191861423) (lf 98965710602256))) (node (node (node (lf 11342585993) (lf 12080472116) (lf 11342585993) (lf 11342585993)) (lf 105015642742935) (lf 68725987057749) (lf 14020088513050138345532)) (node (node (lf 118209782210711) (lf 16107044971) (lf 118209782210711) (lf 118209782210711)) (lf 140200551768223) (lf 8265145767599913156766) (lf 3244331)) (node (lf 15100813469) (lf 6241755205) (lf 8121032805) (lf 3424613)) (node (lf 11879686285) (lf 14295916691) (lf 141303419314353) (lf 116558702215196))) (node (node (node (lf 113810124955783) (lf 138550679928886) (lf 113810124955783) (lf 113810124955783)) (lf 12819341499) (lf 139103053766813) (lf 141304358756543)) (node (lf 102815008792731) (lf 1630403) (lf 123710025179297) (lf 3440961)) (node (lf 125905692598437) (lf 7449747535) (lf 1941613) (lf 3441009)) (node (lf 12819243183) (lf 103367511432038939215151174) (lf 1007667) (lf 117658348077086))))) (node (node (node (node (node (lf 548883) (lf 10604183582) (lf 548883) (lf 548883)) (lf 12819226767) (lf 103367511432038389123694614) (lf 2056419)) (node (node (lf 82209907429036952849072140) (lf 14362894422) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 16845889723) (lf 123709890863261) (lf 1153061708313116862)) (node (lf 1286173) (lf 6778626117) (lf 141302345474257) (lf 3178821)) (node (lf 125906229436549) (lf 7449731087) (lf 68727060930605) (lf 3252619))) (node (node (node (lf 1351813) (lf 1335403) (lf 1351813) (lf 1351813)) (lf 132503030849681) (lf 6510288981) (lf 7852433461)) (node (node (lf 1482899) (lf 117661971955796) (lf 1482899) (lf 1482899)) (lf 139100906021045) (lf 69825498701903) (lf 3416479)) (node (lf 86441664369572614550798358) (lf 712775) (lf 107598678076773038304280612) (lf 3375445)) (node (lf 97318121824421) (lf 62128917192783) (lf 8523751535) (lf 3359103))) (node (node (node (lf 7305658333200028598407) (lf 131952670539816) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 11363716799950764785700) (lf 14832853203) (lf 8523833435)) (node (node (lf 10671546515) (lf 139652339056726) (lf 10671546515) (lf 10671546515)) (lf 8523341871) (lf 123710025162911) (lf 3440925)) (node (lf 6509830175) (lf 12175328519692063703106) (lf 7584161893) (lf 3211615)) (node (lf 1417261) (lf 1080978823360118928) (lf 1974385) (lf 117657408552976))) (node (node (node (lf 86321394720901) (lf 139650057355316) (lf 86321394720901) (lf 86321394720901)) (lf 855784546461073558) (lf 68725718556749) (lf 1153060609606779068)) (node (node (lf 1319049) (lf 17047576702) (lf 1319049) (lf 1319049)) (lf 4228358177) (lf 53332689952801) (lf 3309873)) (node (lf 319523) (lf 14027432133) (lf 132506789388457) (lf 3457383)) (node (lf 15906349229) (lf 102762974726248130400632900) (lf 9445818463007429755056) (lf 131951865233436)))) (node (node (node (node (lf 1597573) (lf 11275624488) (lf 1597573) (lf 1597573)) (lf 3288719401) (lf 999917878962176198) (lf 1859763)) (node (node (lf 7674638247921714299016) (lf 15302418532) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 4094124085) (lf 139103053652125) (lf 141304358904033)) (node (lf 85837127663781805736280076) (lf 55531042086981) (lf 141302345441441) (lf 3408201)) (node (lf 3691372583) (lf 16040730831) (lf 110016382146554406048989228) (lf 3449251))) (node (node (node (lf 2617319431) (lf 1335416) (lf 2617319431) (lf 2617319431)) (lf 797232803100295312) (lf 123709622509781) (lf 8121147447)) (node (node (lf 1745053) (lf 15772319828) (lf 1745053) (lf 1745053)) (lf 139100905971869) (lf 52232909938719) (lf 3383707)) (node (lf 122608365592719) (lf 5839052807) (lf 128108474179749) (lf 3490133)) (node (lf 128104984289417) (lf 6510223377) (lf 69826572574767) (lf 3473791))) (node (node (node (lf 9740061023700435124228) (lf 100067638165556) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 3691405335) (lf 1810525) (lf 16980598971)) (node (node (lf 12282224791) (lf 138553498501216) (lf 12282224791) (lf 12282224791)) (lf 69823216607263) (lf 140202699612375) (lf 3309861)) (node (lf 6509830161) (lf 1695939) (lf 925801) (lf 3440993)) (node (lf 4094009381) (lf 5839167571) (lf 13577312605488510992464) (lf 86871887822876))) (node (node (node (lf 918828892453707908) (lf 117659958689846) (lf 918828892453707908) (lf 918828892453707908)) (lf 991287) (lf 105181121531399715726917660) (lf 69826438225983)) (node (node (lf 1269787) (lf 17046683768) (lf 1269787) (lf 1269787)) (lf 1441185969645944864) (lf 12986944728738600452128) (lf 3506485)) (node (lf 1859747) (lf 15906480325) (lf 909419) (lf 3342701)) (node (lf 3288719399) (lf 12544308438262509879364) (lf 958547) (lf 10940039198)))) (node (node (node (node (lf 1335443) (lf 12215148598) (lf 1335443) (lf 1335443)) (lf 3288702993) (lf 999917328870719638) (lf 8121131109)) (node (node (lf 1204243) (lf 16107044931) (lf 1204243) (lf 1204243)) (lf 4094074925) (lf 9298154428528259072156) (lf 141304291786976)) (node (lf 103914654638235) (lf 125907840311429) (lf 9445746397716005126304) (lf 3539273)) (node (lf 96218610196615) (lf 13893165199) (lf 132507057823917) (lf 3187075))) (node (node (node (lf 10134560903) (lf 100066832859176) (lf 10134560903) (lf 10134560903)) (lf 12282405043) (lf 123159866687700) (lf 974935)) (node (node (lf 954862087519223940) (lf 139652204838996) (lf 954862087519223940) (lf 954862087519223940)) (lf 1564735) (lf 69825364418591) (lf 3326221)) (node (lf 8191210140627843072142) (lf 5436399685) (lf 1062975421309026468) (lf 3424599)) (node (lf 1044931881915957384) (lf 123709085573265) (lf 110621361578709332567638062) (lf 86871082516496))) (node (node (node (lf 9731907717) (lf 117659824472116) (lf 9731907717) (lf 9731907717)) (lf 34638307581975) (lf 68725718605909) (lf 14020088513050675347548)) (node (node (lf 14429905047) (lf 15301804132) (lf 14429905047) (lf 14429905047)) (lf 105015642808479) (lf 122609976598687) (lf 3326247)) (node (lf 10805829777) (lf 1679437) (lf 860201) (lf 3539297)) (node (lf 7315234829) (lf 5839151123) (lf 141303419363561) (lf 100066027552796))) (node (node (node (lf 96217938927759) (lf 15772074038) (lf 96217938927759) (lf 96217938927759)) (lf 991273) (lf 123709890977949) (lf 14093884496544365527102)) (node (lf 32437673615379) (lf 680003) (lf 123710025212065) (lf 3350935)) (node (lf 88255274378863047984037892) (lf 1695823) (lf 1958123) (lf 3309935)) (node (lf 7449468967) (lf 48934106488855) (lf 974899) (lf 10603749406)))) (node (node (node (node (lf 4630585349) (lf 14228414548) (lf 4630585349) (lf 4630585349)) (lf 7583703057) (lf 66526426882133) (lf 8389566549)) (node (node (lf 1269907) (lf 16912449603) (lf 1269907) (lf 1269907)) (lf 8389107757) (lf 53332690034719) (lf 3252619)) (node (lf 8117414157133615939724) (lf 1026937276495052932) (lf 827491) (lf 3260747)) (node (lf 819750800901554310) (lf 8781650092566125265038) (lf 139104127590573) (lf 3416479))) (node (node (node (lf 13355835527) (lf 117659019165736) (lf 13355835527) (lf 13355835527)) (lf 6863008549520194945170) (lf 6376087579) (lf 2056315)) (node (node (lf 47830836371463) (lf 15772336214) (lf 47830836371463) (lf 47830836371463)) (lf 4228309039) (lf 140202833862875) (lf 3277079)) (node (lf 2214846493) (lf 12101532535097922191368) (lf 13208400238713250562086) (lf 3391835)) (node (lf 1532077) (lf 132505178579089) (lf 140203773255855) (lf 100065222246416))) (node (node (node (lf 756683911430455428) (lf 15772057652) (lf 756683911430455428) (lf 756683911430455428)) (lf 104465887019174) (lf 53332555767837) (lf 14020088509751603462204)) (node (node (lf 118209782145159) (lf 983147) (lf 118209782145159) (lf 118209782145159)) (lf 860289795624386718) (lf 9371954918371161129118) (lf 3309867)) (node (lf 15100813457) (lf 7315497029) (lf 7047258153) (lf 3457381)) (node (lf 15906250925) (lf 14698602707) (lf 9445818464107210014928) (lf 117658213859356))) (node (node (node (lf 927837190414786694) (lf 139650191573046) (lf 927837190414786694) (lf 927837190414786694)) (lf 12685107379) (lf 123709890928845) (lf 140203773386943)) (node (lf 120407194837147) (lf 1728707) (lf 123710025113761) (lf 3473729)) (node (lf 99517145063557) (lf 6375989319) (lf 68727060930661) (lf 3457393)) (node (lf 16040468655) (lf 103366625961301253300994070) (lf 811091) (lf 123155906297886))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20de13b826f106d 0x23ce193842107f9 0x23d645384231151 0x23d4214841f1171) (w 0x14402b801a91eb 0x23de11b826080af 0x100247cc6410ce9 0x17ec33a48fb879e)) (q (w 0x1e7c3ad48fd8bea 0xffa480c77b11ff 0x103a1ffc4050bea 0x1ea4399440589aa) (w 0x24163cf879c9207 0x13b432b89078e9a 0x242e2d386729213 0xc72486c6090d01))) (q (q (w 0x198c1f985950052 0x402487c3db0c9a 0xd5208ac115013e 0x198a488c4cb0982) (w 0x10741f549138c96 0x3442084915879e 0x29c058801a922f 0x246e3d487a69233)) (q (w 0x196c33a891d8f36 0x247e3208633096e 0x248606380cd0035 0x195c491c9050ef5) (w 0x8ec08149258b9e 0x165442d4927847a 0x3b2494c86110ca 0x147c29d492b82b2)))) (q (q (q (w 0x1b163cf86c4925b 0x24be3d387a90f11 0x24c639987a90e4d 0x1d2a499c64b0ccd) (w 0x24de3d389358f52 0x24c41f6493989e2 0x186420f83fd1277 0x564403493d879e)) (q (w 0x192c1568666927f 0x136420849418d1a 0x1fcc42a886707b2 0x1e0439c494390ae) (w 0x1dd438f49458ece 0x992360c3470d82 0x17fc294494785b6 0x252e16d82609293))) (q (q (w 0x1d344a6c79f0e51 0x25462ca8530929f 0xff449ac9350e65 0x1d4e3aa875292a7) (w 0x255617784f10e02 0x255e3d8875309dd 0x9e6220827901f1 0x1b1c220c78f0e55)) (q (w 0x256e08983ef12b3 0x19c24aec4c70821 0xfa24afc3fd0bf6 0x19924b0c3cf0836) (w 0xb0c33a49638c96 0x24f6316893c92cb 0x24ca4b3c7a90df1 0x1ea43cd49698d1a))))) (q (q (q (q (w 0x1f5405a87dc92d7 0x25be0a8813292db 0x25c6227857d0cd1 0x25ce41e80b51069) (w 0x21b24bac7a90ef1 0x22ca4bbc84f016a 0x19aa4bcc863016a 0x78c0e2497b8b2a)) (q (w 0x219c05a88b692fb 0x218405a88b092ff 0x1b7c3a487209303 0x98a4c1c1bb068e) (w 0xe1c4af49858332 0x17bc1f843838706 0x1a9437043e987d2 0x66413246e18376))) (q (q (w 0x261e0cc804692bf 0x23ba4c4c2af0ccd 0x193c0e2498b8c66 0x245e26c8916931b) (w 0x25b405680af10a9 0x263e0ec81c492db 0x6a375c79f0dd5 0x19aa4c8c82f113a)) (q (w 0x265624789938b32 0x265e39787550ddd 0x26663af87810e59 0x13ca4cdc52907da) (w 0x654132499d929e 0x268616981c4933f 0xfc24b3c9670f4d 0x1d5439743f1933a)))) (q (q (q (w 0x5a40b581b49347 0x269e3c7878c934b 0x10524d4c94d0f15 0x1ea43b049ab898e) (w 0x19d24d7c759135b 0x184413149b18c8e 0x26be4d7853e9367 0x14424dac64d0899)) (q (w 0x1b7c0dd49b7890a 0x25d64ba87a68dbf 0xe542e249b98ce6 0x26f64d4863c9377) (w 0x26fe2cd822b0bcd 0x1fe63f787f90035 0x270606880d50196 0x208444389210ff9))) (q (q (w 0x119408949219382 0x5b413188169383 0x32400d49c382d6 0x108c1ff49c581a6) (w 0x27263c787a0938f 0x196a4e5c57f0cbd 0x113c32d49cd88ca 0x27462f8865a939f)) (q (w 0xcea4e9c42710d9 0x1e3c39b49d58606 0xff44ecc7ad13af 0x27763c7871093b7) (w 0x13c41a089df8e9e 0x278e325868093c3 0x279635487110681 0x1b744f3c7870d39)))))) (q (q (q (q (q (w 0xab40e249e98012 0x279c38e49eb854e 0x1a224f3c3470012 0x1e7432d49ed8c16) (w 0x241c32d49ef8d4e 0xff24f9c4f313e3 0x1c3a4fac6330946 0x11324fbc7290f3e)) (q (w 0xbba4fcc0ff08fa 0xac40e249fb851a 0x24dc33a49fd8552 0xb2425584f113ff) (w 0x4cc14282e09403 0x1a9435142e1826e 0x1a962ff85248d47 0x1a9c394875b07ce))) (q (q (w 0x280e11d86128eb7 0x71239dc7550e75 0xb9c47c4a058476 0x1e6c3d684ed0cb6) (w 0x1cdc35786a90e96 0xf3c31983fd0e66 0xb9e22e861f0c82 0x184a357c6410cad)) (q (w 0x117c1f547378c9a 0x241c2794a078c4e 0x254e4a984ec9413 0xff2505c94f09d9) (w 0x13ca506c3cf0c76 0x27c42764a0f875a 0x194e32981c493e3 0xf9a38ac7550e29)))) (q (q (q (w 0x11043d04a118612 0x196c2fd83ea9427 0x1aac3d0872f142b 0x1aa637686ef0d52) (w 0x1a7634f869d0011 0x4d234fc61f0d51 0x128c17346a981fa 0x1aae184885a85cf)) (q (w 0x195a376c30910e5 0x8dc125472f86be 0x28661d787bc942f 0x6ea356c6ad0de1) (w 0x61450b46f193d2 0x286e1d6833a93d3 0xfaa36ec6dd0375 0x17e42924a1d9426))) (q (q (w 0x1c7638e8346943f 0xf9c510c5fb0cb5 0x288e35387290f3a 0x1d443bfc7810efd) (w 0x13cc4ef833a944b 0xc242ad833a944f 0x134c07f844c9453 0x117c1f84a2b8ca2)) (q (w 0x1c4e3c08712945b 0xfb2517c45f0fa9 0x1ca41f44a3193ee 0x167c29946a78d4e) (w 0x28d62fe86749467 0x13b251bc45b07cd 0xadc47b4a3988be 0x15ee2bd86529477))))) (q (q (q (q (w 0x1f5a329c64b0d05 0xa6c32c4a3d88be 0x290616d8688947f 0x13c2521c0690121) (w 0x291e1ff8a45926a 0x292641f84a31099 0x292e1ee823d0c25 0x24a526c7a90e19)) (q (w 0x26745034a4f80ba 0x19d24cec3cf08be 0x15fc32b4a518592 0x29561ec841094a7) (w 0xa2614582890c25 0x283a145c9d707f9 0x87c1774a0f8e9a 0x293e1168a4e94af))) (q (q (w 0x18cc251864112c9 0x296e2be85d094b3 0xc2432f8a1307cd 0x1d663d4875894bb) (w 0x196a52fc4b714a1 0xa8c23589151426 0x80c0414a618c42 0x26e64dc85d08107)) (q (w 0x100c531c5ff0a75 0x182c0ec824a94cb 0x24a533c1df0cca 0x169c3384a6980ee) (w 0x29b623583ea94d7 0x29be07980f51305 0xb8a538c78f0f59 0xd0a539c1bd037e)))) (q (q (q (w 0x27243ae4a7593ee 0xf7c25e840e94ef 0x29ee1f0841294f3 0x25241f64a7d81b2) (w 0x264253fc6230612 0x13f42094a8181b2 0x24c41f54a83882e 0x1a12543c8fb150b)) (q (w 0xc0c29b4a89899a 0x2a3631183ec9517 0x1c224b5c96b0ec1 0x287432d47098f32) (w 0x1904548c46b151f 0x100a54ac61f1527 0x92a54bc541128a 0x2a660df82390312))) (q (q (w 0x98a54dc79f0ec5 0x264254ec043008a 0x2a7e50b809d004e 0x2a862d885b31305) (w 0x1df2551c5ff0a7d 0xe4076477d8f1e 0x24544988402954b 0xf3c31b8327083a)) (q (w 0x2aa62fc853a954f 0x14923aec78f0eb9 0x29c43b249999332 0x217c48887f294e3) (w 0x1e043b3491190a6 0x2a6e54d87288ecf 0x1462555c0d71385 0x1bc2556c3b50986))))))) (q (q (q (q (q (q (w 0x3cc078807100e6 0x1c609e81270252 0x17a378c57f0cb1 0x3b413180390046) (w 0x1d7e3c0875e80bf 0x15a011c02301d9 0x15e0af80ed014e 0x1e32388c77d0e21)) (q (w 0x18f432d89c99392 0x2ac630a8641155f 0x1e22559caa30805 0xc9c31e83ff1206) (w 0x24bc31e4ab5884a 0x2ae64ec88fa956f 0x2ade3148ab711f1 0x6a55dc42f14a9))) (q (q (w 0x104420a80a1153a 0x18f44d483ea8143 0x185430c88b49353 0x2afe2ca8664957b) (w 0x22c2560c43301d9 0x1d643994ac38b4e 0xc9c18484030a52 0x7f44c747338a3e)) (q (w 0x2b453687e88eb3 0x183c125498f8c3e 0x2b1e1d88342958b 0x29ba351c6a30011) (w 0x4f4086811300c2 0x2b2e25e84149593 0x230c48a841d14e9 0xed41dd83551596)))) (q (q (q (w 0x105253ac89d0742 0x77c29b4acb898a 0x2b3e0698918959b 0xc9c2a04ad180ae) (w 0x2b5603a809295a7 0xb8a56bc63314bd 0x23dc1008ad984fa 0x2b5c46180d704c6)) (q (w 0xbbc37c87a90f4e 0x8dc33686410592 0x49408647a7900e 0x1e3c39a86c707fa) (w 0x2b6e394872b0f3e 0x10745538915064e 0x2b2c4618637079e 0x25e454e861f08d6))) (q (q (w 0x227412080e11232 0x1e9c4778807046e 0x5640ae87e90542 0x2b76136887b0276) (w 0x268248fc2c9123d 0x34c54f49a185b2 0x2b7e235865a953f 0x1e7c3ce89790c3e)) (q (w 0x190416482ef0df6 0x2b8615088070482 0x1341848a750bcd 0x6140f188d70ad6) (w 0x2a7430f846b0496 0xb4c0e2891912f2 0x2b8447788f705b2 0x9040d08add153e))))) (q (q (q (q (w 0x21ec11b889d11c2 0x1fa40ac813b04da 0x155c0af87cb02ba 0x8bc0e082b48aaf) (w 0x1d6450b42b583b6 0x2b8447788f705a6 0x6842ab82b5153e 0x1954136887b11c2)) (q (w 0x1fa40af81590276 0x245446142b582ba 0x2a7430f846b1596 0x1e7c394891912f2) (w 0x23dc15b82ef0df6 0x227412087a711de 0xa840ac813b046e 0x235a2abc15d0fd2))) (q (q (w 0x61430f846b1396 0x1e7c3ce824b12f2 0xb4c17781c50df6 0x23bc47b82b705b2) (w 0x23a4070855715c2 0x5743f482a1056a 0x2384120813b02b2 0xad6136887b046e)) (q (w 0x17a2abc89d159d 0x6842ab805f80ae 0x21ec15a8237113a 0x24ec20042b584da) (w 0x188c1e7841d0612 0x1e9e102825e8f3b 0x272e32582d90d06 0x8dc47b820104c5)))) (q (q (q (w 0xbbc4b3867894eb 0x38453a49678b4e 0x2a7e15682a7038a 0x23b4136887b11c2) (w 0x29cc47b4acf856a 0x193c53a81c495bb 0x2b740c485950cca 0xd5256ec2370496)) (q (w 0x11d428484f7073e 0x17041438667090a 0x29d454e803d05c6 0xe7e11b88f704c6) (w 0x13de2e889750cf1 0x6843368add073d 0x25f21cfc89d11c2 0x272c47b866505a6))) (q (q (w 0x24641cf88ef0c96 0x2b3c12580b101c2 0x8dc44e88e102b2 0xad4476826d10f6) (w 0x174c3888340856b 0x17a1cfc3b10b4e 0x68415a80b1138a 0x9b443d8237113a)) (q (w 0x86c56887ca80bf 0x2274136887b00be 0xad628f853c80bf 0x142647b8a7515b1) (w 0xf3c20f89bd14d9 0x4941fe45c18c32 0x1e32388c327154e 0x1314208477d8efa)))))) (q (q (q (q (q (w 0x25d63c5863c8f1b 0x99202fc27700bd 0x17424bec18d056e 0x140407649bd8b4e) (w 0x2c448c80a10072 0x170631685c08143 0x15f42d3855109ed 0x23b4348866911d2)) (q (w 0xb8c25b8ae1050e 0x24ac28588070a12 0x29d415b803901da 0x246411b88f704c6) (w 0x86c05687e90292 0x22742ab80570f96 0x2452143c6330cda 0xbbc37d879f0e52))) (q (q (w 0xa8430f846b056e 0x23bc34688ed11ee 0x25e43f48149050e 0x15c3e5821b015a) (w 0x15e44e82410aae 0x35c11b80a104c5 0x9dc44e80571186 0x187c48f405780be)) (q (w 0x21ea02fc2a108d6 0x1c0a050c27704da 0x13de17782878e0a 0xb2417745578f66) (w 0x15e02b80a08e07 0xb5c1328203026d 0x15ac28185e68407 0x92c2cd81850cd6)))) (q (q (q (w 0x29d416889eb038a 0x71244ec23711ee 0x227416889eb14ce 0x175244ec8f714ea) (w 0x268447b49158762 0x258c07281e31233 0x1a344e589eb0496 0x147c29f49c5846e)) (q (w 0x27aa568c327159f 0x227456e4ad994ea 0x2b6244ec69115b2 0x18fc3324ad991c2) (w 0x1eb42e8890b0afa 0x1d943d4878f0ef2 0xc9c2d385410ec2 0x23dc13182b7031a))) (q (q (w 0x19a256ec633046e 0x242c2be8ae18c7e 0x1e3c3bc87ad0ba2 0x15043b087650f52) (w 0xadc0c683270b4e 0x18cc11b88f704c6 0x158c56c8add0a0a 0x2c444e88e9043a)) (q (w 0x23b44e288ef01ca 0x10cc46188e10342 0x297c4ec84008ac7 0x22763198641096e) (w 0x2b424e2c0e500ad 0x190432d4ad18c6e 0x43431b871095b3 0x23bc4a58807027e))))) (q (q (q (q (w 0x1cd43d086c715b2 0xa84235879f0f1e 0x263c3f487290e56 0x158c30f89c5015a) (w 0x9dc45988c3079e 0x10d421980a1046e 0xcfa02bc0570832 0xc9c54b4563864e)) (q (w 0x27aa363c6330b4e 0x22a388c2371396 0xcfa394c039007a 0x19e2395c761149a) (w 0xc9c2d3854114e2 0x107447d47618c66 0x1d963c78764938b 0x20ba3c7c24d1555))) (q (q (w 0x2ada02bc05704ee 0x189c53649cb8c2a 0x2a1e1e78a86949b 0xa2a555c32707f9) (w 0x218a145c7ad096e 0x15e13b805704e2 0xb24320855714bd 0x1c143654ab78c66)) (q (w 0x2a561508a948d97 0x18b44c54add879e 0x297e3208a5e9317 0x2b8e43e82a10fad) (w 0x1a1c34285bb0af5 0x8dc067894a95cb 0x198c303853695cf 0x71416a868495d3)))) (q (q (q (w 0xf40414aeb8af6 0x8fe0b6823e8107 0x170a2e2c5770b89 0xbf419945c38aee) (w 0xcd617e83348667 0xf8a290c3010a41 0xbec18d43e385fe 0xc7617d831c8637)) (q (w 0x67a18fc2fb063d 0x5ac0ce419f82d6 0x15d62ba85a2833b 0x62a0c4c1690311) (w 0x15dc4dd418b82d2 0x1d660b487588b47 0x16422c9c56d0b25 0x15b42c745918ada))) (q (q (w 0x59e0b381928b1f 0x16da0c9c2f30625 0x5940bb43138ade 0x5de2a58ad082cb) (w 0x242a2dbc63711e5 0x18a433a48f38c62 0x259631a89649377 0x297a536c61f14d9)) (q (w 0xab45334a5f8c66 0x2ac63148ab094cf 0x267254cc1c31531 0xd4c487499d8836) (w 0xe0e2598382921f 0x2a5a173c41b05cd 0x18dc55a4a978c6e 0x259e3188966956b)))))))) (q (q (q (q (q (q (q (w 0x1b1a3b0c54f0ec1 0x15bc55046c78a9e 0xe7e2a7839e9543 0x22399c6370e65) (w 0x1a6c00446a18d42 0x26e35e809a8013 0x6ea34dc6d90375 0x1bcc13d41bb8db6)) (q (w 0x9ee37a827a8d7b 0xd1a36cc719068d 0x1c7c1a346db8e36 0x1bd639083468de7) (w 0xe221a3c723068d 0x1cfc22143898e4a 0x110e3a084428e33 0x1af2302c7850c09))) (q (q (w 0x1ea41c446bd8f52 0x9ee3cf827a8713 0x181238cc79f0e31 0x1e0435c46058f3e) (w 0x26e3aa809a8d73 0x1aea364c7050d91 0x1e5c34d46bb8e0a 0x1b663cb86d88d37)) (q (w 0x22382c7990ed5 0x1e640dd40098f32 0x1b6e3cc86da8377 0x1c2a369c7870da5) (w 0x1dd43b9470b8f0e 0x1bce3ba86f28e37 0x1a82359c7490d65 0x1d2437a46a18e92)))) (q (q (q (w 0x1b0e37b86c28deb 0x1ada36bc6f70dad 0x225400d46b78dee 0xd3e1a7801a8def) (w 0x6a17fc2ff0035 0x206400d42fb85f6 0x1c86449801a8e3f 0x6a178c2f10035)) (q (w 0xc0400d42fd85fa 0xd2e1a5801a8603 0x6a1a9c3530035 0x223c00d47239076) (w 0x1cfe441801a8e4b 0x6a3a0c8a10035 0x226400d4749914a 0x1dae443801a8eab))) (q (q (w 0x6a3b9c86b0035 0x214c00d47759116 0x1e163e1801a8f03 0xd5200dc7db0035) (w 0x20741aa40198032 0x3e00783548f0f 0x1e1a00ac01506a9 0x20a437b43559052)) (q (w 0x14860b785208def 0x1c820b1c1630e3d 0x206c178471f904e 0xc060b7830085e3) (w 0x1c92390c80f0e45 0x207c39f4723904a 0x1cfe41887408e4b 0x1d523a0c8330e91))))) (q (q (q (q (w 0x20843b547499056 0x1dae40b87728eab 0x1e023b9c8230ee9 0x1ee43c247759026) (w 0x6e3e8801a8f03 0xe0a3c2c34d121d 0x51c50043838c66 0x1e5e2a98ab48f0f)) (q (w 0x2642399c54b0e65 0x238400780150032 0x34c06489908f33 0x1bc630e86f08f3f) (w 0xa8c5268adb154d 0x1ea62358327079e 0x1ee625f84c90029 0x15d43e1c1e70ccd))) (q (q (w 0x8c60fe82308fb7 0x98240cc1d90315 0x15fc48a481d9342 0x185c4554829843e) (w 0x9cc427483b8c32 0x82416f485384de 0x21ae32589e30d0a 0xffc1eb83290d39)) (q (w 0x169c43048838802 0xb24160887e910f 0x21cc2ac88789117 0x224e2ae88da911f) (w 0x22aa44ac55d10e5 0xa843ea48998aba 0x66417f48a18536 0x1f6c33148a59366)))) (q (q (q (w 0x185430b88d88fb7 0x24561da8510921f 0x186c42d4a018992 0xdbc3ed4ab58c2e) (w 0x157442d4ad187e6 0x107431b87a895b7 0x34c06487208f53 0x34c064877495db)) (q (w 0x18f43be85d495df 0x98a578c5610762 0x201a394c0df0e52 0x9c1254af389b2) (w 0x2a6654c823915eb 0x279e1e983d113cd 0x105a57bc3ad0685 0x77c4c64af98932))) (q (q (w 0x1a124c6c66b0cce 0x12744d84afb8c96 0xe9c1d583469363 0xeae3058668874f) (w 0x175257ec6090825 0x13b24b8c4f312e2 0xf7c4fc449f893e 0x164a4fcc64d09a2)) (q (w 0x13b22c9c6f50eda 0x114424e89b1126e 0x2c0622883e695ff 0x1144581c49d09d9) (w 0x127e228849e960b 0xfaa583c3730ae9 0x1d2c4a6891b11fa 0x1e62584c4ed0e9a)))))) (q (q (q (q (q (w 0x193c3334b0b899e 0x2c0e22a8b02961b 0x199a587c37100dd 0x13443cc4b1186e6) (w 0x19c04a4b1389ae 0x3c00a8740962b 0x169c29d4b1791ce 0xb2c33a4b198a3e)) (q (w 0x15b42b785ce8597 0x2c7632086f09637 0x196a58fc5730cad 0x2c8e14a8b218c8a) (w 0x19ca540c0df1501 0xf9a0f8c1f103e6 0x1642592c2f705e6 0x2c9e2b686d90ed2))) (q (q (w 0x2bea594c68b13c5 0x1a2c57d4b2b85b6 0x15dc10289ea965b 0x15b458f457782d6) (w 0x16340e5865e963f 0x2c861498b208397 0xad201ac0350a7d 0x14ea597c1f303de)) (q (w 0xd2598c37f070a 0x136434240358066 0x1492599c64b05b6 0xd842924b358a3e) (w 0x2b3e3158ace966f 0xad250fca1f0cb1 0x1c543c94b398c56 0x2cf615b86749677)))) (q (q (q (w 0x105259fc0dd04cd 0x5c42954b418932 0x2d061908b408a57 0x278a5a1c6490ce5) (w 0x1d9c3c84b458b72 0x2d262cd8962968f 0x1a2c4994b4b855a 0x1bd43b6858e9267)) (q (w 0x2d362be85e68edb 0x83e10782150dbd 0x1d5210ac68b1695 0x22fc00c800f002a) (w 0x13c44ef8342917f 0x277e30386888687 0x1a12540ca810821 0x192c3458b4b1342))) (q (q (w 0x2d461e883e6969f 0x19da5a9c2d10389 0x246c33bc6790be2 0x123c23e87988cf3) (w 0x2d5e327866896ab 0x1e625acca710ced 0xc8420a4b5b8c9a 0x278c1048aea96bb)) (q (w 0x19925a5cb4b15f6 0x2d7e0e289eb0b36 0x2c5a580c3d11601 0x19ca473c8e70032) (w 0x19e43a54b178c6a 0x228c26c87f68cf3 0x2d8e06e894a96c3 0xf0a5b2c44f09d9))))) (q (q (q (q (w 0x11942764b678716 0x14862bc852096d3 0x13b42bcc94f07d5 0x278c10485c296d7) (w 0x19043384b6d95f6 0x1664245891296df 0x89c03b809096e3 0x16ec16e8682844f)) (q (w 0x2dd603a808a96e7 0x14925bbc93711f1 0x2de630e83070b16 0xadc1608af30d11) (w 0xdf41bc853a95e7 0x1dc63b8831296f7 0x2df617a82f30675 0x6da5bfc4a909e1))) (q (q (w 0x133c2074b81831a 0x17d42fd8aae9707 0x2e164d3863c955f 0x13b44f8874f0be2) (w 0x2e260518104970f 0x3125c5c7530f25 0xebc2784b8d8d7e 0x28e62148a38971f)) (q (w 0x2e41324b91829a 0x19044924b93831a 0x81c03f49258b4e 0x1a0a03fc1350266) (w 0x19044dc42078b86 0xf3c4d449b98afe 0x1a443314b95883e 0x258a5ccc595172f)))) (q (q (q (w 0x8dc346881d03c6 0x87c5784b9b942e 0x211c30c842b0c52 0x78c0c485951092) (w 0x9820f1c84d0afa 0x8dc3278a7505c6 0x78e0f18664973b 0x18a410f857d15e1)) (q (w 0x211c33486190856 0x78c348850b1092 0x3845cd884d173a 0x211450b8af512e6) (w 0x56411b8241101e 0x211454f815f0f76 0x154c31e41e3901e 0x14b41f186128a17))) (q (q (w 0x199c0538a9908ea 0x14241718a170cca 0x2e7411b8a7504c2 0x1a443b0884687c7) (w 0xf9413183e3031a 0xfd41648121046e 0x1c821f1c84d096e 0x2c407680a70072)) (q (w 0x142611b843304c6 0x2d4a296c23704c5 0x12644218137030a 0x240c4d683fd159e) (w 0x18642a9863d0f12 0x27ac50b83271092 0x14b40c6819b007a 0x211405380b10e42))))))) (q (q (q (q (q (q (w 0x25cc20e83cf101e 0xf8c3f8824103c6 0x78c4b98509107e 0x142441f86330482) (w 0x2e6a0f1c84d03c6 0x21140f1868d0e22 0x2c457641e3901e 0x165433141e383c6)) (q (w 0x1426139884887c7 0x173a0f1c1e3106a 0x20dc42447618efe 0x1e8c4e841e383c6) (w 0x1eee3c589a30c7a 0x1eea421c6a707ce 0x2abc53687bb929a 0x10ac422c46b0c3e))) (q (q (w 0x246c47948478aa6 0x211e423897293a3 0x100a54cc0ad0fa5 0x25341f64a9f864e) (w 0x2d4e31e878b15eb 0x20d25cdc62d079e 0xa844234b9d815a 0x212c1398b9d0fa6)) (q (w 0x18f20f1c84903c6 0xc9c1cf48478856 0x130c01d8334873f 0x25725cfc4110826) (w 0x98a4aec43301a2 0x2e8e0768ba18072 0x1002483c90709dd 0xc9c1ff4ba58bf6)))) (q (q (q (w 0x1d2c48185b6974f 0x13b449a84009753 0x2eae1938952926b 0x10425d6c413107d) (w 0xa8c5c34baf81ae 0x13c25d8c61b08ca 0x1eaa5d9c63d1716 0xa8c47c864113de)) (q (w 0x17ec4f84bb588ca 0x25343138a4d0546 0x2ede22e84ed0e9a 0x2eca5dcc5610c79) (w 0x1f4a5d9c561075a 0x33c3f881410156 0x2ea42784aed95da 0x2ef62d386769777))) (q (q (w 0x26cc2094bbf8592 0xe4c19a4bc181ae 0x24d25e2c4111787 0x1fc41e7862d094a) (w 0x35c0678aed107e 0x20fa576c4290172 0x2f1e24c84a50822 0x20fa5cec5091739)) (q (w 0x2f262528bc707c2 0x3b25e5cbc50825 0x2f360288157019a 0x2f3e2d483250a75) (w 0x2f4616484ab1779 0x13ca5e9c0a70e41 0x1c82512c5d3144a 0x292420883e10162))))) (q (q (q (q (w 0xadc5848ae70932 0x8dc30c842904c2 0x2b9c426845f15da 0x2c2420a8a4897ab) (w 0xe402280ed025a 0x9841318bd5056e 0x18642148ae7109a 0x292622f8aed046e)) (q (w 0x20fc17f8a9d0829 0x12642528bc71792 0xf3c5d6480f901e 0x2f4c54e83eb079a) (w 0x203c51c874d129a 0x8dc30c8429029a 0x117c57680b10fe2 0x20dc52488410fa6))) (q (q (w 0x20f428488351092 0x1f4c0f18841029a 0x142441a80b5173a 0x1fc6504865e8a13) (w 0x13a2407c59f0cd1 0x18b4252863d1716 0x20fe55185b6907b 0x99448189ad031a)) (q (w 0x18f415b80b90f12 0x18b430a89cb0f2e 0x2be2504c3270aa6 0x1d4c1f584ed079a) (w 0x18f43c58793129a 0x53454e862b0aa6 0x186421b872108be 0x2d405882370fa6)))) (q (q (q (w 0x39405680a712e6 0x21241398837106a 0x142420c81e31082 0x1c860a6899c8a13) (w 0x1f4e39d87b11779 0x129427848378b6e 0x188c5084973828e 0x28463c4863c933b)) (q (w 0x13a42fc83390a7d 0x288c3b3874b0cb6 0x1cd439c8903120a 0x11741e7861f0b6e) (w 0x1e9a524c3270c6e 0xf6420947a78412 0x2bb60c681769547 0x2be62be83a10bc9))) (q (q (w 0x13b25cec18d04c9 0x74c59349ff93fe 0xe0e1c18388975b 0x246c48185ad0646) (w 0x2f264a2853a978f 0x15ea535c63114d5 0x268434386850f4e 0x2f4e184899a8af7)) (q (w 0x2f56311851f0a96 0x299648189ad14c9 0x174a5ebc1ff0d0d 0xfb25ecc5130742) (w 0xaac4f44bdb9332 0x1b1e1e786c68557 0x274632089d10f35 0xfa2352c6a507d9)))))) (q (q (q (q (q (w 0x149a4f4c4270612 0x24d25eec51f0a8e 0x114c24d8bdf87aa 0x2f8601483f288a7) (w 0x2c925f1c335081d 0x13b2592c45d0c3e 0x106c251845f029a 0x2f9e2dd868697cb)) (q (w 0x2fa6343820b026d 0x30425281411269 0xbd42b08a1a97d7 0xf0428b4a1b85e6) (w 0x1ad40324bed8d22 0x21a6137886897df 0x245e1ec8431122d 0x21425f8c3a10a25))) (q (q (w 0x2cec19f4bf384e6 0x6400782f09677 0x2fde0de806e97eb 0x2dca5fcc2a115b1) (w 0xe4c2094bfb8c96 0x51c2764bfd8822 0x3006320896497ff 0x300e20780430821)) (q (w 0x14ca602c3310829 0x1042094c078b2a 0x149448085ce9813 0x302e05a88509203) (w 0x18f249ec93d1101 0x1584606c7150f26 0x2d449e4a1b9436 0x21a6434889a927b)))) (q (q (q (w 0x18f2607c3ed1101 0x545fa4c118a92 0x7f42f24bf59122 0x301606a8c049827) (w 0x12f44da4c158986 0xbd459d863c936b 0x130c5fa4b3b85e6 0x19442264c17897a)) (q (w 0xe3c3434c19897e 0x5542894c1b871a 0xec42e94c1d890e 0xf7c6014c1f843e) (w 0x308e14d865e9843 0x220249cc9390ced 0x1ac04a4c25816a 0x1a2c5fd4c27877e))) (q (q (w 0x2d2e3458b4a97f7 0xbc22f0c5bd0bc1 0x13b2614c05500b6 0x1042615c141094a) (w 0x2d46074c2d87be 0x20e413a8850981f 0x14d41788183030e 0x105430683e10662)) (q (w 0x21a444d80d70822 0x2534592889e84eb 0x18f444b878b0b2a 0x220430c85531436) (w 0x18a430683d90a62 0x22244518413085a 0x9d460b84d50726 0x9d6434889b01ae))))) (q (q (q (q (w 0xebc3ec815b0f81 0x1c543a9833b1472 0xbcc17a863d0f26 0x3b409d8619085a) (w 0x2c941f98880964b 0x133c44488a30c52 0x104424c8c17088a 0x154c13a8bf507be)) (q (w 0x9d643480d71136 0x2ec4558814116c1 0x222444f842d0546 0x1264227847f0916) (w 0x104442883f30fb2 0x35c1ec80b5015e 0xbdc5a947d990d2 0x10ac44fc61905e6))) (q (q (w 0x9d43ec8881164b 0x214213ac89b0aa6 0x18ac13a4b538a5a 0x29c61442759136) (w 0x9dc139883910a2 0x9d644d827516c3 0x2ec644484a50fed 0x12944518ae70fed)) (q (w 0x24f460bc8690946 0xbcc17a827310a2 0x24f64448275110a 0x100c48187890a15) (w 0xbdc17a80b9185f 0x302c4404c318c5a 0x1c9c1f682731867 0x14e261ac2f305ee)))) (q (q (q (w 0x604125891903ce 0x15c0f18851046e 0x21a4448881b04e6 0x240c1fe84b71146) (w 0x30c449587f7186a 0x221431682f705ea 0x303a0f1c93d04ea 0x78a3fbc2f305ee)) (q (w 0x9d4442842516c2 0x186430d8c3283c7 0x211a0f1c89b03c6 0x18ac59242758c32) (w 0xe4c5fa481b8a8a 0xfcc2098411088a 0x78c2a283d90fb2 0x1f023ecc86901ae))) (q (q (w 0x2202423c0ed02be 0x226c0f187d91036 0x2df41d887c08fb3 0x1e4c444871502be) (w 0x3b430d863d1436 0x2a405a8c2910a2 0x222240dcb251102 0x286c024804d108e)) (q (w 0x186c60548479676 0x220440d8839108e 0x206e44d8545164a 0x57c0ab8bb107f9) (w 0x1e2407687c11206 0x2cec31e8049009a 0x220405a88510c36 0x18b417b82f5164a))))))))) (q (q (q (q (q (q (q (q (w 0x225c2b38839084a 0x18b40f185451036 0x1f64442889b084a 0x186405988808f83) (w 0x240c3c4863d1037 0x34c064840305e2 0x18b421287c10172 0xbdc17a87d9110a)) (q (w 0x226c0f1854510d2 0x1f064818a1083c7 0x35c44282f7185d 0x206c05c82f50832) (w 0x21a406980c905e2 0x226a3ecc1e31136 0x35c44287d90c5a 0x18ac44d47d990d2))) (q (q (w 0x13c35986d49037 0x6d40c08bf28d67 0x16543458662908f 0x106444f48918c96) (w 0x186c5a9489f8aa6 0x1e2429f863d031a 0xbd439c89030ece 0xc4a49ec86905f2)) (q (w 0x26b429f853b03ee 0x286c31e871b0f12 0x2144062861b0d7e 0x100c1fe8c17094a) (w 0xbdc1a282f5127a 0x93417c8007000a 0x992003c55310d2 0x18f40c685eb167a)))) (q (q (q (w 0x1d9c3c487b10a7e 0x128c39c89030e76 0x2224442800713ea 0x227c44084350862) (w 0xbe417b82f50aa6 0x1f640f1841910d2 0x18f2003c89b1036 0x11419a41e3968e)) (q (w 0x1c2ae888c868b 0x9cc44d471b9136 0x221630882608fb3 0x244a444c48107e5) (w 0x1fda44fc4810d1a 0x223444d8617129a 0x25d43ec8851000e 0x1c446889b0c2e))) (q (q (w 0x10ac44d40079036 0x1f663ec8851184a 0x1e3ec871b000d 0x1c6e01c803b1781) (w 0x302a3fbc2771135 0x20e240dc89b04e6 0x29c5f9488d8fee 0x1a178c89b05e2)) (q (w 0x154423493d8052 0x20e449e82f10332 0xbc644d88690fee 0x16ac0b383b10d65) (w 0x1c5429d853f16fa 0x2cec3c48793135a 0x159c44b862b04ea 0x1400182f50342))))) (q (q (q (q (w 0x1f64434824d05f2 0x206c440889b0c32 0xe44682f10a8a 0x206c0018029063d) (w 0x13245a24003800e 0x1e16d8266800b 0x5400780190e49 0x2c439242f1915e)) (q (w 0x8e412542f5814e 0x50450542f98302 0x59a18fc45f140e 0x1ace29d853f03ee) (w 0x2d5a3ecc54f179d 0x288a3fbc1c513fa 0xf7c4da481b88ba 0xa14081483988ea))) (q (q (w 0x211e4d08652850b 0x198c0f3827d0389 0xf7c5c148818cce 0x225e1428132911b) (w 0x22be32082a31399 0x24f61d7814509e1 0x25d606b84330829 0x82e105839d0b85)) (q (w 0x27c2399c3cf0e65 0x58a4dac4650542 0x34c06481638162 0xeb45d484e8939b) (w 0x284606b84129417 0x203250dc0df1309 0x13144ba480d84ee 0x2c9618485289447)))) (q (q (q (w 0x2cee0cc80d304c5 0x58a59ecb470a79 0x27341318199014e 0x2cf431e4163846e) (w 0x20b40b1880c939b 0xf040af809282c7 0x58c1378814901b 0xd7c19d4163905a)) (q (w 0x2cf65ac853c902b 0x105a5a2c36f0635 0x19c25a3c6890c12 0x19625a9c6410946) (w 0x1e2c13a4b578b1e 0x2d66184855d0d4e 0x20425b0c3af09e5 0x58e416816304e6))) (q (q (w 0x146a408c22314d1 0x166c335482d871a 0x57c1e0851894d3 0x2e0e5388a6a96fb) (w 0x280217ac0b505e9 0x15245674a018d1e 0x2ce62a48b38959f 0x2c623c2c4790f09)) (q (w 0x156c4144b198a8e 0x72e30e81ca9053 0x1cca457c621115d 0x15b42c94733883a) (w 0x1d6e311875a8b27 0x1eea5cac62d1729 0x17bc55747bb8c2a 0x1b1e20e86c6955f)))))) (q (q (q (q (q (w 0x1ea2532c63714c9 0x187450f47a98c4e 0x2ec62168bb2943f 0x2e1a5d9c4b3178d) (w 0x10845244b878c2a 0x2d662158b589493 0xf22504c4251411 0x14221e4c3cb0692)) (q (w 0x18c458c43cb84ee 0x2d4e3198b529633 0x2e52399c6230e65 0x128c41b4b958c32) (w 0x2ed63108bb4906f 0x29ea5d9c3a51765 0x270c4524a7b813a 0x2cf24e1ca7d0826))) (q (q (w 0x116c1a34a7d8c62 0x240c5554b3d88a2 0x278a5e7c727178f 0xdbc3354bf38d1a) (w 0x302e193853a97eb 0x192c3094c0f8a3e 0x166c156866a982f 0x100c0198540984b)) (q (w 0xd1c35183290b4e 0x240c2ff85f31766 0x26a2194c163135a 0x17fc2f685f30856) (w 0xbe01781668be7 0x26a602a81990369 0x2e2e31e8b8b09e5 0x30a6008800b016d)))) (q (q (q (w 0x12ee36d87470975 0x14923a3c637153d 0x17fc2f783070b02 0x30c61ef8416985f) (w 0x4dc09c81510205 0x30ce1d78b8a8273 0x30d625584a5118d 0x30d43fe84a31015)) (q (w 0x30de2528bb0986b 0x30e6314862f10fd 0x30ee316862f10dd 0x30ec43d863b1185) (w 0x30f60cb81b09877 0x174a416c82d0a29 0x164a0f7c1ef03ee 0x164e2e785d3039a))) (q (q (w 0x30fe32384ad0ce1 0x58c25684b31305 0x310e3468b2a9883 0x3116278835909d9) (w 0x29ba038c16300e1 0x58c5644a6f82c6 0x2a860b18aa09593 0x279a004c1630011)) (q (w 0x58c35149e782c6 0x1a760b1869c8d47 0x1b7a350c1630d41 0x58c37046df82c6) (w 0x1b760b186dc8dc3 0x6ea34dc1630d35 0x58c44141bb82c6 0x260e0b189829107))))) (q (q (q (q (w 0x28d20b1c163041d 0xfc17d420f8bee 0x1e3c054808f0826 0x21ec3e5805d01ae) (w 0xfcc5f08b0f1186 0x17dc1ec88c28bef 0x28d621888c28bef 0xf9423881070bee)) (q (w 0x159c5c04471889e 0xcdc19c88d70a7e 0x1f2c1f6805d0612 0x16dc23888b311d2) (w 0x260c3a181c7042e 0xe842e6837d0db2 0x15bc27684f1188a 0x83400185f90bd6))) (q (q (w 0x6640db433983e6 0x26442b3847180aa 0xfcc5f080a9063a 0xe4c26f834d08f2) (w 0xf6406b84130822 0x138c47484211186 0x109c4598bd10832 0x48433688ed10f6)) (q (w 0x12ac164820d11f2 0x1bec17783390b9b 0x240c4d689a30ea6 0x51c37486ef0dd6) (w 0x26c447c867711fa 0xb2425586750c92 0x17de05787e68673 0xea4292836109dd)))) (q (q (q (w 0x16cc0b98983060e 0x23a42b388d70b62 0x1c0447f875312ce 0x15142b782ef0df6) (w 0x12ac2e6893c8ddf 0x1f9e05787e88b9b 0xfbc0898b0f9166 0x23fc292836106ca)) (q (w 0x1d5c3a686c9129a 0x235c55083070b9a 0x51c47482210ace 0x17e42f589b111fa) (w 0x6ec37185450006 0x192433b81f30ade 0x2f4416484ab0cea 0x26c433b86ef0392))) (q (q (w 0x91c00186490bf2 0x9cc13885090672 0x83c33a85eb04d2 0x7ce16481470956) (w 0xf840758bc514f5 0x1d2c48185b71186 0x1e7c4c887cb0b9a 0x8340dc805b00ba)) (q (w 0x26a425582c911fa 0x7444c145cd90f6 0xebc277808906c6 0x2bc0b040898092) (w 0x109c06b88b301da 0x16dc49e88c30832 0x21604284e30242 0xd8e05280ab1321))))))) (q (q (q (q (q (q (w 0x16c42d980890109 0x216001856f0956 0x1f2c02e822d0371 0x1d4c2d3808511d2) (w 0x1bfc38089030d72 0x7cc2e682ef0df2 0xce4123817110f6 0x9cc13482710a12)) (q (w 0x19dc10788fd028e 0x19d432485eb1362 0x22ca042c2c90956 0x9c42844089884e) (w 0x216318808483e7 0x2f2a107c235048d 0x230c11ac0d707b2 0x21ec21384211166))) (q (q (w 0x21ec23883398832 0xe7404745cd841a 0x16543fb85e300de 0x2d3432c406f8692) (w 0x23b434a86210c82 0x1bc0c546b98cda 0x14a419b853e80df 0x23fc312854b0a3e)) (q (w 0x1bbe3d687650f56 0x1bc53dc5c50bc5 0x235c0be81830b2a 0x65431886b90dde) (w 0x6dc4d28171031a 0x1f2c474805d0372 0x113c1d0893d075a 0x9042e684ed09e2)))) (q (q (q (w 0x241425584e30cda 0x8343d887530f56 0x21ec47081f305de 0x1ecc143827304d2) (w 0x1be0a382c9010a 0x17362b383ad11d1 0x884371820f0375 0x147c5978527039a)) (q (w 0x1ab41d683af0c62 0x1d943d588ff0f66 0x18942a288df0f5a 0x9ea107c5cd11ae) (w 0x6ec2c8864501ee 0x1b9434e85250e0a 0x88419583370dc6 0x147c0c68b2f0a7e))) (q (q (w 0x1f2c02e81b10c62 0x5d41d683af0752 0x83c0b882430392 0x23fc2e688d70c4a) (w 0x8343d687650f56 0x62a07bc54511be 0x6c453983f30a5e 0x66445988a504ca)) (q (w 0x4c005805501a6 0x21ec19c84270022 0x13c4277844f0832 0x7cc001806f01ee) (w 0x834139826904e2 0x1ec4143875305de 0x19b412080850f66 0x51c25582c90242))))) (q (q (q (q (w 0x98c0ca81c480df 0x29f2042c60b0c9e 0x3de28f85a70a8e 0x6ee0b286a10d9d) (w 0x56c0f9c05d01d9 0x1b743698166841f 0x1fa410787ca8487 0x9ee1d685d2841f)) (q (w 0xcae251841b1611 0xce624d845116d5 0x1e7c4c8805501d9 0x147c5e9452f8156) (w 0x3c00a87728c4b 0xd1a35cc8cb0032 0xc8c19d46cf8d46 0x5345b446e38746))) (q (q (w 0x1bbe21189f48dcb 0x1c163a785ef1709 0x3661f080d90821 0x198a1b6c36d17e9) (w 0x187452e48cb8c16 0x295606b8a5493eb 0x11b636c874308d9 0xaca52ec3350829)) (q (w 0x1c7253ec1bd0382 0x28125a6c4a10936 0x2816132881d032a 0x229a5b4c9a10d11) (w 0x1b3a5c0c4250856 0x11745ff4b85860a 0x2f2e06b8262978b 0x1bda04ec09d01d9)))) (q (q (q (w 0x242a5e9c0c901a6 0x169c4dc490b8c82 0x23e42588aa09373 0x2d742a04bf58ce6) (w 0x311e2c3898296bb 0x1bda624c3270675 0x142237bc0a70162 0x1045524c4b80ae)) (q (w 0x313606b80ec954b 0x2382627c3cb11c1 0x9cc42f4c5184de 0x12041ec8be090bf) (w 0x31564d9841098a7 0x149a62bc0cf04c9 0x1b820e7c1cf03aa 0x2cf462cc28f052e))) (q (q (w 0x26e62a389b898b7 0x2aca41fc327107d 0x195a559c32f0186 0x302262ec64308ae) (w 0x26b441f4c09808a 0x69c29c483f9206 0x16ac4c141a78352 0x1bde0cc86f68353)) (q (w 0x317e22e841b09d9 0x1d1a630c6410cb1 0x1a8436a4c639206 0x319e25184e898cb) (w 0x2e72634c2b718ad 0x284c4ce4b9d819e 0x18c44ed8a6a98d7 0x17fc3b28c0a98db)))))) (q (q (q (q (q (w 0x18c45358c6d0f5a 0xcd2637c3270b4e 0xc241f64c71807e 0x31d622e8b5898e7) (w 0x19c2504c4a31411 0x2d4263bc4a70b62 0x1a6c3b44b5188ae 0xc1c59b84f28d37)) (q (w 0xaf45a14c798752 0x31ee2d685d29687 0x13ca63ec64114d5 0x8444c14c7f88b6) (w 0x320e55488f29903 0x6342a04c858b4e 0x8dc37b8262990f 0x1bdc0588bd28def))) (q (q (w 0x2c165828b268def 0x29ac5e9c5f90a79 0x1bdc6274c898b4e 0x13ca37bc8e110be) (w 0x314443b485f829a 0x30c34e46f78dee 0x6460c88ab290ef 0x23860c681710361)) (q (w 0x2522559c62b0c79 0xdec2e949498612 0x13346214c4f870a 0x31463468afa9887) (w 0xf9a645c32f0805 0x11ba59bc30f166e 0x11ba3a2c6f30e8a 0x18fc338446f8e86)))) (q (q (q (w 0x19145ab47438cd2 0x115c36c89830ed2 0x2372237c6d908de 0x87c2ea47698b9e) (w 0x323657387fe96af 0x8dc131816b1231 0x32344384c8f8dee 0x324632583e2991b)) (q (w 0x115c4c1829308dd 0xc2c19186ce88df 0x324e05687ec8d9f 0x325643c8ae71009) (w 0x325e644897d1779 0x1ede0ac815f0f6d 0x14da165c6490595 0xb1436e4c998b3e))) (q (q (w 0x224446e42bb8576 0x21944488860858b 0x100a36ec86710b6 0x34c3b94c9b817a) (w 0x23745a788e4993b 0x3c405d809a993f 0x216434888608137 0x209c64f887481e3)) (q (w 0x181c2984c9f8dee 0x328e31f86809943 0x27f20e2c6f70389 0x1bdc3ac49fd8dee) (w 0x268637b89a08eb3 0x2baa4f5c6f713d5 0x1bdc3884aeb8dee 0x246637b89188e23))))) (q (q (q (q (w 0x3a40ec6f71039 0x1bdc4c6400f8dee 0x5637b8014931b 0x1ee200cc6f70031) (w 0x1bdc5a747b98dee 0x2d2e37b8b4a969f 0x15ea5afc6f716bd 0x1bdc440457b8dee)) (q (w 0x211e37b88469103 0x2da23fbc6f70fed 0x1bdc5024b698dee 0x21637b8084940b) (w 0x238a37bc1a10795 0x32464e4b1f963e 0x32960078774993b 0x1fb206dc0db04c9))) (q (q (w 0x329e3eb87cf15ce 0x1f823d3c7a716d1 0x1daa654c859015a 0x1452655c00f0032) (w 0x5ac13180e101ca 0x8dc34689410af6 0x250600c873e8af7 0x1d1a656c94d1339)) (q (w 0xeb45c549319262 0x3292658c619195f 0x14ca659c019002a 0x32d62b3817d0b2e) (w 0x159c0be85970a71 0x33c16d8a04996f 0x252c30586849973 0x12ea65dc0cf05b6)))) (q (q (q (w 0x10f62fc843d1662 0x2cc618d805b0371 0x2f9a575cb7315d5 0x7125b9c9eb05ba) (w 0x8e44354be785ba 0x1f444b8136997b 0xd4359407d819a 0x32fe137887e912f)) (q (w 0x21f2660c27310cd 0x544a04cc384de 0x16ec4f54941801e 0x159c2ca8538998b) (w 0x1f5c0a68cb0998f 0x332628f85289963 0x4da665c2a710d5 0xb745f44ccd8416))) (q (q (w 0x1e9e32587a685bb 0x1faa5f4c26f0fad 0x2dcc4994ccf815a 0x2b45f44b738d16) (w 0x33465ca845f17d3 0x329a3d3c7a713d5 0x117c668824d015a 0x1e42668cb95094a)) (q (w 0x2b43eb47618ec2 0x15f43b0863c99a7 0xdec1c28663192a 0x12ec325868d16e6) (w 0x334c235846910fa 0x186464687f5102e 0x113c24c841f0c5a 0x21a46688b950872)))))))) (q (q (q (q (q (q (q (w 0x9bc438476184de 0x2fa2646ccd116e7 0x25a25f4cb9508d6 0x126443e868d1996) (w 0x1d840908b95089e 0x1d861378be9191a 0x5e40bf8c9d1231 0xab43d3417f9046)) (q (w 0x32a423588cf142e 0x1bdc420882302fe 0x8dc6688b950932 0x1bdc54c417f8ec2) (w 0x2c459d801a8f4f 0x11ac3d380ad014e 0x1e9e3b08237172a 0x208e37b857b1095))) (q (q (w 0x29c0588b3b0e7d 0x5fc3d388230af6 0x113c24c8761046e 0x33c666417f972a) (w 0x174c10f87bd02a6 0x1a243bf88610b4a 0xb6c32587910d16 0x219431e87d51656)) (q (w 0x117422f84e50fe6 0x107c3168619094a 0x9bc4278b950932 0x2b340d8476182fe) (w 0x268430786ab02fa 0x66402a826504c6 0xfb457787750606 0x253440980a50156)))) (q (q (q (w 0x11ac3ea863d0f16 0x107c3168619079e 0x213c37b8835172a 0x22023d3c17f04de) (w 0x192c342882385b2 0x1e9c4328a998d1a 0x9bc427876110b2 0x113c24c817f1026)) (q (w 0x34c4af417f972a 0x5fe139817e8ec3 0x1e9e112822b0389 0x257e09b820b0d11) (w 0x82c2e183510271 0x59636681648273 0x285a366c0bf1915 0xb440e24be98302))) (q (q (w 0x147c3594c8b85ae 0x1fb40568866991b 0x32760bf8b9508d6 0xc2c34e80bb0e8d) (w 0x18b420f86cd1146 0x9cc64e46cd879e 0x117c6498cc0993b 0xfb2668cb9502fe)) (q (w 0xf3c3c5894d0d9a 0x12ec31e841f0c32 0x107c31686190e3a 0x11a466888a30872) (w 0x10e60bf8b951926 0x2fa462b82d713d5 0x24b42a088db031a 0x12d440581e31066))))) (q (q (q (q (w 0x18b430c837f070a 0x21fc37b884d083e 0x78c3e0843883c7 0x23c420f862d0c32) (w 0x5fc660817f193a 0xe6426e417f84de 0x28120f1cafb0ca6 0x166c489437f9342)) (q (w 0x1e9c2dd85e48873 0x19941b482a713d6 0x12ee32585990cc6 0x11a21cc68b0871) (w 0x6a26ec19700f6 0x1b360078019002a 0x32ec30584db040d 0xbba103c2db1296))) (q (q (w 0x2f1c3c447c1965e 0x18b420f86190c7a 0x5fe0bf884d879e 0x62a451c0151955) (w 0x23c60d881b70ace 0x1e22502c30b1709 0x16cc2374b8598c6 0x16bc339446f9216)) (q (w 0x318e6458c56978f 0x19cc0e3830908dd 0x6c3b082b71916 0x17043e787d70fa2) (w 0x1e2448d89050c82 0xf3c1f6835d0006 0x18b431e878b129a 0x5fc5ca8619083e)))) (q (q (q (w 0x6c40ed8c8a88df 0x2fa402a87610332 0x20c446c873f0302 0x285c0bc8c8a8b83) (w 0x209439189eb0ec2 0x23ca412c0b1014e 0xadc60588318bf2 0x5ac4158c570b4e)) (q (w 0x6045f48cc713d6 0x29c05885c1104a 0x209616b899e8b83 0x6c22e0c0cf0b82) (w 0x664649c9eb03fa 0x6045f480550ec2 0x20243f788010ff2 0x170605880a70b82))) (q (q (w 0x150447982c702cd 0xc9c35985a70bf2 0x6040158cc710f2 0x1704376887d0ed6) (w 0x246c4d686f70612 0xc0c05880a70f12 0x1e2c4a683cf07da 0x186420f862d0c7a)) (q (w 0xd7437a86d508de 0x29c0588b9507da 0x1e2c4a683cf015a 0x18b420f86190c7a) (w 0x12cc25684b70946 0x9bc00183cb02fe 0x18645cd446f909a 0x32dc44345c1883e)))))) (q (q (q (q (q (w 0x1d8415b8c8b0ce6 0x1f5405580a50eea 0x1ace409864108d6 0x145c07883290069) (w 0x281401683410742 0x21443c98715135a 0xc14185846f10b2 0x18f43c489030806)) (q (w 0x18b420f861902fe 0x15f40d3402d879e 0x83411485d118c6 0x307c1d087bd012a) (w 0x331c43085a70b26 0x1dd402d8025004e 0x30a4193802d012e 0x1acc4328745020e))) (q (q (w 0xc141848b95089e 0x246c1f281590d56 0x18f43c8877f0f12 0x2144316841f0c32) (w 0x213c40986f7106a 0x216425984ad0932 0x5fc25b87f30946 0x21342e0830308de)) (q (w 0x145a016c27304de 0x71204bc691076a 0x1742083cc8b0d52 0x1654650417f8b5e) (w 0x1d62194c3e30ace 0x1d844d4847105a2 0x59c369871c88df 0x1ace1ac833a8b83)))) (q (q (q (w 0x15c42b7862d1815 0x18f43c489ad005a 0xb620f862d0c32 0x2a6220fc01f18c9) (w 0x25140bb46f78912 0x76c4d048098e8e 0x1e7a426c25f0362 0x275c55549458162)) (q (w 0x117c2bc4b958f5a 0x324a2bcc3cf17ca 0x26144c84b9b8492 0x8dc4a280b1014e) (w 0xa845484985805a 0x18c4ad4a918c82 0x2a9a187c469061e 0x12dc5ca495b889e))) (q (q (w 0xa2c52f4b9594be 0xb44c288628517 0x283e4a68a0e930b 0x1bc2632c17d1465) (w 0x31ac56c49239246 0x2642649c2a108d6 0x1fa264ec0c7019a 0xb41e780ad1926)) (q (w 0xedc1de87989927 0x2d860a78b609943 0x32ae25281471269 0x10f45064cd18182) (w 0x1d8c3d1865b064e 0x1a9c4d1858b0e6a 0xf3c184899d13ea 0xa84235812109c6))))) (q (q (q (q (w 0x1a9c39a8746941b 0x304669c3cf0612 0x1fa42358a0d100e 0x30ec43d8869005a) (w 0x2b4649898507ea 0xafc3e04a0d805a 0x1b94591849b1306 0x1d343b187a30dc6)) (q (w 0x16342c586fb0e1e 0x26744fa86a71346 0x53423583cf0612 0x1fa450688cd0542) (w 0x2b443483f51876 0x1f06016898510f6 0x264a4facbeb100d 0x130403b879913d6))) (q (q (w 0x1a441e08a4f0996 0xfb203bc82f17da 0xf3c1848a0d9262 0x2fb6265879897d7) (w 0xf3c39988e11011 0x29c4c84733844a 0x1ccc404c05b00aa 0x25a399c82f13d6)) (q (w 0x2bd437d40978996 0x238616182ef079e 0x1f6c331836b0a2d 0x324e325868d099a) (w 0x21c4c181f9183d 0x1cb435d8bb30efe 0x42c1f687310e4e 0x87c470829d0522)))) (q (q (q (w 0x116423483cf0762 0x88c2b481b8810f 0xb82085c9eb0492 0x7e6111898d09f6) (w 0x13e41de8bf705c1 0x42c0fc80930116 0x29c058899100ea 0x17403b892b1926)) (q (w 0x1de0ac80ad105e 0x2c41248c3d1321 0x27ac1128809014e 0x7e6476810b905e) (w 0x19ac32685990f31 0x1a4404b81f90cce 0x23ba0fcc15911da 0x7e44748c93010e))) (q (q (w 0xc2403b87cb0292 0x2e40ac80ad0fd2 0x21ec434844f17d6 0xb446688ed0a46) (w 0xb862de85e4810f 0x13e64f58661044a 0x29c058807d1321 0x12143cc84cb0b7b)) (q (w 0x2b40fc86bb88ea 0x307a404c8ed02b2 0x1dc47787cb0b4e 0x1aec47481591926) (w 0x334c05c80ad1012 0x5644ce872d0efe 0x23344768523079e 0x267203bc087005a))))))) (q (q (q (q (q (q (w 0x2642043c8e9141e 0xb408546bb80aa 0x124c2698aea8217 0x85425d810b1266) (w 0x23bc325882f0d16 0x138c05687e90af2 0x534043802d07ca 0xf3c05687e908be)) (q (w 0xb44768077005a 0x12dc55c8ad680ef 0x199c477863f010f 0x256c348873312d2) (w 0x29ba085c0c1005a 0x49c33b8219070e 0x1b2c3d882ef0252 0x23ec39e873b050e))) (q (q (w 0x145a1c3c13f096e 0x2334346851101d2 0x12ec24c879c8977 0x1a3433187db06d6) (w 0x11a41c388ef0c96 0xfd461d8869089e 0x21ec16080c10a46 0x7b414688e9119a)) (q (w 0xabc3f4882f13d6 0x42c0608cd3100e 0xfd461d8807119a 0xe1a157c02d10f6) (w 0x2cdc4c18745053a 0x17e421d85ad0b5e 0x1ec456b82cb0cee 0x1cd439d894d11fe)))) (q (q (q (w 0x25a447784b711f6 0x233447683cf089e 0x12dc54342cb805a 0x13240df886a870f) (w 0x11d424287990aea 0x23bc346896912c6 0x30ec43482cb070e 0x304476852307ea)) (q (w 0x233443d88070582 0x42c157802d11d2 0x23b41fa8c3b119a 0xb443d8077100e) (w 0xabe05687e88217 0x12940a3893508be 0x1dc40380c10216 0xfd461d887b079e))) (q (q (w 0x1de4c287c1005a 0x42e016846b055d 0xb2e3938903153d 0xcea085c10b154d) (w 0xe1421e8a0506b6 0x197c2fc86431816 0xff415083270cb6 0x26b438987a3064e)) (q (w 0x268c2358a911206 0x263c3f487270e5a 0x30405e80c3015a 0x21ec43483cf0216) (w 0x30e01683f51876 0x6e415f820d05dd 0xd940eb85cd1306 0x27042798b230cbe))))) (q (q (q (q (w 0xa1c364874d0f46 0x1cc44a689a300aa 0x1284058898f1322 0xa840a68453126a) (w 0x60405380ad0fd2 0x1b02085c3cf08ba 0x197c1b282790942 0x270408686e50cb6)) (q (w 0x268c364874d0f46 0x263c19c8731129a 0x2b43f482a1029a 0x117408580c1017a) (w 0x21ec43483cf0186 0x235c4c283f51876 0x3212061c02d00ee 0x1cec47487670f62))) (q (q (w 0x1d1c19381f90e72 0xc0c66388e88217 0x25343d883ed177a 0x12dc47d87350e76) (w 0xf3c227810b100e 0xb446b88ed0302 0x159c299410b8586 0x24c41f541f98b2a)) (q (w 0x2f5a085c3cf0216 0x65c3dc81b11736 0x25a433189eb0b3a 0x9e6346864b0302) (w 0x2c44c8805512b6 0x20bc43d810b11de 0x29c47683f51876 0xfaa085c02d11ae)))) (q (q (q (w 0x1fa422f83cf0596 0x23341fa8c3b015a 0x4da085c02d0216 0x13745cd83330726) (w 0xafe4f5819700f6 0x1ec0d881fd026d 0x167c27d81c5032e 0x1e62165c6690cce)) (q (w 0x11d424284f50b7a 0xbe4125860b0596 0x264402a892b057e 0x29c41781590162) (w 0x71215fc181015a 0x147417c82cb9466 0x6340cb853f13d6 0x13cc1fc85cd036a))) (q (q (w 0x1544d6874d09da 0xfac4c88727129a 0x20bc1e7814d0162 0xafc466845f014e) (w 0x2b43f483f50172 0x304403802d0302 0x235c06188ed0216 0x30ec016887b00ee)) (q (w 0x1de20e898507ea 0xfd415f80b11939 0x30404340c391ae 0xafa043c0c3100e) (w 0x332c12540c3993a 0x12143dc80c3197a 0x2c44c8805504f2 0x21ec04388ef0d1a)))))) (q (q (q (q (q (w 0x29c0c083f51876 0xb2a043c82f11ae 0x7ec4f582f9158a 0x2812061c1b50372) (w 0x240c4b08403017a 0x12843a6874b129a 0xebc4a984f30936 0x3b43e5813b064e)) (q (w 0x32740158055179a 0x29c05883cf1322 0x27d405687e908be 0x21c466843708be) (w 0xf3c1f280ad0fd2 0xfd461d887b10d2 0x188c30f88ed0bd6 0x261403b841d005a))) (q (q (w 0x21e063876a80ef 0x3322063cc6b0cb5 0x307a085c72d0ebe 0x269406142798ef2) (w 0x188c5ed40c38302 0x5fe0f8817e857f 0xb2e3a389d911e5 0x2d1217cc1c90ba1)) (q (w 0xce629a85330052 0x63e2d5818f0a79 0x67a1c2c585188d 0x1dc43141fb83f6) (w 0x26641f34077805a 0x100e0a787bc870f 0x13e221dc21f0f79 0x26b4496443d876a)))) (q (q (q (w 0x16c02a830088a7 0x29c2b380c303f2 0x13243cc40c38302 0xc241c34469897e) (w 0x11d42428cb2870f 0x13761e78a0c8977 0x189227ac62715e9 0x6340d884f982e2)) (q (w 0x1d8c19f81770092 0xc2419384f50e1e 0x189c1e785dd083a 0x13e40da457580ee) (w 0xcfc0bb8049031a 0xc9c27a870f0ec6 0x107403b8627079e 0x9a443d44f58612))) (q (q (w 0x235c2ba84f489f3 0xf3c63944f5805a 0x15d63d084410c4e 0x15fc1e78309057d) (w 0x189c2ba8a3f0bf2 0xb4474857f00ee 0x235c27a82bf883a 0x1bc227ac02d11da)) (q (w 0x2c622bac29b0aea 0x15439145bd864e 0xfb436783fc8bbb 0x119c22b894d13ae) (w 0x2ec05f87ab0f5a 0x322a233c91f096e 0x26443b089a902fa 0x1b0641780a50156))))) (q (q (q (q (w 0x14ba367c6331729 0x1b0440346f1814a 0xf3c53087e90d9e 0x19b434985670c82) (w 0xb447684f500ee 0x98410589ec8d83 0x13340678159026e 0x2ac3f4420b85b6)) (q (w 0x1cd44a68a4d0d9f 0xf3c05c879f0e8e 0xc6a399c02d00ee 0x47c29b8105069a) (w 0x77c0ed81dd0c1e 0x26440cc81b104c6 0x1d160be81bf014a 0x1d123cec13f0f51))) (q (q (w 0x141407587458156 0x574378450f8a1e 0xdfc3ce87e90a1e 0x20bc03b83e50e66) (w 0xb4347820b100e 0xadc27b87168a1f 0x87c1d882610682 0x26443e5823d0286)) (q (w 0x13de024805b00ba 0x13d4360850f11dd 0xb427c802d11da 0x18143b1450f80ee) (w 0xadc2fc82ca8c0b 0x6343b382651816 0xf3c3a386c70e72 0x21a165c5a70c66)))) (q (q (q (w 0x10742874087819a 0x201c31b8caa819b 0xf3c27c80b9019e 0x2f12287c45d0836) (w 0x2bb44a38807094a 0xc2440d874d0ec6 0x1c3c2b146c18836 0xc0c0dc881b0092)) (q (w 0xdfc1158cb702fa 0x159c20d802d105e 0x13d428784f90ac7 0x1a6446686950536) (w 0x1dc313802d11da 0x17c44f840cd819a 0x13d62528cab028e 0x189c1e78a1d15b1))) (q (q (w 0x2ffa287c45d0536 0x5c45ee46c7894a 0x1c5e54e82fc8de3 0x28a2399c6270af1) (w 0xc241d683271462 0x16da3e0c627079e 0x20261e783091276 0x163a470c1830361)) (q (w 0x17e45e4458f8d36 0x1d9c3d88c968d37 0x235a48fc7390e76 0x6c42b381710c4a) (w 0xb443d381b70c4b 0x2944c887610332 0x201c055882f0c4e 0x1263))))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,67),(2,9445881522748665897167),(3,9408663734191356371094),(4,1769950938648330244),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(17,118757994446981),(22,66527433515093),(23,10846928735012546469897),(26,13208400238713250177031),(43,1843241),(47,4686035992510107738141),(55,572010483016966175),(56,389300641935207681905832873525591345864708),(59,6235476935654773530676),(62,549711271537550549223010877575),(63,549707643026093256057979797638),(65,113260906135695),(66,76473819180403598646591638),(67,819742553490358326),(68,116556286402649),(75,76473450434699699634307231),(77,129660504256460463764906003),(78,118757994422408),(80,1490985),(97,1139543212245295273),(99,2535603292888619861287167127601212),(102,77682781830419692210806869),(108,999917878961954963),(109,855784545655709831),(120,9482765963555997745204),(123,4685981957011764920358),(131,4503148070659668846165739286274198),(133,12581201933008072376356),(138,102265387204763),(156,4868370107317572902643869789896850),(177,1819512527466668073),(178,14315123785353289572356),(179,10846928735012546469894),(187,196819360079910),(191,7748791630851748451635522859499567),(196,1026915284316102788),(197,1026919682631049348),(199,108203214796074645665013807),(200,886468435639809351763261579271),(201,11953940565911115702276),(206,95668787273862),(207,100067236438150),(211,8707894634869595381927),(212,2292187139941215097370564656316460),(221,247607956756593339174915981316),(226,102266259734690),(229,14020088501504192159789),(231,107598678058756990325727277),(241,633902378470176560832933511326),(247,13577312602188096593959),(248,14093884496544902029359),(249,972870438983221393),(252,9335137994716478775460),(253,100067437764742),(257,8191178623676855869590),(259,77380661375778386613624982),(261,1148549861475803295),(263,7969754630650977288208),(266,1148557009375109293),(275,72845455265533977341075596),(280,1080968925809049744),(282,972895731307700358),(287,837769598330101906),(289,262460819745340580137078677510),(314,1693419988264484949),(316,1855545176266440721),(317,13577312605488242499632),(322,981889732597473426),(323,3547457),(324,124258908332187),(325,314474553264177512983009214495),(341,1031424932129906845),(343,12147687452),(346,13208400242012188352550),(349,1783483730783207455),(351,594262300585024707203483492437),(354,9408979014206442307691),(357,3712052377867605507012696975515670),(366,77380661294709194334920854),(368,77380144848943670346776751),(371,4686035998007800537158),(376,981901280825409620),(378,12147802196),(380,111225344864161882049978405),(381,887298196832829572),(382,896305396087570564),(383,950348591616016516),(384,124804368744580),(391,2353009603604228695642527905325073),(393,13503584177088541343790),(397,116561924366468),(398,125358017388676),(399,240188780625134525140777033757),(404,77380587593330983257538729),(405,314471832406338143370275700768),(409,14362984647),(410,13826056326),(412,1044961022799675556),(417,257520848090868998546137546760),(418,13826056359),(419,15053020595190753755202),(421,923326993851793540),(423,932334193106534532),(425,986377388634980484),(426,119860593524899),(433,10537189496),(438,1153060606586691772),(447,9408663730893022838934),(449,562209947727087625842204203496954823041094),(450,2535581007852476998544656895000622),(451,2353026940507877405003854155259986),(452,124825649582289029129879566),(463,38387564133289733841362952),(467,123314603042287727034376258),(469,1139540462862303411),(484,131956429430928),(485,1376377),(497,9445872513900143747292),(500,1531274456747122756),(504,287231408959931151598462992416),(511,12617996333166656798742),(513,810727104273874977),(514,9408812373322977894598),(527,10883889788148015767558),(540,1148557009375428781),(541,810727105347616817),(542,42540427911502140972838929594485907618),(544,3449173),(545,126941712488478997090025498),(553,15237542090120239030342),(563,286606227137244260151289744208440446663659993107259415),(564,1148541615004549240),(566,2150173130585465956269840052797468),(567,1044935730206597255),(568,1044935730676441223),(591,106389051204313617334009887),(605,9335065932723052249140),(622,4280040989702285197334),(634,20771540433841510270124888223943745558),(635,2040748241471394514738894831479348057812205599),(636,12214796341),(644,1376296),(645,1693419988264583256),(647,38388006895680451890552885),(656,1868003),(661,107600485893723258083909700),(662,100617462005910),(663,65288746528717261623148664),(683,1724912746170286112),(689,23295369896486745817041637370641321486842419912764),(698,309521886228262387519683469365),(699,1139542110049312935),(700,38387674854287125118623773),(701,77078356066365883635130549),(711,277331515939669825596911108140),(712,13429788193594314162220),(713,500916249433740747871160036878566971506754),(721,139654017376430),(731,1540284405183602770),(734,1612358493171130455),(736,17614096554156082120619037040904036358),(737,131957436039342),(738,139654017433774),(742,8597214155580105302097),(750,8412476486222124974180),(752,77380144848956864486310063),(761,544992736161005653),(763,131955690438684),(770,108505593847455487841943602),(786,2687556968835354448731369201527857467106173010),(809,1153061709319880894),(827,1720444884026638398),(828,1589840494832894014),(845,12655020442197487845446),(846,1787965337157812228),(847,11400650838089365364796),(848,1823994134176776196),(849,1842008532686258180),(850,7221379653189542463486212681932868),(851,1878051628054650948),(852,67102393593621030745907350),(853,1026919676791791668),(854,3547445),(855,14020097521899197530204),(857,99135754550050072937676868),(859,3350797),(860,1008926177124515936),(861,761188610569437304),(862,124826092160020613624643610),(864,347118423392431774512861370808590337220668),(865,3350811),(866,3416349),(867,12986944727638820446239),(868,3547421),(869,3547423),(870,981897982155915292),(871,8926461980),(873,3252519),(875,3350823),(876,14352044320389790793794),(877,14499618272979467206722),(878,66497561474192870334038068),(879,1819512527466643500),(880,1842030525603495980),(881,99135754568064472118321220),(882,12987070831177568550941),(885,3416373),(886,1026920776303419446),(887,103367843595034403728408646),(888,13134824938198975479909),(889,14794766178158820032578),(890,14942340130748496445506),(891,77078356066365881151930525),(897,11806488197315359408159),(898,13023946316472021352531),(900,3219781),(901,3252549),(904,77380661434328480908484770),(905,3481929),(906,3514697),(907,7342628397935618048132),(908,126035018123768025208995866),(909,972895729294057607),(910,14610298737421724516418),(911,80273342496875),(912,3579060210201847570461),(913,1026900988382969956),(914,954843394345042004),(916,532369531816794499237045960839),(917,13245230667667914391560),(919,114852565098911131373248581),(921,38386973837479377619034141),(923,1139534965237235890),(925,3514711),(927,1134987379439861884),(928,1143994578694602878),(929,7748506937589557275769059312255070),(930,2553734808942900773189763011801298640514908280),(931,1540279456911474710),(932,1080944183911415920),(937,3514721),(938,963850593599782998),(940,105015844151461),(941,1032474637598514425730978979908),(942,3449189),(943,3481957),(944,104465886945415),(946,3449191),(947,3481959),(948,111230030337156604477898832),(949,819735405523927094),(950,2271899778577775274351287710793772),(952,14462814868921438027822),(953,1008886589873487968),(954,810728206269186100),(958,3088753),(959,3481969),(960,657604719426961424),(962,9445872508950864920789),(963,38387896309796549677416479),(966,9408852906269715611798),(967,14429905059),(971,544999332895186966),(972,119860593524856),(974,4612077878327770341405),(975,100615448461432),(979,1085469776657326242),(980,37782141979261094703915037),(987,123705862897680),(988,1148541615004549255),(989,103065538353158300222816316),(992,34155881083313711720603701),(993,9445872513899875238061),(1001,1544804498760515646),(1004,1612353545368780879),(1005,77380587633869427754893516),(1011,14295171100),(1016,2535588435190149223542019976560672),(1019,76473265944715673285705885),(1020,711649014467035166),(1028,35062575448027982203641941),(1030,8892344050210917433480),(1031,9335178527112722612397),(1032,62870599741582824055120008),(1034,99135939067030406135652422),(1036,1026919682966593668),(1037,1032479775975951629076266516540),(1038,9408663734191759048854),(1041,633902378470293655521213210786),(1042,824254950418931862),(1044,1657393389933207569),(1046,9445746396616225054880),(1048,1720444884228005950),(1051,4685981954812272066622),(1052,1139534415481462938),(1053,125358553636981),(1054,2454458795566616722231602266636319),(1055,124825944775239551612018726),(1057,20771641892934876946358760133938937916),(1058,37783396443445744883957789),(1059,77380661434355418943291554),(1062,5172482445580949881309593787973768),(1065,12215287929),(1071,12986944727638820388893),(1076,1491011),(1077,77380661434346623051677854),(1083,119989097627488584571437060),(1088,77380587633858430155210914),(1089,8052963399303364421297108204830724),(1090,116011228913814),(1091,1080962875139153972),(1092,9335065929974743187652),(1093,139650191056927),(1094,1148538315999994054),(1095,8855464076159304409142),(1096,1148557009375502556),(1097,1144039658134380649),(1098,1026920778719633462),(1099,7261830582517546858164898899492887),(1100,1026937271394050132),(1102,38388006855147505152417814),(1103,1148557009039925461),(1104,98966516506685),(1105,981897982156128310),(1106,63777589254200074196631684),(1111,14020097521897922011165),(1119,981902380337037398),(1125,1153060608667254963),(1136,8449401512213265580165),(1139,1144034165945630846),(1144,596741507091464576815783280772),(1145,1720444884832100414),(1146,1008923978503233625),(1147,104465887043734),(1148,14093884498194169839678),(1149,103367511432038939215175702),(1150,1720444882952806462),(1151,3416421),(1152,2353039321721917269672125079879748),(1153,3383639),(1154,3416445),(1155,14056855885013754445856),(1156,2535603292888878138225496202870816),(1157,14093884498194169995326),(1158,1153061708313116883),(1159,138553766912117),(1160,8302039248048467902494),(1161,1153061709319864540),(1162,77380144799411771899838671),(1163,140202162692255),(1164,9408663735841026490518),(1165,3383679),(1166,3137917),(1167,849282180840613482009853755486),(1168,83021986971678),(1169,13614260143428863828028),(1170,314474553190503138225203937360),(1171,981885336094474395),(1172,8744567407048492089396),(1173,1013428674085699720),(1174,13208400242012188352582),(1175,3137913),(1176,2687488911198652301530392666947255964021465118),(1177,1148557009375428796),(1178,2393564522011669832017055712542742),(1179,3137889),(1180,314470019017617729175188652064),(1182,12986944728738331615249),(1183,123705863634974),(1184,1135026966690889852),(1185,534844504167757660019835174942),(1186,100617461883000),(1187,1148518521434792086),(1188,107598678058756989453492260),(1189,1148518522240098454),(1190,3416405),(1191,2892117),(1192,9335137996365948010692),(1193,2393564522011669832017055712854048),(1194,240188780625111996147993804832),(1195,14130642861308592652320),(1196,2793757),(1197,995359295162458134),(1198,123709488251039),(1199,631424986754706913484176875670),(1201,1153061709319864508),(1202,1720444884831944759),(1203,38387564160297588515799072),(1204,1148557008301686972),(1205,3121511),(1206,5637570588),(1207,8191070527389791600782),(1208,4103816276144165773997616754870209056508084256),(1209,12986944725439730024479),(1210,1013431976379072695),(1211,100061195714612),(1212,8053751860),(1213,9445872508951536042172),(1214,100615380787239),(1215,139646433132596),(1216,131948912214068),(1217,262470492037476332793191841836),(1219,59848580340445931772117127),(1220,9445872513898734067869),(1221,17046626391),(1223,102765372951614092732964946),(1224,80273342496888),(1225,9445872508950931939516),(1226,9445872508949925167261),(1227,2793781),(1229,2353017036080758031746395856732196),(1230,12544240884268300673106),(1231,855784546259771542),(1232,1148522920622260386),(1233,3514709),(1235,3449209),(1236,1044935730206638215),(1237,8302007728899599098006),(1238,3383655),(1239,13171506750565831458854),(1240,14093884494344469831742),(1241,116010759012502),(1242,309521886338924840862032855069),(1243,77380587521269540660576461),(1244,38388006990269788900016176),(1245,14093884496545103724606),(1246,13577375657532561621040),(1247,77380587593332631719485609),(1249,534855084039823469914153320502),(1250,12618104422856248696854),(1251,103367622126017478889357334),(1252,3121529),(1253,38388007003775639510253630),(1254,299617157098880736327050657830),(1255,14020520860264573075516),(1256,1715941285406056510),(1257,954863183070961718),(1258,12101951378660568727622),(1259,3449175),(1261,115759001083088888255889478),(1262,3449161),(1263,1148548762098712766),(1264,257520848090868998546271764488),(1265,1153061709319880926),(1266,15532626932808569896968),(1267,262468981064678267941168398340),(1268,1531279405153484885),(1269,1139514621721690274),(1271,15385147574505182036028),(1272,2535603292888472296343975930331168),(1273,2535603292888472287334577115463712),(1275,2793801),(1276,1139531116677685405),(1277,1441255788768526368),(1278,1139514621251829917),(1279,2576168112700238546999185020272672),(1280,9408924968811891458255),(1281,1126024165750956215),(1282,262470492295739758674184388614),(1283,102762273731957281459183645),(1284,6752080356857969647703),(1285,34155733495852522252460114),(1288,972895731106496695),(1289,3121493),(1290,940937193163764738970788470844),(1291,103366375415972),(1292,810727104274112564),(1293,968374537145360519),(1295,940942028867007175288410374204),(1296,14020088509750529646652),(1297,1148541614467629239),(1298,2292184663456931934276724996833312),(1299,257520848017082022251433852960),(1300,99136086627472197265522758),(1301,9408830389920510238877),(1302,287231408812343685460319797277),(1303,6641530481409864146996),(1306,119311306784854),(1307,841834289141892124979080306756),(1308,106389936675054051691593757),(1309,100617461874751),(1310,6715317457704702353462),(1312,9408965508355497320607),(1313,62870636653085369849487502),(1314,12654903335411560087584),(1315,240188780625143531241661005846),(1316,37782510954693660795961382),(1317,1126024165952250003),(1318,102763306749625409194074141),(1319,8892267485169968095374),(1320,14093884496544902397983),(1321,114852565098911132782731356),(1322,999917878962200759),(1323,11806425148020893155345),(1324,14093884498192760496183),(1325,13577871053491706593328),(1326,8191327264457878585478),(1327,1720444885033213983),(1328,4612235505416387600413),(1329,13208400242012188205126),(1330,124825649627329423986966550),(1331,1153060604975915181),(1332,9445872508950931800237),(1333,1720444884832100446),(1334,12544348968460132958237),(1335,2150128559605231334346751075393563),(1336,3137895),(1337,139650795937950),(1338,100617462079638),(1339,3121509),(1340,1013430327178879174),(1341,628946386445513113324024627374),(1342,103915929854108),(1343,107606942200102011533959204),(1344,67103352950441142610067576),(1345,8302003222551192674454),(1346,12654988902704968540242),(1347,292188911588520834529724375062),(1348,9445881521098324426911),(1349,1062975421308764229),(1350,12544240882069076066372),(1351,309521886338902319565160202300),(1353,314474553190390535588659298333),(1354,4686035993059863969821),(1355,272378243961112456061486678038),(1356,77078356066365883635130530),(1357,2941269),(1358,109413689344135),(1360,38387490355314592152240172),(1361,972895731307823254),(1362,118758464290951),(1363,522468140149022742),(1364,13208422764408774393926),(1365,12618104422856315822162),(1366,77380144799408473029337248),(1367,37783396443447944108728380),(1368,38388007003775639376035900),(1369,1693419988130267224),(1370,125356406153333),(1371,38388006850629059836379167),(1373,1013431976379195542),(1374,138552693170293),(1375,9445872513900143747260),(1376,1013428124396994696),(1377,1080980467325198420),(1378,124807187701924),(1379,99136086640982995006267400),(1380,386578382959305069783817540949021254983697),(1381,9408852906269715513494),(1382,8449626707038779580580),(1383,1612355193830686758),(1384,42540427933789595742189732397735125202),(1385,13208400242012188237862),(1386,62870636594538024132477063),(1387,1720444884831887391),(1388,14020097521899197399100),(1389,1026919679208005684),(1390,4686035993059998212125),(1391,114852565098911130903347229),(1392,1139540462862303355),(1393,1135007172124975158),(1394,77380661380303427791585442),(1395,140200014946463),(1396,77380587570812985120686244),(1398,196823789379671),(1399,824257697989820468),(1400,299617157098894249324284608529),(1401,77078245444444381531070519),(1403,99136086640987944151187464),(1404,9445818464103182475345),(1405,1153061709319749822),(1406,1130522268155822230),(1407,314472436869243447634991497248),(1408,102762974748767778006278212),(1409,106390158035981287140098077),(1410,32154452287398636290799854303080767508897197293600),(1411,1080994217999442092),(1412,2576153251072795879985242326941728),(1413,9408843898520101027960),(1414,1153060607593251003),(1415,8053751836),(1416,9445872513899875115196),(1417,1004420928095117432),(1418,62870636594536924620849285),(1419,14093884496544365264951),(1420,1612358493171130438),(1421,1657386792460812368),(1422,14020097521898996146236),(1423,1711506404651393116),(1424,1711436585662906427),(1425,14020088509750529450013),(1426,107598678058756990325923876),(1427,307042983687519092713074475052),(1428,1148557009375576286),(1429,9445881522747390484639),(1430,1148557009375445182),(1431,13208400238713451716655),(1432,70125519875978382674305188),(1433,9445881522746920722591),(1434,13134604257418583777348),(1436,1612355194434920486),(1437,100617260703879),(1438,123314344747336099095494722),(1439,7932955736241568268447),(1440,972895727079120967),(1441,1720444884563640379),(1443,77077802650529023699435670),(1444,9445881522748665594029),(1445,77078356138423475055640735),(1446,119687567288493311217205314),(1447,77078356138423475190014114),(1448,102763306875729497698246724),(1449,14093884498193632993367),(1450,1139532215585316984),(1451,13577312604388730732561),(1452,545000432876617813),(1453,1139548708260118648),(1454,7261652348774667755361664387317798),(1455,633901773896662832675353378978),(1456,1585320401323098129),(1457,1148536114761842847),(1458,12987503176741796118560),(1459,1080987069898653895),(1460,77078245444448234050519202),(1461,287231409033736143941413781536),(1462,9445881522748598763726),(1463,14093884498194169970782),(1464,9445881522748665798861),(1465,123157517115488),(1466,53198639737299335484866695),(1467,13023973341919015845950),(1468,13134644787616005505101),(1469,13208400238713250652239),(1470,9445818456959444779153),(1471,106389051190798420002734111),(1472,117661972242521),(1473,1616862093402579038),(1474,1697905443869442070),(1475,2535600813381616266739538607964192),(1476,981886983952621719),(1477,2454463750953809599533818548191264),(1478,14757638469841737367558),(1479,12986944728738331623441),(1480,12987052816779059044381),(1481,104465885880343),(1483,9335178533710866424028),(1484,9335178533710396661980),(1486,104465886863399),(1487,8302007728900404330633),(1488,824256598411124871),(1489,7969817696441608618119),(1490,103367696007569365969592342),(1491,1540282755513507862),(1492,1589824001084678226),(1493,292183169190877665041144496160),(1494,307042983687519092713074475045),(1495,999917878962176183),(1496,36574359997423613681319968),(1497,15237582624165078949967),(1498,314474553264218049226603929629),(1499,309514329740854972839673200669),(1500,13872496543863466238040),(1501,29319919509905216350322720),(1502,1720444884227964990),(1503,1720444884227964959),(1504,972895730301067430),(1505,14966907014),(1506,106390084249006641569767455),(1507,115457101795695841719599151),(1509,118209782366374),(1510,118757927297159),(1511,12581210934708896718930),(1512,1720444884227989535),(1513,13208422764408774393894),(1514,454911946580967460),(1516,61149051897978828111922237476950573104),(1519,2393564522011669845528404686012438),(1520,990910679573217413),(1521,8191327264458147479686),(1522,12987079838376353505309),(1523,9408699767386824523935),(1524,1031427681043259561),(1525,4280099537047331184662),(1526,8302039255746660786296),(1527,14315015698960621871108),(1528,8302034753247350358097),(1529,1148557009174143198),(1530,519972560685230351203679064875734239903775),(1532,14020097521899197399069),(1533,1148557009375060127),(1534,972895731106570390),(1535,12986944728738600517663),(1536,1720444885033271351),(1537,999917878962176135),(1538,999917878962151559),(1539,9335137996365948010660),(1540,972895731106242695),(1541,13208400242012188328023),(1542,12138502600934768312408),(1543,13208400242012188352599),(1544,13872496543863466139736),(1545,77380144857966262831538351),(1546,1013428677844263047),(1547,1148557008368713906),(1548,9408852908469007302810),(1549,1153061706366836926),(1550,68010268680583500598075549),(1551,1657386792662138897),(1552,999919528296767623),(1553,14020088509751603462197),(1554,9445872508950931742893),(1555,72845344589573134576918664),(1556,116560313417863),(1557,106389051208817217095589917),(1558,999919528296767638),(1559,13134590744420476936269),(1560,999919528229519510),(1561,2454463750953809599533818547798033),(1562,1144031963700273247),(1563,299617157098894243276903415839),(1564,139650191532151),(1567,14093884494345342246999),(1568,2576128491667288936085707345477676),(1569,1148557008301383839),(1570,12986944728738331992096),(1572,12101532535099063140420),(1573,1843368),(1574,972895729294246024),(1575,13577312602189103489072),(1576,1148557008301703358),(1577,9335065929974877429893),(1578,8191327264456335212694),(1579,104465886920863),(1580,1842030525804879918),(1581,2150175606465360032561456914800686),(1582,14020088509751603454037),(1583,106390084249006641502658592),(1584,14020097521899197530172),(1585,824253300950188191),(1586,9335097462319832473769),(1587,106390158035981836896362576),(1588,100616455315519),(1590,314473646385372383421888348230),(1591,38387896287282400233979991),(1592,13826056335),(1594,4612231018860264562773),(1595,14093884496544902422607),(1596,59157785507842766644410556735099084832),(1597,111225861386504544165945392),(1598,1720444885033427038),(1599,106389051190801168849281056),(1600,2292174755704676234238832587186220),(1601,7748766872050815147557787527594046),(1603,13208620922792378695750),(1604,945894393560890520941710000166),(1605,860288145685758111),(1606,7261830582517546871675697781604358),(1607,1148518522441531542),(1608,9445881522748665929948),(1610,9408920441015759192094),(1611,7748766888976957276838106818740318),(1612,9335083949869669654692),(1613,846786653429897554816791928851),(1615,76472749260214831644762166),(1616,1013429776952729720),(1617,1153061708313116795),(1618,65894058146388948185825332),(1619,6678423985497584156700),(1620,123151745187868),(1622,15385039471619571621970),(1623,2454463750954141672455091759284256),(1624,247751485518824757307973573270849391861814),(1625,981897982156111924),(1626,1085493419445690537),(1627,1085493417432424617),(1628,9408663730893022838943),(1629,1153061707239055519),(1630,633902378470167533840254787742),(1631,139650191573113),(1632,139650057355385),(1633,138550679928953),(1634,77078356138432821441503394),(1636,13134604255219358924836),(1638,72544367720448565267652758),(1639,138550612819996),(1640,292183169117072673797705228319)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2748101,get4 s2748101 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2748101 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24c402a80a51321 0x19042ba49318156 0x1f2c3bf8c1e8aeb 0x169c47982290f5e) (w 0xadc645817d0362 0x2944c887610332 0x24ee47480ab105e 0xe7e3e5821f073d)) (q (w 0x24ec4b0c04900ba 0x24c4474857511ae 0xf3c53087e9100e 0x15d601688ed0c82) (w 0x15d444e846714bd 0xa6c44d8627079e 0x18cc016807711da 0x119e016807709f2))) (q (q (w 0x201c03b879d0d9d 0x23b4016879f019e 0x133465d4575805a 0x6643128470913b) (w 0x1fa405580a51322 0x8ac31383cf0f3a 0x1896016882f06fe 0x1cae184872b15d9)) (q (w 0x32dc2f383bb0635 0xc9c39588d70b2e 0x264411e82630356 0x1894024805b00aa) (w 0x20bc1bf83e50456 0x6ae016889d100e 0x98c0d8860f1599 0x121c4c8831b0332)))) (q (q (q (w 0x5740558745014a 0x201c1f2879d0fd2 0xc9c27b448782fa 0xafc46b848700aa) (w 0x20bc1bf80770536 0x6ac01688e9100e 0x23bc44e88ed00ee 0x33401688cd08ce)) (q (w 0xb5435441ab8aea 0x1dc0d584f8857f 0x33c27c41ab805a 0xf3c05c84f5100e) (w 0x1dc14d802d0c4e 0x143c477446788ba 0x1b042b188d6890f 0xb431384f9005a))) (q (q (w 0x13de23380770536 0x2fc185869d0575 0x13d440d89550176 0x13cc403874d094a) (w 0x71c0a7821f040e 0xf3c1bf820f037a 0x10dc22e882f1136 0xeb41f283f509c6)) (q (w 0xeb439084f911d2 0x119c24384f711d2 0xb403b829b0c4e 0x2b6448e8a588577) (w 0xdfc0de820688cf 0x33415d81aa840f 0x99a066c02d11da 0xeec28d41ab85ae))))) (q (q (q (q (w 0x33620e80cc8577 0x121e31985a7181d 0x121a27ac6d31699 0xf3c1f68727135a) (w 0x23a447783090c4e 0x23343468691005a 0x121e01680cd00ee 0x13de31384a31011)) (q (w 0x23bc34587c111d1 0x33403b848709ee 0x18fc49d4487805a 0x27f42cf80eb0cd2) (w 0x23bc348882f020e 0x13ec10185050d1a 0x23ca083c159019e 0x15042fc818d18d2))) (q (q (w 0xc9c4d6891b1816 0x8a40d842038b4e 0x13de02e8c6302fa 0x19cc2cf81e515c1) (w 0x27c09a82b71916 0x69a012c025016e 0x9404a820d14b6 0x6342a087670f5e)) (q (w 0xc0c3e5805d09ee 0x1c9c3bc83ed183e 0xc9c2d381070406 0xf94286850509f6) (w 0x23bc4c5882f079e 0xb434888e90d1a 0x24aa012c159019e 0x904067802512c2)))) (q (q (q (w 0x23a434688ef0c4e 0xff2012c02d0d22 0x23bc4c58327123e 0x1f4c4e2409f91d2) (w 0x12dc164809f0172 0x23bc4748025100e 0xf3c34686911316 0xebc5224025805a)) (q (w 0x1ccc10785b7029e 0x233425183cf019e 0x1d0a05bc02d004a 0x113c22d87b11542) (w 0xc9c2db89530e76 0xa5c1478aff0b2a 0x1bc1648697051a 0x18cc336889b028e))) (q (q (w 0x41e46683cf0946 0x9421b80b7100e 0x2de1f283f5005a 0x5444a5823d0a5d) (w 0x2ea44b941a7819e 0x1fa40d38807094a 0x1a2c47483ad0e42 0x233421b80b711de)) (q (w 0xf3c1fa83e5004a 0x33446b84f9005a 0x96016848700ee 0x2ac052846f1321) (w 0x8a411181c4816f 0x1dc3138bea834f 0x266c3008246841f 0x12143cc42238c4e)))))) (q (q (q (q (q (w 0x8a4631446f88ea 0x48c0a488070f96 0x5c40d8820d05de 0x12243f482990446) (w 0xe8402482b70a2e 0x2bb419d833f04ca 0xa1c35689ad0e26 0xfb439887270e5a)) (q (w 0x20bc31383cf0612 0xfe405c8499005a 0xfb44cb82228247 0xd1c351831102ea) (w 0x12bc25a80bf0176 0x1f2c4038299061e 0x5740af81590fd2 0x226c31383cf0276))) (q (q (w 0x48c466430f805a 0x83c18784f9005a 0x940668077119a 0x2cac27c4123805a) (w 0x201c06684a311de 0xb424c8025094a 0x48e091830f80ee 0xf3c1848bcf07d9)) (q (w 0x1dc188c6271316 0x16843cc44878246 0x2a6448984c9097e 0x1226417837f0912) (w 0x16042d282110ba1 0x1b7c1a38bf311d2 0x3cc1bb84c9000a 0x1214086879901ea)))) (q (q (q (w 0x1a8c440844f08ea 0x2bb40ba82650d42 0x1b244d6877f0446 0x1cc4393872d0d5a) (w 0x189c1e7830907da 0x71c0de864b1136 0x2ec05f882f06fe 0x1fa409f80770532)) (q (w 0x9410780b90912 0x121c0668c43100e 0x1dc27c802d119a 0x189c404420f805a) (w 0x48e091820f00ee 0x9742cf884d12c5 0x23bc57d89a104b2 0x201c02d8183096e))) (q (q (w 0x20bc43d80cf0f3e 0x83e46b82690932 0x113c19482cb11d1 0x25341f683eb0606) (w 0xf3c47787470e6a 0x256c4404223805a 0x192c1bf8afb037a 0x21ec24c882f0446)) (q (w 0x9403b8627005a 0x334016812311ae 0x9403b820f04d2 0x83e01680cd0246) (w 0x25c5cc83bb16b5 0xcec1828592812f 0x80c2d3870d0ef2 0x145c1d0809711d2))))) (q (q (q (q (w 0x23bc46b889b0caa 0xe7409b4097805a 0xed44df85df1916 0x23a2111c5670b2a) (w 0x1e6439382230406 0x113c23a848507d6 0x12dc2568807012e 0x20bc1e788ef0966)) (q (w 0x25e016849911ae 0x113c086895907d5 0x220414c813f024a 0x2bec0de87e9100e) (w 0x192c1bf86f7113a 0x2e424c882f0c4e 0x25c25b893e824b 0xf3c43d812511de))) (q (q (w 0xfec05c802d0c4e 0x1dc107826907f2 0x23340668123004a 0x181c0fc4097805a) (w 0x11a457d41259732 0x167c5df88ef1342 0x49457488e90b3a 0x2a1c1f6844f0606)) (q (w 0x1cd44a6882f079e 0x18dc47d873b0f62 0x33c3cf88070306 0xb443d88cd0c4e) (w 0xc0c194809e8307 0x253454383ed089e 0x310c4c588fb0e6a 0x21ec4668627079e)))) (q (q (q (w 0x2efc4744203805a 0xfb422783030652 0x1cec4a687b1150e 0xf3c31988fb0e6a) (w 0x2a1a107c02d0c4e 0x167c331844f0c6e 0x83c477864b06fe 0x189c0c18203100e)) (q (w 0x60e016887b105e 0x2e5c092817d0109 0x87c4b342038b2a 0x966336809e841f) (w 0x80c2278bcf07d5 0x189c1e7863304b2 0x2aaa101c02d105e 0x1c9c48182598c6e))) (q (q (w 0x167c331844f07d6 0x80c477864b06fe 0xf3c43d81830172 0xb4466882f0c4e) (w 0x9403b809704d2 0xb4066812311ae 0x27a0c1c30f012f 0x21ec06780b70ace)) (q (w 0xe9c0f686e0813f 0x23a42cf8787038a 0x25ec335863f0c9e 0x80e417889b0cce) (w 0xa3c101844f0655 0xb2457f828d052e 0x27c403814700de 0x19b431987330fd2))))))) (q (q (q (q (q (q (w 0x33403b8627079e 0x25c09188d7004a 0x7e204fc02d0306 0x81c4a5817d0c1e) (w 0x2382103c0cf1972 0x6543cf81ff00b6 0xac44fe837f108e 0x26840f141ff905e)) (q (w 0x258c333859f08fa 0x20bc103864b03fe 0x78c18f87e883c7 0x27c4778207100e) (w 0x1dc1e783f510f6 0x235c012882f019a 0x25c271802d0246 0x9603b82690306))) (q (q (w 0xff204bc0ab010d 0x169c1938c6d0d36 0x136c451409f8c66 0x7e441540cd89a6) (w 0x268c503412382d2 0x100405c8c9682d3 0x18cc48189ad1236 0x1a0c1cc8afa8307)) (q (w 0xbcc50241e38c96 0x7fe102826483f3 0x712103c6371815 0x11143cc407b80f6) (w 0xbce2d789828597 0x23a2187c0c1100d 0x2b2218fc8d70ab6 0x212195c11300c6)))) (q (q (q (w 0x712042c60718ca 0x16ec42343a78b36 0x1a121fcc9fd0562 0x211c4d085b90596) (w 0x258c333859b0b32 0xb2e345864b105e 0xfee648800508dd 0x212216ac2d517cd)) (q (w 0x194a200c86304e2 0xdac3ed44878b86 0x121e0f184868913 0x198a257c27d0565) (w 0x168433544898912 0x198a25ac9fd038a 0x16a40d444fb8c7e 0x33c6668a408353))) (q (q (w 0x133c618450585b6 0x143e2188a548a1b 0x21a28bc42f18a5 0x1a340024087819e) (w 0x14be3198c3e800b 0x2dba2b1c55b185d 0x185435745758c52 0x48e0b781228b5f)) (q (w 0x2d2a17bc2f713cd 0x18dc607460189b2 0x1a6e2a689bc8c4b 0x26e234ec6151771) (w 0x18c448546a18c62 0x1aa621086e28d47 0x26a357c63118ed 0x1884611409b87ae))))) (q (q (q (q (w 0x1b7e30e8a528d83 0xfe20c7c639031d 0x187c40d43f98d16 0x1bde12689c28dc7) (w 0x642386c637107d 0x106c2bc41918c76 0x1c8611b8cbc8af3 0xe12008c01100f9)) (q (w 0x15bc0d4407d8ada 0xe163188c888353 0x282a395c54f18dd 0x153c04f473b8842) (w 0x10f6348843c813f 0x18923a1c63b19a1 0xd4400846258a96 0x25e06780968023))) (q (q (w 0x2daa3a2c3091519 0x193c1d34787879e 0xe9e4fe86670cd6 0x99a3cec4b7177d) (w 0x13045f642678c16 0x6e411588e88983 0x5c446b805b0a8e 0x8f41238c651322)) (q (w 0x1ab43b082330c1e 0x1cc416d8cb91296 0x1ccc503829911de 0xf3c46680b70fd2) (w 0x15144318627105e 0x33c20088df004a 0x13041118798816f 0x2e643488475090a)))) (q (q (q (w 0x235c042854f11d2 0x33c05b81590a96 0x10040128545105e 0x27f45a4408591be) (w 0x1a2c15f82dd038a 0x218c04284f8816f 0x12dc1888862810b 0x88e042880711de)) (q (w 0xa5c22781070405 0x2bfc584828d051e 0x237c466814700de 0xb2425b898b0c4e) (w 0x201c477822311ae 0xca2083c863010a 0xfac1f6844f0606 0x1a4412c8735129a))) (q (q (w 0x100425b8627079e 0x201c477822311ae 0x41e0838863010a 0x12dc083809f11d1) (w 0x21440383cf11de 0x237c2a58024820f 0x16da111c4010407 0xf3c448844f150a)) (q (w 0x88c46b81070c4e 0x21440388cd094a 0x153c474408590c6 0x100401280850447) (w 0x152c46b408591be 0x88c34683fb05bb 0x10040128107010a 0x28ec33a408591be)))))) (q (q (q (q (q (w 0x24d43a580b91236 0x117c0a68be50bd6 0xf3c05687e90af2 0x23bc251898b010a) (w 0x312c083c87b119a 0x41c1018c4a8623 0x49421e846e8407 0xc44417818117d2)) (q (w 0x21ec042820311ae 0x153c0124125820e 0x23a408388df1896 0x15e41574107824a) (w 0x212406188d70c46 0x2334083808504da 0x20dc474412591de 0xb0c1e788cd024a))) (q (q (w 0xb72083c8ef020e 0x88c46f80250186 0x41c6258025804a 0x211a083c08511be) (w 0x1a2c41782cb198a 0x2c444b14125842a 0x235c3118b6a8407 0x285c3f4818508be)) (q (w 0xab405684a5028e 0x8dc4a58919100e 0x212462580a1119a 0x41c042882f079e) (w 0x41c4a280a0820f 0x21401280851092 0x3fc09a402591be 0x9620e8024810b)))) (q (q (q (w 0x12fc3dc80191949 0x183c13040ff8992 0xb2157c0cf020f 0x9601282cb8aa6) (w 0xc464f58b0d0389 0x244a1fdc56110c1 0x2f1a200c64b0f86 0x1214178443d858e)) (q (w 0x249c09844c188ea 0x11e424587988af3 0x1cce0fe81c48ceb 0x1ee623c848b0d99) (w 0x1f0656b84b71749 0xd5400a801905f5 0x25f23e1c319062a 0xfe44ca47d38172))) (q (q (w 0x11e42458cb28fb7 0x206e14082b29013 0x232118ca730461 0x16c35d482b80ea) (w 0xbfc17d88888d77 0x54007801906aa 0x146c41687850776 0x20de34884350902)) (q (w 0x2a2a41fc31d1111 0x67413248498afa 0xd541ed8612909b 0x17920b7c16d02de) (w 0xe34470c59b03b6 0x6f40df82de91f7 0xca432687c29217 0x18241f9432987c6))))) (q (q (q (q (w 0x211c47d89e287c7 0x9dc42048fb8b72 0x9cc42c4841919a 0x1e9c2f081c49227) (w 0x1654303864f18ca 0xa0460c45e18ace 0x100465982b307b6 0x20dc0ae8b7112d2)) (q (w 0x9ae135848110ce 0x2dc4200837f1145 0x13841dd85108567 0x1e1407082b311ce) (w 0x120421a883702b2 0x3302135c3f504d6 0x2d424084351402 0x12045f0883e8567))) (q (q (w 0xca62f0832889c3 0x206a2f0c2ff1111 0xf6c60c80b5015e 0x12ba327c48112d2) (w 0x14440ae8c1b016a 0x206e2648435105a 0xbfa416c60909c1 0x29f4243483f86aa)) (q (w 0x25a4200811b095e 0x23fc378411b8902 0x268425f8ae48de3 0x2e5c2cc81e705e2) (w 0x1304325881f0cce 0x309418841e7800a 0xea423184f28983 0x1fb459587d688c7)))) (q (q (q (w 0x12343dc87ed09b6 0x13b438289528f73 0x60a382c4230c5a 0x27a0c1ca6b0bf6) (w 0x199a04fc72b0bf6 0xcb449643e387c6 0x3254430472b8b52 0x17fc44b83fe9147)) (q (w 0x962473c259064e 0xb3c33b48fd91fa 0x1f5c04b80b6859f 0x1a04bccb9019a) (w 0x340b58817010e 0x1ee4200809702da 0x1712003c68b16e2 0x174527881100f2))) (q (q (w 0x6a043c5e302ae 0x13dc05980a90332 0x1f5c3e887cf0f6a 0xd1c36b88e6812f) (w 0x18f42f78258816f 0x18f405a8ab4819b 0x2da0b6c78902d7 0x240c00181a110ba)) (q (w 0x96205bc0b5135a 0x5b448180b707aa 0x18b42788c450746 0x9cc13783cb0846) (w 0x240c4d380cc816f 0x18b405b874b0e9e 0x9cc4b640b78846 0x9405b80cd829a)))))))) (q (q (q (q (q (q (q (w 0x240c48d88fc816f 0x17bc4ed89ba82db 0x5b43c4863d0bd6 0x1c1422786dd0592) (w 0x19542e380c3064e 0x9cc29184230c5a 0xeb42f78bba89ef 0x13dc2e2c9811762)) (q (w 0x108c316802504e6 0x31a227bc0b70796 0x178e386816d031a 0x1ef4043c22d010d) (w 0x1d2c27883a1075e 0x113c44886dd0bc6 0x214c3f983270e0a 0x171c2b385950186))) (q (q (w 0x9cc29184230caa 0x9427b82730b8a 0x2dc1e584230c5a 0x21da05bc025019a) (w 0x15bc31240bd817a 0x15b42b787688187 0x13de05a87f2819b 0x5dc36d81f70ee1)) (q (w 0x64a2e2c0c30c4a 0x64e1a0833b003e 0xd0463c84f5005d 0x18940bb851f0b56) (w 0x30c27ac3ad064e 0x1fbc5a740c38006 0x25da2f1c7f50fe6 0x178e34585e31656)))) (q (q (q (w 0x23fc4d687150185 0x18f43c587890f26 0x108c3168ab510b6 0x30e25288a30342) (w 0x23fc4d6871509e9 0x18f43c587890f26 0x2b9c43988750c2e 0xc211862d0186)) (q (w 0x942f188a30342 0x1294137827309ee 0x30e1e580b70932 0x185c55a8ae710e5) (w 0x30c3a789a70c7a 0x108c316827309ee 0x30e13780b7094a 0x171c2e2851f18f1))) (q (q (w 0x13d447546d78006 0x26b438a87530dae 0x1e2c3c4879311fe 0x239446d86170c7a) (w 0x684211862d0186 0x128425180030796 0x30e13780b70936 0xd740c9870b1699)) (q (w 0x9cc27b44f58676 0x178a27bc0b7094a 0x4e22f1c02504e6 0x9844cf8a4b0476) (w 0xb6c0678a41055e 0x13dc2f1827312ee 0x12641e580250c96 0xabe13780b7094a))))) (q (q (q (q (w 0x1e4c38a84f51715 0x13d631684230c7a 0xe841d780870f99 0x159c2ca832709ea) (w 0x23942918003004a 0x21e1fa8c350946 0x21c27a83ad11d5 0x23942918003004a)) (q (w 0x25fa043c4a3064e 0x30c15780870c36 0x2dc25183cb004a 0x241eb8c9a810f) (w 0xd0400f804f0d62 0xc19381910676 0x53405787ce803f 0x16ac369802e809f))) (q (q (w 0xc1c3128177169a 0x141419d834110e6 0x26b424c8003064e 0x2c6c3c987150f12) (w 0x68402780070bee 0x139c09d84a50946 0x53432587910efe 0x53c0578096800f)) (q (w 0x12941e58007029a 0x18f41378087016e 0x1e31684230c36 0x1c0a680af0fd9) (w 0x1e04380b70946 0x21c003814d12d9 0x246c0c14007804a 0x158443c404f8f12)))) (q (q (q (w 0x25e1378872810f 0x962003c553000d 0x240c56b84b70bf6 0x46c28d40b79236) (w 0x192c34680b50912 0xf6c51540c38902 0x189433787968237 0x16f443c41838c2e)) (q (w 0x7bc2c085c08323 0x2d442c41ef8b9e 0x202a003c00704e6 0x9aa157c8050b7a) (w 0x9ae05a86910566 0x20cc3258b7102dd 0x5be34882b304d6 0x26b40bb8b930305))) (q (q (w 0x200430b863d0f12 0x18b415b82c90fea 0x9ae05b87888307 0x3c27080e11149) (w 0x14441da83bb0032 0x12043c2816d0932 0x5643f784350d22 0x1e2413587f5106e)) (q (w 0x5ac41b81590796 0x20dc0ac862d0306 0x1c1e5816f084a 0x9cc4bf416b84de) (w 0x1c01284350186 0x2bb462b40c382d6 0xb2433682af0322 0x5be3c489ad056e)))))) (q (q (q (q (q (w 0xcbc24c8bf103dd 0x1cac0ac82b50a5e 0x1fd42d38b19177a 0x60e316887910ea) (w 0x2a402a85bd0e91 0x564067802301da 0x60c21a866d055e 0x246c3bf816f016e)) (q (w 0x18f43c48791135a 0x185c21a81a10c5a 0x17720b7c481084a 0x33c01180ed0152) (w 0x27c25b880102b2 0x5bc46a8873084a 0x9bc0b580c3086a 0x154c00380030796))) (q (q (w 0x12041948b988187 0x1782091c5c70246 0x2cc00a87c306aa 0x10d440d864f0152) (w 0x167424089690d1a 0x18f20b5c89f0b3e 0x48a027c62d009e 0x162434d41238d22)) (q (w 0x90c36882190db6 0x29942a0803302ce 0x26b431683271766 0xaf448d85a70a5e) (w 0x20c41034167858e 0x60e538820682df 0x15c431e877d02cd 0x18b44d682070bda)))) (q (q (q (w 0x2f620b3c5a7084a 0x1de460f87b705d2 0x12dc24c85a702ce 0x5ba0b3c425013e) (w 0x5be2d389ad1236 0x17ac2f6818311e5 0x59c0b787890c7a 0x109413789810b4e)) (q (w 0x9421a816b12fe 0x9cc00181a10c5a 0x1c09184810aa6 0x1302003c3cb0186) (w 0x2332061c1c30382 0x53c3da41678842 0xe542e1416b829a 0x99c20b82050307))) (q (q (w 0x64634286870c12 0x33646e83ad0199 0x237a0e0c34504c9 0x9cc42e41c3885a) (w 0x86638f80b103df 0x288c06c8a9d11be 0x35c3c68611098a 0x70c46488750832)) (q (w 0x18f20e1c8e5117a 0x10244d942678c2a 0x184c1568ac4855f 0xf6411b8919030a) (w 0x22b442e88d30c96 0x186430d861711c6 0x1c7a159c8270c2a 0x22042428015001e))))) (q (q (q (q (w 0x192c41380d9185a 0xe5416c84c515f6 0x13145f9868d15f6 0x208c13242b59596) (w 0xb1446943078c96 0x63429e8b390a9a 0x15c42b78827060e 0x26b43a98b650c56)) (q (w 0xacc28587890f26 0x126406b88df0c56 0xb1626c8803028e 0xacc2a6818d1399) (w 0x237c46e82650c56 0x15bc162868b0cfa 0x332162c0d70ae2 0x1e443bf88dd0a9a))) (q (q (w 0x3345a781ee819b 0x2172066c875104e 0x18f4139854d193e 0xb1431582b3019a) (w 0x237c43a88e501ae 0x232421982b4819b 0x21d406b88e5019a 0x31540228218819b)) (q (w 0x10cc51188df01b2 0x2c7a10cc0d7098a 0x63422e854312d6 0x105462a88ad0642) (w 0x35c2b8856f0a1e 0x7ba15ac62b11c6 0x242422e88ad016a 0x200c2b9856d028e)))) (q (q (q (w 0xacc15a849909b2 0x86446488e301ae 0x272458f41ef91be 0x117430f862b0c7a) (w 0x10c445688df0aa6 0x238c10c88c903de 0x21d447281c3019a 0x221420840cd917a)) (q (w 0x15bc2a9853c8387 0x126433b41ef8ae2 0x8661328c55056e 0x19cc3d6876503dd) (w 0x23dc13182b7031a 0x35c2b78573046e 0x237a0f7c8df0c52 0x21d40f7885d04e6))) (q (q (w 0xace1e6841683df 0x33645e81ef0199 0x1920f7c2a313e1 0x17fc1fe42b586ca) (w 0x2db2162cb7b06f6 0x45c08043078d1a 0x199c09580a30502 0xd443c283c6822f)) (q (w 0x45c616412b869a 0x11d428a864d1072 0x11d40ac8514822f 0x40406188528653) (w 0x20e461680a301ae 0x57c1e3815d0652 0x11d41a885110a2a 0x9bc43740a3869a))))))) (q (q (q (q (q (q (w 0x23fc29541018af6 0x21bc3c581950366 0x18a413782750796 0x176c2ec8101118e) (w 0x309418886630afa 0x1574184827310ae 0x2e6405188211176 0xd341a8815f078e)) (q (w 0x11d428a85110c9a 0x230a051c619004a 0x28e0518025022e 0x2e40618a7516bd) (w 0x22dc13987c110aa 0x246c137886d03ce 0x226431e87891206 0x2e045cc862d1076))) (q (q (w 0xf1c3fd881f114e 0xd341a8815f0256 0x11d428885150c9a 0x30e08b80a30652) (w 0xf6c22682810229 0x199c45984750c9a 0x11d428a864d0186 0x215a051c0a30652)) (q (w 0x1c92061c855004a 0x4c4108007004a 0x2cd2080c017001a 0xc2459a411791fe) (w 0x22fc01282f08257 0xe2c00a833483cf 0xca625e80a28623 0xd5630c861b10a9)))) (q (q (q (w 0x197a1e3cafd0cc5 0x19da204c65d0bd6 0x46a226c4a70b5a 0x153c624411b88f6) (w 0xa7c1498c408913 0xa7e3158bb08527 0x244c1aa827310c2 0x13d621383f089c3)) (q (w 0x22cc2e6862108ba 0x1384466886311da 0x542b483750606 0x2bc08e80ab05fa) (w 0x133c0b083c912c6 0x126417184c50cfa 0x315409d812d0726 0x8f411b80ed1782))) (q (q (w 0x76c3d381a7035e 0x7f40e281df03ba 0x98c11d878f04ca 0xe6c040411d81ae) (w 0x102c08e4081825e 0x1d6402a89a9008e 0x8ec3c781a70102 0x35c13281fd04c6)) (q (w 0x131462840479786 0x19a432586968103 0x11fc1f9411d8cd6 0xbfc20741a78f86) (w 0x9443641af85fa 0x1b944b641dd90de 0xdd614c806e83fb 0xe4e322864300f9))))) (q (q (q (q (w 0xe6e1ea84ad04b1 0xf261a4836714f5 0x102e26a84cf1965 0x30e42b80070185) (w 0x1d543c7826f0ed5 0x13de1ae86b289c3 0x1c9413980b51025 0x13145f9452b805a)) (q (w 0x5c2a9852a8a5f 0x14ae4178013001a 0xcea11ac4310469 0x15be5bd8543864a) (w 0x2afa2b8c59d0a6d 0x2d1a2b9c64b0d16 0xe7609b8397073a 0x5c417852b09c1))) (q (q (w 0x4ca006c013001a 0x4e20a807f072e 0xcd200bc1030265 0x2abc1f5407f8716) (w 0x13862628aba8207 0x169c32089230ba1 0x40a295c57f0a8e 0x3444d541038c32)) (q (w 0x9bc4c845478866 0xbf4219840e8af7 0x1626006858185fe 0x1dac13480ad0ee9) (w 0x1b34219841301ae 0x162426387f9027e 0xd2c1a782fd06a6 0x1dd22c4c00d05fe)))) (q (q (q (w 0x18fc227898904e6 0x246c3a989bb09d2 0x272c3c487930e7e 0x18a41d6856104ea) (w 0x1d0434b87251322 0x126426c84190862 0xbfc17e84170826 0xd4c1a5834f0d72)) (q (w 0x1b3449085c7001a 0x1ae40a3814d0ff2 0xd2c1a783530b12 0x196a2c4c3f5001a) (w 0xbac2c4445788ae 0x34262858085d7 0x124c33e88808b03 0x2b447b80b5082e))) (q (q (w 0x1dac3ba80d714ea 0x192c4c8826f04e6 0xbfc1a582fd06a6 0xa7a249c581001a) (w 0x1dac06b84170932 0xbac17f82fd04de 0xd2c1a785810d72 0x1cfc30a800d06a6)) (q (w 0xd2c1a787990926 0x305a14fc00d06a6 0x9cc4c84493846e 0xcde19b85248b03) (w 0x1c9431486191761 0x10cc21886b91322 0xd2c14f874105d6 0xbae0068353069e)))))) (q (q (q (q (q (w 0x35c3b5826f0f31 0xd2c17f82fd0826 0xbac0068353069e 0x1ae22c4c49905d7) (w 0x6bc49084330956 0xd3c17e8353082e 0x6be1fa82ff0696 0xa7c3a0858905d6)) (q (w 0x1174274429f801a 0x7660ec8acc85d7 0x1dd22c4c5a7040d 0xb43928581016a) (w 0xa7c45f89910ac2 0x341a9834b069e 0x132c0ac8010853f 0x170625e8c028023))) (q (q (w 0x170e012861f11d9 0xf9c2e6c9f70911 0x28a2e8c3cf083a 0x17ac1c345d98d1a) (w 0x1b821c3c5fb0bf2 0x5fe14a82a502fe 0x2cea14ac3870cad 0x2c43aa4387846e)) (q (w 0x9cc2edc857014e 0x9cc42b82371676 0x17761e5826f10de 0x2a3a2f0c46b16b1) (w 0x1a7c12385fd0c06 0x106c36345e38c3e 0x23fc4a483e68bdb 0x22a2fbc623129a)))) (q (q (q (w 0x30b22fec0950722 0xe8c523461b89a2 0xe6420a44a18942 0x5345c54399872a) (w 0xaee23f82ba8c9b 0xa9615285870811 0x52c30a84651865 0x193e25e8c2c8b0f)) (q (w 0x303a32ec4c714b9 0x18b418a885b15b6 0x110c084865a8cdf 0x1c7427683d50c86) (w 0x1b92084c465169a 0xfd406188650842 0x197c0eb80648887 0x1adc07c82a1021e))) (q (q (w 0x129427383470d86 0x1b242c384430936 0xe8c2328b230f2a 0x1e2c48287930ea6) (w 0x30c432862d0c7a 0x214442e842107ea 0x1b0c07c8110821f 0x1aa429483470042)) (q (w 0x108442f40f9861a 0x3e408741d788ca 0x44207cc85d10a2 0x44c27388830132) (w 0x62108001056a 0x1adc0008c2b01f1 0x75c1d18109068e 0x17e4321858b0b1a))))) (q (q (q (q (w 0x1d4c591865b0cbe 0x23fc48289030e2a 0x1e243c989a70d92 0x161c31e87950f16) (w 0x2174428862d15b6 0x1194210885b0c3a 0xe341b48cb28003 0x11944b64099888a)) (q (w 0xef41db8cb281f3 0x35406587748213 0x44624583f2821f 0x32ca0ebc0d10fe5) (w 0xeec65942b58772 0x37455d430d876a 0x1d7419b892c871b 0x147c3cd87a1135a))) (q (q (w 0x117430f8786866f 0xef62f889ee876f 0x32ca221c55711f1 0x102c20841a7834e) (w 0x155e13b883489cf 0x161e4468c210669 0x8d4604804708e1 0x10c41ec850f0dee)) (q (w 0xc64087855710a6 0xc6606e8416808f 0x10d442b802d10a9 0x221c2e745578866) (w 0x158413a87910efe 0x15f442a862910c2 0x15841dc84028ac3 0x105c08c86090cca)))) (q (q (q (w 0x2641d080d10266 0x4661c8838b0276 0xe461ec8431081d 0x216442a8517021d) (w 0x1064216842b082a 0x25d442944038186 0x15861c580c30132 0x113c1d081471715)) (q (w 0x158442c85530806 0x213c31780d10fe6 0x2641c5841501ae 0x2cc1aa45cf8186) (w 0x26420a810f0b9e 0x214a2e7c38b0186 0x2641c7864b1482 0x123434b81188cbf))) (q (q (w 0x5343de87d50772 0x219c06184e3029e 0x113c1d08b8b0cbe 0x2641c585530806) (w 0x213c3258a408233 0x1236314862f10ce 0x123408c854710b1 0x30c1c7838b0132)) (q (w 0x2e2c1c883548233 0x100c22783a1028e 0x158442c838b0aa6 0x100e31580990186) (w 0x4641aa84310b9d 0x46606184030fe6 0xe840a6862b1715 0x11f43ea8355089e))))))))) (q (q (q (q (q (q (q (q (w 0x215421483691966 0x46425d88591012 0x9bc42741198aa6 0x215a201cbaf06ab) (w 0x228455843918722 0x143c1aa448d90ce 0x215c42a80990ac3 0xe422e7c4230852)) (q (w 0x11cc659838b084a 0x173c42c83690132 0xe4421588548723 0x10c03a81328723) (w 0xc64429404380fe 0x111c0a387f30086 0x2641dc8cb30896 0x18ac5c5813b06d2))) (q (q (w 0x46443286150aa6 0x10e1c8844f0742 0x124406884310829 0x5141a8838b0fe6) (w 0x2e2c02187bd078a 0x26422783a109c6 0x464432861506d2 0x10e1c8862b0aa6)) (q (w 0x140c18684470805 0x10e02188590132 0x1fa099c32503f1 0x223424641459852) (w 0x113c2398477028a 0x46443283910aa6 0x100e4868404828b 0x100c4338887183d)))) (q (q (q (w 0x424188838f0f7a 0x26428381451966 0x1e443bf855306d2 0xe4402188610d3a) (w 0x51608c88650c56 0xd4424883d9081d 0x2640a283c316ce 0x51608c804306d2)) (q (w 0xf0c1a884310921 0xda402181450a06 0x112428240438232 0x20f424a813b0fe6) (w 0x185422784e31716 0x51643285c70c56 0x328a188cc1b1965 0x2284659865b071e))) (q (q (w 0x113c283848308e6 0xb442a83690132 0x1e2c482804310ae 0x18541c885530c7a) (w 0x1016315811910ca 0x1fcc23d82db0621 0x216434c883d028a 0xe842e38853080a)) (q (w 0x18541b48099089e 0x21541c8811910ca 0x154c0218857005a 0x1f5408d82b48133) (w 0x53c0a687f30f7a 0x113c1d08b8b107a 0xe44315861506d2 0x10c42b802d10aa))))) (q (q (q (q (w 0x219404c88610aa6 0x11cc186411b8232 0x51408d8858828b 0xb442a809910c2) (w 0x2662a9804310ae 0x16142e982131881 0x221c59187bd14d6 0x5143ea810910c2)) (q (w 0x319c42c848308e6 0x1d4c3bf85af03aa 0x1e4c3c889051236 0x2ac431e878b0f12) (w 0x215404c88670c82 0xe440218857005a 0x219430a85530c56 0xe8442e88510232))) (q (q (w 0xe2c2014043889e 0xb0c58b4099871e 0x46602188628213 0x46e31e841907e5) (w 0x2bbc21a815f03e5 0xcea0a2cc4b10a6 0x246c64141d5884a 0x214a0f9c5a7135a)) (q (w 0x288c1aa42138a1e 0x40a15ac02d10ae 0x6a429d41038f76 0x2c8432d85f90c86) (w 0x1e2448289ad054a 0xc84315863d0f16 0x2ac44338851056a 0x2abc3dd83e7060a)))) (q (q (q (w 0x11ac30a82a10856 0x2e2c1de874c856b 0x21641d6814d09e6 0x1854235842b056a) (w 0x17c465742b58542 0x119415086150cb6 0x84c42b4311829a 0x1e844d3863d0c5a)) (q (w 0x18545c384990622 0x119415a88550542 0x1052188c42d029a 0x75e24c84ab03ae) (w 0x10c2ef85671895 0x19dc31f85a51732 0x165443182c91376 0x135c659404390ca))) (q (q (w 0xf2c431438b89a2 0x42418c884e871f 0x105a084c5fb079a 0xc1a12dc61104b6) (w 0x27ec4b84307898a 0x214a1c8c3b3043e 0x11f41d343b384c2 0x204c4fe89951966)) (q (w 0x16e426a8b28874f 0x100e1828a36877b 0x19c432482c70dc1 0x1dbc19d83810cee) (w 0x2c9c2c884a70746 0x18a42e3885d10a2 0xb1e32a8863085a 0x74c163845b07d1)))))) (q (q (q (q (q (w 0x246c47f8b250a4a 0x2c043c987150f12 0x18a431e878b129a 0x147c431842d0aba) (w 0x218c55a885b0d56 0x146028882a858f 0x5040a587f30f7a 0x74c5938b030276)) (q (w 0x147c59a856f0a52 0x1dd41ab836706e2 0x2a44b68303063a 0x10c440483f317c2) (w 0x1d4c163885507b2 0x1e4c47f89ad0e2a 0x10b431e878b0f12 0x30c42d855d10a2))) (q (q (w 0x218c31485c7156a 0xd141e3414b8caa 0x232c42980d704c6 0x12ec1948cb30b32) (w 0x52c42c80f10aae 0x218c061885b0aba 0xc34288414b8b8e 0x155c25d84c50bb2)) (q (w 0x74e34588630186 0x1d3c4d3862b04e9 0x215421683a109e2 0xd9e431868b16e2) (w 0xf1c1e58a1b0669 0x218c06188cb01ae 0x219c345859910a6 0x161a1b8c8630296)))) (q (q (q (w 0x30c1b88cb30816 0xdc60a5886710c6 0x16ec40988811659 0xe06345864b1652) (w 0xecc4d0867f11c1 0xd9c345826f109e 0x126426c87f3028e 0x218c061840b1026)) (q (w 0x10342cc866b1196 0x30c1b883810816 0x219c0e988590d16 0x218c42d855d0296) (w 0x26742fa827486cf 0x1d343a7894d134e 0xdc6216855d09da 0x1fcc24787d50282))) (q (q (w 0x30c24c84d90816 0xece431844f10ce 0x1d6c2fb8b011759 0xdec3c583a9129a) (w 0x5341b8863d1716 0x16ec1d3862b0faa 0x215435583b31652 0x10b41b3844f1012)) (q (w 0x219c34581d310b2 0x216c2ae88510296 0x171c32a8863156a 0x129c1d184e88297) (w 0x16602c8b1483a7 0x14fc1e983d10265 0x18642f983eb07d2 0x1e244d6878b129a))))) (q (q (q (q (w 0x46428a413384ea 0x2a43ba41198a32 0xf6405984130076 0x1dea071c0e30862) (w 0x152c414857f022e 0x2cc08741178c3a 0x25b40a08bb0821f 0xf941fa866d1286)) (q (w 0x104424c878d10b2 0x18ac08783d90862 0xdc621684ec86cf 0x21944b6814108ca) (w 0x250c1b388610296 0x2ff41f283f50cda 0x104424c878d10b2 0x1d4c1ec810f0862))) (q (q (w 0xdc21b3c5230f26 0xfcc4b6844f0282 0x1d4c1b3885b0f86 0xfd433689430f26) (w 0x1e3442c8bfd07ca 0x10c420884cf0932 0x2aca1b3c10f07b2 0xd9c21683718aa6)) (q (w 0xf64087878d10b2 0x1f0c08843678862 0xd9c30a8ab510ca 0x10442738bfd099e) (w 0x446087843107b2 0xd9e3a5891b14a1 0x11e02385670795 0xd9c27883ad10c2)))) (q (q (q (w 0x1fcc0a0842d0c52 0x17ac24c83150716 0x12f442c811110ce 0xf6440483f30f86) (w 0x2bc3ea8ab50862 0xc562b0861510ca 0x43c18a83d917f9 0x11c1f943158862)) (q (w 0x10c41ec88090296 0x1e4c3a981fc808f 0x154c1f2842d0c7a 0x21943148499062a) (w 0xf645fe8867008e 0x143c0888431021e 0x82417141fd90a6 0x2a743b085e50476))) (q (q (w 0x140432c82fd0afa 0x2a407689050166 0x110c1e587ab041a 0x2284164813f11f2) (w 0x2bc3f9830d0faa 0x7f442c895d097a 0x126402388650c82 0x214c287841317fa)) (q (w 0x38c21883d91026 0x4444338629021e 0x10ec2214047862a 0x143c076849902be) (w 0x9bc450813f109e 0x38c21880af0faa 0x11c4308629021e 0x38e08888670592))))))) (q (q (q (q (q (q (w 0x38c42c831112d9 0x11c430855307ca 0x7f60ac811881c7 0x25b41888859098e) (w 0xf9434980e30fe6 0x218408885530862 0x2752071c655008e 0x1e4c19083f30e2a)) (q (w 0x2e2c31e81d7089e 0x53421683ad1762 0x18a42a9843107b2 0x218418a811110ce) (w 0x75e05787d5008e 0x1ef2171c3d912b9 0xc563bc8c1f028a 0x246c0f98b41177d))) (q (q (w 0x1fcc44382c9062a 0x75c42c851705c6 0x11c43080e310ca 0x10c408888670c52) (w 0x11e4318553021e 0x1fca071c47f1965 0x25f41c2410f8592 0x18546304111977a)) (q (w 0xb8e3458b7083af 0x1a14440820913c5 0xe8c5bf42098c96 0xd9e3458208862b) (w 0x7ba071c47301c5 0x7be32084650c42 0x1a921c2c55b183d 0x23fc4a683090afe)))) (q (q (q (w 0x2efc5388b18874f 0xb161bc82c48767 0xde6455883b1821 0x76e13e81db0e65) (w 0x26d21bcc62b06f1 0x321c59f43c7829a 0x104420a86110642 0x17fc44b440581ba)) (q (w 0x26b448183ff07fa 0xa7e14f874887fb 0x15c21ffc3df0e6d 0x61e0c3800f062e) (w 0x218a18bc1851931 0xb442b440b8aae 0x230a206c85510c6 0x1d62207c8b3004a))) (q (q (w 0x1a34104443b8476 0x131c5df87f2888f 0xd6c40a44498932 0x1e2c48284f70b5e) (w 0x18a431e87930e2a 0x11fc3cc444b8c2a 0x18642e1447388e6 0x59e212816688ef)) (q (w 0x2d221c6c4c70719 0xf7c2e0447b8d16 0x26626a809888ff 0x12d2241c61f18b9) (w 0x1a2c47d448d891e 0x4ae311812a891f 0x2c921cec4db0739 0x153c2c444918c46))))) (q (q (q (q (w 0x100e2138402892b 0xf220b7c54f02dd 0x18dc16243c986de 0xede20d83b6858b) (w 0x17da191c3230941 0x18c40f944a18612 0x6be24c81ae83e7 0xa5219bc54b066d)) (q (w 0x4f419542958c46 0x7e31b801e827b 0xcae0be8b31196d 0x268225ac9a115c9) (w 0x159442544d1801a 0xbfc508876a89af 0x10f403e44db85fa 0x190425984ad03ae))) (q (q (w 0x246c3c589050c5a 0x131422344e78f12 0x140601288aa89ef 0x149a281c3a918fd) (w 0x190436f41c98392 0x145e2628c028a0f 0x564076803b0cb9 0x149606885470866)) (q (w 0xdee1be837b0ae9 0x267c1beccb50389 0x8ec1be4529820e 0x8ec294437d8c1e) (w 0x1c3f5452984c2 0x54404245578fba 0x26428c456189a6 0x14541b485188133)))) (q (q (q (w 0xf3c20e87448ae3 0x253447f8a7e8aeb 0x164616588ec8b13 0xe1c05880a70e7d) (w 0x170e2f589fe8b83 0x271a2e7c45f199d 0x240c0b6870d0fa6 0x1e5a2ecc3270946)) (q (w 0x18ac09945f3894a 0x170439f84d70056 0x63447180b1014e 0x164446280d704c6) (w 0x4ce11b80b5116a 0x8dc05880a70e2d 0x22d4214813289af 0x173c45a4133816a))) (q (q (w 0x4ce6618133016a 0x330a2e7c62904e9 0x233a2e0c8ed0b82 0xf4c0fc41338266) (w 0x7e61f483eb07a2 0x10cc06583e10f19 0x1704625813287a7 0x2b3c42d413391da)) (q (w 0x16340e781d68b83 0x2aca0e7c90511fe 0x3e427441d787f6 0x31207cc7930ea6) (w 0xc4c0b68257016e 0x1bcc37a86bf0eee 0x3e416283ad0752 0xf5c01a820703ee)))))) (q (q (q (q (q (w 0x271c38685ff07aa 0xc9c428885d0b6e 0x142c3c489ad1206 0x2de30a8637084a) (w 0x219430a862b1819 0x2192062c3f50186 0x1bcc5c640f984ce 0x112c2d8896515ae)) (q (w 0x17ec21283270aa6 0x46212bc3d707aa 0x462133c159099a 0x3fe34782bb01fe) (w 0x177c2b5822b06fd 0x14ec2be85a50bca 0xf342ff8659034e 0x1e5c12c80b90bf6))) (q (q (w 0x18b43478813064e 0x109430a82cb10aa 0x241448189ad10c6 0x109407c878b0f12) (w 0x12fc27e84ff0932 0x228442b862d0992 0x21940ae826f109e 0x216443184c50186)) (q (w 0x218a0d3c8630aa6 0x228408142bb8aa6 0x113c215848510ca 0x11fc6028cb28207) (w 0x32cc19a8a78858b 0x1424b8a0087ab 0x11c16283d506a2 0xf56347811902ba)))) (q (q (q (w 0x2414450863f0cb5 0x1e2c0ae844f0d02 0x3e407f8a010b72 0x219430a840b0d1e) (w 0x81a07cc85910c6 0x219a23fc5850352 0x30c4ba8a230892 0x1fca224c86510c6)) (q (w 0x12ac4ff44bf978a 0x4aa264c2c9028e 0x289a14ac29514ee 0x25d227ec3a3064a) (w 0x43c47c456b8986 0x218c3148499098e 0x215c1508000821f 0x643180c310ca))) (q (q (w 0x136427881470fe5 0x12fc42c45df8932 0x12fe24c84c509b2 0x5741ea81030a21) (w 0xaec3278119061a 0x218c34780d70866 0x35c21981c28207 0x70e081812114e6)) (q (w 0x1f54450842b1525 0xe3c452802302ba 0x219c43186191026 0x10441e680d90206) (w 0x8ba081c0d70866 0x14c429b8a7d035a 0x1aac4948abf0bca 0x25341f3899d0606))))) (q (q (q (q (w 0x113c25d878b0732 0x1444215850b02ba 0x2194078811916fa 0x18241e6860d0206) (w 0x10cc3278411061a 0x218c30c862b01ae 0x40e0e184e30b8e 0x219407880430295)) (q (w 0x126427185c7021e 0x10e26288670986 0x1864315842b0a15 0x10c3d689a701e3) (w 0x23c2021c8630206 0x29403487750332 0x8b402e8059012a 0x1ef41d083cb02b6))) (q (q (w 0x28e449e84f10faa 0x142c3c98753028e 0x10c42c842d0c56 0x32da02cc8630c32) (w 0x27a41f4885b0606 0x25342728863085a 0x2192081c81306fe 0x13cc227845d0872)) (q (w 0xf2c06b837f0206 0x1e4c3a9878b1026 0x1864216862b0a16 0xe04432410390c6) (w 0x43e433844f08ba 0x164255810310cd 0x10e0218859028e 0x218c02185530819)))) (q (q (q (w 0x1174657404387ca 0xfec430862b028e 0x16602188630c32 0x57421980d70045) (w 0x288c5d786110e2e 0x2164409843307a6 0x1e4c3a984bf00b2 0xf94206861903ae)) (q (w 0xfec43082b50faa 0x218c21588630086 0x11241ca830680b3 0x40e43288610a5e) (w 0x2da4158859f0239 0x28a435585930b4a 0x192c42888130676 0x177c3c8877f0e2a))) (q (q (w 0x103442c8861075a 0x1e4c3a983e507f6 0x2194215862b0a16 0x47a0a5c8630c32) (w 0x4743de81e902b6 0xb4c1588391020a 0x204c3448b69056e 0x113c325886307f6)) (q (w 0x216443083ad09e6 0x6b433d8260835b 0x105c30883e10412 0x204c0a583210a1a) (w 0x35c3c8877f0242 0x177c18a8503093e 0x21841d684f3089e 0x21640a387930ea6)))))))) (q (q (q (q (q (q (w 0xa1c3c4891b0206 0x1864315850b0f2a 0x10c1f283fb081a 0x218c02c88650856) (w 0x51c1d684f3145e 0x1034430810310b2 0x246c1f2804307f6 0x142c3c987530f12)) (q (w 0x186402c842b0c56 0x25d442c405990c6 0x2ef45e883210932 0x40e164891b03e6) (w 0x219c081878901e1 0x21841fd840d00b2 0x10e43183e50086 0x101202cc0f110c5))) (q (q (w 0x219c44381f3056e 0x151c30483210a0a 0x10cc4ae84c702b2 0x218c2a685c70c56) (w 0x2e742a04103935a 0x221c431854d0c56 0x221418c414b8b8e 0x126408841ad819e)) (q (w 0x1643c4891b135a 0x1fcc431854d019e 0x100c64041c38086 0x26c422681c704f6) (w 0x6b408482b71916 0x1864428885d1026 0x1e443bf878b129a 0x1534206810310b2)))) (q (q (q (w 0x171c4438b4307ca 0x1fcc02c87891236 0x70c431862b0086 0x7cc15b814a8213) (w 0x1e244d681090642 0x1fcc431854d00b2 0x307c3de41098086 0x141452081570b4a)) (q (w 0x13640c886990c96 0x40c084886705b6 0x1643c487910efe 0x218c2e3854d081a) (w 0x10c3f980cf07ca 0x55c50c84f280b3 0x18445b141038276 0x13642dc83350632))) (q (q (w 0x1a2430483188213 0x1d4084839d066a 0x40c09b8b610f7a 0x16443080cf021e) (w 0x1fcc43384d905b6 0x142c3c987530086 0x218c30c842b0c56 0x1a3c21981fc8207)) (q (w 0x40c42c410989b2 0x10c3f988670212 0x2be2081c05910c2 0xb1c095833b0d2a) (w 0x10b4336885b0d56 0xcaa084c86310b2 0x4242b38cb70792 0x204c1688c8b0f4e))))) (q (q (q (q (w 0x19b42d1832107ca 0x1702084c0cf104a 0x98462b818d06fa 0x218c40983210212) (w 0xf9a084c0cf104a 0x1f5465a845f0d56 0x229413080ab1916 0x18441e6860d07c2)) (q (w 0x186440981090632 0x10b41f2840d019e 0x1c541e5886310b2 0x1e4c4a688ff135a) (w 0x10b431e878b0f12 0x218c30c862b10b2 0x16443080430fe6 0x40e1f2840d0206))) (q (q (w 0x307416280ab0ee9 0x8c3ba41098866 0x36418681091852 0x40c219864f02b2) (w 0x218402187f3019e 0x40e1f2840d00b2 0x10b4084c14f171d 0x8b41e5410f90c6)) (q (w 0x174426414b90c6 0x52c0488095025e 0xefc035822700a2 0x1f540a8810f0f7a) (w 0x18f43c987531722 0x131c1c58859085a 0x18ac20681030932 0x33c431861907ca)))) (q (q (q (w 0x16443080430fe6 0x462021c8630aa6 0x5ba028c1550816 0x27c3c484e7057a) (w 0x185431584250a16 0x215c42880511142 0x215402380c310ca 0x19bc08d405190c6)) (q (w 0x38c3d689a70eca 0x1264265891114d6 0x185442b862b00a2 0xfec43088650c82) (w 0x11c0618693110e 0x484336886310aa 0x2d4c49781d680a3 0x221c4318615085a))) (q (q (w 0x12dc21289ca80b3 0x216402887f30592 0x219442b83fb00b2 0x218c42a80470186) (w 0x11c212885680a3 0x218c021885500b3 0x1854315850b00d7 0x215402380c310ca)) (q (w 0xf2a048c8630086 0xd412b41038a52 0x21743cb82590bfe 0x109430a862b10a2) (w 0x134017403590c6 0x64c1a087bd02ee 0x56428983a10782 0x1b54383844f0816)))))) (q (w 0xa4c37a86d915b2 0x112c01a8499095a 0x21742a98327084a 0x1fcc30a824d10a2) (w 0x218c061886514be 0x10c42a804710ae 0x17c5b10b66 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,8412679166894369308701),(1,67),(2,1148557009375469775),(3,139102516093015),(4,1769950938648330244),(6,163),(7,119860593524869),(8,1013423726283423879),(9,4503229787093308596941964618891398),(10,119860593524871),(11,4503234730088753546258102210412686),(12,119860593524883),(13,702641815212294172),(15,59489890207579535273268610724471832592),(17,118757994446981),(18,16979255381),(22,66527433515093),(23,4259959621606959054118732556909821850087710772),(33,100617394233396),(35,118211795648564),(39,3711995430812520371103743320195159),(40,8855383010266902593588),(43,1843241),(44,959365684797317172),(47,4686035992510107738141),(53,100617394266164),(55,572010483016966175),(56,389300641935207681905832873525591345864708),(59,6235476935654773530676),(61,6862963503626974257287),(62,309519165997544756919495245870),(63,14027382918),(64,1148557008301646014),(65,113260906135695),(66,67103463518288104782012566),(67,1080963974248079414),(68,116556286402649),(72,206720468418612),(75,125356540371044),(76,633902377437149884406499500192),(77,15827698255900247826451),(78,118757994422408),(79,572019281391976535),(80,1490985),(81,9445872500154973249752),(91,3651143250240965424389940874739764),(94,14647106643980540108804),(97,1139528365549494324),(98,99440790036162520480931892),(99,2535603292888619861287167127601212),(102,7181353014),(108,999917878961954963),(109,855784545655709831),(113,8302030245798761365556),(120,25233924181),(123,4685981957011764920358),(124,2843688057486007351894601791524663934434607156),(127,631422266118183449405208920116),(128,139102583545977),(129,72846230096351712137887865),(131,124807321936022),(132,1585320401457315857),(133,12581201933008072376356),(136,945894395627069980082441093214),(138,102265387204763),(139,563012082606833681),(142,9335133494965008302268),(145,9335137994716412027049),(146,9408979020801029611640),(149,1603340847951945813),(153,16912916604),(156,4868370107317572902643869789896850),(158,47189744013587044282383003897085272081),(162,68009936477025947725275188),(177,1819512527466668073),(178,14315123785353289572356),(179,15033114711),(180,129660873218382780596396061),(181,85771571437601),(182,15237582613719718486078),(183,1860056472676393022),(187,196819360079910),(191,37363895547520873333259524109595395623388837290013),(193,131957435981998),(195,76473007717344430653874309),(196,1026915284316102788),(197,1026919682631049348),(199,13208377720715113586735),(200,633902377990552206066352316566),(201,6653432566578965880630885573296198),(206,95668787273862),(207,100067236438150),(211,77077913335477821646831668),(212,34156249986663390040768556),(213,6752310067929776644246),(215,64985740206965421769744479),(221,247607956756593339174915981316),(224,927850937397469334),(226,102266259734690),(228,881448370804924729788666880045),(229,14020088501504192159789),(231,8458079279276121550873565743300653),(233,12987079838376689074255),(234,99136381788887625409019972),(235,113647882291644984172675124),(236,1031448572636569773),(237,105016045478050),(238,1139528367697477686),(241,1153061709319626942),(243,9335034403677772824780),(247,314474552489441284032781615133),(248,14093884496544902029359),(249,15237582624166152552510),(252,841834289473951534353830494214),(253,100067437764742),(255,1076464776828543126),(257,9445881522749269713084),(259,1612349146718290007),(260,9445881522747390787746),(261,1148549861475803295),(263,38387564160297588515667985),(265,999917329071898745),(266,1148557009375109293),(268,945851479941213921694813511790),(273,16107110505),(280,9372026958370261155984),(282,118211795673222),(287,837769598330101906),(289,262460819745340580137078677510),(299,4259615217133386737328842674573648680053825542),(301,8191322751510859112615),(307,77380661308242534547578932),(309,1697926884413333535),(314,1693419988264484949),(316,1855545176266440721),(317,13577312605488242499632),(322,981889732597473426),(323,3547457),(324,124258908332187),(325,314474553264177512983009214495),(330,37782916828106975731187797),(335,131951194325124),(338,14020088508101261893661),(341,1031424932129906845),(343,977399330800853158),(345,999917328065019987),(349,12080455732),(351,77077212197062438848536726),(357,8120885333),(359,14093884489946221633567),(362,1148522919883980959),(366,15301804137),(368,77380144848943670346776751),(369,1148557009375371469),(371,4686035998007800537158),(373,106390084249006641569767504),(376,981901280825409620),(377,21103786620225480697445307646606786604),(378,12147802196),(379,32039670540121858879045636),(380,111225344864161882049978405),(381,887298196832829572),(382,896305396087570564),(383,950348591616016516),(384,124804368744580),(387,9408979020254092648654),(390,8892344073304956895284),(391,711634717661126679),(392,445696197539220885902113275933),(393,13503584177088541343790),(394,12986944725439192760351),(395,9335083949869669720237),(397,116561924366468),(398,125358017388676),(399,131956697137257),(401,3579064714900919287830),(404,9445872500154771898583),(409,14362984647),(410,13826056326),(411,115154538272372861508034641),(412,1044961022799675556),(417,257520848090868998546137546760),(418,13826056359),(419,15053020595190753755202),(421,923326993851793540),(423,932334193106534532),(425,986377388634980484),(426,100067638714420),(433,10537189496),(435,9408979020803647176866),(438,1153060606586691772),(440,206716307144792),(442,572010482547023901),(444,13872978480700976726100),(445,14093884498194371059791),(449,562209947727087625842204203496954823041094),(450,1657386792662114321),(451,100617462030471),(452,124825649582289029129879566),(454,1013428127954034847),(457,37783470270965980770877486),(460,1076479072627450006),(461,1540300897656701015),(463,43526015519615456113254408),(467,1032479775976023695467471372373),(469,1139540462862303411),(473,4685981957011764985887),(475,4612122919274128515104),(478,1148557009375387855),(483,37783433390982036238041117),(484,76775681921120307311411374),(489,140202833797267),(497,77380587498748243787415740),(500,1531274456747122756),(504,287231408959931151598462992416),(508,77078356138405333248000157),(509,1080962874736451636),(510,68627358603005040340807655671644733480),(511,1139534965237276850),(512,1153061709319733421),(513,12544308441011288948813),(516,1711436585126035516),(519,139102583947384),(527,10883889788148015767558),(541,860288146155643045),(542,14093884496544902553647),(544,3449173),(545,314474553264204520835401515040),(547,9408979012007554154658),(553,15237542090120239030342),(555,114852565098911131306205244),(561,12986944725439058542621),(563,314474553190431071833931874359),(564,1148541615004549240),(566,2150173130585465956269840052797468),(567,1139534415615606904),(568,1044935730676441223),(569,1013431426489106552),(571,7852449877),(573,1148557009375166637),(575,487305120910400206566956807824181626880044),(577,1711436585126027349),(579,9445881522748598501550),(580,12101573067495709474884),(582,77380587431177754084917405),(583,77078356138415229255475362),(584,13134550210374361849892),(585,9408979012556504359093),(586,1612358493171105879),(591,106389051204313617334009887),(592,126034354072506568855429156),(599,860291444757594268),(602,77380661380303427321823394),(608,77380587593326032837787810),(612,38387896309796549945917471),(616,140200551833772),(619,109413689368738),(621,65289927088805083517845558),(622,4280040989702285197334),(624,1148541614467752086),(634,35062427851552446051024928),(635,9408979012007419895970),(636,12214796341),(637,1153060608667254907),(638,31435650392710207727239200),(640,1139536064278200407),(641,12986944725439595782176),(643,14020097521898996146268),(644,1376296),(645,1693419988264583256),(646,1148538315932745878),(647,122060220833975),(651,9408852906269715611783),(656,1868003),(658,123709488218271),(661,4686036006804832878640),(662,100617462005910),(663,1148557009174143191),(673,12101532535098593370180),(683,5755942663877466685468),(688,9408825870374541697174),(689,1603343596529541197),(693,1013428127551504567),(695,886464204399440706058775552068),(696,9445746397715736666272),(697,1148557009375502524),(698,186923755429973),(699,1139542110049312935),(700,4422035766125953499335997233741966),(701,80273342496823),(704,80273342496821),(707,9408839397120168091854),(708,15385052987366256058404),(711,277331515939669825596911108140),(712,138546787311701),(713,500916249433740747871160036878566971506754),(727,14020097521899533074524),(731,1540284405183602770),(734,1612358493171130455),(737,2576158208877692809053328533602336),(738,7261414632850847524486697215164482),(742,12581188413412157816900),(743,1693423287000694869),(744,35063018147363904603947076),(748,1022593785491989463809672282199),(749,117656737464372),(750,14362288214),(752,4612231018860264464413),(753,37782326460230224746815524),(758,12986944727638753320991),(761,4464634536726639140886),(766,7637744768020833730696),(768,77078356138419626764943519),(770,108505593847455487841943602),(781,986407080079646870),(786,196819964174423),(806,2454463750953809599533818548191261),(807,1013430327178879126),(809,1153061709319880894),(823,7261630062528750666899470517198900),(826,1139532216055480440),(828,1589840494832894014),(846,13872514559911377379416),(848,4686036006804832895024),(849,1720444885033427006),(851,1878051628054650948),(854,3547445),(855,1720444884831969359),(860,1008926177124515936),(861,92918531563640),(862,124826092160020613624643610),(864,1711436585126035509),(866,3416349),(867,12986944727638820446239),(868,3547421),(869,3547423),(870,981897982155915292),(871,8926461980),(873,3252519),(876,14352044320389790793794),(881,126035128817741066922393660),(885,3416373),(886,1026920776303419446),(887,103367843595034403728408646),(888,15385327715191540777061),(890,14942340130748496445506),(897,11806488197315359408159),(900,3219781),(902,15237479032577959059494),(904,77380661434328480908484770),(905,3481929),(906,3514697),(907,7342628397935618048132),(908,126035018123768025208995866),(909,972895729294057607),(910,14610298737421724516418),(912,77380661434346622716108958),(913,1026900988382969956),(914,954843394345042004),(916,532369531816794499237045960839),(919,114852565098911131373248581),(925,4169401061505434837074),(927,1134987379439861884),(928,1143994578694602878),(929,29319845722928921511911455),(930,1531279404549447762),(931,1540279456911474710),(937,3514721),(938,963850593599782998),(940,105015844151461),(941,1032474637598514425730978979908),(942,3449189),(943,3481957),(944,104465886945415),(946,3449191),(947,3481959),(949,819735405523927094),(950,2271899778577775274351287710793772),(953,1008886589873487968),(959,3481969),(960,657604719426961424),(962,9445872508950864920789),(971,544999332895186966),(972,119860593524856),(974,1720444884227907615),(975,100615448461432),(980,37782141979261094703915037),(993,1031444175731146949),(1004,1612353545368780879),(1005,633902378470253114877692625053),(1011,14295171100),(1016,2535588435190149223542019976560672),(1019,76473265944715673285705885),(1020,711649014467035166),(1030,8892344050210917433480),(1031,9335178527112722612397),(1036,1026919682966593668),(1038,9408663734191759048854),(1041,633902378470293655521213210786),(1044,1657393389933207569),(1046,76473819383094722090934476),(1051,1139543211977121952),(1053,125358553636981),(1055,65894242622850078675615876),(1056,15033761888),(1057,20771641892934876946358760133938937916),(1058,37783396443445744883957789),(1059,77380661434355418943291554),(1060,1031448570488528965),(1076,1491011),(1077,77380661434346623051677854),(1092,9335065929974743187652),(1093,139650191056927),(1095,8855464076159304409142),(1096,1148557009375502556),(1097,1144039658134380649),(1098,1026920778719633462),(1100,1026937271394050132),(1102,1153061707440382111),(1103,1148557009039925461),(1104,98966516506685),(1106,63777589254200074196631684),(1111,14020097521897922011165),(1119,981902380337037398),(1125,1153060608667254963),(1145,1720444884832100414),(1146,1008923978503233625),(1147,104465887043734),(1148,14093884498194169839678),(1151,3416421),(1152,2353039321721917269672125079879748),(1153,3383639),(1154,3416445),(1155,14056855885013754445856),(1157,105015575683230),(1158,1153061708313116883),(1159,138553766912117),(1160,8302039248048467902494),(1162,77380144799411771899838671),(1163,140202162692255),(1164,9408663735841026490518),(1165,3383679),(1166,3137917),(1170,314474553190503138225203937360),(1173,1013428674085699720),(1177,1148557009375428796),(1179,3137889),(1180,314470019017617729175188652064),(1184,1135026966690889852),(1187,1148518521434792086),(1189,1148518522240098454),(1190,3416405),(1191,2892117),(1192,9335137996365948010692),(1193,2393564522011669832017055712854048),(1194,240188780625111996147993804832),(1195,14130642861308592652320),(1199,631424986754706913484176875670),(1201,1153061709319864508),(1206,5637570588),(1207,8191070527389791600782),(1208,4103816276144165773997616754870209056508084256),(1209,12986944725439730024479),(1210,1013431976379072695),(1211,100061195714612),(1212,8053751860),(1217,262470492037476332793191841836),(1219,59848580340445931772117127),(1221,17046626391),(1223,102765372951614092732964946),(1224,80273342496888),(1225,9445872508950931939516),(1226,9445872508949925167261),(1230,12544240884268300673106),(1232,1148522920622260386),(1233,3514709),(1236,1044935730206638215),(1238,3383655),(1239,13171506750565831458854),(1241,116010759012502),(1243,77380587521269540660576461),(1245,14093884496545103724606),(1253,38388007003775639510253630),(1255,14020520860264573075516),(1256,1715941285406056510),(1257,954863183070961718),(1259,3449175),(1262,3449161),(1263,1148548762098712766),(1264,257520848090868998546271764488),(1266,15532626932808569896968),(1268,1531279405153484885),(1269,1139514621721690274),(1272,2535603292888472296343975930331168),(1273,2535603292888472287334577115463712),(1276,1139531116677685405),(1278,1139514621251829917),(1279,2576168112700238546999185020272672),(1280,9408924968811891458255),(1281,1126024165750956215),(1283,102762273731957281459183645),(1284,6752080356857969647703),(1289,3121493),(1290,940937193163764738970788470844),(1291,103366375415972),(1293,968374537145360519),(1295,940942028867007175288410374204),(1296,14020088509750529646652),(1297,1148541614467629239),(1298,2292184663456931934276724996833312),(1300,99136086627472197265522758),(1302,287231408812343685460319797277),(1306,119311306784854),(1310,6715317457704702353462),(1312,9408965508355497320607),(1313,62870636653085369849487502),(1315,240188780625143531241661005846),(1316,37782510954693660795961382),(1318,102763306749625409194074141),(1323,11806425148020893155345),(1327,1720444885033213983),(1328,4612235505416387600413),(1329,13208400242012188205126),(1331,1153060604975915181),(1332,9445872508950931800237),(1333,1720444884832100446),(1334,12544348968460132958237),(1335,2150128559605231334346751075393563),(1337,139650795937950),(1338,100617462079638),(1342,103915929854108),(1344,67103352950441142610067576),(1345,8302003222551192674454),(1348,9445881521098324426911),(1354,4686035993059863969821),(1355,272378243961112456061486678038),(1357,2941269),(1358,109413689344135),(1360,38387490355314592152240172),(1361,972895731307823254),(1362,118758464290951),(1363,522468140149022742),(1364,13208422764408774393926),(1366,77380144799408473029337248),(1368,38388007003775639376035900),(1371,38388006850629059836379167),(1374,138552693170293),(1375,9445872513900143747260),(1376,1013428124396994696),(1377,1080980467325198420),(1378,124807187701924),(1379,99136086640982995006267400),(1381,9408852906269715513494),(1384,42540427933789595742189732397735125202),(1385,13208400242012188237862),(1386,62870636594538024132477063),(1388,14020097521899197399100),(1390,4686035993059998212125),(1391,114852565098911130903347229),(1393,1135007172124975158),(1395,140200014946463),(1400,299617157098894249324284608529),(1401,77078245444444381531070519),(1403,99136086640987944151187464),(1407,314472436869243447634991497248),(1408,102762974748767778006278212),(1409,106390158035981287140098077),(1410,32154452287398636290799854303080767508897197293600),(1411,1080994217999442092),(1412,2576153251072795879985242326941728),(1413,9408843898520101027960),(1415,8053751836),(1417,1004420928095117432),(1420,1612358493171130438),(1422,14020097521898996146236),(1424,1711436585662906427),(1427,307042983687519092713074475052),(1430,1148557009375445182),(1431,13208400238713451716655),(1433,9445881522746920722591),(1434,13134604257418583777348),(1438,123314344747336099095494722),(1439,7932955736241568268447),(1440,972895727079120967),(1446,119687567288493311217205314),(1447,77078356138423475190014114),(1448,102763306875729497698246724),(1450,1139532215585316984),(1451,13577312604388730732561),(1452,545000432876617813),(1454,7261652348774667755361664387317798),(1456,1585320401323098129),(1460,77078245444448234050519202),(1463,14093884498194169970782),(1465,123157517115488),(1466,53198639737299335484866695),(1467,13023973341919015845950),(1468,13134644787616005505101),(1472,117661972242521),(1473,1616862093402579038),(1474,1697905443869442070),(1476,981886983952621719),(1477,2454463750953809599533818548191264),(1480,12987052816779059044381),(1487,8302007728900404330633),(1488,824256598411124871),(1489,7969817696441608618119),(1491,1540282755513507862),(1493,292183169190877665041144496160),(1494,307042983687519092713074475045),(1495,999917878962176183),(1498,314474553264218049226603929629),(1499,309514329740854972839673200669),(1502,1720444884227964990),(1503,1720444884227964959),(1509,118209782366374),(1510,118757927297159),(1513,13208422764408774393894),(1514,454911946580967460),(1519,2393564522011669845528404686012438),(1520,990910679573217413),(1521,8191327264458147479686),(1524,1031427681043259561),(1527,14315015698960621871108),(1530,519972560685230351203679064875734239903775),(1532,14020097521899197399069),(1533,1148557009375060127),(1534,972895731106570390),(1535,12986944728738600517663),(1536,1720444885033271351),(1538,999917878962151559),(1539,9335137996365948010660),(1540,972895731106242695),(1544,13872496543863466139736),(1545,77380144857966262831538351),(1546,1013428677844263047),(1548,9408852908469007302810),(1551,1657386792662138897),(1555,72845344589573134576918664),(1556,116560313417863),(1558,999919528296767638),(1563,299617157098894243276903415839),(1564,139650191532151),(1573,1843368),(1574,972895729294246024),(1575,13577312602189103489072),(1578,8191327264456335212694),(1580,1842030525804879918),(1581,2150175606465360032561456914800686),(1583,106390084249006641502658592),(1592,13826056335),(1594,4612231018860264562773),(1597,111225861386504544165945392),(1598,1720444885033427038),(1605,860288145685758111),(1606,7261830582517546871675697781604358),(1607,1148518522441531542),(1616,1013429776952729720),(1619,6678423985497584156700),(1620,123151745187868),(1622,15385039471619571621970),(1623,2454463750954141672455091759284256),(1624,247751485518824757307973573270849391861814),(1629,1153061707239055519),(1631,139650191573113),(1636,13134604255219358924836)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2748101 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c34377803304ad 0x142c3cb87891206 0x21443158553064e 0x185442b84a310ba) (w 0x11c0618865085a 0xce431804310aa 0x30c432861506e1 0x2dba01ac863085a)) (q (w 0xd43c4891b0066 0x219442b862b0946 0x10c42a80470186 0x10c4b6403390c6) (w 0x240c017866e806b 0xfcc3c98715135a 0x215c3c4891b086a 0xd41508ad9089e))) (q (q (w 0x2443c589050c2a 0x2194028803310b2 0x215443180470186 0xc9c0ea402f8086) (w 0x244428983a10aa6 0x5641f98303005e 0xa8456c844f086a 0x1c5452f87f3006a)) (q (w 0x1e243c989051236 0xcc42c80910f16 0x30c432861510ae 0x218c0218855008e) (w 0x33c2f987f2805f 0x219430a88570172 0x10c42a80470186 0xfec188403390c6)))) (q (q (q (w 0x201ac86310c2 0x219440980350206 0x10c42a80470186 0x616d803310c6) (w 0x219442b84e5016d 0x218c42a80470186 0x1fcc000896c8067 0x6021802f10ce)) (q (w 0x1d4c363803312e5 0x18ac2a9850b0f26 0x30c4328615085a 0x2154023885710c6) (w 0x642c80430002 0x512019c481088d 0x273a01ac8630166 0xe4c05783f31142))) (q (q (w 0x175462785ab0606 0xec410f8c1f0676 0x1e4448287150efe 0xfec0eb878b0f26) (w 0x10d430a885110c2 0x218c1098857064e 0x219c24c803310ca 0xd43de8813005e)) (q (w 0x13602188550002 0x144418681151831 0x12d413380e3037e 0x1a3c15d80f901fe) (w 0x138c3158435009a 0x219c00084990066 0x204c0218855005e 0x2154431805910c6))))) (q (q (q (q (w 0x69c07f40338086 0xd02026c43509c6 0x1b441d080090096 0x2ec07183fd0a22) (w 0x3e40628789017e 0xaec3f9850b0f2e 0x2144347804d04ce 0xbc433862b049a)) (q (w 0x185421a803309c6 0x1ac42b832704ee 0x218c02380c310ca 0x215400080350f7a) (w 0x1c240c940098086 0x1c542bf85850da2 0x1e243c98af107fa 0xfec0eb821f0762))) (q (q (w 0xc9c3de800910c2 0x219430a8277006a 0x1ac02388570186 0x18ac12680010066) (w 0x6021885510c6 0x204c41a80b31149 0x10c42a800107ba 0x142a004c86304ee)) (q (w 0x2e43158425170a 0x185442b83cd0012 0x41ec80c310ca 0x6431804310aa) (w 0x1184274835b0cad 0x218c00083548013 0xbe1cb8c708003 0x1cba019c5eb1611)))) (q (q (q (w 0x117c45a403586ba 0x11e34889b68087 0x1364d4881908e1 0x1db2028c0070a01) (w 0x2c2a02cc9830422 0x17ec4f9406b89aa 0x253430f82a3140e 0x24622e84f30e9a)) (q (w 0x2de46285911169 0x67a05dc45d07d5 0x128c1db40c38402 0x38e2678c2c818b) (w 0x3e63ef82cb0fb9 0x3fe45f82cb05e1 0x40e22e84650fb9 0x212028c0511175))) (q (q (w 0x9445c408589a6 0x1d7c3d18a1e821f 0x4562ba872d1346 0x4663ee80250fbd) (w 0x31a08dc3c70fad 0xc417b40c78c3e 0x43c454403195ee 0xb340a089fe821f)) (q (w 0x1a9a090c6350956 0x2b4000412f88ba 0x5060a68a2c815b 0x24e20a2c00f107d) (w 0x188c1d3414b8b5a 0x540a241558ab6 0x126c22a8bde828b 0x67e33c84ec8327)))))) (q (q (q (q (q (w 0x69e4a684a703f1 0x31f40d6c91d1639 0x14640ae84968387 0x7561a883490a22) (w 0xf9a0ebc21f0e05 0x7a61e7841b08ba 0x149a0fec7c307e5 0x1fa100c58305f2)) (q (w 0x1a4521808b0076 0x3cc35e408b805e 0x11e1dd80468423 0x84e2dd8c130d05) (w 0x161a113c8f70001 0x100a117c351099e 0x1c4564257929a 0xa844a0425991c6))) (q (q (w 0x1e9450a42678d9a 0x44a149c61f0e62 0xad623582930d92 0x8fa0bcc1790001) (w 0x92c000423f8482 0x2d605a80008497 0x2053c0a70001 0x8dc00040b18162)) (q (w 0x8e611c8000846f 0x2153c2a70001 0x61400041818302 0x62e120818a830b) (w 0x2124c2490001 0x285c00042ad855a 0xb1657380008577 0x2163ca670001)))) (q (q (q (w 0x263c00042cd93d6 0xbc6388800085a7 0x217bc9190001 0x2b1400042f994ea) (w 0xc465a78000861b 0x210ac2150001 0x15dc00043198c02 0xaae15580008657)) (q (w 0x30a217ac2f50001 0x90453e433b8482 0xd4664780008683 0x21aac52d0001) (w 0x2fa4000435b8e42 0xdf6653800086e3 0x12ba092c1250001 0x1304000437f8482))) (q (q (w 0xe1e1c380008703 0x21c5c4930001 0xc5c0004187830e 0x4ce0998000862f) (w 0x132000c4d70001 0x10cc117404d8482 0x1c01287fa845f 0x10bc1ec81fc8483)) (q (w 0x187c459847303fb 0x22ca1c7c34d0692 0x196c227846b03fa 0x7f61a68349071e) (w 0x2ed432d861f12f1 0x19040fe88cd08ca 0x1eac4828b1d11ae 0x17c45e941fd91f2))))) (q (q (q (q (w 0x119448388ae8693 0xa8430f865a871f 0x17bc2fd83c68723 0x25e04b88d68727) (w 0x2fd21cac00d09b5 0x7340e443978c82 0xe7630b8c108393 0xe9e32884cf0d01)) (q (w 0x27a1e0c0250b21 0xa8c56f43c7883a 0x131404c43cb8c3e 0x3e607c87e88133) (w 0xf56556846f0a35 0xa2420b80d11711 0x6b60d686a28513 0x109c2a7857f0529))) (q (q (w 0x29bc086429588ba 0xfee213809087cf 0x512202c5dd1185 0x2aa20a2c3dd07b6) (w 0xf6e204865b0b92 0xf76325867d1045 0xe42205c957177d 0xeb4175439188d6)) (q (w 0x10362198bae85d7 0x7e202fc05f0781 0xeb427a442f8056 0x264a21cc45f029a) (w 0x2e9c4614447890a 0x112e25e87988893 0x2d4226c26f081d 0x118613788c288ab)))) (q (q (q (w 0x12041718a010f31 0x11ce0ac883688e3 0x20b222ac26908a9 0x12041f1866706da) (w 0x1674234820886db 0xf8e240868d113e 0xdb222ac3f508a9 0x1d840918a7306fe)) (q (w 0x2cc05489911896 0x11c422a887b016a 0x1a4441b878502ba 0x103c0b3841908e6) (w 0x15a4026412387ea 0x2cc0548991016a 0xf8c0b788ee809b 0x1f2c52b86f9009a))) (q (q (w 0xadc076813b02be 0x48c47487610d76 0x2cc05489910f3e 0x2d405787e90532) (w 0x103c20c816710f6 0x59c625882f07ea 0x1341348978809b 0xd04333404d804a)) (q (w 0x2c62091c64b090e 0x152c08543419706 0x42e31189e90612 0xdb63328b070ccd) (w 0xdec2d884b30705 0x6aa1bdc91b1206 0x23ca0cdc0df0336 0x169c4d6891b0692))))))) (q (q (q (q (q (q (w 0xe0e212839c8357 0x115a1b8c3710a11 0x152c095439d8c86 0x40c02187ea8257) (w 0xf8e51e886c8087 0x9645b8025118d 0x115643682cb10dd 0x312a22bc419013d)) (q (w 0x11a607680a90d76 0x11a40af8c1f0f95 0x12542ff84070172 0x1ebc4eb87650efe) (w 0x22cc4768c7d0f5a 0xc9c1e3854f009a 0x115c2d3898b013e 0x2d5a04fc8c311de))) (q (q (w 0x6e428443c78762 0x6060c08508880f 0x22dc4588ac304f5 0x11a606b82f888af) (w 0x109c18483af07e1 0x3544c844718c46 0x7a41e040cb8196 0x11ce15281a883d3)) (q (w 0x482038c6cb00e1 0x21ec40387e908ca 0x12945d541218c82 0x124e2aa802c890f) (w 0x198a02ac0550a11 0x143c461449595a2 0x142224bc4990946 0x11e400a41b5836a)))) (q (q (q (w 0x35c17b44798916 0x11141b988be8917 0x934056837c86e7 0xdf60a681470cda) (w 0x1f7c222c0d71581 0x1f743f287e100ee 0x1dc22287fc8937 0x4fc3ff88030ff6)) (q (w 0x2d405685450936 0x4ec11481790372 0x20c406407780ba 0xa7c3b9834f045a) (w 0x97c06480b100ba 0x8dc03b89a105ee 0xe1c162837d001a 0x1e040a187f880ef))) (q (q (w 0xe1c16280b1014e 0xb2c403407780ee 0x10d4041c7fd0ff6 0x6740228aa51446) (w 0x67616282f906aa 0x34c06480b10ff1 0x4ec09f87ff033a 0x67603b82c506fa)) (q (w 0x67465480771895 0x53400d407786fa 0x51c3e7419d8ee6 0x4fc3fc41b9829a) (w 0xbde05880a70036 0x10cc07c813f0105 0x34c5d14083886a 0x4ec11b808305ee))))) (q (q (q (q (w 0x1f2c16587c48107 0x8dc5d042f78f8e 0x312a1c3c083019e 0x52417b8075130e) (w 0xccc1c380b501f2 0x20c06780110a4a 0x264416585da85ef 0x2c405382f50866)) (q (w 0x1e62199c0cf01da 0xe541a985db0596 0x3ac17a834b069e 0x3412680b1014e) (w 0x4ec04182f70666 0x51c3fc4083815a 0x34c06480b10ee6 0x4ca075c083019e))) (q (q (w 0x22a408788b915ba 0x7860f08728821f 0x10640878a1b1081 0x2d4053819d179a) (w 0x2b43f081490f92 0x1dc11b87ff11a2 0x782087c0b10106 0x322c16882bb0eb2)) (q (w 0x4640cd8227059a 0x69c3c54119846e 0x154c15b80f11396 0x2b401587e5044e) (w 0x10c3f4896d0c32 0x2f3420c81190266 0x6e40b587ed033a 0x4ec05680b5014e)))) (q (q (q (w 0x3ac041800d00ee 0x10e087814d0162 0x10c09f81471951 0x78c1b940438106) (w 0x24cc345831112c6 0x111a03bc10109a2 0x192c10140838d22 0x21bc00381dc81d7)) (q (w 0x4062b3895081e3 0x136a087c00d05f5 0x466006843104d2 0x4643aa80070f31) (w 0x341a58353069e 0x1c8a08cc0b50e7e 0x15942ae85090202 0x4060878301053e))) (q (q (w 0x1320cdc3c104b1 0xb9c1e0404d884a 0x69e1e08556833b 0x2d42062c0c50781) (w 0x18b41c141b98c3e 0x78630f839c83bb 0xf02101ca610781 0xedc1e0425998be)) (q (w 0xbde210832285cf 0x2ea17dc4270a05 0x15b42c740bb8c3e 0xc8e3d483c08623) (w 0x73a199c41d09b9 0x15b43b641cf8c2e 0xbae21382ea86e7 0x25e20ebc14303ad)))))) (q (q (q (q (q (w 0x29241e042d385a6 0xdee196837a8707 0xff2027c54d009d 0x73402c43878c6e) (w 0xf3c20d816880b3 0xf0432083cb0f46 0xf0430f833282d3 0x8a428441cd8612)) (q (w 0x8ae11585088453 0x14220bdc17b0a11 0x159c284417982f2 0x8b611685088667) (w 0x1422112c2250a11 0x16c284405d80ba 0x14e029850880b7 0x14220cac1950a11))) (q (q (w 0x5f42844197832e 0x6660cc850882fb 0x14220d9c1b30a11 0x6dc28441b18362) (w 0x6260d08188836f 0xe520d0c631072d 0x79c1cac43304de 0x341a5834f06a6)) (q (w 0xe5e39f89910232 0x35c1c584df082d 0x1604180857b0ed6 0xd4c0f382ff05fa) (w 0x341a58119069e 0x6a17ec3970e7e 0x79c05681af1722 0x341a5834f06a6)))) (q (q (q (w 0x173c3c987530b02 0x1cfc08081190e4a 0x1ae417e83190e82 0x79c2c0829f072e) (w 0x341a5834f06a6 0x6e4c881190e7e 0x101a080c1810a69 0x136c3aa40e781ce)) (q (w 0x2d208cc62d0c5e 0x2b413341af84e6 0x341a9834b069e 0x4020f3c01b0caa) (w 0x17d442141018666 0x79c63a83090aba 0x1c9430a87730852 0x404391801b035e))) (q (q (w 0x79e14f810f0602 0x3fc219811916b1 0xd2c0d7872503ce 0x1c8c006834f06a6) (w 0xa7c08783010202 0x1dcc1ca80fe8203 0x6bc392810108ba 0xd3c1a9834b0036)) (q (w 0x26441398277001a 0x3fe15084668037 0x6a080c327070d 0x8940e2410f8332) (w 0xbc14441198456 0x4dc09a86070c12 0x34426c808512be 0x1174360408582a2))))) (q (q (q (q (w 0x99e261844a83cf 0xf1a144c68b0fb5 0x66412f429f8afa 0x3b4069801a85fb) (w 0x15400d40d3813a 0x29400d42ff81a6 0x66406f82648603 0x2a8c5fe81c08697)) (q (w 0x17407641c187b2 0x3b438d8300869f 0x702180c02301ae 0x4fc1f341c181ae) (w 0xe1e21588cc86a7 0x23321c5c3bf011d 0xe1c4544395835e 0x6345ae4387872a))) (q (q (w 0x246c08882190932 0x4da088c5a7135a 0x46210cc415005e 0xe565e581b70476) (w 0x246c5de8b4103e5 0xe5e05980d283e7 0xee01b803b1545 0x6d21cec26f1199)) (q (w 0xc8a0fdc40703f6 0x10ec0db43b7827e 0x7121e3c26504c6 0x268411d8265032a) (w 0x8f408743cb903a 0x6a1f3c94b128e 0x4dc07d80fd00f6 0x25342ba407b826a)))) (q (q (q (w 0x6bc45440fd8ec6 0x23342a988cd005a 0x4de053801a826b 0x2dd21fec05500b6) (w 0xf1c0da442180a6 0xb341b48212878f 0x192c2cc80eb0cc6 0x133c23e820881d7)) (q (w 0x10ee2b98520884b 0x4ac664856f1759 0x5e420344458a3e 0x111e0cb8039038a) (w 0xb7c485827d06d9 0x5400c801a85bf 0x121423a800f801e 0x662618914802b))) (q (q (w 0x12d2104c0150411 0x8ac2f3436d94d2 0x752225c3330b2e 0x60429c41d5876a) (w 0x145c5f144678666 0x111c0d94475898a 0x1a411481ea8367 0xf8c658444782fa)) (q (w 0x21c44e9886d10f2 0x167c0be8532890b 0x15402d801a8937 0x12d62168386895f) (w 0x154c31580ad0909 0x12ee0bc82ba890b 0x35c17c8351059a 0xbfe05882fe85f3)))))))) (q (q (q (q (q (q (q (w 0x29c1aa80b1021d 0x29c17f80e1021f 0x9cc24282f9086e 0x14c0d84351801a) (w 0x37c1aa40538332 0xab425d40df8332 0x12ee09a88b8855b 0x43a242c2730909)) (q (w 0x9cc24284bd81ae 0x21b4016886e890b 0x117465788c0897f 0x30dc3fd44c1805a) (w 0x12ec26088b1114e 0x18ac25f82c50086 0xd4455e8133090a 0xd462a984b504e6))) (q (q (w 0x136416d80dd0321 0x646137835081bb 0x21ac30982a70875 0x3c26783df06b6) (w 0xbe4345831901d6 0xbe6006864b077a 0x101a113c0d7044d 0xccc0c0822d00ba)) (q (w 0x12f41a8c8730f7e 0x186463a8b8b075e 0x177417c813308ba 0x10ee3158273005a) (w 0x1da222cb010889 0x85417c80f105e2 0x10ea03bc00d0d16 0x31d210ac191096a)))) (q (q (q (w 0xdf409983510c56 0x8540a7827300ee 0xbfa03bc191005a 0x43c05380e501c2) (w 0x9bc2a9807681cb 0x43e137886c80ef 0x1dc0c8c27301ca 0x9cc0728b7280ef)) (q (w 0x56416f407780ee 0x20429785bf0132 0x10cc346864b060e 0x3962c281a88103) (w 0x14bc04c80e10731 0x10cc099868d060e 0x9cc03b82cb0bba 0x2b8c42287d68133))) (q (q (w 0x85613786550856 0x9cc2a984bd015a 0x17fc3ec40998132 0xb2c04c85dc85bf) (w 0x1f63ec807c8133 0x3a04cc0990321 0x15c400742f1808e 0x10cc11781d502ba)) (q (w 0xcd217fc4c50d1e 0x25d40ea8611153a 0x4ca183c433081a 0xbe6139809905f2) (w 0xbfc18385530429 0x1dc26280990d1e 0x3a03bc2f90caa 0x1dc2ee407980f2))))) (q (q (q (q (w 0xdb203bc1910596 0xfe400784cf08fa 0x26634583bd0512 0xfa20c8c59f088d) (w 0x8562be85390606 0x25344828a210175 0x89420340bb88ba 0xbe613784548513)) (q (w 0x97612e81db0361 0x1160da804503f5 0xf0a17fc4cf001d 0x2542fe81eb06d6) (w 0x21c25f41eb80d2 0xcd625780ec860f 0xd4621980d718a9 0x1a2c07583a7001d))) (q (q (w 0x8e4125436b877a 0xc1e137830686db 0x826262868d0411 0x2da21bec4c506a1) (w 0x6f60de82d903fe 0x984344818304b5 0x182c0c1c1bd04ca 0x1de13b8076837b)) (q (w 0x25340dc88490905 0xc3419c41b9920a 0x14bc1cc820883ff 0xbec18a86f48413) (w 0x3ac17f425b893e 0xb663458b2d077a 0xbc217dc35f0621 0x131434780050146)))) (q (q (q (w 0x1b8c59082fa800b 0xa6c482845d03ce 0x6be0d780768147 0x9820e0c4310381) (w 0x6c20dec00d037a 0x2cc00d41e78316 0x664157841685e3 0xccc0c542af8662)) (q (w 0x309c03c80928317 0xee4007407982a6 0x1e61168c2700f2 0x98411e80ab0035) (w 0xb3c4c142fb8696 0x168403542cf9542 0xf2c325811d0306 0x56c0f54183801a))) (q (q (w 0x87c2c487cb02e2 0x25543a68049041a 0x138c25483150686 0x51c18483ad084e) (w 0x4141a683c283d7 0x47c04a85fd014a 0x1f2c0ad806900ba 0x2560df820d043e)) (q (w 0x1d140ba80311451 0x1bf44a6858913ba 0x109c0f582ef0df6 0xc60a38309075a) (w 0x109c3a6877b12e1 0x9142c44105875a 0x25408284270062 0xadc16d8807028e)))))) (q (q (q (q (q (w 0xac4407818311ae 0x138c32580d70796 0x23a4006845b089e 0xfd4066887b11de) (w 0x52a018c45d11da 0xabc6024095894e 0x1234589879906c6 0x27e417d82d705a2)) (q (w 0x25604a82f2820b 0x41600680d70209 0xa3c16480951271 0x12ac0378147052e) (w 0xeb434b8105100e 0x33422d845109c6 0xc4336842707ea 0xc64748003049a))) (q (q (w 0x19c03482d500f5 0xc427c4067801a 0x1ee0a980788063 0x201c02e89f900f1) (w 0x4ec0a781470f96 0x35c15b82fa812b 0xe8c2d88938823f 0x6641b1414b894e)) (q (w 0x27f42cd83ab1796 0x35c17d82d71916 0x6443fb4153801a 0x162400688d70b2a) (w 0x24e43d583af0f96 0x316455082cf03da 0xa341228297051e 0x54c40384ab00de)))) (q (q (q (w 0x237c08f814b167a 0x13e404c88ef1136 0x114422d8031084e 0xc404a800d089e) (w 0x5d644882dc8063 0x201c0a58c5b00dd 0x226c46f8153023e 0x23bc213844f012a)) (q (w 0x54e00684f90132 0x19a43fb86070935 0x344fe88d70b2a 0x113c0a981ed0a96) (w 0xc20a9c0310a8a 0xc60a988e90a9e 0x341b382e300d5 0x2bc01888b282a7))) (q (q (w 0x60e1fa8a348063 0x21ec0e0812d1899 0x2a0427c412d84d2 0xf6405484af025a) (w 0x2f84096c375100e 0x23bc1ec81830323 0x8fa0f5c7e902a6 0x19f4309827f0382)) (q (w 0xdbc24a8521023a 0x10445fe87990f86 0x192c06580a901c6 0x38e1ec83f317c2) (w 0x7ac27188ef0306 0x60e0c188b2823b 0x6420f5c50f09f1 0xf643f4811d0306))))) (q (q (q (q (w 0x113c3f4845f1166 0x119458740318062 0xc601888ed08ba 0x322c0e2823b04c1) (w 0x9c4018411d801a 0x126c0ca811c8063 0x23ca083c10704ca 0xeec133411d8bf6)) (q (w 0x60e34883d50a2a 0x13e40c8c0d70601 0x8fe219815d03db 0xdfa122c031119a) (w 0x64007427f94e6 0x11e34880470652 0x1664465826109f1 0xac606b84f8855f))) (q (q (w 0x99c041827f055e 0x10cc0238691098e 0x57c1a742af8cda 0xb3c10787ca859f) (w 0x10cc14c82b100ae 0xb2409f849911d2 0x22ca107c4c7100e 0xabc10782d183d6)) (q (w 0x15140d542d58fd2 0x9c11886f901ce 0x1f2c15b892b14ae 0x984257818d0046) (w 0x15c62a8717059e 0x21ec5d780d90c22 0x23a4336829904d2 0x8e0068433082a)))) (q (q (q (w 0x144c3e5864f1941 0xac4011813b0292 0x1fa422782af041e 0xc44668433048a) (w 0xccc10681e68047 0x29cc31883950886 0x15c0e08b9f068a 0x201c16483d90cda)) (q (w 0x3421980cb1546 0x4fc134887b004f 0x130c26388070166 0xa6401888cd0932) (w 0x8c476846b1166 0x22cc0f582450fd2 0x1fa401188ed08d6 0x18c40fe40d9848a))) (q (q (w 0x131c13388070592 0x7ac47482990932 0x23b423588b301b2 0x233412287e90046) (w 0x3427b40238062 0x23b423582d081b3 0x8c47784c501b2 0xc446682450fd2)) (q (w 0x1fc0464023889e 0x2fbc0894031805e 0x1b241d483af0db2 0x1e944f9849d094e) (w 0x1884457864103de 0x19d40a9407f8546 0x340e2408d877a 0x39e00689fc81b3))))))) (q (q (q (q (q (q (w 0xc620a9c00d0599 0x3442341c1801a 0x79e0068c8a838b 0x123a0f5c00d0919) (w 0x341c041ef801a 0x83e006836683fb 0x1c5a0edc00d03b5 0x340004231801a)) (q (w 0x91600683dc8003 0x3aa151c00d0915 0x3404c40eb801a 0x976006825c8133) (w 0x6ca08cc00d0231 0x3421241b3801a 0xb3600683ca8563 0x822168c00d06d5))) (q (q (w 0x3416c4209801a 0x246c08e83ea801b 0x2a4257411d929a 0xb76088877885b3) (w 0x1d2c17486270239 0x13cc51288b30e9a 0x8c1fa8419146a 0x22ca08ec5a7029a)) (q (w 0x13cc2778427092e 0x9a443d81110e96 0x18c440380d1023a 0xeb40a6802306ea) (w 0x71c0b241118a9e 0xb3412387d90db2 0x17d42ff83d101ae 0xc141f5887b0c06)))) (q (q (q (w 0x26b413483090616 0x189c1f886ad129a 0x22cc3ab874d0e96 0xfd420c8a3509e6) (w 0x53444d88df0046 0x11e208ec3ad0532 0xf6411a80e317fa 0x2f2a071c0d71166)) (q (w 0x183c5fe8413068a 0x5f41f58537079a 0x1d3446b894d0b3e 0xfc427983030612) (w 0xb340718627084e 0x8c134887b01ae 0x23bc08e83ad029a 0x38e47488cd0222))) (q (q (w 0x15a4114817d00a5 0x66406983c702c2 0x35c11a80b300aa 0x14c1fd88b280a7) (w 0x21ec06b82cd01ba 0x38c476869904d2 0x53408888ef023a 0x233447483ad0fd2)) (q (w 0xb742e9405384e2 0x307a06ec5a70c62 0x1b143bf813d0b56 0xddc52b86fb0dfe) (w 0x6f44038345056e 0x13141058a2306fa 0x237c01180dd11de 0x5242a782991136))))) (q (q (q (q (w 0xb3c3e583b1043e 0x21ec474843301ae 0x15c3f4805304d2 0xb54477405380a6) (w 0x10cc02980050902 0x9c409640dd87ca 0x1fa4029808d11de 0x2e00583f5146a)) (q (w 0x1f2c59f81570af1 0x2ed41d7861b056e 0xdd4318838f100e 0xfc60487e9029a) (w 0x2c47684991546 0x35c1ec83f5146a 0x9a443d82350a1e 0x8ac036838a8017))) (q (q (w 0x35c62682cd02c2 0x23bc48b806b04e2 0x2a8c01d803f0016 0xfd451a82350a1e) (w 0x9a443d80d700a6 0x2c1459a400b919a 0x13f43af874d0752 0x5cc396894d07e2)) (q (w 0x42c4f483090a96 0xc6a01dc4270c4e 0x101c29c805b0792 0xb5c0f3822b02fa) (w 0xfe2ca8333020e 0x195401f803b11ad 0x23bc45985c71136 0x744010807e8077)))) (q (q (q (w 0xec47682b50bc6 0x23bc1ba880704e2 0x53414c889b11be 0xf1201fc8b3084e) (w 0x5f4203836900ba 0x8ac19988910896 0xe8c2a1406b8d16 0x3d41b28b2700db)) (q (w 0x1d7c0868113166a 0x1cc439686c90e26 0x235c4f483090a96 0xef4599880700d6) (w 0x171c44d86550d16 0xb340e388cd084e 0x10fc36c406b81ae 0x1b24032810d0d6a))) (q (q (w 0xea41d183af0042 0xad42f18bb70526 0x71c03588ed0122 0xa6444d88df059a) (w 0x22cc2138627029a 0x35c466800b007e 0x1fa4029826910f6 0x4aa005c2710046)) (q (w 0x15f428f854b135e 0x9fc55f866511ae 0x1844190818d04c2 0x25d41a881590c12) (w 0x11bc2618aad17fa 0x23bc4598631055e 0x14c348800501ba 0x21ec005843301ae)))))) (q (q (q (q (q (w 0x9c477400584d2 0x13840598bfd0932 0x35c1ec850f071a 0x3cc0d040218866) (w 0xcec00940278592 0x9c40384c702b2 0x44c077806100c6 0x1e6c364891b021a)) (q (w 0x226c0118ad90f4a 0x1f2c0a484330532 0xd12013c7e90c42 0x1a3c511837d03aa) (w 0x8401388ef098a 0x1f2c0a4800511da 0x1fa414c8053059e 0x10cc134887b01ae))) (q (q (w 0x25ba002c2710016 0xf8407d8417005e 0x414002400b81a2 0xa6c4e88ad88043) (w 0x13e408f802111da 0x8c21888b30c4e 0x7b447788e9000a 0x8634b800502a2)) (q (w 0x9e0a384ab0815 0x9c40382710041 0x23a41d6802311de 0x10bc1b14021919a) (w 0x294257402791be 0xb6c27c402f81da 0x298a01fc005010a 0xfac2d483250bea)))) (q (q (q (w 0x22ca029c54f004e 0x1960028061815e 0x1d2c4a689ad00a5 0x189c21384f30e9a) (w 0xfc403814700ca 0x23a41d680050046 0x74a010c8cd0042 0x21ea01fc6af126e)) (q (w 0x8c04a82690076 0xee06880050862 0xfc3d08441004d 0x23b414d864115b2) (w 0x23bc00280230076 0x10c445986270832 0x16cc12b8982804f 0xa3c0a585fb0e9a))) (q (q (w 0x2bfc276819f052e 0x12ac03782c90992 0xee3138631028e 0xec4038271004d) (w 0x8c20c84311166 0x9e47788df1136 0x7b2029c0af0009 0x109c01d880702a2)) (q (w 0x226c01180531166 0x23bc013800511be 0x2fec0f58798804f 0xee1de868b13f2) (w 0x19c28684210061 0x136415f811900f2 0x2d8405d874c8063 0xa6c01880538f96))))) (q (q (q (q (w 0x2c257803b11da 0x54406884d9057e 0x106401380050046 0x2e21888b30c4e) (w 0x23fc4d689dd0889 0x1d343a5874f129a 0x21ac1d0849909d6 0xc2407382a90426)) (q (w 0x235c1ab89950b32 0x5d444887990c72 0x2645aa82b110f6 0x23b432583bd0d16) (w 0xe22018c5c71136 0x1cc2da83250952 0x100c4ce80a306e6 0x1d2c2fd8643129a))) (q (q (w 0x2d844f987f10e9a 0xa6c0a38627075e 0x14342fe87988077 0x56c0458069184e) (w 0x8ac01d87cb00ba 0x21ec06b82cd038e 0x201c0a3803104d2 0x1444d80230016)) (q (w 0x189c20c80270b8e 0x2e13884311166 0x140a880d1005d 0x71c01d87ca80cf) (w 0x35c0c882cd02b6 0x109c018826910f6 0x201c0a380650c4e 0x1444d802300ce)))) (q (q (q (w 0x9c400580270b8e 0x1411f88cd0042 0x2e2198c14800b 0x2492010cb7705d5) (w 0x141c2d38631066e 0x56410c40238afe 0x2402013c0d1098e 0xd02018c35d06b2)) (q (w 0xee320832d0966 0x1712018c3610061 0x1ce452387670752 0x112417b83270326) (w 0x138c461889b02ce 0x19e05482f080cb 0x55c02e809300ea 0x13c410687cb0742))) (q (q (w 0x1be43a582ef0212 0x59c47784a302da 0x664033406989c6 0x33c03482b704ca) (w 0xdd40b488071166 0x230c477814d0532 0x1a6134887b000a 0x23bc193819d00c1)) (q (w 0x1a43f480051186 0x175c203406184e2 0x32ec52081390456 0x8f411d860b059a) (w 0x251c0ca82db04c2 0x2cc4594069819e 0x5ec03484990706 0xf9c166818d00b6))))))))) (q (q (q (q (q (q (q (q (w 0x9c4034c0cf128e 0x14461806109f2 0x2fc20f406b8532 0x122408089e107ae) (w 0x226c19385b70892 0x230c25284e302ce 0x88c037c903075a 0x25cc3a5874f13ba)) (q (w 0x138c0b388e9075a 0x1ac4038269029a 0x254a039c0051186 0x1d60a684650726) (w 0x83c34085b90ce9 0x19203cc68b0c96 0x100446b82cd0172 0x1a2c2e3866d1122))) (q (q (w 0x16e423d81c480cb 0x1a2c032867503de 0xc8c459807511da 0x1840398637064e) (w 0x12940a684e302ce 0x1ac403826910f6 0x362032c0051186 0x224420085211406)) (q (w 0x194c33a81450b76 0xb8c345864b03c6 0x196138806480d7 0x1d2c3a789dd00dd) (w 0x1be403814712e6 0x1943f480af081d 0x1a40374073800a 0x88c03988ed0536)))) (q (q (q (w 0x59c03084f9049a 0xeb427180051186 0x1ea037c27111d2 0x1943f3407380ba) (w 0x18dc243880680eb 0x138c0b3806100d2 0xa6c22e83cf09f2 0x230c03a88b30782)) (q (w 0x1ca034c271000a 0xb6c067856104e2 0x53c0a387cb100e 0x1fa403784f900d2) (w 0x19d2030c06100ca 0x1344122847b03de 0xe5a032c07900d6 0x1a621a815905b2))) (q (q (w 0x230c47782c902dd 0xa7c44f406b800a 0x1bfc3bf806b0446 0x1a440388e90df2) (w 0x1ae03088cd09f2 0xadc477868d0245 0x12040358a5703ae 0x1fa409f829911d2)) (q (w 0x13e44598069100e 0x6ea035c061119a 0x26c123833d0096 0x1bf438086eb13ba) (w 0x14dc52b83030df6 0x77c119860f056e 0x6640d8826304ca 0x19c0e3817d0056))))) (q (q (q (q (w 0xec409f8299059a 0x226c19380e10a46 0x2adc47782230c42 0x1f2c10f829911da) (w 0x23a421a839702be 0x1a4403813f1186 0x1427c8061119a 0xadc0cc82648097)) (q (w 0xa1c52b806701c2 0x12c46b88290f06 0x57c3e5806b11da 0xa6421a88e9072e) (w 0x1a440387e9027e 0x18446684f91166 0x12ba025c8b305b2 0x57401783970192))) (q (q (w 0x233445984350096 0x1b02017c4f900c2 0x1e8c11182a508fe 0x191439389a3135a) (w 0x80c52685f90c86 0xf3c474889b08d6 0x230c01783c1083a 0x5bc13c404b800a)) (q (w 0x151411487cb0b4e 0x1ae0be81b50362 0x235c58e8a130ae9 0x99415b81e700d6) (w 0xf0414d83630332 0x13e406780051186 0x12402e839e80d7 0x14461841d00d6)))) (q (q (q (w 0x201c25b809e80d7 0x18446688ef00d6 0xfb2035c0051186 0x1f2c18183b10b9a) (w 0x5f40d8822903b2 0x1be461841d079e 0x235c184857f0229 0x664131860f00de)) (q (w 0xb3446183c106c6 0x1bf419389e480df 0x50c1d882b714ae 0x17411e87cb04c2) (w 0x189c0378049095e 0x230c1e0829b083a 0x1be27c806b000a 0x201c03780ab0f3d))) (q (q (w 0x1fa403582230416 0x184466802f0096 0xc72017c8e909f2 0x222413f83330106) (w 0x6644d98265036e 0x57403480b300ce 0x1cf2025c435072e 0x1e7c224801d00e2)) (q (w 0x83410b804b0172 0x12dc0b686f905de 0x19402688ef0592 0x1446188df1136) (w 0x4ec0348807005e 0x1fa414c815f0f96 0x13e421a839702ba 0x6da00ec061119a)))))) (q (q (q (q (q (w 0x2adc10681b10316 0x1446188ef14e6 0x842025c807005e 0x14fc0fb82430c8a) (w 0x91c37489ad040e 0x6c446b81710a3e 0x8ac11985450666 0xb3413183c7038e)) (q (w 0xc9c13282b70096 0x19c31b802b0332 0x1446188df0166 0x1a4403802f049a) (w 0x5743f482990276 0x233427c8435072e 0x1e7a025c62100c2 0x74476804b0166))) (q (q (w 0x235a00ec2d909f2 0x5c40be804b97aa 0x9940f3822b0362 0x201c3f483630332) (w 0xf3c320828b0406 0x74459841d0782 0x13e401783270c6e 0x12a032c0051186)) (q (w 0xf1c0d8833302e2 0xedc3f483630332 0x227416688070456 0x233403288ef0d1e) (w 0xf3c01784f900c2 0x230c00e88b3083a 0xedc367404b800a 0x12c067879f100e)))) (q (q (q (w 0x230c00e88b309f2 0xd8c3f4404b800a 0xf04320820300cb 0x12c02a801d1166) (w 0x192034c0051186 0x1a3c44e8807076e 0x12c02a806911de 0x14461801d1166)) (q (w 0xbc27c8061119a 0x1603088cd00ae 0x246c56982510d45 0x762d38637135a) (w 0x6a017c0bd154d 0xefc007404b8056 0x16139800480c3 0x2342032c1af10fd))) (q (q (w 0x3c443e4069835e 0x9603b802480d7 0x2cd2037c077116d 0x1efa01ac0350b16) (w 0x126024805d158e 0x1c621185530bb1 0x1ce312839b1541 0x1e2203ac0050169)) (q (w 0x8542d74079803a 0x8940d9813680f7 0xc340a982a70052 0x6042ca8c0708ce) (w 0x222014c0050666 0x48203fc075085a 0x126409889f1157a 0x1834209841701d2))))) (q (q (q (q (w 0xa340ed82810672 0xf40b582390496 0x6d4022822d0232 0x40c02a80d5080e) (w 0x1d405683330302 0x7ea042c0050c82 0x19202dc01b00b6 0x214477808984de)) (q (w 0x604053807f00b6 0xa409980050666 0x14a042c005080a 0x16c02a8407045a) (w 0x29c3f482a1084e 0x22cc30f845d015a 0xa4099808500ee 0x140c080750666))) (q (q (w 0x54c1b680d88053 0x101c0da82c7032e 0x29c02d800500aa 0xeb42c94053800a) (w 0x169c0a68b0308c6 0xf8c3eb887903a6 0x1e443a9877f04de 0x43c30c863d0f26)) (q (w 0x22443480750a46 0x6340d540859872 0x13cc106874b0362 0xeb422f814d144a) (w 0x23a43f485a70586 0x214459887b11de 0x1fc029854507fa 0x60403a8133015a)))) (q (q (q (w 0x1427180290d2e 0x115c03d808880a7 0x1e444a689050efe 0x18542a9863d0f16) (w 0x1ee03a81031872 0xeb4150814d13e5 0x23a43f4861f0c82 0x40c03d88b311de)) (q (w 0x154203820d015a 0x1d40c080a700b6 0x14056407b800a 0x2ac41378ae2810b) (w 0x21408180890caa 0x16413d408b80ea 0x1274482877f1642 0x23cc01087ab0f5e))) (q (q (w 0x24942c2803f0b4e 0xb0c31a8641075a 0x23bc474861f08ba 0x22c45988df10f6) (w 0x14c03f807b0a8a 0xa443480750a46 0x26b40c7807c8043 0x1d2c2fc86430c8a)) (q (w 0x5343f884f313e6 0x18e404287e90542 0x4cc30f845d0a9e 0x22cc21388e9075a) (w 0xfe002807500ee 0x6c40cb80b10035 0x60405385d5041a 0x133c0c34053800a))))))) (q (q (q (q (q (q (w 0x6c344851d09aa 0x65c10280c30a7a 0x8342e581b1031a 0x166002864b0302) (w 0x289417785a515e5 0xa340a9805300b2 0x1d5c143864b014e 0x1d443bf874b135a)) (q (w 0xff443d863909e6 0x2b43f4845f029a 0x16600280751166 0x14dc06c857d00a5) (w 0x8e41f48303062e 0xff402c824b061a 0x1dfc3a6894d0a9e 0x117c0a684f30ea2))) (q (q (w 0x109c0c080ad0fd2 0x141d680751166 0x1dc43d88e9007e 0xa443480750042) (w 0x7e2010c0a1080a 0x1405880a70096 0xfe0cb81b48053 0xc3402a828902a5)) (q (w 0x29c1998c0700b6 0x46a025c0050302 0x108c251826f0c82 0x12c0998abd197e) (w 0x8403a8077015a 0xc1a029c277000a 0x8402983f500ea 0xb4c4a78b6080a7)))) (q (q (q (w 0x10dc02d8bcd0f96 0x138c0c08333014e 0x106c1e78743100e 0x22cc43d83c108ba) (w 0x14c01083f500ea 0x2d3202cc0a1000a 0x1cec1858305005e 0x11dc43483ad0ba2)) (q (w 0x21ec1e0845d079e 0x1d447488b311be 0x86010805300b2 0xbe002807503fd) (w 0x187c01482df14d9 0x14e13788b28053 0x14125405980ea 0x1f600280a680f7))) (q (q (w 0x8da03fc0050161 0x1411c408b800a 0x2460028184811b 0x25da049c0050491) (w 0x144bc4095800a 0x26e00282ba8133 0x54a04fc0050589 0x1416940a3800a)) (q (w 0x29e00281c0814b 0xaaa054c0050655 0x141aa40ab800a 0x2be002835a815b) (w 0x7f2058c0050249 0x1409940b3800a 0x60028000816b 0x60205cc00505e9))))) (q (q (q (q (w 0x1402140bd800a 0x2fe00282a28087 0x11a2061c00502f1 0x141fe40c9800a) (w 0x36600280ea819f 0xab206ec00506e1 0x1406f40e3800a 0x36002800c81bf)) (q (w 0x89a073c00505a1 0x15401f4005800a 0x1f4017805b0146 0x9bc474402f817a) (w 0x28405a804b007f 0xce43068a8281d7 0x11403a8433154a 0x16c02a81b50082))) (q (q (w 0x24aa022c0bd00fa 0x17c54a88070832 0x2a9a02fc3cf0596 0x23bc3478a89061e) (w 0x3e4165846b00be 0xa0c1ce8045080a 0x104046807b04fa 0x15420381b50232)) (q (w 0x1d4042807d00b6 0xccc05e861f0042 0xfc13680eb00b2 0x10ac2a98ab0807f) (w 0x2d43eb8ae308d6 0x1d4436804b010a 0x15c01f887910f6 0x10601f802110e2)))) (q (q (q (w 0x21ea022c45510f5 0xfc020887f00ee 0x841ce403f80ea 0x12e03f801a8083) (w 0x14ec190841501aa 0x2ef433984990bf2 0x16e4d6891b0b4e 0x1f2c03f80cb059d)) (q (w 0x151402d8779183e 0x169c219802f00fa 0x2d413782c3007e 0x1fa2017c0410c6a) (w 0x16c3cd8391010a 0x1f445982c30a9e 0x190431a80750866 0xbc020803f04de))) (q (q (w 0x1c62017c04100ae 0x12c422c83d101ea 0xe9463d40418c8e 0x1ee20780b680bf) (w 0x22cc5c080790d39 0x29203cc54f0c6a 0xf3c2a7801d0e4e 0x2dc03c82cb083a)) (q (w 0x118403a803f089a 0x1bc459401d805e 0x1a603488cc805f 0x1be4618077118d) (w 0x82403cc07f0195 0x2534014408d8866 0x11ac37c86fb135a 0x307c03181a88053)))))) (q (q (q (q (q (w 0x44c1528b2103c2 0x1bfc36289050efe 0xb3c3e58a570df6 0x1fa4150846b0866) (w 0x4fc03c861f010a 0x1fa401788690582 0x2342a780b5010a 0x84034846111de)) (q (w 0x1d400e826f007e 0xb3c008801280c7 0x3440ac8525050a 0x8bc0318807004e) (w 0x131421983d3010a 0x1a4230826f11de 0x2a9a008c021003a 0x4e1e0846b0182))) (q (q (w 0x7a031c14914ad 0x26b438987a307b6 0x1c9c39689a31206 0xf3c05283270c76) (w 0x153c20e84770782 0x24140dc8472803f 0x1d1c2d2873513be 0x9441298305152e)) (q (w 0x18c2e882b70572 0x201c266801f0762 0x11ac15080290026 0x153c193808501f2) (w 0x2f401f8869083a 0xf041e7863b07ea 0x23bc46f88cd08ee 0x8401780110596)))) (q (q (q (w 0x2332008c01d00ea 0x42009c8d100ee 0x9c3fa401184da 0x1e2402d82b71116) (w 0x1864043842b0c7a 0x21ec03b8c3900ca 0x21b401f85c700fa 0x44438843300ea)) (q (w 0x4403a80450042 0x7621483868023 0x7e03f807d0035 0x66417e81db0361) (w 0x2f4045801f00aa 0x9dc010c01101ba 0x1d413b88b2804f 0x24404d40298042))) (q (q (w 0xcc264403f8146 0x2440f388070956 0x28c22f809b084e 0x1406487e9056e) (w 0x18c40148043010a 0x9c47688cd0022 0x2fa019c02100ae 0x23bc00880c9007e)) (q (w 0xce01388ed0066 0x2334357842703f1 0x1e8402b891b0882 0xa842358ad90f36) (w 0x6c01580850fd2 0x334010807f00fa 0xa430f824d07ea 0x4401380330c82))))) (q (q (q (q (w 0x23c1dc8060807f 0x106405d86fa808b 0x58410d80d305de 0x76c0f280450f96) (w 0xe43f4809b0542 0x214048850d007a 0x27c11880ad0036 0x1e7c002807d017e)) (q (w 0x10c010808b00fe 0x23bc014861f0022 0xcc01388cd007e 0x1201cc02711d2) (w 0x15c0088039056e 0x3941a440398042 0xe4459081e10812 0x1be437d89ad120a))) (q (q (w 0x1fa40c682a105de 0x2ac05682b7038e 0x1fc3cf8005017e 0x10c03a801308ba) (w 0x23bc44d80290c3e 0x1544019821d007e 0x8400880270072 0x4c02b80208027)) (q (w 0x2c242f485c28027 0x2dc13b840e804f 0xce009802100ea 0x22cc2aa88f51395) (w 0x297c3d8875304b2 0x10c01080750592 0x12ec0088405094a 0x124c47740398026)))) (q (q (q (w 0xfe03a802f0042 0xcc01c82e7005d 0x12ec252804300ea 0x15c0088013080a) (w 0x9403d40218042 0x4c2024025816e 0x21454a87e88027 0xf3c1e082cb0067)) (q (w 0x11604f88068073 0x107401c803f00ee 0x8400880750052 0x18d443d40118026) (w 0x2b8c56c40138c52 0x86008826f121e 0x235c3f4861d17f1 0x22ca010c0110042))) (q (q (w 0x43a014c075021e 0x37c025403980ea 0x26401fc07d04ee 0x6a014c4050052) (w 0x118c5d6404b81aa 0x1d6c25081d3029a 0x4bc04283e30fae 0x25343a986ed1602)) (q (w 0xf9431e878b0f26 0x44439861910d2 0x74009826f112a 0x1565b980110052) (w 0x2141f1864d0fad 0x9bc438888f075a 0x4c1f280550b8e 0x440148619003a)))))))) (q (q (q (q (q (q (w 0x1d342fd8cac803b 0x15621389ff09da 0x16e0a6845f08e1 0x50400d83a115a9) (w 0x1740ab807d00fe 0x16c3e5405d845a 0x109c31188e900ba 0x10e400888d70612)) (q (w 0xc2402a84ab100e 0x2143f4845f029a 0x21ec16180130142 0x233401488d70c46) (w 0x7a00ec011003a 0xf7c00b401f81be 0xf40df8a7301d2 0x6c0c48415082e))) (q (q (w 0x28c03f80010136 0x1406480ad00fa 0xfc00e40178022 0x5c24c8026807b) (w 0xadc06b866d016a 0x68c2484017800a 0x17fc3d082ef0eba 0x4bc0638ad90df6)) (q (w 0x157c00b86410542 0x1fa422f84270612 0x1415b801f010a 0x4446b86230086) (w 0xa400e803d119a 0x9bc46b4017880a 0xf0402c401d8022 0x119407f4027802e)))) (q (q (q (w 0x5c13780850fd2 0x9e00e80270c3a 0xf041bc80710f11 0xfd4003806b0846) (w 0xf0404c80b50022 0x21ca014c027002e 0x1ca01ec0111412 0x240c4d687530012)) (q (w 0x1e4c15e8905039e 0x18f44e5878b0f12 0x128c31985490a3e 0xf430a84230c82) (w 0x31445940098006 0x2443d804300ea 0x2601380170052 0x21ea013c19901b5))) (q (q (w 0x14446c402980d6 0x5a01ec01111ae 0x52004c009026a 0x32405980010ad6) (w 0x7a000c0090d22 0x74439800900ae 0x22aa00bc0111176 0x4400b82cb00ea)) (q (w 0x7600888d7002f 0xd62a486170069 0x1f4007800b0035 0x1a44194808300fe) (w 0x1f419a400b8866 0x6e219815901a2 0x5433083b505c1 0x6c200ac0a30d22))))) (q (q (q (q (w 0x179406780a90126 0x11c13384ff0b32 0x28c11280150306 0x10cc47486910016) (w 0x26ec2cc84fa807f 0x11c00c8499001e 0x8943c480151236 0xca405182c904ea)) (q (w 0x1d4005886d0fea 0x15c348826f0866 0xfc31480010012 0x252000c00900ae) (w 0x2d413787d70bc2 0x2de40e483528017 0x12e4150861d0a3e 0x1d741778c0103e2))) (q (q (w 0x1e8414386c91236 0x11ac01087a50f36 0x4fc16482a10132 0x237c40387e910f6) (w 0x7404280130016 0x405a86410006 0x6c0048057003e 0x6202800900ae)) (q (w 0x6000854b0039 0x15c00f826f10f1 0x23a400088c10012 0x9c05c40018002) (w 0x2e05b80e303ce 0xfd41e080530051 0x93c3028176802b 0xf3c28f81cd04aa)))) (q (q (q (w 0x190430e887b1166 0x7403a801505f2 0x56000863307ea 0x1fec026826b03b9) (w 0xf0405a800b1166 0x15c00083f5003a 0xac05c40198012 0xe6c38e86d3191a)) (q (w 0x15c193837b006a 0x241658641049a 0x240c3c5890511fe 0x187431e8789135a) (w 0x22b40008633003a 0xfd416588991702 0xca00ec0110002 0x74459841d079e))) (q (q (w 0x5400080030032 0x10f44c1400180ea 0xfb402f85fb0ac6 0x10ac176829d0522) (w 0x246c3c588ff129a 0x9d43c8877f0f12 0x27402540158002 0x1efc0af82cf00fe)) (q (w 0x1c54024801514ae 0x1e2c3c982870082 0x1bb413a842b0f2a 0x21b444782c9027e) (w 0x33443987d70fea 0x42e3826f1076 0x15c00d84330006 0xe008800900ea)))))) (q (q (q (q (w 0x169c0f987790709 0x32c16787cb0002 0x24219805700fe 0x42e3831f11ae) (w 0x1e419a40158022 0xb0c00a401980fa 0x214009800310f6 0x10140048057003e)) (q (w 0x1a8c48e83908007 0x21cc3f188ab0586 0x4e00886410002 0x435082ed0359) (w 0x76174852a802b 0x417682e50d41 0x400e80148043 0x3cc12140158042))) (q (q (w 0x4a4093820103ea 0xfdc36588ff0efe 0x1eac3d780f7065e 0xb2402783b30f66) (w 0x2c12084b70f3a 0x1c04281a700ae 0x66c00482cb016a 0x42d385590c2e)) (q (w 0x1ac021803d0a3e 0x1e00183f504de 0x1e0038015002d 0x1c00183c11165) (w 0x21400980150017 0x262005c0750016 0x4e00180070782 0xa343d586f10135)))) (q (q (w 0x190400581c314d6 0x4009857f0c3a 0x2e008800711ae 0xd1c236817f1639) (w 0x12b448287790f5e 0x1d8c4d687670062 0x147c2de80230016 0x2427185a70076)) (w 0x226c46f80030c66 0x4c2bf861d0c82 0x42e3831f11ae 0x261f28011000e))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1040496),(1,1040470),(2,14429962423),(3,1040505),(4,1745023),(6,1148557009375387838),(7,14631420108),(8,229),(9,1040508),(12,972895727750414376),(13,123709487833128),(15,14429904936),(18,117661972283516),(22,66527433515093),(23,14228111444),(28,12214804564),(33,1499169),(34,140200014446622),(43,1843241),(46,40046218635185245107418413071381889053),(51,1745030),(52,15033417824),(54,12101532540046932566084),(55,117661972283478),(58,213),(59,17114497145),(63,133),(64,77078356133923176916377782),(66,157),(68,12214845561),(69,1499315),(75,15302312036),(77,12617965732),(79,17114259615),(80,1490985),(83,1148557009375387807),(86,12282282134),(87,9445881522747390451870),(88,1148557009375125624),(90,2064508),(97,11611185192),(99,309521885785499997353873653820),(108,1153061709319905485),(115,1148557009375576279),(126,197369115893845),(139,563012082606833681),(151,15385147560759407583300),(170,15385147569556373045333),(177,1819512527466668073),(187,196819360079910),(204,100616522227752),(229,14020088501504192159789),(230,55531176370198),(234,633901471333094497890808266959),(244,12544308441011423191108),(301,8215247431306696713913639419248671),(302,57733181580107307199561768),(330,563012082607071317),(345,999917328065019987),(393,13503584177088541343790),(411,115154538272372861508034641),(478,1148557009375387855),(480,8322211925),(511,1139534965237276850),(540,4280153585190527598621),(553,15237542090120239030342),(570,9408852906269715611854),(616,140200551833772),(656,1868003),(734,1612358493171130455),(758,12986944727638753320991),(851,1878051628054650948),(975,100615448461432),(1076,1491011),(1097,1144039658134380649),(1158,1153061708313116883),(1190,3416405),(1230,12544240884268300673106),(1357,2941269),(1381,9408852906269715513494),(1431,13208400238713451716655),(1456,1585320401323098129),(1535,12986944728738600517663)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2748101 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (w 0x10740aa87630b79 0x235c00180091166 0x440008013000e 0xe00880968003) (w 0xffa003c0010111 0x36433f800f015e 0x39c006868b077a 0xc2431184388013)) (q (w 0x2c04080688017 0x2447480850fd2 0x4447780030a42 0x2c47440098002) (w 0x21405380690fd2 0x1c47780090036 0x2d403a802f004a 0x72a004c0010006))) (q (q (w 0x884189858d066e 0xbbc3738777165e 0x17440382c104b6 0x1fa4150814d09e6) (w 0x1b45b087cb010a 0x1bec387874d0ec6 0xc2421388e9025e 0x1d4017829508ba)) (q (w 0x2430e88690a96 0x21ec31c88df0006 0x114a005c001000e 0xfbc56587270642) (w 0xf3448685a501c2 0x23a434781d508ea 0xbc184846b022e 0x57c3e5854b00ea)))) (q (q (q (w 0x131421987e90032 0x18e40058069010a 0x1c477887b1186 0xc004861d0caa) (w 0xb401c40078002 0x2600380030a92 0x73412a80fd02ed 0x1c0018075005e)) (q (w 0xe000800910f6 0x403a801f00dd 0x1dc449802c800f 0xc0038075005e) (w 0x26a003c0010022 0xdc26880c304ba 0x19c0cc826304be 0x7c00140098116))) (q (q (w 0xc477800900de 0x2672005c001000e 0x11ac20e81771536 0x2b40c680850fd2) (w 0xf3c1e088d70f3e 0x44778009005e 0x1c005807f0022 0x1e05080038006)) (q (w 0x260008075005d 0x4001827711dd 0xc8415980c68003 0x6940b1833f0c8a) (w 0x2143f482a105de 0x1d345ff825b0932 0x117435386fb0e1e 0x226c46f80b111da))))) (q (q (w 0x235c2af83090086 0x201c06b88cd084e 0x230c00282b7013e 0x1d4001800900ee) (w 0x10e43f440058022 0x188c00288e9010a 0x235c1848007119a 0x44004800100ee)) (q (w 0x17b4022400580ea 0x7a422e894d0e9a 0x1c31180050782 0x1dc46688d70612) (w 0x4403a80090002 0x300ae 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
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
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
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
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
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
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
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
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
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
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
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
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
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
  have good : Claims4 f s2748101 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3973,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1166 85),Z2193,(R u57 Z2927 57)⟩,⟨⟨(R Z350 u69 69),Z4081,(R Z350 u69 69),(R Z350 u69 69)⟩,(R u85 Z1481 85),Z2367,(R Z3258 u123 123)⟩,⟨(R Z665 u69 69),(R u101 (R u65 Z1704 65) 101),Z2471,Z3618⟩,⟨Z924,(R u37 Z1970 37),Z2765,Z3830⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3998,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1205,(R u36 Z2228 36),(R u57 Z2953 57)⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z4100,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,(R u32 Z1516 32),Z2387,Z3325⟩,⟨Z724,Z1765,(R Z2537 u115 115),Z3668⟩,⟨Z989,Z2011,Z2799,Z3876⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4025,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1288,(R u37 Z2296 37),(R u57 Z3106 57)⟩,⟨⟨Z531,Z4129,Z531,Z531⟩,(R u32 Z1559 32),Z2412,Z3446⟩,⟨Z781,(R u36 Z1843 36),(R u51 Z2619 51),Z3737⟩,⟨(R u85 Z1066 85),Z2057,(R Z2854 u115 115),Z3904⟩⟩,⟨⟨⟨Z261,Z4046,Z261,Z261⟩,(R (R Z1390 u92 92) u123 123),Z2343,Z3204⟩,⟨⟨(R u76 (R u74 Z592 74) 76),(R Z4157 u124 124),(R u76 (R u74 Z592 74) 76),(R u76 (R u74 Z592 74) 76)⟩,(R Z1601 u96 96),Z2434,Z3525⟩,⟨(R Z827 u96 96),(R u37 Z1913 37),(R u36 Z2664 36),Z3784⟩,⟨(R u85 Z1108 85),(R u121 Z2106 121),Z2907,Z3952⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3979,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1170 85),Z2200,(R u121 Z2940 121)⟩,⟨⟨Z379,Z4085,Z379,Z379⟩,(R u85 Z1490 85),Z2371,(R Z3263 u123 123)⟩,⟨Z674,(R u36 Z1726 36),Z2476,Z3633⟩,⟨Z932,Z1983,Z2769,Z3858⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z4008,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,Z1220,Z2235,(R u57 Z3000 57)⟩,⟨⟨(R u76 (R u74 Z489 74) 76),Z4115,(R u76 (R u74 Z489 74) 76),(R u76 (R u74 Z489 74) 76)⟩,Z1536,Z2391,Z3333⟩,⟨Z749,(R u36 Z1774 36),Z2565,Z3708⟩,⟨Z1022,(R u36 Z2022 36),(R u51 Z2812 51),Z3881⟩⟩,⟨⟨⟨Z141,(R Z4031 u124 124),Z141,Z141⟩,(R u74 Z1331 74),(R u101 Z2310 101),(R u57 Z3118 57)⟩,⟨⟨(R u76 Z541 76),Z4135,(R u76 Z541 76),(R u76 Z541 76)⟩,(R u32 Z1563 32),Z2416,Z3458⟩,⟨(R u32 Z791 32),(R u101 Z1889 101),(R u51 Z2649 51),Z3756⟩,⟨(R u21 Z1077 21),(R Z2062 u100 100),Z2862,Z3909⟩⟩,⟨⟨⟨Z287,Z4051,Z287,Z287⟩,(R u32 (R u28 Z1395 28) 32),Z2347,(R Z3209 u122 122)⟩,⟨⟨(R u76 (R u74 Z604 74) 76),(R Z4162 u124 124),(R u76 (R u74 Z604 74) 76),(R u76 (R u74 Z604 74) 76)⟩,(R u32 (R u28 Z1611 28) 32),(R Z2456 u64 64),Z3563⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1933 101),(R (R (R Z2694 u100 100) u115 115) u124 124),Z3810⟩,⟨(R u85 Z1112 85),(R Z2139 u10 10),(R u57 Z2914 57),(R Z3958 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3983,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u32 Z1191 32),(R Z2219 u123 123),(R u121 Z2944 121)⟩,⟨⟨Z403,Z4092,Z403,Z403⟩,(R u32 Z1503 32),Z2376,Z3304⟩,⟨(R Z696 u10 10),Z1732,Z2482,Z3654⟩,⟨(R u51 Z956 51),(R u101 Z1988 101),Z2777,Z3862⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4014,(R u1 Z92 1),(R u1 Z92 1)⟩,(R Z1232 u96 96),(R u76 Z2253 76),(R u57 (R u51 Z3010 51) 57)⟩,⟨⟨(R u76 (R u74 Z499 74) 76),Z4120,(R u76 (R u74 Z499 74) 76),(R u76 (R u74 Z499 74) 76)⟩,Z1546,Z2398,Z3352⟩,⟨Z771,Z1809,(R Z2588 u122 122),Z3715⟩,⟨(R Z1036 u92 92),(R u36 Z2030 36),(R u51 Z2823 51),Z3885⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4036,(R u76 Z172 76),(R u76 Z172 76)⟩,(R u28 Z1346 28),Z2330,(R u121 Z3143 121)⟩,⟨⟨(R u76 Z545 76),Z4140,(R u76 Z545 76),(R u76 Z545 76)⟩,Z1591,Z2421,Z3500⟩,⟨(R u76 Z804 76),(R u101 Z1895 101),(R u51 Z2654 51),Z3761⟩,⟨(R u21 Z1082 21),(R u57 Z2070 57),(R Z2881 u64 64),Z3942⟩⟩,⟨⟨⟨Z305,Z4056,Z305,Z305⟩,(R u32 (R u28 Z1405 28) 32),Z2354,(R Z3232 u64 64)⟩,⟨⟨Z619,Z4167,Z619,Z619⟩,Z1659,(R Z2460 u64 64),Z3570⟩,⟨Z883,(R u101 Z1938 101),(R u37 (R u21 Z2719 21) 37),Z3820⟩,⟨(R u21 Z1131 21),(R Z2143 u10 10),(R u57 Z2919 57),Z3963⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3990,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u32 Z1197 32),Z2223,(R u57 Z2949 57)⟩,⟨⟨(R u1 Z417 1),Z4096,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u32 Z1512 32),Z2382,(R (R Z3316 u96 96) u124 124)⟩,⟨Z707,Z1758,Z2486,Z3661⟩,⟨Z970,(R u101 Z1998 101),Z2793,Z3868⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4020,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u121 Z1268 121),(R u37 Z2278 37),(R u57 (R u51 Z3014 51) 57)⟩,⟨⟨Z512,Z4124,Z512,Z512⟩,(R u32 Z1554 32),Z2402,Z3395⟩,⟨Z776,(R u36 Z1830 36),(R Z2593 u122 122),Z3721⟩,⟨(R Z1041 u92 92),Z2047,Z2840,Z3899⟩⟩,⟨⟨⟨Z179,Z4041,Z179,Z179⟩,Z1379,Z2336,(R Z3180 u64 64)⟩,⟨⟨Z554,Z4146,Z554,Z554⟩,Z1597,Z2427,Z3517⟩,⟨(R u76 Z810 76),(R u37 Z1907 37),Z2658,Z3775⟩,⟨(R u85 Z1103 85),(R u121 Z2093 121),Z2897,Z3947⟩⟩,⟨⟨⟨Z335,Z4061,Z335,Z335⟩,(R u21 Z1467 21),Z2361,(R Z3236 u64 64)⟩,⟨(R Z644 u5 5),(R u37 (R u1 Z1678 1) 37),Z2466,Z3614⟩,⟨Z920,(R u37 Z1959 37),(R u101 (R u85 Z2745 85) 101),Z3826⟩,⟨(R u21 Z1145 21),Z2188,(R u57 Z2923 57),Z3968⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3975,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u85 Z1167 85),Z2194,(R u57 Z2928 57)⟩,⟨⟨(R Z352 u69 69),Z4082,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 Z1482 85),Z2368,(R Z3259 u123 123)⟩,⟨(R Z669 u69 69),Z1712,Z2472,Z3619⟩,⟨Z925,(R u37 Z1971 37),Z2766,Z3832⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z4000,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,Z1214,Z2229,(R u57 Z2954 57)⟩,⟨⟨(R u65 Z443 65),Z4101,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1519,Z2388,Z3327⟩,⟨Z731,(R u36 Z1770 36),Z2541,Z3670⟩,⟨(R u28 Z1000 28),(R u36 Z2016 36),Z2802,Z3878⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4026,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u28 Z1290 28),Z2299,(R u57 Z3111 57)⟩,⟨⟨Z532,(R Z4130 u124 124),Z532,Z532⟩,(R u32 Z1560 32),Z2413,Z3449⟩,⟨(R u32 Z785 32),(R u36 Z1844 36),(R u51 Z2620 51),Z3742⟩,⟨(R u85 Z1069 85),(R Z2058 u100 100),(R Z2855 u115 115),Z3905⟩⟩,⟨⟨⟨Z262,(R Z4047 u124 124),Z262,Z262⟩,(R (R Z1391 u92 92) u123 123),Z2344,(R Z3205 u122 122)⟩,⟨⟨(R u76 (R u74 Z593 74) 76),Z4158,(R u76 (R u74 Z593 74) 76),(R u76 (R u74 Z593 74) 76)⟩,(R Z1603 u96 96),Z2435,Z3546⟩,⟨Z830,(R u37 Z1914 37),(R u36 Z2666 36),Z3786⟩,⟨(R u85 Z1109 85),Z2112,Z2908,Z3953⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3980,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1171 85),Z2201,(R u121 Z2941 121)⟩,⟨⟨Z400,Z4086,Z400,Z400⟩,(R u85 Z1493 85),Z2372,Z3292⟩,⟨Z691,(R u36 Z1727 36),Z2477,Z3635⟩,⟨Z934,(R u101 Z1985 101),Z2770,Z3859⟩⟩,⟨⟨⟨Z88,Z4010,Z88,Z88⟩,Z1221,(R u36 Z2237 36),(R u57 (R u51 Z3001 51) 57)⟩,⟨⟨(R u76 (R u74 Z496 74) 76),Z4116,(R u76 (R u74 Z496 74) 76),(R u76 (R u74 Z496 74) 76)⟩,Z1543,Z2392,Z3337⟩,⟨Z751,(R u51 (R u36 Z1775 36) 51),Z2567,Z3710⟩,⟨Z1025,Z2025,(R u51 Z2813 51),Z3882⟩⟩,⟨⟨⟨(R u36 Z154 36),Z4032,(R u36 Z154 36),(R u36 Z154 36)⟩,(R (R Z1336 u92 92) u122 122),(R u101 Z2311 101),(R u121 Z3132 121)⟩,⟨⟨(R u76 Z542 76),Z4136,(R u76 Z542 76),(R u76 Z542 76)⟩,Z1569,Z2417,Z3467⟩,⟨Z792,(R u101 Z1890 101),(R u51 (R u36 Z2650 36) 51),Z3758⟩,⟨(R u21 Z1078 21),(R Z2063 u100 100),Z2863,(R Z3915 u124 124)⟩⟩,⟨⟨⟨Z288,Z4052,Z288,Z288⟩,(R u28 Z1398 28),Z2348,(R Z3210 u122 122)⟩,⟨⟨(R u76 (R u74 Z606 74) 76),Z4164,(R u76 (R u74 Z606 74) 76),(R u76 (R u74 Z606 74) 76)⟩,(R u32 (R u28 Z1612 28) 32),Z2457,Z3564⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1934 101),(R (R (R Z2697 u100 100) u115 115) u124 124),Z3811⟩,⟨Z1128,(R Z2140 u10 10),(R u57 Z2915 57),Z3959⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3984,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1192,(R Z2220 u123 123),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z404,Z4093,Z404,Z404⟩,(R u32 Z1504 32),Z2377,(R (R Z3312 u96 96) u124 124)⟩,⟨(R Z697 u10 10),Z1737,Z2483,Z3656⟩,⟨Z957,(R u101 Z1995 101),Z2778,Z3863⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4016,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1235,(R u76 Z2256 76),(R u57 Z3011 57)⟩,⟨⟨(R u76 (R u74 Z500 74) 76),(R Z4121 u124 124),(R u76 (R u74 Z500 74) 76),(R u76 (R u74 Z500 74) 76)⟩,(R Z1547 u96 96),Z2399,Z3357⟩,⟨Z772,(R (R Z1812 u100 100) u115 115),(R Z2589 u122 122),Z3716⟩,⟨(R Z1037 u92 92),Z2031,(R u51 Z2824 51),Z3886⟩⟩,⟨⟨⟨Z173,Z4037,Z173,Z173⟩,(R u28 Z1347 28),Z2332,(R u121 Z3144 121)⟩,⟨⟨(R u76 Z546 76),Z4142,(R u76 Z546 76),(R u76 Z546 76)⟩,Z1592,Z2424,Z3501⟩,⟨Z805,(R u101 Z1898 101),(R u51 (R u36 Z2655 36) 51),Z3762⟩,⟨(R u21 Z1083 21),(R u57 Z2074 57),(R Z2884 u64 64),Z3943⟩⟩,⟨⟨⟨Z308,Z4057,Z308,Z308⟩,(R u32 (R u28 Z1407 28) 32),Z2356,(R Z3233 u64 64)⟩,⟨Z621,(R u37 (R u1 Z1666 1) 37),(R Z2461 u64 64),Z3589⟩,⟨Z901,(R u101 Z1939 101),(R u37 (R u21 Z2720 21) 37),Z3822⟩,⟨(R u21 Z1133 21),(R Z2164 u122 122),(R u57 Z2920 57),Z3964⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3991,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u32 Z1199 32),Z2224,(R u57 Z2950 57)⟩,⟨⟨(R Z429 u10 10),(R Z4097 u124 124),(R Z429 u10 10),(R Z429 u10 10)⟩,(R u32 Z1513 32),Z2383,Z3319⟩,⟨(R u74 Z709 74),(R Z1760 u100 100),Z2487,Z3663⟩,⟨Z979,(R u101 Z1999 101),Z2794,Z3873⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4021,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u121 Z1274 121),(R u37 Z2284 37),(R u57 Z3015 57)⟩,⟨⟨Z525,Z4125,Z525,Z525⟩,(R u32 Z1556 32),Z2406,Z3399⟩,⟨Z777,(R u36 Z1839 36),(R u51 Z2615 51),Z3722⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2051,Z2841,Z3900⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4042,(R u76 Z181 76),(R u76 Z181 76)⟩,Z1381,Z2340,(R Z3181 u64 64)⟩,⟨⟨Z555,Z4147,Z555,Z555⟩,Z1598,Z2428,Z3519⟩,⟨(R u76 Z814 76),(R u37 Z1908 37),(R u36 Z2659 36),Z3776⟩,⟨(R u85 Z1104 85),(R u121 Z2096 121),Z2901,Z3948⟩⟩,⟨⟨⟨Z343,(R Z4062 u124 124),Z343,Z343⟩,Z1470,Z2362,Z3246⟩,⟨Z645,(R u101 (R u65 Z1692 65) 101),Z2467,Z3615⟩,⟨Z921,(R u37 Z1960 37),(R u101 (R u85 Z2746 85) 101),Z3827⟩,⟨(R u85 Z1156 85),Z2189,(R u57 Z2924 57),Z3970⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3977,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u85 Z1168 85),Z2195,(R u57 Z2929 57)⟩,⟨⟨Z353,Z4083,Z353,Z353⟩,(R u85 Z1487 85),Z2369,(R Z3260 u123 123)⟩,⟨(R Z670 u69 69),(R u36 Z1723 36),Z2473,Z3620⟩,⟨Z927,(R u37 Z1972 37),Z2767,Z3835⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z4002,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,Z1215,(R u36 Z2231 36),(R u57 Z2955 57)⟩,⟨⟨(R u76 (R u74 Z486 74) 76),Z4102,(R u76 (R u74 Z486 74) 76),(R u76 (R u74 Z486 74) 76)⟩,Z1520,Z2389,Z3328⟩,⟨Z737,(R u51 (R u36 Z1771 36) 51),Z2562,Z3680⟩,⟨(R u28 Z1006 28),(R u36 Z2017 36),Z2806,Z3879⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4029,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u28 Z1299 28),(R u101 Z2304 101),(R u57 Z3112 57)⟩,⟨⟨(R Z533 u12 12),Z4131,(R Z533 u12 12),(R Z533 u12 12)⟩,(R u32 Z1561 32),Z2414,Z3452⟩,⟨Z786,(R u37 Z1878 37),Z2647,Z3746⟩,⟨(R u85 (R Z1075 u69 69) 85),(R Z2059 u100 100),(R Z2858 u115 115),Z3907⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4048,(R Z270 u5 5),(R Z270 u5 5)⟩,(R (R Z1392 u92 92) u123 123),Z2345,(R Z3206 u122 122)⟩,⟨⟨(R u76 (R u74 Z595 74) 76),Z4160,(R u76 (R u74 Z595 74) 76),(R u76 (R u74 Z595 74) 76)⟩,(R u32 (R u28 Z1607 28) 32),Z2437,Z3547⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1915 37),(R u36 Z2667 36),Z3787⟩,⟨(R u85 Z1110 85),Z2117,Z2909,Z3955⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3981,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1182,Z2203,(R u121 Z2942 121)⟩,⟨⟨Z401,Z4087,Z401,Z401⟩,Z1500,Z2374,Z3293⟩,⟨(R Z694 u10 10),(R u36 Z1728 36),Z2478,Z3652⟩,⟨Z936,(R u101 Z1986 101),Z2771,Z3860⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4011 u124 124),(R u1 Z90 1),(R u1 Z90 1)⟩,Z1227,(R u36 Z2240 36),(R u57 Z3002 57)⟩,⟨⟨(R u76 (R u74 Z497 74) 76),Z4118,(R u76 (R u74 Z497 74) 76),(R u76 (R u74 Z497 74) 76)⟩,Z1544,Z2394,Z3339⟩,⟨Z760,(R u51 Z1782 51),Z2574,Z3712⟩,⟨Z1028,(R u36 Z2028 36),Z2814,Z3883⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4033,(R u36 Z160 36),(R u36 Z160 36)⟩,Z1341,Z2325,(R u121 Z3137 121)⟩,⟨⟨(R u76 Z543 76),(R Z4138 u124 124),(R u76 Z543 76),(R u76 Z543 76)⟩,Z1572,Z2418,Z3488⟩,⟨(R u32 Z793 32),(R u101 Z1891 101),(R u51 Z2652 51),Z3759⟩,⟨(R u21 Z1080 21),Z2064,Z2869,Z3917⟩⟩,⟨⟨⟨Z289,Z4054,Z289,Z289⟩,(R u32 (R u28 Z1399 28) 32),Z2351,Z3211⟩,⟨⟨(R (R u76 Z616 76) u92 92),(R Z4165 u124 124),(R (R u76 Z616 76) u92 92),(R (R u76 Z616 76) u92 92)⟩,(R u32 (R u28 Z1617 28) 32),(R Z2458 u64 64),Z3566⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1936 101),(R u37 (R u21 Z2710 21) 37),Z3816⟩,⟨Z1129,(R Z2141 u10 10),(R u57 Z2916 57),Z3960⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3985,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u32 Z1193 32),(R Z2221 u123 123),(R u57 Z2947 57)⟩,⟨⟨Z405,Z4094,Z405,Z405⟩,Z1510,Z2379,(R (R Z3313 u96 96) u124 124)⟩,⟨(R u74 Z698 74),Z1755,Z2484,Z3658⟩,⟨Z967,(R u101 Z1996 101),Z2790,Z3864⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4017,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u57 Z1242 57),(R u76 Z2262 76),(R u57 Z3012 57)⟩,⟨⟨(R u76 (R u74 Z501 74) 76),Z4122,(R u76 (R u74 Z501 74) 76),(R u76 (R u74 Z501 74) 76)⟩,(R Z1550 u96 96),Z2400,Z3372⟩,⟨Z773,(R (R Z1814 u100 100) u115 115),(R Z2591 u122 122),Z3718⟩,⟨(R Z1039 u92 92),Z2045,(R u51 Z2825 51),Z3896⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4039,(R u76 Z175 76),(R u76 Z175 76)⟩,(R u28 Z1349 28),Z2333,Z3158⟩,⟨⟨(R u76 Z547 76),Z4144,(R u76 Z547 76),(R u76 Z547 76)⟩,Z1595,Z2425,Z3505⟩,⟨Z807,(R u101 (R Z1904 u69 69) 101),(R u51 Z2656 51),Z3763⟩,⟨(R u21 Z1085 21),(R u57 Z2076 57),(R Z2885 u64 64),Z3944⟩⟩,⟨⟨⟨Z331,Z4059,Z331,Z331⟩,(R u28 Z1409 28),Z2358,(R Z3234 u64 64)⟩,⟨Z622,(R u37 (R u1 Z1672 1) 37),Z2462,Z3591⟩,⟨Z903,Z1957,(R u101 (R u85 Z2736 85) 101),Z3823⟩,⟨(R u21 Z1141 21),Z2170,(R u57 Z2921 57),Z3965⟩⟩⟩,⟨⟨⟨⟨Z35,Z3992,Z35,Z35⟩,(R u32 Z1200 32),(R u36 Z2225 36),(R u57 Z2951 57)⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R Z4098 u124 124),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,(R u32 Z1514 32),Z2385,Z3321⟩,⟨(R u74 Z710 74),(R Z1761 u100 100),Z2488,Z3665⟩,⟨(R Z985 u115 115),(R u101 Z2000 101),Z2796,Z3874⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4023,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u121 Z1277 121),(R u37 Z2290 37),(R Z3073 u64 64)⟩,⟨⟨Z528,Z4127,Z528,Z528⟩,(R u32 Z1557 32),Z2409,Z3408⟩,⟨Z779,(R u36 Z1841 36),(R u51 Z2616 51),Z3724⟩,⟨(R u85 Z1060 85),Z2052,Z2842,Z3901⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4044,(R u76 Z184 76),(R u76 Z184 76)⟩,Z1384,Z2341,(R Z3182 u64 64)⟩,⟨⟨Z557,Z4154,Z557,Z557⟩,Z1599,Z2430,Z3521⟩,⟨(R u76 Z816 76),(R u37 Z1910 37),(R u36 Z2661 36),Z3778⟩,⟨(R u85 Z1105 85),(R u121 Z2100 121),Z2903,Z3950⟩⟩,⟨⟨⟨Z344,Z4063,Z344,Z344⟩,(R u85 Z1475 85),Z2365,Z3247⟩,⟨Z647,(R u101 (R u65 Z1698 65) 101),Z2468,Z3616⟩,⟨Z922,(R u37 Z1961 37),Z2753,Z3828⟩,⟨(R u85 Z1157 85),Z2191,(R u57 Z2925 57),Z3971⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z3978 u124 124),(R u1 Z16 1),(R u1 Z16 1)⟩,(R u85 Z1169 85),Z2196,(R u121 Z2939 121)⟩,⟨⟨Z377,Z4084,Z377,Z377⟩,(R u85 Z1488 85),Z2370,(R Z3262 u123 123)⟩,⟨Z671,(R u36 Z1724 36),Z2475,Z3632⟩,⟨Z929,(R u37 Z1974 37),Z2768,Z3854⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z4007,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,Z1218,(R u36 Z2234 36),(R u57 Z2956 57)⟩,⟨⟨(R u76 (R u74 Z488 74) 76),Z4114,(R u76 (R u74 Z488 74) 76),(R u76 (R u74 Z488 74) 76)⟩,Z1533,Z2390,Z3331⟩,⟨Z747,(R u51 (R u36 Z1773 36) 51),Z2563,Z3707⟩,⟨Z1016,Z2019,(R u51 Z2811 51),Z3880⟩⟩,⟨⟨⟨Z139,Z4030,Z139,Z139⟩,(R Z1313 u10 10),(R u101 Z2307 101),(R u57 Z3117 57)⟩,⟨⟨(R u76 Z539 76),Z4132,(R u76 Z539 76),(R u76 Z539 76)⟩,(R u32 Z1562 32),Z2415,Z3454⟩,⟨(R u32 Z787 32),(R u37 (R Z1888 u5 5) 37),(R u51 Z2648 51),Z3752⟩,⟨Z1076,(R Z2060 u100 100),Z2859,Z3908⟩⟩,⟨⟨⟨Z284,Z4049,Z284,Z284⟩,(R Z1393 u123 123),Z2346,(R Z3207 u122 122)⟩,⟨⟨(R u76 (R u74 Z602 74) 76),Z4161,(R u76 (R u74 Z602 74) 76),(R u76 (R u74 Z602 74) 76)⟩,(R u32 Z1609 32),Z2444,Z3550⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1932 101),Z2686,Z3789⟩,⟨(R u85 Z1111 85),Z2138,Z2911,Z3957⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3982,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u32 Z1187 32),(R Z2217 u123 123),(R u121 Z2943 121)⟩,⟨⟨Z402,Z4088,Z402,Z402⟩,(R u32 Z1501 32),Z2375,Z3298⟩,⟨Z695,Z1729,Z2480,Z3653⟩,⟨(R u51 Z954 51),(R u101 Z1987 101),Z2776,Z3861⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4012 u124 124),(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z1229 u96 96),Z2250,(R u57 Z3003 57)⟩,⟨⟨(R u76 (R u74 Z498 74) 76),Z4119,(R u76 (R u74 Z498 74) 76),(R u76 (R u74 Z498 74) 76)⟩,Z1545,Z2395,Z3341⟩,⟨Z770,(R u51 Z1785 51),Z2583,Z3713⟩,⟨Z1034,(R u36 Z2029 36),Z2815,Z3884⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4034,(R Z162 u12 12),(R Z162 u12 12)⟩,(R u28 Z1344 28),Z2329,(R u121 Z3138 121)⟩,⟨⟨(R u76 Z544 76),Z4139,(R u76 Z544 76),(R u76 Z544 76)⟩,Z1573,Z2420,Z3495⟩,⟨(R u32 Z797 32),(R u101 Z1894 101),(R u51 (R u36 Z2653 36) 51),Z3760⟩,⟨(R u21 Z1081 21),(R u57 Z2067 57),(R Z2880 u64 64),Z3940⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4055,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u32 (R u28 Z1401 28) 32),Z2353,Z3231⟩,⟨⟨Z618,(R Z4166 u124 124),Z618,Z618⟩,(R (R u32 Z1630 32) u64 64),(R Z2459 u64 64),Z3569⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1937 101),(R u37 (R u21 Z2716 21) 37),Z3817⟩,⟨(R u21 Z1130 21),(R Z2142 u10 10),(R u57 Z2917 57),Z3962⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3986,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u32 Z1196 32),(R Z2222 u123 123),(R u57 Z2948 57)⟩,⟨⟨Z406,Z4095,Z406,Z406⟩,(R u32 Z1511 32),Z2380,(R (R Z3315 u96 96) u124 124)⟩,⟨Z700,Z1757,Z2485,Z3660⟩,⟨Z968,(R u101 Z1997 101),Z2792,Z3866⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4018,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u121 Z1265 121),(R (R Z2270 u100 100) u124 124),(R u57 (R u51 Z3013 51) 57)⟩,⟨⟨(R u74 Z510 74),Z4123,(R u74 Z510 74),(R u74 Z510 74)⟩,Z1553,Z2401,Z3380⟩,⟨Z775,(R u36 Z1819 36),(R Z2592 u122 122),Z3719⟩,⟨(R Z1040 u92 92),Z2046,Z2830,Z3897⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4040,(R u76 Z178 76),(R u76 Z178 76)⟩,Z1358,Z2335,(R Z3179 u64 64)⟩,⟨⟨(R u76 Z548 76),(R Z4145 u124 124),(R u76 Z548 76),(R u76 Z548 76)⟩,Z1596,Z2426,Z3506⟩,⟨(R u76 Z808 76),Z1905,(R u51 (R u36 Z2657 36) 51),Z3764⟩,⟨(R u21 Z1086 21),(R u57 Z2080 57),Z2890,Z3945⟩⟩,⟨⟨⟨Z334,Z4060,Z334,Z334⟩,(R u32 (R u28 Z1412 28) 32),Z2359,(R Z3235 u64 64)⟩,⟨Z630,(R u37 (R u1 Z1677 1) 37),Z2465,Z3613⟩,⟨Z906,Z1958,(R u101 (R u85 Z2742 85) 101),Z3824⟩,⟨(R u21 Z1142 21),Z2179,(R u57 Z2922 57),Z3967⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3996,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u32 Z1202 32),Z2226,(R u57 Z2952 57)⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z4099,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,(R u32 Z1515 32),Z2386,Z3322⟩,⟨Z721,(R Z1762 u100 100),(R u57 (R u51 Z2490 51) 57),Z3666⟩,⟨(R Z988 u115 115),Z2009,Z2797,Z3875⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4024,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1282,(R u37 Z2291 37),Z3105⟩,⟨⟨Z530,Z4128,Z530,Z530⟩,(R u32 Z1558 32),Z2411,Z3427⟩,⟨(R u32 Z780 32),(R u36 Z1842 36),(R u51 Z2618 51),Z3735⟩,⟨(R u85 Z1062 85),Z2053,Z2852,Z3902⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4045,(R Z190 u100 100),(R Z190 u100 100)⟩,(R (R Z1389 u92 92) u123 123),Z2342,(R Z3184 u64 64)⟩,⟨⟨Z558,(R Z4156 u124 124),Z558,Z558⟩,(R Z1600 u96 96),Z2432,Z3524⟩,⟨(R u76 Z821 76),(R u37 Z1911 37),(R u36 Z2663 36),Z3780⟩,⟨(R u85 Z1106 85),(R u121 Z2102 121),Z2906,Z3951⟩⟩,⟨⟨⟨(R Z349 u69 69),Z4064,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1478 85),Z2366,Z3257⟩,⟨Z648,(R u101 (R u65 Z1703 65) 101),Z2470,Z3617⟩,⟨Z923,(R u37 Z1969 37),Z2764,Z3829⟩,⟨(R u85 Z1159 85),Z2192,(R u57 Z2926 57),Z3972⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
