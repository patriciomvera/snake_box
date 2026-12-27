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
private def s2753261 : Store4 := (node (node (node (node (node (node (lf 286727) (lf 117659958689846) (lf 286727) (lf 286727)) (lf 7449468943) (lf 6510288983) (lf 14093884496544902529118)) (node (lf 87420906365063) (lf 12685107355) (lf 123710025195735) (lf 3522875)) (node (lf 50029859676187) (lf 1859779) (lf 131957033566376) (lf 3506545)) (node (lf 125905692565637) (lf 7449862223) (lf 958563) (lf 117658348077086))) (node (node (node (lf 2483134469) (lf 1925187) (lf 2483134469) (lf 2483134469)) (lf 7583703057) (lf 6107586587) (lf 17249050865)) (node (lf 1728659) (lf 103916399665309) (lf 12986944728738600517712) (lf 3195211)) (node (lf 122608365592719) (lf 647239) (lf 68726792429613) (lf 3383707)) (node (lf 2751782949) (lf 62128917192781) (lf 1859763) (lf 1335363))) (node (node (node (lf 4765048839) (lf 139652204838996) (lf 4765048839) (lf 4765048839)) (lf 12282405043) (lf 68725987057693) (lf 3383707)) (node (lf 954862087519223940) (lf 8523341871) (lf 1876069) (lf 3490135)) (node (lf 6509830161) (lf 12101532535097922191368) (lf 7584211023) (lf 117657408552976)) (node (lf 385069) (lf 5839151123) (lf 17181769944) (lf 16912449571))) (node (node (node (lf 92918464454791) (lf 131956697071716) (lf 92918464454791) (lf 92918464454791)) (lf 30239992635415) (lf 53332690001999) (lf 3244331)) (node (lf 14429905047) (lf 516157) (lf 13208400238713250562086) (lf 3539301)) (node (lf 1466531) (lf 7315529805) (lf 13577312605488510795824) (lf 117658213859356)) (node (lf 7315267629) (lf 103367511432038939215151174) (lf 2072701) (lf 139649252048936)))) (node (node (node (node (lf 1335429) (lf 15772074038) (lf 1335429) (lf 1335429)) (lf 11745419407) (lf 14564384981) (lf 14093884494345342271550)) (node (lf 113810124955783) (lf 1548349) (lf 123710025162911) (lf 3473729)) (node (lf 1286173) (lf 6778691653) (lf 1007723) (lf 3252619)) (node (lf 1368103) (lf 14966989007) (lf 974899) (lf 15771877406))) (node (node (node (lf 11074084997) (lf 16107724912) (lf 11074084997) (lf 11074084997)) (lf 132503030849681) (lf 1810525) (lf 3195139)) (node (lf 1745043) (lf 139100905971885) (lf 12986944727638820388896) (lf 3359055)) (node (lf 8191210140627843072142) (lf 5839118407) (lf 139104396091621) (lf 3506559)) (node (lf 89464347790445215167578120) (lf 7583965201) (lf 8389566549) (lf 14362001443))) (node (node (node (lf 11208351879) (lf 15772336214) (lf 11208351879) (lf 11208351879)) (lf 6863008549520194945170) (lf 139103053766869) (lf 3326235)) (node (lf 47830836371463) (lf 69823216672815) (lf 107598678076771388835266596) (lf 3375457)) (node (lf 15100813471) (lf 1695949) (lf 8523735119) (lf 131951059927056)) (node (lf 1417379) (lf 8043744303020015894674) (lf 17181769944) (lf 98967321215016))) (node (node (node (lf 11342585993) (lf 16108052592) (lf 11342585993) (lf 11342585993)) (lf 105015642742935) (lf 53332689936415) (lf 3375413)) (node (lf 118209782210711) (lf 516129) (lf 860261) (lf 3457383)) (node (lf 55528894341157) (lf 14027432133) (lf 141303419363565) (lf 15771861020)) (node (lf 12685025453) (lf 103367511432038939215052822) (lf 14020088513050138345532) (lf 116560312827956)))) (node (node (node (node (lf 1597575) (lf 14227767363) (lf 1597575) (lf 1597575)) (lf 1450033) (lf 15101272277) (lf 1153061709118554302)) (node (lf 7674566190327676371080) (lf 4094074925) (lf 140202699579599) (lf 3227973)) (node (lf 1302559) (lf 97926681115943859833552900) (lf 2056427) (lf 3375485)) (node (lf 100617059377319) (lf 16040845519) (lf 811091) (lf 11274616867))) (node (node (node (lf 1613957) (lf 17047249022) (lf 1613957) (lf 1613957)) (lf 132503030800529) (lf 68725718605909) (lf 3326211)) (node (lf 1482909) (lf 1135011022429847708) (lf 141302345474209) (lf 3424597)) (node (lf 2214846493) (lf 113263053914246) (lf 139104127590605) (lf 9663963152)) (node (lf 128104447402121) (lf 132505178579089) (lf 7852433461) (lf 15301640227))) (node (node (node (lf 13356032135) (lf 125359358771296) (lf 13356032135) (lf 13356032135)) (lf 11363716799950764785700) (lf 139103053717661) (lf 3227941)) (node (lf 10671546515) (lf 140200551866527) (lf 1062977070778040516) (lf 3490145)) (node (lf 1008894837821505680) (lf 1695939) (lf 1080995317913600174) (lf 10469269532)) (node (lf 1532079) (lf 12544308438262711230546) (lf 8389615675) (lf 116559507521576))) (node (node (node (lf 24740957921293) (lf 17047576702) (lf 24740957921293) (lf 24740957921293)) (lf 104465886920854) (lf 69825364451359) (lf 3506485)) (node (lf 1777815) (lf 1597507) (lf 860201) (lf 3309933)) (node (lf 88255274378863047984037892) (lf 13758931085) (lf 141303419314353) (lf 10603487262)) (node (lf 15906349229) (lf 999917878962176198) (lf 141304224653501) (lf 12080472116)))) (node (node (node (node (lf 1089541) (lf 15033172035) (lf 1089541) (lf 1089541)) (lf 7583703085) (lf 6376104027) (lf 17249067261)) (node (lf 1812127763) (lf 8389107741) (lf 9371954918371161194702) (lf 3457353)) (node (lf 86441664369572614550798350) (lf 1026932878448541828) (lf 62129722662957) (lf 3473789)) (node (lf 819750800968704162) (lf 7583965263) (lf 2056419) (lf 12214255651))) (node (node (node (lf 2617319431) (lf 14227955796) (lf 2617319431) (lf 2617319431)) (lf 1466419) (lf 68725987057749) (lf 3449251)) (node (lf 1745077) (lf 4228309039) (lf 9445746396616225063072) (lf 3359063)) (node (lf 6509830175) (lf 5973352517) (lf 9298240007368015970476) (lf 100065222246416)) (node (lf 8560081976655523119240) (lf 5839167571) (lf 974935) (lf 1335403))) (node (node (node (lf 1140924421) (lf 138553498501216) (lf 1140924421) (lf 1140924421)) (lf 1499191) (lf 1826911) (lf 3309863)) (node (lf 12282224791) (lf 140200551768223) (lf 1062977070777794724) (lf 3391845)) (node (lf 417827) (lf 1925339) (lf 62129856716849) (lf 100066027552796)) (node (lf 1053944579064430754) (lf 990910679573217476) (lf 16980598971) (lf 11275165736))) (node (node (lf 112710479126669) (lf 171527438237736) (lf 69825364353055) (lf 3522871)) (node (lf 1777801) (lf 811075) (lf 16175145189) (lf 3408241)) (node (lf 99517145063557) (lf 7449747535) (lf 9445818464107209818288) (lf 100066161770526)) (node (lf 7449485359) (lf 999917328870719638) (lf 1153060609606779068) (lf 139650057355316))))) (node (node (node (node (node (lf 286739) (lf 123157516910646) (lf 286739) (lf 286739)) (lf 11879702695) (lf 6510288981) (lf 14093884496544902529086)) (node (lf 113809185431687) (lf 12819325083) (lf 140202833862875) (lf 3350935)) (node (lf 10404368998033204142098) (lf 1613893) (lf 893035) (lf 3539313)) (node (lf 6641602578041397330052) (lf 7449731087) (lf 958547) (lf 123155906297886))) (node (node (node (lf 4630618117) (lf 1597547) (lf 4630618117) (lf 4630618117)) (lf 91882494582086001678942224) (lf 14967087323) (lf 17249050849)) (node (lf 14161207443) (lf 139100906021045) (lf 12986944728738600517664) (lf 3244363)) (node (lf 7010483411371519295630) (lf 712775) (lf 110016382146554406048989228) (lf 3408255)) (node (lf 22542605918217) (lf 53331750395921) (lf 1728691) (lf 1597603))) (node (node (node (lf 10134560903) (lf 123159664394326) (lf 10134560903) (lf 10134560903)) (lf 12550840499) (lf 68725718556749) (lf 3178765)) (node (lf 1237015) (lf 8523341855) (lf 107598678076773038304280644) (lf 3539287)) (node (lf 10805829789) (lf 12101532535098593296392) (lf 7584210991) (lf 123154966773776)) (node (lf 483373) (lf 14430150867) (lf 2097384) (lf 16912769148))) (node (node (node (lf 11342520455) (lf 138553766936676) (lf 11342520455) (lf 11342520455)) (lf 93696104730988573316399126) (lf 69825498701911) (lf 3309867)) (node (lf 100615985488019) (lf 4228358193) (lf 13208400242012188098598) (lf 3359079)) (node (lf 1859747) (lf 7315497029) (lf 13577312605488242360368) (lf 123155772080156)) (node (lf 7315234853) (lf 103366625961301253300994070) (lf 14020088513050675347548) (lf 100067638165556)))) (node (node (node (node (lf 1597573) (lf 131953610063926) (lf 1597573) (lf 1597573)) (lf 16040452263) (lf 15101272279) (lf 141304358985951)) (node (lf 927837191354310790) (lf 4094124085) (lf 140202833862815) (lf 3506497)) (node (lf 10478164998020239958042) (lf 5704818693) (lf 1941739) (lf 3449251)) (node (lf 3691323431) (lf 16040730831) (lf 1007715) (lf 131951999451166))) (node (node (node (lf 1155205) (lf 16912449603) (lf 1155205) (lf 1155205)) (lf 97318390276241) (lf 53332555817045) (lf 3227907)) (node (lf 12147990675) (lf 139100905971869) (lf 123710025212121) (lf 3490127)) (node (lf 8191210140077751713934) (lf 5839052807) (lf 132507057823917) (lf 3539327)) (node (lf 97318121824421) (lf 62128917192721) (lf 8389566517) (lf 14362632278))) (node (node (node (lf 13355835527) (lf 131955757547606) (lf 13355835527) (lf 13355835527)) (lf 1482805) (lf 139103322218709) (lf 3440925)) (node (lf 47832447049751) (lf 69823216672799) (lf 107598678076773038304034852) (lf 3408225)) (node (lf 10805813393) (lf 1679555) (lf 8523735087) (lf 138548129792016)) (node (lf 1532077) (lf 1744981) (lf 2056315) (lf 100066832859176))) (node (node (node (lf 756683911430455428) (lf 16912449643) (lf 756683911430455428) (lf 756683911430455428)) (lf 104465887019174) (lf 69825498701855) (lf 3391797)) (node (lf 118209782145159) (lf 499761) (lf 7047258153) (lf 3506535)) (node (lf 55528357404677) (lf 15906513101) (lf 141303419347177) (lf 131951865233436)) (node (lf 15906250925) (lf 103367511432038389123694614) (lf 114852565098911132447113276) (lf 117659824472116)))) (node (node (node (node (lf 1335443) (lf 14228676692) (lf 1335443) (lf 1335443)) (lf 3288719377) (lf 15101272277) (lf 1153061709118423230)) (node (lf 7674638247921714299016) (lf 4094074909) (lf 122609976598687) (lf 3375433)) (node (lf 34636696870935) (lf 125908377247941) (lf 1941613) (lf 3391869)) (node (lf 96218610196615) (lf 16040714383) (lf 811059) (lf 11275624488))) (node (node (node (lf 13221798021) (lf 117661971955796) (lf 13221798021) (lf 13221798021)) (lf 797232803100295312) (lf 51133398294557) (lf 3350935)) (node (lf 1745053) (lf 1564735) (lf 9445746397716005191888) (lf 3473749)) (node (lf 53328528793629) (lf 5436399685) (lf 139104127590573) (lf 10939924496)) (node (lf 128104984289417) (lf 132506252353681) (lf 1040503) (lf 15302156388))) (node (node (node (lf 7305658333200028598407) (lf 15033262176) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 12685058227) (lf 139103053652125) (lf 3326245)) (node (lf 12282159251) (lf 105015642808479) (lf 1062977070778040484) (lf 3514795)) (node (lf 1335331) (lf 1794255) (lf 1144045712696787118) (lf 10940022812)) (node (lf 1925295) (lf 12544308436063486623812) (lf 8523833435) (lf 117659019165736))) (node (node (node (lf 9887797121270329483268) (lf 138554572243056) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 450613) (lf 69825364418639) (lf 3522869)) (node (lf 14563860617) (lf 565315) (lf 7584161893) (lf 3342701)) (node (lf 99517413531813) (lf 15906611405) (lf 9445818464107210014928) (lf 10940039198)) (node (lf 1433647) (lf 999917878962176150) (lf 141304224522429) (lf 15772057652)))) (node (node (node (node (lf 872488965) (lf 15033983072) (lf 872488965) (lf 872488965)) (lf 3288670225) (lf 6376087635) (lf 141304359002353)) (node (lf 1237139) (lf 68723570810925) (lf 8265145767599913156766) (lf 3490121)) (node (lf 86441664369572614550765582) (lf 1026937276495052932) (lf 68727060930637) (lf 3506557)) (node (lf 783718705347707014) (lf 62128917192783) (lf 2056403) (lf 12215148598))) (node (node (node (lf 4764803079) (lf 15772319828) (lf 4764803079) (lf 4764803079)) (lf 3691421747) (lf 53332555767837) (lf 3482023)) (node (lf 12147990661) (lf 4228309023) (lf 1859683) (lf 3408215)) (node (lf 2214830097) (lf 7047094341) (lf 9298226494919463764140) (lf 9664225296)) (node (lf 1044928033423917192) (lf 6107603027) (lf 974903) (lf 1925283))) (node (node (node (lf 2751537157) (lf 139653010145376) (lf 2751537157) (lf 2751537157)) (lf 3691405335) (lf 53332690034775) (lf 3326247)) (node (lf 14429708439) (lf 860289795624386718) (lf 13208400242012188328006) (lf 3424613)) (node (lf 811043) (lf 1053962173398220994) (lf 62129722499121) (lf 10469531676)) (node (lf 1417261) (lf 1761367) (lf 17114816731) (lf 15771959336))) (node (node (lf 918828892453707908) (lf 4228341787) (lf 105784551419033653416149022) (lf 3227961)) (node (lf 118757994446984) (lf 1614019) (lf 132506789388457) (lf 3441009)) (node (lf 125906229469349) (lf 5436465167) (lf 9445818464106941382832) (lf 10603749406)) (node (lf 4228243495) (lf 1777753) (lf 1139548160517701820) (lf 12214362166))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 125356540198966) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 12819243183) (lf 123709622509781) (lf 14093884496544902398014)) (node (lf 96217938927759) (lf 16845889723) (lf 123710025162959) (lf 3375425)) (node (lf 102815008792731) (lf 5704884293) (lf 909419) (lf 3359091)) (node (lf 8412490009117514285188) (lf 100949364644900102929432590) (lf 1007735) (lf 125354929586206))) (node (node (node (lf 9592613182895642705925) (lf 1925315) (lf 9592613182895642705925) (lf 9592613182895642705925)) (lf 97318524493969) (lf 14967070931) (lf 17248952545)) (node (lf 1286291) (lf 139100906021021) (lf 12986944728738600452128) (lf 3293515)) (node (lf 8191075032088930599054) (lf 5839052807) (lf 110016824881924623630434348) (lf 3441023)) (node (lf 2751782921) (lf 7584096337) (lf 137454121795762) (lf 14227767331))) (node (node (node (lf 11208302727) (lf 125358687682646) (lf 11208302727) (lf 11208302727)) (lf 12550856883) (lf 68725718556701) (lf 3211543)) (node (lf 47830836371475) (lf 69823216705591) (lf 107598678076773038304280612) (lf 3211615)) (node (lf 88521357631633) (lf 12101532535098593280008) (lf 69826572574799) (lf 125353990062096)) (node (lf 10994736881380318609442) (lf 14698602707) (lf 2097368) (lf 17046683683))) (node (node (node (lf 9731907717) (lf 139653278580836) (lf 9731907717) (lf 9731907717)) (lf 105015642841255) (lf 53332690001951) (lf 3326251)) (node (lf 118209782145171) (lf 4228358177) (lf 1908841) (lf 3408231)) (node (lf 1351717) (lf 7315628109) (lf 13577312604388730732592) (lf 125354795368476)) (node (lf 7315234829) (lf 103367511432038939215151126) (lf 14020088513050675347516) (lf 12080144436)))) (node (node (node (node (lf 1204359) (lf 138550679928886) (lf 1204359) (lf 1204359)) (lf 16040583343) (lf 15101272279) (lf 141304358756543)) (node (lf 26939175854089) (lf 4094124061) (lf 140202699612375) (lf 3522881)) (node (lf 10478164998020239958028) (lf 6778560517) (lf 1958123) (lf 3187075)) (node (lf 3691372583) (lf 14966972615) (lf 1007699) (lf 138549069316126))) (node (node (node (lf 11074117765) (lf 16913031292) (lf 11074117765) (lf 11074117765)) (lf 132503030833321) (lf 68725987057755) (lf 3252619)) (node (lf 14295670931) (lf 139100905906333) (lf 141302345490653) (lf 3375445)) (node (lf 1318945) (lf 118211393151111) (lf 139104396091597) (lf 85771570872336)) (node (lf 128104447402149) (lf 132506252353743) (lf 7852564565) (lf 15033172003))) (node (node (node (lf 11208417415) (lf 138552827412566) (lf 11208417415) (lf 11208417415)) (lf 33538661834789) (lf 123709890928797) (lf 3522845)) (node (lf 47832446984199) (lf 105015911309471) (lf 128108474425509) (lf 3440993)) (node (lf 15100813469) (lf 1794253) (lf 110621361578709332567638062) (lf 139647641436176)) (node (lf 1925293) (lf 102762974726248130400632900) (lf 8523849851) (lf 11274838056))) (node (node (node (lf 1155085) (lf 16913358972) (lf 1155085) (lf 1155085)) (lf 104465887019158) (lf 69825364451415) (lf 3424565)) (node (lf 1319063) (lf 401441) (lf 925801) (lf 3539303)) (node (lf 55528894275589) (lf 14027432077) (lf 141303419347121) (lf 138548935098396)) (node (lf 11611185293) (lf 118211661586583) (lf 14020088509751603462204) (lf 123157382692916)))) (node (node (node (node (lf 1597587) (lf 14362001475) (lf 1597587) (lf 1597587)) (lf 7583703087) (lf 1777877) (lf 1153061708313116862)) (node (lf 7674638256168252850312) (lf 8389107765) (lf 140202699579551) (lf 3408201)) (node (lf 52228882915351) (lf 125908377182341) (lf 68727060930661) (lf 3416479)) (node (lf 100616656707719) (lf 1712209) (lf 679987) (lf 12080021539))) (node (node (node (lf 1105927) (lf 123159530176596) (lf 1105927) (lf 1105927)) (lf 1080961229026328744) (lf 68725718605853) (lf 3391749)) (node (lf 1482885) (lf 4228341815) (lf 9445746397716005191840) (lf 3490133)) (node (lf 2214846481) (lf 5973270597) (lf 139104127393965) (lf 92368640737296)) (node (lf 792726454291169416) (lf 1080987069898670284) (lf 8523800663) (lf 876579))) (node (node (node (lf 1122313) (lf 15772418144) (lf 1122313) (lf 1122313)) (lf 12685058213) (lf 8265136760400524181660) (lf 3211559)) (node (lf 14429642899) (lf 140200551833775) (lf 1044961022799544484) (lf 3539297)) (node (lf 303139) (lf 1925327) (lf 1974385) (lf 92369446043676)) (node (lf 1532067) (lf 12544308438262509879364) (lf 8523833403) (lf 123156577386536))) (node (node (node (lf 86321394720901) (lf 139654083887216) (lf 86321394720901) (lf 86321394720901)) (lf 450601) (lf 52232641437727) (lf 3473719)) (node (lf 1319049) (lf 581699) (lf 7047258153) (lf 3211631)) (node (lf 95119098552453) (lf 5436465223) (lf 9445818464107210014896) (lf 92369580261406)) (node (lf 3288719399) (lf 972895731106496662) (lf 1153060609606910172) (lf 131953475846196)))) (node (node (node (node (lf 2483101701) (lf 15301640259) (lf 2483101701) (lf 2483101701)) (lf 7583703081) (lf 8255168603) (lf 17249067249)) (node (lf 1269907) (lf 68723570810909) (lf 9371954918371161129118) (lf 3539273)) (node (lf 122608365609119) (lf 1630279) (lf 68727060930605) (lf 3539325)) (node (lf 819750800901554310) (lf 6510223437) (lf 2056371) (lf 548899))) (node (node (node (lf 2617434119) (lf 131955623329876) (lf 2617434119) (lf 2617434119)) (lf 3959857203) (lf 68725987057741) (lf 3514795)) (node (lf 14295670941) (lf 8523341879) (lf 827491) (lf 3424599)) (node (lf 53328528777233) (lf 12101532535098593296452) (lf 1957999) (lf 13087408144)) (node (lf 1044931881915957384) (lf 5704933395) (lf 7986667575) (lf 16107044899))) (node (node (node (lf 2751602697) (lf 15301697636) (lf 2751602697) (lf 2751602697)) (lf 4228309015) (lf 69825498701915) (lf 3375401)) (node (lf 12282159239) (lf 1144019321196298414) (lf 13208400242012188327974) (lf 3457381)) (node (lf 1351843) (lf 1679437) (lf 13577312605488510992464) (lf 13087506460)) (node (lf 3288703013) (lf 52232775721043) (lf 17114816699) (lf 131952670539816))) (node (node (lf 25840603766799) (lf 94905178124558541550665754) (lf 105785658228184424664121374) (lf 3309881)) (node (lf 17044376608787) (lf 1630403) (lf 15638241449) (lf 3457393)) (node (lf 125905424130181) (lf 7449731143) (lf 974965) (lf 13087522846)) (node (lf 7449468967) (lf 53332287348821) (lf 1153060608667254972) (lf 13087719478))))) (node (node (node (node (node (lf 1106053) (lf 12214689846) (lf 1106053) (lf 1106053)) (lf 12819226791) (lf 14564384981) (lf 14093884496544365527102)) (node (lf 113810124972175) (lf 9224227824150620029082) (lf 140202833862871) (lf 3408193)) (node (lf 981886983818403986) (lf 6778626117) (lf 876643) (lf 3391859)) (node (lf 8412526040113556504708) (lf 14027448519) (lf 974931) (lf 10604077086))) (node (node (node (lf 1122437) (lf 16107044931) (lf 1122437) (lf 1122437)) (lf 132503030849705) (lf 14967070875) (lf 1157564759124345056)) (node (lf 1482899) (lf 103915996946589) (lf 12986944728738332016672) (lf 3342667)) (node (lf 8191210140627843104918) (lf 581639) (lf 110016824868412175078228012) (lf 3473791)) (node (lf 3288670245) (lf 6510223377) (lf 8389566565) (lf 14228414548))) (node (node (node (lf 13355786375) (lf 14362173526) (lf 13355786375) (lf 13355786375)) (lf 12282388627) (lf 68725718491165) (lf 3326231)) (node (lf 47832446984211) (lf 69823216705567) (lf 107598678058756990325784612) (lf 3318163)) (node (lf 10805829777) (lf 12175328519692063703106) (lf 69826572574767) (lf 15771762704)) (node (lf 1433773) (lf 14430134419) (lf 1900760) (lf 17046986878))) (node (node (node (lf 11342520453) (lf 16107044971) (lf 11342520453) (lf 11342520453)) (lf 100617327796375) (lf 69825498701903) (lf 3211569)) (node (lf 100615985488007) (lf 516145) (lf 7584161893) (lf 3424615)) (node (lf 55528894308389) (lf 7315496973) (lf 132507192107241) (lf 10469859356)) (node (lf 11879686309) (lf 103367511405016791359471638) (lf 14020088513050675216444) (lf 13087703092)))) (node (node (node (node (lf 1335431) (lf 139650191573046) (lf 1335431) (lf 1335431)) (lf 16040452239) (lf 1777879) (lf 1153061709118554334)) (node (lf 6493974569610265067656) (lf 8389107771) (lf 122610245099679) (lf 3547567)) (node (lf 10537361549) (lf 55531042086981) (lf 1925347) (lf 3219847)) (node (lf 88858040197222780681601030) (lf 16040714439) (lf 1007667) (lf 139648580960286))) (node (node (node (lf 1351813) (lf 17046683715) (lf 1351813) (lf 1351813)) (lf 132503030833297) (lf 53332555816989) (lf 3293443)) (node (lf 1286277) (lf 851282596235411612) (lf 141302345490593) (lf 3391829)) (node (lf 18144022470673) (lf 117661570228418) (lf 139104396091565) (lf 86871082516496)) (node (lf 128104984289447) (lf 132506252353741) (lf 7852564533) (lf 15033720928))) (node (node (node (lf 13355901063) (lf 139652339056726) (lf 13355901063) (lf 13355901063)) (lf 4094074917) (lf 139103053717709) (lf 3522847)) (node (lf 10256777031044682629126) (lf 140200551866551) (lf 130307766132901) (lf 3473761)) (node (lf 15100813457) (lf 1925325) (lf 140203907735759) (lf 86871887822876)) (node (lf 1433763) (lf 12544200349672429731908) (lf 8389615707) (lf 13087604776))) (node (node (node (lf 15944059559941) (lf 17046683755) (lf 15944059559941) (lf 15944059559941)) (lf 100617260679318) (lf 52232909938719) (lf 3473717)) (node (lf 1237129) (lf 1441185969645944864) (lf 7584161833) (lf 3178861)) (node (lf 88253503491431971867082756) (lf 15906480325) (lf 141303419314385) (lf 139648446742556)) (node (lf 15906218149) (lf 122609976533143) (lf 141304224768189) (lf 125356405981236)))) (node (node (node (node (lf 873787397950718084) (lf 14362894422) (lf 873787397950718084) (lf 873787397950718084)) (lf 3288702993) (lf 1843417) (lf 1148555359906676926)) (node (lf 7674638256168252833928) (lf 8389107757) (lf 140202699514015) (lf 3424585)) (node (lf 86441664369572614550798358) (lf 954875284410613892) (lf 62129722662989) (lf 3441021)) (node (lf 100617059360903) (lf 6510223439) (lf 111830139851395718072385586) (lf 12080930868))) (node (node (node (lf 1543577607) (lf 125358553464916) (lf 1543577607) (lf 1543577607)) (lf 1080961229026328720) (lf 53332555767885) (lf 3416479)) (node (lf 1745029) (lf 8523341883) (lf 9445746397715736690848) (lf 3539285)) (node (lf 53328528793617) (lf 5973352519) (lf 8855504637150434525356) (lf 98965710602256)) (node (lf 1044931881915957412) (lf 1728595) (lf 8523800631) (lf 1925155))) (node (node (node (lf 2751537159) (lf 131956428636256) (lf 2751537159) (lf 2751537159)) (lf 103366241173668) (lf 9298167940976811278492) (lf 3227943)) (node (lf 10671546503) (lf 140200551833759) (lf 1062975421309026468) (lf 3375461)) (node (lf 319523) (lf 1794243) (lf 62129856946257) (lf 98966515908636)) (node (lf 1925307) (lf 12544308438262711230532) (lf 17114833147) (lf 125355600674856))) (node (node (node (lf 95118293082253) (lf 139654889193596) (lf 95118293082253) (lf 95118293082253)) (lf 434217) (lf 69825364418591) (lf 3506487)) (node (lf 1777825) (lf 680003) (lf 7584161833) (lf 3375473)) (node (lf 125905692598437) (lf 6376005711) (lf 8892402629997261095088) (lf 98966650126366)) (node (lf 4228259887) (lf 999917878962077846) (lf 1153060609606910140) (lf 138550545711156)))) (node (node (node (node (lf 4630585349) (lf 15302418532) (lf 4630585349) (lf 4630585349)) (lf 62125695639569) (lf 6376087579) (lf 17249067233)) (node (lf 1466515) (lf 68723570745373) (lf 1843297) (lf 3162443)) (node (lf 122608365592727) (lf 5839118407) (lf 68726792429645) (lf 3359103)) (node (lf 1384489) (lf 7583965261) (lf 1859795) (lf 1597475))) (node (node (node (lf 4764917767) (lf 138552693194836) (lf 4764917767) (lf 4764917767)) (lf 3959873587) (lf 53332555702301) (lf 3547567)) (node (lf 14295670917) (lf 4228243487) (lf 1053967672365564066) (lf 3473751)) (node (lf 6509830173) (lf 12101532530699875680264) (lf 8523751535) (lf 116557896908816)) (node (lf 1044931881915941000) (lf 6107619411) (lf 17248887001) (lf 16107462768))) (node (node (node (lf 9731907719) (lf 15772450916) (lf 9731907719) (lf 9731907719)) (lf 3691307031) (lf 53332690034719) (lf 3195179)) (node (lf 14429642887) (lf 1144019321196232862) (lf 13208364209916231598118) (lf 3506533)) (node (lf 1368227) (lf 6241787981) (lf 13577312605488510992432) (lf 116558702215196)) (node (lf 3288702989) (lf 52232641470487) (lf 9372081034554964132026) (lf 138549740404776))) (node (node (lf 43432789811215) (lf 12819341499) (lf 105785658223678075989245982) (lf 3391803)) (node (lf 32437673631771) (lf 1728707) (lf 16175145129) (lf 3482023)) (node (lf 125906229502117) (lf 5302181903) (lf 1007733) (lf 116558836432926)) (node (lf 7449600047) (lf 5973401685) (lf 2089087) (lf 116560447045686))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21e6191840107c1 0x21ee194846107c1 0x21f602f8065002d 0x181243fc24104d9) (w 0x16dc16588818b9a 0x22161dc83e49107 0x60e05780b10305 0x221e2f1858d0799)) (q (w 0x18e431d87170d66 0x13cc26586db0dba 0x1812265c5150612 0x1b6231dc5870b1a) (w 0x222e37c88898e2a 0xf8e1f4858707c5 0x1ae21f4c49107e1 0x223e349888d8e42))) (q (q (w 0x1b2c448c7150e25 0x225625185e31127 0x24a44bc53f0c05 0x20e1ad807b0106) (w 0x17d244cc59b0c1d 0xffc1e8489b8bae 0x36c1f9489d8772 0x29c05a8016913f)) (q (w 0x228e390871e9143 0x179c30288a58e22 0x229e2e685b508ee 0x22a606880d7002d) (w 0x178c455c8910df1 0x186444d48ad8aba 0x22be3fb87f91137 0x136a458c14901f5)))) (q (q (q (w 0x1c8435648b3897a 0x1c5434348b58d72 0x22e638786a0916f 0x1b2245dc5d70bf1) (w 0x22fe38f88bd8e42 0x22d41e948c1894e 0x190438285969187 0xf0c24a83f28e0b)) (q (w 0x1fac3bb87e90ff2 0x1ba437f86be918b 0x232616b8270918f 0x131a465c61d0b89) (w 0xb5c13648cd8b22 0x234638a86ae919f 0x22f435c48d38d96 0x1b4246ac3e1117b))) (q (q (w 0x129c34586d18da6 0x22dc33548d785de 0x236e36884a491b3 0x1c2c35848dd8e52) (w 0xf842c6860091bf 0x238e2eb85f691c3 0x5cc0bd885f03b1 0xaf430248e582ba)) (q (w 0x23a6390868491cf 0x1d7a475c7210e21 0x1dda476c7570172 0x492477c1430162) (w 0x2e43e448f18286 0x1c8437b48f38fa2 0x158c47bc6e311eb 0x1f8c05c87fe91f3))))) (q (q (q (q (w 0x20fc05c87f691f7 0x1fe405c884091fb 0x2406445856491ff 0x240e3fa80b91079) (w 0x1a92482c6c9094d 0x7141a386630d8e 0xdfc1c188e0920f 0xf3c2c183d686ff)) (q (w 0x71431986648707 0x19960ca8270879f 0x17e2470c6cb0951 0x125444f49098556) (w 0x2c405987e8913f 0x18cc32348ed91da 0x242e0f381d88c8f 0x1aca335c7150cd5))) (q (q (w 0x243e36e890d8dfe 0x12a2488c4c707a6 0x644138491391a6 0xb3e16781d8922b) (w 0xf5a474c8e90e3d 0x1b4c35a43d79226 0x246630c85c2922f 0x246e0a681430f05)) (q (w 0x24760ae815f0375 0x1b8a48fc48907ed 0x248e36b89218e42 0x9ba492c5d30c09) (w 0x198c0e249278b46 0x23d647a871e8cc7 0x23a444b49298c06 0x5a495c2ef0b66)))) (q (q (q (w 0x3543b9c7730efa 0x1e02496c0db01be 0x24b43d588171152 0x1e9c454877e925b) (w 0x9bc3cd492f9026 0x5a498c15f02c2 0x203c499c0dd01a6 0x1c2c38b49359062)) (q (w 0x24e622085e6926f 0x1fa249dc403107d 0x134c41b493d8806 0x250620187fe927f) (w 0x1c4a4a1c4030fa1 0x9cc3ff48b7916e 0x251e30e8840928b 0x14e24a4c2770fa1))) (q (q (w 0xfec2e3494b86de 0x109e2138498929b 0x12662f3863f0e39 0x1c944a7c70b0d79) (w 0x1a5a4a9c3e112a3 0x255e36689558e16 0x256e25389598686 0x18aa4aec5d70c1d)) (q (w 0x7bc29c495f8e12 0x6fa4b0c4d109aa 0x14e40f5896383de 0x25962ef85a48a73) (w 0x259e15182a903b1 0xd1c002895f0d45 0x25a636884a692bf 0x179a4b5c59d0c2d)))))) (q (q (q (q (q (w 0x179a4b6c6370e26 0x25c6254896f9126 0xf824b9c7090d45 0x25de2da897588c6) (w 0x25e635787150d29 0x14c4269497b867a 0xa9415681d88a63 0x59e0b384c6854b)) (q (w 0x129c4bec8bf0c09 0xb724bfc2c308d6 0x260609481250506 0x1a7a318c6330c61) (w 0x18ce1a386430e1a 0x13540f5856d1295 0x15b60bd84d3037e 0xf34321c5910985))) (q (q (w 0x1b6631b86af0db2 0x19dc4a5c6d30d81 0x260e12281d88cef 0x128c2f382e51101) (w 0x18e436487110e4a 0xf8435c86bd0c82 0x16a42e683b90b6a 0x10ec1e842e58872)) (q (w 0x224c25446418b62 0x235646a84a2930b 0x202a4c3c5bd07c1 0x261a4c4c8050a2a) (w 0xe9425449878772 0x25be4b784a29317 0x7624c6c8bd0945 0x14742f245dd8bba)))) (q (q (q (w 0x2646369869a931f 0xf324c9c3ab094d 0x237c38b49958612 0xc0c2f18383132f) (w 0x16a426984d50a26 0x179c2c683d09333 0x18f438b86b51337 0x18e633686710c72)) (q (w 0x18ae316862b0009 0x25d2316c5a90c71 0xee42da83d1116a 0x18f61ca85728c73) (w 0x15d42bd836b0a75 0x14ee082812686d7 0x1fba172c46305c9 0xc24402466d8612))) (q (q (w 0x25d612082568d6b 0x16924cec3a70e6d 0x9043f9499f850a 0x19e631f86789343) (w 0xd0a4d1c2b30c05 0x19ca4d2c3a509ee 0x1a5419e463f8c7e 0x269e0bf89748ce7)) (q (w 0xcf24d4c9570951 0x19840e249ab874a 0x26b64cb83d08cc3 0x21824d7c58b0985) (w 0x1a8c1a349b189ea 0xa9c15081d88d47 0x26ce45b85ec8543 0xf344dac58d0bcd))))) (q (q (q (q (w 0x26de31b86af0e26 0x1b3c37ec6ff0df9 0x26ee25485651373 0x26f625489570679) (w 0x26fe1d2830909e6 0x270618484f30679 0x270e431861910c9 0x271630c861d10e5)) (q (w 0x271443b862110e9 0x272621d83d6938f 0xf5a4e5c8890d29 0x18842e149cd8b5a) (w 0x274637f8698939f 0xe0a4e9c97907a5 0xc0c31bc6370d5e 0x275e29984d293ab))) (q (q (w 0xf324ecc58f0c09 0x14442ee49db886e 0x118c4c689768bbb 0x27762eb8610931b) (w 0x1d624efc3b912ed 0x1b2425149e18876 0x279620385c693c7 0x179224cc4990d19)) (q (w 0x27a62d589e7852a 0xfca4f5c2d70c2d 0x22f425349ed88b2 0x1f824f8c3e313df) (w 0x1dd24f9c7d308c6 0x1a4a4fac77904ea 0xe944f749f78e42 0x203c13a87e093df)))) (q (q (q (w 0x1f4c13a880093f3 0x27f613b87de93f7 0x1db24ffc2770fa5 0x103c2e34a018876) (w 0x281603280909407 0x1f2a503c4150b8d 0x18842bd4a0984e6 0x282e139880e8af7)) (q (w 0x1902506c2731019 0x283e1dc843b1226 0x942508c14701f5 0xb0c3024a138c5a) (w 0xa74099896e942b 0x14542f141338b56 0x28661e183f2942f 0xf8250dc8bd0941))) (q (q (w 0x1b2c4c54a1d929e 0xd1c45c86c4943f 0x281223fc47f1173 0x884177407580ea) (w 0x2886139880a940b 0x16f4131867707cd 0x288e50387e88cef 0x285a512c2750fc5)) (q (w 0x28c1e44a278e36 0x180447a855e8147 0x118c2e688e69453 0x105c2e34a2b8b6a) (w 0x17b44cb83cc945b 0x144c2694a2f8612 0x28ce39086d69463 0x9b250ac4771429))))))) (q (q (q (q (q (q (w 0x265c2f34a3581b2 0x16ac14e8445113a 0x28e6104808a946f 0x1382494c9290abd) (w 0x28c2d241a18342 0x14441ac850f104a 0x28ee2c884da8147 0x171251ec4451139)) (q (w 0x21404a4a3f8816 0x290e29f86009483 0x241a522c44507a1 0x1c7a523c0ff0202) (w 0x23d42b14a499466 0x293638587249497 0xb7a527c4110b89 0xd12528c1c70396))) (q (q (w 0x24dc36d4a5392f2 0x25d252ac5e5126f 0x12041f84a57805e 0xf1c1fa4a59878a) (w 0x23341e94a5b81ca 0xf4252ec5ad0612 0x1baa52fc885116a 0x16b41e94a618da6)) (q (w 0x23ae47586e294c7 0x1114532c9ad0bcd 0x29a62d485cd14cf 0x29ae27188c707cd) (w 0x138434dca610d35 0x90c0c2825694c3 0x1c543724a6d8396 0x13c028826e94df)))) (q (q (q (w 0x15242a5890694e3 0x29d62c884e094e7 0x1bea53bc88f0681 0x81c0cd46fb8e16) (w 0x168c493826d14f3 0x29f602280fa94f7 0x9bc1368a7114f1 0x30253cc0e107ea)) (q (w 0x1c02280fb029a 0x9b4103819b001a 0x22d41f34a7f84de 0x16e419183ff113a) (w 0x11dc4414a818772 0x2a1649184c49507 0x1382543c88b0abd 0x1b042c986d30dd6))) (q (q (w 0x6960d284e08b27 0x136a360c0c31501 0x164c33b4a898b16 0x17aa2c9c5b907ce) (w 0x1b6a33bc3d5132e 0x243c26146db8e16 0x293652686e6921f 0x1ba2545c25509ad)) (q (w 0x29bc35746e98dfe 0x19b41ff83d294df 0x3844984a8d8772 0x291a53cca79151f) (w 0x14542f2407d80fa 0x2a4e1ff87ea9523 0x213443b84770f19 0x624061826e952b))))) (q (q (q (q (w 0x1af40d483e5152f 0x1c94390870b0cba 0x1bfc36e41a98e3e 0x1af601380fa8cbb) (w 0x53c07d80a710f9 0x1a5e37d86968dbb 0x1741d483450aca 0x41608282868df7)) (q (w 0x5a143c9511109 0xfcc1fb80a114e2 0xc041ab89648dff 0x103407d471f85fe) (w 0x2a6629f883c92cb 0x1ae254dc3231095 0x81448546b99466 0x11dc1438a829217))) (q (q (w 0x24ca143c5bd0196 0x1592519c0e1102e 0x95a541c5e31156 0x18c40024a9d8b42) (w 0x1a6448683cc8c63 0x21d410f874c8d33 0x2a7e0408094921b 0xb7a550c5b51429)) (q (w 0x4540854aa384fe 0x1c2c35d864b07c2 0x45635786b10e2a 0xb3a325c2c3114d) (w 0x74415842cf85aa 0x229e35683d28d63 0x1844552c20b04d5 0x9ba553c5d705aa)))) (q (q (q (w 0x2aa6120887f040e 0x14fc17788e90c11 0x158c34b834291d3 0x137234bc3a90a7e) (w 0x2aa45514aab897a 0x274c1a04aa390fe 0x11dc16188e8955b 0x2ac61598270955f)) (q (w 0x12bc07d4ab38312 0x228437f8045156b 0x1abc44e46ff816a 0xbbc34386af8e2a) (w 0x90437f826e956f 0x86c3a446ff81c2 0x1740d44ab9843a 0x1cb423b8aa107fe))) (q (q (w 0x16a43254abb8e9e 0x1df44168299088a 0x2e4450875d1026 0x37406c86230162) (w 0x1df441888a08efb 0x1df62e2861f01ba 0xffc02e81a90c11 0x21cc3a5883f0a7e)) (q (w 0x6a62da83db152a 0x2a5614c83ff14d1 0x173455c85b51576 0x20f414c8aae9577) (w 0x6a455d88ed0efe 0x59426685a5076e 0xb7c12b8185050a 0x22c40968aa314a2)))))) (q (q (q (q (q (w 0x1b740228ab901f6 0x171c272824b1142 0xacc554824104de 0x2e405a80b110fe) (w 0x1c7a0d4c5b5033e 0x209417f8301133e 0xa642228ab6899b 0x1dbc09d85a90e3f)) (q (w 0x1d34486887711fe 0x2c426686dd0352 0x92c3be887f0566 0x1894311861f0482) (w 0x2d451941a98b8a 0x4ec495477d8352 0x2ae43a082990b9a 0x1d84426884f1096))) (q (q (w 0x133405886ff0dba 0x6a43be887f0566 0x90430f86230c4a 0xa6432541a98b8a) (w 0xc8c34b44cd888a 0xa6432589f48d2f 0x1d6445485a9088a 0x67c05880b511f6)) (q (w 0x187c40787fd0496 0x6a43118275101a 0x126417746ff8b8a 0x5343ac8299088a) (w 0x228224cc5a9025a 0x1ff437f880101be 0x1a3237fc1a904ea 0x1df6177868d8d1e)))) (q (q (q (w 0xee454a48a98e56 0x92c05888fb0eb2 0xf0c24c87fe921b 0x12bc4fa83f30586) (w 0xbba24cc5cd0292 0x1c544fa86870586 0x179c1fb87130912 0x111402382990276)) (q (w 0x23ec45087590b52 0x200424c80fb0162 0x1bfc36e8739121a 0x203440585cd043a) (w 0x189413a87fd101e 0x17140d4861f0c46 0x15920d4c24b033e 0xb3c43f44998752))) (q (q (w 0xc8c25e84e08dbb 0x28544a883e48dff 0x1c4e2da85cd08ee 0x179a37fc5b90dfd) (w 0x105c0d448a18b9a 0x243619183408353 0x16d429f832314d5 0x9045538966933f)) (q (w 0x114024808e93eb 0x28605085a49467 0xc2437189f70681 0x13413546e38dfe) (w 0x138c526860893ef 0x29ae2da83230a7e 0x29ea373c70b0dcd 0x964547470b94e2))))) (q (q (q (q (w 0x2c431182b0952b 0x75420b82570b8a 0x6a40e4816102ba 0x2abe02280168353) (w 0x91c1fa8047002d 0x1af45574ab78b46 0x16c45224aaf81f6 0x297e1dc8a5e9577)) (q (w 0x9b41388247155d 0x2af619183e0955f 0x287255fc1eb09a5 0xbba50ec72508ee) (w 0x17124d9c5151366 0x22a450a4ac1882e 0x2b0e2da82c30b9a 0x1fdc3fc8ab90532))) (q (q (w 0x189413b87770eae 0x53c560861f0c46 0x6a40968149029a 0x193e347864e958b) (w 0xee4534c29914d1 0x3643898776958f 0x1a5c39b4ac98186 0x3ec052805510fa)) (q (w 0x13dc56387571592 0x1fe43fa821d07fe 0x105c0d487e70fee 0x1894311861f158a) (w 0x1a5e13b83b91582 0x24ce3f380b71265 0x1cdc44b813b1151 0x2a443e82b30532)))) (q (q (q (w 0x24cc07d8aaf11da 0x1fd42da85cd043a 0x1f9c3fb87e90ff2 0x187c56284170352) (w 0x1a5c56086250c46 0xf0c53f469784ee 0x38420b83f30b46 0x81c022819a90fb)) (q (w 0x1af45578ab704de 0x28fc43e84af01f6 0x67c3f387eb01c2 0x9dc34b84170352) (w 0x1a5e13b81a9144a 0x1e5a43ec31d07e9 0x6a60d4869704ee 0x1d6234bc5cd1429))) (q (q (w 0x1a42499c80d0532 0x233a348c34712e6 0x2856120897381b2 0x17740ec82d10c25) (w 0x2abe184886294ff 0xb601681ed0309 0xb251cc0491471 0x57c0cc402d82ba)) (q (w 0x9260b082488333 0x154a2efc5110bbd 0x14342a845538a1a 0xcbe17e832e8aa3) (w 0x12fa198c2fd0661 0xbfc1e444bf8602 0xc5e17d83168793 0xc6a18cc2fb0631)))))))) (q (q (q (q (q (q (q (w 0x57c0ce431b85f6 0x66e0af819a833b 0x61229bc50b0a6d 0x5740c3418582ba) (w 0x242e0ae890a830f 0x1492293c5030a4d 0x140c29145258a06 0x63e0ab818e8a47)) (q (w 0xc420c1c15d0305 0x5540b7431185e6 0x1536282854c82df 0x24d20b8c15502e1) (w 0xff44ef49358f8e 0x1d60a5807493bf 0x21e237fc4e90dfd 0x16cc44b48798b72))) (q (q (w 0x21ee2dc887a956f 0x2912473c5b711cd 0x16d434b4a458b52 0x18e61fe86388d2f) (w 0x29b229cc50b0a71 0xff45074a6d83aa 0x132e2d384ca941f 0x26fa1bfc47306fd)) (q (w 0xff417249bf8806 0x4ce220813285cb 0x26ca10fc21f0df5 0x16cc47446fb8b4e) (w 0x26ce2768a6a91d3 0x29ca4cfc4ed133d 0x96453c4a6b8a0a 0x20e008808294e7)))) (q (q (q (w 0x12317c62f0009 0x18d401240058c52 0x71632f81c4804b 0x9f2314c67f04f9) (w 0x1a7c1a3427d8d02 0x197e35083468c6b 0xd1a33fc6a5068d 0x1aa41c243478d4e)) (q (w 0xe1635583848d03 0x1a022cbc7070b2d 0x1c5401246818e42 0x18a638a8628804b) (w 0xe122cbc7150b2d 0x1a3c32643858da6 0x9f6347827c8c9b 0x1231ac70d0c69))) (q (q (w 0x1c3c0e240058e1e 0x197e387865e838b 0x195a328c7090ca1 0x1c2433d46578e12) (w 0x18be363862e8cf7 0x194a33fc6c70cfd 0x1a0c32446538d06 0x196e341865a8c93)) (q (w 0x5a341c825002d 0xbfc00b435186a2 0xbee17d801685ff 0x5a347c79f002d) (w 0xbc400b469f9046 0xbf617e801685e3 0x5a180c301002d 0xd5c00b434b8696))))) (q (q (q (q (w 0x1a863e7801686af 0x5a352c81f002d 0x20b400b46a79026 0x1aae41880168d53) (w 0x5a363c829002d 0x1ff400b46d3902e 0x1c2640d80168e0f 0x5a386c7e7002d)) (q (w 0x1d7400b470f8e7a 0x5600a835a802f 0xd6a38ac7a306b5 0x441ad400b8016) (w 0xd6e3dd87148023 0x12fa341c7bb0d05 0x54c34744bf82c6 0x1a7e3dc869e8d1f))) (q (q (w 0xc02178c7a105e1 0x1e4c350430182c6 0x1a963d986a48d43 0x1aa2353c7a70d4d) (w 0x1f1c35546a98f86 0x1b1e3df86c68d57 0x1c1a369c7ab0da5 0x1ebc38447078f36)) (q (w 0x1c363cb870c8e13 0x5a387c7330e1d 0x16d41bf40178ea6 0x1c5609c897e86ff) (w 0x15b210fc4f7043d 0x1c041456d89fa 0xa4c14a876c8107 0x37406982fa8e43)))) (q (q (q (w 0x1cf62d38a908e67 0xa7455d81151501 0x45622283230772 0x1d4e29b81f10bf1) (w 0x61a3aec205046d 0xb3c136479f83ce 0x2a405b86a08f47 0x88428a84988f9f)) (q (w 0x7841b189068933 0x1f9e26284c70a06 0x2574309820d05b5 0xc9431542db8bae) (w 0xc961f283e30782 0x11be23a846f0cfd 0x21923fec53f0fe9 0xa643ab48138612))) (q (q (w 0x65417f4817852a 0x1d4c2fa481b924e 0xffc2dc81148ea7 0x45c03e811a822b) (w 0x1a8203ec11b00fe 0x1c3208bc0dd01a6 0x95a40fc0dd01a6 0xbe5368243005e)) (q (w 0x2244262858b0bc5 0x257a411c5a71112 0xd12412c3bd0776 0x101c2e248299352) (w 0x20c62eb8612905b 0xd1a492c45d1249 0x40a1d0c39b0742 0x16742fd40998132)))))) (q (q (q (q (q (w 0x117e22f84a28207 0x257e29e84590c1d 0x25fe28185050abd 0x29b633f86f10a4d) (w 0x249453cc8bf0945 0xf32548c42b08ba 0x11742514ac58856 0x10ac22f4ac98856)) (q (w 0x228c31d83d088bf 0x128c36586c911a2 0x2b362ec85f89597 0x13821b8c37100f5) (w 0xdcc2fc4acf8316 0x12f429f84da86e7 0x20403b808e95a3 0x2b56163860495a7))) (q (q (w 0x1ec2045c3930115 0x2b5e0aa815b098a 0x20ac56cc5150985 0x2b6e17982f9103a) (w 0x20dc56ec5cd0e79 0x17442f34adf907e 0xbdc17983cc95c3 0x18d4377852495c7)) (q (w 0x18d60f085258a06 0x2b8230dc61b12b9 0xfc27046ef851e 0x12543c6403d807a) (w 0x12f4261403f90ee 0x2b961b2863495c3 0x2b9e28485050c01 0x1e32574c3650985)))) (q (q (q (w 0x144c2fa4aeb85ae 0x2bbe01982fa95db 0x1a92578c4bd0e09 0x2bce00580150022) (w 0x2bba57ac2b30c09 0x11641fb4aef82ba 0x2be62d183f295ef 0x130a57dc31d15ed)) (q (w 0x180a57ec5030a0e 0x1bc42914aff8baa 0x4436945238cfe 0x1bc642480150016) (w 0xd1625389570689 0x12a24abc5b30c09 0x17544ab495992b2 0x181a4abc907056e))) (q (q (w 0x228c303c6090b0a 0x2c062ec85fa8c13 0x130a581ca4d0c0d 0x1b942704b05926e) (w 0x2c2618e83f6960f 0x61253cca791101 0x25ba0c2c97514ae 0x29440c24b0b8b9a)) (q (w 0x19fa551c87f1546 0x1a8a586c46708ba 0x2b12587c46708ba 0x16dc3014ac58776) (w 0x182630486c89623 0x238a589c0e9119d 0x13dc4d84b158c32 0x2c5e0f789749363))))) (q (q (q (q (w 0x128a58cc3870769 0x57412b4b1b8882 0x10e44064b1d82c2 0x10e428a86d8963f) (w 0x16ec5674b218b5a 0x15944dc84a49647 0x12fe28784be964b 0xfc4180860b0b49)) (q (w 0x24c453d460b94b6 0xf421f6c25907da 0x2ca62518b2791a6 0x2574595c20d0aa1) (w 0xdcc58a4b2d9062 0x10ec484875886e7 0xf1c17f49098852 0x128c45f8600965f))) (q (q (w 0x2c4e1208b12917f 0x1712598c9f50309 0x2c5c2fb4b338c4e 0x18642eb89f51662) (w 0x2cc630e85c0962f 0x130a59ac4390995 0x2cde2d383070a3e 0x169c28f830f110d)) (q (w 0x136a59cc89111a2 0xcf259dc37906ea 0x1bd42a64b3d863a 0xbd4179833c8a9b) (w 0x11a623484a68deb 0x171259fc48d07e1 0xe9c2534b41881e 0x14fc2e688ac9687)))) (q (q (q (w 0x2d1e1698a08968b 0x28a25a4c5970e45 0x28a62d9853f0b9a 0x17125a5c5510c21) (w 0x224439e4b4d8c46 0x28243e44b4f8e46 0x1f7c26687e096a3 0x17125a9c6230c3e)) (q (w 0x17344944b558c3e 0x11435049298a2a 0x2d407d80a716af 0x2d66120840d04de) (w 0x2d325adc24104dd 0x11c3e74b5d882e 0x3841e180fb07ea 0xf9c12f86fe96bf))) (q (q (w 0x1f8426687d296c3 0x105c2d48b55147e 0x5243ba8b5d0fbe 0x1f42266c14d0eaa) (w 0x2ada266c4cd149e 0x8844954b639146 0x1f843ee85cd0586 0xa64266861f0c4a)) (q (w 0x53c3ba87550e6a 0x1f7c0968149029a 0x2c43aa44cd96ba 0x2d9619183e69257) (w 0x1f225b3c8d107a5 0x11644734b698162 0x11c3e583f716d7 0x1f4c06f80fb16b2))))))) (q (q (q (q (q (q (w 0x1c5c45188df113a 0xa6422288a10e22 0x2d42d487550d42 0x1f2447980b1014e) (w 0x105c5aa87e10b9a 0x114103819a91e7 0x2d6608b826d04de 0x88455b853f1495)) (q (w 0x9c439a82b30752 0x91c350804500be 0x13942e687dd16b2 0x17142e387e10c4a) (w 0x3ec08b841716aa 0x17125acc417022e 0x2dc3aa87d116a6 0x3643e98775015e))) (q (q (w 0x1f2c5ac86bd01c2 0x105c47982730b56 0x13362668b5d0fbe 0x19de2c585910ced) (w 0x1c641ea858d0bd5 0x130c36f865d122e 0x1b7c48b83d491e7 0x19dc2f584c30b1a)) (q (w 0x2acc30143d58b4e 0xc8c2e6853f09c6 0x121402383308bd7 0x2d5a33bc3f307ea) (w 0x144c26c4b53848e 0x2db620b8b5496b3 0x9ba5b7c32312b5 0x2dce07d8b71808a)))) (q (q (q (w 0x2dbe231840116dd 0x187446b82210fb9 0x1dd414984650b8a 0xe9c5b787e11192) (w 0x1cd420082b3027a 0x154022805f04e2 0x2d7c08b87d301f6 0x13343ea82730f96)) (q (w 0x2cc3aa87cf016e 0x27c208bca0709ca 0x13945034b5f8646 0xfcc0708a0896eb) (w 0x1f825bbc4590786 0x2c142f64b798c32 0x2dee2d782950a2a 0x1b245bec88d10f1))) (q (q (w 0xf925c0c4a316ff 0x23525c1c4a3117a 0x15bc58c4b858646 0xd3403d82050126) (w 0x1274528815105be 0x914138860d023a 0x29c419680510096 0x27c203dc3f507e6)) (q (w 0xafc0898907063e 0x2c9446b836703ca 0xd12089c3a50802 0x198a00dc0230036) (w 0x44c31782150432 0x6c07f810101fa 0x21e2011c401074a 0x9ec330862b0782))))) (q (q (q (q (w 0x1c446b856303fe 0x1dd40a387350442 0x1e441d2801b0046 0x223401a87d90f9a) (w 0x128c36786fd0d92 0x228200dc12d0802 0x1f5c3f087df0b5e 0x1f7427c861d0c42)) (q (w 0x2244086810b0036 0x128c36a86cb0c9a 0x1394149812d0802 0x281c03d801b8fa6) (w 0x13343ea82730f96 0x2dc08b80ed01ea 0x8e05987550f9e 0x8c1e1801b140d))) (q (q (w 0x45c26687d50b8a 0x6e05987550f9e 0x4ac2a88353020d 0x91402481970c2e) (w 0x233c16b88c90b3a 0x171430e82730f96 0x1f4c4f984650eea 0x13343ea845916ee)) (q (w 0x2a43e7811701da 0xca427140238166 0xadc37b89071242 0xeac47485630582) (w 0x76c29f85b30442 0x9140a381d90e6a 0xacc161826d0eea 0x1f6c0c481971366)))) (q (q (q (w 0x1e4c3ec87cd0f22 0x9f207ec4e5025a 0x1dd40e285d501fe 0x1cd40c781470caa) (w 0x88410a82190e56 0x8e447486071366 0x3f4138826f0566 0xd409687d90f22)) (q (w 0x1ea07ec53f04b2 0x3f43e9407b8786 0x1f843ee829300f6 0x281c2e286190c42) (w 0x1f7c50487550faa 0x6c21f8441085e 0x3b407a84cd0faa 0x1d543e780b7022e))) (q (q (w 0xfca00dc0230166 0x11943e9802381c2 0x25b439140f588b2 0x1af45a940fd8b9a) (w 0x36446788c901f6 0x1f4c4f984650eea 0x1d5421d8aca8227 0x65e5be86ac822f)) (q (w 0x129a13dc4f90b8d 0x18842e2427d96fe 0xe943ef87dd057f 0x100c25184a70872) (w 0x10e414a899a865b 0x14fc30343458b62 0x1f843e7c2c30783 0xafc2e287dd0c32)))))) (q (q (q (q (q (w 0x234420183450fbe 0x1b2445186cb1122 0x6c3e88139065a 0xfd21a2c4cd0faa) (w 0xfda58cc0e1124e 0x1f4c2d180e10e16 0xd1422c846501ea 0x3d626687d50f26)) (q (w 0xd161f9838d0661 0x3643c9805114f6 0x1af45ab80fa96a7 0xfd42d18a35023a) (w 0x3645a983f714b6 0x3ec02386a096a7 0xfcc123811d0d7a 0x2c64493826f04e2))) (q (q (w 0x45a5a9c0d916a6 0x45e2d8812d0286 0x1cd41d3814116dd 0x3ec350805500be) (w 0x171c27281170d7a 0x1f844f982470566 0x364464826f04e2 0x45e5a987d307fa)) (q (w 0x4fc1598acb0fc1 0x1d5451a88cf0876 0x11435080a5013e 0x36408986bd01f6) (w 0x283a04fc7d307fa 0x51c3aa8735074e 0x45c04f812d0286 0x3d43ba8b530fa6)))) (q (q (q (w 0x1f442d884cd0faa 0x974302401b8036 0x16f444688a307ca 0x6e00d8a08813f) (w 0x3d611083ab1375 0xc241d3863711c1 0x6c5b441138872 0x9761a283f4822f)) (q (w 0x35c07d4345878e 0x2e025a9c05f028e 0x2d5e1dc83fd08ca 0x15fc3ef871516f1) (w 0x2dbe21d83d1148a 0x2dde2a0832109b5 0x1e445b78591104a 0xc141d287d90f9a))) (q (q (w 0x2dbe21d83830616 0x2dbc2be858707a1 0x1b2c36488d11242 0x250c3ee83a50952) (w 0x2d042e384e509f2 0x2d4c3ba8b570fa6 0x2d405386a1006a 0x2d5e09f87d10876)) (q (w 0xe943f0861d0fb9 0xcb619684a908d6 0xcb45b7c6370d95 0xcb63e889430612) (w 0x2de6161846b0781 0x4fc21d832d1681 0x1d5439a8b570fae 0x1f5400d87c9022e))))) (q (q (q (q (w 0x2652196c7d1099a 0x119425186cb11a2 0xcb43e983b907fa 0x1f5c2d6813f0876) (w 0x45c3aa873516ae 0x13343ea801b0f92 0x29c350432d8fa2 0xcb43ba8b53016a)) (q (w 0xcb600d87c90e6a 0x1f844f9853f117d 0x171431086190fba 0x15fc2be87d307fa) (w 0x12a25abc5a90fbe 0x14fc5c0c5631372 0x2e1e4a182210756 0x186427287dd0fc2))) (q (q (w 0x2d5c5a085c7057e 0x1f4421d85a90fbe 0x1d5426687d5027e 0x1f7a5abc32d022e) (w 0xafc4a187d70226 0x2912089c7d109f2 0x1f7c1db89431226 0x2e1c3f08619113e)) (q (w 0x139408987dd0756 0x1f4421d8b410b8e 0x232c3ee4b87827e 0x12a425183ab13e6) (w 0xff41e888d10d96 0x10ec5c387d30772 0x13343ea813f0fa2 0x2d5c19681170eaa)))) (q (q (q (w 0x179c2e78906970f 0xa64377851d0a36 0x150c3f086190fbe 0x1bf42b1854116f2) (w 0x1b2436788911146 0x1e4425489bb0d96 0x250c09f87d90f9a 0x44c3ee82210756)) (q (w 0x1dd42e385c509ca 0x10ec1968b57170e 0x13343ea813f0fa2 0x3ea089c1170eaa) (w 0x2e4089411781be 0x17b200dc01b0f92 0x257c26d4113926e 0x17b2196c32310f2))) (q (q (w 0x28543ba47d9930a 0x250e3e989f308ca 0xdf42a385d5120d 0x228c1f086070c0a) (w 0x23dc271495f911a 0x29d653a8878930b 0x1814392894f10f1 0x172c2eb87e10b6a)) (q (w 0xee45bf4b578772 0x7645a38b68970f 0x1f743aa87750a5e 0x128c1d2813f0272) (w 0x1f543c987db0942 0x2e1c00d83fb099a 0x2d5c2fb85f90852 0x103c20a87d30fa2))))))))) (q (q (q (q (q (q (q (q (w 0xacc00d84cd0faa 0xb340178b50968f 0x4e43ee87750a52 0x1f5425084a3074a) (w 0x2e1c00d83fb099a 0x1f442fb85f90852 0xa1420784150fa6 0x6c26687d5168e)) (q (w 0xc240cb83cc968f 0x14a43eb81978b5a 0x2e1c25083a50fba 0xee42fb85f90852) (w 0x1dd451a87ca8bef 0x2d5c3f082c3057a 0x1f442fb859d0bae 0x1f5420784150fa6))) (q (q (w 0x2d1c00d83fb099a 0xc2436c86f88bef 0xe943eb855d0b5a 0x159c0ec87dd0a66) (w 0xb6421484e50a7a 0x170c307851305a2 0x2c5430987750bf2 0x27cc3e884650bae)) (q (w 0x1f6c20784150fa6 0x17dc22c83fb0f26 0x17de00d84cd0faa 0x26ca5a3c13f141d) (w 0x9b413782b30312 0x103c3e987e113e6 0x13343ea87dd0036 0x223409c890496a3)))) (q (q (q (w 0x30c06c83e50eea 0x2da61dc8b7c96af 0x17ec289853f0ac1 0x129c25082ed0852) (w 0x16745b486c90dee 0x27cc1fd8b5716a2 0x16d420a87d10772 0x103c3e986190fc2)) (q (w 0x18843ee83a50036 0xbb626687d50bee 0x27a2b0c13f1255 0x129c56586c90afe) (w 0x2c43aa85610876 0x6c1fd84cd0faa 0x9cc3e482bd0772 0x252c39483c0813f))) (q (q (w 0x1f541d2809e9257 0x24ac43c409f899a 0x223417489049257 0x2d461d288791256) (w 0x1f2a5b4c5ad16cd 0x27cc3ee809f05da 0x18843e987d10fc2 0x17dc20784150c32)) (q (w 0x27e00d84cd0faa 0xbb609c8465094d 0x26522fbc2d31469 0xb643094b7d8b5a) (w 0x11942eb86190eea 0x2e1e1ed845913e6 0x259c364888d10f2 0x190409f87c90952))))) (q (q (q (q (w 0x2e263c987db0876 0x1f5400d83fb16a1 0x16e45ab4b8b899a 0x1864308820b04e2) (w 0x2e2c3f085d7059e 0x1f245c382730f96 0x1d5415582a5055a 0xfec3c987db1712)) (q (w 0x1f541d2801b013e 0x21e2155c8d1099a 0x13343ea82ab0d76 0x1f245a387548557) (w 0xaac5c38967054a 0x1f543c987db074a 0x2822155c4cd013e 0x259c30987c905ae))) (q (q (w 0x11945c385d70eea 0x1e4c3ed845913e6 0xf6c04f84cd0faa 0x1e4e5b486ba813f) (w 0x1f5c4f9c8790612 0xfec3ea85c309f2 0x188404f801b099a 0x1f4204fc2ab0fba)) (q (w 0x6c04f82ab882a 0x27c1dc82aa813f 0x103c3e9409f8036 0xf9204fc01b013e) (w 0xc8c17242ab911a 0x1b2c4688a449413 0x1b945b04b578772 0x1f5c18489b70d76)))) (q (q (q (w 0x1f7430e85c309f2 0xa645ab84a9074a 0xfec2b080b10eaa 0x16e421c83b90b52) (w 0x1f4c19182e50fc2 0x1f7c26687d5081e 0x6c20a87d1013e 0x1d5627c85c28ac3)) (q (w 0x4e446a4b578c3a 0x28544a1877516c3 0xee41fd85610f96 0xb943f085b90872) (w 0x1f5420787d30646 0x1f4404f87df099a 0x13822b0c01b082a 0x179c250858b0676))) (q (q (w 0x22444db86e90d92 0x21e435d86bf111a 0x16e421c83b90b52 0x18742a849438646) (w 0x184c30b8209010e 0x6244a184590252 0x36446782710b3a 0x5043ba873505ae)) (q (w 0xb943f0812d0272 0x25843eb42098646 0xd244df8007062e 0x82c2a887dd0336) (w 0x184c30b85bf0c3a 0x233c138859d0b42 0x11943ba82d701b2 0x1f2c10488d508b2)))))) (q (q (q (q (q (w 0x15843e4829504e6 0x16e419182e50fc2 0x10e41dc83fb0fb6 0x103c3e984150fa2) (w 0x1f5404f87df0036 0x16d4440401b899a 0x8261068aa4813f 0x1bfa266c3c307e9)) (q (w 0x27dc43f45618312 0x18843aa47358482 0x1b242c682aa8eeb 0xaae2da84a70e2a) (w 0x66a38ac9210dfd 0x62413847cb809a 0x1f5e4be84a28fab 0x1a020f1c1e30a49))) (q (q (w 0x22342a2831f06fe 0x231c26d437f9146 0x1f762d98a428d03 0x25f625e85a715b1) (w 0x6241f188c709c1 0x231e136826b0186 0x15724fbc34908a9 0x14fc3ee88f591ea)) (q (w 0x184c10485dc9487 0x9aa104c2cf0c2a 0x177639a82410336 0x13a4488c3091221) (w 0x180a552c5ad097a 0x243c1e94ad9949a 0xa9e15389a6970f 0x1c424cfc3b9133d)))) (q (q (q (w 0x3ac2664b6396c6 0x2d8e2e68b629713 0xe0a321c64307a5 0x13125c5c4030612) (w 0xf425c6c4bd09ce 0xf6220dc4190836 0x9d43fd4b8f8062 0x2e4e19883f09723)) (q (w 0x2b8a5cac9d11381 0xbc25cbc4390b52 0x4fc4c6409d813a 0x4fc251498d8876) (w 0x2e661fe84630876 0x185630a820f0251 0xbc204ec0b70139 0x102444f4b9b816a))) (q (q (w 0xbd45674b9d8786 0x11442fd4acf85f2 0xbe4179816688a3 0x1bd41d2882682cf) (w 0x19740b3881d09f2 0xbdc1e686b313a2 0x59e27285b105e6 0xfd25cfc5590c0d)) (q (w 0xfca5d0c3f3071a 0x29242614ba3880e 0xfd41c6849c974b 0x2ea630c8830974f) (w 0x2b3a5d5c4911745 0x128a567c5bb09e2 0x4b407d4bad8272 0x2ec627285c6975f))))) (q (q (q (q (w 0x136a5d9c5cd11cd 0x14fc55b8bb5949a 0x2b6a5dbc2f905ea 0x1f725dcc81d0b4e) (w 0xbe417a853f176a 0x187c51f4bb58b9a 0x2eee30f85c2947f 0x2ef61f8804f07e5)) (q (w 0xbcc17a84031355 0x2efe15e83c09357 0x2f061e184071779 0x136a5e1c4ef176d) (w 0x18942e04bc59606 0x14c418b84d4978f 0x2f2e02683f49793 0x222e261888b0ab9))) (q (q (w 0x2b6a5e6c8b5172d 0x2074279833d1396 0x20aa56dc2f305ea 0x13fc2e14bcd979a) (w 0x2f4627e85c2979f 0x184a5e9c4771769 0x2eda595c60f1656 0x9dc3f24bd59762)) (q (w 0x170a5ecc0b917af 0x28ac4174bdb89ca 0x20ac4bb89510c3a 0xbd430e8621105e) (w 0x2e43f24a2b85ee 0x2f7e1ca84a097bb 0x165a5f0c59b1779 0xa743ad423b8476)))) (q (q (q (w 0xa5c4c74be38166 0x8841d48562931f 0x17345ea882697cb 0x20bc2db82bd1056) (w 0x171430f86230c4a 0xf145de4bd58ff6 0x2fa605482f097cf 0x2fae31284ff0b91)) (q (w 0x2f525dccbb91055 0x20b440a4bd5882e 0x26ac37a88110802 0x2f5440c83a517db) (w 0x2fb25f7c9d109ca 0x1fec56786eb1322 0x2f5440c83a509ca 0x2ee42eb832c97db))) (q (q (w 0x1a5434988891242 0x10044bb86f5105e 0x13f42dd8b41102a 0x1afc1d28bed0f9a) (w 0xbdc17a84e517de 0x2f5440c87fb05f2 0x8742b14bed8b86 0x2fc614a85ec97df)) (q (w 0xaf423182f71255 0x2fce3fd8bd51032 0x13b45fac88f0de9 0xbdc1d2840110f2) (w 0x2744276833c97ef 0xbcc17a8b970d66 0x2fcc41786191056 0x206420083a517da))))))) (q (q (q (q (q (q (w 0x2b3c3e64bf997aa 0x22244908bb909fa 0x139437a86950d26 0x2fe45038810959f) (w 0x20641d28401159e 0x2fcc417861917aa 0x20525f9c7fb17da 0x17845678bf31406)) (q (w 0x1c6c5f84acf8ff6 0x20641d28ace97e7 0x1a6c26d4acf97aa 0xbd429f84ed0dea) (w 0x2c43ad4bf985f2 0x2ff6460860697f7 0x16dc5fcc3a517f1 0x2b3c4158619105e))) (q (q (w 0x2fb45ea88190ff6 0x2fa605b8be8959f 0x44a5f6c2730ff5 0x2042089c5150b4e) (w 0x2f5440c84030172 0x2b3e5f687e5159e 0x209c27f8b910f99 0x1f325f6c5c7159e)) (q (w 0x20545158b91179e 0x20645678827081e 0x1fec5f683fb17aa 0x28ae1e283f28ff7) (w 0x2fda567c24704dd 0x186440c882f08c6 0x8741774b9196ba 0x1bb4096829d0d1a)))) (q (q (q (w 0x2e4427080fb1056 0x62402282b30b72 0x249c1368bd5902a 0xbe417a85a30786) (w 0x2f525f6c7fb01ba 0xbd4136826f14e6 0x1fec06e87cd05f2 0xe944d486f497ab)) (q (w 0x4b425888190802 0x68412844b18852 0x1a74349863f1242 0x17c39d83a9067e) (w 0x16e425880fb00aa 0x37417c82f305ea 0x3ea0d0c5ab0ff6 0x11c256807b80f6))) (q (q (w 0x12c606e8b891782 0x2e44415829d0341 0x2f5411c84b1102a 0x1f943ad8bed07b2) (w 0x2dc05c80b305e2 0x1fec2e284e50152 0x2d5440c41a18f9a 0x17ac4d5882f0d3b)) (q (w 0x1acc49088a313a2 0xf4c2dc87fb0d5a 0x16a41ff82f305ee 0x20bc5cb869c8bd7) (w 0x1dec35d8bd311a2 0x17ac06180d907ce 0x16e45c883ff1056 0x1fec2e282f705ea))))) (q (q (q (q (w 0x29cc1208bd68bd7 0x2f1234ec7fb0f9a 0x1164417853f0b66 0x9b41fb82b30c1a) (w 0x1a7453d85a314e2 0x20442f5881501c2 0x13f42e288270342 0xbe43d082f509f2)) (q (w 0x6862e384e50ff6 0x20ac3ba8bf7104d 0x20644088b9708ca 0x1aec4688417082a) (w 0xfec17b82f507ce 0x38440a81a10186 0x1bd63fd80d90ef6 0x11941d2813913e1))) (q (q (w 0x105c5ab8819104e 0x1dec37a85b5105e 0x30c07080d9102a 0x6841fd87fb05ea) (w 0x103c2dc88148deb 0x15a426849a98342 0x16742d086130c2e 0x11943bd82d7119e)) (q (w 0x25dc1f0882f08b2 0x15a63fd82f705ea 0x1dd441782e51055 0xbd4276882716ae) (w 0x1dd45e685689723 0x624270456989f2 0x1dec49088c9178b 0x118c2328693105e)))) (q (q (q (w 0x15a44138bf71356 0x206440a88111722 0x26a420b840f082a 0xbd40d083fb0dea) (w 0x20ba0d0c7fb05f2 0x25dc21485131136 0x22244468b7d0986 0x1a543498adb11a2)) (q (w 0xbd427989ab074a 0x16b417c82f305ee 0x17122b4c3fd103a 0x11941f546f58c32) (w 0x9bc16b80c30ef6 0x1fec17b82f504d6 0x1f942148b7a87d7 0xfac2d1824107b2))) (q (q (w 0x24842dc84e10312 0x20ac5dc86d7111a 0xbe417982f50dea 0xfae3fd84e5103a) (w 0x10041d28bf507c1 0xfac41785b508c6 0x204420a8a0709ca 0x68417b82f50ad2)) (q (w 0x624464877a87d7 0x26a641784650186 0x2bb256dc4150b89 0x16b457184c30852) (w 0x20445cb882b0bae 0xbe4179861d15b6 0x2042571c6d70d5a 0xbcc17b8adb14c6)))))) (q (q (q (q (q (w 0x165c11c88c695db 0x169c04f85cd0566 0x1ca457686211056 0x118c4bb86bb1296) (w 0xbd43568ae3105e 0x16e43fd82f905ee 0xf9c4d484e0918f 0x2234490897707c2)) (q (w 0xbe417b82f5118e 0x100427485b90ff6 0x26a630e85c2918f 0xfac571c8c7104d) (w 0x1d6a1f5c1a1103a 0x1441984aed8876 0xfcc1fa838d179b 0x9c45eac26d0b46))) (q (q (w 0x2f5e20787fb01c2 0x59c15f84391055 0xf5a0b3c7cd0a02 0xe9409680af15da) (w 0xd14178882701f6 0x59c0ca84ff0362 0x1fec07082f30b8e 0x68440e85ad081e)) (q (w 0x2e6a576c3eb102a 0x1fec0708195068a 0x47407d4b9b881e 0x29c40228aa307ee) (w 0x384280819b0c3a 0x2fb61038265081e 0x171c57687e51736 0x2f5c20787fb0b8a)))) (q (q (q (w 0xfac40a81a11022 0x209c2d98bf895db 0x1834417816709fe 0xfcc2e285c70fca) (w 0x2bb413789270482 0x1fec070881117ae 0xfac40a840f0342 0x2cc2588be882cf)) (q (w 0x281c1e183d9016e 0x205420787fb105a 0x100c0b343eb87d6 0x1f920b3c3eb1022) (w 0x1cf414a829917f6 0x17345dc865d0e32 0x1894272882f104e 0x20742e285c716aa))) (q (q (w 0x2d7441584170342 0x2fa20b3c1671032 0x112c1ec41a180a2 0x1140238b1887d7) (w 0x2bb61a6849c8963 0x2cc03dc4b100f5 0xc4503882d17d2 0x384201881102ce)) (q (w 0x206420088150ff6 0x19dc07d4b9b87f6 0x19de2e283f3095e 0x1f3415985b31785) (w 0x168c1e3881b04da 0x20bc41385cd0cee 0x1e842e28b550c4a 0xc45cd8b5d1056))))) (q (q (q (q (w 0x59c1fd87fb01c2 0x19de13b87cc878f 0xf1c40a83ff1021 0x1a5c5248bb89787) (w 0x364399877b062a 0x2d7441581670f42 0x281c27283c7102a 0x209c1fd8b55105e)) (q (w 0x1fec5e18a4f0c4a 0x11404e47339736 0x524458812704e2 0x2edc22c877b0566) (w 0x17343998bb517a6 0x139441788270b6a 0x293c5038b550c4a 0x20ac1e388151786))) (q (q (w 0x1fec1fd8b9b16ba 0x13f45ec87cc813b 0x2f8c3f24127940e 0xf1e2c2873d0172) (w 0x139417c82f51789 0xbd423283e08e67 0xfcc40a4b9b85ee 0x1dec5cd860d176b)) (q (w 0x20bc5aa82d71032 0x9bc11c87050b9a 0xf1c399892704e2 0x197444689210e32) (w 0x2b6c2728bb90dae 0xbe417b8415140e 0x169c2f0809d0ff6 0x281a093c127103a)))) (q (q (q (w 0x9dc3e683c789fe 0x49e5ee8127104e 0x91c17881950ced 0x9043f281670062) (w 0x118c5da46778ff6 0x8841d588d708b2 0xacc5288b530e76 0xa4c09f867704e2)) (q (w 0x2cc3f282f10eb6 0x2742d18241048e 0x2d7440c81670062 0xafc41386f5105e) (w 0x49c41587fb082a 0x1afc37487328cef 0xbdc17a89770b6a 0xfd2399ca07013a))) (q (q (w 0x1ccc40a83c30342 0x1bd44178b5d1032 0x686093882b082a 0x1ca41778b9f05d9) (w 0x22344a5868d0d92 0x1ec40a89770d86 0x4fc169877b08d6 0x1f9417881d90526)) (q (w 0x91412386770eb6 0x9bc05982b30482 0x20bc41381a104e2 0x2b6c15f80311032) (w 0x10545038b5d0dea 0xbdc41087a105ea 0x20ac04e81670ff6 0x3745f44127824e)))))))) (q (q (q (q (q (q (q (w 0x209a093c7fb024e 0xc6c2e384f90bd6 0x49c40881670062 0x1dd4463881c8343) (w 0x2e5c4d5882b104e 0x68420b88190bd7 0x204404e8991122e 0x15a45714677824e)) (q (w 0x15a60938811103a 0x18642eb85b90659 0x1a544688b971056 0x15a45ab88271356) (w 0xbdc17a8977105e 0x49c408809d05f2 0x68217ac6770dd6 0xbd40d0c819082e))) (q (q (w 0x204404e85ea85eb 0x23444e881a1024e 0x27617a86bb0d7e 0x183408e84af0939) (w 0x29c402283f701f6 0x168c4938a7b04da 0x171c2e284fd0d3a 0xc5c18d8349069a)) (q (w 0x2054070840f0062 0x49c0b387a1013a 0x59e5d8809d8ff6 0x20642748b911039) (w 0x59c2078417102a 0x2760938811013a 0x20fa093c4870c1d 0x21120b3c84d07fe)))) (q (q (q (w 0x5435341a18b72 0xbd641d80110016 0xbe605380b50d4d 0x29418dc0af0d4d) (w 0xd3627c8a02865b 0x15a60bd824304ad 0x1bfc19181a30681 0x13840fe818e8bd7)) (q (w 0x13b45bb467789b6 0x7641528b008d3b 0x1cee21c89b68e67 0x17ea141c283020d) (w 0x167e2cf859b1516 0x7623bdc2cf13b9 0x17e42fa81f104fe 0x1f361e28b3e8f43))) (q (q (w 0x24e2092c2830249 0x129a141c5cd053a 0xfda09bc3a7026e 0x1542410c0e1081a) (w 0x2cba107c20f0726 0x36c44f8b530d7a 0x55c4d948c7881e 0x110414c896e9273)) (q (w 0x374069868e9357 0x29ee05c87a49367 0x295c4d94a8b8806 0x2b8e05a868e9367) (w 0x2aa4580c0dd01a6 0x2cbc4b389b2965f 0x2c5a4d9c1530f6e 0x259c12b82cf02e6))))) (q (q (q (q (w 0x9040a987b7165e 0x28614280a0967f 0x6540ec868f097e 0x9043db815302e6) (w 0x295c053868e96ef 0x54c3db8b2f12ce 0x2b2c23187a88d1f 0x2aaa5c8c3fb081e)) (q (w 0x2ae429f83ab11f2 0xafc5a987bd0e62 0x4fc21d85ad1722 0x2d7405c87ad0f4a) (w 0x16cc15981570ea2 0xb7c3d8879109d6 0x9bc5bb802f0d1e 0x295c12b87c51366))) (q (q (w 0x54c3db8b2f12ce 0x13ae0588b3f0482 0x128c36488a316f1 0x1e94235843b0806) (w 0x4c45ae80b90f5a 0x1f143b880b10ea2 0x1ef40ec82cf059a 0x95c275877502fe)) (q (w 0x1edc0a98b2f12ce 0x2c0443f44eb8482 0x65c3d844eb89d6 0x1a3e1dc843916ae) (w 0x1cc61d28b7f0941 0xee4232868f0f7a 0xfec3d287a90872 0x1f042e28adb1682)))) (q (q (q (w 0x1a3e50a877109d6 0xee42328b271759 0x1e943d485a90872 0x1f041fd8415081e) (w 0x1ede50a877109d6 0x16e447cc32309c1 0x24844d9c15b02ae 0x100417686c91573)) (q (w 0xfb2580c3a509ca 0xfcc0538a711036 0x21fc30680b507ee 0x1a3c120815301c2) (w 0x2c043d441538f6e 0x1ef43db85c702a6 0x28543b8868f0c3a 0x54c5b687ac82a7))) (q (q (w 0x1dc41598a3482a7 0x1c9c34b860307db 0x55c29f84dd0dd2 0x1a3e2da85cd02b6) (w 0x38439389a310fd 0x1a3c26e87a90dd2 0x18943de85b30a7e 0x105c51685c509ca)) (q (w 0x1734120815b02ae 0x13ac3e081530f8a 0x180c23583ec8d1f 0x137437487270fba) (w 0x16cc0ad81570a7e 0x131c1848a7a87db 0x1ede0ad81551112 0x38458c8bed10fd)))))) (q (q (q (q (q (w 0x1ea418e840f1682 0x1edc37289b309c2 0x13fc27c87b10b4e 0x55c27283ed0f7a) (w 0x1f042e6824102b6 0x16cc34787ad09d6 0x1ea21f6c1530f8a 0x281c20787a51412)) (q (w 0x13ac3e083ed0b8e 0x1a3c3d681530f8a 0xfb629f84dc82a7 0x554275c309098d) (w 0x374137468f82b6 0x29c57147b7832a 0xecc0a780949347 0x1e6413a879095c7))) (q (q (w 0x13944d94b0182a6 0x32c4588770965f 0x18c4d147718186 0x1dc60a987990ee2) (w 0x1bac4c889c114f5 0x100437f8323074a 0x13f427f87b10f7a 0x1ea45ae87ad02ae)) (q (w 0x1e624d1c5c31682 0x2c0259fc15304ea 0x2c0630c89a39346 0xc742ae83630679) (w 0x191c1fb865f0742 0x1ea4067840f0c8a 0x30c22c846308ce 0x98c303892516f2)))) (q (q (q (w 0x19e44c886f70e4e 0x1bb437589210dd2 0x18843de853f09ba 0x40ac8157057a) (w 0x1ed43ce815b0006 0x54c3cc8b010f8a 0x64d18b5d0f5a 0x268c31084ed0f79)) (q (w 0x2c0c26e40018002 0x1eb454580008007 0x18643e2400196ba 0x1e644d180010b6e) (w 0x16ec3cc400182a6 0x10e453d40cf82a6 0x191e27f89a88c8b 0x17b233cc36f062d))) (q (q (w 0xe942b282eb0c8a 0x14fc3e28a3f0f5a 0x248437c871909ba 0x131436b88890cba) (w 0x1ef43d885a70a2a 0x171c27284ff09fa 0x55c13a8791081e 0x54c3cc815b02aa)) (q (w 0x191606780010f82 0x1e423cec4590fb9 0xaf413182750ee2 0x55c20b8b550f8a) (w 0x33c0a9879902b2 0x28b2131c6450f52 0x98c33a86e9165e 0x165a131c6450f52))))) (q (q (q (q (w 0x56c0ac85a90772 0x169c54289b28ceb 0x13f43de87b10a2a 0x139459f879109fe) (w 0x43e0815b02aa 0x1e923b8c6450f52 0x2ae435647b5940e 0xff421c83b907a2)) (q (w 0x1f0432287a90b52 0x1ed413187ad0002 0x55c1f649a38ee2 0x118c30043ed82b6) (w 0x13b44d146018b9a 0x19d439188e69347 0x18743e285cd08c6 0x33c0a987990b86))) (q (q (w 0x1ef43b886450f52 0x1f0413187ad1346 0x63b887b50002 0x1d42067c3a70951) (w 0x5640598251053a 0x43ca85ab02aa 0x2b5c28a87bc82a7 0x139427e84ff0f62)) (q (w 0x98e00087950b56 0x191600082770f29 0x19143c88263140d 0x5d40df46759112) (w 0x19d43d2477180ce 0x1e6613b87908ceb 0x2dd433a86e51365 0x248c34746758f4a)))) (q (q (q (w 0x5540ac8a129347 0x284e00087950b56 0x13941318ab90dad 0x10e45094a7b8f32) (w 0xa541fd84170f5a 0x19d633a80010f2a 0x1e5433a8a7b0b8d 0x1a3c3d846758002)) (q (w 0x1ec44d189b28d1f 0x1e542d884e509fa 0x1e543cc85c30002 0x118c5a849a38002) (w 0x1eb43e287bd1367 0x268c31186190c42 0x268e33a87c10772 0x1f041fe8b5d0f59))) (q (q (w 0x1ed44d1c9a30cea 0x129c36886ea8f6b 0xba420083a5165e 0x1ef423187b51272) (w 0x1eb437a82bf0f8a 0x268c3d28b5d082a 0x12e233ac6750f82 0x91408247ad8712)) (q (w 0x1ed622483d8820b 0x19d43d484ff1405 0x24e600087950f32 0x1374376863f04a1) (w 0x16bc29f85b30526 0x13f430c87b10f8a 0x5540ac81571682 0x1ef4000879502b6))))))) (q (q (q (q (q (q (w 0x2cc3a884e51272 0x1e543cc86750f52 0x54c3e041578002 0x98c3cc415382ae) (w 0x1e540a9866f0cba 0x281c0ab87c10002 0x139427e868e82a7 0x1e540a987a50b62)) (q (w 0x1e4450181578002 0x197433a87a90c8a 0x116457c415b8cde 0x1f142d983ec84c7) (w 0x94414a87c10dea 0x1e440ab86d71242 0x5540ac85bf04ee 0x1e942d889390f7a))) (q (q (w 0x56c000879502a6 0x2d043d4400189ca 0x103c2e380010cea 0xc5a000c6750f52) (w 0xc0c26440338066 0x5561e18ba282a7 0x2eaa0abc0b905f1 0x139c56841598786)) (q (w 0xbe6279849882b7 0xd121f6c4431671 0x175c1b94345801a 0xa0e2d5828286e7) (w 0x26da24cc4031669 0x140c53646458b52 0x1a3e2d686d88ceb 0x45236cc3ff133d)))) (q (q (q (w 0x11cc1bf41158b62 0xaae23182aa86ff 0x2d423a8c4011285 0x16cc0ad47918802) (w 0xdce30c837282b7 0x24aa300c5b50c01 0xe641bf479588c6 0x1e46231879086ff)) (q (w 0x296c1fa89311035 0xe2d980028f33 0x1e962158437068d 0x1ea62db888d1579) (w 0x16a43d486ad07a1 0xf323d4c3b907fe 0xee41ff830914a6 0x1ef627f89ce8f63))) (q (q (w 0x131a3e0ca6f0dfd 0x274432e85eb8bd6 0x2df435686b31242 0x16b425e83ff0772) (w 0x24ae27e81b68f8b 0x16542f389971489 0x1f6249cc5a90b1e 0x136a4a1c3a50a2a)) (q (w 0x268e25e899f8646 0x16924dbc85f15e5 0xaa42fe4a138bae 0xe40c745fd8a5e) (w 0x18c0ca81ba94a7 0x3400380c094db 0x197c362847c8183 0x1b162dc8b6488fb))))) (q (q (q (q (w 0x160c18385170985 0x50c0834a7b8b22 0x213a083c1290256 0x1e3a095c46b08ca) (w 0x4ae095878108c6 0x12d2542c8bd07c5 0x18644ae47ad8f5a 0x7d40fe85629517)) (q (w 0x158c0f0867483eb 0x23043ee46758aba 0x2ae63138ada9183 0x2b46026805107ed) (w 0x2b5e021804707ed 0x241a525ca4b0c0d 0x131c26283630a32 0xd7c2514af38002))) (q (q (w 0x18842e04af9894e 0x291e0008a468b83 0x1f9a535c00114d5 0x400247e78002) (w 0x20960008824800b 0x18aa318c0010c61 0x4317462b8002 0x198e00086628c5f)) (q (w 0xf3a03ec00100f9 0x433043cf8002 0x71600081c48cc3 0x255a192c0010649) (w 0x448349578002 0x6000895e920f 0x171a2c4c58913b1 0x2766430895f89fa)))) (q (q (q (w 0xf6418184c9057e 0x212a580c58b0afe 0x2c0658083c3057e 0x21ca2bdc4ff0af5) (w 0x10a420a8b01078e 0xf4c1a68aae9603 0x2c0e426883f10e6 0x276441e83090991)) (q (w 0x13262c5857f0af6 0x15ec264840f1095 0x21e4580857f1606 0xde4572890703ba) (w 0x129c57c83950ab2 0x274282853d0946 0x6f2264c1f90422 0x61a2acc063032a))) (q (q (w 0x10fc252457b94a2 0x2766059839d0ed6 0x100c0ee883d14d6 0x13f443085490fce) (w 0x2de44a684e509fe 0x1a1c17781f90992 0x223432e89170da2 0x19a433786710cd6)) (q (w 0x2204303863b0272 0x17542c5857f124a 0x274161846b0c0a 0x10fc059876a8993) (w 0x29ac20184a5107a 0x199c04e8223074e 0x2de40fc8505038a 0x18142ea89250272)))))) (q (q (q (w 0x19a623582c30c0e 0xd941b3810d0ed5 0xc1c41e84c30166 0x2de44308a6b0806) (w 0x1b54365864d1112 0x139427f84fd0cd2 0x15fc49286070272 0x11ac30285d50b16)) (q (w 0xfec2e3809d0586 0x19a6207883286cb 0x2b2a335c8791065 0x103c335466f8f4a) (w 0x188441e466b882a 0x19ac2e34671907e 0x2be4364888d0cde 0x18ec09c854914d6))) (q (q (w 0xf3c04e857f124a 0x1754303850503f2 0x19ae161846b0c0a 0xcf41e180e110f9) (w 0xe9c43c83071096 0x2de4111880b10c2 0x1b3420a888d12aa 0x19bc57c8a990d92)) (q (w 0x13fc27e8549120e 0x199c1b2866b09ca 0x7e40ee81c5079e 0x249430385050c76) (w 0x1324128809d0baa 0x4e413982770036 0x11ac302857f0b12 0x1c58586))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,309054892208587513470924364779992073607717573655773228),(1,38387453524888936023310374),(2,1769950938648330244),(5,1053962173398220933),(8,1053962173398220935),(10,1053962173398220947),(11,702641815212294172),(13,1376296),(17,999917878962176183),(18,15384890822040441913349),(22,125355601207437),(23,1026924081684324520),(25,116561924366501),(30,13208400238713250177031),(31,9298163434072474353694),(58,936835043887792261),(61,349848991503896582417714820569651288793220),(62,3189150858733424164177580376726053472253952017),(65,38884340957047103400135936313234882695),(69,1076455979057537158),(76,10404368998033204142103),(78,67),(79,14093884498192559169598),(80,1017918531697000595),(81,1058463574404776087),(96,116560313417863),(103,12986944727638819995665),(122,279807093712985204193801535505),(126,14130777986341454708796),(129,1139540462862303411),(130,75564874335441879613825181),(131,549711270910478344306795102350),(137,13171538280711226884156),(138,37782141979261094703915037),(139,972895727750545543),(146,4503234731599910820776388678795406),(147,9445881521099197128919),(149,1144031963700273247),(153,309521885637935051961304080413),(155,12986944728738331615249),(169,107601666485343975293861924),(170,122060220833942),(171,12147802196),(172,1148536116775346326),(173,1612358493171130438),(179,1135024768069632089),(183,10773132750418941878276),(184,10773348923201055662084),(193,94569275629725),(194,8412562074958963245224),(195,1026919682631049348),(199,10846928735012546469894),(203,250093207855174735694574297170),(204,100067236446375),(205,95668787273862),(206,100067236438150),(208,125358687838308),(210,108203214755538948604633097),(212,1843241),(226,945824577762671778047442952223),(241,307042983687519092713074475045),(250,13577312602188096593959),(260,633902377769191259588846256290),(263,16108085391),(271,4169450597801190039569),(285,1032478869355459468289500438581),(292,837769598330101906),(302,972895731106103430),(305,972895729025728607),(317,16175112408),(318,29319919509905216350322720),(321,14020097521897922011165),(323,38388006855147505353941023),(336,8633927506343123763357),(338,9335106447525364908189),(339,1031424932129906845),(341,314466089676631058704939343894),(351,16980517080),(359,9408893424920318804130),(365,77380661434346623051677854),(370,4686035998007800537158),(374,12986944725439730024479),(376,80273342496835),(378,981901280825409620),(380,1657393389933207569),(381,887298196832829572),(382,896305396087570564),(383,950348591616016516),(384,124804368744580),(392,11953940565911115702276),(395,116561924366468),(396,125358017388676),(397,954849442464317524),(402,8052963399303364421297108204830724),(406,116558769733716),(407,14362984647),(408,13826056326),(418,118761685434515),(419,15053020595190753755202),(421,923326993851793540),(422,16175112407),(424,932334193106534532),(427,986377388634980484),(429,119860593524899),(437,5192920853161189796119410466226348),(440,887303695062114436),(441,140204712763580),(447,15237582624165078949967),(449,1531274456747122756),(450,129661352860747545828704270),(464,123314603042287727034376258),(480,1720444884227964990),(483,16174981289),(484,981902380739747986),(487,1842030525603495980),(490,7707625167042290613445145177653308),(491,287231408959931151598462992416),(497,12617996333166656798742),(500,9408812373322977894598),(501,9335065929974743187652),(502,15385147562958430838861),(525,12544308439912180023381),(531,9371954918370892693659),(552,9335178530960543547549),(559,106389051204313617334009887),(564,106389051190798420002734111),(567,122407650373614628820762655),(574,2555846082366163931527589801771038),(575,2555846082063747991168796903096350),(588,4612194980717128228900),(600,972895729294057607),(607,1868003),(612,945879585769167279070877548575),(613,37783101282031965873807396),(614,972895731307823254),(629,107598678058756990325923876),(657,2271899778577775274351287710793772),(658,307042983687519092713074475052),(659,13429788191944442740780),(664,9335097462319832735908),(667,1080994217999302828),(668,76171182140357687318487176),(669,67102393593621030745907350),(678,14462814868921438027822),(680,131957436039342),(681,139654017433774),(684,1044935730676441223),(688,196823789379671),(692,1031427681311695017),(694,636377351153428858003856367752),(701,76775202121113060097900676),(708,1720444882952634419),(713,2109588502523850108951231763628054),(715,126035018231867610875183154),(719,76473265985273361317003445),(736,139104396050648),(750,855784546662465704),(751,1144052860663316666),(757,487343506729513891958556758219345277517865),(763,100617260753055),(766,9445872508950931742893),(768,14093884498193632993367),(771,1720444884026638398),(772,1589840494832894014),(773,42706621913894438075605797736637579396),(778,633902377326325282232486584470),(781,1148557009375576286),(788,126035017979635242799349786),(789,1787965337157812228),(790,11400650838089365364796),(791,1823994134176776196),(792,1842008532686258180),(793,9924825742699498405954),(794,307042983687519092713074475057),(795,1878051628054650948),(796,38387674854289324141879366),(797,1720444882952806462),(798,9445818464107210014801),(799,3547445),(800,102762273731957281459183645),(801,7221379653189542463486212681932868),(802,126035128795223068785541180),(803,17114734761),(804,3350811),(805,38388006981251043833643039),(806,3547421),(807,3547423),(808,3252517),(809,3350821),(811,3252519),(813,3350823),(814,3481957),(815,14499618272979467206722),(816,1783483730447679532),(817,1819512527466643500),(818,855784545856962695),(820,119311239397460),(822,1026919676791791668),(824,1157541660789178452),(825,15348159492071474380868),(826,500916249433740747871160036878566971506754),(827,7261830582517546858164898899492870),(828,130306356584580),(829,3252537),(831,14942340130748496445506),(832,12654997919800901779526),(833,129202415255684),(838,3547457),(839,1032474637598514425730978979908),(840,11990861078954968186946),(843,1720444885033213983),(844,99438428722307900170190916),(845,2941257),(846,1612353545368780879),(847,80273342496875),(848,756685010740740136),(849,14610298737421724516418),(850,1026900988382969956),(851,954843394345042004),(852,1134987379439861884),(853,1143994578694602878),(855,1878064822462636117),(856,1135011021691650204),(858,1026920776303419446),(860,2924887),(862,118757994446981),(864,680107321582084181),(866,1540279456911474710),(867,1080944183911415920),(872,3514721),(873,963850593599782998),(876,4685981949314579349526),(877,3449189),(878,77077654900917355112841366),(881,257522056795323183440083599368),(883,3449191),(884,3481959),(887,1711436585662906427),(888,981902380337037398),(890,17114833112),(893,309519165702405850142901403680),(894,3481969),(895,196819360079910),(898,124826092412252981700476978),(899,819735405523927094),(900,1008886589873487968),(901,63778179613069624986583190),(902,810728206269186100),(903,657604719426961424),(905,38388006855147505152417814),(906,227055929843750),(911,309520071880230201852717957149),(912,138548934582325),(920,34155733495852522252460114),(921,626468995135826796303411855517),(922,104465887043719),(925,1032479775975951629076266516540),(926,14020088513050473963580),(936,37782510954693660795961382),(937,77380587633869427754893516),(938,17181843685),(942,1080968925809049744),(952,1044931882184417413),(953,711649014467035166),(954,16980517093),(957,633902378470239620021729198242),(958,1950092727538810912),(968,572019281593294930),(969,12654921346511333376068),(970,4685981954812272066622),(972,534855084039823469914153320502),(974,1720497661725851761),(975,1026919682966593668),(976,633901773896631326170330546338),(977,77077654900915705845399702),(978,123314344747336099095494722),(980,38388006882171852031696951),(982,9445746396616225054880),(984,287233524912174886024647409672),(986,9335038908376978964676),(987,100617260703879),(990,16980517033),(992,187473511243814),(994,31435797966662248050491433),(997,95668787273879),(998,1148538315999994054),(999,1720444884227964959),(1002,104465886789671),(1003,2576168112700238546999185020272672),(1004,2535588435190149223542019976560672),(1006,1720444884832100446),(1021,1491011),(1022,1080962875139153972),(1033,1144039658134085701),(1035,98966516506685),(1037,63777589254200074196631684),(1039,824257697989820468),(1040,1013431976379072695),(1041,126035128867289459990429732),(1042,262468981064678267941168398340),(1044,257520848017082022251299340296),(1046,17181630677),(1048,1153061709319749822),(1084,1540284405183602770),(1085,12618009843965539008591),(1087,104465887043734),(1088,14093884498194169839678),(1089,14093884498192558907423),(1090,103367511432038939215175702),(1091,7708157486397560813708492415868996),(1092,3416421),(1093,2353039321721917269672125079879748),(1094,3383639),(1095,2810185),(1096,3416445),(1097,3121505),(1098,2535603292888878138225496202870816),(1099,14093884496544902553662),(1100,1153061708313116883),(1101,140204713017564),(1102,1531287651155107925),(1103,1148536666665402527),(1104,14020097521899197399100),(1105,3383679),(1106,3137917),(1107,15200639582677662056516),(1108,1724912746170286112),(1109,3121521),(1110,2535603292889062664220725840937040),(1111,8707854093673433104436),(1112,1013428674085699720),(1113,13208400242012188352582),(1114,2810197),(1115,3121473),(1116,12950091770787864870978),(1117,1153061709319733436),(1118,2892119),(1119,2576168112700718175857000131002400),(1120,314473646385385897519372435488),(1121,12654988900505743933508),(1122,534844504167757660019835174942),(1123,9408807840582936551569),(1124,1148518521434792086),(1125,17114734808),(1126,107598678058756989319151652),(1127,1148518522240098454),(1128,3416405),(1129,2892117),(1130,2393564522011669832017055712854048),(1131,240188780625111996147993804832),(1132,2629941),(1133,15827743316089871400992),(1134,14130642861308592652320),(1135,3449173),(1136,15348127969073642995744),(1137,1153061709319864508),(1138,6863004042621361627236),(1139,1720444884831944759),(1140,38387564160297588515799072),(1141,3121511),(1142,5637570588),(1143,88521222553630),(1144,8191070527389791600782),(1145,20771540461079818391526989170834178108),(1146,14130714927699797540944),(1147,3023207),(1148,13208400238713250701350),(1149,100061195714612),(1150,138546787287092),(1151,139646433132596),(1152,13171484234767120597040),(1153,131948912214068),(1154,15200554017583478210592),(1155,262470492037476332793191841836),(1156,5192923331759285186911614091829302),(1157,1053947328648847525),(1158,12101532535099063042056),(1159,103065206253218178899132484),(1160,287233524912201908172167462948),(1161,12581116358017210253344),(1162,855784546259771542),(1163,3514709),(1164,17114833128),(1165,88521222914078),(1166,127554691555464),(1167,8302007728899599098006),(1168,3383655),(1169,2941285),(1170,14093884494344469831742),(1171,116010759012502),(1172,2576175540341064627155385100779568),(1173,1031421083033845924),(1174,83021986971678),(1175,954846142989500446),(1176,10939973686),(1177,1135007172124975158),(1178,1143997327339405366),(1179,3121509),(1180,37782326460230224746799133),(1181,1135023662652203097),(1182,954862083559333940),(1183,71335183664443397564563540),(1184,954863183070961718),(1185,2535588436701454094533093818335264),(1186,116560447045685),(1187,1157557609613475924),(1188,116559507521589),(1189,3514711),(1190,1900633),(1191,3449175),(1192,3137879),(1193,115759001083088888255889478),(1194,3449161),(1195,63473212927221098099327446318045315116),(1196,257520848017082022251433558024),(1197,257520848090868998546271764488),(1198,1153061709319880926),(1199,15369699497),(1200,623994323983129723818510745796),(1201,8744801622820511883400),(1202,1013428124396994696),(1203,9335106447525834768546),(1204,15827743316089602965536),(1205,1148548761762906291),(1206,15385147574505182036028),(1207,2535603292888472296343975930331168),(1208,2535603292888472287334577115463712),(1209,140200014921887),(1210,103366375415972),(1211,103367843486943064869191750),(1212,2793801),(1213,12581147881015041638468),(1214,13134644792564009181252),(1215,1657386792460812336),(1216,628940642055360348704992313486),(1217,8633900483645847994530),(1218,13614228611633798234150),(1219,103366625961301253502320695),(1220,8855464076159572877366),(1221,12987016787981905887264),(1222,314466089676631061457074176029),(1223,14020088513050675388461),(1224,3514697),(1225,106389641527148872540094481),(1226,102762974766782726271574098),(1227,3121493),(1228,4706086072895540145821421006422101),(1229,940937193163764738970788470844),(1230,810727104274112564),(1231,13208400242012188328023),(1232,129204898652212),(1233,13208400242012188352599),(1234,99136086609457797749088264),(1235,1031427681043259565),(1236,17114734824),(1237,309521886338924840862032855069),(1238,14056941452306894463058),(1239,107598936367221066481573956),(1240,131956697014313),(1241,4685981954812339216466),(1242,14020088509750529646652),(1243,1026940575633997924),(1244,3023201),(1245,2292179711696774792755625400336416),(1246,257520848017082022251433852960),(1247,34155881083315910609518624),(1248,99136086627472197265522758),(1249,1157550457016516708),(1250,141304357945456),(1251,141295700902000),(1252,287231408812343685460319797277),(1253,2924873),(1254,250093207781369743351489265696),(1255,16980517096),(1256,3481929),(1257,12138480066441876488260),(1258,1878109352683569237),(1259,9335097462319832473764),(1260,871582331064902023170623119392),(1261,841834289141892124979080306756),(1262,1153061709319880894),(1263,12618144956902162473030),(1264,6715317457704702353462),(1265,15200554017583746711584),(1266,15571017941),(1267,14020088513050675347509),(1268,1711436586065690677),(1269,9408965508355497320607),(1270,972895731106103391),(1271,12654975394655268175904),(1272,240188780625143531241661005846),(1273,30528956037006435637960786),(1274,633902378470221580884208165026),(1275,8265136760400524206236),(1276,139650191917182),(1277,117659959361622),(1278,138549740404789),(1279,117659019165749),(1280,9297861642867715055701),(1281,1900759),(1282,11806425148020893155345),(1283,1900757),(1284,572025878663061589),(1285,139650191573045),(1286,138550679928885),(1287,29319661241973535297241117),(1288,972864940753952904),(1289,1148557008368713906),(1290,140200014946463),(1291,114852565098911132782731356),(1292,999917878962200726),(1293,12654903335411828588624),(1294,948300457841202021045948170271),(1295,15348200029416728494112),(1296,131953610063925),(1297,127555429105716),(1298,100067638149161),(1299,129359674934286682879205468),(1300,38388006967749042185682992),(1301,999919528296767638),(1302,1900769),(1303,2535588435190296797494609988698172),(1304,1044961022799282285),(1305,6494006103054195196039),(1306,104465887019167),(1307,4612235505416387600413),(1308,113260906135695),(1309,13208400242012188205126),(1310,12544348983853429989405),(1311,17114603735),(1312,62870636662092569238446216),(1313,38387896287284599928373328),(1314,12544348968460132958237),(1315,2150128559605231334346751075393563),(1316,3137893),(1317,314470926191642825358326612016),(1318,3137895),(1319,17181712597),(1320,139650795937950),(1321,10846928735012546469897),(1322,13171538285660035973180),(1323,103366375415941),(1324,1013430327178879174),(1325,972895730301067411),(1326,107606942200102011533959204),(1327,292188911588520834529724375062),(1328,12138489082438096568358),(1329,12544240882069076066372),(1330,309521886338902319565160202300),(1331,309521886338884303517181771805),(1332,4686035993059863969821),(1333,38387490355314592152240172),(1334,1044935730206638215),(1335,2941269),(1336,109413689344135),(1337,7969961829223414251688),(1338,7261949424761318250180885942419494),(1339,12654934857309208739848),(1340,2576175540340474259280834415018016),(1341,13134590744420476936269),(1342,972869339471593607),(1343,633902377769191254640641196191),(1344,522468140149022742),(1345,2535603292889062655211326757535792),(1346,13023824702788266934294),(1347,13171484235866900856880),(1348,13208422764408774393926),(1349,140204713033950),(1350,102767107193252801845829684),(1351,118209782243382),(1352,314472436869243447634991497248),(1353,963869282277171252),(1354,14429905059),(1355,100617259638807),(1356,1080980467325198420),(1357,131955757547591),(1358,124807187701924),(1359,62870636594538024132477063),(1360,1720444884831887391),(1361,76775202085084813036077206),(1362,454911946580967460),(1363,9445881522744773197999),(1364,100617462079638),(1365,13208400242012188352550),(1366,287233524432528012161021673480),(1367,1135032458745126981),(1368,100616455241791),(1369,100615380787239),(1370,9482639886412911132808),(1371,1720444884832100414),(1372,1144052859925168341),(1373,102763306749625409194074141),(1374,12618104422856315822162),(1375,8560320698772593418404),(1376,2097377),(1377,38388006850629059836379167),(1378,102762974748767778006278212),(1379,4686035993059998212125),(1380,106390158035981287140532256),(1382,1153060607593251003),(1383,100616455241875),(1384,999917878961823879),(1385,435807185773826451725500874887),(1386,115457101795695840444506143),(1387,999917878961578119),(1388,13245334269154263154750),(1389,2097365),(1390,14020097521898996146236),(1391,940910600596194861120471334972),(1392,13134604257418583777348),(1393,8892344050210917433480),(1395,1720444884563615838),(1396,881448370657337264750505599044),(1397,9408974489713611079710),(1398,9371954918370355814558),(1399,108312969494662),(1400,124826092412252981901803570),(1401,32519705027659348935003224510071125509804759826468),(1402,14094172729670101811294),(1403,972895730300797023),(1404,12986944728738331992096),(1405,972895727079120967),(1406,13134604256868827963460),(1407,14093884494345342009403),(1409,6896643251099011530385376156500050),(1410,115154464449364470646194244),(1411,15348222551263558549542),(1412,999917878961684551),(1413,2576175539736011349473519827648544),(1414,122408425186410819356295234),(1415,119688342092277903713206338),(1416,14093884496544365264951),(1417,1148536114761867423),(1418,140204713017532),(1419,631425893227737713322426171554),(1420,972895730301067430),(1421,106390084249006641569333277),(1422,12617949347),(1423,9297978721614351212598),(1424,8458074323888559693652228924153924),(1425,13208337185018053320745),(1426,2292179711696774801765023678332960),(1427,13023923784179159572562),(1428,287231409033736143941413781536),(1429,9445881521099331322062),(1430,9445881522748598763726),(1432,140203907678424),(1433,1144052859925168344),(1435,13134644787616005505101),(1437,13208400238713250652239),(1438,12101960385859823468612),(1440,2097367),(1441,12986944728738331623441),(1442,314474553190503138225203937360),(1443,3579060210201847570461),(1444,115759148765143262890180658),(1445,77380661420845721116459182),(1446,16980386008),(1447,14130768977492731273276),(1449,118757927297159),(1450,17114603736),(1451,17114734821),(1452,1044961020786016365),(1453,100617462005910),(1454,2072801),(1455,29319919509905216215711766),(1456,2393564522011669832017055712854047),(1457,1715941285406056510),(1459,15385107023414757572676),(1460,15385039469420347015236),(1461,1720497661725851703),(1462,2089185),(1463,1589821251902939204),(1464,824256598411124871),(1465,7969817696441608618119),(1468,1720444884227989535),(1469,309519165813126866775161995317),(1470,12544240884268300673106),(1471,1589824001084678226),(1472,2292184663456931934276724996833312),(1473,2393564522011669832017055712542742),(1474,292183169190877665041144496160),(1475,2353026940507877405001654930653252),(1476,7969961830873688367239),(1477,1531279405153484885),(1478,13134604260167631282212),(1479,990910679573217413),(1481,8191327264458147479686),(1482,128452537753126954752147526),(1484,12987079838376353505309),(1486,140202162692255),(1488,972895731106570390),(1490,115758927359171785233547332),(1491,5152286703870782334873201594843286),(1492,140204712902846),(1494,12986944728738600517663),(1495,118757323243553),(1496,1769577),(1497,1720444885033271351),(1501,17114661089),(1502,999917878962176135),(1503,1720444884227964983),(1504,122060220833927),(1506,13208620922791975993414),(1507,132506722246872),(1508,76473118411324070242320516),(1509,7969961829224420794503),(1510,13826056359),(1511,17181843625),(1512,17181745321),(1514,7969961818228297883798),(1517,2097257),(1519,12987449133546267705432),(1520,1130525566757953671),(1522,1657386792662138897),(1523,999919528296767623),(1525,132506252411049),(1527,13577312605488242360361),(1528,14020088509751603462197),(1529,15790975940827720417333),(1534,314470019017617729175188652064)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753261,get4 s2753261 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753261 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x152c0b489d9120d 0x1b4404e850510c2 0x2a6447485490d16 0x249430384ff09fa) (w 0x6c26482510baa 0x18142bf858904ee 0xb0c0e282ef08d6 0xe9446b41f98272)) (q (w 0x20f2111c5c707f6 0x19c42e14365882a 0x7e411185c7082a 0xb0c09c846b1102) (w 0xccc4ef41f9838a 0xf4c1e58b030ccf 0x199c425466b87f6 0xf4c33589cf081e))) (q (q (w 0x1a1444683fb11ae 0x171c177868711a2 0x18142bf88810c76 0x5a453542238446) (w 0x235c57c83a510c2 0x100c177868b0da2 0x7e411184ff09fa 0x17544928607038a)) (q (w 0x6c2648251013a 0x15fc2c4813904ee 0x716161846b0c0a 0x198a0fcc2770035) (w 0x2e9c0aa42238c5e 0x21e442544c98786 0x19a22c4c5c7081e 0x2e3c03d462f882a)))) (q (q (q (w 0x199e1c684490662 0x6d20e2c5b30389 0x1ce4334c18900d2 0x201429f82211556) (w 0x139427f84fd1016 0x2504200880113ca 0x6fa335c2110b66 0xe94034880b09fe)) (q (w 0x19ac09b84a70e72 0x19ae108813908d6 0x2032337c3c71015 0x19bc3ff8439139e) (w 0x129c1d2880b09fe 0x2002337c46b0946 0x1a1e4a0840113ca 0x12f40ad8335098d))) (q (q (w 0x202c40287e78b5e 0x1a1c27284ff09fa 0x222433581650cde 0x1b4439286e70e46) (w 0x7e413982ef0e52 0xb0c0e2872b0d1a 0x22243f3466b8272 0x19be39286e70e46)) (q (w 0x2cc054807b15dd 0x20b40708b8f07b2 0x10a442288370786 0x127c1d2866f094a) (w 0xfec27287290da2 0x19be0b284010806 0x189c26483030f69 0xf0c41680e1098e))))) (q (q (q (q (w 0x212c41e85af097a 0x17fc0b2866f10c2 0x13943918889093e 0x19be200840307f6) (w 0x13241fa80b30ccd 0x20b4070862702aa 0x13fc425883d0786 0xd1403d83568ccf)) (q (w 0x3840598b8f0992 0x132656d8a950786 0x1d04334c6691555 0x19a439f4687908a) (w 0x10a434384c9106e 0xe94110853f094a 0x10042d9866f0cce 0x127c2ff83fb0806))) (q (q (w 0x1ca436887250dce 0x13f427f84e50422 0xc2431a84c28993 0x54a334c45f0872) (w 0x6d41ec863502ca 0x21e40c483b7077e 0x12f410886670dfe 0x189c2f084fd10c2)) (q (w 0x13fc24f883d15b6 0x16bc25e866906ca 0xe943a4886100d2 0x2be409b8429072e) (w 0x17fc26484a3094e 0x1c8c444846b0222 0x1b4439286e7129e 0x19ac04e82ef0e52)))) (q (q (q (w 0x7e427e84ff09ca 0xb0c0e2872b0d1a 0x253425141378272 0x10ec052876c82a7) (w 0x212a264c83f0d52 0x16262c4883d0772 0x273c2e3840f074a 0x6f40ca8a070992)) (q (w 0x103c2c444c98422 0x12f433445898b8e 0x218c2d8839709d2 0xe942c489cf107e) (w 0x22240df84c902fa 0x54c04e8725129e 0x129c57c8a070e46 0x4dc23587290da2))) (q (q (w 0xbbc10881f90cd6 0xb0c0e2872b0d1a 0xe9c3a544c98272 0xe9c1d287488b13) (w 0x1a42c489cf0c6b 0x1ca436884a70992 0x7140fc813708d6 0xe4c51c44c98272)) (q (w 0x1a40a581bd012a 0xe9c41e873f0aee 0x17943af85130ab6 0x16ac2e681330872) (w 0x54c25383950992 0x1b44177821103f2 0x11ac39188910e52 0x1a3409b8a070222)))))) (q (q (q (q (q (w 0x4e416181c50e56 0x972099c137129a 0x54e07081378786 0x9ba0e2c5530aed) (w 0x17ec399859d0322 0x7bc0f385768727 0x14fc273800283cf 0x1a407d44c9897a)) (q (w 0x2f3c43945538296 0x198432b818e8ab7 0x15de2058b4c831f 0x158a330c3a51495) (w 0x2da43724667874a 0x16e44d183090cd3 0x19be03180fa8cd7 0x1c22343c4bd1221))) (q (q (w 0x215400a800b0022 0x1ed631883468e67 0x1f9e1cb831f0679 0x6da43ec13f1635) (w 0x28ba014c1bd0052 0x38450c48e98b4e 0x6060c084d89223 0x27660e381d1055d)) (q (w 0x2796230845b0d45 0x260a492c5b51249 0x9c413689838322 0x9c44c187a29433) (w 0x28be16786169307 0x2eb2525c3050f69 0xcc2694acb8872 0x143c285834f09a2)))) (q (q (q (w 0x164e06585928067 0x3ea3d4c4630f51 0x14544794ae58136 0x23ce2d8829d088a) (w 0x24a244bc5cd112d 0x11c453549298a7e 0x1a0a577c6031102 0x2c0657280fb01be)) (q (w 0x2c0e5e083c31725 0x241a584cb0909c5 0x2dc5804b1b8a3a 0x9ac3e5826c9603) (w 0x2cbe191833c8f97 0x114643684510ed1 0x17d259ac031062d 0x41a59cc50b0a22))) (q (q (w 0x12e006804f0096 0x29f2027c1a90035 0xecc2b94a7d809a 0x3ea59fc8550c4a) (w 0xb5c3c44b5181c2 0x144422c84650c2e 0x29417e4b658a1a 0x23942694b69815e)) (q (w 0x142c0eb81d310be 0x2c43b448e58a1e 0x2dde49383f296eb 0x11425c8c0d904e1) (w 0x14441448293052a 0x144409344518a16 0xe945ca41278a1a 0x18745be88690d66))))) (q (q (q (q (w 0x2e42472c5c311ca 0x235409c878905ae 0x1fcc139880916ca 0x16e41dc832311ca) (w 0x103c41d88490872 0x21b45dd8855140e 0x23962e383fb1232 0xb9443489cf10d9)) (q (w 0x21241dc83230f22 0x21c4503840f1076 0x105c42a479191ca 0x28c13747918f22) (w 0x3a413840a38482 0x2d9659c886c91cb 0x171a494c4e71251 0x36416f47918f22))) (q (q (w 0x95c05882b0972b 0x2e6e0eb81cd172f 0x2ce42b9842917bd 0x223443686c90c42) (w 0xee4191887905ca 0x103c41d884908c6 0xfec285850d082a 0x171c0e981cd046a)) (q (w 0x142c2868b3f0f22 0x7343c882350466 0x38424d423383a6 0x15ce1ac835501b2) (w 0x2d9253ac32314e9 0x21c259fc4290872 0x1e4411a82331352 0x126a119c1d3039a)))) (q (q (q (w 0xd641aa82d71682 0x1434288860f0c22 0x2d9613a88088f23 0x1a0a3c8c49f0f22) (w 0x1da403a8b9f814a 0x4841978053027e 0x4e43c488c7023e 0x18440d987bb025a)) (q (w 0x8dc28685110c1e 0x13fc1da81cd03a6 0x1e443ed849f069e 0x1712029c3550466) (w 0x1454436407587f6 0x1bf458a8565023f 0x129c46b86cf0512 0x11641d2805300ea))) (q (q (w 0x184430788690566 0x1f6c27e84ff10be 0x142c28685110f22 0x14e11984e50422) (w 0x13f430c811f10bd 0x114405e87f2823f 0x1a343b4883b05de 0x26ec38184410872)) (q (w 0x186408f886d0aca 0x21a42728211074a 0x8cc0298571046a 0x1da205ec1d3039a) (w 0x1a340a582ef0532 0x212441d87031602 0xe9420084030aca 0x84430c811f10da))))))) (q (q (q (q (q (q (w 0x6cc11b886909ca 0x74c0e68571046a 0x8cc02980bd07f6 0x4860578682817b) (w 0x23c2197cae516a6 0x24408781230c1a 0x294090808101ae 0x4fc3c48769076a)) (q (w 0xd541a7812d0272 0x16fc197410f893e 0x8dc0a582350366 0x74c11980530ae2) (w 0x15cc30b4121839a 0x1e2415d880904e2 0x127c28685110242 0x6cc08780bd0566))) (q (q (w 0x7340e98237046a 0x48611980530ae2 0x21b422c84411649 0xe9430c811f0c2e) (w 0x1394108850d0a22 0x43c05e82b310d2 0x74c11b82350366 0x8cc0298571039a)) (q (w 0x2152029c1210ed2 0xf8205ec0530c3e 0xee419183090f26 0x13f441d885f07fe) (w 0x21242dc804f149e 0x2f4093860f08b2 0x1434288805310aa 0x2b6c05140538466)))) (q (q (q (w 0xf6c2b881f90fe6 0x73411a82751012 0x28e3ed823303a6 0x28c05ecb411091) (w 0x74c0e682350ae2 0x239440440a38466 0xacc16182bd0f12 0xffc1dc89948243)) (q (w 0x49e225883b0b5a 0x21b43118b390852 0x199c2af88550a2a 0x1b9449088d10dee) (w 0x16cc2728211133e 0x14fc27e885f097a 0x8cc05184ff10d2 0xfda0d9c05310e2))) (q (q (w 0x56c18e840f01b6 0x116423589210f12 0x215433386610dee 0x484494886d0aee) (w 0x21a429f81b31092 0x28c27e84ff10be 0x16cc11984e50422 0x2e22029c05310e2)) (q (w 0x28e0cd819900a2 0x29d2028c0511795 0x134a0d9c88d1242 0x143c28581af0356) (w 0x150c48341ab80a6 0x14c0d78a028467 0x14c0d785c68897 0xc2433486fe88a3))))) (q (q (q (q (w 0xfec0d5885f0ae7 0x112c42483b908a2 0x6bc0c48a071076 0x6be0fc81ab80a6) (w 0xf22225c4f10f89 0x144412085a51682 0x6bc3f981990a1e 0x74c0d5819b001a)) (q (w 0x11461e5835900a6 0xf2422885711405 0x6bc3f982410b4a 0x143c1ac85110796) (w 0x66c00681cd046a 0x14c0e981ab0332 0x8d42b88a0680a7 0x74c029883b039a))) (q (q (w 0x101c05141998356 0x20ec0cc8ada8147 0x286c4c3405380a6 0x217c44789c08333) (w 0xcc1d2832310f2 0x21a441d83b907fa 0x280c42484630c42 0x188c42a861910e2)) (q (w 0x267a0d5ca070b86 0x2304364858b1242 0x16cc1d284ed094e 0x1a520d7c4630a7e) (w 0x270428a83090d1e 0xe9419184ed10be 0x280c1fd88490066 0x170c30e88690b8e)))) (q (q (q (w 0x21b4503883b0872 0x282441d40338356 0x21240d5886d140e 0xce01988711406) (w 0xce0198a2d10a9 0xe9419180c313e1 0x114656d883a8357 0x1da2334c65d0985)) (q (w 0x110441d868f8166 0x267a3c9c4390f23 0x253c37388790b22 0x16cc23186010e4a) (w 0x212419189c08c03 0x217c56d8b411076 0xcc27f886909fa 0xe9425086cd12aa))) (q (q (w 0x11641fd84ab10aa 0x21a41aa8b2b0dea 0x17d4214803309fe 0x1282255c5110a16) (w 0x1eee1d2840108c6 0x1b443dd812710a9 0x268c37286eb11a2 0x2f429f85b30852)) (q (w 0x14442fa84ab10e2 0x13f442f84e50a16 0x2f601984ff10d2 0xe9403a8b3f0941) (w 0xd542888b2b08b2 0xc2426186df0da2 0x21a428a8adb1076 0x21b42d384e509fe)))))) (q (q (q (q (q (w 0x13f442f84bd017a 0x2db442a40758066 0xb8c55b407580ea 0x1bdc393873d0abe) (w 0x1b9449086e91122 0x49e2e6853f0a2a 0x20ec44b83091749 0x21240c4882d0242)) (q (w 0x14fc09389a31556 0x145403a88710b66 0x139405e886d0b4e 0x217c25e84ff10d2) (w 0x43a03ac03309fa 0x2f60a0874700d2 0x1f6414a80b90fe5 0xcf2087c401074a))) (q (q (w 0x1a3a171c4c31396 0x20ec08784ab8882 0x100405e82e30612 0x12f43ed84e50646) (w 0x217c2d38869074a 0xf640598456821f 0x22242618303111f 0x2c0c22c84a70d96)) (q (w 0xd641aa834f0786 0x215425e803309ca 0x23821a7c86d0b4e 0x20ec18484391642) (w 0x21b401984e5069e 0x2f121a7c855074a 0x5940da83350b0a 0x248403484c30bc6)))) (q (q (q (w 0x1d1c44488911046 0x129411086cb0d92 0xe9425e8053164a 0x2c0c22c84ab0b4e) (w 0x2f41a784031076 0x2154436810f1092 0xd5430f86f5023e 0x21a427e885f09ca)) (q (w 0x1f6c03a85bf09fe 0x1a419740bd8066 0x4fc3a387890ed2 0x43e09681410272) (w 0x48208fc401035d 0x228c55586070312 0x16cc25386c91242 0x56c34d89c0835f))) (q (q (w 0x20ec06d83f7063a 0x11642358b030f12 0x217c2728355035e 0x21241d2853f09fa) (w 0x21542df810f023e 0x1d405e88710c46 0xcc3ed84ff10d2 0x1ec05c8248835f)) (q (w 0xfd41a28331000e 0x2cc2d2849d01b6 0x100c41d83c31606 0x43c08f8849035e) (w 0x75c288862310aa 0x21a4287835906aa 0x1f6c03a85bf09fe 0x1d605e88710066))))) (q (q (q (q (w 0x1bf426183330ab9 0x225c39187271112 0x2aac42481890242 0x1454093815b1346) (w 0x14fc03a886d0b4e 0x12f405e88710b66 0x13f427f885f10d2 0x1d601984e50fb6)) (q (w 0x183c24d82d716c9 0xd5428685110c22 0x1ee24f807506b2 0x1b2444689df08a1) (w 0x128459f8450817b 0x1ec4388463017a 0x14342bc83950802 0x212419180530a16))) (q (q (w 0x13c42a405390d2 0x1d40cf805300f7 0x6143f940539682 0x67c0e68289052a) (w 0x21b401984f900ea 0x2f643480530c42 0x21c419182e50f21 0x2154310886d0c3a)) (q (w 0x43e43480530c4a 0x43c4b7813f0d1d 0x9d441d8809017a 0xc8c231840105ca) (w 0x1734312885500ea 0x21b42d3861d10e2 0x13e442f80530c42 0x1da205ec03310d2)))) (q (q (q (w 0x11c43e8b010286 0x1ca41fa86d10662 0x116424e860501b6 0xf0c0518b030242) (w 0x67c1ac835503a6 0x189442a85bf00ea 0x21c42e680330b66 0x14c310886d0c3a)) (q (w 0x43e05e884910d2 0x61621c8b6f0945 0xcc453882dd0095 0x36c1f983f70b46) (w 0x74c22c846b0f12 0x21c41ac835503ae 0xd1435e86828097 0x1d1c3c48b5301b6))) (q (q (w 0x16fc09681410272 0x14c31288550066 0x6be05e884910d2 0x43c41d83090309) (w 0x188443684f910be 0x215405e88490096 0x14c2df861d0c4a 0x43e0d7803310d2)) (q (w 0x62c08e82711011 0xcc402384e11602 0x1c941fa86e7063a 0x48424e860501b6) (w 0x20ec1e180a31606 0x2124025810f0806 0x21b42d985cd017a 0x1894310887110aa)))))))) (q (q (q (q (q (q (q (w 0x12f402985bf0c3a 0x74c43484f910be 0xcc272835906aa 0x2e42029c075033e) (w 0xa2446b40a38566 0x2a2c47182b308b2 0x142c286861913ba 0x14c1d28075043a)) (q (w 0xa640c18768817b 0x17745cd82b311ae 0x9dc40487f30482 0x67c0e981cd04ea) (w 0x14c1d28075043a 0x12a2087c0bd10da 0x48634586d10f26 0x9dc14c8b750fe5))) (q (q (w 0x185c159812105de 0x2f4436810f08b2 0x1d410e850d0a22 0x202205ec053074a) (w 0x169413a82771342 0x100441d88490786 0x144405e810f8806 0x66a05ec0750a1e)) (q (w 0x184446485bf14fa 0x143428882d701b2 0x1d40cf803303a6 0x4b409c878916ca) (w 0x25a205ec075017a 0x199c20787010096 0x139408f853f1092 0xe9403a821d0066)))) (q (q (q (w 0x12e05e887100a6 0x48628c8517120d 0x143c288810f0095 0x1af45cf404b80ea) (w 0x4b420780db16a6 0x4e43c481410e8e 0x43e025813f0ed2 0x20240d980d90fa9)) (q (w 0x198413a86f70566 0xcc272853f0cce 0x1e240298075043a 0x118c2da804b0272) (w 0x2f4438810f1092 0x12e4cb8b7c8067 0x254c3ee40538bc6 0x1b9c4cf40bd8b66))) (q (q (w 0x1f7405e87250b22 0x43e191853f0b66 0x1d40cf803300f5 0x1d618483d28067) (w 0x159203dc2b715fd 0x17343ee4183843a 0x6be11e8628830b 0x198a0e6c4370951)) (q (w 0x2ada0e9c2c1056e 0x8f629f81d79512 0x149216ec18911f1 0x162c26e432f9592) (w 0xd5629f87dd069f 0x13721acc0cd0c55 0x12820fdc1fb03fe 0xc2446641ff874a))))) (q (q (q (q (w 0xe041bb856288a3 0xcae19583e686ef 0x126e1878ae90799 0x1792255c5210bc9) (w 0x14fc33a450b8ba2 0x143e2ae88668a1b 0x12aa288c2210ac9 0x57c36e4297852e)) (q (w 0x12ae019824104de 0x1ed2292c28f0a15 0x1dba2bcc30b063e 0xdf42ae45dd8162) (w 0x175456a437586ea 0x110c21886a286fb 0xd1c1b185648c1f 0x57c13543638742))) (q (q (w 0x62c27143a182c2 0x76601981d88d07 0x15b2041c0330105 0xcc1b5456d8066) (w 0xa9601982a486d7 0x2582150c0330541 0xcc485468f8066 0xb3e01982ce8d37)) (q (w 0x29fa3a3c03312cd 0xcc4fa47698066 0x1b7601986dc8f13 0x2a3c8c0330f45) (w 0xcc008400b8066 0x5601980148023 0x8223c9c033162d 0xcc3d042098066)))) (q (q (q (w 0x1dee019877a8f43 0xe4a3d1c0331431 0xcc51743938066 0xce01989828fab) (w 0x1aa23edc23f0e09 0x17443ed47f381a2 0x2026005870c8fb7 0x1dba411c0e704e1)) (q (w 0x20ee3ac874f142a 0x1d8a15cc2b90cc5 0x2fba331c7ed0162 0x5435448498a7e) (w 0x217e4688b7c90ab 0x2022434c8b50d89 0x1362404c0150022 0x21b627d81770a56))) (q (q (w 0x21c606c82d70065 0xb5c467859d0c25 0xb640ec48b581b2 0x2240928128918f) (w 0xf433b408981ae 0x86428c8564807b 0x2c0088854824b 0x13ec29484d890ab)) (q (w 0x14a625e84c689f7 0x1852466c20f0251 0x334195461585b2 0x50c0a3872c8657) (w 0x1d3c0a5872e91af 0x2c43b6472f91ae 0x199606e866491cb 0x23c605280af0e11)))))) (q (q (q (q (q (w 0x23e6113822d03b1 0x41e2a88353020d 0x5ec4ba490b841e 0xb4c16681d892c3) (w 0x259e25e867685a7 0xca4b4c97b07a5 0x4400b4033859e 0x2d2a4bdc00b002a)) (q (w 0x233c45a859d092e 0x10ec3b7449785ae 0x208e0ca88229307 0xaa43a382d31229) (w 0x24561858a4a8553 0x2e42154c2a912c1 0x162c55b499585a6 0x234425e849a9343))) (q (q (w 0x14ec0ec449b9112 0x13ec3e1453b85a6 0x151c2af44fb82ba 0x183e315860e9397) (w 0x27d61918a7707c1 0x137227dc4fb0f7d 0x286628385050312 0x207a50dcb5d0fed)) (q (w 0x13f45dd4a2f815e 0x29d64af87ee9497 0xb3a53bc9b90ac5 0x29fe13581b503d2) (w 0x3740698b5d0d51 0x1db45cc88589593 0x1c944a78abc95ab 0x2e6421d8b2695d3)))) (q (q (q (w 0xa645334b018772 0x188c42a4a678b9a 0x17145808a670e66 0x5c1ab834b06a2) (w 0xee406e80b501e2 0xe8258bc0b10136 0x2c5c0e781d5172a 0x2d7442a4b178bfe)) (q (w 0xd445808a670e66 0x29c00b83570696 0x2f3a42ac3b9016a 0x29342714b258c4a) (w 0x215259cc53f112e 0x2c5c137815f032a 0x1aaa42ac0b10482 0x90405a80ef14fe))) (q (q (w 0xb3a077c2550136 0x295c4ba86ab02e6 0x26c120826b01de 0x1aa42228a8081df) (w 0x1d1c05a8a7f802e 0x3bc0c8809b0186 0x29fa077c0b110aa 0x1aac18082ff1426)) (q (w 0x30c12080ef14ae 0x3be05888550136 0x2c7415880f10de9 0x3bc0e481d50f8e) (w 0x3be42a80b101ba 0x24e435685cb15e1 0x135c2d289b70b72 0xbec3548445148a))))) (q (q (q (q (w 0xc041ab834b06a2 0x57c1dc881b002e 0x29c05a826f032a 0x9fc3a381d903e2) (w 0x9bc0af828904aa 0x7c6120887f1552 0xcc0ec80a10d55 0x25d44b08173097e)) (q (w 0x57c0ca81f114ae 0x3bc43f8aa904de 0x28612080b110aa 0x1fb41e98a4b0cd9) (w 0x186445d40ef91a2 0x135e0508a2e83e3 0x1ddc34b847715d1 0x1e561dc87949037))) (q (q (w 0x1fd43ca8b5d0fd9 0x1fb23cac2b30f7a 0x18c17280fb082e 0x2bc0a1870d0646) (w 0x22ee50e869690ab 0x1e543fb88551035 0x9bc12383b90b6a 0x1e5626b82710142)) (q (w 0x22bc3fb85331519 0x1aec214843911a2 0x119443c813911aa 0x16e41918b6d0fda) (w 0x23243bb87f90772 0x1e543fc881b8066 0x1e5626b80a10f2e 0x1f063f787c11519)))) (q (q (q (w 0xb9427e8a2d0fd9 0x2840c483230f82 0x188c4ef87ec90ab 0x13f437585c31296) (w 0x62419187c109c6 0x1fdc3de87fd0b72 0x2156050879510aa 0x24e62c584bb1331)) (q (w 0x1ab4490899989c2 0x18643fb843907a2 0x292c0bb85c30fda 0xee419187c109fa) (w 0x1fe401987c18b72 0x135c3ca818910aa 0x56a26bc0a10f2e 0xc8c3f78a8d14de))) (q (q (w 0x2c942e187f509fa 0x299c3f687f70c46 0x206a3cac3b91602 0x1aea40dc7f90f2e) (w 0x2a04362843b01de 0x6243e040ef8772 0x3bc06180331036 0x1d5c3ca87f90f2e)) (q (w 0x287a050c0a109ae 0xffc05040ef91a2 0x1afc374899e8143 0x135e43086c50a7e) (w 0x135c3cac4fd1459 0x135e06183b9164a 0x118c21d813f1705 0x15f41dc876510a2))))))) (q (q (q (q (q (q (w 0x3c42e347c18b5a 0x135c3e0881b89fa 0x15f42d685810186 0x21cc154878a89af) (w 0x2c9456a42a990c2 0x2adc15484ff139e 0x1ba436887271542 0x57c19184e10dd6)) (q (w 0x21fc13782b30312 0x9042c080b109ae 0x15f42bf85a90b5a 0x270c07885c48553) (w 0x6b44ba44d79036 0x218c4e187470b86 0x3e40df47c182be 0x1d1c15082b103d2))) (q (q (w 0x5ec4b085c704fe 0x9bc0af87c109fa 0x90426b887f1552 0xffc2d685a90552) (w 0xac60bb89d68553 0x1fe42318ae90fb9 0xfec31186190fda 0x13f43fa85c70b86)) (q (w 0xaa43fb87ef0f7a 0x15f42bf85a90b5a 0x1cf2050c3b90142 0x12c45042a99156) (w 0x33a26bc299088a 0x4e45c140cf8282 0x206e06587c188ca 0x2df242ac86907a5)))) (q (q (q (w 0x18456940ef81de 0x26de29f8a8890d3 0x7624e7c2050251 0x1d1c2b48a9d13ae) (w 0x15a60dd81bf0406 0x1c1a4ebc0c71229 0x12c2f34a1381a2 0x2c426b87588097)) (q (w 0x20345b6880f0772 0x18c06b88b0943b 0x1d3c05380b5002e 0x105c1dc828709ae) (w 0x287e27f85c6850f 0x2db420b8a1710ea 0x28be5be89170e36 0x28bc359858b0cd1))) (q (q (w 0x21d4222851516fa 0xee418482870ede 0xa1e20b8beb16da 0xc8c0ad8b670dc9) (w 0x2abc43b88730cd3 0x13041dc80b1050e 0x287420b8beb16da 0xee426b42878142)) (q (w 0x26be4d78a16943b 0x28be260880b1312 0x1d6450e8647101d 0x197438d8a2f0162) (w 0x10e45be86b3122e 0xee440686b51006 0x287614384c10142 0x2bc23d4c4390f51))))) (q (q (q (q (w 0x19742944a2f8472 0x135c3b14a4b8d66 0x26ba26bc3b90f52 0x1acc48b865d0e36) (w 0x111442b8b7d0a2a 0xc2442d87630c8e 0x29be03186aa935f 0x12c1448a2f04ad)) (q (w 0x2432517cb7d0d5a 0x1484329816f003a 0x130c59b84c7068e 0x67c517858b0b9e) (w 0x1acc32e80a10ff6 0x1a543f383b916fa 0x7618484390c6e 0x5be32382990edd))) (q (q (w 0x12c0b782990ed5 0x59426584c70b16 0x2df4359865d003a 0xee418489af0872) (w 0x16f414380b109ae 0x18c354401d943a 0xee4343416f80ce 0x135e19189688997)) (q (w 0x3ba329c3a50772 0x191c43980ef827e 0x23443658b9910ee 0x2c43b6843b16fa) (w 0xee4143801d10b2 0xa1e39d8672803b 0x6242dc83231331 0x1ab403189210376)))) (q (q (q (w 0x111405a8a450e0e 0x1d6427e817b014e 0x2192339c3b9100a 0x24361dc876514ce) (w 0x21824b4cb6d0f2a 0x1b2c323813f1316 0x29143d488d110ca 0xee43b28851088a)) (q (w 0x1ea453387629317 0x12ec27049998772 0x24840c4856d0646 0x18c35681bb0b86) (w 0xee43b18709148a 0xb740dd49af89fa 0x24216ec6ab00c6 0x136418b837106d2))) (q (q (w 0x7a42f682370a26 0xc040c980490512 0x15b40df81bb153a 0x171c2e180f901ee) (w 0x13f405a80a716ae 0x248438d893905ba 0x10e41e886ad122e 0x262c27e8999135e)) (q (w 0xf2c05380b512d2 0x2c433985bd0772 0x243216ec0a1003a 0xb740bd898b16da) (w 0x7405080b10ce6 0x138425d856c85bb 0xf4435689210b86 0xc8c3ca88590876)))))) (q (q (q (q (q (w 0x6ec0c480b10eda 0x13f40bd80a702de 0xb7440688630b7a 0x7605083b9003a) (w 0xc2c063862b13c9 0xe0c3628987060a 0x1b9437588d11296 0x1aa401a832309c2)) (q (w 0x2c43b6843b016a 0x6ec3ca818910b2 0x13f40bd80a702de 0x16a42d6880d10c6) (w 0xee400e857d0b02 0x19a200ec0a10ff6 0x16b41dc88570612 0x3be21d80ee85bb))) (q (q (w 0x130c3f3815b03c5 0x27443748ac5098e 0x1afc46888890936 0x12f419188790d76) (w 0x118c2d683b90612 0x202a0f1c7fb05ba 0xb763ac880301de 0xee435a86691015)) (q (w 0x1ef40f143718b5a 0x2a2c43a41e38bc2 0xcf429e84590aae 0xc8c4d184c3130e) (w 0x24844e8865d097a 0xf4c35686b3111a 0x16f42d683b90612 0x2c41dc87bd05ba)))) (q (q (q (w 0x275a0f1cb5d03c6 0x21ec362833d08b6 0x16f4195832310f2 0x22344aa82dd8772) (w 0xe9425486c90d9a 0x2144430843b027e 0x2c43b28b5d0f7a 0x126e34687028657)) (q (w 0xcac40244c785de 0x132a0f1c7fb03c6 0x78c00e432b8b5a 0x234c5be41e38142) (w 0xee43b5843b1732 0x437c81248997 0x1eea092c6d71112 0x2f922becb7d11a6))) (q (q (w 0x24742b446698dee 0x14c418b456982f6 0x18c1808bc88a63 0x5ec053856900ce) (w 0x741e581e309fa 0x16b45c3401d87fe 0xcf429e863c83c7 0x2ada31ec3231346)) (q (w 0x1702339c6c512a2 0xc433c45c189fe 0x2bfa018c4d509a6 0x19e62ea823f1692) (w 0x137235ac22b10d1 0x2c6a26ec543031a 0x12f40f147bb8a36 0x145433687ef0772))))) (q (q (q (q (w 0x1fb420b8beb0fea 0xe9416e48698fde 0x67243dc4ff0fea 0x6ec0df88d38406) (w 0x15862b081ba921b 0x154034899d0f61 0xcac0b28560923b 0x1acc4e8887b1242)) (q (w 0xee45be86ad111a 0x247405087fb0fc6 0x21a400e85a90872 0x743fb801d0fde) (w 0x33448a8b668657 0x11cc2368723018e 0xaf405e88970ce6 0x1fe419187f50b9a))) (q (q (w 0xee420b8b6d17d6 0xb722b0c5a90b7a 0x1ab4359888d13a2 0x10e42d483b9079a) (w 0x16a454042dd874a 0x27940cc46738872 0x19cc06380cd0c56 0xc1418584390646)) (q (w 0x2d5c3fa83a505ba 0x15843f687a90ff2 0x1fdc05087e30ff6 0xf320ccc01d0656) (w 0x162c51342dd921e 0x16a41e682dd122e 0x2d740cc432b8a2a 0x1ef45df87f48ac3)))) (q (q (q (w 0x16f4442894b0e52 0x118c0cc80a10fc6 0x18ae00e85610fda 0x2bca339c1410e6d) (w 0x70c0e0816b0b16 0x1ab4451800111ce 0x16b43d28631151a 0x49431580cd018e)) (q (w 0xaf423183a50856 0x16f42b087ed086e 0x1fec00e87ef0fc6 0x1f9a000c3b90142) (w 0x15f2092c37f0d26 0x1ef43fa81250002 0x15843f681990772 0x600e866d0fde))) (q (q (w 0x1fe432386530fe9 0x15843f6866d0002 0x600e87ef0b5a 0x277a092c7750fe9) (w 0x267a0b5c7f90646 0x1ca43ee858b0ffa 0x5ac35f894b0dd2 0x1f8c2de87f908c6)) (q (w 0x13f448c81250aaa 0x1fb40cc80a10002 0x61ff801d0ac2 0x245c2c5871b0bc5) (w 0x147c18783cd05ba 0x11d4307401d8b5a 0x5ae18b868e8143 0x6665e78ac110ad))))))))) (q (q (q (q (q (q (q (q (w 0x70642b8b6d10e9 0x21520e1c30905b9 0xffc2d882dd8772 0x16c45b3430f8612) (w 0x6ec0b2868686ff 0xd0437f80550312 0xc8c1bf86950dca 0xffc00085b10772)) (q (w 0x245c5f944758612 0x15862d88abb088a 0x1d22bec30f0001 0x1c5c46f85b10772) (w 0x18ae18481e28c1f 0x279c2c585150772 0x145400085b10c1e 0x29403186c68ca7))) (q (q (w 0x53405780d901f6 0x1c8c46880748d0f 0x1dac343878b1542 0x105c2d883b914ce) (w 0x1cf203ac8751442 0x183e00082950c1e 0x1d2343c2151395 0x18aa03ac0010c1e)) (q (w 0x162c2e688750a2a 0x189430f83b900ea 0x1b6c40984c280eb 0x14fc335460f8e2e) (w 0x1fca335c8770772 0xc8c0ad47a581ae 0x189433588728fe7 0x1a9203ac61f00ea)))) (q (q (q (w 0x36405288b100c6 0xf82335c0af0f0a 0x23444a783d30af2 0x1c8c39284430862) (w 0x192c23b80c50192 0x105c3358aa10e26 0x1d942e685b5103a 0x219414a83b914ce)) (q (w 0x15e600085b10c3e 0x15e4335c2731009 0xffc03a88630002 0x15e61818b5880eb) (w 0x4a4136820f12d5 0xb5c24580d90292 0x207609881148917 0x6e60bb8abf0371))) (q (q (w 0x89e113822d0a75 0x144c1e9899713cd 0x16c426a84d30606 0x21562cb86e48a77) (w 0x1e8a33bc6570ced 0x1e5403a486985a6 0x1e5606b8a1280eb 0x21ee06b80d10d55)) (q (w 0x1f0409c858512dd 0x243e139880291cf 0x1e1248ec57d10a1 0x41dc87c1061e) (w 0x119447349398872 0x239c025878491cf 0x247421c89390b0a 0xa542d883b901b2))))) (q (q (q (q (w 0x248ec0c30002 0x15f433549399442 0x1d448e80010186 0x11d623a8850923b) (w 0x241c4cf81fd0dfd 0x148434a86e50fce 0x162c2e785d10e76 0x16c4025830911d2)) (q (w 0x10e400e85b90002 0x26b445049518772 0x10e414a85b10772 0x219404e895092d3) (w 0x414a847512d2 0x25a4505447589fe 0x1d423a862692a3 0x1874329885688eb))) (q (q (w 0x2a6c01e465390a2 0x1b943f383470cb6 0x1cec2c585cf0d2a 0xf6c184804b0656) (w 0x187400085b1033e 0xee421c801d04b2 0x196e2328bac803b 0x414a801d0af9)) (q (w 0x1a9200ec653013a 0x233c4648247032a 0x1f9e2328b608afb 0xc8c057857d0f0a) (w 0xee41d28b470eca 0x400e861d10c2 0x68200ec6530872 0x1c5c46f83cd0612)))) (q (q (q (w 0x10e400e85850bce 0x16c41dc83db0ca6 0x270200ec001052a 0x243c00041a18d2a) (w 0xc2419589388afb 0x3d2329c4390772 0x194c33540f58282 0x187400e857d0002)) (q (w 0x7603a891d08ea 0x241a23acad91555 0x46c30383790402 0xa2c21b842b0556) (w 0xb0c32787290522 0x252c09987c10272 0x364442878d0d86 0x118c41583b90186))) (q (q (w 0x218c1dc89f286f3 0x29c417e465388c6 0x24762d88b008cd7 0x21da0cbc3b9032d) (w 0x7403a88590ca6 0x4e44f788848ca7 0x30c06c878d08ca 0xc8c4e989c09273)) (q (w 0x16c41dc8309074a 0x432989c512d7 0x74431807510b2 0xc244618878803b) (w 0xe9426b46538772 0x14ea26bc3b90612 0x1ba4270858b0976 0x1b140dd86bf0312)))))) (q (q (q (q (q (w 0x34c384817d0646 0x41dc80f301ba 0x7406184fd0b8e 0x89c2ac40f380ea) (w 0x11dc3c1891b11e2 0x1e8a113c7af08b2 0x181418182b310da 0x252c468872907a6)) (q (w 0x1d8c11383e10d76 0x16c41dc8a370646 0x216c2e687af09fa 0x91c38442278c4e) (w 0x14ee3c188cf015e 0x15822bcc57917e1 0x233c3b185a11462 0x5dc53687830a76))) (q (q (w 0x1d8a29dc7af0066 0x29b429d881d11e2 0xcc0bb80010772 0x407982270f5e) (w 0x16e403a801d09fa 0x22442bc873a81e7 0x1b143b986bb02fa 0x13f406c80dd01a6)) (q (w 0xa5421c80c311ce 0x2c1a113c3b90b62 0x24ac39d84bb0312 0x14ac0bb830309a6) (w 0x14ee27e822d10da 0x21a43c7812b16c1 0x189c3e383230a76 0x14ee21c83b907b6)))) (q (q (q (w 0xbec1b780670a71 0x168412384d509a6 0x23ac5f8453994da 0x136425d851309c2) (w 0xc8c143830309aa 0xa542d8878b074a 0x24c401981770872 0x2c9c565456184b2)) (q (w 0x233c0c4856108ca 0xcc0bb853904de 0xee429d8b571262 0x10e414a84fd0b62) (w 0x25a403a801d044e 0x16e400080f304b2 0x403a890e81e7 0x9cc3bc422781e6))) (q (q (w 0xdc2c586768a77 0xf841a185e713ca 0x223449089d10e36 0x227435686b3122e) (w 0x1fec0cf83b91502 0xc8c14383050872 0xe9400085b1052a 0x44a8861d1016)) (q (w 0x89c2dc800104e6 0x24e44e3403781e6 0x27d2079c5b906f2 0x5dc18181bf00aa) (w 0x89e2dc822d10da 0xdf457c829114d5 0x249430381390266 0x1e8c43482b30f1a))))) (q (q (q (q (w 0x252c3648729044e 0x21dc2318977111a 0x1f0c42c84fd0c4e 0x89e19185b91056) (w 0x119417681b30d91 0x9bc46781890f1a 0xcc1d281770a72 0x16e4113861d138a)) (q (w 0x3cc3e1885909fa 0x216400e80010772 0xdc506803700ea 0x241a00ec3ff0002) (w 0xcaa01bc4430862 0x162c34040758612 0x43c191887901e7 0x125a113c53f08c6))) (q (q (w 0x2f3a143c033038e 0x74560432b803a 0x16d429f89a286f3 0x1e1419187e686fb) (w 0x215c093837c892f 0x25ac43a437d92d2 0x78a1bec37d10b6 0xc241dc88570a2a)) (q (w 0x11943c54539897a 0x14e421c896b032e 0xc3c0618931050e 0x41be82590002) (w 0x1e12187c32b003a 0x1cc422c8465116a 0x218421c896910ca 0xee4195830f10a2)))) (q (q (q (w 0xde400e8bd10002 0x202c27f863c861f 0x144c34a86e504e6 0xc2403a88e90e76) (w 0xa5400e85b10772 0x15f421c85b90002 0x9cc5e8880480eb 0xde403a8001003a)) (q (w 0x25ac4394075861e 0x45e888630656 0x1d400e837910b2 0x1d627e85c8803b) (w 0xf0200ec3ff0039 0x28c55b430f949a 0x267c271858b0312 0x14fc19189211146))) (q (q (w 0x5dc11581b48147 0xbb2195c069132a 0x255a1bcc46516fe 0x46c303837b0402) (w 0x1b0c4a5864f0e52 0xaac3e0888506be 0x4e454884630772 0xac208dc5b50586)) (q (w 0x8062fd83930b32 0xaae19189530781 0xdee115822503b1 0x46e09982910235) (w 0x2af215ac2b50571 0x14cc47142b98b72 0x6fc0bb885086fb 0x3ec1e985bf0612))))))) (q (q (q (q (q (q (w 0x1d0c03481470456 0x14fc35686f717ca 0xee406c88690146 0x216c2da87af0b62) (w 0x188442b80010727 0x186442d84770f06 0x188c2be801d0c46 0xb0c1554539803a)) (q (w 0x16d41dc83930f06 0x188442b800110b6 0x14e400e86230c32 0x743118001121e) (w 0x80422983168557 0x14cc05782ad09b2 0x270c3b784fd02ee 0x21a41d2896b168e))) (q (q (w 0xf6c09583cb01b2 0x203c3e385e1138e 0xaac00084630c32 0xe4e0008273003a) (w 0x89a229c1411325 0x5dc53645398b6a 0x2bc05288690d8e 0x171c08d878b01e2)) (q (w 0x1dac184886109fa 0x7431087bf1016 0xaac52f843b013a 0x221435d88d107a6) (w 0x16c41dc85b50726 0x16d415582270002 0x1a6c536411b8772 0x9bc27e82450ab2)))) (q (q (q (w 0x194c332819510c2 0x1dac05780a50d8e 0x158648e85b11016 0xeac1108a7708a5) (w 0xee411385608af3 0xaac00e86210002 0x46c06185b50726 0x158609c8b5e8237)) (q (w 0x270c27e85330401 0x2a044b582ad0852 0x15843c780d910d2 0x1dbc3e383930b62) (w 0x271c40783a5168e 0x46c00082ab0bc2 0x1aaa100c01d0c32 0x1dc115832b1466))) (q (q (w 0x2bc3a68869014a 0xbb409681410f1e 0x270c44686c9094e 0x804061896b10f2) (w 0x203c1d28b470ede 0xee408d89c70f8e 0x7430c85e10002 0x413983930556)) (q (w 0x46e20b84b680ef 0xf82100c0770331 0x14fc19180bd01e6 0x2f4443040bd8b6a) (w 0x16c432980f38f7a 0x118c00e80770002 0x28c45342018402 0x2d7442887830612))))) (q (q (q (q (w 0x28e2da83b917a2 0x172427e83711009 0x15540518803082e 0x7403b820108ee) (w 0xee405e80010b62 0x16d410082270402 0x28e00082730772 0x1b944e085571165)) (q (w 0x12f40f1837f0d2a 0x2db442841e38612 0x6640f18bd110ca 0x28c1dc85b90646) (w 0xa1a0ccc00100ee 0xde43c2420181b2 0x1ecc43283a50402 0x3ce5e887bd01e6))) (q (q (w 0x119443a88b50f15 0x3cc32984d708b2 0x3ce2d883b90f7a 0x2f4440581e31009) (w 0xee4079880f0c8e 0x40cc83230b72 0x760518077003a 0x28e2ae89b9094d)) (q (w 0x7600082730039 0x3ce40284f91015 0x175c30883911061 0x274437485ea8333) (w 0x12f435d86bf1112 0x1fbc33689770b5a 0xc8c1dc87c90fda 0x1fb411387f483c7)))) (q (q (q (w 0x1fbc33687c4844f 0x89e2da8226850f 0x11541a984231655 0xdcc2fc80b10557) (w 0xbcc48a432b8bae 0xde6105827086e3 0xb643a3837d0ed1 0x18ac42e42d99062)) (q (w 0xdfe2dc899e86fb 0x241a11dc5b10475 0x1b2c25043918a8e 0x248445183548727) (w 0x1ecc29884fa8847 0x1784004815d02c6 0x12de1148a4088ab 0x1dea082c10503b1))) (q (q (w 0xf2226bc52f0ace 0x5842d283c9884a 0x159c26b8a8b0026 0x2bd227dc5d70c42) (w 0x13ec457452f9146 0x78c14387f90852 0x170c27284bf04ee 0x18842f083db0796)) (q (w 0xb4446341e3893e 0x78c13b8a24850f 0xb4602787ec83c7 0x18843aa81e304ee) (w 0x15444ee41e38036 0x14c65438b8c89f7 0x4122abc0d901f5 0x4162fd853305a6)))))) (q (q (q (q (q (w 0x13ea2b0c67f03a5 0x9fc15741998332 0x60e2898182855f 0x13ee4d880bd10c1) (w 0xb4c0ec82451469 0x1bf40c188ae8acf 0xf8439886bf0852 0x16e419183a509ee)) (q (w 0x1bdc49086828307 0x14f416b8bef0fc6 0x11945458ba90eee 0xc8c2dc818308b2) (w 0xe943fc84f70bc2 0x1f2416887f50772 0x89a0c1c1e303f2 0x1fd427b83b9093e))) (q (q (w 0x7e43e4818305a2 0x1504119418383c6 0x36446689ea83c7 0x2cc196422785ae) (w 0xb4620489108467 0x29ea196c0d90f29 0xbdc412457d89e6 0x17ae2dc89a285ef)) (q (w 0x49a308c5b31251 0x16cc44b412789ce 0x194e2038b028c7b 0x2fc233bc5bb0d05) (w 0x169c50b46818b56 0x13762dd84dc8d07 0x1cea26bc56b09ad 0x16b43d8456b8b52)))) (q (q (q (w 0x1b0e12c87988d37 0x2c020d9c5b90365 0x34044473b87fa 0x65e1fe81968113) (w 0x4823b4c5030f75 0x16cc21141218a06 0x78e28281e28847 0x43a1aac5b306a9)) (q (w 0x1004398410f89da 0x2f627680bc8e63 0x206a33cc2c50cf1 0x139c29845bd8b7a) (w 0x1f6097807c8a63 0x293a097c2f306c5 0x13a42f542f38c46 0x5160a286b486c7))) (q (q (w 0x222225c3090895 0x100429c408986a6 0x19e62db86788bd7 0x41235ac5a71285) (w 0x25fc0974105854a 0x1dee1848a62825f 0x1e5612c80f11261 0x1e2416785331629)) (q (w 0x2a9c3e587950f26 0x14ce12086190dea 0x2ab435681a30e29 0x1c562d6877b154a) (w 0xc8c1dc88651026 0x5fc2b3479589e2 0x1cc43a3812b12ea 0x216c49a843b1552))))) (q (q (q (q (w 0x21d45ae80b50bba 0x1f1c3f087950eea 0xee41ed82590a66 0xb6416d45dd8306) (w 0xee459442d988b2 0xa8c16c873085b7 0x20140798b570656 0x246440189090896)) (q (w 0xee41e5879b16da 0x3ce13a86190bae 0x164a16cc3b90ae5 0x3cc4fc432b8576) (w 0x3ce0c185dd0036 0xb622b9c8f71555 0x68e1dc8aa50346 0xee4428898d0ec9))) (q (q (w 0xb64184871485b3 0x170c27280b10646 0xb663ba86210772 0x2e12265c4cb10ad) (w 0x1dac231813f0876 0x164e2da83b910ae 0x17dc1698747134d 0x26cc40145dd946a)) (q (w 0x2ab238ac80b0772 0xc242d681a30646 0x132e26588608347 0x162c2e981210c55) (w 0x228c30386050a8e 0x1ed22a3c77b0d5a 0x132a02dc39f00b6 0xc7c2ea85470162)))) (q (q (q (w 0x223445183e10c0a 0x16d41dc877b0d5a 0x30c43f8714863f 0x1dec356888d07ca) (w 0x9d416c85b50772 0x2142265c2b3009e 0xc7a0d1c3b90346 0x68c23184fb0996)) (q (w 0xb6404e83b91362 0x2c42c941a3809e 0x1e0c12085dc863f 0x118c23b88030f5e) (w 0xb640d1831f017a 0x6c1dc8275009e 0x762079c18301e6 0x4142cc85d90562))) (q (q (w 0x60e31185c2820b 0x74281850706f9 0xac657e801c8347 0x21bc43a84f30039) (w 0x246427282b085b3 0x1dec359865d05b2 0xc7e1dc83090b5a 0x21d41bec4ed0039)) (q (w 0x217400e44cb90de 0x186448c8bd109ca 0x3cc3de831f0996 0x132e3ba880a863f) (w 0xee427284fd0345 0x118c05e88608347 0x41227dc8510f7a 0x1e2c06c8869038e)))))))) (q (q (q (q (q (q (w 0x1b241e9833b05da 0x1aec446842911a2 0x1dac19182b90c72 0x215c2d884630e76) (w 0x68c1dc812508aa 0x13ec27683cb0eea 0x202a082c3b909d2 0x13ec3ba810509da)) (q (w 0x68c0c184e90772 0x219c29c8852820b 0x41400e87bd16ba 0x13a415841058772) (w 0x16b43bd86b30cba 0x1fba092c3b90612 0x1fd2158c77504e6 0x49408282b104e6))) (q (q (w 0xac6079831f09da 0x8ec231872315cd 0x142428387f110a6 0x16d41dc82b1003a) (w 0x60c079831f020a 0xb62082c0f30346 0x3e42e3423b8f7a 0x8ec43242b18ad2)) (q (w 0xee409284fa8477 0x68c48c82b10476 0x3cc0d181050306 0x41613a880281e7) (w 0xd02079c3ff01e5 0x16e27b833d00b6 0x6a092c5d3120d 0xa8c017418384ea)))) (q (q (q (w 0x68e4e78980805f 0x211dc24506f5 0x1fd2151c7f117b6 0x168413642b189da) (w 0x39e07386aa85b3 0xc7e3a38acd03b1 0xcee3e484f50fdd 0x9ba1a0ca77094d)) (q (w 0x2520afc16102be 0x21e04381290712 0x1a8a102c20503b1 0xf9419283bf0afa) (w 0x4400a82fa864b 0xc4e18a831306b6 0xc5605480b70e11 0x2421adca510eb9))) (q (q (w 0x2a436340918102 0x6cc54b83e287a7 0x48c213812887cb 0x1702042c085010e) (w 0x62c37f4087882a 0xf8c54b86fe884f 0x1156191888d1242 0x6f218fc5fd063d)) (q (w 0xa0409144fb8462 0x8a611481d88a73 0x2f6087858d0179 0xc8c2c8803d07c5) (w 0x18ec15c410f8572 0xf4e05b83d28a8f 0x151e44688a30a8d 0xd8a1acc0c706b1))))) (q (q (q (q (w 0x141428745698a0a 0x7f42a6450f8a06 0x15a41b186ff0cbe 0xcf400f83108a9b) (w 0x38c07343118686 0x15a62c682b881cf 0x228c4468aa108ee 0x164e1ca80828afb)) (q (w 0xdfa2ccc0a914dd 0x14fc49088a31342 0x177620a82be8bb3 0x2f22feca070a02) (w 0x504396460588c6 0x2d4c1e9462b827e 0x1bc02c802487a7 0x1542012c16d061a))) (q (q (w 0xc24590406f871e 0xe94287416d89e6 0x2f34138430d90ce 0x56430683f5071f) (w 0x20e416883c315b6 0x211c07083fb0806 0x214a287c86f100e 0x21bc423850f147e)) (q (w 0x13b41d288ac8a1f 0x21ac43385a90872 0x142428186190c3a 0x135c29b45518a0a) (w 0x2c541b984cf03de 0x135e2e1878912ea 0x27a232fc2ad1629 0x224438ac5030a12)))) (q (q (q (w 0xf0c20283f08f13 0x1e5620786f4880b 0x2cc3b3479990de 0x1e6e21c84411072) (w 0x2d043f8860d10fd 0x1e1c09c88950b56 0x14242818459092a 0x2d023cdc79b01c2)) (q (w 0x1e6c16888390aa2 0x1e6451f885310d6 0x211c403886f0a1e 0x1546272830c8a1f) (w 0x16cc55b8a191561 0x181a3ccc4e50a12 0x9c45bb82b308b2 0x248445187988f37))) (q (q (w 0x171c43385510dee 0x3845ae82bf10a6 0x3845ea4551881e 0x13940014799881e) (w 0x103c2e385050a0e 0x1ec63cc82b30312 0x13942d98ad909bd 0x11641fb831d0b8e)) (q (w 0x141c28285090f62 0xacc0c4840f01c2 0x1e2439145078f32 0x9bc12087f10f36) (w 0x103c2a8886b0a0e 0x141640380e10a0a 0x143a283c30911e5 0x25ba282c8470a0a)))))) (q (q (q (q (w 0x1894439450f853a 0x13dc333455190b2 0x1ce1b380728f13 0xd9e0ca8b5b0181) (w 0x1ef441a8283107d 0xbbc110883d164a 0xa4c09d86850e22 0xe9c4a684a88f33)) (q (w 0xa0c220871b0da2 0x20d43de84ff107e 0x139454c85628f63 0x114a3dac83d0b8e) (w 0x1ed41fd862f08c6 0x1a2434586fd0da2 0x20f411083ab05de 0xa4c41a813f0f62))) (q (q (w 0x18bc231854688a7 0x124c198468987f6 0x19a23d8c3f307ea 0x51c555873f1242) (w 0x1af441e8a99106e 0x1a9c27284ff09fa 0x19940c482470b8e 0x3642d98b9104da)) (q (w 0x1ed415984528f6b 0x1d7c0a3873f1162 0x50c1b381570fd2 0x1ad2229c0d90aae) (w 0x20f441988370802 0x171c323889f09fa 0x233c41f85a30882 0x4b445888350dea)))) (q (q (q (w 0x55c3f4875f0526 0x3642ab814306ce 0x171a1b3c4531082 0x91c229c26f0362) (w 0xd9c03380630d4e 0x34c229436781b2 0x19c03186a7048e 0x1ed627f8b3088a7)) (q (w 0x291a3ddc4410d69 0x248408584df0a82 0xcd438e87110c9a 0x8545bd85ed060e) (w 0x1bec25e85150d6a 0x20d427e8441106e 0x1fa42d58b6d0b8e 0x8cc0ab875f102e))) (q (q (w 0x9b40c481950566 0x1dfc408883904de 0x114c07d812d06ce 0x20fc3d3803303b6) (w 0x1ed441e84ed0dea 0x384252862704c6 0x1c6c41986d10b8a 0x1ad42f683fb0802)) (w 0x17842aa813f0882 0xe9424f85150b4e 0x9bf 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,6235476935654773530676),(1,38387453524888936023310374),(2,1769950938648330244),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(13,1376296),(14,6235476935654840655957),(17,999917878962176183),(18,15385039450175134900229),(20,1044931881915957381),(22,125355601207437),(23,1139536062601142440),(24,1044961022799675556),(25,9408663730893022838934),(27,2535563671855448907461402672087084),(30,7261830582517546858164898899492887),(31,9298163434072474353694),(37,2535603292888619861287167127601212),(39,1843368),(40,972895731106242695),(41,2535603292888878156238794932265042),(45,3657476037802967038312830758910354279329054726),(55,131957435981998),(57,9887945740058032709636),(58,140752858054825),(59,77679719387175579315527765),(61,1720444884563640379),(62,389300641935232441916208542080267184160785),(65,4422080338314117699579800034803847),(66,345764107516461582118808967110381446242440),(67,139104395894953),(68,8191286701821508419719),(69,1076455979057537158),(72,62870046294216368882516103),(76,10404368998033204142103),(78,67),(79,14093884498192559169598),(80,170158797658472577358491870530887147896836),(81,2292184664666116030829683314130976),(94,572019281391976535),(96,116560313417863),(103,1585320401323098129),(115,9371770235597569949822),(119,34155881083313711586361373),(121,16979255381),(122,34156139369260889183813649),(126,14130777986341454708796),(129,1139540462862303411),(130,123157516910633),(131,39881687919145557218458581318834995342),(135,59489890123403844432558743189734211624),(137,13171538280711226884156),(138,37782141979261094703915037),(139,972895727750545543),(141,1153045214564843680),(143,572019281593294880),(144,279807395833728110513388732462),(146,2576170584952838601561957374214188),(147,1616862093603905637),(149,1144031963700273247),(151,8276134276314787336632057165553712),(153,572010483016966175),(155,972895731307430022),(162,6383334645262242160775),(169,972895731307700358),(170,122060220833942),(171,12147802196),(172,1148536116775346326),(173,1612358493171130438),(175,12282257558),(179,1135024768069632089),(181,623994323909329235074583462020),(182,126035128889805808591372373),(183,1135000024628928636),(184,10773348923201055662084),(192,8707908163811694452869),(193,1376311),(194,1720444885033427038),(195,1026919682631049348),(199,262460819745340580137078677510),(203,3726679203736405598293),(204,9445881522748598501550),(205,95668787273862),(206,100067236438150),(208,125732454658994039109058630),(209,628940642055373859503874424974),(210,108203214755538948604633097),(212,1843241),(213,45641119091513756511559712),(215,126035017979635242799374362),(217,15237479032577959059494),(220,70126147164342885991891080),(224,131949851967584),(225,2353026940507877405003854155259986),(226,628946386445513113324024627374),(230,106389051190801168849281056),(233,1819524075560099884),(235,7748766872050815147557787527594046),(236,102266259734690),(241,34156249986663390040768556),(243,8892402627796626940069),(248,140204712886460),(250,13577312602188096593959),(252,1376309),(253,13208400238713250504751),(255,12987016787982040137816),(256,77380661375778386278105247),(258,860289795288826018),(260,77380661294713593589498018),(263,16108085391),(271,4169450597801190039569),(273,262463237744553761983627837444),(275,77078245453455433305161887),(276,8892168410377017901201),(281,10537189460),(285,6752314572629116993681),(286,945894393560890520941709803582),(292,837769598330101906),(302,972895731106103430),(305,972895729025728607),(317,16175112408),(318,29319919509905216350322720),(321,14020097521897922011165),(323,1148522919883980959),(331,14020088513050675290157),(336,851279847053607069),(337,9445543706586788831284),(338,1139514621251829917),(339,1031424932129906845),(340,13614260143428863828028),(341,5192928283521582344468225681096860),(343,860291444757594268),(344,131953475788852),(346,1819512527802261548),(348,1540282755513507922),(351,16980517080),(359,1148522920622260386),(360,122060220833975),(361,860288145685758111),(364,124807321936022),(365,287231409033736143941548023840),(366,4280040989702285197334),(369,2353026940507877405001654595010628),(370,4686035998007800537158),(374,12986944725439730024479),(376,80273342496835),(377,16980386005),(378,981901280825409620),(379,32039670540121858879045636),(380,1657393389933207569),(381,887298196832829572),(382,896305396087570564),(383,950348591616016516),(384,124804368744580),(390,1657456611449176161),(391,1616862092798443582),(392,6653432566578965880630885573296198),(393,1031444175731146949),(394,123159597596768),(395,116561924366468),(396,125358017388676),(397,954849442464317524),(399,77380587593326032837787810),(402,32522225018673593348898117115195992550432787578884),(405,257518127749493421502366007327),(406,87421308928054),(407,32154452287398636290799854303080767508897197293600),(408,13826056326),(413,1026919682362122292),(416,2292184663456931943283924251574304),(418,118761685434515),(419,15053020595190753755202),(421,923326993851793540),(422,16175112407),(423,13208422764408774393894),(424,932334193106534532),(426,115465624213973144286511142),(427,986377388634980484),(428,14647106643980540108804),(429,9372026958370261155984),(433,196819964174423),(434,131955958874196),(435,7969948303580185485396),(437,633901471333153050184327233708),(440,32039855016569794759639046),(441,140204712763580),(442,13577312604388730724423),(443,13577312602189103489072),(444,1076464776828543126),(445,837766848812695697),(446,6235508461951743877205),(447,1612349146718290007),(449,1531274456747122756),(450,129661352860747545828704270),(455,927850937397469334),(456,21103786620225480697445307646606786604),(457,15348127970173423124560),(464,12752183459),(480,1720444884227964990),(483,16174981289),(484,1004420378876600466),(487,1842030525603495980),(489,8855410050008756658288),(490,7707625167042290613445145177653308),(491,287231408959931151598462992416),(497,12617996333166656798742),(498,68628332319620586224725729236660969542),(500,9408812373322977894598),(501,9335065929974743187652),(502,15385147562958430838861),(514,1013431976379195590),(525,12544308439912180023381),(529,15237582624166152749094),(531,1612344197774762025),(549,454914145738465321),(552,107598678058756989453492260),(553,7969948303580185305172),(554,124828343185237705302409303),(559,106389051204313617334009887),(564,106389051190798420002734111),(567,122407650373614628820762655),(570,314473646569911890550054174758),(574,2555846082366163931527589801771038),(575,2555846082063747991168796903096350),(581,1148549861475803295),(587,4624780614351996501172891276730450),(588,4612194980717128228900),(589,3023169),(597,1148518522441531542),(600,972895729294057607),(603,72845455265533977341075592),(607,1868003),(611,1661862351387099168),(612,4685981957011764920358),(613,1139536612020846646),(614,972895731307823254),(619,9445881522744773222562),(622,13208377720715113586735),(623,35228253987719255267379037074702696477),(629,107598678058756990325923876),(637,8892375571561427640456),(642,7181353014),(643,309519165813126866774692110365),(645,14020088509751603200059),(646,500916748117353100495016462751283735527490),(647,20771662175342365051649850820803166237),(648,13577312604388730732561),(657,2271899778577775274351287710793772),(658,1711436585663037499),(659,13429788191944442740780),(660,13134604255219358924836),(663,15237870862240094011486),(664,35063018228440243842187300),(665,1148557005482795176),(667,1080994217999302828),(668,57430950143215849929097358),(669,100066161762334),(675,15237582613719718486078),(678,7261414632850847524486697215164482),(680,1157563651021733984),(681,972870438781894801),(683,972878135564689544),(684,1044935730676441223),(685,1153060054414360688),(688,314468809833471633322033012780),(691,824254400864469151),(692,1540298698834772055),(693,126035128817741066922393660),(694,77682782100701645718757512),(697,13614228611633798488102),(699,16980386007),(700,34156213156237184156237841),(701,76775202121113060097900676),(702,1860056470998671391),(708,1134986279256858705),(713,4422070426331175033218964986585169),(715,126035018231867610875183154),(716,9371905349083009679486),(719,76473265985273361317003445),(734,29319845722928921511911455),(736,139104395919529),(748,15237582624166152691774),(750,16980517077),(751,1144052860663316666),(757,4685981958661233893458),(763,100617260753055),(766,139103523479720),(768,4686036005155767066711),(770,572019281593303127),(771,1720444884026638398),(772,1589840494832894014),(773,42706621913894438075605797736637579396),(775,63309635595834689328913831062437380181),(776,4686036006804832895024),(778,77380661294709194334920854),(781,1148557009375576286),(788,126035017979635242799349786),(789,85771571437601),(790,11400650838089365364796),(791,14563328084),(792,1842008532686258180),(793,9924825742699498405954),(794,131951059804241),(795,1878051628054650948),(796,38387674854289324141879366),(797,1720444882952806462),(798,1720444885033427006),(799,3547445),(800,102762273731957281459183645),(801,7221379653189542463486212681932868),(802,126035128795223068785541180),(803,17114734761),(804,3350811),(805,38388006981251043833643039),(806,3547421),(807,3547423),(808,3252517),(809,122060220833998),(811,3252519),(813,12986944727638820446239),(814,3481957),(815,1148557009039499421),(816,314470926191642827008533577776),(817,123151745187868),(818,104465886945415),(819,13577312605488242499632),(820,1855545176266440721),(821,7342628397935618048132),(822,1026919676791791668),(823,972870438983221383),(824,1157541660789178452),(825,810727104273874977),(826,500916249433740747871160036878566971506754),(827,13208364209914352427049),(828,38387674912839417496821815),(829,3252537),(831,14942340130748496445506),(832,1711436585126035509),(833,14020088513050473963612),(835,13577375657532561621039),(836,15237987955828727644222),(838,3547457),(839,76171182117838041390874820),(840,11990861078954968186946),(843,1720444885033213983),(844,99438428722307900170190916),(845,31435797966662248050589704),(846,1612353545368780879),(847,80273342496875),(848,756685010740740136),(849,14610298737421724516418),(850,1026900988382969956),(851,954843394345042004),(852,1134987379439861884),(853,1143994578694602878),(855,1878064822462636117),(856,1135011021691650204),(858,309519165702428384635591819296),(860,2924887),(862,118757994446981),(864,680107321582084181),(865,65289927250955013417255044),(866,1540279456911474710),(867,1080944183911415920),(872,3514721),(873,963850593599782998),(876,4685981949314579349526),(877,3449189),(878,9408663735841026490518),(881,257522056795323183440083599368),(883,3449191),(884,3481959),(887,1711436585662906427),(888,981902380337037398),(890,17114833112),(893,309519165702405850142901403680),(894,3481969),(895,196819360079910),(898,124826092412252981700476978),(899,819735405523927094),(900,1008886589873487968),(901,63778179613069624986583190),(902,810728206269186100),(903,657604719426961424),(905,38388006855147505152417814),(906,208915598762037),(911,309520071880230201852717957149),(912,138548934582325),(919,88512699531280),(920,4169401061505434837074),(921,1008926177124515936),(922,104465887043719),(925,4685995465611154202653),(926,14020088513050473963580),(931,1139514621721690274),(936,37782510954693660795961382),(937,77380587633869427754893516),(938,17181843685),(942,1080968925809049744),(948,309519165997544756919495245870),(952,1044931882184417413),(953,711649014467035166),(954,16980517093),(957,1531279404549447762),(958,1950092727538810912),(964,13577312605487772336169),(968,9408663734191759048854),(969,77078356079855239423131810),(970,17114833111),(972,8356877694362946945952086732546065),(973,945851479941213921694813511790),(974,1720497661725851761),(975,1026919682966593668),(976,77380587633858430155210914),(977,7010587001310781128854),(978,1134994527406293116),(980,4686035998007800537143),(982,9445746396616225054880),(984,7969961829221803409542),(986,140203907547305),(987,100617260703879),(989,309519165702428382434689286173),(990,16980517033),(997,855784546461139112),(998,1148538315999994054),(999,1720444884227964959),(1002,77078245444448234050519202),(1003,2576168112700238546999185020272672),(1004,2535588435190149223542019976560672),(1005,1022576255735541137062188507191),(1006,1720444884832100446),(1017,1612358493171130455),(1021,1491011),(1022,1080962875139153972),(1028,981897982156111924),(1033,1144039658134085701),(1035,98966516506685),(1039,824257697989820468),(1040,1013431976379072695),(1041,855784545857036423),(1044,257520848017082022251299340296),(1046,17181630677),(1053,6678423985497584156700),(1060,13577375657532292988969),(1066,108505593847455487841943602),(1071,15385039471619571621970),(1076,6752283043033209102486),(1080,9408663730893022838943),(1084,1540284405183602770),(1085,1144001726661034110),(1086,12987070831177568550941),(1087,104465887043734),(1088,14093884498194169839678),(1089,14093884498192558907423),(1091,7708157486397560813708492415868996),(1092,3416421),(1093,2353039321721917269672125079879748),(1094,3383639),(1095,623989487689483388551901577412),(1096,3416445),(1097,3121505),(1100,1153061708313116883),(1101,140204713017564),(1102,1531287651155107925),(1103,1148536666665402527),(1104,14020097521899197399100),(1105,3383679),(1106,3137917),(1108,1724912746170286112),(1109,3121521),(1113,13208400242012188352582),(1114,1153061707239055519),(1115,3121473),(1116,12950091770787864870978),(1117,314474553264177512983009214495),(1118,2892119),(1119,2576168112700718175857000131002400),(1120,314473646385385897519372435488),(1122,534844504167757660019835174942),(1124,1148518521434792086),(1125,17114734808),(1127,1148518522240098454),(1128,3416405),(1129,100067437764742),(1130,2393564522011669832017055712854048),(1131,88521356574736),(1132,2629941),(1133,15827743316089871400992),(1134,14130642861308592652320),(1135,3449173),(1136,15348127969073642995744),(1138,138550612819996),(1140,309517654545131346151762182204),(1142,5637570588),(1143,88521222553630),(1144,123155839500384),(1146,14130714927699797540944),(1148,1085469776657326242),(1149,100061195714612),(1150,138546787287092),(1151,139646433132596),(1152,13171484234767120597040),(1153,131948912214068),(1154,15200554017583478210592),(1155,262470492037476332793191841836),(1157,4868370107317572902643869789896850),(1158,8560108998253152895110),(1159,123157516910645),(1161,12581116358017210253344),(1163,3514709),(1164,17114833128),(1167,8302007728899599098006),(1168,3383655),(1169,2941285),(1171,116010759012502),(1174,83021986971678),(1175,954846142989500446),(1177,1135007172124975158),(1179,3121509),(1181,1135023662652203097),(1182,954862083559333940),(1183,71335183664443397564563540),(1184,954863183070961718),(1186,116560447045685),(1187,1157557609613475924),(1188,116559507521589),(1190,1900633),(1191,3449175),(1194,3449161),(1196,257520848017082022251433558024),(1197,257520848090868998546271764488),(1198,1153061709319880926),(1199,15369699497),(1200,1031427681043259561),(1201,8744801622820511883400),(1202,1013428124396994696),(1203,7261830582517546871675697781604358),(1206,15385147574505182036028),(1207,2535603292888472296343975930331168),(1208,2535603292888472287334577115463712),(1209,140200014921887),(1210,103366375415972),(1212,2793801),(1213,981897982155915292),(1214,13134644792564009181252),(1217,9371648620262064889941),(1218,13614228611633798234150),(1219,103366625961301253502320695),(1220,8855464076159572877366),(1223,14020088513050675388461),(1224,3514697),(1227,3121493),(1229,940937193163764738970788470844),(1233,13208400242012188352599),(1234,99136086609457797749088264),(1236,17114734824),(1237,309521886338924840862032855069),(1242,14020088509750529646652),(1243,108203546882511666299076678),(1245,2292179711696774792755625400336416),(1246,257520848017082022251433852960),(1247,34155881083315910609518624),(1251,141295700902000),(1252,287231408812343685460319797277),(1254,250093207781369743351489265696),(1256,3481929),(1258,1878109352683569237),(1260,103915929854108),(1261,841834289141892124979080306756),(1264,6715317457704702353462),(1265,15200554017583746711584),(1266,119687567288493311217205314),(1268,1711436586065690677),(1270,972895731106103391),(1272,240188780625143531241661005846),(1275,8265136760400524206236),(1277,117659959361622),(1278,138549740404789),(1279,117659019165749),(1280,9297861642867715055701),(1281,1900759),(1282,11806425148020893155345),(1283,1900757),(1284,572025878663061589),(1285,139650191573045),(1286,138550679928885),(1287,29319661241973535297241117),(1288,972864940753952904),(1290,140200014946463),(1293,123707138736180),(1295,16175005865),(1296,131953610063925),(1297,127555429105716),(1298,100067638149161),(1300,38388006967749042185682992),(1301,999919528296767638),(1302,1900769),(1306,104465887019167),(1307,4612235505416387600413),(1308,113260906135695),(1309,13208400242012188205126),(1310,12544348983853429989405),(1311,17114603735),(1313,38387896287284599928373328),(1314,12544348968460132958237),(1315,2150128559605231334346751075393563),(1316,3137893),(1317,12581201933008072376356),(1318,3137895),(1319,17181712597),(1320,139650795937950),(1321,10846928735012546469897),(1322,13171538285660035973180),(1323,103366375415941),(1324,1013430327178879174),(1325,972895730301067411),(1326,107606942200102011533959204),(1328,12138489082438096568358),(1330,309521886338902319565160202300),(1332,4686035993059863969821),(1333,38387490355314592152240172),(1334,1044935730206638215),(1336,109413689344135),(1337,7969961829223414251688),(1338,972876486900744244),(1340,2576175540340474259280834415018016),(1342,118758464290951),(1344,522468140149022742),(1345,2535603292889062655211326757535792),(1346,13023824702788266934294),(1351,118209782243382),(1352,314472436869243447634991497248),(1353,963869282277171252),(1354,14429905059),(1356,1080980467325198420),(1357,131955757547591),(1358,124807187701924),(1359,62870636594538024132477063),(1361,76775202085084813036077206),(1362,454911946580967460),(1364,100617462079638),(1365,13208400242012188352550),(1367,1135032458745126981),(1368,100616455241791),(1369,100615380787239),(1370,9482639886412911132808),(1371,1720444884832100414),(1372,1144052859925168341),(1376,2097377),(1377,38388006850629059836379167),(1379,4686035993059998212125),(1380,1013410531606823036),(1381,106390084249006641569767455),(1383,100616455241875),(1384,999917878961823879),(1387,999917878961578119),(1389,2097365),(1390,14020097521898996146236),(1391,940910600596194861120471334972),(1392,13134604257418583777348),(1393,8892344050210917433480),(1394,118757994422408),(1397,9408974489713611079710),(1398,9371954918370355814558),(1399,519972560685230351203679064875734239903775),(1403,972895730300797023),(1405,972895727079120967),(1407,14093884494345342009403),(1410,115154464449364470646194244),(1412,7261652348774667755361664387317798),(1413,2576175539736011349473519827648544),(1414,122408425186410819356295234),(1415,119688342092277903713206338),(1416,14093884496544365264951),(1417,1148536114761867423),(1418,140204713017532),(1420,972895730301067430),(1423,9297978721614351212598),(1425,13208337185018053320745),(1426,16175079593),(1428,287231409033736143941413781536),(1429,9445881521099331322062),(1430,9445881522748598763726),(1431,12101532535099063140420),(1432,140203907678424),(1433,1144052859925168344),(1434,14228750533),(1435,13134644787616005505101),(1436,314474553264290112318736941094),(1437,13208400238713250652239),(1438,12101960385859823468612),(1440,2097367),(1441,12986944728738331623441),(1442,314474553190503138225203937360),(1446,16980386008),(1447,14130768977492731273276),(1448,972895729294246024),(1449,118757927297159),(1450,17114603736),(1451,17114734821),(1453,100617462005910),(1454,2072801),(1457,1715941285406056510),(1460,109412279885958),(1461,1720497661725851703),(1462,2089185),(1464,824256598411124871),(1465,7969817696441608618119),(1467,8191327264456335212694),(1468,1720444884227989535),(1469,309519165813126866775161995317),(1470,12544240884268300673106),(1472,2292184663456931934276724996833312),(1477,1531279405153484885),(1478,13134604260167631282212),(1479,990910679573217413),(1480,104465886920863),(1481,8191327264458147479686),(1483,9297996782198054027428),(1486,140202162692255),(1488,972895731106570390),(1495,118757323243553),(1496,1769577),(1497,1720444885033271351),(1501,17114661089),(1502,999917878962176135),(1504,122060220833927),(1507,132506722246872),(1510,13826056359),(1512,17181745321),(1520,1130525566757953671),(1522,1657386792662138897),(1523,999919528296767623),(1525,132506252411049),(1527,13577312605488242360361),(1534,314470019017617729175188652064)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753261 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x88417c82b3098d 0x154c119873f0cca 0x17942c28324898f 0x224444686fd06ea) (w 0x1b2436789f11112 0xbb423280190d96 0x374069877f0d4e 0x204441c80c301b2)) (q (w 0xe9428a85a709e6 0x22342b485e4864b 0x129c36586c91122 0xe9441b85150b4e) (w 0x23240ca82328ad3 0x118c23288410efe 0x105c41a83250ad2 0xc9641b83fb0c5e))) (q (q (w 0xc9426380dd0465 0x5a40f14325906e 0x22243748b8d06c6 0x173c1f386bb0d7e) (w 0x169c2f2850b0b1a 0x2cdc19185b90a2a 0x2b7a1f3c7110dae 0x131e2f08697114a)) (q (w 0x16dc164818d08e9 0x11d6592804e8593 0x142e0b081630b49 0x15a63f480f30fd5) (w 0x6f40da84cf030d 0x133e4448ae0837b 0xbd22dbc30915c1 0xcc217ac6f101e6)))) (q (q (q (w 0x17b235fc3870022 0x12722f4c5e90afe 0x10961fb83f5084a 0xf5a2f6c4ed165d) (w 0x1ae415c47c18806 0x1ae61dc83ff0b6e 0x1f1617e82ff07e1 0x1f1e40080f30ffd)) (q (w 0x149e1e786f30a4d 0x55a379c2770fd1 0x4442998aa301ba 0x1b2443e88ec8a67) (w 0x100423284550fcf 0x206e41b82410496 0x20d451684750a01 0x14ce299883f1036))) (q (q (w 0x13f441b81270fe5 0x20fc51681a90fa2 0x20f45b6884116ba 0x12bc53e481b88ea) (w 0x384137815715a2 0x105c2e2881b1066 0x8d4041481b8482 0x5441a48389069a)) (q (w 0x47424e8aa314a2 0x65453e860d078a 0x55c56880510962 0x2aa443f8b410162) (w 0x18bc12080e104de 0x278a028c81b1066 0x19c422084010366 0x47e2728463023e))))) (q (q (q (q (w 0xa6417781b30d09 0x20f441f8465043a 0x25cc30e86190efe 0x1f44096811f1082) (w 0xacc0c4819514fa 0x55c06e873504de 0x17142e384e511da 0x206c41a82410496)) (q (w 0x13b41f2411f80a2 0x129c364888d0646 0x20f41f2c139074a 0xf9240ec4650c3a) (w 0x14ca1f2c4650482 0xf9441e84ff09f2 0x25cc3bf881d0b86 0x14440d88350482))) (q (q (w 0x1f9a1f2c11f07f6 0x15f6231824b0afa 0x20fc3ba87bd0a65 0x14440d88350afa) (w 0x47c1f2884107f6 0x20fc338831e8a67 0x1b24251887d0852 0xacc4768547027e)) (q (w 0x14cc3bf8a350bee 0x9041258605107a 0x20d4420846307f6 0x47c1f280511036) (w 0x25243f440518f4e 0xa4c099411f80a2 0xf9602886f2863f 0x14ce3bf82950265)))) (q (q (q (w 0x3743af80d30635 0x1fa43da89488afb 0x2a1443e467180a2 0x105c41a832308ca) (w 0x20cc061867107f6 0x15f406c877f01c2 0x20fc3de89488ce3 0x1443f486710de7)) (q (w 0x4cc23a88348ce3 0x15f414986711082 0x3643bf80510fd2 0x14437987e88afb) (w 0x118c45a88408ce3 0x1bce231894708b2 0x151e0d98ab30a8d 0x91c11687710d4d))) (q (q (w 0x1e9c332826d0f46 0x1a9a3b8c4ff0afa 0x99447c85590052 0xa63d38247048a) (w 0x20dc3448b571081 0x256c25384e90d92 0x1dfa132c7710566 0x171a344c4650de6)) (q (w 0x22a132c4ff04ca 0x7b404b8093028e 0x1cfc03481bf03ce 0x20da045c395074e) (w 0x15422a81bf02ee 0xc8c25382650d92 0x64404586890802 0x1dc4014826f032a)))))) (q (q (q (q (q (w 0xf943e884ff0afa 0x4fc052875e8117 0x2104099877e8127 0x1fa43d3803310d2) (w 0xc6c3af41e780a2 0x22a049c13f0126 0xa540f38093045a 0x65433880510fd2)) (q (w 0x13fc3b8802904de 0x20d41f287d10afa 0x14cc420402988ea 0x18bc08f87b506ce) (w 0x19c423a88350052 0x1d7a014c0510fd2 0x13f441b832509be 0x1443f482950b8e))) (q (q (w 0x3ec0968029107a 0x52c39f408b88a6 0xc7c330875f0442 0x139454c846b0586) (w 0x20fc37a85c71082 0x20f402887e90116 0x22e22980fb0052 0xb0c30188a30f31)) (q (w 0x1fa42d985cd1532 0x2102049c02900a2 0x1cfc04981e796da 0x5340a7883f0ebe) (w 0x3ec045883516ba 0x173c3b4408b88a6 0x22c08f40938ba2 0x1dfc1b3811e8117)))) (q (q (q (w 0x26143c4408b8116 0x6cc364411f89de 0x24fa0f6c2ed08ca 0x6fc3af84df03d6) (w 0x19c0ba80af052a 0x18642df86a7107e 0x1f441008871032a 0x25cc2d0824704ee)) (q (w 0x1e9c0c481ed0efe 0xe9427680510fd2 0xfec31786051082 0x105c41a8029107a) (w 0x87408741758116 0x143188655025e 0x16441df801f0d3a 0xe406282b90bda))) (q (q (w 0x223449089550dfa 0x1b34367895b13e2 0x119409c81ed0d92 0x5d4464877f05da) (w 0x16e427682591022 0x181442083a50646 0xfec014883d0c5e 0xe60458417106a)) (q (w 0x6aa045c4010c09 0x20f4200813908ca 0x1dfc07088330052 0x7e2087c03901b2) (w 0x105c2e3812f89fa 0x1443f4810f106a 0x5d426381e682eb 0x20d45ae883f052a))))) (q (q (q (q (w 0x364419877f021e 0xa441e803901c2 0xf9a014c0510fd2 0xae201cc4e9097a) (w 0x2faa028c3bf08da 0xda40e2410f8816 0x123440441758692 0x7245cb41ab8922)) (q (w 0x7160ea815d02c2 0x4c54a82730e0d 0x714386800f0012 0x806139870c8393) (w 0x2400985e10391 0x2a3c38341c9801e 0x99600780090026 0x1ecc36589d50b3d))) (q (q (w 0xe941db80ef0952 0x142c201843b027e 0x55c00b87af0f7e 0xafc2f785f10be6) (w 0x2d0412b80b10aee 0x3c00481610026 0x1f0c100840f02ba 0x2400982650392)) (q (w 0xcb416f40ef801e 0x4c38383a102be 0x7540e7800f0012 0x71407981568393) (w 0x71607787ab001e 0x1c340e4c2730391 0x4c004800f038a 0xffc00e81f8839f)))) (q (q (q (w 0x2b6c3d384e903ab 0x24007870d0f72 0x1eac0e7861d0026 0xc5a0e7c1c501de) (w 0x134c1b78009140e 0x58c0ae84f909aa 0x7220aec1cf0f66 0x3c0e2870d0bfe)) (q (w 0x8020b1c0130012 0x3c0048013038a 0x73e2e781e28393 0x2b6c3d384ed03a9) (w 0x10044f841d58f72 0x1194100c323074a 0x1ebc15cc13904cb 0x1dcc06181d50c3e))) (q (q (w 0x724383897302be 0x1eac0b081630d56 0x3c0e2870d01de 0x5743df80130012) (w 0x3e45c847a8013 0xcf2009c40902a5 0x54e59d80ef8642 0x6120aec29d002d)) (q (w 0x1ba42cb872707ba 0x12f42e687f30dca 0x10e40b6839282bf 0x1bf433a4161874a) (w 0xc1428d888682c7 0x1734154855e838b 0x72628a84e70a7e 0x247a0eac4fd009d))))))) (q (q (q (q (q (q (w 0xfc2154c40d01b6 0xb7e17f82fd081a 0xb7a18dc40f07e9 0x182a16fc009090e) (w 0x1b0a192c5c50482 0x7e4207870701c2 0x103c192432d84e6 0xbf4196870d05fe)) (q (w 0x100c0b043258012 0x1a9c22c86a502c3 0x171c05c83f109fa 0x1c1c13a86a1081e) (w 0x1aa4196870d064a 0x1ccc17f82fd0f2a 0xd5c1a5835105be 0x228c3e742df8012))) (q (q (w 0x130a192c4a70d92 0x12f4521832d8666 0x1a9428a85a702b6 0xcce2e684e509fa) (w 0xcca0e2c4430389 0x1c9451688890dce 0x2d341e086a90e46 0xfd406d849d009e)) (q (w 0xb7c35582ff05fa 0x103c004835706a2 0x103c1f8433388b2 0xccc00482ff05fa) (w 0xb0c496831a8667 0xbf416f86ab0666 0xb7e1ed800905fe 0x1a9a18dc44d07b1)))) (q (q (q (w 0xb7c37880010172 0x1a7c1ab834b06a2 0xcce00484ed0496 0x1dca1b3c4fd0d1d) (w 0x1cc43558465142a 0xee427684390bd6 0xd2c1a882df0de2 0x1f2a1b4c00906ae)) (q (w 0x177a0e8c1d1050a 0xda439981d116da 0xbd435486a70666 0xd2c1ab82df0172) (w 0xbfc12085a506a2 0x14a0e8c3010012 0x2c44bd40538b52 0x1a9c17a86a9088a))) (q (q (w 0xd441a582df0172 0x16a142c00906ae 0x33406383710d32 0x2a0402dc3ff0772) (w 0x1a7c398846108b6 0x1aa42d483b905e2 0x744383832305ea 0x2e435383330d42)) (q (w 0xd441a582df0de2 0x31e142800906ae 0x1b64239846d00b5 0x1ccc5b686ab017a) (w 0xc8c0c58285018e 0x1aa42d481d10e0e 0x2e435382f507fe 0xbc434f83330d42))))) (q (q (q (q (w 0xd2c1a882df0de2 0x1a8202dc00906ae 0x5b40d040c7803a 0x9dc06340cd874a) (w 0xb7c37883ff0d3e 0x241ab834b06a2 0x4bc34740c789e6 0x1c3417d83010aaa)) (q (w 0xb7c37880f300b6 0x241ab834b06a2 0x4bc06386a4825f 0x1792063c05b0e1a) (w 0x22442cb8b8d049a 0x17343f986e51112 0x12f42dc85150b56 0xf641198456825f))) (q (q (w 0xd5c17f841516da 0xd2c06386a70bc2 0x1aaa0d0c00905f6 0xd9c35281a1025e) (w 0xbec18085550bc2 0xd2c1a882df0de2 0x16c386800906ae 0x1d4c2148730825f)) (q (w 0x18645958bd108b2 0x1ccc2f586ab0bae 0x1a9c276855505e6 0xd4416f86f1018e) (w 0x1aa400483570696 0x10441f5412f825e 0xc6c0ae41a18e66 0x1ccc1ef80390822)))) (q (q (q (w 0x1fcc30080bd1242 0xbec178853f02be 0xd4416f86f105fe 0x1c3400483570696) (w 0x165406386a700b6 0xe627985830b0e 0x1a9c17f82fb111d 0x241ab834b018e)) (q (w 0xe43558b6d082a 0x155418083670d4a 0x31c353812f0d52 0xe6004834b05f6) (w 0x1814355861915b5 0x31c35380390802 0xd2c1a882df0de2 0xe40d0800906ae))) (q (q (w 0xd2c1a882fb06ae 0x31c353800905fe 0x16c13b870c8073 0x223a01cc0390d42) (w 0x12045de405b882a 0xf344bc85ec818f 0x70a097c3b907fe 0x5762c6858b0afe)) (q (w 0x1edc369415f8bc6 0x1eda0d0c241014e 0x2d436941c38482 0x1b4a0e8c7eb014e) (w 0x682119c0d301ba 0x1b4a0d0c7eb016a 0x2992126c06300ce 0x18b4128858f0b2a)))))) (q (q (q (q (q (w 0xff432d42858b52 0xc0621c887685e3 0x11441e6431b81e6 0xcce2d688d11112) (w 0x216a1b3c14f0e99 0x39c13743698352 0x21ec2cc80fa81cf 0xf760a480b70743)) (q (w 0x2a435586651415 0x281c27e818714a2 0x105412583dd016e 0xf1c2f08ab887bb) (w 0x384132884e87bf 0x2dc2bd43e58186 0x13f40d683e504e2 0x21c43a8a0b140e))) (q (q (w 0x92c09c83df10ee 0x7e43c783dd10b6 0x94446c82ee810f 0x39c5c882390566) (w 0x1d3411082931416 0xe843b78b53025a 0x2a405b80b30d56 0x1b1445e84a881cf)) (q (w 0x21942d780e68743 0x13fc27e81ad10ea 0x21c20a8165140e 0x163c39e408783f2) (w 0x210404388fe81cf 0xa7c28e85e8810f 0xeb431284b287bb 0x1c640738250875b)))) (q (q (q (w 0x2e34370865d0c7e 0x1fe2073c5150b56 0xfec50f43df83f2 0x29cc12083de87cb) (w 0x213c1e18275101e 0xfec1f287e10802 0x20d21efc4031082 0x2d5442c41e783ce)) (q (w 0xbcc43b43e58dea 0x79c20a83e510b6 0x1fcc0ea886283cf 0x15441e087250dce) (w 0x11dc16185c50b8e 0x79e179841703ce 0x105c0aa84b11569 0x3ec031804e87cf))) (q (q (w 0x2a435484171592 0x1e321f5c2f3016e 0x21341f5814903ce 0x127c2e28ac907ce) (w 0x2a435483cb082e 0x9cc40682f3016e 0xf2c17988fd05e6 0xf9e2318b0a83cf)) (q (w 0xfae1e5844111d9 0x3f640b80fd1765 0x87a226c44b0fdd 0x79c2b4421f9526) (w 0x171a228c7f71682 0x114e20b81d583aa 0x1fd2015c02b012d 0x292431e445588ea))))) (q (q (q (q (w 0x1f8c3f482bd0b6e 0xc743f58821080a 0x1394093815b0fe6 0x114c3f785150b4e) (w 0x2db43fc8a2d1436 0x1cdc0a7802a880b 0x28a41ca83a90422 0x173420284591486)) (q (w 0x1f240338b6d0ff2 0x114c3f785150352 0x115450d8a2d09ca 0x2b6c00087e88057) (w 0x2eec272804f0fe2 0x10163f587f90c3e 0x1012029c15d00a5 0x1f22202c7f9090e))) (q (q (w 0x1fc43f480010896 0x12b4560445789ca 0x1c341988a5a88db 0x12bc56044738962) (w 0x207c20b847301f6 0x1f8c239c4850056 0x1bf417c873688f7 0x1ddc38c870d16a6)) (q (w 0x1fd432588a10152 0x115c56d8625102e 0x105c23d87eb145a 0x1fbc2d384050056) (w 0x101422c80fd08a6 0x115e22987ef0b4e 0x1743f5869b0fd1 0x202439b84810166)))) (q (q (q (w 0xe541d783b30676 0x18943e484b90f5a 0x114c3f78417164a 0x2daa19dc14d08da) (w 0x1fd434187111146 0x10142e684570676 0x1faa1d9c4530fde 0x23b438684b1113a)) (q (w 0x1f8c40f80fb014a 0x1a0c38b88df0766 0x4240a6833b0fea 0x169c015841708ae) (w 0x10142e684530fde 0x19b410f87c88677 0x17c03184b10e6e 0x3ec05288ed0e1a))) (q (q (w 0x114c20b8109029a 0x87e01587e3103e 0x228c53e8ab1013d 0x1cf405487110e1a) (w 0x11cc25788170fd6 0x1d5c22287e915b6 0x105c3f1881f043e 0xcec2e684590056)) (q (w 0x101422987ef0a2a 0x2ecc40b8b4e813f 0x116422987ef0b9a 0x87e059809f080a) (w 0xdc2a283990ab9 0x1cf44c78687051e 0x1c8c39388910dfa 0x1fac24487771106)))))))) (q (q (q (q (q (q (q (w 0x11643f887e50002 0x13cc28a85cd0b4e 0x87c3f481a90f92 0x101422987ef013e) (w 0xde50d84550676 0x159204fc5e108a1 0x1c6437e85c909ca 0x145440b84450bd2)) (q (w 0x1d5c110809f0fee 0x53c0a683950e6e 0x1fbc20b84b50966 0x1fa43fa803708a6) (w 0x1c6437e82f8843f 0x53439b88170bd2 0x114c3f78515029e 0x2db45a287f88677))) (q (q (w 0x139419d811b072a 0x16b401b84170b92 0x145410f84290fd2 0x1fd422987ef0fee) (w 0x1c3204fca4f013e 0x11d404f411b81aa 0x46e06f811a813f 0xc7410fc12702b5)) (q (w 0x268a19dc11b07ee 0x16d43fe84e7024e 0x188c3fb833b0fd6 0xac01b86250fea) (w 0x1fe420b84530fde 0x2892015c09f0c3e 0xaf4264403781c2 0x105437a87f6813f)))) (q (q (q (w 0x1fdc3ca85688677 0x36c3bb433b8676 0x101606d80fa8767 0x1fd2228c2750f91) (w 0x1fe43ba84558c0a 0x115e3fb84010676 0x115c2fe87bd08a9 0x15a4200833b0ff2)) (q (w 0x198222ac7f707b6 0xecc0aa4457843a 0x46a1d9c45908d6 0xc7421483f5171e) (w 0x1b9c368815b094a 0xecc1e087250e52 0x13f43ab87ef027e 0x1fe41e18a070166))) (q (q (w 0x17043fa83a50676 0x1fdc22a87eb080e 0x3a441187b08767 0xaf416187e30eee) (w 0x101c1e183b30566 0x11543f5833b0ff2 0x168c20787b08767 0x1ddc074882304da)) (q (w 0xacc15e82c30fc6 0xcec3fc84550fd6 0x29433787c488db 0x103c06d8143015e) (w 0x116422a87eb0f2e 0x11b45fe846b0eee 0xecc49e83a50a7e 0xf32239c33b0ff2))))) (q (q (q (q (w 0x15fc2c68907060a 0x23444518ab715fe 0x86410a86cb0d92 0x2a442768b810952) (w 0x14fc5fe84670b66 0x11cc3ab43cd874a 0x1fc43f283cd0876 0x24f43f4833b0ff2)) (q (w 0x154a1d9c46d0766 0x1ddc39b840f01b6 0x4fc09c81410eae 0xecc3de87f488db) (w 0x11543f587f708da 0xafc28085c68767 0x1ff41d28bee88db 0x27b2239c4f10fea))) (q (q (w 0x2d043f5447b876e 0x6243cd448188aa 0x121613a83550fc6 0x19dc0c48b770fc5) (w 0x11641fb831d09c6 0x2de43bb80db090a 0x1bdc20789211146 0x18843fa87fd08e6)) (q (w 0x1fdc22a87eb0902 0x13c419d87f90b66 0x1fb219dc3b30f92 0x22ca19dc33b1436) (w 0x1c5c49086db065a 0x1f72196c4bd0e22 0x2a0a1d9c6c91146 0x10e424c815d034e)))) (q (q (q (w 0x14542d383a509ee 0x10e41d984a082bb 0x69e1d2833b0b9a 0xb6e21c85a905b5) (w 0x69a1d9cb570899 0x2c120d3c7e9127a 0x2df4341844d8b22 0x1fbc336851509e6)) (q (w 0x22a444044558b52 0x6ae0d583f288e7 0x12063e68be70661 0xfc21f4c89907d1) (w 0xe1c1f444858786 0x84c1e743878716 0xfa615e8b108717 0x122620780db1455))) (q (q (w 0x1dda242c4070909 0x75a244c1390912 0x75e29f89211146 0xfe224cc48f0eed) (w 0x136a133c5a304ce 0xedc2c883f1063a 0x12d61a48aec87f3 0x12e62a784910c35)) (q (w 0x9ba261c30513b5 0x1be2263c24701ca 0xbe428a84c9899e 0x20b2267c5a709d2) (w 0x2dc08d44db8c3a 0x136e26d87f88237 0x2fbc3e484fd140d 0x3fc28a81e30fde)))))) (q (q (q (q (q (w 0x42c2f483dd0202 0x1b3c32688910dfa 0xe9425286d50d96 0xa6426d87f509da) (w 0x6ac09c835d11da 0xf6c3f287f9118a 0x46c0aa84590796 0x1fb41e1840907d6)) (q (w 0x20b20d5c33b0056 0x17fc01585e10c4e 0x23b21eec33b0356 0x14bc13844db8796) (w 0x3f445087e30e22 0x2f343f785b30b4e 0xcec2e685c709f2 0xf7426d81090532))) (q (q (w 0x11643f683eb0356 0x55401583f51742 0xf0c204811b0676 0x55404d82fc81fb) (w 0x24204dc4851782 0x2acc1aa4047808e 0x176c59540918782 0x6ae30682708237)) (q (w 0x184c3d0820d12b9 0x2e3c04d420d8bae 0x11a21aac3c3080e 0x16ac28743dd872e) (w 0x157a1f5c5cd0882 0x11a629f84e70992 0x190a242c4f317c9 0x222446883090a2a)))) (q (q (q (w 0x1f3c526815a8993 0x9fc0f4820489b7 0x9fe09f89aa840b 0xf226fc06909f5) (w 0x22341f183e10b22 0xa643af403d9242 0x13ee01c86c689c7 0x142e05480b706a1)) (q (w 0x143e0a484170aad 0x1ca297c8b71141 0x384119407383ca 0x31e1e280c683cb) (w 0x137a119c491070d 0x16b42db438789fe 0x135e30c84d689bf 0x149a0b6c40302d9))) (q (q (w 0x16b427545278a06 0x33620180cc89d7 0x1762261c4030985 0x16b435c453389da) (w 0x5d61b781748a9f 0xcca16dc3fd05b5 0x100c0ae43338612 0x75e2d981d682bb)) (q (w 0xfe2196c4e90659 0x10040f643f98b0e 0x57e2d6815e83db 0x13ea2a8c009059d) (w 0x71c358455f8016 0x11ac1658bfc8ad3 0x7361ce81cc8597 0x1a0a0eec1dd0989))))) (q (q (q (q (w 0x37c384457b8b9a 0x87c402457d81aa 0x2e4a2c7c80d101e 0x16562cd834917c2) (w 0x165e1dc83ff0ef5 0x21cc41f816706f9 0x1f7c4358b2503ce 0x9cc3fb4167909a)) (q (w 0x1f3c20e81208b33 0x20343c684dd07d2 0x62418e8b190552 0x2aac0ad869d00f6) (w 0x1bdc23489211146 0x16cc4158be50442 0x1662154c4bd0a7e 0x37c40682df016a))) (q (q (w 0x1a407d8ae501c2 0x16b4154874b029e 0x218c0f3883f155e 0x21dc43984e509fa) (w 0x102c51f810f0b8e 0x59e0d487df02ce 0x79e468888914b9 0x9b2154c2471469)) (q (w 0x25cc3c642df8c1a 0x100404582ed10ee 0x10760b38859074a 0xacc1618a350f19) (w 0x167e467878c8b33 0x16de05a80a70d51 0x1f5a2e0c2750fbd 0x1db439d813f0afe)))) (q (q (q (w 0x59c42c83fd0162 0x176e0588a010bb3 0x112c2efc43b11c9 0x59c42c875510c6) (w 0x21622f2c33b0fbe 0x16642ec81670bbe 0x1704406833b0482 0x17944e384630b6a)) (q (w 0x9dc0b388590aaa 0x1b2420e45d98fbe 0x21cc2e0880d111a 0x11942cf441d8bb2) (w 0x107436288790186 0x59c42c83fd0772 0x90443b85c1101a 0x170440689fd0676))) (q (q (w 0x167e0458872883b 0x59c2ec841d10b2 0x21ac1fe801c883b 0x17060b38859083a) (w 0x1cec3b645d989da 0x16c40b38859014a 0x5f427488628bbf 0x216443583fd00ee)) (q (w 0x1a411881bf02ce 0x1de20e887309fe 0x1dc35481951419 0x21cc20e83870bbe) (w 0x9f203bc5d9138e 0x21641fe83b90b12 0x271c231807702ce 0x1de2ec816710b2))))))) (q (q (q (q (q (q (w 0x176403b855b0839 0x21ac1be887280ef 0x59c42c841d07fa 0x1e944348a0c84fb) (w 0x13a4431817d02ee 0x21ac20e801d0f86 0x1dc09c878d07fa 0x8c40df816710b2)) (q (w 0x10740a0874b00d2 0x1dc13e816710b2 0x7427285c0803b 0x9042cc85da803b) (w 0x191c43b84630b6a 0x7420e833b04fa 0x176a03bc16710b2 0x203415e84630b6a))) (q (q (w 0x9f4323887700ee 0x216400e841d0676 0x354354401d82ce 0x29c335407781be) (w 0x273213ec241016a 0x21cc4318aaf074a 0x13fc27e893b0876 0x21340b38a0310b2)) (q (w 0x1db405c883f003a 0x3ea1bec12d0162 0x2d403b837d081e 0x7442680a702de) (w 0xdc203bc0b9107e 0xe0c1e883bb077a 0xdc613a880c82df 0x1f7c07d85b70962)))) (q (q (q (w 0x74426840f00ee 0xdc21bec0b9107e 0x74426837d01c2 0x1dc3ef80b9107e) (w 0x189c1a68aa286e3 0x21fc1fb811d0c1a 0x9d440680e104fa 0x1f0c0b38b41081e)) (q (w 0x2e441f801d109a 0x1de1b880770fbe 0xc2402e84f51051 0xfec0a08845074e) (w 0x14040ae8a2286e3 0x1fb42aa84c10676 0x1fa20aec19f009e 0xe1e21c837d81fa))) (q (q (w 0x14541cf8901166d 0xef627987ee8777 0xfca114c22f0451 0x43c027441d876e) (w 0x11544cb857a821f 0x126222ac7ef0b9a 0x1d2244c4890272 0x17842aa84550c4e)) (q (w 0x1fb419d84390bfe 0x11ac3eb40758056 0x287c3fa44558272 0x3f449e87e900ea) (w 0x1d5a03ac02b0fda 0xac3f6813f015e 0x33427e87ee8933 0xcec3da85c70fea))))) (q (q (q (q (w 0x29d227ac02b0fda 0xe9425486cb02da 0xdf401587ed0676 0x1d43fc87b50fea) (w 0x3f449e40758932 0x1fb41c3833a82db 0xb0c22a43878056 0x5b41c3807488ab)) (q (w 0xdf203ac02b0fda 0xac3f6845902c2 0x24dc26f437d8676 0x26c3f4815f82be) (w 0x1fd43f7851506fa 0x171c27284ff09fa 0x1d41c3833b0f2e 0x1d601587ed02da))) (q (q (w 0x1154477409b88a2 0x81c0cd85b314fa 0x2c641fa85a304da 0xe1c01587ed01c2) (w 0xcec3fc85cd00ea 0xac3f6827f0eae 0x173404d87e308b2 0x1fe407e87e90b52)) (q (w 0xac3f6816d0676 0x168c16f85c486fb 0x1f8c1be80e107ea 0x18341c7409b8136) (w 0x28941c682df8b8a 0x26c1f780750f92 0xfbe4688b8a86fb 0x1fb40b684a30d96)))) (q (q (q (w 0x1fa422c83870056 0x1e5c5b4445181fa 0x1d5c1d88079008e 0x4fc404849d0e6e) (w 0x114409684890282 0xac3f6815d0fea 0x26c1c680750f92 0x9ec3fa404786fa)) (q (w 0x116401587ed034e 0x1fbc1be87f901fa 0x19cc4ac4047808e 0xd1417f831d00ca) (w 0xe1c3cb83f307ee 0x15401587ed02da 0x1f2401b804715ae 0xac3f683a500ea))) (q (q (w 0x15c468816e80f3 0x12a44ac85410d96 0x5b41c387f11702 0x139401587ed074a) (w 0xcec07e87e90b52 0x87401b83f7063a 0x11c03a87c90fea 0x1f2403c8037175e)) (q (w 0x15e27287f500ea 0x2484591870b0fc5 0xedc18e8b7d0d5a 0xdc1f983f70b46) (w 0x1fbc25e80fd0fd2 0x1e5c272805709f2 0x11c03a87c9070e 0x171c01587ed02da)))))) (q (q (q (q (q (w 0x1d5c0a18556806f 0x118c22a827f0eee 0x100402a85cd0b6a 0x10e42d480370fd6) (w 0x11e01587ed0676 0x1fac3da83b30f91 0x1fb419d8439006e 0x257c1de40578056)) (q (w 0xdc3f587f10002 0x1ddc0a3855680eb 0x17439b873108ca 0x15c3fa80750f92) (w 0x1543f180470ff2 0xac3f6833b0872 0x11e01b87eb0772 0xdc3f586c101f5))) (q (q (w 0xcec21c85a900aa 0x1cdc0a3802b0fda 0x11c2de877700ba 0x1fac21c84010772) (w 0xcec01587ed006e 0x1f245d88000808f 0xdc3f587f1008e 0x23b202eca23008f)) (q (w 0x1fe42e6846304fe 0x1fbc2d38adb0c3a 0x100419d805d09f2 0xac3f680370fd6) (w 0x1eea02ec0470fd2 0x23b403ac13f0532 0x1f2450384fd0fde 0xdc3f584010676)))) (q (q (q (w 0x1743fa80470fd2 0x69203cc02b0fda 0x24c49089710b02 0x26ec36485430a82) (w 0xa6422084a91702 0xc8c2dc88ed027e 0x1fac200833b0fca 0x1fb41d28047006e)) (q (w 0x1e427b821d0056 0x1a52023c05d0fea 0x1fd43e489a50d5e 0xb943fc805709ea) (w 0x11c19d85a90872 0xc8c01587ed0802 0x15e47680370fd6 0x4fc0238bb112b1))) (q (q (w 0x100419d80570882 0xac3f680370fd6 0x1762c6896c808f 0x1fbc3fc85a707cd) (w 0x171c2e284f90c3a 0xa6409f80370fd6 0x1fb419d80570882 0xdc3f584010056)) (q (w 0x11a02bc02b0fda 0x15c3fa83a50646 0xdc3f5802b0fda 0x185c29e811e806f) (w 0xb5c464859d0312 0x11943bb897301b2 0xc8c2dc873108b2 0x1f8c1d987f5043a))))) (q (q (q (q (w 0x1fb419d843904ea 0x10543f483b90056 0x11e01b840f0fd6 0xac3f68a090675) (w 0x103c3f584150fd2 0x1874158402b806e 0x11c3e482a30002 0x1fac3f4802b0ff2)) (q (w 0xdc3f8840f082a 0xfb436581cc8057 0xe5c19089bc806f 0x116c1df88d4808f) (w 0x1e62a18b8080af 0x2d0a04dc3a51679 0xd842f140fd8282 0x241a08fc43d0942))) (q (q (w 0xd4c08d415d8dde 0x5b626c88448237 0xdb41da83890111 0x20402f8095011e) (w 0x2d40f2887e8113 0x69e17b8b7c834b 0x175411f82c50c51 0x9ee21d883e847f)) (q (w 0xa8e536879f0ab1 0xac648382150a45 0x25c2162c9b70fb9 0x16a414e86410b1a) (w 0x10e425486cb11a2 0x213400e883e85ef 0xd86246811a8677 0xb6a1b6c43907a1)))) (q (q (q (w 0x39427d437d88c6 0x11043af438781d6 0x59c42c438d8872 0xece07988428763) (w 0x14e28a84f300a5 0xc7422c83b707e1 0x10e4066816100a6 0x10e41fe8052819b)) (q (w 0x3cc3b041618772 0xb0c5fe43b58ebe 0x100c1998392877b 0x16a42d388368667) (w 0xee41fe836c8727 0xefe079801d0b52 0xf661e1840707b1 0x12a1f3c8930bd1))) (q (q (w 0x23440d3404b8b52 0x145c2a280590076 0x26ec5c088290d96 0x13cc1d280cf137e) (w 0xee11081410612 0x162c37b88a307d1 0x20d202cc88b0aba 0x100c06641a78766)) (q (w 0xece2e68454819b 0x8321f6c4390c6d 0x2c4015420d8c32 0x114609f89c88163) (w 0x157a244c2990ec1 0x14a24cc0150022 0x14542d6857b089a 0xe641ba833c889b))))))))) (q (q (q (q (q (q (q (q (w 0x2ff21bac6f90d2a 0x16b426444f58a8a 0x13cc22644c989e6 0x1824251444d8612) (w 0x1124227849889ef 0x113e4528adc8893 0x139c5bd4185830a 0x5a42984523897a)) (q (w 0x72298c2190a32 0x6022adc0f3147a 0x16cc11e418183d6 0x46a11ec72b0dda) (w 0x146c188411b8906 0x139c4be43118a2a 0xb2e29f82ca8907 0x15a2afc58d117d))) (q (q (w 0x21fc0154057885a 0xece2d983b28b03 0x12061a9848d0901 0x10b62e7842d12dd) (w 0x1f62261c8d10985 0xaa1d1c51f0746 0x1c744cd458994ae 0x4322ccc5a90d6e)) (q (w 0x16de22285990c9a 0x9220b9c1730055 0x95c01542498496 0x2e605c802a84af) (w 0xaa055c0ab0055 0x2b401540a7814e 0x2d605a802a815b 0xaa05fc0bf0055)))) (q (q (q (w 0x904015417982f2 0x94e129802a8483 0xaa121c2430055 0x5fc015417b82f6) (w 0x61e125818682ff 0xaa12ac2550055 0x15b401545c192ea 0xa86150802a8adb)) (q (w 0xaa2ecca150055 0x1b7401545db8e8e 0x178e554802a8bbf 0xaa2f2ca9d0055) (w 0x2a8c01545eb8e6a 0x17c63c9802a8bdf 0xaa2f9cb130055 0x2ec01542a7854e))) (q (q (w 0x55e0ab802a8177 0x2762060c24b0181 0x12ac01545fd8496 0x18165ad802a8957) (w 0xaa304c9610055 0xbc015460b9076 0xabe12582ae805f 0x6f226bc4d70055)) (q (w 0x70c01541bd8496 0x1de03b802a8387 0xaa13ec27d0055 0x92c151402b834a) (w 0x29f40d8819a834b 0x11ca125c0fb04de 0xd3a151c2c30442 0x24dc1ea434f8b0a))))) (q (q (q (q (w 0x179a1eac5a715c2 0x9fa2c2c2990b52 0x2bba2c1c5830b1a 0x7840ee46138b9a) (w 0x76079801c83bb 0xd2a05ec3ff0179 0x20ca30dc0af014a 0x2bc05b87610a0e)) (q (w 0x257c4268845097a 0x212c27680b516ba 0x141e20b804f164a 0x492311c2930ec1) (w 0xe7c4518ab715fe 0x1b5c10a82190732 0x16b426f84691116 0x13a42d984bd0612))) (q (q (w 0x2d3442641258a7e 0x2e441981250a2a 0x211420b8815108e 0x2c944258b6d109e) (w 0xacc5b189e8873f 0x62413782710482 0x14fc2e681271556 0x213a234c5150b66)) (q (w 0x794426846916aa 0x13a4283841716ba 0x18f2234cb251096 0xaf41cf444f889e) (w 0x20041398b6d109e 0xe7e422804f08d2 0x9cc053824d0ad9 0x105c0ea839e88d3)))) (q (q (q (w 0xe7e2f0846883ab 0x3dc07880490a71 0x24340dd820511f2 0x5ec12681bf04ae) (w 0x1e0413987ab014e 0xfec31784390766 0x9641cf85a10b8e 0xe7e27f81d51086)) (q (w 0x13ac36f89170705 0x1a411881bf02ca 0xfb436580cf0e82 0x171c1fd84e90612) (w 0x210c50388330872 0x11a625e84ff03aa 0x1224283c52f05dd 0x8c43a080b10282))) (q (q (w 0x11a4422452f8422 0x17fc0ea8627073e 0x258c1b5439f8bc2 0x1d0429e80690aea) (w 0x1b2c39180cf0c06 0x212c1f684ff0a5e 0x100c422844d0612 0x20cc5e884390b52)) (q (w 0x17341cf827315b6 0x210c2f085bb057a 0x10e40af436b83aa 0x21141fd862f0a2a) (w 0xe7e2768bd10b8a 0x57e276851502bd 0x48c17782bb0f01 0x1d84140868d027e)))))) (q (q (q (q (q (w 0x3dc05881d90b32 0x64c14481e9040a 0x13402485e50422 0x24342b681bf0376) (w 0x29c0bd85c7049a 0x100c0af884509fa 0x178412c87ab0872 0x48e0ea8843073e)) (q (w 0x48c140c0b91065 0x213c13986471096 0xaf41e6412386d6 0x13f45c588448577) (w 0x234415d884f1232 0x211c09f84a90d96 0x1d8215dc3a5102a 0x100c15d836b8162))) (q (q (w 0x1ef442581d51086 0xaec21d836a8577 0x213413981d51086 0x2dc36941238246) (w 0x1a40a38b5315ca 0xdae13980b88577 0x2e2a091c1231066 0x10e42f3871711be)) (q (w 0xf1c42788330b9a 0x257c42285af0f6a 0xe7e14a81d51086 0xf1e21c840302bd) (w 0x4fc226ca470215 0x2cc15d87610f02 0x5a43a085430a82 0x1bf426282f90aba)))) (q (q (q (w 0x1c5c38c864d0db6 0x2dec2f483070e3a 0x13a425e8815108e 0xe9428a82950b5e) (w 0xe7c42583c71066 0x754421895f108a 0x1104059876085f3 0x212c1e3883305f2)) (q (w 0x21140ea8843073e 0x2cc31142f992be 0xc9c0c781fb05de 0x228c0ad8aab00f6) (w 0x1c0c37b868d1242 0x211c110814117ca 0x13a425e819f1086 0x213c29f85310b66))) (q (q (w 0x257c42285af1096 0xbe442687bd0dea 0x1e020fdc1d50246 0x2cc15d8761063e) (w 0x75442181fb0e82 0xbe442686f5109e 0x154c05781e483f7 0x50c12680fa8577)) (q (w 0x15e409580a501b2 0x10ec3b082bb0e82 0xaec2288760849b 0xc24126803b0e82) (w 0x14fc0fd88330806 0x1bd4425884f074a 0x16bc17c884d0f7a 0x211c4af884509d2))))) (q (q (q (q (w 0x48c40081d51086 0x1a74286884e8077 0x10842c385911232 0x2114085864109fa) (w 0x193446889210dfa 0x1b3c4268309060a 0xf5c36a86cb0d92 0xe9427684a905ee)) (q (w 0x4fc21d85b1102a 0x59414241fb8526 0x8c442681bf049b 0x7ec42587bd09fe) (w 0x93215dc43b0526 0x21340df82950872 0x1a43de84ff0462 0x210c01d83fb0c5e))) (q (q (w 0x594536424d83aa 0x2bc05282850da6 0x10e41e3884509fa 0x1a415d8761052a) (w 0x200401d83fb0c5e 0x210c126884b0246 0x8ec0da42f983aa 0x294369819504de)) (q (w 0x8ee03487ab03ca 0x8ea183c13907ad 0x2c540954327815e 0xccc15681ef028a) (w 0x156427e8845030e 0x654137824506f6 0x2bc0f280a50da6 0x1d843d5832702ca)))) (q (q (q (w 0xfec31780690576 0xe9409188010076 0x212c27681d51086 0x51617c884d049a) (w 0x16fc0c381c70f41 0x9141bd855909fa 0x654332826f0b3a 0x79411d80a50da6)) (q (w 0x21340a28429015e 0x1a415d876105f2 0x20040ea88430f56 0xec31783fb0246) (w 0x14d410281bc828b 0x16fc3a985f50bf2 0x19940ca87bd034a 0x6e43ae8558834b))) (q (q (w 0x16742d081a509fa 0x1b4c0ca866504de 0x7943d580f9014a 0x10a421c884d0f7a) (w 0xec31781d51086 0x6960918801028a 0x19145be830302d9 0x163428986cb11a2)) (q (w 0xa544b887d9019e 0x5b61d381410b62 0x14fc427865f0065 0x88407a8b810a26) (w 0x1eac3de884b09da 0xe9c0a0803b07f6 0x75442181450e82 0x694091880103ca))))))) (q (q (q (q (q (q (w 0x13f40bb816c81eb 0x23440198b7d108a 0x16342e686cb109e 0x213414a8971019e) (w 0x1eac0f281a501ea 0x16c41fd81231002 0xe9c0a0803b0c5e 0x75442181450e82)) (q (w 0xbdc4264033815e 0x1d840fd884b0f7a 0x1d040a083a70066 0xec1fd862f028a) (w 0x20040d081d51086 0x9d43e940338246 0x3dc15f403b8066 0x11ac161845681eb))) (q (q (w 0x14fc01987d309de 0x212c091c1d51086 0x135a07ac0f50283 0x1eac0c1880113fe) (w 0x213407a8033109e 0x51601989fe81eb 0x1bea0b6c24113f5 0x2c413684890566)) (q (w 0xec400824101da 0x10e401987d3043a 0x4b40a280b91066 0x6860ea884301ea) (w 0x12a4244877d0da9 0xb3c1d28403054e 0x8743d5802b0566 0x210c21c80330fa6)))) (q (q (q (w 0x68442289fb03aa 0xcc0a280b91066 0x17120d0c0f5025a 0x684425861d01ee) (w 0xfec565862e8343 0x13e407685ee834b 0x1ca436881a50b8e 0x4ac01982c31102)) (q (w 0x68442785b30222 0x51407a81d51086 0x27ec0d0884f0282 0x7e42ec40f58066) (w 0x200407a87810066 0xacc2c041418076 0x213c2d981f908e6 0xec40080d90282))) (q (q (w 0x51c3a0821b025a 0x50c24480330fa6 0x141a01dc0f50f02 0x160441982b30b52) (w 0x86c09681f90172 0xcc3e981470e82 0x50c3b084410912 0x1e0406c81d51086)) (q (w 0x82c083414181ea 0x91c30b861d041e 0x232445a859d048a 0x504427897305ae) (w 0x116407a878101b2 0xee01989fb0076 0x41e317843b06e1 0x1d840ea884308da))))) (q (q (q (q (w 0x1d0401d884d0286 0x1f4c07a8781028e 0x100c1e641418066 0x68641982b30876) (w 0x135c05c802b109e 0x212c0a281831002 0x1eac42381410eea 0xcc0ea8843102a)) (q (w 0x1e040a18761025a 0xee01d884d01ea 0x170207ac2bf1099 0x25c25b802d0bb6) (w 0x12a425183950256 0x200407c83ef0d96 0x41c3a082290306 0xec3d5813f0876))) (q (q (w 0x1f4c56d88330806 0x210c019802f108a 0x18840a2877503aa 0xbe0a280b0805b) (w 0x3d4017802d0ec1 0x27ea016c84b109a 0x21343ba802d0be2 0x212c0a280330f56)) (q (w 0x110421c88ec805b 0x5b204bc1d51086 0x181207ac033028a 0x3c40e880950092) (w 0x200407c8209045e 0x12a422c83950306 0xfbc3a086cb10fa 0x211441983fb020e)))) (q (q (q (w 0x18745ab8adb0b8a 0x25c425803b0f56 0xb401987d3028a 0x210c0178761027e) (w 0xa0204ac0f503aa 0x228438b88df1716 0x75442188450b4e 0x1d02083c145012e)) (q (w 0x1df4108821b011e 0x16642db804900da 0x3e40e883fb0c5e 0x79415985c704de) (w 0x41c05a802b09f2 0x212c01d80330fa6 0xb42448145012e 0x210c0178761027e))) (q (q (w 0x25442780f503aa 0x27ea016c03313f6 0x51405a402f8066 0x4fc3be859880db) (w 0x1d84244883307f6 0x74405880b914fa 0x7942c0826f0566 0x25c017824100da)) (q (w 0x75442181450076 0xcc3e9802d043a 0x2e40d08a34805f 0x1d8409f81230f02) (w 0x135c0588241109e 0x210c40a87ab108e 0x2134016814503aa 0xb601989fb005e)))))) (q (q (q (q (q (w 0xbe3ac829d1019 0xce295817f09b1 0x22344908a3b07c1 0xee23085410652) (w 0x63a036c8dd0f9d 0x5fc2e040418082 0x23e2f185db03b2 0xcc204ac4450b09)) (q (w 0x25e2058a59018e 0x31e182839d0679 0xfc425985950d7d 0x11e41a340f58b36) (w 0xd4c04b410788e2 0x48e3d4801c812f 0x14fc2c6879d07f1 0x2cb44fb820c8283))) (q (q (w 0x1f020a2c61906c2 0x5b621d813f074a 0xed20a0c14107a1 0x11dc26d418385e6) (w 0x2260a38088831f 0x175c0cc85fd0bf1 0xc242748a4a8333 0x2ada0d0c5ad1716)) (q (w 0x14fc49088a3069e 0x6e6304801a834b 0x1ffa0dec4e909bd 0x9ec3b641d1963e) (w 0x27843ff41d5871a 0x2104079884e83cb 0xeac09e84a883f3 0x7ee3de801a827b)))) (q (q (q (w 0x180a104c55f1651 0xea4288420b91ea 0x11e403f8118841f 0x4660df801a80ff) (w 0x178a0bdc17b0035 0xe9c1eb421b81c2 0x8a62d684030612 0x6a117c1a50ded)) (q (w 0x11140af423b92be 0x16a41c68638849b 0x18c00d427b803a 0x103c06a834480c7) (w 0xa061f384a481ab 0x182a0ddc1bb0035 0x4e42ff82590162 0x3844b242bb827e))) (q (q (w 0x1d8c0008761057f 0x1e0217bc75f0ece 0x1e1c3bf8001057e 0x139417b81310f06) (w 0x5cc0df80b90162 0x6034812d0456 0xd441188a3915c5 0x2d403484fb0e12)) (q (w 0xb3c2ef826b01a6 0xaec00482410002 0x1dca000c1c30bb2 0x2d4053870f026a) (w 0x600081c30bb2 0x18140cd841714f9 0x2d43b941bf8bc6 0x1e0c0df80dd01a6))))) (q (q (q (q (w 0x176415d812d0262 0x402741bf8002 0x615d81bf0cc6 0x13e384813f002d) (w 0x6fe09f81390e9d 0x29c00b81310ee5 0x3745b94017816a 0x4b41208417002e)) (q (w 0x3641208b70802f 0x5e00b850f002e 0x2d4053847509f5 0x1da00bc0b1002e) (w 0x20d40d38843158e 0x2d4c1fd840f0387 0x1d0c05c80a7009e 0x216c05887630276))) (q (q (w 0x2d400b80010f06 0x1d84191827a8277 0x1dbc0278b53081e 0x29c47681bf0c56) (w 0x5c00080b10172 0x13e09d813f016a 0x13c09881390cc5 0x124424c4017802e)) (q (w 0x2417d404f891a 0x1aa42ee84fa8277 0xaee3108b4084f7 0xd2c1ab827b05ea) (w 0x13ec354800906a2 0x46e30f811a84f7 0x7215fc2e50039 0x15dc0c142e586fa)))) (q (q (q (w 0xbd651b801c8307 0x7217bc4e90a9d 0x100c0e642db85b6 0xa5e2d38296839b) (w 0x31a17cc5a906d9 0x45400e40c78806 0xb262a582c8822b 0xda16ec3ff05b9)) (q (w 0x13cc1dd40378806 0xc9e2d7853085f7 0x7201dc5b90075 0x16a40e243338ea2) (w 0xb162d982c4838b 0xf2151c1350545 0x784158403d8b72 0x742d482dc83c3))) (q (q (w 0x13fc00d42b18612 0x8ae115801a85bb 0x6a116c22d0035 0x13f400d417382e6) (w 0x8c6118801a868b 0x6a112c2250035 0x19c00d406980d2 0x186030801a80cf)) (q (w 0x6a0bcc1790035 0x64400d41b18362 0x64e0c9801a8323 0x6a0bbc1770035) (w 0x6b400d417d82fa 0x6560ca801a835b 0x6a0dbc1b70035 0x67c0cd401b836a)))))))) (q (q (q (q (q (q (w 0x6d60cf82348337 0x1aa11ac19f0a01 0x16cc309406b833e 0xd3e0bd84d4833f) (w 0x12f437f892309d5 0xb7420b8bc686c3 0xdc616e85c686db 0x31c2a6437b89f6)) (q (w 0xafc4d486aa818f 0xdec20786d30646 0xdb4384805b0d4e 0x178409d84fb05ba) (w 0xd5c1a582ff04f6 0x2d5c352405b8012 0x10e415f844b0d56 0x1b4c38486a70646))) (q (q (w 0x9ec2078417082a 0x171c09dc05b09f6 0xfd406d849c8697 0xbfc27d810f0f8a) (w 0x241a8835705fa 0x10e4384410f8276 0x43c369844b08ea 0x9ec05c86a71196)) (q (w 0x13e4352813b00b6 0x16c13b84fb0696 0x43e16e85c880b7 0x16a01ec3230079) (w 0x1bac162413b832a 0x228c162427b8e52 0x23433386f71242 0x9ec4c88385067e)))) (q (q (q (w 0x2362a08321074e 0x16a162c4390d01 0x19c03181b1159e 0x111418483d48363) (w 0xcfe0ca826a85fb 0x2b9407d80dd00b5 0xd2c031805a8697 0xd5e052805a86a3)) (q (w 0xdee0ca80eb04e1 0xf0c2668ba1071d 0xe1603480fa86fb 0x38407d84b106ad) (w 0x34c02d43578d7a 0x34402d438f81ba 0x2cc41a40d181ae 0x12445de88f0873f))) (q (q (w 0x1ebc06f861a874f 0xdec30685c48757 0xcc405882731006 0x1ccc1d583f307ea) (w 0xfd2198c481074e 0x8e070802305be 0x4161d38331020a 0x232a16fcba10045)) (q (w 0x2d44401433187f6 0x2c413b827300d2 0x216426787430296 0xcc442b85c50c32) (w 0xf0c41a88510612 0x66a198c3fb020a 0xd1416a860d15a2 0x1714501826f04da))))) (q (q (q (q (w 0xd1450143a781c2 0x200c1dac2750757 0x4142d18331074e 0xffc1cf410587f6) (w 0xdf2082c1051086 0x66c135433181c2 0x9dc05c437d8ad2 0x200c12083a6873f)) (q (w 0xffc11a884304ea 0xfec13b85c71196 0x11321ddc39f106a 0x1b6c0de43cd8262) (w 0x214428a85e90e2e 0x11141dd83fb0476 0x6f608287630532 0xeec16e83fb1661))) (q (q (w 0xf840de885687c3 0x69c24a8144837b 0xf2c1f081bd10b2 0x23220a2c1050f5e) (w 0x35c1398803032a 0x20d41dd80b9062a 0xb3a0a2c783028a 0x594138801b0456)) (q (w 0x2e40a880e7032a 0x1ebc0d880fb062a 0x39c1b5880281cf 0xa6416e88570222) (w 0xd1442883e50ec6 0x37418a41bd940e 0x6f41b5880301bb 0x4141dd8145037b)))) (q (q (q (w 0x44c241414587f6 0x214442c8309088a 0xf8442b823b0dea 0xeec082876307f6) (w 0x2162089c145106a 0xfec08982990dea 0x2c22082c1050ec6 0x2443cd84590312)) (q (w 0x24629f89211146 0x228c1e08afb03ad 0x51605b834a8227 0xfec1b1823b10a1) (w 0x2484082885b0a7e 0x16bc05c883486c7 0x6c0b2852909d6 0xcdc0c485630422))) (q (q (w 0x16cc4598aab066a 0x12f4082885b0a7e 0xc521b5c3ab10a2 0x188408743bb96a6) (w 0xcd419b888a821f 0x12f42d3821f0a2a 0x189c2e4834510a2 0x17841fd85550a7e)) (q (w 0x2cca1f0c10510b6 0xeec3c143e789f2 0xfc61b8885687df 0xfec11d8851089e) (w 0x9dc14a810510b6 0xb9c0e483f087e7 0x41442d829507e6 0xfec13b823b10a2)))))) (q (q (q (q (w 0x6242b9848487e3 0x155c0a382710e86 0xacc161878301b2 0x139411d88510b66) (w 0x216c08788570a7e 0xfc442c85c7020a 0x9dc1fd82731006 0x281424d848487e7)) (q (w 0x155c0a3812d0e86 0x215c29f823b10a2 0x2164082885b021e 0xfec139880307e2) (w 0x210a1fcc3f304ee 0xd8c18e81891632 0x41442d81d7034a 0x6961fd85c709ca))) (q (q (w 0x3841b58a4d0f35 0x41442d853f09ca 0x69437b86d70b8e 0xfec087885707e6) (w 0x9cc40183f110b2 0xc8c0c7436384ee 0x8540908124831f 0x1ec23c8471106a)) (q (w 0x1c9c001831505de 0x1ba40c48195025a 0x3841b5836301f6 0xfe43c1818f1086) (w 0x12f42d988531032 0x14fc272823b10a2 0x1a142e3810510b6 0xfcc0d286f70dae)))) (q (q (w 0x21641fd810f10ae 0x9dc139880307e2 0x14a419c85628007 0x1bdc001824f05d6) (w 0x14fc1f981a50dae 0x43c2e3885709ca 0x21441f885af10b2 0x9dc13988030476)) (w 0xe082885b07f6 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,140200013889569),(1,1008881089764859957),(2,1769950938648330244),(4,163),(5,119860593524869),(7,2150173131189928875084353894891550),(8,119860593524871),(9,118211795673222),(10,119860593524883),(11,12281348129),(13,792724804889280552),(14,8322211925),(17,9408812373322977886391),(18,15385039450175134900229),(20,14228578388),(21,104465886265396),(22,1753174),(23,9297978754047796494389),(24,1044961022799675556),(25,8892375604548789968948),(27,4612140935321771155488),(28,80273342496881),(29,124825760307798814113849423),(30,1022627332334811936391927611432),(31,9298163434072474353694),(32,262464748901864310168371920935),(35,31435650392710207727239200),(37,309521885785499997353873653820),(39,1148549861341847756),(40,1540300897656701015),(41,37783101282031965873807442),(43,309520676712101926535529283616),(44,21103847472407261399617609205822292023),(45,9798992004),(46,15385147571205036466236),(48,79723788034088),(49,9195020328),(51,9195003944),(52,9731907624),(53,648593671881523241),(54,314470925711982442346092691487),(55,131957435981998),(57,1207024624592855044),(58,4612194980717128253469),(59,16912449588),(60,2292169806060655839928289352605728),(61,1720444884563640379),(62,389300641935232441916208542080267184160785),(63,708140088780875086135868735505),(65,4422080338314117699579800034803847),(66,345764107516461582118808967110381446242440),(67,139649050722388),(68,72543814110943728423280775),(69,69826572460119),(70,314470925970250371276353339409),(71,76473007537181201152524340),(72,8377170021391626157596038052847720),(73,37783470270965980770877486),(74,1711436586065502237),(75,15101288663),(76,10404368998033204142103),(77,99139259521504867735240772),(78,67),(79,4685981957011764863014),(80,170158797658472577358491870530887147896836),(81,2292184664666116030829683314130976),(83,1204276),(85,10537295924),(86,14295392308),(88,1286196),(90,1089588),(92,1744948),(93,10537181236),(94,572019281391968341),(95,14295277620),(96,116558702633013),(99,32704756629012436046717326385066304694514598068290),(102,65289926922153753148399701),(103,1585320401323098129),(104,10671546500),(106,1761427),(110,1008923426801508448),(115,1563319823445965355985112068680143434530871354097393958952),(119,12101532535098593370180),(121,16979255381),(122,633901168511330271976549449943),(126,1585320401457315857),(129,1139540462862303411),(130,140202765713497),(131,123315119551120690450546719),(135,139104395919400),(137,1022603762376758858507896029246),(138,3210116303932994347037),(139,972895727750545543),(140,1044931881580167208),(141,140203840512219),(143,7708187196958725059795520710180941),(144,279807395833728110513388732462),(145,572010484829167671),(146,314470926117864860111369420862),(147,1616862093603905637),(149,1144031963700273247),(151,35063018147363904603947076),(153,572010483016966175),(155,972895731307430022),(157,824250550828695592),(158,106389641527147773028442129),(160,4259929673765351157598919669376923730122047573),(162,972894629782618248),(169,886464204399440706058775552068),(170,122060220833942),(171,8993275956),(172,1148536116775346326),(173,1612358493171130438),(174,517249969260282588895380411470059869159468),(175,4612194980716792709205),(176,4612194980717128245333),(177,578500629091714717540809447373010123718722),(179,16913277052),(181,623994323909329235074583462020),(182,4280153585190527598621),(183,841834289473951534353830494214),(184,10773348923201055662084),(185,95118829191208),(186,76775681921120307311411374),(187,125905692565544),(188,90718635196456),(189,125905154768936),(190,125905155432488),(191,125905692565556),(192,8560320682279919001733),(193,139103321686044),(194,4686036006804833157180),(195,1026915284114505781),(199,572019281861730335),(200,100617059360808),(201,96218475716648),(202,100616522227752),(203,3726679203736405598293),(204,633902378470248619524872175669),(205,95668719894569),(206,100067236438150),(207,7748194943146652653865704089813023),(208,454916894853079076),(209,628940642055373859503874424974),(211,1139533865390080096),(212,1843241),(213,9482774994399517786262),(214,128104313167912),(215,126035017979635242799374362),(216,1049439328558719016),(217,15237479032577959059494),(218,1080961229026328617),(219,1044931881714614312),(220,1031427681042202664),(221,1044926384022028328),(222,631417127851395151763842859039),(223,86871888371745),(224,131949851967584),(225,554661822953191243003644510237),(226,114860497212371975826743373),(228,4686036006804832878640),(230,1585320400853245984),(231,309522188459762320574771576876),(232,9298113876332685008950),(233,1819524075560099884),(234,1135023664799686749),(235,15237582624166152552510),(236,102266259734690),(238,107598678058756990325628973),(240,2211045120312826832450082897870897),(241,34156249986663390040768556),(242,7822239228153448603702),(243,15385052987366256058404),(246,3837359664329566502943),(248,140204712886460),(250,13577312602188096593959),(252,1144053407936053374),(253,16980516904),(255,12987016787982040137816),(256,4169401061505098842134),(258,105016045478050),(260,21103888044654108532797328184570454048),(261,2576168112700828914875934930763838),(262,1148557008100360354),(263,1657386792527921169),(269,118209782341684),(271,572025879736918086),(273,262463237744553761983627837444),(274,97318524297256),(275,77078245453455433305161887),(276,3726679202636423757841),(277,97318390079528),(278,132503030833192),(279,13614269145679711944742),(280,132503030603816),(281,9445881502405955821775),(282,131957033566249),(285,15369699368),(286,15938558898967115513918),(287,15385156547615750807578),(288,12282388532),(289,12550823988),(292,837769598262722613),(293,70427898810248591974858902),(294,4612194980716524249117),(297,12685041716),(298,12684927028),(299,103366039732276),(302,972895731106103430),(305,972895729025728607),(306,4169401057653117149206),(307,8191322751510859112615),(317,15790984946377439297606),(318,109413689212980),(319,37783433390982036238041117),(320,309517654397566402960028041248),(321,14020097521897922011165),(322,37782326460230224746815524),(323,1148522919883980959),(331,1711436586065633325),(336,851275997957562420),(337,314474553264290106820507459601),(338,1139514621251829917),(339,1031424931592904756),(340,104465886863507),(341,5192928283521582344468225681096860),(343,860291444220592181),(344,55531176370198),(346,1819512527802261548),(348,508960090045538326),(349,16980517079),(351,572010484829167686),(354,14020088505352818696245),(356,4686022491058148401199),(357,314470925711955414149580980255),(359,1148522920622260386),(360,122060220833975),(361,860288145685758111),(364,124807321936022),(365,436900846740611104),(366,16175145000),(367,9408812373322977697942),(369,2353026940507877405001654595010628),(370,572010484829167648),(374,12986944725439730024479),(376,12986944727638753320991),(377,16980386005),(378,549486988999696413),(379,486444291402162261),(380,12544348973408136634450),(381,4612194980717195272240),(382,37782916828106975261196317),(383,950348591616016516),(384,9372080965826292457557),(387,287231408959931151598462992415),(390,1657456611449176161),(391,1616862092798443582),(392,54504919637412299927881261193955508294),(393,1031444175731146949),(394,123159597596768),(395,116561924366468),(396,125358017388676),(397,9371513496330056687701),(399,572010482547023901),(402,314470925711982440147069435935),(403,508967237810823213),(405,257518127749493421502366007327),(406,115154538272372861508034641),(407,32154452287398636290799854303080767508897197293600),(408,972895731307757751),(409,3579091736499086393382),(413,138552828133500),(415,855784546460819496),(416,2292184663456931943283924251574304),(418,15638241320),(419,15053020595190753755202),(421,972878135564501124),(422,16175112407),(423,8560320698773867495464),(424,7969817686545064296488),(426,999920077985456290),(427,7969961814378463600790),(428,14647106643980540108804),(429,9372026958370261155984),(432,3837377678728411529252),(434,131955958874196),(435,1144038011215790096),(436,139646433230889),(437,500955134281525274225775216432192697344040),(438,16175079464),(440,16175005736),(441,140204712763580),(442,125732454690528032794992708),(443,13577312602189103489072),(444,1076464776828543126),(445,968378385771323432),(446,623979210749956869895981416489),(447,1612349146718290007),(449,1531274456747122756),(450,972865490509766696),(451,1080982120351064196),(453,15089914065744040394769),(454,954848891298914397),(455,12282159236),(456,21103786620225480697445307646606786604),(457,125358553669749),(463,1744937),(464,240188176162233725027256369174),(465,20771540443746541889260902150129844241),(467,9408870920668224872626),(469,15369691176),(470,8892344075504718643407),(472,16912449632),(473,4686035998008136106015),(474,15369691191),(477,8265114239650051006560),(478,314470019017617729175188406303),(479,186923486994517),(480,1720444884227964990),(483,563012082607071317),(484,1004420378876600466),(486,386578382959305069783817540949022127415325),(487,1842030525603495980),(489,8855410050008756658288),(490,309517654655852345189688967228),(491,287231408959931151598462992416),(492,120960709206212),(494,12986944725439192760351),(495,1144046804959764569),(496,67704458093401600112140328),(497,12617996333166656798742),(498,140202229071968),(499,9372081024659023986904),(500,1720444884832075831),(501,314474552489441284032781615133),(502,15385147560759407583300),(503,8265114239649111080990),(514,972895727750733960),(525,12544308439912180023381),(526,999917878961684563),(529,15237582624166152749094),(530,628941247772833425907936116886),(531,1612344197774762025),(534,309520072249205631669158510624),(548,1139542661952872654),(549,454914145738465321),(551,4686036006804832895036),(552,35062427833538047541542941),(553,1876193),(554,38387896309796549945917471),(559,106389051204313617334009887),(567,122407650373614628820762655),(569,314474553264204520835401515040),(570,1974497),(573,972895727079120979),(574,2555846082366163931527589801771038),(575,2555846082063747991168796903096350),(577,1603350194404761668),(581,1148549861475803295),(587,4624780614351996501172891276730450),(597,1148518521837371444),(600,972895729294057607),(602,1144037465621373086),(604,1148557009375387855),(607,1868003),(609,15385107028362559897677),(611,118209782268051),(612,15385147569556373045333),(613,1139536612020846646),(614,972895731307823254),(615,563012082606833681),(619,1148557005482639412),(621,4685981957011764985887),(622,13208377720715113586735),(625,954848891298807869),(629,13134550210374361849892),(634,2576145823432560149684795973550112),(635,314470019017617731374748778528),(642,7181353014),(645,117111881220230),(647,123707340349576),(657,4612194980716792545333),(658,1711436585663037499),(659,37480722248663321169739820),(665,1860056472676393022),(667,1080994217999302828),(668,57430950143215849929097358),(669,100066161762334),(675,8377088297701922511241838007615575),(678,7261414632850847524486697215164482),(680,140200551833772),(683,972878135564689544),(685,1531287650819547165),(688,314468809833471633322033012780),(691,824254400864469151),(693,126035128817741066922393660),(699,16980386007),(700,34156213156237184156237841),(701,14020097521898996146268),(702,1008924524165496928),(704,104465886789684),(705,4612122919274195607581),(708,103366375022644),(711,76776087731462880390332470),(713,4422070426331175033218964986585169),(715,186923755429973),(716,15938549880221915062332),(719,9298239946887493591127),(731,37782178872753090413699084),(734,29319845722928921511911455),(736,103366375276596),(748,140200014766132),(749,1139514621251829812),(753,100617059221556),(754,124807187562548),(756,1711436585126035516),(757,104465886666804),(758,12101573067495709474884),(761,1148536114761687092),(763,100617260753055),(768,4686036005155767066711),(770,100616455241780),(771,1720444884026638398),(775,63309635595834689328913831062437380181),(776,4686036006804832895024),(778,77380661294709194334920854),(789,85771571437601),(791,14563328084),(793,9924825742699498405954),(794,131951059804241),(795,1878051628054650948),(797,1720444882952806462),(798,1720444885033427006),(799,3547445),(802,126035128795223068785541180),(804,3350811),(805,38388006981251043833643039),(806,3547421),(807,3547423),(808,3252517),(809,122060220833998),(811,3252519),(814,3481957),(816,314470926191642827008533577776),(817,123151745187868),(820,1855545176266440721),(821,7342628397935618048132),(828,38387674912839417496821815),(829,3252537),(831,14942340130748496445506),(832,1711436585126035509),(838,3547457),(840,11990861078954968186946),(843,1720444885033213983),(846,1612353545368780879),(849,14610298737421724516418),(853,1143994578694602878),(858,309519165702428384635591819296),(862,118757994446981),(866,1540279456911474710),(872,3514721),(877,3449189),(881,257522056795323183440083599368),(883,3449191),(884,3481959),(890,17114833112),(894,3481969),(895,196819360079910),(898,124826092412252981700476978),(900,1008886589873487968),(905,38388006855147505152417814),(906,208915598762037),(911,309520071880230201852717957149),(912,138548934582325),(919,88512699531280),(920,4169401061505434837074),(926,14020088513050473963580),(938,17181843685),(948,309519165997544756919495245870),(954,16980517093),(957,1531279404549447762),(968,9408663734191759048854),(970,17114833111),(995,1139528367697477686),(1002,77078245444448234050519202),(1003,2576168112700238546999185020272672),(1004,2535588435190149223542019976560672),(1005,1022576255735541137062188507191),(1017,1612358493171130455),(1021,1491011),(1033,1144039658134085701),(1046,17181630677),(1060,13577375657532292988969),(1066,108505593847455487841943602),(1071,15385039471619571621970),(1084,1540284405183602770),(1086,12987070831177568550941),(1092,3416421),(1093,2353039321721917269672125079879748),(1094,3383639),(1096,3416445),(1097,3121505),(1101,140204713017564),(1103,1148536666665402527),(1104,14020097521899197399100),(1105,3383679),(1106,3137917),(1109,3121521),(1113,13208400242012188352582),(1117,314474553264177512983009214495),(1120,314473646385385897519372435488),(1124,1148518521434792086),(1127,1148518522240098454),(1128,3416405),(1129,100067437764742),(1130,2393564522011669832017055712854048),(1131,88521356574736),(1133,15827743316089871400992),(1136,15348127969073642995744),(1140,309517654545131346151762182204),(1142,5637570588),(1144,123155839500384),(1149,100061195714612),(1151,139646433132596),(1153,131948912214068),(1154,15200554017583478210592),(1155,262470492037476332793191841836),(1157,4868370107317572902643869789896850),(1159,123157516910645),(1161,12581116358017210253344),(1163,3514709),(1168,3383655),(1169,2941285),(1171,116010759012502),(1175,954846142989500446),(1177,1135007172124975158),(1181,1135023662652203097),(1184,954863183070961718),(1186,116560447045685),(1190,1900633),(1191,3449175),(1194,3449161),(1197,257520848090868998546271764488),(1203,7261830582517546871675697781604358),(1208,2535603292888472287334577115463712),(1209,140200014921887),(1217,9371648620262064889941),(1219,103366625961301253502320695),(1220,8855464076159572877366),(1224,3514697),(1236,17114734824),(1242,14020088509750529646652),(1245,2292179711696774792755625400336416),(1256,3481929),(1266,119687567288493311217205314),(1270,972895731106103391),(1281,1900759),(1282,11806425148020893155345),(1283,1900757),(1285,139650191573045),(1286,138550679928885),(1287,29319661241973535297241117),(1288,972864940753952904),(1296,131953610063925),(1302,1900769),(1306,104465887019167),(1314,12544348968460132958237),(1319,17181712597),(1320,139650795937950),(1321,10846928735012546469897),(1322,13171538285660035973180),(1328,12138489082438096568358),(1332,4686035993059863969821),(1333,38387490355314592152240172),(1336,109413689344135),(1340,2576175540340474259280834415018016),(1344,522468140149022742),(1352,314472436869243447634991497248),(1357,131955757547591),(1359,62870636594538024132477063),(1362,454911946580967460),(1365,13208400242012188352550),(1371,1720444884832100414),(1372,1144052859925168341),(1377,38388006850629059836379167),(1387,999917878961578119),(1389,2097365),(1392,13134604257418583777348),(1397,9408974489713611079710),(1403,972895730300797023),(1407,14093884494345342009403),(1414,122408425186410819356295234),(1415,119688342092277903713206338),(1429,9445881521099331322062),(1433,1144052859925168344),(1434,14228750533),(1435,13134644787616005505101),(1436,314474553264290112318736941094),(1440,2097367),(1442,314474553190503138225203937360),(1446,16980386008),(1448,972895729294246024),(1449,118757927297159),(1450,17114603736),(1451,17114734821),(1454,2072801),(1462,2089185),(1470,12544240884268300673106),(1472,2292184663456931934276724996833312),(1477,1531279405153484885),(1479,990910679573217413),(1486,140202162692255),(1488,972895731106570390),(1495,118757323243553),(1497,1720444885033271351),(1504,122060220833927),(1507,132506722246872),(1522,1657386792662138897),(1527,13577312605488242360361),(1534,314470019017617729175188652064)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2753261 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e0c070818f1085 0x41442d85f70bc6 0x38430241a58482 0x2e42e081a7035a) (w 0x8d431381a50bb6 0xfec3d785c70b8a 0x6962608555020a 0x1c9c12b82630c0d)) (q (w 0xdac27586e902ca 0x44c05c86d7106a 0x12f4276853f07f6 0x9d4082885b057a) (w 0x15f400181a51006 0x2d4c3c1818f1086 0xfec05380b500b6 0x14fc5f287430006))) (q (q (w 0x6b6276810510b6 0x95402d81930035 0xfba127c0d5016a 0x93c42181a7031e) (w 0x1d0c0d685db044a 0x14fc1fd87af17ca 0xf8442c810510b6 0xc0d2880304ea)) (q (w 0x48402c41ad89da 0xcd419b857f0ba6 0x137434e83e900f6 0x1bdc49088a303ae) (w 0x69440182bd035a 0xc2d98819097a 0x13b4082885b0a7e 0x216450381a680b3)))) (q (q (q (w 0x4861f083450756 0x2fbc0da859302a1 0x72c16683c5096a 0x23c1fa83f70dee) (w 0x19ac02d85e30122 0x7406a80e10056 0x178405c8835034e 0x2d41f380b10696)) (q (w 0x9d440185c70482 0x13b402c88510242 0xc2d983fb0f5e 0x41442d853f0aaa) (w 0xfec13a83708057 0x54202cc02b10ae 0x47425a8a510106 0x66c1fa83f7078a))) (q (q (w 0x178c30280b104fa 0x210c07080fb0b02 0x15bc05c883507fe 0x171c2e282dd0ae2) (w 0xac42b80591006 0x4141fd87af0006 0x1164187815a8007 0xae2668155063a)) (q (w 0x18c13a84b11005 0x16a02cc00307f6 0x16400180d5004e 0x9b4103819a804f) (w 0x16612380e5098e 0x210c1ff839f1069 0xc5441a40e5804e 0x210c001806307fe))))) (q (q (q (q (w 0x20d2001c0e5004e 0x9bc50381890dc6 0x1c2406982470362 0xc02a806300ce) (w 0x6ea069c4e90646 0x120c0c4885705ba 0x1acc490865d0dfe 0x2a943bd81650d5a)) (q (w 0xc00e83b90612 0x39611d885101a6 0x21441f282d701cd 0x281c16e88570476) (w 0xeec502874281cf 0x63c11e87830d1a 0xa4c15980e710b6 0x4b40ca876304e2))) (q (q (w 0x3ec18a80b90166 0x214406984e90646 0x281c16e88570476 0x20d406e80e5106a) (w 0x6f43c140dd81ca 0x39e16e8a0681cb 0x281a082c0dd121d 0x41405c4121868a)) (q (w 0x2c40e18762820b 0xdd423e418f8006 0x132417b84190886 0x215c10f851500a6) (w 0xc2406585c705ba 0x8ec42884e90562 0xc8c00188531032 0xee400e80dd1006)))) (q (q (q (w 0x6ea06ec105106a 0x372082c11911a6 0x3e40dd40f181e2 0x5ec276832b0312) (w 0xd145ab827310ae 0xac4389885110b6 0x7419180030196 0x37420a88350772)) (q (w 0x45609881148337 0x81447881b90ec6 0x4640dd82d9032a 0x20d43d780f90062) (w 0x200c07880dd082a 0x6961a287830336 0x914138819103b1 0x6920d6c791059e))) (q (q (w 0x22ec42d81ad02ee 0x105441a801d0772 0xc2dc832301ba 0x3c43c1819b1006) (w 0x59455241a58f5e 0xb741168118837b 0x196449089668387 0xbdc36b844308de)) (q (w 0x215c28a848300a6 0xc2406481bd0386 0x214427480d30562 0x22ec42d81ad034a) (w 0x20643c1819b1006 0x16e400188530f5e 0x20d41dc801d0646 0x34e07880dd082a)))))) (q (q (q (q (q (w 0x233c46482470275 0xd3c1b7816a8277 0x57c428834509a6 0x9240588763088a) (w 0x72c41a80030b42 0x18c0e18857001a 0x7a4139825682d7 0x120a0d2c3450232)) (q (w 0x214418486ff1246 0x70c42b816b034a 0x69c0c4819d00c6 0x105441a801d07b6) (w 0x5ae40181c701ba 0x67616e822d036d 0x261c1bb841b08f9 0x22444468701038a))) (q (q (w 0x1a54349899111a2 0x1d0c11083a90686 0x214c40c805500d2 0x4442d483230006) (w 0x20d400e84ed01a6 0x133a0d2c0dd082a 0x21443a181b78612 0x6ec00d83450456)) (q (w 0x5ac0ce8857034a 0x742ff813b1006 0x3c406e8415106a 0x2543b141a581a6) (w 0x9cc29980b10e22 0x5ac15e819d10ae 0x69442d85cd1006 0x37420a8835003a)))) (q (q (q (w 0x87c1a2885082d7 0x67442b86270b86 0x13b459c419d90b6 0x215c07c81c2837b) (w 0x1c2415482b3037a 0x5ac0ce8189032a 0xc8c2dc81a510b6 0x20d400e83db034e)) (q (w 0x3e606980dd082a 0x63a0b5c1910acd 0x37420a83db04e6 0x34c07c816b1006) (w 0x3dc29c419d8f5e 0x1240ec824304ae 0x29c38441938326 0x216c14382730326))) (q (q (w 0x1ebc0b58803033a 0x3e406980f101ba 0x10c410f847c8327 0x132417d82f706ea) (w 0x12f4184851500a6 0xd14108885710a2 0x6ec00d84e505ba 0x2064053805b00c6)) (q (w 0x74191800310a6 0x37420a88350772 0x9cc0c980d30222 0x200c1698270833b) (w 0x1ebc07c8193033a 0x214207cc0d301e2 0x6760bb8193954a 0x1ebc401827105a6))))) (q (q (q (q (w 0x6960b283b90006 0x54c5be835f08f9 0x261c2e685cf067a 0x24843828991122e) (w 0x1b5c36f8261111a 0xac418484eb06c2 0x5ec42884bd09d2 0xc429881904e6)) (q (w 0x16a41dc83230b72 0x37420a8835003a 0x3e40b280d30222 0x6940ce816a8223) (w 0x3e40b281111006 0xee400187af01a6 0x3c406e8415106a 0x5940be819281a7))) (q (q (w 0x105441a83b90006 0x17b207cc0d301ba 0xc0c1d484bb14c2 0x7ac0c0874309a6) (w 0x6ec08c81890456 0xc8c2dc8003068a 0x4460e1885709da 0x32406280a105ed)) (q (w 0x2144158851500a6 0x6b40e188570222 0x1ebc40c88bb10b6 0xc8c2dc800310a6) (w 0x6600c83b9003a 0x110c218839908f9 0x145402982f705c6 0xc4298819043e)))) (q (q (q (w 0x742d483b90646 0x14e18484e9097a 0x70c050c16b0375 0x444050416b85ba) (w 0x215c0298851068a 0x1ebc00c878302d6 0x3c406e8415106a 0x6607c80d300ce)) (q (w 0xd1442b805310a1 0x200c0cd810505ba 0x1c03380f90032 0x37420a883501a6) (w 0x8d2029c2750033 0x28656d8a070c3a 0x198a069c2770031 0x216441a844b088a))) (q (q (w 0x643d784d70142 0x165a06ec0d30982 0x3c621386e511a2 0x200c07880a11069) (w 0x28600c84c101ba 0xa9c159871f0ec5 0x41c784ab0b02 0x16a400c821d016a)) (q (w 0x200c5ab8857003a 0x9dc050885100a6 0x2e2000c019106a 0x63a000c00101a6) (w 0x442d83db0172 0x16a00cc01904ee 0x14e0318067014e 0x5cc02d82cf0bd5))))))) (q (q (q (q (q (q (w 0xb744d440a182f2 0x14840b484c481a7 0x148452a80dd8b56 0x16a078c5ab0536) (w 0x2e0058011002a 0x404010863300e5 0x16a008c10b021a 0x46200ac06300ce)) (q (w 0x3ea010c1eb03de 0x2d41a840738362 0x654030801a81f3 0x654075860480c3) (w 0x40600c884281d7 0x2a088c0e10b01 0x26d417c416b8a5a 0x5e621c88d11122))) (q (q (w 0x60613482050035 0x2a0c7c01501f5 0xde43ea400b875e 0x99a0c9c1c705aa) (w 0x9c4136861700de 0xc2037c59d0326 0xf7433f40318bca 0x20320cdc45f039a)) (q (w 0x1024198419d95d6 0x24037826c834b 0x61e0c3801a80df 0x16a074c0e900dd) (w 0x260c42041a7816e 0x29405786aa837b 0x716057805a8387 0x203a0e5c3a51091)))) (q (q (q (w 0xab40f841cd8f2a 0x61a0ebc0e1035a 0xdec0ca835b14a2 0x52c0a180af0386) (w 0x384501801500e6 0x61e20783ab01aa 0x2421481cd03ae 0x65449382de8387)) (q (w 0x35407080af00b6 0x70c43b880d081e 0x3a43c641c38872 0x203443b819d007e) (w 0x2c342a280a2807f 0x76c28981d3120e 0x64415281d90bf6 0x9b4138859d048a))) (q (q (w 0x2416082b70566 0x67623384f481d3 0x3540a180150aad 0x2f9439741d7881e) (w 0x14fc08980730dee 0x424070840f1406 0xa2c0ce839083b7 0x4cc09c8bfd0522)) (q (w 0x10dc21581db08d6 0x100c1ed82590a0a 0x3a20cec3a5013a 0x10a40ce82e901c2) (w 0x96428284370856 0xe9404e840307b6 0x2ff2074c2590386 0xa44145863514d6))))) (q (q (q (q (w 0xb0c09981390296 0x280c3c5807308d6 0x3a420780e103ae 0x10ac20181c3013a) (w 0x70a074c259086e 0x3540c7419d84e6 0x75e0a180db081e 0x2ff20a1c1430809)) (q (w 0x50c3bc846b0272 0x103c06a853f002a 0x50e1d2840304e6 0xaf416181d70ef1) (w 0x2884074819d0286 0x15245fe40e981d2 0x3a20a1c467072e 0x139450140e983f6))) (q (q (w 0xa44a240e981d2 0x3a605980e9033b 0x226c106848d02d5 0x1d3a0b5c0090972) (w 0x3ea0edc1bf077a 0x15e40ed80db11ae 0xfdc349809a83b7 0x1d3c0e980db0226)) (q (w 0x76c22c846b161a 0xe942018309002a 0x6f429f80d5064e 0xeac3b2879509ce) (w 0x1d9c3ad8437081e 0x26e0fd843b0ed6 0x13c0cc8535055d 0x226c10681f10c32)))) (q (q (q (w 0x9cc0f2404f8012 0x26e074809b0052 0x1d62027c16b009d 0xac15982bd034a) (w 0x2a43b2805b01be 0x1dbc3b584070756 0x66613981cc82d7 0xac04683270ac1)) (q (w 0x141440287390a7e 0x10bc0cc8a2104e6 0x2d4c08e81a502d6 0x37c1ae84b501f6) (w 0x139400a805b0632 0xeac50380a9013a 0x1164181804f021e 0xd541ec8407171e))) (q (q (w 0xf6c074809b0786 0x236004849f0852 0x26e1c381ab1059 0xe1c04d8195026d) (w 0x4cc139876f0eb2 0x1d9204dc4070e9e 0x123c3b78313030a 0x1dac04d84950926)) (q (w 0xf0c5c783d90166 0xa541aa8459080e 0x26e21484410012 0x189c30681a51419) (w 0x10a41aa809b105a 0x74204dc009093e 0x26c21c802904e6 0xd142e140e9811a)))))) (q (q (q (q (q (w 0x70c2358324826f 0x20fc0ea813904e6 0x21cc1d2809b1276 0x1e320b5c08d01d2) (w 0x3a40ea816b03ae 0x9b2046c08d0136 0x2416981d9048a 0x3a616e8a028137)) (q (w 0xd5a046c277011a 0xb7a0b5c0e1081e 0x103c07083a70b46 0x6ae059819c8333) (w 0x2caa005c0970015 0x121c259823301ea 0x1d0a04bc61f0236 0x52c04880f58cd2))) (q (q (w 0x14fc2d98b5101c2 0x216c06a8015121e 0xeac428879509ce 0xaec42b840f04ee) (w 0x16208dc577011a 0x6dc42b400d801a 0x52c3a18a0305ba 0x243c1d5885102d6)) (q (w 0x23408d83b104ee 0xb0c3bc40598356 0x102c04b411b857a 0x3ec06f81c4812f) (w 0x9dc0a680d5002a 0x2a02cc0590816 0x121c04b84b3075a 0x692005c40b0c3e)))) (q (q (q (w 0x9cc01588030566 0x215c1d58851081e 0x392015ca0705ba 0x9dc015885b173a) (w 0x20d41e18b8f0afa 0x5408b402b881e 0x2b6c054805b095e 0x103c1e18355171e)) (q (w 0x9dc0ce80978012 0xedc12e402b8056 0x24435680c10ef6 0x1394139880301c2) (w 0x43c2e3885110ae 0x216c2d982770756 0x1d8c22283b1009e 0xf2c2078429004e))) (q (q (w 0x1a74161800e804f 0x12f4093844f030a 0x1dbc3b587650b66 0x111421884430ece) (w 0xeac2bb83b10e42 0x9c005827706da 0xf6c02c809d0056 0xaba005c08d0852)) (q (w 0x53c1c2400f94a2 0x16cc29f820a804f 0x21cc21c883c8057 0x108c020827a809f) (w 0x236180884080b3 0x175428c81f700b1 0xd045fe86c90da2 0x14fc25388c10146))))) (q (q (q (q (w 0x11ac165805989ce 0x30600481d88147 0x176a072c0090541 0x2417f410f8012) (w 0x49e00482d2822f 0xa1a0b5c00909ad 0x2428541858012 0x6de00482048357)) (q (w 0x23a0dec00904f9 0x24050408f8012 0x60600481808143 0x64a0d6c0090359) (w 0x2a400a40098012 0x125416b806e8327 0xe741978ae080df 0xf5c023865d0d96))) (q (q (w 0x13a40b486b311a2 0x16c40d08b8b0612 0x5d418b41698806 0x5dc08c84d900ce) (w 0x3be1cb80ee82ef 0x67e16180ff033d 0x1b609c846b00d9 0x29607d80a50029)) (q (w 0x1b2c2a584c3120d 0xa4414581430b1a 0x115454884a309ee 0x4e423581330586) (w 0x1b2a099c5b10b66 0x11740b1413982f2 0xc2418286cf08ce 0xe9425483d70412)))) (q (q (q (w 0x21bc15e802a82c7 0xae28185090a0a 0x2aac0ad807b0081 0x85449088a304e6) (w 0x16cc2548b810d92 0x2d12020c53f064e 0x15ec29f85b3065a 0x236c13d415b8a2a)) (q (w 0x133407d831d025a 0x70e207815508b2 0x36c070806d0a75 0x14dc08141c38386) (w 0x112452884b5001e 0x13345d0811d14e2 0x69400982d116a2 0x3e1e180b301c2))) (q (q (w 0x282c51083a50385 0x541d5800b001e 0x103c2e384e501aa 0x10406d8bae8027) (w 0x9cc4a088050ef2 0x103c1ed802b00da 0xe9406a80150756 0x248445181408083)) (q (w 0x12a436586c911a2 0x2d442d88403025a 0x5420780410052 0x1dba020c3a501aa) (w 0x61c505411d88a2 0x16bc1848403023a 0xe9402088651082 0x171c27283ab0016)))))))) (q (q (q (q (q (q (q (w 0x4b40b44041881e 0x4cc3c580db01f6 0x21d441e88610806 0x1784009804110ce) (w 0xeac04e840f0016 0x103c59980d5002a 0x103c007890e8027 0x3e1d580d5002a)) (q (w 0x38404886ad0705 0x20d418482731006 0x16bc0ad8859001e 0x214442d84ed0b66) (w 0x2c009800310ae 0xa02007c3ab081e 0x5540968459052a 0xe2009c40f01f6))) (q (q (w 0x262400980df016e 0x4e00a83ab101a 0x103c07081590045 0x9cc00940238786) (w 0x103c37a80d5074a 0x4e0118a210046 0x4b401cc1390951 0x16ac14a840316a2)) (q (w 0x1064318837100a 0xfa08ec0290ffd 0x100c0668309060e 0x9cc02085af023a) (w 0x35400a83ab074a 0xfe20786f50bfe 0x16641ea864d0021 0x1e2c01b876b0342)))) (q (q (q (w 0x2d44037812d0296 0x1d24139880b01c2 0x1a5436580ef019e 0x100c18484e90ad6) (w 0x21cc41e8861052a 0x274009803f10ce 0x1bd406a80150756 0x8c4874013881e)) (q (w 0x21441d8815f106a 0x1bd4009800310ae 0xeac207800b001e 0x2f040d58652801f) (w 0x4e5278097095a 0x219442088130a45 0x1c4407080908047 0x9cc45085b3100a))) (q (q (w 0x13b414a802302b6 0x67c08540238b56 0x4b40a6878b0ed6 0x9cc4058b510a1e) (w 0x193445186db166e 0x3c438e87110e2e 0xa5427484bd0bce 0x8c43a88610b9a)) (q (w 0x35400a83ab013a 0x2d3424f83b10b56 0x3c5b68013081e 0x5da005c2770016) (w 0x3e0e3822d0a56 0x2e005827701d1 0x4e01d839b1209 0x1104141889303fd))))) (q (q (q (q (w 0xc442a08690802b 0x212011c5650ac6 0x174365403b80d2 0xfe1d284a10e62) (w 0x10602f8065022d 0x65402ec0a9034d 0x4a4115818480bf 0x1960a380810112)) (q (w 0x4fc220858311a9 0x2065a9805c80df 0x512030c16500c1 0x21620981490326) (w 0x111c10b864f00f9 0x11dc3258ac30e56 0x241a03ec2c30d2e 0x85c327807f035e))) (q (q (w 0x1c8c21a84470426 0x192c2e68ac30e56 0x16ac09a82c30d2e 0x11044b8407f852a) (w 0x1dba044c5ab053a 0x1d0a048c76b0116 0x1d043a4874d0116 0x213c00a8760812f)) (q (w 0xfc43a40159096 0x24414e844107d6 0x2a62d5800b002a 0x212c3b083a50111) (w 0x213400a84630b9a 0x2a42cf4015909e 0x56005801508c6 0x62077c08b06c9)))) (q (q (q (w 0x45e005802d0116 0x3f427285470d91 0x202c04b8a0701b2 0x1e2c41e8273028e) (w 0xc7c23180f3022e 0x2c01680190122 0x10a4368813c81fb 0x28140f581030d16)) (q (w 0x6c1598127036e 0x1740ca826f04e2 0x25c13b80d90362 0xa4c43a812d02a2) (w 0x21c139880f140e 0xb400c809101e6 0x25e00580fd03f2 0x1413b86550079))) (q (q (w 0x1b344aa85ed003e 0x256c06280c90d92 0x4ac3c78201094e 0x13b41398097028e) (w 0x3f443a8323074a 0xb400c809d025a 0xb400c84010016 0x78403c40058016)) (q (w 0x11842e880930a36 0x110402b80890fb2 0xa4c03a85ab0152 0x16e419183a509da) (w 0x54437887510ee 0x1400ac4010122 0x4b40168019013a 0x9dc03940058016)))))) (q (q (q (q (q (w 0x22c016401f81b2 0x18d44ad403d8016 0x155c1e984e500aa 0x1e2c139880b140e) (w 0xc7c01e8a9b107a 0x1004079846301de 0x4aa01ec00b005a 0x51402a895b003e)) (q (w 0x1054139880f140e 0x7e419183a509da 0x1004048803d10ea 0x24409f800b005a) (w 0x4fc00a800b005a 0xb400c809d0122 0x1f1a002c00b000a 0x2c30c827315b6))) (q (q (w 0x2b6c0144015800a 0x1430c80f3002a 0xb200ac00b005a 0x78c2b1401f8016) (w 0x147428d81e10dfa 0x2243ec86cf0ba2 0x118409f80750952 0x16ac220803f08b6)) (q (w 0x203401783a509da 0x100413988071016 0xbe00a87fb003e 0xf606c80b70275) (w 0x8e4128822b00c1 0x9bc31f815100ba 0x62436a81ad00e6 0x9940f682ed0186)))) (q (q (q (w 0x218c2d7803d0f1a 0x13b41d28401068a 0xa4c13b8a07082a 0xe94507811d000a) (w 0xbc12c8015003e 0x255437e8022807b 0x1b34367851b03c2 0x1f6428485d108c2)) (q (w 0x22402b806f0952 0xf42d584410d6a 0x2742008a0f0526 0x13b419185b9074a) (w 0x242a01ec13f003e 0x91412386170012 0x25cc16b80d90b3a 0x1164232878b0013))) (q (q (w 0x21cc54d85b900de 0xbc00f8401007a 0xbe00a80050016 0x116423280090e9d) (w 0x195c10e8a528013 0x1bf4351802303ea 0x1b3436781b312aa 0x4c4ad84a70d92)) (q (w 0x16e41d2840100ae 0x6fa009c4ed0646 0x1054009862b0102 0xfc0ea843d0872) (w 0xa5413987590012 0x1d6c3b384010b56 0xbc3b0876b0eda 0x1600a80050016))))) (q (q (q (q (w 0x16002800b0201 0xec2004c2f30051 0x163a009c49f16ba 0x17842ff82730242) (w 0x2db440740158646 0x5600a802384e6 0x9cc2e682f50ffd 0x4c0d480150046)) (q (w 0x56005802d000a 0x127c1d8801d0011 0x512004c00b005a 0x1d14011c14f00d2) (w 0x2143c284770546 0x22ca017c5b9043e 0x37439e8525039e 0x1bdc44488911242))) (q (q (w 0x88410782fb0df2 0x12f428a80230e9a 0x8ec5aa802f10ca 0x16e42d5809d0822) (w 0x1da2017c4ed0646 0x138434e868103fa 0x1744490871b06fe 0x1ab448b858b0b9e)) (q (w 0xa4222855b05ea 0x16e419184ed005e 0x2c016809d0526 0x5400481a90b56) (w 0xbcc41e4009800a 0x5624f83b1003a 0x3fc01282130445 0x1c8c23980c50192)))) (q (q (q (w 0x4c403e807f01e2 0x173423b86970586 0x8c0e0878b0e92 0x219c149849f010a) (w 0x12f427485ab0b72 0x8e20b823b10c2 0x29a43c5848b10e9 0x20f41dc83ff022a)) (q (w 0x9cc40581a90046 0x2740168009002a 0xec2004c0050016 0x24002849f0306) (w 0x1d9410f876e802b 0xc8c208823b16aa 0x1cb2011c00b0ec2 0xc2406184cf004e))) (q (q (w 0x105c11d87650562 0x2c3b080230ebe 0x243b58005002a 0x2cc002c0050352) (w 0xb400e819c8013 0xc3200ac0090016 0xb12011c7151156 0x245c0b8871b0a3a)) (q (w 0x10e414a83bf050a 0xc1418589e50ca2 0xee421c812f0e62 0xe942008023033a) (w 0x2404e85ab09da 0x2c0168101002a 0x241e3819c8047 0x2c0808023002a))))))) (q (q (q (q (q (q (w 0x240ce402384ee 0x1cbc2e58226804b 0x33c2f384590f16 0x1c6c405887905e2) (w 0x245c13986bb0d96 0xee42d583bf02f2 0xafc43a829507fa 0x13c00281091536)) (q (w 0x215c005884b107a 0x8c00480150bc2 0x30c15888048013 0x105c0a680a50476) (w 0x294057838e802b 0x9cc00a814d082e 0x14004801f004a 0x16a002c0090352))) (q (q (w 0x116c2164009806a 0x9cc503811c802b 0x47200fc00505ba 0x9dc00f402384ea) (w 0x116c230854c803f 0x24844e880c6804b 0xcca013c45b08c2 0x9bc09381890256)) (q (w 0x5f42d0838f04da 0xc0c28984d909a2 0x10e444886450d02 0xf2c007801d052a) (w 0xafc407800505ba 0x7c005802d0646 0x51c01d402f84e6 0x1d3404d81270462)))) (q (q (q (w 0x1b14067812b0186 0xbc35d86cb10f2 0xee4432880f001e 0x7400282dd0872) (w 0x9cc0168323057e 0x2c00f83cb093e 0x3e00282dd1352 0x118428f86e50a99)) (q (w 0x65c474856b08b6 0xc8c15f800f0612 0x2740028555052a 0xb400e84390772) (w 0x3e13b801f0016 0x2c007836d0201 0x3c08081a9000a 0x1004001400f8016))) (q (q (w 0x2f1c005802d001e 0x1416e800f07f6 0x17dc125400584ee 0x9aa005c14901b2) (w 0x1405c400f8322 0xaf40c5822e803f 0x13c43b587590396 0xd60d48100805f)) (q (w 0xae201dc5e509a5 0x14056403d8196 0x38c2f5805a807f 0x1412082d7119e) (w 0x16c033810480ab 0x18600280b080af 0x2d4053800902dd 0x8401d4009800a))))) (q (q (q (q (w 0x140bd811903d2 0xee00e802c8043 0xd143ba883d1406 0x9d40028077003e) (w 0x19e00280770996 0x118c058806f0ebd 0x7c42084010646 0x2d5c27c8a03005a)) (q (w 0x3dc0d14073800a 0x116408c81bb0092 0x8ec037806301ae 0x2c4053876f00ae) (w 0xb419185b902f6 0x145ab84f91406 0x48c2de878f04ea 0xee41fe843916ae))) (q (q (w 0xb403385b900e6 0xafa03cc4f91406 0x1cc03c880f0646 0x280c0168b570b72) (w 0x1ba039c4f900ce 0x1dac032c06508b2 0x6ec10180b1046e 0x1e2c06881190042)) (q (w 0x16f400380630c4e 0x2a6c02b85c30772 0xd141d580a7005a 0x1784027849f02f6) (w 0x100c40585bb00ce 0x1400f8073107a 0x19e039880b04ea 0x7c04583b51065)))) (q (q (q (w 0x186413a813680e7 0x1dc00f80731082 0x1943af4079800a 0x1dfc10180b1046e) (w 0x24bc08c80210376 0x1c0318323007a 0x29c02b802d07f6 0x5ec1a283ab0476)) (q (w 0x1e42dd8555093e 0x9d4002801f00ce 0x19c00f80731082 0x1400f803080cb) (w 0x741d5802c8063 0xe2039c06504ea 0x8ec14483fb074a 0x19c0bd83450062))) (q (q (w 0xe600284390b52 0x196032807304ea 0x1ce00280b1037d 0x1e54030802f0edd) (w 0x4fc03385550756 0x5ec1a28030805f 0x14e40df4031800a 0x12402680b10182)) (q (w 0x840dd81b70406 0x29c02b80630232 0x4b40bd83450062 0x2b5c0354021800a) (w 0x227c07d86bd0082 0x1cc31380db092a 0x127c5a0840f01aa 0x82018c12d0aaa)))))) (q (q (q (q (q (w 0x792010c06504ea 0x73429f8b8100c2 0x13b41d2801f1282 0x8403383ab043a) (w 0x150446880088083 0x16a42548b810d96 0x1ffc020807703a2 0xe9400f8941100e)) (q (w 0x19c1d5821d09da 0xc2020c0050042 0x19c1d58041005e 0x150c28e815c805f) (w 0x1b2c5c089bb1122 0x1fec01c84a9043a 0x11842768941100e 0xc141dc873108b6))) (q (q (w 0x16a43e381d1025e 0xe94017802d003a 0x8400f87ff00ce 0x4fc0308758805f) (w 0x95a010c021005e 0x142c0402f800a 0xe600280a68063 0x2fa020c0050169)) (q (w 0x1413c4049800a 0x15e0028240809b 0x5fa032c00504a5 0x144764067800a) (w 0x1e600288fa80d7 0x170203ec0051205 0x14072407f800a 0x21600285888103)))) (q (q (q (w 0x43a044c0050bb1 0x140554091800a 0x25e00285ea8127 0xa9a04dc0050be5) (w 0x1405d40a5800a 0x2a60028604814f 0x5aa055c00511fd 0x1403b40ad800a)) (q (w 0x2be00281bc80ef 0xca058c00502ad 0x140474033800a 0x2ce002817a811f) (w 0x5ca00bc005002d 0x1410d40b5800a 0x14e0028052816f 0x3e205cc0050371))) (q (q (w 0x1405040bb800a 0x2fe00280ea8143 0x215a002c0050221 0xd1451640c18352) (w 0xedc4f6863a818b 0x37c020805a818f 0x33e07f823e8193 0x31408040d1851a)) (q (w 0x9d4062c0210756 0x200c0d480c481af 0x16a010c02101ae 0x252062c0410072) (w 0x23444488a450b1a 0xcfc0db801a81af 0x15c0628063032a 0x6e01080b90166))))) (q (q (q (q (w 0x18e010801f0051 0xd4c0da83890105 0xfdc02281510692 0x92c054842514a2) (w 0x1405b80af00b6 0x280c1c78061081e 0x15c05687750082 0x3600d8021001a)) (q (w 0xd340cc86271681 0x34166808e808b 0x38402280210062 0xa2006c4530042) (w 0x7c080846505b6 0x84006802d002e 0xb2018c01b0352 0xb9400c4045801a))) (q (q (w 0x8400b87550c4a 0x92a041c04500c6 0x28b41c785f70292 0x302047c041082e) (w 0x5c00d808305ca 0x20e02280630042 0x1fc59a81b702e9 0x17dc09380670066)) (q (w 0x2d5c02b801f146a 0x2d5c3c784f90042 0xdf2019c0830062 0xb5c0038085014e) (w 0xcc43a878b00aa 0x11403180f30106 0xc400d802100ae 0x8402b808e800f)))) (q (q (q (w 0x6c00680348067 0x5c022806305ca 0x244c1e8401b8042 0x41ff8439074a) (w 0xc400b878f16da 0x16a400383b90042 0x6c0318045003a 0x1dbc06b86ca8063)) (q (w 0x49c1d280a50952 0x5c02b8a350112 0xff400d80070042 0x114031801d0872) (w 0x3401880330202 0x361638afe800f 0x128c365858d10bd 0x8a200dc4030fae))) (q (q (w 0x2a7a010c13f0876 0x104228805b072a 0x8c403481470072 0xce05f80c48063) (w 0xd614f80710b6d 0x2fc022c0930389 0xacc04b804480ab 0xb2022c5cd0fae)) (q (w 0x19ec026406381d2 0xc241f64067961e 0x9fc251875f0d96 0x9ba034c0070726) (w 0x2d04016405f80be 0x18e2ff80630c4e 0x157429383050705 0x234445186fd00f6))))))))) (q (q (q (q (q (q (q (w 0x86436586c90d9e 0x10ec5c084a9042a 0xe940308765027e 0x16cc29f840309da) (w 0x7ec2f0883710c2 0x79c3914071800e 0x172c0178ab702ca 0x1ee27985fb0206)) (q (w 0x6a041c0db1421 0x20c3c5846b0586 0x8421d80530e92 0x20f43b5840f027e) (w 0x3443bf401b8b66 0x1cfc34e8083120e 0x1c9411082190dce 0xf04330818d0e46))) (q (q (w 0x139c25e85b3013e 0x10fc21782bd0a7e 0x44c334873e810b 0x22629f80db0106) (w 0x1dfc235808500d9 0xe94273875f0112 0x107433c406d857a 0x1d3c483845901b6)) (q (w 0x12f4051814317fa 0x1ca042c3a50a7e 0x1ce207812d080a 0x1ec04281f30121) (w 0x144c2d684290876 0x2a4409285190a2e 0x58c2d98403057a 0x178403685ad0806)))) (q (q (q (w 0x14fc27385b3013a 0x16428b806680db 0x16b418484031116 0x14c039806d023a) (w 0x139c25e809d081e 0x7ec00d83a50a7e 0x6c27383a50056 0x7c03881fb0bfe)) (q (w 0x6e0308063005a 0x1c8c19080cf120d 0xae15e83c109b6 0xf3c06787230019) (w 0x14fc2d9802b020e 0x20c08980f4801b 0x14fc42884f301b6 0x7cc006402b800e))) (q (q (w 0x10cc03d82890122 0x146428b85130852 0x22006c2bd024a 0x1b9408981530d5a) (w 0x10431b857d0d2a 0x16cc27988530006 0x214418485ad097a 0xac3c1800d000e)) (q (w 0x20640018851057a 0x200a004c00710a6 0x1843b180090066 0x7c207883500a6) (w 0xb400d81fb10ae 0x36c23d400980c6 0x20143bc804b04fe 0x100c03b89330eb2))))) (q (q (q (q (w 0x2bdc53c400d800e 0x38400282b3015e 0x16cc1d9800d002e 0x3620180770b9a) (w 0x1439182b3018d 0x3408e400581c2 0xe4c0ea840f04ea 0x8d45a0862100ee)) (q (w 0x2403080071406 0x14401400d803e 0xc2413a86370096 0xa6400f8835088a) (w 0x103c15d80770b9a 0x2442888570006 0x1c00680610ec6 0x3611a8a02800b))) (q (q (w 0x1400480070aaa 0x7ec03e4005805a 0x141ed803b00ee 0x17fc0738ab88013) (w 0x253200dc0090bc2 0x192404c402b85ba 0xd1c147823f0196 0xa5c2a48a6b07c6)) (q (w 0x13a4300832300a2 0x47c09188371072 0x1ca4448894f0da2 0x2ecc13f87230e4a) (w 0x9643fd85cd08c6 0x1401580070726 0xac091883c8057 0xae00480050036)))) (q (q (q (w 0x1c3b2832300dd 0x1c0cb88048097 0x114034804a80a3 0x118c2da8051002e) (w 0x4741fe84390b9a 0x24015801b000a 0xf6c01d80228013 0x14400b82e48037)) (q (w 0x6c01184390246 0x7c004800508c6 0x172004c0050116 0x64002401b812e) (w 0x15c02f40058012 0x1423a88608013 0xe40c74019800e 0xae206814901b6))) (q (q (w 0xf32022c0ed07ed 0x169c25e8b3703ba 0x11d4002404b8532 0xfa41c0804a80a3) (w 0x228c36d82ef1766 0x1c4438b868d0c9a 0x20f422288a10e3a 0xb0c14c82c9003e)) (q (w 0x1e2c3b5880b0262 0x209c01580610066 0x59c2d385cd10ce 0x6a442584e90aee) (w 0xce0288019000a 0x97c12d88550dfd 0x12e1dc84bd0562 0x1e2c02b800b0b8d)))))) (q (q (q (q (q (w 0xffc02588bb1016 0xf6c00284171536 0x642d683b90b6a 0x7c41e801d0b9a) (w 0x492005c03300a2 0x145414c84e30ece 0x12bc02240198016 0x38405b824b015e)) (q (w 0x102c2e385c500ae 0x229404a4033800a 0x1d9441b82bd0c7a 0x1c2e6800b100a) (w 0x2c00c844e808b 0x18400f80450236 0x59c0d480330056 0x113a00cc0050aee))) (q (q (w 0xae005861105d6 0x6604e80190059 0x1842019c2e70391 0x12e00582eb05c2) (w 0x12c00580330055 0x4e00980048057 0x4c03080450056 0x1b943f9402b803e)) (q (w 0xe3a019c3ff0992 0x11601580090092 0x643c284770179 0xa401980070016) (w 0x2c009802b0032 0x23c002400b808a 0x6a4005802b00ae 0x16b40b64005800a)))) (q (q (q (w 0xca4037400b8612 0xe2c177401388c2 0x1ab415a868d0fb6 0x19fc1df80350b32) (w 0x10e41dc83a3068e 0x169c09f8299002a 0x15c16a800e802b 0x2d40c0807e801f)) (q (w 0x9bc13580430aa2 0x6602b805d032a 0xbc02d80430301 0xc2015c057007e) (w 0x4c00a874d1026 0x16ec43780610ede 0x21942d6803b097a 0x21041dc85bd0f1e))) (q (q (w 0x281c0fc808d07be 0xdb442d82dd1406 0x280c0168007000a 0x1440787fb05ba) (w 0x5614c82fc8027 0x216c2bb88770a2a 0x184055876f0016 0x1c002886509ce)) (q (w 0xbe0028875005a 0x17a2018c0050155 0x1dbc22282990c1e 0x16b401d851500c2) (w 0x21d427384bd0062 0x4c01783db10ca 0x11fa009c007000a 0x12940ef841f079a))))) (q (q (q (q (w 0x137434e8b370aca 0x1bf4368810d0216 0x1c6c32689210db6 0x1c7438887170e32) (w 0xe3425e85150bd2 0x20dc27185bb074a 0x1f403588351072 0x7c096807900c2)) (q (w 0x3540c784e500ee 0xb43178a030f2a 0x4c5b680d30ff6 0xaaa017c007000a) (w 0x18642eb85f906e6 0x16941e486148063 0x3dc01880650122 0x175c37a86190072))) (q (q (w 0x1843af80750676 0x20dc01e84010efe 0x400f811d107a 0x34c25f802f07b6) (w 0xbe003801316da 0xbc01680df0161 0x10e406b88e08063 0x21443b283a50806)) (q (w 0x1e2a019c00710c2 0x1d2432681470022 0x68414c82fd0b32 0x100c01b8021008e) (w 0x704433804f0ed6 0x460028309025a 0x145406680150ec5 0x139420787fb0022)))) (q (q (q (w 0x4b403080331406 0x2db4016879500ee 0x3540c7801301a6 0xbc00f802d081e) (w 0x4fc1ac83a08023 0xc2c182876513ca 0x1cc41d2812f00c2 0x1fec42e880510c2)) (q (w 0x1c00e84390772 0x13a40138196802b 0x2df454d86ad0d66 0x10e41c9801502c2) (w 0x400e83b907fe 0x1fec017801107b6 0x7c0098b6d01a6 0x24ba000c007000a))) (q (q (w 0x20f441a82b90082 0x4c5b680d30062 0x4600080c3003e 0x5600080d50191) (w 0xec21c83931501 0x4400a802d0202 0x2db400f80010186 0x2182000c0070026)) (q (w 0x14003886501a6 0x1fc04980a08023 0x3e000800f0102 0x24024802b0035) (w 0x140008841010e 0x2400c80288013 0x280c42740098002 0x1b2c37284a3004a))))))) (q (q (q (q (w 0x21dc046803707da 0x5c43a82dd03f6 0x20bc20183cb0002 0x1443280091026) (w 0x15401d4013800e 0x4c00583c70ede 0x14004800110ca 0x964026400b800e)) (q (w 0x26c3c5819b0cfa 0xdc25180251096 0x1b2c41380170dca 0x1dc0ea83090c6e) (w 0x405683cb001e 0x2c06988670022 0x4600280090806 0x12a436584c90065))) (q (q (w 0x75403b8011074a 0x2c05680d3001e 0x127c00483cb0806 0x2ea005c001002e) (w 0x1dc20b84cf06ce 0x21940008b5d0072 0xdb443a80091026 0x1c002800b10b6)) (q (w 0x4406981c08023 0x1d8a009c0050016 0x1c4288003049a 0x3c1d8801316da) (w 0x2c0048011015a 0xe13a80018002 0x26000801f0045 0x203c07080af07ed)))) (q (q (q (w 0x1dbc43e84590006 0x204c31b86cb00c2 0xaec2078877011a 0x1c004800507be) (w 0x40028369003e 0x2e0038001001a 0x34005861d1681 0x112a005c0070002)) (q (w 0x2194427885b0636 0x1400080090016 0x25cc24b4005800e 0xee41fe880500ae) (w 0x112c00480070b72 0xec01681010872 0x2400180050016 0x81a90002))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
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
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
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
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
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
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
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
  have u60 := (R u124 Z3052 124)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2753261 := ⟨⟨⟨⟨⟨⟨(R u1 Z10 1),Z4055,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u21 Z1145 21),(R u36 Z2228 36),(R Z3232 u64 64)⟩,⟨Z331,(R u85 Z1481 85),Z2409,Z3596⟩,⟨Z622,(R u101 (R u65 Z1704 65) 101),(R (R Z2696 u100 100) u115 115),Z3831⟩,⟨Z928,(R u37 Z1972 37),(R u57 Z2916 57),Z3971⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4092,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u32 Z1202 32),(R u37 Z2294 37),(R u124 Z3301 124)⟩,⟨(R u74 (R u65 Z441 65) 74),Z1532,(R Z2456 u64 64),Z3663⟩,⟨Z770,(R u51 (R u36 Z1771 36) 51),Z2771,Z3881⟩,⟨(R u28 Z991 28),Z2025,(R u121 Z2943 121),Z3991⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4123,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u121 Z1265 121),Z2345,Z3341⟩,⟨(R u74 Z510 74),(R u32 Z1562 32),Z2541,Z3722⟩,⟨(R u32 Z797 32),(R u36 Z1842 36),(R u51 Z2812 51),Z3908⟩,⟨(R u21 Z1044 21),(R u57 Z2080 57),(R u124 (R (R Z3099 u122 122) u123 123) 124),Z4013⟩⟩,⟨⟨⟨Z173,Z4144,Z173,Z173⟩,Z1355,Z2387,Z3521⟩,⟨(R u76 Z548 76),(R u32 (R u28 Z1607 28) 32),(R u51 Z2618 51),Z3783⟩,⟨(R u85 (R u65 Z873 65) 85),(R u37 Z1908 37),(R Z2883 u64 64),Z3951⟩,⟨(R u21 Z1080 21),Z2191,Z3158,Z4033⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4060,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1167 85),(R u76 Z2253 76),(R Z3236 u64 64)⟩,⟨Z344,Z1500,Z2415,Z3617⟩,⟨Z671,(R u36 Z1726 36),(R u37 (R u21 Z2720 21) 37),Z3854⟩,⟨Z936,(R u101 Z1986 101),(R u57 Z2922 57),Z3976⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4096,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1218,Z2329,Z3319⟩,⟨(R u76 (R u74 Z489 74) 76),Z1544,(R Z2461 u64 64),Z3680⟩,⟨Z775,(R u51 Z1782 51),Z2790,Z3885⟩,⟨Z1012,(R u36 Z2030 36),(R u57 Z2952 57),Z3997⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4128,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1282,Z2361,Z3449⟩,⟨Z530,Z1571,Z2566,Z3758⟩,⟨(R u76 Z810 76),(R u101 Z1889 101),(R u51 Z2823 51),Z3914⟩,⟨(R u85 Z1061 85),Z2112,(R u124 (R (R Z3104 u92 92) u122 122) 124),Z4017⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4155,(R u76 Z184 76),(R u76 Z184 76)⟩,Z1384,Z2391,Z3563⟩,⟨Z557,(R u32 (R u28 Z1612 28) 32),(R u51 (R u36 Z2650 36) 51),Z3789⟩,⟨Z901,(R u101 Z1932 101),Z2887,Z3956⟩,⟨(R u85 Z1104 85),Z2195,(R Z3182 u64 64),Z4039⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4081,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1182,(R u124 Z2261 124),(R Z3259 u123 123)⟩,⟨Z401,(R u32 Z1511 32),Z2425,Z3635⟩,⟨Z724,Z1737,(R u101 (R u85 Z2746 85) 101),Z3873⟩,⟨Z967,(R u101 Z1998 101),(R u57 Z2926 57),Z3981⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z4102,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,Z1227,Z2335,Z3327⟩,⟨(R u76 (R u74 Z497 74) 76),(R Z1550 u96 96),Z2477,Z3710⟩,⟨(R u32 Z780 32),(R (R Z1814 u100 100) u115 115),Z2796,Z3898⟩,⟨Z1025,Z2053,(R u57 Z2956 57),Z4001⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4133,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1313 u10 10),Z2374,Z3491⟩,⟨(R u76 Z539 76),Z1595,(R Z2588 u122 122),Z3762⟩,⟨(R Z827 u96 96),(R u101 Z1894 101),(R Z2855 u115 115),Z3941⟩,⟨(R u85 Z1066 85),(R Z2140 u10 10),(R u57 Z3112 57),Z4023⟩⟩,⟨⟨⟨Z261,Z4161,Z261,Z261⟩,(R (R Z1392 u92 92) u123 123),Z2398,Z3569⟩,⟨(R u76 (R u74 Z595 74) 76),Z1659,(R u51 (R u36 Z2657 36) 51),Z3816⟩,⟨Z906,(R u101 Z1938 101),Z2903,Z3961⟩,⟨(R u85 Z1111 85),(R Z2217 u123 123),Z3199,Z4044⟩⟩⟩,⟨⟨⟨⟨Z35,Z4085,Z35,Z35⟩,(R u32 Z1197 32),(R u37 Z2278 37),(R u124 Z3291 124)⟩,⟨(R u1 Z417 1),(R u32 Z1516 32),Z2429,Z3656⟩,⟨Z748,(R Z1761 u100 100),Z2766,Z3877⟩,⟨(R Z984 u115 115),(R u36 Z2017 36),(R u121 Z2939 121),Z3985⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4118,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1235,Z2341,Z3333⟩,⟨(R u76 (R u74 Z501 74) 76),(R u32 Z1558 32),Z2487,Z3716⟩,⟨(R u32 Z787 32),(R u36 Z1829 36),Z2803,Z3902⟩,⟨Z1038,(R u57 Z2067 57),(R u57 (R u51 Z3013 51) 57),Z4007⟩⟩,⟨⟨⟨(R u36 Z154 36),Z4139,(R u36 Z154 36),(R u36 Z154 36)⟩,Z1341,Z2382,Z3505⟩,⟨(R u76 Z544 76),Z1599,(R Z2593 u122 122),Z3776⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1901 101),Z2869,Z3945⟩,⟨(R u85 (R Z1075 u69 69) 85),(R Z2164 u122 122),(R u121 Z3138 121),Z4028⟩⟩,⟨⟨Z288,(R (R u28 (R Z1418 u12 12) 28) u60 60),Z2402,Z3579⟩,⟨(R u76 (R u74 Z606 74) 76),(R u37 (R u1 Z1678 1) 37),(R u124 Z2684 124),Z3827⟩,⟨Z923,(R u37 Z1961 37),Z2909,Z3965⟩,⟨(R u21 Z1133 21),(R Z2222 u123 123),(R Z3207 u122 122),Z4049⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4056,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u85 Z1156 85),(R u36 Z2234 36),(R Z3233 u64 64)⟩,⟨Z333,(R u85 Z1487 85),Z2411,Z3613⟩,⟨(R Z640 u5 5),Z1712,(R u37 (R u21 Z2710 21) 37),Z3832⟩,⟨Z930,(R u37 Z1974 37),(R u57 Z2917 57),Z3972⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4093,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1205,(R u101 Z2304 101),(R u124 Z3302 124)⟩,⟨(R u65 Z447 65),Z1533,(R Z2458 u64 64),Z3665⟩,⟨Z771,(R u51 (R u36 Z1773 36) 51),Z2776,Z3882⟩,⟨Z992,Z2026,(R u121 Z2944 121),Z3992⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4124,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u121 Z1268 121),Z2346,Z3372⟩,⟨Z512,(R u32 Z1563 32),Z2562,Z3724⟩,⟨(R u76 Z804 76),(R u36 Z1843 36),(R u51 Z2813 51),Z3909⟩,⟨(R u21 Z1046 21),(R u121 Z2093 121),(R u124 (R (R (R Z3100 u92 92) u122 122) u123 123) 124),Z4014⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4146,(R u76 Z175 76),(R u76 Z175 76)⟩,Z1367,Z2388,Z3524⟩,⟨Z550,(R u32 Z1608 32),(R u51 Z2619 51),Z3784⟩,⟨(R u85 (R u65 Z875 65) 85),(R u37 Z1911 37),(R Z2884 u64 64),Z3952⟩,⟨(R u21 Z1083 21),Z2192,(R Z3179 u64 64),Z4034⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4061,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1168 85),(R u124 Z2255 124),Z3240⟩,⟨(R Z352 u69 69),(R u32 Z1501 32),Z2418,Z3618⟩,⟨(R Z694 u10 10),(R u36 Z1727 36),(R u101 (R u85 Z2736 85) 101),Z3861⟩,⟨(R u51 Z945 51),(R u101 Z1987 101),(R u57 Z2923 57),Z3977⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z4099,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,Z1220,Z2330,Z3321⟩,⟨(R u74 Z491 74),Z1545,Z2462,Z3686⟩,⟨Z776,(R u51 Z1785 51),Z2792,Z3886⟩,⟨Z1016,Z2031,(R u57 Z2953 57),Z3998⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4129,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1288,Z2367,Z3454⟩,⟨Z531,Z1572,Z2567,Z3759⟩,⟨(R u76 Z814 76),(R u101 Z1890 101),(R u51 Z2824 51),Z3916⟩,⟨(R u85 Z1062 85),Z2117,Z3105,Z4018⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4158,(R Z190 u100 100),(R Z190 u100 100)⟩,(R (R Z1389 u92 92) u123 123),Z2392,Z3564⟩,⟨Z558,(R u32 (R u28 Z1617 28) 32),(R u51 Z2651 51),Z3791⟩,⟨Z902,(R u101 Z1934 101),Z2896,Z3957⟩,⟨(R u85 Z1106 85),Z2196,Z3183,Z4040⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4082,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u32 Z1190 32),(R u76 Z2262 76),(R Z3260 u123 123)⟩,⟨Z402,(R u32 Z1512 32),Z2426,Z3652⟩,⟨Z736,Z1755,Z2753,Z3874⟩,⟨Z968,(R u101 Z2000 101),(R u57 Z2927 57),Z3982⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4114,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1229 u96 96),Z2336,Z3328⟩,⟨(R u76 (R u74 Z498 74) 76),Z1553,Z2482,Z3712⟩,⟨Z781,(R u36 Z1819 36),Z2797,Z3899⟩,⟨Z1034,Z2057,(R u57 (R u51 Z3010 51) 57),Z4002⟩⟩,⟨⟨⟨Z139,Z4135,Z139,Z139⟩,(R u74 Z1320 74),Z2375,Z3496⟩,⟨(R u76 Z541 76),Z1596,(R Z2589 u122 122),Z3763⟩,⟨Z830,(R u101 Z1895 101),(R Z2858 u115 115),Z3942⟩,⟨(R u85 Z1068 85),(R Z2141 u10 10),(R u57 Z3117 57),Z4024⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4163,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u32 (R u28 Z1395 28) 32),Z2399,Z3570⟩,⟨(R u76 Z600 76),(R u37 (R u1 Z1666 1) 37),(R u36 Z2659 36),Z3817⟩,⟨Z920,(R u101 Z1939 101),Z2906,Z3962⟩,⟨Z1129,(R Z2219 u123 123),Z3200,Z4045⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4086,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u32 Z1199 32),(R u37 Z2287 37),Z3292⟩,⟨(R u74 (R u65 Z434 65) 74),Z1518,Z2430,Z3658⟩,⟨Z749,(R Z1762 u100 100),Z2767,Z3878⟩,⟨(R Z985 u115 115),Z2019,(R u121 Z2940 121),Z3986⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4119,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u57 Z1239 57),Z2342,Z3335⟩,⟨(R u74 Z502 74),(R u32 Z1559 32),Z2488,Z3718⟩,⟨(R u32 Z791 32),(R u36 Z1830 36),Z2804,Z3904⟩,⟨(R Z1039 u92 92),(R u57 Z2070 57),(R u57 (R u51 Z3014 51) 57),Z4008⟩⟩,⟨⟨⟨(R u36 Z157 36),Z4140,(R u36 Z157 36),(R u36 Z157 36)⟩,(R u28 Z1344 28),Z2383,Z3506⟩,⟨(R u76 Z545 76),(R Z1600 u96 96),(R u51 Z2615 51),Z3778⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 (R Z1904 u69 69) 101),Z2875,Z3947⟩,⟨Z1076,Z2170,(R u121 Z3143 121),Z4029⟩⟩,⟨⟨(R Z298 u69 69),(R u21 Z1461 21),Z2404,Z3583⟩,⟨(R (R u76 Z616 76) u92 92),(R u101 (R u65 Z1692 65) 101),Z2686,Z3828⟩,⟨Z924,(R u37 Z1962 37),Z2910,Z3967⟩,⟨(R u21 Z1140 21),Z2223,(R Z3209 u122 122),Z4051⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4057,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1157 85),Z2250,(R Z3234 u64 64)⟩,⟨Z334,(R u85 Z1488 85),Z2413,Z3614⟩,⟨Z647,(R u36 Z1723 36),(R u37 (R u21 Z2716 21) 37),Z3833⟩,⟨Z932,Z1983,(R u57 Z2919 57),Z3973⟩⟩,⟨⟨⟨(R Z61 u10 10),Z4094,(R Z61 u10 10),(R Z61 u10 10)⟩,Z1214,(R u101 Z2313 101),(R u124 Z3307 124)⟩,⟨(R u76 (R u74 Z486 74) 76),Z1536,(R Z2459 u64 64),Z3668⟩,⟨Z772,(R u36 Z1774 36),Z2777,Z3883⟩,⟨(R u28 Z997 28),(R u36 Z2028 36),(R (R (R u121 Z2945 121) u122 122) u123 123),Z3995⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4125,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u121 Z1274 121),Z2348,Z3424⟩,⟨Z525,Z1566,Z2563,Z3752⟩,⟨Z805,(R u36 Z1844 36),Z2814,Z3910⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u121 Z2102 121),(R u124 (R (R (R Z3101 u92 92) u122 122) u123 123) 124),Z4015⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4147,(R u76 Z178 76),(R u76 Z178 76)⟩,Z1378,Z2389,Z3525⟩,⟨Z554,(R u32 Z1609 32),Z2647,Z3786⟩,⟨Z883,(R u37 Z1913 37),(R Z2885 u64 64),Z3953⟩,⟨(R u21 Z1086 21),Z2193,(R Z3180 u64 64),Z4036⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4063,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1170 85),(R u76 Z2256 76),Z3247⟩,⟨Z359,(R u32 Z1503 32),Z2420,Z3619⟩,⟨(R Z697 u10 10),(R u36 Z1728 36),(R u101 (R u85 Z2742 85) 101),Z3866⟩,⟨(R u51 Z954 51),(R u101 Z1995 101),(R u57 Z2924 57),Z3979⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4100,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1221,Z2332,Z3322⟩,⟨(R u74 Z495 74),Z1546,Z2464,Z3707⟩,⟨Z777,Z1809,Z2793,Z3896⟩,⟨Z1019,Z2045,(R u57 Z2954 57),Z3999⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4131,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1293,Z2368,Z3458⟩,⟨Z532,Z1591,Z2571,Z3760⟩,⟨(R u76 Z816 76),(R u101 Z1891 101),Z2830,Z3917⟩,⟨(R u85 Z1064 85),Z2138,(R u57 Z3106 57),Z4020⟩⟩,⟨⟨⟨Z247,Z4159,Z247,Z247⟩,(R (R Z1390 u92 92) u123 123),Z2394,Z3566⟩,⟨(R u76 (R u74 Z592 74) 76),(R u32 (R u28 Z1623 28) 32),(R u51 (R u36 Z2653 36) 51),Z3792⟩,⟨Z903,(R u101 Z1935 101),Z2900,Z3959⟩,⟨(R u85 Z1108 85),Z2211,(R Z3184 u64 64),Z4041⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4083,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u32 Z1191 32),(R u124 (R u76 Z2265 76) 124),(R Z3262 u123 123)⟩,⟨Z404,(R u32 Z1513 32),Z2427,Z3653⟩,⟨Z737,Z1758,Z2764,Z3875⟩,⟨Z970,Z2011,(R u57 Z2928 57),Z3983⟩⟩,⟨⟨⟨Z88,Z4115,Z88,Z88⟩,(R Z1230 u96 96),Z2339,Z3330⟩,⟨(R u76 (R u74 Z499 74) 76),(R u32 Z1554 32),Z2484,Z3713⟩,⟨(R u32 Z785 32),(R u36 Z1820 36),Z2799,Z3900⟩,⟨(R Z1036 u92 92),(R Z2058 u100 100),(R u57 Z3011 57),Z4005⟩⟩,⟨⟨⟨Z141,Z4136,Z141,Z141⟩,(R u74 Z1331 74),Z2377,Z3500⟩,⟨(R u76 Z542 76),Z1597,(R Z2591 u122 122),Z3764⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1896 101),Z2859,Z3943⟩,⟨(R u85 Z1069 85),(R Z2142 u10 10),(R u57 Z3118 57),Z4025⟩⟩,⟨⟨⟨Z284,Z4164,Z284,Z284⟩,(R u32 (R u28 Z1399 28) 32),Z2400,Z3577⟩,⟨(R u76 (R u74 Z602 74) 76),(R u37 (R u1 Z1672 1) 37),(R u36 Z2663 36),Z3820⟩,⟨Z921,(R u37 Z1959 37),Z2907,Z3963⟩,⟨(R u21 Z1130 21),(R Z2220 u123 123),(R Z3205 u122 122),Z4046⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4087,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u32 Z1200 32),(R u37 Z2290 37),(R u124 Z3295 124)⟩,⟨(R u74 (R u65 Z437 65) 74),Z1519,Z2432,Z3660⟩,⟨Z760,Z1765,Z2768,Z3879⟩,⟨(R Z988 u115 115),(R u36 Z2022 36),(R u121 Z2941 121),Z3989⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4120,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u57 Z1242 57),Z2343,Z3337⟩,⟨(R u74 Z504 74),(R u32 Z1560 32),(R u57 (R u51 Z2490 51) 57),Z3719⟩,⟨Z792,(R u36 Z1839 36),Z2806,Z3905⟩,⟨(R Z1040 u92 92),(R u57 Z2074 57),(R u57 Z3015 57),Z4009⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4142,(R u36 Z160 36),(R u36 Z160 36)⟩,(R u28 Z1347 28),Z2385,Z3508⟩,⟨(R u76 Z546 76),(R Z1601 u96 96),(R u51 Z2616 51),Z3780⟩,⟨(R u85 (R u65 Z862 65) 85),Z1905,(R Z2880 u64 64),Z3948⟩,⟨(R u21 Z1077 21),Z2171,(R u121 Z3144 121),Z4030⟩⟩,⟨⟨Z308,Z1470,Z2406,Z3586⟩,⟨Z619,(R u101 (R u65 Z1698 65) 101),(R u124 Z2688 124),Z3829⟩,⟨Z925,(R u37 Z1970 37),(R u57 Z2914 57),Z3968⟩,⟨(R u21 Z1142 21),Z2224,(R Z3210 u122 122),Z4052⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4059,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1166 85),(R u124 Z2252 124),(R Z3235 u64 64)⟩,⟨Z335,Z1496,Z2414,Z3615⟩,⟨(R Z669 u69 69),(R u36 Z1724 36),(R u37 (R u21 Z2719 21) 37),Z3835⟩,⟨Z934,(R u101 Z1985 101),(R u57 Z2921 57),Z3975⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z4095,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,Z1215,(R u101 Z2317 101),(R Z3314 u96 96)⟩,⟨(R u76 (R u74 Z488 74) 76),Z1543,(R Z2460 u64 64),Z3670⟩,⟨Z773,(R u51 (R u36 Z1775 36) 51),Z2778,Z3884⟩,⟨(R u28 Z1000 28),(R u36 Z2029 36),(R u57 Z2951 57),Z3996⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4127,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u121 Z1277 121),Z2349,Z3430⟩,⟨Z528,Z1569,Z2565,Z3756⟩,⟨(R u76 Z808 76),(R u37 (R Z1888 u5 5) 37),Z2815,Z3913⟩,⟨(R u85 Z1060 85),(R u121 Z2106 121),(R u124 (R (R (R Z3102 u92 92) u122 122) u123 123) 124),Z4016⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4154,(R u76 Z181 76),(R u76 Z181 76)⟩,Z1381,Z2390,Z3546⟩,⟨Z555,(R u32 (R u28 Z1611 28) 32),(R u51 Z2648 51),Z3787⟩,⟨Z898,(R u37 Z1915 37),Z2886,Z3955⟩,⟨(R u85 Z1103 85),Z2194,(R Z3181 u64 64),Z4037⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4064,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1171 85),(R u124 (R u76 Z2259 76) 124),(R Z3258 u123 123)⟩,⟨Z400,(R u32 Z1504 32),Z2421,Z3620⟩,⟨(R u74 Z702 74),Z1729,(R u101 (R u85 Z2745 85) 101),Z3868⟩,⟨Z957,(R u101 Z1996 101),(R u57 Z2925 57),Z3980⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z4101,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,Z1224,Z2333,Z3325⟩,⟨(R u76 (R u74 Z496 74) 76),(R Z1547 u96 96),Z2471,Z3708⟩,⟨Z779,(R (R Z1812 u100 100) u115 115),Z2794,Z3897⟩,⟨Z1022,Z2051,(R u57 Z2955 57),Z4000⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4132,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u28 Z1299 28),Z2372,Z3467⟩,⟨(R Z534 u12 12),Z1592,Z2580,Z3761⟩,⟨(R u76 Z821 76),(R u101 Z1892 101),Z2840,Z3940⟩,⟨(R u85 Z1065 85),(R Z2139 u10 10),(R u57 Z3111 57),Z4021⟩⟩,⟨⟨⟨Z258,Z4160,Z258,Z258⟩,(R (R Z1391 u92 92) u123 123),Z2395,Z3568⟩,⟨(R u76 (R u74 Z593 74) 76),(R (R u32 Z1630 32) u64 64),(R u51 Z2654 51),Z3810⟩,⟨Z904,(R u101 Z1937 101),Z2902,Z3960⟩,⟨(R u85 Z1109 85),Z2214,Z3188,Z4042⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4084,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u32 Z1196 32),(R u124 (R u76 Z2268 76) 124),(R Z3263 u123 123)⟩,⟨Z405,(R u32 Z1515 32),Z2428,Z3654⟩,⟨Z747,(R Z1760 u100 100),Z2765,Z3876⟩,⟨Z979,(R u36 Z2016 36),(R u57 Z2929 57),Z3984⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4116,(R u1 Z90 1),(R u1 Z90 1)⟩,(R Z1232 u96 96),Z2340,Z3331⟩,⟨(R u76 (R u74 Z500 74) 76),(R u32 Z1557 32),Z2486,Z3715⟩,⟨Z786,(R u36 Z1823 36),Z2802,Z3901⟩,⟨(R Z1037 u92 92),Z2064,(R u57 Z3012 57),Z4006⟩⟩,⟨⟨⟨(R u36 Z151 36),Z4137,(R u36 Z151 36),(R u36 Z151 36)⟩,(R (R Z1336 u92 92) u122 122),Z2379,Z3501⟩,⟨(R u76 Z543 76),Z1598,(R Z2592 u122 122),Z3775⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1898 101),Z2862,Z3944⟩,⟨(R u85 Z1073 85),(R Z2143 u10 10),(R u121 Z3132 121),Z4026⟩⟩,⟨⟨⟨Z287,Z4167,Z287,Z287⟩,(R u32 (R u28 Z1405 28) 32),Z2401,Z3578⟩,⟨(R u76 (R u74 Z604 74) 76),(R u37 (R u1 Z1677 1) 37),(R u36 Z2666 36),Z3826⟩,⟨Z922,(R u37 Z1960 37),Z2908,Z3964⟩,⟨(R u21 Z1131 21),(R Z2221 u123 123),(R Z3206 u122 122),Z4048⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4088,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1201,(R u37 Z2291 37),(R u124 Z3296 124)⟩,⟨(R u74 (R u65 Z440 65) 74),Z1520,Z2435,Z3661⟩,⟨Z769,(R u36 Z1770 36),Z2770,Z3880⟩,⟨Z989,(R u36 Z2023 36),(R u121 Z2942 121),Z3990⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4122,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u57 Z1248 57),Z2344,Z3339⟩,⟨(R u74 Z505 74),(R u32 Z1561 32),(R Z2537 u115 115),Z3721⟩,⟨(R u32 Z793 32),(R u36 Z1841 36),(R u51 Z2811 51),Z3907⟩,⟨(R Z1041 u92 92),(R u57 Z2076 57),(R u124 Z3095 124),Z4010⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4143,(R u76 Z172 76),(R u76 Z172 76)⟩,(R u28 Z1349 28),Z2386,Z3519⟩,⟨(R u76 Z547 76),(R Z1603 u96 96),(R u51 Z2617 51),Z3782⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1907 37),(R Z2881 u64 64),Z3950⟩,⟨(R u21 Z1079 21),Z2183,Z3155,Z4032⟩⟩,⟨⟨Z309,(R u85 Z1475 85),Z2408,Z3591⟩,⟨Z621,(R u101 (R u65 Z1703 65) 101),(R u124 Z2691 124),Z3830⟩,⟨Z927,(R u37 Z1971 37),(R u57 Z2915 57),Z3970⟩,⟨(R u21 Z1144 21),(R u36 Z2225 36),Z3211,Z4054⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
