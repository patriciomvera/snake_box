import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2570249 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 125355600674856) (lf 57349) (lf 57349)) (lf 4094074917) (lf 53332555767885) (lf 14093884496544365527102)) (node (node (lf 1543675923) (lf 16107044971) (lf 1543675923) (lf 1543675923)) (lf 140200551866527) (lf 141302345441441) (lf 3506485)) (node (lf 53328528793629) (lf 5436448837) (lf 1941613) (lf 3285391)) (node (lf 1433773) (lf 102762974726248130400632852) (lf 111830139851395718072385586) (lf 138548666662936))) (node (node (node (lf 4630814725) (lf 136351522422836) (lf 4630814725) (lf 4630814725)) (lf 434217) (lf 139103322218701) (lf 141304358969569)) (node (lf 47830836371475) (lf 680003) (lf 130307766132901) (lf 3457353)) (node (lf 123705863905425) (lf 1695823) (lf 8855504637150434525356) (lf 3473785)) (node (lf 15906250925) (lf 119311441748167) (lf 7852564533) (lf 138548935098396))) (node (node (node (lf 1122313) (lf 16644595832) (lf 1122313) (lf 1122313)) (lf 4094124085) (lf 53332689936415) (lf 3252619)) (node (lf 10404369013426366930962) (lf 125907840311429) (lf 130857051930790) (lf 3539285)) (node (lf 125905692598437) (lf 16040714383) (lf 62129856946257) (lf 83572547584016)) (node (lf 11745419407) (lf 66526963769429) (lf 8389615675) (lf 11274616867))) (node (node (node (lf 95118293082253) (lf 131955757547606) (lf 95118293082253) (lf 95118293082253)) (lf 139100905971885) (lf 140202699579599) (lf 3326235)) (node (lf 990879889489084556) (lf 12101532535098593296452) (lf 16712081641) (lf 3490145)) (node (lf 1433767) (lf 1728595) (lf 141303419314385) (lf 85772107743256)) (node (lf 132503030849681) (lf 1117015867454570708) (lf 14020088509751603462204) (lf 1335403)))) (node (node (node (node (lf 1335429) (lf 136350717116456) (lf 1335429) (lf 1335429)) (lf 103915996995749) (lf 53332555702301) (lf 141304358887615)) (node (node (lf 115460667555987) (lf 16912449643) (lf 115460667555987) (lf 115460667555987)) (lf 140200551768223) (lf 1859683) (lf 3408193)) (node (lf 6509830175) (lf 7315497029) (lf 68727060930637) (lf 3441009)) (node (lf 1532079) (lf 990910679573217476) (lf 1859795) (lf 10940022812))) (node (node (node (lf 11074117765) (lf 14228676692) (lf 11074117765) (lf 11074117765)) (lf 335897) (lf 139103053717661) (lf 141304224686305)) (node (lf 1253401) (lf 1728707) (lf 1062977070778040484) (lf 3195211)) (node (lf 417827) (lf 7449731143) (lf 69826572574767) (lf 3375485)) (node (lf 15906349229) (lf 118761685926086) (lf 8523800663) (lf 92369580261406))) (node (node (node (lf 2751602697) (lf 17047249022) (lf 2751602697) (lf 2751602697)) (lf 68723570860061) (lf 52232641437727) (lf 3416479)) (node (lf 102814874558611) (lf 1026937276495052932) (lf 62129454227497) (lf 3473751)) (node (lf 99517413499013) (lf 62128917192783) (lf 13577312605488510992464) (lf 92368640737296)) (node (lf 1450033) (lf 8120967257) (lf 16980599003) (lf 1597475))) (node (node (node (lf 87420906365063) (lf 125359358771296) (lf 87420906365063) (lf 87420906365063)) (lf 1135011022429913260) (lf 8265145767599913156766) (lf 3408159)) (node (lf 86441664369572614550798358) (lf 12101532535098593280008) (lf 132506789388457) (lf 3342691)) (node (lf 2751766537) (lf 6107619411) (lf 9445818464106941382832) (lf 92369177608216)) (node (lf 797232803100295312) (lf 104576584825608357357961242) (lf 141304224653501) (lf 16643981347)))) (node (node (node (node (lf 1335443) (lf 13087703092) (lf 1335443) (lf 1335443)) (lf 103366241173668) (lf 68725718556701) (lf 1153061709118554302)) (node (node (lf 46731190542357) (lf 136355548954736) (lf 46731190542357) (lf 46731190542357)) (lf 516129) (lf 55531981545509) (lf 3522881)) (node (lf 6509830161) (lf 14832771277) (lf 139104396091621) (lf 3359091)) (node (lf 1417261) (lf 120960776315076) (lf 8389599349) (lf 13087506460))) (node (node (node (lf 1543626759) (lf 15033983072) (lf 1543626759) (lf 1543626759)) (lf 4094124083) (lf 9298167940976811278492) (lf 1157564759124345056)) (node (lf 14496825497) (lf 6778626117) (lf 16040927399) (lf 3342667)) (node (lf 1466531) (lf 14027448519) (lf 16175194287) (lf 3473789)) (node (lf 3288719375) (lf 53332287348821) (lf 140754200363224) (lf 116558836432926))) (node (node (node (lf 92919001325703) (lf 15772319828) (lf 92919001325703) (lf 92919001325703)) (lf 4094009373) (lf 140202833862875) (lf 3547567)) (node (lf 1286173) (lf 12027664488512300269574) (lf 8121098345) (lf 3440987)) (node (lf 8412526040113757855906) (lf 6510223377) (lf 13577312604388730732592) (lf 116557896908816)) (node (lf 3288702993) (lf 119311441764505) (lf 9372081034554964132026) (lf 14228414548))) (node (node (node (lf 97316510998665) (lf 138553498501216) (lf 97316510998665) (lf 97316510998665)) (lf 8523341883) (lf 53332690051153) (lf 3195179)) (node (lf 122608365592719) (lf 1794253) (lf 893035) (lf 3457381)) (node (lf 128104984289417) (lf 14295916691) (lf 974947) (lf 116558433779736)) (node (lf 1482931) (lf 14698569883) (lf 1153060609606779068) (lf 17046683683)))) (node (node (node (node (lf 1409359877) (lf 125356405981236) (lf 1409359877) (lf 1409359877)) (lf 1556658) (lf 139103053766869) (lf 141304359002361)) (node (node (lf 46732801187861) (lf 139654620758136) (lf 46732801187861) (lf 46732801187861)) (lf 1441185969645944864) (lf 107598678058756990325784612) (lf 3227975)) (node (lf 88521357598865) (lf 15906480325) (lf 139104396091565) (lf 3375481)) (node (lf 7315365933) (lf 103366625961301253300994070) (lf 8389566565) (lf 125354795368476))) (node (node (node (lf 11208351879) (lf 1597547) (lf 11208351879) (lf 11208351879)) (lf 12819325107) (lf 53332690001999) (lf 3187075)) (node (lf 1269787) (lf 6778560517) (lf 130857454813382) (lf 3391829)) (node (lf 55528894341157) (lf 16040714439) (lf 17114718383) (lf 3408255)) (node (lf 11879702695) (lf 6510288983) (lf 140754200363224) (lf 131951999451166))) (node (node (node (lf 756683911430455428) (lf 139652204838996) (lf 756683911430455428) (lf 756683911430455428)) (lf 103916399665309) (lf 140202833862863) (lf 3162395)) (node (lf 88521223397517) (lf 14430036103) (lf 13282196226605860028456) (lf 3375457)) (node (lf 11745435815) (lf 132506252353741) (lf 141303419347177) (lf 131951059927056)) (node (lf 7583703057) (lf 136904298930389) (lf 14020088513050675347516) (lf 15033720928))) (node (node (node (lf 7674638256168252850316) (lf 131956697071716) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 69823216705567) (lf 12986944728738332016672) (lf 3326251)) (node (lf 999903581619609742) (lf 1925327) (lf 1941739) (lf 3195245)) (node (lf 1044931881915957384) (lf 1744981) (lf 1007699) (lf 10201423896)) (node (lf 1466515) (lf 68725987057755) (lf 69826438225983) (lf 13087604776))))) (node (node (node (node (node (lf 155655) (lf 11275165736) (lf 155655) (lf 155655)) (lf 4094074901) (lf 68725987057749) (lf 14093884494345342271550)) (node (node (lf 1812111379) (lf 16108052592) (lf 1812111379) (lf 1812111379)) (lf 12819226783) (lf 9445746397716005191888) (lf 3522869)) (node (lf 2214846489) (lf 6241787981) (lf 68727060930661) (lf 3342703)) (node (lf 1532077) (lf 102762974708232082422267924) (lf 2056419) (lf 139648178307096))) (node (node (node (lf 9463472261) (lf 138550545711156) (lf 9463472261) (lf 9463472261)) (lf 434201) (lf 139103322218653) (lf 141304358904033)) (node (lf 47830836371463) (lf 811075) (lf 128108474179749) (lf 3490121)) (node (lf 1008894837821505680) (lf 5436465223) (lf 9298240007368015970476) (lf 3506553)) (node (lf 12684992677) (lf 122610110881991) (lf 7852433461) (lf 139648446742556))) (node (node (node (lf 2751537159) (lf 16912449603) (lf 2751537159) (lf 2751537159)) (lf 4094124061) (lf 69825498701855) (lf 3293443)) (node (lf 87421711769747) (lf 125908377182341) (lf 1908841) (lf 3359063)) (node (lf 99517145063557) (lf 1712209) (lf 62129856913457) (lf 85771570872336)) (node (lf 16040452263) (lf 53332287332377) (lf 8523833435) (lf 11275624488))) (node (node (node (lf 112711552966797) (lf 136353804124246) (lf 112711552966797) (lf 112711552966797)) (lf 139100905971869) (lf 122609976598687) (lf 3440925)) (node (lf 990895282853224602) (lf 12101460473105837752328) (lf 16175145129) (lf 3514795)) (node (lf 1368199) (lf 5839167571) (lf 9445818464107210014928) (lf 86871619387416)) (node (lf 97318390276241) (lf 1008925627905638552) (lf 141304224768189) (lf 1925283)))) (node (node (node (node (lf 1597573) (lf 138549740404776) (lf 1597573) (lf 1597573)) (lf 103366241173668) (lf 68725987057693) (lf 141304358756543)) (node (node (lf 29139004465171) (lf 16913358972) (lf 29139004465171) (lf 29139004465171)) (lf 1144019321196232862) (lf 13060772240729089523746) (lf 3440961)) (node (lf 53328528777241) (lf 7315628109) (lf 68727060930605) (lf 3457393)) (node (lf 1925295) (lf 120960776315090) (lf 1859763) (lf 92369446043676))) (node (node (node (lf 13221798021) (lf 14362001475) (lf 13221798021) (lf 13221798021)) (lf 991273) (lf 139103053652125) (lf 141303956250849)) (node (lf 18143619768341) (lf 1859779) (lf 1044961022799544484) (lf 3244363)) (node (lf 811043) (lf 5302181903) (lf 13503521126143666798638) (lf 3391869)) (node (lf 15906218125) (lf 122060287959238) (lf 2039929) (lf 98966650126366))) (node (node (node (lf 2751668233) (lf 117661971955796) (lf 2751668233) (lf 2751668233)) (lf 4094074925) (lf 69825364418591) (lf 3449251)) (node (lf 120409073885339) (lf 1630279) (lf 8121032805) (lf 3490135)) (node (lf 125906229502117) (lf 6510223437) (lf 13577312605488510992432) (lf 98965710602256)) (node (lf 3288719401) (lf 6510288921) (lf 16980598971) (lf 1335363))) (node (node (node (lf 927837190414786694) (lf 15033262176) (lf 927837190414786694) (lf 927837190414786694)) (lf 1135011022429847708) (lf 9371954918371161129118) (lf 3440927)) (node (lf 86441664369572614550798350) (lf 12175328519692063703106) (lf 136904835899561) (lf 3375461)) (node (lf 7046766601) (lf 5839151123) (lf 1007733) (lf 98966247473176)) (node (lf 1080961229026328744) (lf 14967087323) (lf 141304224522429) (lf 16644333688)))) (node (node (node (node (lf 1597587) (lf 116560312827956) (lf 1597587) (lf 1597587)) (lf 12617949348) (lf 105180088500219139439820828) (lf 1153061709118423230)) (node (node (lf 46732801155093) (lf 138554572243056) (lf 46732801155093) (lf 46732801155093)) (lf 499761) (lf 59930162274341) (lf 3547567)) (node (lf 88521357631641) (lf 15906513101) (lf 132507057823949) (lf 3391859)) (node (lf 3288702989) (lf 1761367) (lf 8121131109) (lf 116558702215196))) (node (node (node (lf 4764917767) (lf 15301640259) (lf 4764917767) (lf 4764917767)) (lf 12819341499) (lf 1826911) (lf 1157564758855909600)) (node (lf 14496768136) (lf 5167947781) (lf 15637995687) (lf 3391821)) (node (lf 1859747) (lf 14966989007) (lf 140203907735759) (lf 3506557)) (node (lf 7449485359) (lf 5973401685) (lf 17181909224) (lf 117658348077086))) (node (node (node (lf 84122371432581) (lf 131955623329876) (lf 84122371432581) (lf 84122371432581)) (lf 8389107757) (lf 123710025162959) (lf 3383707)) (node (lf 51129237069845) (lf 14430101703) (lf 66528037642281) (lf 3178845)) (node (lf 8412490009117514285188) (lf 7583965201) (lf 132507192107241) (lf 117657408552976)) (node (lf 7583703085) (lf 136904298930391) (lf 2072701) (lf 14362001443))) (node (node (node (lf 6493974569610265067656) (lf 139653010145376) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 4228243487) (lf 12986944728738600517712) (lf 3244331)) (node (lf 855771900802187406) (lf 1925325) (lf 909419) (lf 3506533)) (node (lf 792726454291169416) (lf 14698602707) (lf 974931) (lf 117657945423896)) (node (lf 12550840499) (lf 9224371956933029675162) (lf 1139548160517701820) (lf 17046986878)))) (node (node (node (node (lf 4630585349) (lf 12080472116) (lf 4630585349) (lf 4630585349)) (lf 1458342) (lf 139103053766813) (lf 141304359002353)) (node (node (lf 46732801122309) (lf 139654889193596) (lf 46732801122309) (lf 46732801122309)) (lf 1597507) (lf 107598678076771388835266596) (lf 3375433)) (node (lf 123705863954585) (lf 13758931085) (lf 139104127590605) (lf 3408249)) (node (lf 11879686309) (lf 103367511432038939215151126) (lf 8389566549) (lf 15771861020))) (node (node (node (lf 13355835527) (lf 16107044931) (lf 13355835527) (lf 13355835527)) (lf 16845889723) (lf 69825498701911) (lf 3195139)) (node (lf 32437673631771) (lf 55531042086981) (lf 130857454813350) (lf 3424597)) (node (lf 55528894275589) (lf 13893165199) (lf 16040714415) (lf 3441023)) (node (lf 12819243183) (lf 66526963769431) (lf 2056315) (lf 136350046027806))) (node (node (node (lf 756688309476966532) (lf 125358687682646) (lf 756688309476966532) (lf 756688309476966532)) (lf 139100906021045) (lf 140202833862815) (lf 3244315)) (node (lf 121506840682651) (lf 963883583311200390) (lf 16175145189) (lf 3408225)) (node (lf 11342766215) (lf 132506252353681) (lf 132507057856721) (lf 136349106503696)) (node (lf 91882494582086001678942224) (lf 123709622493337) (lf 14020088513050675216444) (lf 15301640227))) (node (node (node (lf 7674638256168252850312) (lf 136354743648356) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 69823216607263) (lf 12986944727638820388896) (lf 3326257)) (node (lf 999903581552459918) (lf 1794243) (lf 1958123) (lf 3342701)) (node (lf 1044931881915941000) (lf 51132995510293) (lf 1007667) (lf 15771828248)) (node (lf 1482805) (lf 53332555816989) (lf 14093884496544902529118) (lf 116559507521576))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 15771959336) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 3557072917) (lf 53332555767837) (lf 141304358985951)) (node (node (lf 5570224147) (lf 16643981419) (lf 5570224147) (lf 5570224147)) (lf 17114325167) (lf 9445746397716005191840) (lf 3350935)) (node (lf 2214846481) (lf 7315529805) (lf 62129722662989) (lf 3375473)) (node (lf 1925293) (lf 102762974726248130400518164) (lf 2056403) (lf 86871887822876))) (node (node (node (lf 11074084997) (lf 139650057355316) (lf 11074084997) (lf 11074084997)) (lf 991285) (lf 139103053717709) (lf 141304224751857)) (node (lf 10256524826167014998022) (lf 1614019) (lf 130307497435301) (lf 3539273)) (node (lf 1335331) (lf 7449747535) (lf 1957999) (lf 3187075)) (node (lf 11611185293) (lf 999917878962176198) (lf 8523817079) (lf 10603487262))) (node (node (node (lf 2751537157) (lf 16913031292) (lf 2751537157) (lf 2751537157)) (lf 8389107771) (lf 52232909938719) (lf 3326211)) (node (lf 102815008792731) (lf 954875284410613892) (lf 66528037642341) (lf 3408215)) (node (lf 125906229469349) (lf 6510223439) (lf 62129856716849) (lf 86871082516496)) (node (lf 16040583343) (lf 8120901717) (lf 8523833403) (lf 12080021539))) (node (node (node (lf 918828892453707908) (lf 138552827412566) (lf 918828892453707908) (lf 918828892453707908)) (lf 139100905906333) (lf 140202699579551) (lf 3522845)) (node (lf 990895282853224588) (lf 12101532535097922191368) (lf 16712016041) (lf 3539297)) (node (lf 1384489) (lf 6107603027) (lf 9445818464107210014896) (lf 10200834072)) (node (lf 132503030833321) (lf 6376104027) (lf 139105067180221) (lf 16107044899)))) (node (node (node (node (lf 1335431) (lf 139649252048936) (lf 1335431) (lf 1335431)) (lf 12617949362) (lf 68725718556749) (lf 140203773386943)) (node (node (lf 46731190509587) (lf 17046683755) (lf 46731190509587) (lf 46731190509587)) (lf 516157) (lf 1876195) (lf 3473729)) (node (lf 6509830173) (lf 100344827939109294114897932) (lf 110016382146554406048989228) (lf 3482023)) (node (lf 1532067) (lf 118761551708356) (lf 1728691) (lf 98966515908636))) (node (node (node (lf 1543577607) (lf 14362894422) (lf 1543577607) (lf 1543577607)) (lf 991257) (lf 9298167940976811344076) (lf 1157564759124410608)) (node (lf 10738671752) (lf 1613893) (lf 1062975421309026468) (lf 3260747)) (node (lf 1351843) (lf 7449731087) (lf 17114734831) (lf 3416479)) (node (lf 8707709976289488437388) (lf 122060220809414) (lf 13872496543863466164312) (lf 10603749406))) (node (node (node (lf 84122371432583) (lf 123159530176596) (lf 84122371432583) (lf 84122371432583)) (lf 4094074909) (lf 105785658228184424664121374) (lf 3482023)) (node (lf 981886983952629915) (lf 5839118407) (lf 66527500738601) (lf 3539287)) (node (lf 125906229436549) (lf 62128917192781) (lf 13577312605488510795824) (lf 9664225296)) (node (lf 7583703087) (lf 123709622509781) (lf 17114816699) (lf 1597603))) (node (node (node (lf 927837191354318991) (lf 15772418144) (lf 927837191354318991) (lf 927837191354318991)) (lf 1564735) (lf 9371954918370892693662) (lf 3522847)) (node (lf 86441664369572614550765582) (lf 1695949) (lf 136905372803241) (lf 3391845)) (node (lf 89464347790445215167578120) (lf 14430150867) (lf 958547) (lf 10201096216)) (node (lf 1080961229026328720) (lf 14832853147) (lf 1153060609606910172) (lf 16912449571)))) (node (node (node (node (lf 873787397950718084) (lf 117659824472116) (lf 873787397950718084) (lf 873787397950718084)) (lf 12819259559) (lf 105181121517887267174711324) (lf 1153061708313116862)) (node (node (lf 29139004465157) (lf 139654083887216) (lf 29139004465157) (lf 29139004465157)) (lf 4094042145) (lf 107598678076773038304280644) (lf 3227973)) (node (lf 88521357631633) (lf 14027432077) (lf 132507057823917) (lf 3506547)) (node (lf 7315267629) (lf 52232641470535) (lf 8121131093) (lf 117658213859356))) (node (node (node (lf 11208302727) (lf 15302418532) (lf 11208302727) (lf 11208302727)) (lf 12685107355) (lf 53332690034775) (lf 1157563659344281824)) (node (lf 118757994471560) (lf 6778691653) (lf 15235342503) (lf 3359055)) (node (lf 1351717) (lf 14027448463) (lf 140203907735727) (lf 3359103)) (node (lf 7449600047) (lf 66526426882133) (lf 17181909208) (lf 125354929586206))) (node (node (node (lf 92919001325701) (lf 136353669906516) (lf 92919001325701) (lf 92919001325701)) (lf 8389107741) (lf 140202833862871) (lf 3178773)) (node (lf 85837127663781805736280084) (lf 118211393151111) (lf 7584161833) (lf 3211615)) (node (lf 1368103) (lf 62128917192721) (lf 141303419363565) (lf 125353990062096)) (node (lf 3288670225) (lf 123709622509721) (lf 68727732019261) (lf 14362632278))) (node (node (node (lf 7674566190327676371080) (lf 15301697636) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 8523341871) (lf 12986944728738600517664) (lf 3260715)) (node (lf 999887088878043278) (lf 1695939) (lf 876643) (lf 3260777)) (node (lf 1044931881915957412) (lf 14430134419) (lf 974899) (lf 123155503644696)) (node (lf 12148170899) (lf 1810525) (lf 1153060608667254972) (lf 98967321215016)))) (node (node (node (node (lf 2483200005) (lf 15772057652) (lf 2483200005) (lf 2483200005)) (lf 1556646) (lf 123709890928845) (lf 141304359002337)) (node (lf 83417800140907063963435012) (lf 565315) (lf 107598678076773038304034852) (lf 3408201)) (node (lf 88521223381137) (lf 15906611405) (lf 139104127590573) (lf 3424633)) (node (lf 12685025453) (lf 103367511405016791359471638) (lf 8389566517) (lf 131951865233436))) (node (node (node (lf 13356032135) (lf 16107724912) (lf 13356032135) (lf 13356032135)) (lf 9224227824150620029082) (lf 53332690001951) (lf 3219847)) (node (lf 50029859676187) (lf 97926681115943859833552900) (lf 127558517047462) (lf 3473749)) (node (lf 99517413531813) (lf 16040845519) (lf 9372026984762365821102) (lf 3506559)) (node (lf 16040468655) (lf 8120901719) (lf 8523849851) (lf 138549069316126))) (node (node (node (lf 1155085) (lf 14362173526) (lf 1155085) (lf 1155085)) (lf 139100906021021) (lf 140202699612375) (lf 3277083)) (node (lf 121508719763613) (lf 5436399685) (lf 16712016101) (lf 3440993)) (node (lf 1384615) (lf 1080987069898670284) (lf 141303419347121) (lf 138548129792016)) (node (lf 97318524493969) (lf 136903762026649) (lf 14020088513050138345532) (lf 15302156388))) (node (node (node (lf 7674638256168252833928) (lf 138553766936676) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12819325087) (lf 141302345490593) (lf 3391797)) (node (lf 1318945) (lf 1925339) (lf 1925347) (lf 3211631)) (node (lf 483375) (lf 102762974726248130400632900) (lf 811091) (lf 131951596797976)) (node (lf 3557187621) (lf 68725718605909) (lf 14093884496544902529086) (lf 117659019165736))))) (node (node (node (node (node (lf 1106053) (lf 131952670539816) (lf 1106053) (lf 1106053)) (lf 93091568025196665124454420) (lf 68725987057741) (lf 141304358985919)) (node (node (lf 14161240211) (lf 16644923512) (lf 14161240211) (lf 14161240211)) (lf 17114325151) (lf 9445746397716005126304) (lf 3375425)) (node (lf 53328528793617) (lf 6241755205) (lf 62129722662957) (lf 3408241)) (node (lf 1433763) (lf 119311307530437) (lf 2056371) (lf 10469269532))) (node (node (node (lf 13221568645) (lf 14227767363) (lf 13221568645) (lf 13221568645)) (lf 8120606761) (lf 121510330736797) (lf 141304224751841)) (node (lf 10256777027746147745798) (lf 1630403) (lf 1062977070778040516) (lf 3162443)) (node (lf 303139) (lf 5436465167) (lf 69826572574799) (lf 3219847)) (node (lf 15906218149) (lf 122060287959250) (lf 8121147479) (lf 10940039198))) (node (node (node (lf 1677860873) (lf 17046683715) (lf 1677860873) (lf 1677860873)) (lf 68723570860085) (lf 69825364418639) (lf 3350935)) (node (lf 120407194837147) (lf 1026932878448541828) (lf 7584161893) (lf 3424599)) (node (lf 125905424130181) (lf 7583965263) (lf 62129722499121) (lf 10939924496)) (node (lf 16040452239) (lf 5973385241) (lf 17114833147) (lf 12080930868))) (node (node (node (lf 17043571204103) (lf 139652339056726) (lf 17043571204103) (lf 17043571204103)) (lf 851282596235411612) (lf 9371954918371161194702) (lf 3359007)) (node (lf 1302559) (lf 12101532535098593296392) (lf 136905372803301) (lf 3309923)) (node (lf 3288670245) (lf 5704933395) (lf 8892402629997261095088) (lf 10939990040)) (node (lf 132503030833297) (lf 8255168603) (lf 141304224653533) (lf 16107462768)))) (node (node (node (node (lf 1597575) (lf 12080144436) (lf 1597575) (lf 1597575)) (lf 12148162724) (lf 51132995575837) (lf 1153061709118554334)) (node (node (lf 46732801122323) (lf 17047576702) (lf 46732801122323) (lf 46732801122323)) (lf 4228358177) (lf 1876069) (lf 3506497)) (node (lf 6509830169) (lf 14027432133) (lf 110016824881924623630434348) (lf 3506545)) (node (lf 1053944579064430754) (lf 120960574963908) (lf 137454121795762) (lf 10469531676))) (node (node (node (lf 4764803079) (lf 15033172035) (lf 4764803079) (lf 4764803079)) (lf 8120508441) (lf 8265136760400524181660) (lf 1157564759124410592)) (node (lf 118757994471560) (lf 5704884293) (lf 16040927431) (lf 3293515)) (node (lf 1368227) (lf 100949364644900102929432590) (lf 16175194319) (lf 3441021)) (node (lf 1433647) (lf 1777753) (lf 141303956185305) (lf 13087522846))) (node (node (node (lf 92918464454791) (lf 14227955796) (lf 92918464454791) (lf 92918464454791)) (lf 8389107765) (lf 123710025195735) (lf 3514795)) (node (lf 981886983818403986) (lf 5839052807) (lf 7047258153) (lf 3359067)) (node (lf 6641602578041397330052) (lf 7584096337) (lf 13577312605488242360368) (lf 13087408144)) (node (lf 3288703017) (lf 136903762043093) (lf 16846119099) (lf 14227767331))) (node (node (node (lf 927837191354310790) (lf 136354475212896) (lf 927837191354310790) (lf 927837191354310790)) (lf 4228341791) (lf 1843297) (lf 3424553)) (node (lf 122608365609119) (lf 1679555) (lf 1117024664621449384) (lf 3424613)) (node (lf 128104447402121) (lf 14698586323) (lf 1007735) (lf 13087473688)) (node (lf 1466419) (lf 14967070875) (lf 1153060609606910140) (lf 16912769148)))) (node (node (node (node (lf 1089541) (lf 123157382692916) (lf 1089541) (lf 1089541)) (lf 12752142502) (lf 139103322218715) (lf 1148555359906676926)) (node (node (lf 46731190509573) (lf 138555109113976) (lf 46731190509573) (lf 46731190509573)) (lf 401441) (lf 107598678076773038304280612) (lf 3211591)) (node (lf 123705863954589) (lf 14832738501) (lf 139104396091597) (lf 3252619)) (node (lf 7315234853) (lf 103367511432038939215151174) (lf 8121131061) (lf 123155772080156))) (node (node (node (lf 13355786375) (lf 1925187) (lf 13355786375) (lf 13355786375)) (lf 16845873339) (lf 69825498701915) (lf 3162371)) (node (lf 118757994471560) (lf 5704818693) (lf 16040648871) (lf 3375445)) (node (lf 55528894308389) (lf 14966972615) (lf 17114718415) (lf 3383707)) (node (lf 7449468943) (lf 48934106603545) (lf 16712007896) (lf 15771877406))) (node (node (node (lf 92919001391241) (lf 138552693194836) (lf 92919001391241) (lf 92919001391241)) (lf 68723570810909) (lf 123710025162911) (lf 3211543)) (node (lf 85837127663781805736230924) (lf 13893165191) (lf 8121032745) (lf 3318163)) (node (lf 11745435815) (lf 132506252353743) (lf 141303419363505) (lf 15771762704)) (node (lf 7583703081) (lf 136903762043033) (lf 14020088513050675347548) (lf 15033172003))) (node (node (node (lf 7674638247921714299016) (lf 15772450916) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 8523341855) (lf 12986944728738600452128) (lf 3309867)) (node (lf 8191210140627843104910) (lf 1794255) (lf 1007723) (lf 3178861)) (node (lf 1044928033423917192) (lf 8043744303020015894674) (lf 1007715) (lf 125354526933016)) (node (lf 1532083) (lf 53332555817045) (lf 2089087) (lf 11274838056)))) (node (node (node (node (lf 4630683653) (lf 131953475846196) (lf 4630683653) (lf 4630683653)) (lf 12752142502) (lf 139103322218709) (lf 141304358969585)) (node (lf 47830836387863) (lf 581699) (lf 125909316706469) (lf 3424585)) (node (lf 123705863938201) (lf 15906480269) (lf 139104127393965) (lf 3449251)) (node (lf 11879686285) (lf 103367511432038939215052822) (lf 7852564565) (lf 136349911810076))) (node (node (node (lf 891803995215036551) (lf 16643981379) (lf 891803995215036551) (lf 891803995215036551)) (lf 1548349) (lf 69825498701903) (lf 3227907)) (node (lf 50029725442067) (lf 125908377247941) (lf 130857454583974) (lf 3490133)) (node (lf 95119098552453) (lf 14966972559) (lf 1974385) (lf 3539327)) (node (lf 12819226791) (lf 6510288981) (lf 8389615707) (lf 139648580960286))) (node (node (node (lf 86321394720901) (lf 15772336214) (lf 86321394720901) (lf 86321394720901)) (lf 103915996946589) (lf 122610245099679) (lf 3293467)) (node (lf 121508719730829) (lf 5436383241) (lf 15638241449) (lf 3473761)) (node (lf 11342766215) (lf 1080978823360118928) (lf 132507057660081) (lf 139647641436176)) (node (lf 132503030849705) (lf 136904298930329) (lf 114852565098911132447113276) (lf 1925155))) (node (node (node (lf 1204243) (lf 139653278580836) (lf 1204243) (lf 1204243)) (lf 17114325179) (lf 123709890961617) (lf 3424565)) (node (lf 2214846493) (lf 1053962173398220994) (lf 2056427) (lf 3244399)) (node (lf 10994736881380318609442) (lf 102762089264516544363790356) (lf 811059) (lf 136349643374616)) (node (lf 33538661834773) (lf 51133398294557) (lf 14093884496544902398014) (lf 123156577386536))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9342f984290f3d 0x97c109489d847e 0x7c410c41498292 0x22860a18212913f) (w 0xe6a451c5bd0bfd 0x15e41be48a586c6 0x193439786bd0bae 0x127437786f10c96)) (q (w 0x193628182b5098e 0x229e2b985790bfd 0xe62454c72d0dd9 0x1b0a1ccc39f0ae6) (w 0x22ae34d839f8e6e 0x1b6c456c72d0e55 0x11d4458c5d7115f 0x1ae0e3806a9167))) (q (q (w 0xe2a45ac58b0975 0x16141c548b786de 0x171c2f648b98bda 0xd8c1d983809177) (w 0x22fe39b8734917b 0x112c2ed85ff0e52 0x1c1a460c5bd0b52 0x15242eb88c3915a)) (q (w 0x7e40fb80ce918b 0x231e30c88ba819f 0x23264108823104a 0x232e39a87370e31) (w 0x233636187370d6d 0x17c2467c7270d51 0x1cdc36c48d18b8e 0x11e446ac73511a7)))) (q (q (q (w 0x194c388858091af 0x236608d87ba8e23 0x18742e382610be1 0x237623283a691b7) (w 0x1eac409882506da 0xa1c10e48df902a 0x1262471c15d11c3 0xa1c10c48e58afa)) (q (w 0x23a639686b891cf 0x144425348eb8db6 0x234e46986c291db 0x57425e48ef872e) (w 0x23ce37186e091e3 0x23d614c84790d1e 0x17ea47bc71f0d75 0x17ba47cc3970af2))) (q (q (w 0x195c05248fb8b8e 0x23f608980f4814b 0x23fe1fa85010be5 0x17d2480c7370e09) (w 0x1b5c35749038a22 0x24160bf82eb0cee 0x832483c15b0435 0xcb447c490983ea)) (q (w 0x4f4109432b8656 0xdfc2b6838491f3 0x5fc323867886ff 0x242e1b6838a8cf3) (w 0x17c2486c15b0439 0x16a444c490f84c6 0x244e214838a9223 0x63a48ac1f10419))))) (q (q (q (q (w 0x1cb433e49178336 0x1fac42080148cfb 0x246628b85f49083 0x246e378870d0d79) (w 0x11ea48ec4990706 0x57425f491f91d6 0x248e131820c9243 0xe12492c27f031d)) (q (w 0x1b8c35f4927923e 0x24ae30c85b29253 0x24b6096812f02ed 0x1c6a497c71f0e39) (w 0x170c2ff493191d2 0x24d62c6821a9267 0x120a49bc5c907e5 0x19dc0bf49398842))) (q (q (w 0x240648087349277 0x16b249ec15f02f1 0x1ebc00a493f9262 0x4c410d47af8f4e) (w 0x7c44914941825e 0x250e38f872e9247 0x2516430861f10cd 0x25124a3c4b30b6d)) (q (w 0x176c2f085bd0a06 0x25263838550928b 0x176a4a5c3bf1025 0x187c3be494d8ade) (w 0xefc3b8494f8f06 0x254e11087fa92a3 0xc64291495582ba 0x25661d785b692af)))) (q (q (q (w 0xfbc233495b8966 0x3ce07c80f3066e 0x1bf21f7c5cf0b1d 0x119e29582eb119e) (w 0x1a7a467c71f0d8d 0x257e36e895d8e3e 0x444024847905ce 0x258e2e3860e92c3)) (q (w 0x1dda4b2c7170c7d 0x69c2914967894e 0x163a4b4c4a70956 0x9840c7496b8ba2) (w 0x25be110876a92db 0x8344b6c25b12d9 0x1dac0f8816112e3 0x18c43bd812f0442))) (q (q (w 0x1da4237853f0bee 0x25d6079876292e7 0x12cc2d9815d12e5 0x9dc07e897492e7) (w 0x1b74451847904da 0x1a7c329864b0e6a 0x11bc16582e10d36 0x1dcc21d85a90bee)) (q (w 0x2e407e80f692eb 0xfe41b483e908ea 0x1bf431e86a905d6 0x9dc13a852b0ec6) (w 0x1cec45185fb04da 0x1db43bc86d10dba 0x3de2de843b0b52 0xbac00289650d55)))))) (q (q (q (q (q (w 0x1141b480850da3 0xb941cb83990086 0x3dc325869f0d8e 0x1d9416589750696) (w 0x10ec2d4876d0ef2 0x9d429549658ee6 0x25d62de88a30bf6 0x3e407d8115019d)) (q (w 0x9f44b540cf8432 0x28c3b180cf042a 0x1db43b2877b000a 0xa4c28085d8819f) (w 0x843bb816d094e 0x194c39480cf0572 0x1bf431f89750e6a 0x1aa4355863d0c82))) (q (q (w 0x15b41b4808505d6 0x1b1c1cb839906c2 0x3dc3a0864b0cde 0x5541a5835105be) (w 0x16a42fb876d0ef2 0xab43c085bd0876 0xb9c4ae80f68043 0x175a07dc01b0566)) (q (w 0xc1c18486530e52 0x1aac4ba82eb0e6a 0x18fc31e86410dfa 0xda404280cf0c76) (w 0x1db43bc83610ada 0x1e042de85a90bee 0x3dc1838472810b 0x1b1c329864b0db2)))) (q (q (q (w 0x1d020aac43b0d86 0xe5c4b08399010a 0x259401080fb02aa 0x1dcc21d85a90596) (w 0xa342ec40218f02 0x192439a872b1146 0x11e436c86db0ca6 0x22207dc5bd0222)) (q (w 0x1dc0fa806501b2 0x5402d814f00f6 0x3ec3a08085002e 0x14542ae83610ada) (w 0x12ac1cb83990a02 0xa9c1568155094e 0x16a401e812f0596 0x1ddc3c0877d0876))) (q (q (w 0x11ca042c769099e 0x10ec36e80f7080e 0x3ee479847881b3 0x192c34f816b05c5) (w 0x1e04165808501b2 0x8ec2e840858ed2 0x3660fc858f0432 0x18fc0678017002a)) (q (w 0xdac17586ab0c82 0xe5c1cc836106d2 0x3dc3a0864b0d8e 0x84042834b06a2) (w 0x1dec09782cb0ed2 0xbdc176876d0ef2 0xcdc198833b0642 0x17dc01e82a705b6))))) (q (q (q (q (w 0x1e043b9843b0b52 0x25cc3be862502ba 0x256c4a383cf0b66 0x11ca010c4b3096a) (w 0x161c30b40859162 0x163c3038218819f 0x22bc2ed40f783f2 0x5b6161896882ab)) (q (w 0x5b41c380f70029 0xf409782a712d2 0x3de3bd84b50966 0x17620b6c577092d) (w 0x7c42bb820d047e 0x8840b4876b092e 0x7c4107428d8b32 0x1a7c14682e68527))) (q (q (w 0x192432586ed0e56 0x75c2a887070e12 0x140c263815d0ed2 0x1df41a780f70eee) (w 0x1e0c30c861f0f02 0xb6c17685b30042 0xb2c1538947079e 0x864ad84b3007a)) (q (w 0x17842de8503129d 0x10ec1cb40f78bb6 0x259a159c5a9051b 0xb7e15682b50a02) (w 0xe1e35c872d0d39 0xe4c337c3e30b6d 0x22c601084b308de 0xfce063841b07e5)))) (q (q (q (w 0x75c17082df0aa1 0x146c25442df89aa 0x12cc1d085b6929f 0x259611f820c92c3) (w 0x7c42c785e30419 0x5743b482210ed6 0x22c43b984b512c2 0x974132818e8bc7)) (q (w 0x259e09b849892c3 0x11e44b5c8d50bfd 0x19124b9c2770886 0x15744ab46458c8e) (w 0x12a40bd84ab0342 0x15f424a4647828a 0x192435c86ed06fa 0x9f40d1818e92af))) (q (q (w 0x7c444f820f041a 0x110c3b1896f12ef 0x1aa431e86fd12ea 0xdf42b9836505d6) (w 0x166c3b687790ef6 0x187c3c1853f0806 0x24543b5463d8e72 0x163a4b7c23f049e)) (q (w 0xdcc2e7897583ee 0x145417f818f0b9f 0xad43bb84a70a26 0x18f24bcc77b055a) (w 0x1cac324834b068a 0x176c397864b0d76 0x1e0c2de859b12de 0xb8231ec4030c3e))))))) (q (q (q (q (q (q (w 0x25e431e82e302d6 0x176c39586490d3a 0x4bc16582a712de 0xb4c4ad84b50966) (w 0x1dc4201859b0ee6 0x22c40ae87690042 0x1e0430f87830b7a 0xb7a0b5c1610bc6)) (q (w 0x129a16fc69d0e0e 0x140431ec37d055a 0x3dc2f085790eee 0x192435c872b0bb6) (w 0x1df41a7896f05be 0x12d425982cb02d6 0x1e04201859b12b6 0x5743b480210ee2))) (q (q (w 0xe7c39440218bc6 0x5ae37186ca81ef 0xb7e45089090029 0x228a2f1c1f7031d) (w 0x1cec23a85db051e 0x194c32586d90e52 0x16a41cb86c30d8e 0x100c2cd85bd06c6)) (q (w 0x228609b864c851f 0x16da458c5bd0bad 0x2641c049098746 0x16ca4bcc5a3080a) (w 0x86010897b8966 0x1262457c8af08f5 0x11d24bec137099e 0x23ac23a497f91de)))) (q (q (q (w 0x260e1a7847a9303 0x140c253824f1031 0x26162eb85db0a02 0x11d20aac15508e9) (w 0x17340c7498791a6 0x262e28585d89313 0x1b8c351498d849e 0x263e1aa84788d47)) (q (w 0x1e324c8c2b506f9 0x23dc39749938122 0x176c2bc8380932b 0x193c39786bf132f) (w 0x193e33f86810c96 0x1906320863f0009 0xe02327c59b0c9d 0xa3233fc64b0d76))) (q (q (w 0xd8c2d48381119a 0xa3e21d828e851b 0xbfc1f7c37307dd 0x13e428a8513031e) (w 0x233615a88188d7f 0x159a4ccc6790e05 0x11ec2eb83430a02 0x192432586db0e5e)) (q (w 0x100c2cd86b90d76 0x5842f182189337 0xad4400499d825e 0x85435f499f82ba) (w 0x14540978161133a 0x267c25386bf89f2 0x12cc15382ad0452 0x174c31882d3096a))))) (q (q (q (q (w 0x3624cfc46f0bee 0x5416282f105e6 0x268625384a90056 0xa9c2db83a10d7e) (w 0x12d4259803d025e 0x174c318837905a6 0xb2235fc46f0bee 0x133c17049a38056)) (q (w 0x8fc48a88190fea 0x192c395869f0bb6 0x11ec36d86dd0c92 0x159c1bf83430126) (w 0x1a7e201859b1336 0x227c27f823b031d 0x5460a881f10b1e 0x7c410549a58336))) (q (q (w 0x93c1a8874a934f 0x1aec325872f0bb6 0x100c2cd8927070a 0x26a611487f4870b) (w 0x6744d383850126 0x163a1c2c10f03ce 0x63c4ce81f70476 0x20724d5c161025e)) (q (w 0x8a440249ad83e2 0x1a7c4d283851356 0x12cc09782cb0742 0x43c4ad84b5096e) (w 0x1fd21c2c16102ba 0x88c34fc22902ba 0x11ec4af82e2934b 0x12cc1c285b6935f)))) (q (q (q (w 0x17dc2e986310b7a 0xe1635f899f08de 0xa2a4d8c159031d 0x227c4bb858f0476) (w 0x12d4097816103e2 0x125426787f49367 0x1bbc4d9881902ba 0xdf432583610afa)) (q (w 0x15742eb899b0e5e 0x88c1c284f90a02 0x43c318899f0d7e 0x256c25b84b308de) (w 0x17dc4bd85d30042 0xe16201859b0b7a 0xa9c2db83a11341 0xd3c26a82e68abb))) (q (q (w 0x194632886828c97 0xb12341c14b134d 0x12a425580270632 0x1572323c1450c8e) (w 0x11ea2aec03d025e 0x11c4d746bf92be 0x8a44038749069e 0x7040dc8077021e)) (q (w 0x15742e6861f031e 0xbcc187831b0b1e 0xb1402d837503ea 0xac0a2814b002a) (w 0xa9c25384a9055a 0x11e01e812f0596 0x8a423d834f100d 0xc3e30f805b821e)))))) (q (q (q (q (q (w 0xc3c18dc2291019 0x175c39586490db6 0xdd40fa858f0b76 0x4bc153814d002a) (w 0x191c1498501007a 0x174c153804709f2 0xc3e11187f4808f 0x12cc1c280471349)) (q (w 0xde4010895b096a 0x11e4bd84030b36 0x822aec34f05c1 0x19cc0bf46478446) (w 0x8a40ae88068ce7 0x267e13686169337 0x20324d0c9950701 0x12524d7c22902ba))) (q (q (w 0x133c43c49b38aee 0x26de35582ea936b 0x96612f8259031d 0x16dc0d183a102a1) (w 0x1d7a0a8c12f0526 0x1dc02d861f06a2 0x1b6c087847b0686 0x16ec2ed872b0c92)) (q (w 0x54c2c780250052 0x100c2cd812f0412 0x6e40e08181047e 0x15e42ed405b82a2) (w 0x192435c872b06fa 0x12c172869d1373 0x21fc40682b5099e 0x242430b49bb8b36)))) (q (q (q (w 0x161c02d820e9213 0x6fc4dd89090b0a 0x100c165823f02a2 0x546386870a80b7) (w 0x11ec2a8870b8dbe 0x26ee30f899a9213 0x26ec1a786bf0c95 0x257c170464b8096)) (q (w 0xad435fc4c708f6 0x26f640089bb869e 0x187c087864b100e 0x4d4109464b8806) (w 0x26fe1be857d0932 0x1a7432486b90dda 0xad4267804b05ca 0x16c325887f101a))) (q (q (w 0x12dc25982cb02ba 0x100c2cd895b096a 0x43c1a786be8097 0x2064466861f103e) (w 0x191c1c2804b104a 0xb2c4bd8403008e 0xb82023c02112b6 0x224a025c2b5098e)) (q (w 0x225202dc6190c3e 0x16e02d889b0c4a 0xe16114815d1015 0x832323c8a90d39) (w 0x7c44d5864b8346 0x8a440282230fea 0x16dc1d08021096a 0x16ca1d0c15d0966))))) (q (q (q (q (w 0x18944cd46bf8c4a 0x1c3435046ed8b66 0x264e04989928d43 0x266e025895f08f1) (w 0xdfa4e0c05f01c9 0x1b6c15686490d72 0x2444de847b0956 0x43c114878b080a)) (q (w 0x269c18749bd869e 0x12d44de816112c2 0x8a409788050966 0xe8401082cb12b6) (w 0x1474254430f82ba 0x1bb625986ec8743 0x1bb22bdc57b0bfd 0xdf2187c021061e))) (q (q (w 0x18dc00246ed8802 0xc3c1c246378c72 0x832023c021008e 0xe160f8830f84b2) (w 0x227a31cc40508e9 0x13fc4c449bd84da 0x261615689849313 0x1cac1cb837d0ade)) (q (w 0x194c32486c30d72 0x166c23a86d90db6 0xdf2324c3630806 0x166c35c872b130a) (w 0x4bc0b083848ca7 0x14042bc863c870b 0x25142f085db10b6 0x18f639586b90b36)))) (q (q (q (w 0x19ba395c2290ff9 0x11c23783790966 0x10ec4c382b2808f 0x26162e38610928b) (w 0x26624c3c3630565 0x17fc0da852b04e2 0x26f445349c38bf6 0x10ec36187350566)) (q (w 0x57411487fa8e6b 0x27160108047137b 0xb7a4d2c9a50041 0xc6c097815912da) (w 0xa9c01e8619111e 0xc5c20c82fe85bf 0xf3c1b6838d0716 0x25c218dc2a705b6))) (q (q (w 0x824b8c12f03e2 0x1cdc39a49c78452 0x1cac21d84790db2 0x43c18d834f05a6) (w 0x256c1658805100e 0xb7c4e3815d007a 0x25ec31289c5134a 0x251440642df8042)) (q (w 0x8cc2c7861706c2 0x42c205818f046e 0xa4c106878b0346 0x4bc16581f1070a) (w 0x20144ad84b5096e 0x1ff416d833702c2 0x8425985b7079e 0x57440582a7007a)))))))) (q (q (q (q (q (q (q (w 0xb0c25542df85be 0x1cd61e785b68637 0x26f4010822905bd 0x1762023c021008e) (w 0x26962ce82df849e 0x19624dec433074d 0x234c23c46598e4a 0x60c30385d0938b)) (q (w 0x161427f89ab0432 0x10ec40645d18b0e 0x7e42c746078ffa 0x30c04449c786e2) (w 0x63c14086169393 0x1a7c01049cb9312 0x860108223008e 0x68c0c78233113d))) (q (q (w 0x7c40b08293041a 0x3d40438376808f 0x19dc0bf81911356 0x1abc29485c50dae) (w 0xbac3d586030bfe 0x100407e81090522 0x1cec239847907ee 0x1b1c39b871f0db2)) (q (w 0x10ec2d489870d86 0x186440f8825069e 0x203c40d88150c4a 0xb2c40988230f8a) (w 0xf742d9895b096a 0xcdc19082f705f2 0xa9c1eb82db0676 0xf401084b30b6e)))) (q (q (q (w 0x261c1a789c48d3f 0xbe4023869e9357 0x4bc2db83d705b6 0x84259803d054e) (w 0x1a7e110880a808f 0x12ac28e8025029d 0xb8c40082ad094e 0x1b0c39b869b0096)) (q (w 0x201c406834f130e 0x10411087fb0ffa 0x271630c862503f6 0x181c40389ab1019) (w 0x3f411087fb0ffa 0x189430c89c5015a 0x1a7e09785b30d3e 0x1ff24d5c2211019))) (q (q (w 0x8843c549c58442 0x1a7e165869e939b 0x1a7c4e7c3d70b6d 0x274602980748d3f) (w 0xa2a4e9c3770b1d 0x1a7a064c0c30192 0x256c010804702ba 0x16da023c4b3096a)) (q (w 0x12cc023869f87ba 0xc541ae40478042 0x273a18ac07b00e6 0x15a24eac0210966) (w 0x247c4bc49d78c4a 0x5524ecc363080a 0x167412789db8212 0x193e327820693bb))))) (q (q (q (q (w 0x4ac3e782b512f9 0x19c437c817f0a1a 0x150429586fd0e4e 0x664123827b064a) (w 0x17fc2fd84f1060a 0x1cec2eb85db08e6 0x1c7c39486d90dd6 0xe6436186c70e6e)) (q (w 0x110c2de859d0b52 0x1be613b85fe8ce3 0x167412b810102a9 0x278628185d693bf) (w 0x3cc061821513a5 0x3ce153811311fa 0x5742db83d71389 0x10ec4e2c0210966))) (q (q (w 0x14ac095899893a7 0x7fc19281b50b02 0x13c40cc8541048e 0x176c23985fb1146) (w 0x1b6439d87150bae 0x1cdc38f86e30e52 0xa3436186c70d96 0x16742d48363130e)) (q (w 0xb6a0ccc4030b7a 0x27120ffc33707ae 0x256c16589d30332 0x4340aa4247808e) (w 0x3cc3c9840b04ae 0xbdc19b833b0ba2 0x16dc3d883d705b6 0x12cc01e82a70d3e)))) (q (q (q (w 0x844ad846f096a 0x16f4023859d0ba6 0x1a7a079c247008e 0x212a146c0210966) (w 0x3cc21d828d139e 0x3ce01084b3048e 0x91e15382f905b5 0x19dc0bf898d0a55)) (q (w 0x1b5c13d82790dfa 0x1abc2fd88a30e4e 0xbac394873b0d52 0x101c1fc87370e3e) (w 0xe6433886c30d8e 0x213c2d485bd0b3a 0x110c0cc87cf104e 0x101c1a5847284f7))) (q (q (w 0x18fc38b86ab05d6 0x36400a8017000a 0x1b1c159836106d2 0x9dc2ff873b0e3e) (w 0x16a422185bd0ba6 0x2843e78827109e 0x9dc45140178146 0x5c37086e30e7a)) (q (w 0x16a40cc87fb04f6 0x11c25a82cb025e 0x256c12380f30886 0xc8417b869f02ba) (w 0xa9c01084b305b6 0x100c4ee4017807a 0x12cc34f80171096 0x11c2de802112b6)))))) (q (q (q (q (q (w 0x12cc4e780f30886 0x5744d540178042 0x3ce02080ac81b3 0x277423a856f11dd) (w 0x3620ccc43d0212 0xd8c0cc4017802e 0x11c201895b0596 0x66636d898281b3)) (q (w 0x93c084863d0e5a 0x12d425980d910c2 0x100c00b861f12b6 0x100c4c140d9808e) (w 0x17e02f89d0848f 0xcec42d8969058a 0xb6c02582ed0662 0x4443ca8753069e))) (q (q (w 0x1b6c12380fd021a 0x93c31e872d0d3a 0xa9c165885f10c2 0x100c1bc85d3007a) (w 0x67411a8268848f 0x38603c80e501c2 0x185a038c0710159 0x1ea211ac5cd04fe)) (q (w 0x38c06187b51142 0x1ec02b823504d2 0x18429184a700e2 0x17c00a82c501c2) (w 0x16740fd85d3025e 0x2732038c3790c3e 0x67c4e540e180ae 0x38403d80750372)))) (q (q (q (w 0x4bc03880e18f0a 0x67e08680fd0806 0x67c3a2828701f1 0xcdc198833b085a) (w 0xb6c17c82ed05ee 0x174c237803d054e 0x67e08880fd06f2 0x17c00a80c301e9)) (q (w 0x17e19b83310676 0x5c06c84b7033d 0x12cc25a895b0042 0xa9c02f40c3808e) (w 0x1d6407ac2db00bf 0x444061879d0f72 0xa9c09780fd021a 0x5c30f8021007a))) (q (q (w 0xd3c4ec40c381b2 0x46408e87b90f0a 0xd3c02b8806833f 0x35c110805d00ea) (w 0x276435d871f0cc6 0xd8c20189790132 0x17c3dc405d849e 0xa9c038405f8f3a)) (q (w 0xcdc17682f9007a 0x17c070833b0662 0xcec216819f00ba 0xbb417b83370662) (w 0xa9c09782db05f2 0x174c23784b7007a 0x364123840306f2 0x256c01080170c3e))))) (q (q (q (q (w 0x30c02384b3096a 0x17e0ec829880bb 0x185c253826d0eaa 0xdf428085bb055a) (w 0x1ccc35c85e10bb6 0x1b6c371872d0d1e 0xd3c4dd847b0dc2 0x12d425982cb0806)) (q (w 0x93c2ce895b096e 0x129c43c4071808e 0xdf428082ad056a 0x1cb439986b90bc2) (w 0x11ec37086db0dc6 0xcdc038875906a2 0x12cc01e82a705b6 0x100c2ce895b096a))) (q (q (w 0x30c02e8047049e 0x5c30f824706c6 0x12d44ad8021008e 0x33c47340178966) (w 0x1a7c4aa405d850e 0x273c00b80210966 0x194a00bc0210966 0x10cc39686170b76)) (q (w 0x44423d86490db6 0x1c61b1840306aa 0x1eac3c680f50e95 0x3f4084810d0222) (w 0x1d601e82a7025e 0xb6c19b833b01f1 0x30e08c803d054e 0x209406180710e95)))) (q (q (q (w 0x192421e87ab051e 0xb2c34f881300ea 0x10f43d58287102a 0x187c40f80750c92) (w 0x12d4165828f104a 0x204c023895b096e 0x205425980210d3e 0x9aa00bc01713aa)) (q (w 0x245411a80218346 0x11e25b83850526 0x68c0c782331339 0x24540b0812f0526) (w 0x275400b82db05f2 0x5e4bd803d054e 0x1c625583190951 0xe4203ac3df0b6d))) (q (q (w 0x15dc1fa8495055a 0x26bc03a87828187 0x33e00b84b310e6 0xad42f0899506f9) (w 0x16dc0ff804681af 0x8a41108775102e 0xf4153815d0ffe 0x5c43686190966)) (q (w 0x11e4bd80cf0c42 0x1be2067c36d0719 0x26542ed40d98896 0x95c04c8411117a) (w 0x70403740e18b3a 0x3d61e985b480df 0x153a0cfc4110701 0xf642da41c19202))))))) (q (q (q (q (q (q (w 0x138431585b283ff 0x6040c1828a846b 0x9a624684bc848f 0xba213dc06101c9) (w 0x250c377428d870e 0xcee24e85d905db 0xe0a1c2c3750751 0xe1e2cf82b511ca)) (q (w 0xe0a203c3530e95 0x26842ed442d8b3e 0x166c2de84b58822 0x174601e821a8a83) (w 0x12ea31ec3390a79 0x1c142a7463f891a 0x177e4ca85de8c93 0x1252329c71f0ddd))) (q (q (w 0xecc1c146639236 0x1762338c363119a 0xb2c26046778a06 0x140c19d46ab8a4a) (w 0x12cc10d433b856a 0x1c3437846b98752 0x1b0e26e85b68d77 0x1b1e31584e10b71)) (q (w 0x83c10682330041 0x1b2e2c3820c8043 0x58410b46e18be2 0x176c4a1871c8dc7) (w 0x1bbe2c885bd0b5a 0x16b2378c39f0e31 0x1bc41cd46f99196 0x1bc61da83630b5a)))) (q (q (q (w 0x228a386c0c50479 0xe0237cc5a50df2 0x245a38ac5ad1262 0x169c378471d8376) (w 0x175c46185508de3 0x1d4e2c5820a8e3f 0x123cac35305d1 0x58c10d46458c8a)) (q (w 0x22862d480d88f63 0x83a461c2330515 0x227c119826b0346 0x9ae08f85d303e2) (w 0x2492460c2771181 0x9ac48a48cb850a 0x23960a6820e84d7 0x85a135c26b0161))) (q (q (w 0xa1430888ef8386 0x6fc10d49178b8e 0xa6248dc1f1113e 0x246c0c749258d12) (w 0x221c498c26104b6 0x7c4106826b112e 0x227c48d88c284d7 0x192e325820e9187)) (q (w 0x9aa4a1c455074d 0x25562da826b8456 0x2c408d88c30419 0x192c465495b83e2) (w 0x7543ac497b913e 0x8dc2c741d583ae 0x9ac310895a846f 0x954460426b92aa))))) (q (q (q (q (w 0x1a4c34848c18822 0x1cfc4aac2990d23 0x263613b829892b7 0x26660b0826d042d) (w 0x227a4d0c3530aa1 0x25dc46149ab9196 0x25de0f8820d1236 0x26be0f8864b1356)) (q (w 0x176a4e2c3df110e 0x8ac4e249cb8b7a 0x245c4b6426b84d6 0x17dc461491783e2) (w 0x96414286e29187 0x1ddc32684110ec2 0x166c0f8877b09ba 0x4d414949c58ee2))) (q (q (w 0x245c3c089c5139b 0x8d43be88c30f06 0xf641d785b30ef6 0x8a4115877f0b6a) (w 0x13743bb48c384d6 0x274614186e2938b 0x274e0f8877b12da 0x271419dc59b0675)) (q (w 0x18524e2c4c30b7a 0xa1c22d82170962 0x27143c049d58f06 0x273411f85b313a6) (w 0x8d43be88c313aa 0x16cc2da83d90ee2 0x9ac115877f03e2 0xf660f8820d0452)))) (q (q (q (w 0xf64310877b12ed 0x8a4135822b0efe 0xf6607f829884d7 0x83a461c4b30755) (w 0x274e09889c5825a 0x1654378426b84d6 0x275620f838a8de3 0x67a37cc5910df1)) (q (w 0x13020cfc5a30132 0x9c1c649dd8a4a 0x9ac110882093c7 0xf7c2da49e58456) (w 0x256c06c49e793ca 0x3662d482770b7a 0x208c41281d504aa 0x18ac11087ab0f1a))) (q (q (w 0x4844f386210c4e 0x9ac07e811b023e 0x16f419d41d593ca 0x19b6349866c92b7) (w 0x7544f3c3df0161 0x251c49a41d593ca 0x27a61ef83ab074e 0x3d44f4847d0161)) (q (w 0x27941ef826b102a 0x1daa0eac22103aa 0x9ac0ea847d8452 0x169c48841d58442) (w 0x24460f888e684d7 0x26240c782810c25 0x27a615a887c93cb 0xa601481a502a5)))))) (q (q (q (q (q (w 0x1ba035c34100d5 0x4b401440398072 0x1be15382da8053 0xb1216dc2a906ed) (w 0xa9416342c5854a 0xb2615282c8858f 0x14821bbc4fb0a79 0x13e4291452189f2)) (q (w 0x54e09681528a47 0x268a0a7c12d029d 0xf44067453d854a 0x1c76096871c9347) (w 0x143a31ec4fb0c79 0x13c4286450f89e2 0xaf614e82bc8a1b 0x14aa168c29f05a1))) (q (q (w 0x13d4245452b89e6 0x261e1d889868917 0x25f24f5c5a50bfd 0x1694377497d8b42) (w 0x27661d889d88ddf 0x19324adc4c712b5 0x111c195464d8b32 0x26ee1df89ba8657)) (q (w 0x277a147c3b1051d 0x131c19d49df8816 0x190e32180048677 0x5fa002c63b0009) (w 0x1a9c175417f8cea 0x19d635482ea8c77 0xbaa353c6ad05d5 0x1ac417546a98d5e)))) (q (q (q (w 0xc36359830c85d7 0xfa2197c6b5065d 0x1ba424543e98d9e 0x122e373848a8d5b) (w 0x199a2c0c7130b01 0x1cdc19746678e6e 0xfa639b83e8865f 0x1602186c72d0619)) (q (w 0x1a4c33245818e5a 0x18ee392863a8ccb 0x19d2002c7270009 0x1c5c34a46758e4e) (w 0x1a5638b86988d27 0x5fa34cc7010de9 0x1c04353417f8e02 0x197e36b865e8d4f))) (q (q (w 0x1aa2321c6d70c85 0x1a1433046a98dae 0x19ee342867a8cc3 0x5217ac2f50029) (w 0xa9400a42a98552 0x1a163e48014854b 0x52357c8390029 0xa9c00a429b8536)) (q (w 0xaae1558014854f 0x52177c2ef0029 0x1fe400a42fb85f6 0x1ace41a80148d63) (w 0x5235ac8290029 0x212400a46cf908a 0x1b9e41e80148daf 0x52374c82d0029))))) (q (q (q (q (w 0x20c400a46f58ede 0x1c4e40880148e03 0x5238bc74f0029 0x4c17f40158f22) (w 0x1c963e682fe8027 0xbfa005c00b05fd 0x1f8c392400f801e 0x1a16092868485ff)) (q (w 0xa6a357c7e10d5d 0x4cc155429b8f96 0x1ab609586ac8557 0x1ac2245c12b0915) (w 0x1f7435946b18f86 0x1ad63e886b48d67 0x1b5a367c7ef0d9d 0x1f9c37346d78fe6))) (q (q (w 0x1ba63ea86e88dcf 0x1c0237ac7670de9 0x1f1c38947018fb2 0x1c5e3a387168e27) (w 0x87200ac7890029 0x16a41954725933a 0x1c9e08489728657 0x83c325802502a5)) (q (w 0x3c00988408e5b 0x19da39bc8870016 0x6a42f846778b32 0x16143a7c5210e8f) (w 0x6ec0f6476f8632 0x5140fa820e83db 0x1f2646582188f23 0x1f360ec85031341)))) (q (q (q (w 0xe641b582cf0c81 0xad443f436b8736 0x7c40a1820e8733 0x93c12a878c8fc7) (w 0x24d40ad82a88ff3 0x1d3e3a785ec9023 0xa92414c3570905 0x20b61c8838b06e2)) (q (w 0x20c62c985971031 0x1c7241ac4cb1031 0x5e40bb821704fe 0x57429684e3116a) (w 0x14b427188b484ff 0x178406186769073 0x140c38388a9115a 0x12ea061c5990f9a))) (q (q (w 0x1234296883d82ba 0x140444e484589d2 0x22761e589829093 0xa40724973821e) (w 0x15dc2eb40298426 0x166445488ad092e 0xd9c1b286d09307 0xdfe048837e86cf)) (q (w 0x249a368c34f05d1 0x1262048c4050122 0x167c4df499d826a 0x26fe0d385209343) (w 0x268647488a91341 0x184a4f6c3cf0b69 0x7cc10649ef8b8e 0x27ce020807c93e3))))))))) (q (q (q (q (q (q (q (q (w 0xbaa499c4371265 0x17ca1a4c349069a 0x23fc2a8434d8b0e 0x7cc38648ff88f6) (w 0x117c1b983f28e1b 0x235423a43f38b92 0x10de1fb84371266 0xe0246ac3f706f9)) (q (w 0x1b6447488bf114e 0x1cda4fac4750db6 0x172c2f849f788ba 0x27ee01582c693f3) (w 0x241218ec31d0be1 0x11cc29385c50802 0x27f649986030bfe 0x223c005800f0dad))) (q (q (w 0x9e613c85fe93ff 0x49c09584970fb5 0x210c28184949403 0x280e14e82a31066) (w 0x2816150829d06f9 0x13c431d86f70a1d 0x27ba503c1950def 0x5844b64a09850e)) (q (w 0x1c82505c12f111e 0x3040754a0d8d76 0x281e1858a06941f 0x284627b84f30bf5) (w 0x17b2509c30b0929 0x176250ac5c70a02 0xac15249b39366 0x4c00786b2942f)))) (q (q (q (w 0x1a8c3914a198016 0x28761b6838e9437 0xeaa50bc12d142d 0x4d424e4a1f8866) (w 0xc0418289569443 0x287e1658a1e8603 0x288e27884f50929 0x28961c683170861)) (q (w 0x23ea513c53312c5 0x24ea514c2610a32 0x12ea0e5c1cb039e 0x28a20e7c53102c2) (w 0x3c3744a2b8c36 0x28b642f80130016 0x257e23c895f05d1 0x9c42e2852b0c01))) (q (q (w 0x28be33a89050dfa 0x1802518c36506f9 0x17ca300c6030ade 0xbb424a46038b96) (w 0xe3418b82c69467 0x7144f24a358716 0x279651489ef12c6 0x17ba514c531097d)) (q (w 0x28de0c7896d0a32 0x28e622185bd02a9 0x14b430785830975 0x12e251dc4e10c3e) (w 0x14b400b860f0b06 0x28ee30f84e11476 0x27fa1b2c36511a9 0xe2a46ac88f0026))))) (q (q (q (q (w 0x23ea4ffc36d079e 0x13544da4a3d8c32 0x14041fa8956936b 0x28fe2e38a3d0be2) (w 0x11d2198c33106b9 0x4b41054a418806 0x8fc4dc4a438262 0x140c4ab49a19342)) (q (w 0x28fa522c59f0806 0x1c2c23b4a3f8b3e 0x18142c74a478aa2 0x18161c283a50556) (w 0x11d4524c8eb0701 0xc7618e8a3c9497 0x17ea1bac3750551 0xa043084a4d8b7a))) (q (q (w 0x79c0f08989031e 0x186448b891483c3 0x7860f0856883cf 0x209a2b4c4030c99) (w 0xc641634611940a 0x1bcc494837c8c9b 0xa7c14e82e0949f 0x26862cc89a094a3)) (q (w 0x85a529c44108f1 0x14042f04a5582ae 0x15bc49785ac94af 0x296623a81550dba) (w 0x1c8a52dc3d70b69 0x8b43b44a5d91e6 0x4341e0863894bf 0x298631385b48c73)))) (q (q (q (w 0x1c52531c6210b69 0x17b238ac3b506c6 0x299e2888a658c52 0x18743e481a711f5) (w 0x2452534c9a703e2 0x29ae3e188051262 0x29b63e1880512ed 0x29a2537c1f10435)) (q (w 0x2014536861d122e 0xf7c5304a698f86 0x29c6112880894db 0x29a653487f514da) (w 0x3d440688c10ff9 0x202c1ef859b14c6 0x1e2c08d87a914d2 0x1ccc4a640f5823e))) (q (q (w 0x23a438d89290b5a 0x2536010889e9183 0x8943fa8a7383e2 0x3d453bc80914eb) (w 0x29d207aca69023e 0x202253aca69023e 0x3d43fd8a7503fe 0x29d6361880081eb)) (q (w 0xa6434488ad0cee 0x201c2de827703b2 0x29e6310862b101a 0x29da53dc02b02a5) (w 0x95407a848114f2 0x4843d4878b0e92 0x202c07e811b023e 0x246c12c40f594d2)))))) (q (q (q (q (q (w 0x7c43e18805041a 0x8943fa8a730fea 0x2022534ca690903 0x3d607a8a6913ce) (w 0x298a534c3c50b59 0x27743004a7787be 0xc5c36182c693bb 0x2ca53cc38d0716)) (q (w 0x1ac453ec21b006a 0x29e653c858d06e2 0x10cc53fc36d074d 0x2cc2c689e29503) (w 0x181c21e87a911ce 0x3d43ff8a810ffa 0x9c0594a8194f2 0x29e4542c38d1507))) (q (q (w 0x202c214878a950f 0x291c47a8503049a 0x201c1dc835103b2 0x14c13684e10e92) (w 0xfd42c680b30432 0x1a7c2618a830722 0x11d4469839a948f 0x1ffc07e8a4691a7)) (q (w 0x29e405880f514ea 0x2a12523ca871502 0x29e452387fd06da 0x1dc2b08330948f) (w 0xa2c17880650376 0x3bc23582470246 0xec0fb821d0c16 0xe9c2e882d5007a)))) (q (q (q (w 0x1ff201dc36d0752 0xf6219843d074e 0x1962d68a5d08f1 0x16b2091ca4714e1) (w 0xd3c03242d589a2 0x10144fa406589a2 0x2c2198c78b0132 0xad453a4561823a)) (q (w 0x16d2538c383148f 0x202c4038a758c4a 0x11d423c8403069e 0x93c4cb4a79877e) (w 0x29c24cbc5a30806 0x18644068277114e 0x168c4cb880b0b6a 0x1b6c45688e9077e))) (q (q (w 0x42453c86d9117e 0x7644c6880c932f 0x29d42da88070c32 0x100c52389b894e3) (w 0x4743a48a711016 0x26410180b10f16 0x1b9436d8691132e 0x1fec2d183bf14f2)) (q (w 0x42411288090246 0xea24cbc0f50ffe 0x11c49a4a47926a 0xf422187fd0756) (w 0x1ffc4cb8433087a 0x11e112880901ea 0x864077c0ef0161 0x5c1d583a90b1a))))) (q (q (q (q (w 0x87407783a6932f 0xcc2077c997126a 0xcc62d180fd0226 0x1e2c3a4835113b1) (w 0x2c407e81130232 0x11c3d480ef0ffa 0x3d43ff82251012 0x1542023c1230ff6)) (q (w 0x7c439640ef86aa 0x48e02387f50166 0x265e0ec83551211 0x8fc2018a391019) (w 0x192c106880b1356 0xf042ca81f11246 0x44c3d486c31012 0x1f0c40281110162))) (q (q (w 0x48c3fd80f50ffe 0x1d22091c0470fea 0x2c2091c1230ac2 0x46405a45618232) (w 0x1c2c23d4a39809a 0x25c4539470b8a9e 0x7c4402821b1236 0x48e09180470fea)) (q (w 0x84c254823f14ad 0x295e472814d0b16 0x1fd43e188051261 0x129453d4a71808e) (w 0x16342f7838d034e 0x29c410682130b0e 0x29c602387f50246 0x11c53cc9150fe9)))) (q (q (q (w 0x83c53e8a1694f7 0xe2c1c8858d06e2 0x29c453d85eb1503 0x29c602387f50246) (w 0x128e01584a302a5 0x128c1c880dd1299 0x83c106869f0162 0x18ba06ec1f10c96)) (q (w 0x7c432580dd1356 0x48c07a87c3100a 0x37653880470fea 0x192c2c7849f02a5) (w 0x824254449f841e 0x12342f0849f0a02 0x16ec40088ad14ae 0x55426184cb0db6))) (q (q (w 0xf242c88a5908ea 0x1ea4084803d047e 0x20241b689a311ba 0x29c440580dd0b6a) (w 0x1ffc02387f50246 0x24443d4403d81ea 0x1ffc24fc43d0413 0x237602387f501ea)) (q (w 0x253602389110fe9 0x14b424682cb0971 0x201c400839f072e 0x130c26586d90af2) (w 0x296423a815500ca 0x23744a687a90212 0x164401e87fd0b4e 0x20241e48a711016))))))) (q (q (q (q (q (q (w 0x3d43ff80dd0b6a 0x110c4ed403d847e 0x3f405848dd8b7a 0x15843a4835108f6) (w 0x1ccc47988dd0f52 0xf440685bd0bb6 0x29c44058591047e 0x3742da88090792)) (q (w 0x2a0201ec0f50ffe 0x11c3fa812307ea 0x11c01e8a7a808f 0x11e45785e0807b) (w 0x54a06ec06b0c2d 0x181a091c20f0c96 0x17ca24fc7fd093e 0x171448245618a3a))) (q (q (w 0x18042ff83290a52 0x22be1cf88bf072e 0x12a206ec58701b9 0xba246ec5150296) (w 0x201c15a834f01e6 0x257426e84e11002 0x130c2d485ff0e76 0x16ec2e385b3101a)) (q (w 0x167c15a895681e7 0x16cc26184dd1002 0xa0c0c7494d8db6 0x42440387a90a32) (w 0x20142398475069e 0xebc07a87ff0f86 0x14041fa894d007a 0x1fec07985ef0be2)))) (q (q (q (w 0x1ffc1eb83dd0ffa 0x9b401e83af01ea 0x276e1128a7881e7 0x3ce0798a579012) (w 0x8e4112820d0fe9 0x42413e87a88473 0xebc07a87ff08ea 0x14041fa894d007a)) (q (w 0xf743fd85ef0be2 0x3cc11d82391012 0x16ca079c03d075e 0xd3c403823989c2) (w 0x14041fa894d08e6 0x8624a6c5ef0be2 0xf743fd894d0b0e 0xf41d780f50ffe))) (q (q (w 0xa2a079ca5701e6 0x172c2e3880d0662 0x1fd40df826d129a 0xcc610682190436) (w 0x1fec19885871299 0x3cc4ed880907ba 0xf41d780f50ffe 0xad44ab870681e7)) (q (w 0xd3c40085490b3e 0x154c0c788070a3a 0xa241fa84c30a4a 0x16cc30785010502) (w 0x28f430987a90be2 0x181c3fd843d0b8e 0x20141eb83dd0ffa 0x295c21983af0f86))))) (q (q (q (q (w 0xf407a87ff01e6 0xcc608689d881e7 0x23cc3d4810908f1 0x18041a0873d11fa) (w 0x162425c852506ee 0x9b440680c90112 0x2b402987488193 0x12622c4c0fd0222)) (q (w 0x131c47ec383040a 0x12e42468801056a 0x17fc30085770a4a 0x1b6447488a9117e) (w 0x1ac42c484790db6 0x168c198878b0192 0x5c0b1820d0fea 0x86410d826d037e))) (q (q (w 0x1fec1b18607075e 0x1ff440685a907ba 0x201c1a7803d07ae 0x3e2064c0f50ffe) (w 0x9dc1a087a90226 0x8540e1860106ee 0xb2c25c84bd0a4a 0x20341cf88bf130e)) (q (w 0x1fd4198878b0b16 0x1626403834f03e2 0x5e25c80170975 0x17cc280854d0a4a) (w 0x11e4239829707ea 0x162c2c486d90e0a 0x16bc1d780c90b0e 0x18641ee87fb0c0e)))) (q (q (q (w 0xd3c01e83d70ffa 0x3cc52b8625100e 0x1c92064c0f50ffe 0x11b40c082978506) (w 0x11b600b833d06ee 0x167c47488a911f9 0x10407e80ac8a9b 0x1a7436d82e908f2)) (q (w 0x131c10687f50a9a 0x12242468801056a 0xd3c064846d0b16 0x1fec303880706c6) (w 0x18642d786250ffa 0x3cc52b83d707ba 0xebc07a87ff100a 0x10f423c40c9807a))) (q (q (w 0x131c2a640f38212 0x1b6c2468801056a 0x25844e887a901e6 0x1f0c40283310f16) (w 0xd3c01e80c9075e 0x12242c580f50ffe 0x12262cf899088db 0x23a4244848d1001)) (q (w 0x1014086847b0db6 0x11b43fa82630f16 0xd3c064803d075e 0x184a236c0f50ffe) (w 0x171c30c87a90512 0xe4c2198607087a 0x203416589868b13 0x5c29c81c3097a)))))) (q (q (q (q (q (w 0x25b436c839f09ba 0x25e408687f508f6 0x23f63e18805080a 0x1c9426e81c5002d) (w 0x99407a87ff100a 0x201447e878b12c2 0xf8406483af0f86 0xd3c1c9803d06f2)) (q (w 0x11b623680f50ffe 0xa0c40687270f51 0x15c42bb8725050a 0x258413287f50a9a) (w 0x1224202878b04c6 0x11b440082b5098e 0xebc3e1880511d2 0x1ffc1a7803d0192))) (q (q (w 0x99414b446d81ea 0x11cc202878b12c2 0x1ea406487c3100a 0xd3c23686db01e6) (w 0x3d43ff803d075e 0x1fd4198878a852f 0xa5c2c4896d12c2 0x1ffc3e18805069e)) (q (w 0x3d41bc83e10192 0x8e214bc393007a 0xa5c403846d8c4a 0xf407a837907c2) (w 0x1c642d642978726 0x24c43fa454d8996 0xf742c4c809044a 0x201414b88fd8ff6)))) (q (q (q (w 0xa5e064803d0f86 0x201414b836311f9 0xa5e064803d0f86 0xa5c3fe83d70b11) (w 0xf43e188050192 0x227c18780208193 0xe7c1cd40219236 0x3242408808852f)) (q (w 0x120627385b2861f 0x14c05645898c3e 0x185c03586b111fb 0x161c0fc80f902c6) (w 0xa1c4738113043a 0x10f43d483310f16 0x181c51d8807069e 0x1ff41ee87fb0866))) (q (q (w 0x1ffc187803d07ae 0x1234253406b81ea 0x2004280860789ba 0x26e424485e1055a) (w 0x24c62cd88e9115a 0xf5c035849f0fe9 0xf407a87ff061e 0x127e11f891480d7)) (q (w 0x20344a6c5a91145 0x201c27085b30c3e 0x11cc23a834f0522 0x127c49886db0e72) (w 0x1fec2018363075e 0xf41eb87fd07ba 0x1ffc064880b061e 0x78224fc06b01ea))))) (q (q (q (q (w 0x2534406852d0c3e 0x1d2440387a909c2 0xd441a781090522 0x1ce423984750686) (w 0x1fd412789310db6 0xd8c201806b093e 0xf5c1ee87fd0ff6 0xebc064880b061e)) (q (w 0x201407a87ff007a 0xf0c520403d8f86 0x3260e288ee80d7 0x8207ac36d0751) (w 0x7c43e188050ba6 0xf43b482230fea 0x88c53587f48043 0x84405803d0ed2))) (q (q (w 0xf631284808043 0x1c9c36c8579052d 0xdfa0f0c5a908f2 0x25ac23a4297856a) (w 0x13742468016861f 0x120626e85b286ff 0x149c166832b065d 0x1522195c8bf073e)) (q (w 0x3244c4432f9202 0x127e46586150c26 0x1a0a3a4c6630705 0xf1c14b468384be) (w 0xf1e1e986c2852f 0x13145018a0d0b59 0x13942db47699066 0x28123fec3d70f53)))) (q (q (q (w 0x285a477c4030b36 0xe3c109820d03ea 0x2406292837e83eb 0x1cf402586011066) (w 0x43423a49318d42 0x25ae1d8843b080a 0xa7414f84d10ab9 0x133626684989323)) (q (w 0x203a4ecc1450425 0x286c17249db844a 0x4c005829a941b 0xa7409b84cc9437) (w 0x261a09bc5970546 0xdf441586b7073e 0xa8414f83af07ae 0xa744b344cd853a))) (q (q (w 0x8c05749678546 0x1514300402381ca 0xe9c19b83a8815f 0x29061e783a69477) (w 0x46452bc0570159 0x29c630c89ee94d7 0x29e61c583170719 0x11d2512ca250715)) (q (w 0x16645014a7b8212 0x210c3618a819066 0x2a1e26e85b0950b 0x1572544c6210b65) (w 0x157614e829f077e 0x2522545c2c50955 0x1fdc45481d7069e 0xa7426184e5092a)))))))) (q (q (q (q (q (q (q (w 0x25262cc85030546 0x20cc2ae864712f9 0x139426e883b0fee 0xa8c14e84c309c2) (w 0xb843238a0292fb 0xa7414f8833098e 0x280e27585b28c8f 0x244a546c4c30b65)) (q (w 0x16b2547c36d07a2 0x264426886a30e46 0x20dc0078a1a9523 0x2a4e24684aa9437) (w 0xa7414f8a0d0b59 0x113c2298a1a941b 0x262e129898a952b 0x153a54bc5bd0e21))) (q (q (w 0x16e254cc1d906a6 0x210a54dc62b09da 0x16844b34a819502 0x259e0eb854e8b43) (w 0x24c254ec24f0bc1 0x209c364816b069e 0xa7c1d783dd072e 0x2942498c43b0542)) (q (w 0x1ccc54e4a9f9156 0x235e46b86008e67 0x29fa4f2c61b13c9 0x15414d4a7f87a2) (w 0x24fc1be4a9d80a2 0x2a8e1e8890a9543 0xe9a552c4cb0b59 0x89c4074aa786e6)))) (q (q (q (w 0x23bc4214aa98fee 0x20ec38d851111d2 0x7dc38e4aab8b5a 0x5dc0bc821b043a) (w 0x20dc26b87f702ba 0x203c3c88a9c955b 0x2abe11582250fee 0x2a74558c1f90435)) (q (w 0x135c3fb8a9d82ba 0x2ad60ae821a9567 0x10f43d64ab783f2 0x2ae608f8113105e) (w 0x10f442389110f59 0x5141074abb8876 0x7c411587f7157b 0x5da55fc225101e))) (q (q (w 0x16dc41f4ac182ba 0xec05a4abf957e 0x29a62ca8a688077 0x2b0e26f822b0fed) (w 0x2afe361883f157e 0x12ac30481a70e49 0x1234303837f0b66 0x20ac2d4884709ba)) (q (w 0x20dc1ef83d7105e 0x232c3924ac5957e 0x2aa2563c8370f96 0x2b1c25581410296) (w 0x16944238aa9891a 0x20fc5618ac5107e 0x2b0c5544ac5958a 0x2b1c0d384aa9553))))) (q (q (q (q (w 0x2aa441f84dd0c0e 0x9b44984aa9891a 0x69c2aa87251076 0x20bc41585b3002e) (w 0xf5c26e86070956 0x2b1455f883707be 0x24c65548847091a 0x20ec0ae84d30fed)) (q (w 0x15ac28884bb0b5a 0x18042ff88430a4a 0x5ac38c873d129a 0xa7c159843b073e) (w 0x2aaa269c48d0542 0x16545578a91155a 0x134c41583d1104e 0x211c5628abf075e))) (q (q (w 0x134e498883f1552 0x112c3d6811b0159 0x165450686f90082 0x2ab65598aac9557) (w 0x2b43d681190e99 0xe5c528844b06a6 0x1c8c020839f0d46 0x20ec2d68a0d0e32)) (q (w 0x2ab455588430a22 0xf6c41588270b2a 0x9b4269882f07aa 0xa8441b829f0e4a) (w 0x211c5628abf075e 0x69c498883f1552 0x134e24684a70956 0x1243a681210159)))) (q (q (q (w 0x16545488a0d105e 0xacc45589909557 0xf6c1e8882f1056 0x22ae1d782a1053e) (w 0x165455580411419 0x20ec3fb88ab104e 0x134c26184db09be 0x2aa44238931107e)) (q (w 0x134e5628abf075e 0x24c60bb814513b5 0x2836423828f1085 0x2aa641d8589007a) (w 0xfd428088c7108d 0xe7c24484950566 0x1a6c32388e91152 0x131c2ae834f0d3a))) (q (q (w 0xa8c14e82a1053e 0x191e1d888330b3e 0x210a463c6190b69 0x2aae41988c71292) (w 0xee41a78a9f072d 0x2aac42385a90876 0x209c1ee869f0986 0x134c150829f0c8e)) (q (w 0x2aae0ae87f6953f 0x203c3d6813711c2 0xe5c4238abb087a 0x1c64454839f0566) (w 0xeec26285ad0e36 0x2a7c41f85a70b26 0x134c41982a1053e 0x1eb4296805c826f)))))) (q (q (q (q (q (w 0x10cc21d843d108e 0xe5c1cf854c80bb 0x20ec150829f00ba 0x1761dd85930b4e) (w 0x28322a6c3dd0b69 0xa7c53a85b90c3e 0x2836270869f104e 0x1334423861f0b65)) (q (w 0x283435f88430806 0x138434f88270b3e 0x4dc41d805d107e 0x1e3a02ec4d31066) (w 0x210c28085f312c2 0x23bc24a83f5080a 0x1f2c47488a90c22 0x209c151829d106e))) (q (q (w 0x13361158aaa826f 0x133410d81f113b5 0x16dc25983a8899b 0x874308c2190b1a) (w 0x4dc34e4a0d87ae 0x1ae441d85850aba 0x6fc2db84c309c2 0x28342cf83d7042a)) (q (w 0x20cc266883f104e 0x4de02e882b09a6 0x7c42db897d101d 0xf5c41381370436) (w 0x17441584cd107e 0x20fc1eb80ce826f 0x17602e882b099a 0x17441383bf026d)))) (q (q (q (w 0x93c4bb880e80bb 0x2a0435d87310cee 0x130c423883b0b7a 0x16d42db8a630c56) (w 0x134c41988370f96 0x20bc536884307be 0x46c05840cf80ba 0x33c112883e826f)) (q (w 0x6fe0f88ab4819f 0x7543fb80cf101e 0x16202ec05d105e 0x2cc0588121153a) (w 0x291a02cc05d1506 0xd601d8035006e 0x27fc53c83eb1435 0xdb41d383a9066e))) (q (q (w 0xee41df882b104e 0x133441f83af105e 0xe9c53c8a948077 0x33e01d83af06da) (w 0x134e54186c30591 0x1741d784cd107e 0x1fda067c0cf0b0b 0x58c416497d8442)) (q (w 0x7bc2eb821b07ea 0x1bac35d87110e62 0x20cc54085990a06 0x130c15182a10f96) (w 0x7fc315883b0d3e 0x16f4067882b0b52 0x210c2c28a63108e 0x20fc541803b14da))))) (q (q (q (q (w 0x1b0c02e83af099a 0xee1d784cd107e 0xfb406d80591449 0xdc4058838b0112) (w 0x174161829b03f2 0x33e115883e80b3 0x1fdc34e88a9150a 0x2cc020805105ca)) (q (w 0x16401d829d053e 0x22ac41f40598ba6 0x20fa02cc05907ba 0x36e26184d10d3e) (w 0x29fc3c78ab91055 0x11e423d84330816 0x1a8436f80b101fa 0x29dc417834f14a2))) (q (q (w 0x164423803b07ba 0x2abc059405981b6 0x133602c883f01b7 0x20bc41585a71521) (w 0x164426683db07a2 0x16601d8059107e 0x20fc41585a70ed1 0x133601d83dd07a2)) (q (w 0x1a8c4a18991105d 0x20ac42386f306da 0x13142d385a51502 0x1334419803b0ed2) (w 0x298c4a4882e898b 0x27fc41585a9108e 0x16642b785d707ea 0x29e22c2c69f0a06)))) (q (q (q (w 0x58c163829b06e2 0x10f41cb476980ba 0x20aa416c2a1053e 0x20b430588ab874e) (w 0x298c143882f0f5a 0x7bc38885bd108e 0x1da449a821d0436 0x1aec1cf87310b0a)) (q (w 0x15342618a810dd6 0x2a0c262883f0d3e 0x17415182a1099a 0x20cc2cc85d30076) (w 0x13b434f405980b2 0x23c42c5821a898b 0x20fc26287f6899b 0x16441d82250442))) (q (q (w 0x1644d7880e80b3 0x2ab202cc8370f96 0x2aec4ed44c58986 0xec150829f072e) (w 0x7c455e45858b4e 0x203c41987f7105b 0x16b411285930456 0x169c2c2839f0e32)) (q (w 0xf6c1e8882f1056 0x164c4ce45858076 0x203c41981f1041e 0xa8c14e822501b6) (w 0x16942d6429d8b0a 0x26ac2c9871b108e 0x20cc45481f10c96 0x89406d829d101e))))))) (q (q (q (q (w 0xec41b87cb0b0a 0xa6c0ad897c81b7 0x203c02e8a8303f2 0x22aa14ec3dd03e2) (w 0xd5447a84330876 0x91c51c874d03b2 0x43414e821d04da 0x203c14d878f049a)) (q (w 0x16340f881f91226 0x20bc02e8a830076 0x20ec463884714da 0x16442183dd14ea) (w 0xf743618768853b 0x20fc1ee805d1506 0x2bc079458581b6 0x1a4436c873d0532))) (q (q (w 0xacc366839f02d6 0x1eb422180351056 0x63c126810d0506 0xa743c7880f0536) (w 0x9b40f881f703f2 0x24d410e821b1226 0x20bc423883b0b0a 0x231c2a68a751506)) (q (w 0x20fc1ee869f14da 0x20dc3e5829f01b6 0x210c01d805d0542 0x131441f403580b2) (w 0xd601a84c30d3e 0x17202cc4e50d3d 0x20ea057c03509a6 0x23bc2ae884308da)))) (q (q (w 0x2bc1ef80db905e 0x209c01d86a31252 0x9fc3fb429d806a 0xa4c41d880f0b42) (w 0xb2429e8647004e 0x209c02e88371066 0x186424044c5806a 0x23a447788430b0b)) (w 0x162441d855d0d3a 0xa7c1598847098a 0xd4413803b0542 0x262c29d0de6))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14499438098204019703812),(5,1053962173398220933),(7,1053962173398220935),(9,1053962173398220947),(10,702641815212294172),(11,1121527164670066785),(16,1376296),(17,66498889919009148548358277),(20,68916889132202542184530077),(26,14295441475),(28,113260906135695),(29,10268385347),(30,139104932995301),(35,2535588435190149223542019976560672),(37,99136086627472197265522758),(44,136903493230745),(45,1157562001888608368),(46,13154590787),(47,11806425148020893155345),(50,299617157098894243277373636640),(53,106390084249006641368006681),(55,117661570228358),(56,1044961022799618212),(58,136904768757913),(66,2535603292888878138225496202870864),(72,2352999700990719471290939779293209),(82,14462382474972792766470),(87,136903694426179),(97,534854476883373740126638669841),(100,16040476847),(103,16643547177),(107,2535588435190296797494609988698172),(108,38388006850629059836379167),(109,841898367818754398728128995395),(110,77077212210583682084364422),(112,4612235505416387600413),(119,111225344855152483302244369),(121,12986944725439730024479),(122,118761685950662),(123,3121495),(125,15827743316089602965536),(145,1026920232789540996),(155,123709554942105),(164,99517413433477),(167,810742502202318980),(168,3481969),(169,1026915284316102788),(170,2535603292888472296343975930331168),(181,3514711),(182,107598936367221066481573924),(191,14794766160564486242338),(204,15348200029416728494112),(207,102763306749625409194074141),(223,1482921),(224,14130714927699528908848),(229,14905446625006944854050),(231,132506722255023),(234,1843241),(240,2576106208444387287372540024184854),(243,9408979025202498674850),(246,1080968925809049744),(250,8117526774614171492486),(255,140754200305877),(260,1148517422056407070),(282,16712081633),(283,1017928977191755954),(284,17181909233),(291,139650795937950),(300,8633927506343123763357),(308,127558718374054),(309,139654620700759),(316,115457101795695840444506143),(317,8117414164280642871441),(319,1148550411835482248),(326,12581147881015041622024),(327,4686035998007800537158),(329,1482916),(331,12544240884268098887705),(333,80273342496835),(334,1932181139608109123),(338,887298196832829572),(339,896305396087570564),(340,950348591616016516),(341,124804368744580),(345,103367843486943064869191750),(350,11953940565911115702276),(354,116561924366468),(355,125358017388676),(356,125358554259588),(360,1468220762757849094),(362,13872496543863466238040),(365,981902380739747986),(367,14020088513050675347509),(373,15053020595190753755202),(374,3121509),(375,923326993851793540),(378,932334193106534532),(381,986377388634980484),(383,119860593524899),(384,8458052038247658741672578189500493),(390,126034501605920164077404172),(391,2576168112700238546999185020272672),(394,594278926303732231058777817224),(397,8560320698775009263749),(398,77380661434362020442513596),(405,1022576860013884418950655770703),(407,14130714927699797540944),(408,3579060210201847570461),(413,37783433377473435774976036),(420,123314603042287727034376258),(422,1139540462862303411),(434,102762974748767778006278212),(435,2150145892881844370974053398265860),(437,65969876167093161339265910414778744836),(442,968389929234120836),(443,1144046262788145326),(447,136905171443809),(450,118761685827731),(451,881516070503235678486193799188),(460,1144039658134085701),(463,3383639),(464,9335097462319832473764),(483,136904567431383),(492,11806195463339580317725),(500,124826092304153396034289690),(503,1017933926738911410),(505,1139531116677685405),(515,810727105347854388),(534,102762421305909871135719444),(539,314472436869243447634991497248),(563,277332120402534598015944507438),(566,16980582641),(574,98966247473193),(576,17181909221),(580,12544240884268300673106),(581,222108060508226),(591,77380661348778229594685602),(593,1049447026616762533),(602,2535603292888140214412753074626580),(610,103372344744707425896685635),(614,127556637761702),(617,1121515068699746457),(646,13429734148748914294828),(647,13429788193594314162220),(656,1080994217999302828),(657,1135039063399170220),(661,1648379043718479918),(670,125358554259621),(672,314474552157359355011298205716),(678,140754200207513),(688,9335178527112722612397),(692,37783101282034714652876836),(701,14093884494344268267571),(704,126035018231867610875183154),(706,140204713124069),(743,124259512541371),(744,13356122247),(751,103065538357668497993728060),(753,1053940730773733538),(768,1720444884026638398),(769,1139540462862303419),(770,5213210682848442147901098020618372),(771,136905037226180),(776,1121515068901015719),(795,14351864145614343290884),(796,12987052816779059044381),(797,14352044320389790793794),(798,1144046262788087982),(799,130857454837926),(800,14647012050793696116740),(801,14942159955973048942596),(802,15089733908562725355524),(804,15200626083974682902576),(805,12148162733),(806,130307430326404),(807,20771540421460900840649393269991833620),(808,3547445),(809,3449189),(812,3186971),(815,3318043),(816,3350811),(817,103065206253218178899132484),(818,3547421),(819,3383583),(822,3547423),(823,9187523506980572004504),(824,841868142127126952721036771348),(825,14610298719827390726178),(826,14499618272979467206722),(827,14020088513050473963580),(828,15089914065743839068194),(829,3350833),(830,3416373),(831,127243722573444371188432916),(833,125906229502109),(834,80273342496803),(840,3547457),(841,3252549),(842,3252551),(844,3285353),(847,136904768659609),(848,3481929),(849,3514697),(851,14794766178158820032578),(852,14942340130748496445506),(853,124255954919495),(854,224307083763778),(855,80273342496875),(856,756685010740740136),(857,1026900988382969956),(858,954843394345042004),(860,1049457474863251634),(861,3481957),(863,139104932995304),(865,16711983320),(867,136905372737752),(869,16845865141),(871,1134987379439861884),(872,99136086640987944151187464),(875,1143994578694602878),(880,1153060607593250997),(881,12752142511),(883,1080944183911415920),(884,963850593599782998),(886,841834289141892124979080306756),(887,38388007003775639376035900),(888,4464580491881843695638),(890,684627416702812184),(891,307042983687519092713074475052),(892,38388007003775639510253630),(896,1008886589873487968),(901,2292184663456931934276724996833312),(902,75564874335441879479607453),(904,124826092412252981700476978),(905,810728206269186100),(906,299617157098853708131478446100),(907,657604719426961424),(910,1053947328648847525),(911,2535603292889062655211326757535792),(914,15705030828),(915,38387896309796549677416479),(917,117659019165721),(918,1026920232789541001),(921,15790975940827720417333),(922,136904768676053),(923,1117012568181407864),(931,9445872513899875238061),(932,19275996696640531701773557191911440404),(935,77380587633869427754893516),(937,124807187701924),(951,633901773527709959895014596805),(968,125906229469331),(970,99136086640982995006267400),(980,16711876777),(983,711649014467035166),(984,1458311),(996,1148546559786713250),(998,13577366650333038419985),(1009,12148088965),(1020,98966516506685),(1022,136903627448473),(1032,950352440980553860),(1044,77380144799411771899838671),(1046,15369412777),(1048,125356406153333),(1050,1026919679208005684),(1052,1148550408144494758),(1054,130857454813353),(1056,1116972980930379896),(1058,140203907653801),(1060,626473226892672726680956543029),(1102,12987016787981905428505),(1103,1556661),(1104,1720444884831887391),(1105,14093884498194169839678),(1106,103367511432038939215175702),(1107,1720444882952806462),(1108,3416421),(1110,3416445),(1111,2531777676972748910353812396277695066994422363388094283810),(1112,14020097521899197530204),(1113,2535603292888878138225496202870816),(1114,130857454428326),(1115,120960977666261),(1116,9445872506202152960213),(1117,1153061709319864540),(1118,12544308438262644121620),(1119,3383679),(1120,844312890189126845218178138172),(1121,1049460773465284775),(1122,2535603292889062664220725840937040),(1123,140204713124056),(1124,71334740735372763992096820),(1125,1148546560659128482),(1126,1026919676791791668),(1127,3449175),(1128,1153061709319733436),(1129,2393564522011669832017055712542742),(1130,1144034165945630846),(1131,314470019017617729175188652064),(1132,9150598458997050638366),(1133,9408979012007419617453),(1134,8892375604550803300525),(1135,65288635654557348558962718),(1136,17114120351),(1137,17114144927),(1138,125906229543045),(1139,17114218655),(1140,3416405),(1141,2892117),(1142,9335137996365948010692),(1144,127558517047465),(1145,3514721),(1146,240188780625111996147993804832),(1147,3449173),(1148,103366241132713),(1149,1153061709319864508),(1150,87971199066245),(1151,4103816276144165773997616754870209056508084256),(1152,136904566497377),(1153,9445872508951536042172),(1154,2150158270771006118241827568320546),(1155,11946762375),(1156,2292179711696774792755625400336416),(1157,120960776331477),(1158,12752068743),(1159,9445872513898734067869),(1160,17114243231),(1161,1139529467276443805),(1162,1540277),(1163,77380661434353220322762914),(1164,9445872508950931939516),(1165,1482927),(1166,19275915559573569796066474858350149652),(1167,12581116358017210253344),(1168,130857454583977),(1169,16980025501),(1170,1873531533873512480),(1171,2352999702199755993894608833871892),(1172,3514709),(1173,140204713124072),(1174,127554691555464),(1175,3449209),(1176,70126146907633856726114371),(1177,14093884494344469831742),(1178,1728678),(1179,9335052421375286984858),(1180,77380587521269540660576461),(1181,14905446625006743552034),(1182,1044931881915711623),(1183,12581224458703797551192),(1184,163),(1186,314466089824209518745889587232),(1187,136903694803111),(1189,954862083559333940),(1190,14093884498192559169598),(1191,9335097462319832735908),(1192,954846690396545048),(1193,116559507521589),(1194,1950092727538810912),(1195,8458052039456695282286245492465732),(1196,16712007769),(1197,38388006967745192619638820),(1198,3449161),(1199,257520848090868998546137546760),(1200,9335106447525364908189),(1201,1153061709319880926),(1202,12148162621),(1203,13577312605488242360361),(1204,623994323983129723818510745796),(1205,12987079838376353505309),(1206,9335106447525834768546),(1207,83571272818712),(1208,1139539360733315239),(1209,1585329197751697433),(1210,137454121795771),(1211,139653681684642),(1212,102762273731957281459183645),(1213,1148546559988088994),(1215,2393564522011669832017055712854048),(1216,12581116359116990382112),(1217,126035128867289459990429732),(1218,1153061709319880894),(1219,12618144956902162473030),(1220,1148555905367113890),(1221,14020088513050675388461),(1222,11806488197315359408159),(1223,106389641527148872540094481),(1225,810733700538114069),(1226,3121493),(1227,279807093712985204193801535505),(1228,11946811455),(1229,2292162378420493914625685722808352),(1231,1148555359906676799),(1232,8458212976799737115084156371116100),(1233,118211795779737),(1234,1711436586065690677),(1235,12617949348),(1236,98967321215001),(1237,1148546559988039842),(1238,15772049460),(1240,8633913990596103823522),(1241,7708197100478817945883887129886780),(1242,131956697014313),(1243,14610298737421724516418),(1244,1032479775975929111078129664060),(1245,34155881083315910609518624),(1246,118761685925983),(1247,1080994217999302821),(1248,8117414157133615865989),(1249,63473212966842433723160152819062112290),(1250,12148162723),(1251,137454121820307),(1252,945853788954271891),(1253,14020097521899197399100),(1254,1482789),(1255,136904768675993),(1256,11946811551),(1257,1482915),(1258,1139534415280120018),(1259,76473745654672370307825840),(1260,125906699329705),(1261,12080586819),(1262,115460754593322397109829694),(1263,309521885637935051961304080413),(1264,114852565098911132782731356),(1265,972894631594369157),(1266,631425893486019173392600809631),(1267,136904298463385),(1268,1135032458745126981),(1269,14093884496545103724606),(1270,140754200223957),(1271,1153061709319749822),(1272,12617998517),(1273,7674638256168252833801),(1274,21103847432788343848839105142306635796),(1275,77078171589914098054824056),(1276,1153060607593251003),(1277,125358017388709),(1278,19184980752106697886311087351585909644388511967101295580774434),(1279,136903963369685),(1280,13135108664975164244003),(1281,140754200338601),(1282,12544308438262711230531),(1283,307042983687532610109160570929),(1284,1153061709319749791),(1285,9372085504066173853822),(1287,389329884951174371177438968872876080513038),(1288,1720444884563615838),(1289,881448370657337264750505599044),(1290,1153061709319733357),(1291,108312969494662),(1292,8634103167071704154212),(1294,120960709206212),(1295,118761684983879),(1296,107600485893723258083909700),(1297,13134604256868827963460),(1299,9445881522748665872591),(1300,1085495066834100390),(1301,1148557009375109293),(1302,981902380337037398),(1303,4259615214973086965939501976721855833262358562),(1304,102762974726249779869425732),(1305,115154464449364470646194244),(1306,1026939476592181380),(1307,5192923331761462141452026243301538),(1309,118761685926095),(1310,1148557009912430780),(1311,567633528492631396218464842760039789404228),(1312,1121518367436087506),(1313,12617949347),(1314,8458074323888559693652228924153924),(1315,118761685827750),(1316,106691983639995675218427924),(1317,2352999702804366491168061698342932),(1318,14093884498194169970782),(1319,107900909459610304393134148),(1321,106389051190798420002734111),(1322,104465551450281),(1323,92919471218833),(1324,20771641892934877130853226317491961888),(1325,140754200223897),(1326,3088737),(1327,92369178271784),(1328,139104932864216),(1330,9335178533710866424028),(1331,9335178533710396661980),(1332,1693419988264484949),(1333,92919404109969),(1334,139104932864153),(1335,1482918),(1336,1148557009912316094),(1337,16912916636),(1338,139104932995288),(1340,118761551708365),(1341,12986944728738600517663),(1342,118759202431111),(1343,122060220833945),(1344,13135216812939207835715),(1345,118760477499525),(1347,140754200338648),(1348,140204444549345),(1349,70126147164364328817426564),(1350,17181909097),(1351,1139528917520195737),(1353,127558718357668),(1355,1022576860456714378504642904114),(1356,1657386792662138897),(1357,1121528813467664553),(1360,2454463750953809577013621186773060),(1361,120960709206169),(1362,13872496543863466139736),(1363,122060489294039),(1364,616563354699799883929270927427),(1368,1360019),(1370,1458345),(1371,1384595),(1374,125906229543081),(1376,127554691563656)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570249,get4 s2570249 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570249 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b0c3638a811075 0x20bc2aeca6d07be 0xa7614e86f3098a 0x209c01d855d01b5) (w 0x1b1445488e9006a 0xee14e86c90d42 0xec41583d709a5 0x1fda01dc03500ba)) (q (w 0x133c01380db9582 0x17441982c90a7a 0xa7601a803b0986 0x155441d84d501b5) (w 0x130c013802b0952 0x7140c740db891a 0x50410d821d03ee 0x131641b87cb02ba))) (q (q (w 0x13143fb84d51551 0x36c16283190952 0xa741bf848d0b66 0xf5c1ef882b105e) (w 0xa7c01d84c3015e 0xee01a882700ba 0x33e3fb80af819e 0xa6c0fc8abd13b5)) (q (w 0x2bc3fb803b107e 0xac14989da81b7 0xa7601d883f00ba 0x36c0ad80511261) (w 0x20fc05787f7053a 0xee06784df0076 0xd401d829d0591 0x1164513403580ba)))) (q (q (q (w 0x2c00986b48077 0x1c3202ec851001e 0xb641ba40af8502 0x273a067c3ab074e) (w 0x7cc10540db89ce 0x77c0bc4281828a 0x4044c0429d82b2 0x22ca080c40512f2)) (q (w 0xa7e2cd84030b7a 0x23c20a7c02b029d 0x258430142c9891a 0x26c3224319831e) (w 0x100c4dc4375811e 0x3c00986f4898b 0x2612269c77b0016 0x8cc0c744e79196))) (q (q (w 0x14f62f885ed0352 0x11e22aec3bb08e9 0x2c2083c351020e 0x137c164458987c2) (w 0x102c12a81548593 0x180e1d787a88b43 0x140c33b82ed1401 0xbb63ed8599098e)) (q (w 0x25ea323ca970fe1 0x1b1e0f887df024a 0x25da364c3dd0719 0x49636387df024a) (w 0x8fc1c783f50ddd 0xad424c46c7841a 0x18fe0b0863e8e1b 0x16ca3a6c41f1545))))) (q (q (q (q (w 0x52c1d0476989ca 0x1eb629689848f1f 0x29a23e5c30905c1 0xad426589a10e36) (w 0x1fde1a8847a8fbf 0x1fa20acc1591451 0xce40374827844a 0x144056482b8976)) (q (w 0x1540fc8684905f 0x57441780ad0436 0x49411187c48d0b 0x1f1241bc7651067) (w 0x1f1241dc125044a 0x1fa2423c1250442 0x8843e048ab9076 0x1a7c477c4e51167))) (q (q (w 0x20ec3f481250f8a 0x138434f49318f9e 0x24c649888369287 0x2526419869f0ec9) (w 0x95c04c84110c9d 0x1f142ce81270252 0x23bc2d9464f824a 0x20ec3f481250f8a)) (q (w 0x1adc30f864692f7 0x100c2b484890fca 0x167409581270252 0x1f92094c1250f8a) (w 0x188431587f112b6 0x49c1d981290fae 0x20ec3f4893106c6 0x25ec09287c5049e)))) (q (q (q (w 0x4a616582c8824f 0x44c3d2843d12fe 0x49c3ed836301fa 0x8843e0864f0f0e) (w 0xebc1ef87d70806 0x1f1441d87e91262 0x8843e08685024a 0x16da093c1250f8a)) (q (w 0x20ec3f4812711de 0x49e41b81250f8a 0x4ae18f81ab0a41 0x5744c382cb0999) (w 0x11e407e86848357 0xd3c0d5839f0db2 0x211c3e084e5106e 0x1f5c3f887e50876))) (q (q (w 0x25ec31386190c4a 0x6ae09387ed1156 0xedc3eb8a6d0ec9 0x49c3f688ab0762) (w 0x25243e741278356 0x23bc3e24127824e 0x49e09381ab824a 0x209a18fc3030829)) (q (w 0x49e09287c5024e 0x1fa21dbc61f0471 0x133609385a70356 0xedc3f2856f05d9) (w 0x16cc30c87ed049e 0x1fa42d487f1099a 0x4943e281270b4e 0x191e0ae821c85db)))))) (q (q (q (q (q (w 0x1f5c176837f0c12 0x1fa426685b31512 0x49c2d487f10b4e 0x49609287c51166) (w 0x1d941eb81ab0b6d 0x22ac09287d31066 0xdb41e689d4824b 0xd601a876c824f)) (q (w 0x1ab20d5c2a30915 0xdb452042ed8546 0x122e30d87ac879b 0x56214ec4e30539) (w 0x106445b415989c6 0x193e26387cc899b 0x15a218ec5c70639 0x167c4ab4569877e))) (q (q (w 0xc062cf83008d0b 0x2302356c5a70e29 0x42c04847158b22 0x42e2cc89b28123) (w 0xcaa032c3c900c9 0x164452c432b888e 0x78621d81e0888f 0x28fa1e2c3c50fbd)) (q (w 0x8ac01047658c32 0xc7630c831c8edb 0x1ab2180c3030601 0xf0c04846ad8b2a) (w 0xcae1a3832a8123 0xe141d489411021 0xfdc20082ea8787 0x98c365890e8f0f)))) (q (q (q (w 0x4ac07246cb8852 0xa341be412b8bea 0xa361b183b3056a 0x1afa3d2c61d12c5) (w 0xdd43c347ad89da 0x4942d184890706 0xd3c28180468f83 0x1f1643b8a18808f)) (q (w 0x17d23e6c5c70b1d 0x6aa3e7c51904c2 0x24443de41ab8d52 0x5da3e9c8231136) (w 0x11ea0adc05102b6 0x11323ebc5ad14ba 0x12523edc6750daa 0x15f42b682b10a0a))) (q (q (w 0x18dc32a809c8563 0x10f44334637824a 0x10ec3df47df8886 0x21e23d9c7df0f66) (w 0x185a3efc4d10996 0x5b433b47e58a72 0x2c009871682db 0x258a3f4c757001e)) (q (w 0x70430047ed8c32 0xc2428389048383 0x125e0928499092e 0x11d23f8c61d1411) (w 0x270a408c4790606 0x4944fe4827824a 0x1609280049067 0x19121b3c12506cd))))) (q (q (q (q (w 0x4943204645824a 0x190e09286428c83 0x19e241bc1251275 0x4943394679824a) (w 0x5fe092817e8ce7 0x28ba1b5c12506d5 0x494482483b824a 0x72e09281ca908f)) (q (w 0xdd243cc125115d 0x15d42bd4125824a 0x13b627689d686eb 0x15d63bf83d110c5) (w 0x15d41e783dd0ee5 0xe0c06d89e88aeb 0x1e0443288571126 0x151419284668af7))) (q (q (w 0xd427984791022 0x1e1c23b44678366 0x74c2a285270cf2 0x24f2455c1b309e6) (w 0x10641c548af80a2 0xea41d3833708d6 0x11bc1dc886306da 0x22ce1df8855075e)) (q (w 0x228c07385f7112e 0x180c45bc44304ee 0x23cc344829908ce 0x180408486810cfa) (w 0x119e13b84431266 0x884340c15d0041 0x212c1eb87709183 0x215c31288529097)))) (q (q (q (w 0x84460817490af 0x4d427281c90442 0x8840108467040e 0x15ac1ba82250446) (w 0x230613b84430bfe 0x23be11084e50041 0x16dc1d7834f11e9 0x1df41ee8852920b)) (q (w 0xf743d687809263 0x24ec42b85b29277 0x24142db893110af 0x8411188a311de) (w 0x9dc08484430442 0xb744c349319182 0xe0c1bc857b05bb 0xb74430457b875e))) (q (q (w 0x15ec35f877d07ae 0x88c1d788f50706 0x1a244748687073e 0x228c45385b70532) (w 0x139448285ff0ad6 0x88401088c11262 0xb7613b84430212 0x11dc2a8830b108d)) (q (w 0x137c43d834f0272 0x130c27985290a4e 0x1a3c479868d02a2 0x138c44841398532) (w 0x5ca09cc1390617 0x1d6c02b857b82ba 0x4e40e4830b03b2 0xd42e289330c02))))))) (q (q (q (q (q (q (w 0x842338207026a 0xb74111877f0442 0xdd42ff856b044a 0x4e613b81090886) (w 0x57416ec8b50435 0x149411080210272 0x4e613b84430c02 0xfd442a890b10c5)) (q (w 0x11dc1d783bf0772 0x15c3ad8351020e 0x11de102813888cf 0x3a407580310c89) (w 0x22e04a80d30116 0xc6074803101d5 0x1a3609280958182 0x1b4c045831f011e))) (q (q (w 0xc94175863b0cc2 0x13cc23a84791022 0x1a3c47986870cce 0x23041d780b29183) (w 0x1a3e34788f308ce 0x15c0ae84df02f1 0x149c24b875b10f6 0x24cc27981d90a86)) (q (w 0x17fc2e285770ad6 0x9dc30081b30392 0x19c07544978886 0x19e32f86430182) (w 0x74437288370cda 0x2b408e875b020e 0x20da482c79f0212 0x1d6c33681d100ce)))) (q (q (q (w 0x241423380570dca 0x42404c808f0136 0x3ac196852a80cf 0x22433c80b90e06) (w 0x19b40fc837103a2 0x15c37288410eb6 0x424233805500a2 0x2e60d9877f09e6)) (q (w 0xacc16584e31241 0x215405c80b30aea 0x125c44888b300ce 0x225c34782990366) (w 0x233c32982250efe 0x229c08480e70bee 0x228c30084f30a4a 0xd409c85c51266))) (q (q (w 0x110c2ff84770446 0x26c482406784ee 0x1b4c045831f011e 0x2044192863b05d6) (w 0x22dc233847508f2 0xa640d982250efe 0x19c345866b0dba 0x13cc0848223006a)) (q (w 0x171449988a30c02 0x4e413b84430bfe 0x2e6110802080cf 0xe2c19b83eb08d5) (w 0x2e20e8c36d074e 0x20c074406780ce 0xcb407540838102 0x34c04582eb01d7))))) (q (q (q (q (w 0x1a32045c4f30812 0x3aa069c2eb0cc2 0x1b4c32c863b0182 0x3a2075c4f3082a) (w 0x1ea403340a7814e 0x29a074c0b9075e 0x1432d86570182 0x2e2053c0350c82)) (q (w 0xb2c490431f8f52 0xc9406943378566 0x19b436c84791022 0x26427986cd073e) (w 0xcdc43040d3811e 0xcde3be85b707ae 0xb3c29586410dfd 0x1e1a204c2b30652))) (q (q (w 0x1b6423a8479064a 0x13cc09280a70cce 0x26c0478099006a 0x1a6415a84d8814f) (w 0xb432e82e705c6 0x257401880ed0182 0x11e437286dd0cda 0x110c194832d064a)) (q (w 0xabc18686da805b 0x6540c988110696 0x19840bf86a70f0e 0x36c43e417f8cba) (w 0x126c276878110ca 0x11e41bd8a070686 0x199c45486d908ea 0x5fc06080310cd2)))) (q (q (q (w 0x229c20480a7005a 0x7242d584f30a4a 0x26c04780990366 0x110c300803501a6) (w 0xc635f8780805b 0x229c272802d066d 0x15dc2b588a30a4a 0x17fc2e2803501a6)) (q (w 0x110c08486011266 0x254321402d84ee 0x1b9441b866d0cbe 0x26c01688ab03a6) (w 0x13cc0848099011e 0xd42ff85c51266 0x110c13b86010366 0x256051839a805b))) (q (q (w 0x29e2d585751095 0x190400c801f12bd 0x20c3d480a7012a 0x1b9436c866d073e) (w 0x150c0e984790ce6 0x13cc45381090a8a 0x6cc01a85ff0b8a 0x25622182770c02)) (q (w 0x13942db8857066d 0x204404580ea8183 0x19b436c808308ea 0x25406086cd073e) (w 0x2e44608299005a 0x42411180350442 0x228c3008525114e 0x110c2ff85c51266)))))) (q (q (q (q (q (w 0x3a4033813904ee 0x291a016c139040a 0x21540ae857503a2 0x29c3d4406790c6) (w 0x17dc11180b900ce 0x16942d4846f01ce 0x139416e4083805a 0x110c300852502ba)) (q (w 0x266a045c0b904ee 0x138c1658891069e 0x86c2c588b50982 0x12ea04ac0b902ba) (w 0x29e246815d09be 0x22c04a887b0172 0x180429281090106 0xb42d2844304ee))) (q (q (w 0x2a41df80668107 0x1dfa045c0b908de 0x20c301808b0796 0x39c01685a90b4a) (w 0x11d2016c0b90bee 0x1fc507408392b2 0x76c37a817d0362 0x1d04330867b009e)) (q (w 0x6541a2835105d6 0x277c1fc85d90a8e 0xd4221859d0b7a 0xd3c3be408b8ef2) (w 0x11e4408808b0062 0x5e40ba802512b2 0x20c110866d02ba 0x72411180b911de)))) (q (q (q (w 0x9dc39f86910532 0x1ce4456873d11e6 0xc62218109005a 0x23bc045c15d02f1) (w 0x1a4414c81c90172 0x42413b802d0e7e 0x3061a8875c812b 0x1afc1a8834f0eb1)) (q (w 0x11e404a80570182 0xc4221873d11e6 0x42401680b911de 0x1ec1a08038812b) (w 0x159c02b811d02f2 0x151c1a888530ea2 0x100c2ec87930a02 0x2542ce85bd13be))) (q (q (w 0x2e404184790686 0x1cf447982990392 0x39c2218739115a 0x1a4447780310d3e) (w 0x42413b802d0e7e 0x19a018c8ef12b2 0xe623783bf0772 0x15c04540678bee)) (q (w 0x39c03381070eb6 0x72439e88f30886 0xc43bf80b90532 0x1cfc3488223044a) (w 0x19e0848277005a 0x11e203dc34f0615 0xc4033807b0072 0x23cc11282230172))))) (q (q (q (q (w 0x39c2fb802d0e7a 0x86a016c1090886 0xc62c385cb1362 0x47401cc0570169) (w 0x19e3cf877f0eb6 0x70203dc3d314c1 0xd3c2a74083869e 0x10ec1d889f48117)) (q (w 0x2c0078700812b 0xbaa060c86d0026 0x106c26940d38c8a 0xb3417040db8856) (w 0x940ba40e7868a 0x161c2f6402582f2 0x35e2cc80d681d3 0x104a075c12f1361))) (q (q (w 0x29209cc63b0da6 0xb6425e4005800a 0x20431b40a582be 0x10e421a89b682bf) (w 0x5fe0ab85e282fb 0x1f220c9c21d0432 0x185a0bfc21d02fe 0x100c53d41959196)) (q (w 0x13e427f85ee8363 0x70601b806e8367 0x211a0e8c3550fad 0x9c16341d38a16) (w 0x21441ee8391016e 0x16f404283f50806 0xbf43e285990a06 0x129a0edc2f905e6)))) (q (q (q (w 0x820a7c4a9029e 0xd6c2b142e383aa 0x13ec00b886d0c56 0x1eda185c4fd09f2) (w 0x10cc21e8617050e 0x221a186c4fb09fe 0x7a418583258eda 0x7a60c5818503d6)) (q (w 0xc92091c1f10245 0x6140f581e909c2 0x89440e41858316 0x20f20f4c1f10317) (w 0x20720f5c4fd09f6 0x24d41d3430b8426 0x221c0f48ab4864b 0x6160c281eb09ca))) (q (q (w 0x7a602a814302ed 0x1762196c2211039 0x13ec00b43378b7a 0x1d4436434b89fa) (w 0x7ac402434b8696 0x7ae1a5877b0452 0xd3c1dc843b08e5 0xdee36d89728697)) (q (w 0xe9e0f584e51009 0xe9a204c2e310d9 0x138444144138452 0x59405c441583d6) (w 0x11a44cf88f488cf 0x13ec27f8393061a 0xbf623782fd05f2 0xc3642f83d70165)))))))) (q (q (q (q (q (q (q (w 0x7c411f82fd0e5a 0x88440e89151222 0x104c3bd834f03ae 0xe9c0b28415091e) (w 0x3c406f807885fb 0x26143f688fb0bda 0x13e427d84ff0c32 0x14c1634079830a)) (q (w 0x21441ee8391016e 0x1dec17983f50806 0x4d418540538826 0x17844c1823f049e) (w 0x154438388ad00a6 0x1e444585990a06 0x4343ab87b70f36 0x130c07e81110212))) (q (q (w 0xd741d381d703d6 0xbe4237853f05e6 0x14e2478415069e 0xdb423389ad0b1d) (w 0xefc1dc885110be 0x13fc02982fd00f3 0x21da029c3a709fa 0x14e0f5805309ba)) (q (w 0xe9c136889f0659 0x10541a781d711ea 0x88440e8915047e 0x10ec18642fd874e) (w 0x20740f8872d05fa 0x5940f584dd0442 0x223c209877b074e 0x141442342fd80a6)))) (q (q (q (w 0x1e417e430b8a0e 0x1e61d384fd09fe 0x37c2cf89f30519 0x6cc2f6885107ea) (w 0x217c05885af07ba 0x130c0c284f909fe 0x14fc179835d03d6 0x10541a782f908de)) (q (w 0x1d5c07e84130ef6 0x1e4086879b0222 0x6161eb80b081bf 0x1e407e84130ef6) (w 0x76c06f888a8367 0x1dec20a834f10ee 0x10ec03c80fd0826 0x14c44781b310be))) (q (q (w 0x217c1dc81eb09ba 0x265424440538366 0x594029840880f3 0xad41c14053874e) (w 0x6ce20183c481bf 0x76e15a83fd1461 0x7ae1b881f91391 0x4e642382490271)) (q (w 0x175a124c1d70aa1 0x1ab2146c5bf07ca 0x20da055c6f10156 0xe42138c27504e2) (w 0x15405642f3804e 0x7c455a876c85f3 0x62c029888705fb 0xb12029c053110e))))) (q (q (q (q (w 0xcc0af4027804e 0xc3622d87f08317 0xdf2196c61d13dd 0xbaa15dc2bb1426) (w 0x22020edc64503b6 0x239c41243a78a92 0xc3441243fd8f56 0x10263d58823102e)) (q (w 0x7c410d812f1355 0x7c4325841380a6 0xa612f8028882b 0x116e15b82cd01a5) (w 0x34a23bc1630979 0x34e04b83ff081e 0xc8e19183290a91 0xbb213cc5c504f1))) (q (q (w 0xfa176c64503b6 0xb340d5406980d2 0x9bc13986728357 0xe5c00f818a84df) (w 0x1c64474839f06fa 0x16542d686f10e36 0xd41da83630b4e 0x9ce08480048317)) (q (w 0x103e15782cf08b5 0xbac1ce80a30249 0x23c1b182af081e 0xe72092c449088a) (w 0x1b54167844d0146 0x234069444d8cea 0x63e029818e81a7 0x258224bc0530e49)))) (q (q (q (w 0x14c12c449b80a6 0x1366029896884b3 0x1c72276c05312e1 0x14c46544f980a6) (w 0x13f6029896c89f7 0x245a27fc05312ed 0x14c4d5450b80a6 0x151602987c88a87)) (q (w 0x2a13fc05304fd 0x14c007400b80a6 0x4e0298012801f 0x28da2a3c05313c9) (w 0x14c0f3454980a6 0x127e029849e83cf 0x139a29ec0530a79 0x14c18c44e780a6))) (q (q (w 0x64e02981928633 0x3aa0cac0530329 0x14c0bf40eb80a6 0xc6029803082ff) (w 0x12029c1650ed9 0x1c4a2a7c0350102 0x24443d145678016 0x28c0af45af8f0a)) (q (w 0x3240ca45d9806a 0x180e14988168bc7 0x13f2069c0d30705 0x192c10681950192) (w 0x1f6443981f10b8e 0x236c4e2849e832b 0x297a24fc1f10c3a 0x3c2b3463780a6)))))) (q (q (q (q (q (w 0x145425445678026 0x196627486578282 0xa1c47385870c25 0x29ac06e80f88cb7) (w 0x376417828711ce 0x233207cc50b1229 0x24c3d5465d844a 0x12243bb465f8ec6)) (q (w 0x1976247865c8cc3 0x894333c8e30f55 0x20b424487b48cd3 0x10f41b1876d1222) (w 0x16542d6871b11d2 0x82335c5a7076a 0x10f4029866b0cd2 0x19a455a880c8cd3))) (q (q (w 0x2092335c05303e2 0x19ac3348673844a 0x19ae26f8a928cd3 0x18dc116882d0cc1) (w 0x169c2d6871b11d2 0x19861da859506c6 0x1c6c47483630911 0x169c1da85950b5a)) (q (w 0x85c0a484fa8cf7 0x47c417815d0d66 0x1134320807f14e6 0x24443da8449136e) (w 0x19ec4e9887f10d2 0xe7c334876d105a 0xdf400f8a050e32 0x169c2d6871b11d2)))) (q (q (q (w 0x1ab41da859506c6 0x178203fc66103e2 0x22b403f830912ca 0x16b438d88e906fa) (w 0xed42ca83630b4e 0x25942ed407f83e2 0x22b40f8807f07ce 0x16542d385ad0e36)) (q (w 0x8943b5407f876a 0x8b43b54149845a 0x1986094839c87cf 0x26dc22686410102) (w 0x7c1da85a706c6 0x111433dc2af1032 0x281441286670892 0x23a41be807f0cba))) (q (q (w 0x1c6c38c839f06c6 0x169c1da85950b5a 0x8943b686690d5a 0x123c4f48aa080ff) (w 0xed42d3859506c6 0x20b443e465d80fe 0x14c03f880b0cba 0x37409287bc8cbb)) (q (w 0x2643c087a1023e 0xe7c1c0837d0126 0x208c38d871911d2 0x226c438865d0b5a) (w 0x19a403f880b1086 0xed42d3859506c6 0x13f203fc43300a6 0x82440641258a6a))))) (q (q (q (q (w 0x14d62e385e28413 0x14d43d982830439 0x274c27e820902ae 0xe4c21e820d0c96) (w 0x8260f8843300a6 0x6544e9861d01f1 0x24fc1cc837c832b 0x169c2ca8363105a)) (q (w 0x8243b68195076a 0x207a0cac07f0866 0x1daa104c77d0126 0x178e4c987610132) (w 0x197640c80930eed 0x1d02144c2890fc9 0x3f408a87d706aa 0x63c03184d28cd3))) (q (q (w 0x39407180c5018e 0xa2429b849b01b6 0x82433487670b8e 0x2824143861b0c2e) (w 0x171c21985e30cbe 0x16542d386ad087a 0x186c32d4063876a 0x10cc11287ab103e)) (q (w 0x7443a540c5887a 0x1eac06e811901fa 0x4643a140c78fea 0x4743a240db8226) (w 0x31a06dc0db0f0a 0x8b403180c5044a 0xed42d38595087a 0x19ea031c43300a6)))) (q (q (q (w 0x112422288cd091e 0x174c02987f50812 0x18c0a480a9006a 0xe7c356807f032a) (w 0x1c6c474837d0e32 0x16541b185a70b5a 0x6543398225076a 0x16bc49187d280c7)) (q (w 0x18c21e8403080a 0x316281849c80ff 0x150a063c1450cd5 0x1ffc30187d9027a) (w 0xa203fc07f00a6 0x1e2c08f85430d06 0x14c3e186370053 0x39611686f481c7))) (q (q (w 0x97c12c84fb14a9 0x38a08cc1f1122a 0x18c1fa8411037e 0x127c40540e380fe) (w 0x1fc07181bf00a6 0x1fe219806307ea 0x14c3fa843d0ccd 0x1fc1f340e380fe)) (q (w 0x15c20382e8832b 0x7463fa80ad0082 0xd0c174804104fd 0x74440f8623090e) (w 0x28433041d18fea 0x233415b844d0c8a 0xfd4219836303a2 0xe7c08f80530fea))))))) (q (q (q (q (q (q (w 0x16b439186a30e32 0x205c208878d032a 0xbac2d38595076a 0x38c20683e50fb6) (w 0x74603f880f00c6 0x3740e884490f55 0x10443c68195023e 0x14c3fa80630866)) (q (w 0x37603f80e3102e 0x184c0cac2850a79 0x97e30e81d18b8e 0x38c40b80dd1046) (w 0xfd4219807f0f8e 0x63a031c22500c6 0x63a03fc1df03ca 0x203206ec28304fa))) (q (q (w 0x18c02980e3837e 0x9ca031c0630ce6 0x157400f80330156 0x23cc1be8a05072e) (w 0x1c8c04088e9073e 0x1bc4356871b0e32 0x169c2ca83630b5a 0x248c3b040ab876a)) (q (w 0x1014116876b0f02 0x2ae03180ab0806 0x2aa139c09b0a9d 0x4340c540ab844a) (w 0x16541b183810aba 0xcf4234427d876a 0x5fa144c9ef130a 0x146445d417f89f6)))) (q (q (q (w 0x23a4112827c85d3 0x16b439188f30e36 0x9f62d383b50b2a 0x1fbc3d081191045) (w 0x248c3fa43439016 0x41c3a543e58f16 0x41e089811d0f56 0x1622174c61b05d1)) (q (w 0xe4c1bc8923020e 0x41e1da846f0b56 0x1e242a1826111f1 0xd0c1f281070f1a) (w 0xd0e0898588820f 0x2c009800f0029 0x23cc029810687cb 0xed42ca85ad0e46))) (q (q (w 0x9f420284030b4e 0x89403180ab0152 0xf9c0df86368157 0xc242df845a820f) (w 0x62c12a85e10bb6 0xd41c0837d0102 0x1c6c45688e90152 0x1c641cf83970066)) (q (w 0x169c1da85950b5a 0x1e5a0c5c6f106c6 0x4663ff87d90232 0x10441fa81bf0051) (w 0x1c5a014c0531282 0x15c02a87550f22 0xa408c427d80a2 0xa60c5841100a6))))) (q (q (q (q (w 0x15455a81f90e25 0x1fd408cc82f015a 0x205c3c68407823e 0x14c0c584110052) (w 0x147424684ac8053 0xdf415688cd0282 0x1fd41da859506c6 0x165449f882300a6)) (q (w 0x1f1c0bf83b50b4e 0xa420a80530fea 0x62e03180ab020e 0xd8c166840f01a5) (w 0x34e1ff83b50b2a 0xe7c1cb84070f1a 0x16b438d871911d2 0xed42d3859506c6))) (q (q (w 0x28402980a9006a 0x1bc440b84090146 0x41c014818b05fa 0xa611280630156) (w 0x1592031c4910e21 0x2ae271852d03ca 0x41e55a858b11e1 0xa40c5c2fd0ce5)) (q (w 0xffe11e818e8053 0x872203c5010939 0x46c08c440981ba 0x112c3d5843b102e) (w 0xbf402987f50052 0xb2431e80a68233 0xbf408c83e6881f 0x9b42bb89ea8233)))) (q (q (q (w 0x206400e821d0932 0x34c094815f02ba 0x1fd440788bf1152 0xe7c1cb803305fa) (w 0xe0c040837d0e32 0x16b438d88e906c6 0x1bc42ca83b50b4e 0x14c05480290232)) (q (w 0x233200ec2fd07ce 0xe7c1b183970252 0xed42ca85ad0e32 0xbf402987f50b4e) (w 0x761128119003a 0x2ad2014c5290a95 0x138c08340818262 0x46618182e081a7))) (q (q (w 0x86a1f3c2b50929 0x1c6c2c0815d03de 0x16b427a836309ee 0x14c40183b50b2a) (w 0x97a00ec5a7003a 0x95c2ef40538846 0x1f1a12bc19f0822 0x12f21dac12d0526)) (q (w 0x111627284159056 0x279a224c5d10979 0x196c3d5444d823e 0x292222dc433087a) (w 0x11a61b1896b080a 0x121e2de82550969 0x5e2248c61911a1 0x63c0f281c18382)))))) (q (q (q (q (q (w 0x23c40e2863d0672 0x162c10e84e5116a 0x17dc25ac21b03ee 0x6fc41087c70726) (w 0x18242d9454f803a 0x153c41284e5116a 0x6fc410821b043a 0x6622a7c15d003a)) (q (w 0x24042fd419991d2 0x15960a083a08abb 0x12ea2c0c129072d 0x262405745318a62) (w 0x4443fb40af831e 0x10f408488d28b5f 0x6660cc84888bbf 0x178e2448351123d))) (q (q (w 0x180e28884e90951 0x63a31bc51d031d 0xc5c16243a18742 0xa043a983a0862f) (w 0x5dc0bd81b909fa 0x1e603c85da82f7 0x6620dcc3df0f51 0x1262140c405021a)) (q (w 0x23ac1a543a1949e 0x24b40bd465b8912 0x167c3a4417b828a 0x7cc09e818e8cbf) (w 0x96409ec20d0426 0x74e28481d283e7 0x198615a866306f9 0x7e445780251081)))) (q (q (q (w 0x1fac2048ab503ca 0x88c3bf466382ba 0xce403f81c08ccf 0x2ad406981f7116a) (w 0x1fac1c9807f82ba 0x740e0c4e301a7 0xb3c04782ec8cd3 0xe741c184950646)) (q (w 0xe7c47b865302a2 0x4ec394872f0e62 0xad42d1833b0cee 0xd8c28180d7081a) (w 0xc8c16781da85db 0xe7c4948707073a 0x26c37586f31152 0x15dc32f8495011e))) (q (q (w 0xad406b840d05da 0x76e28185a306c6 0x67c20889290e65 0x20fc0ed419f8b46) (w 0x76e00e854f049e 0x19dc397865307cd 0x93c2d1856f0ae2 0x295c3ad42ed8a06)) (q (w 0x54408f83238c9e 0xc8a1cec6670e62 0xad424a88a90e0e 0x140c2d1801d023e) (w 0x27c47187ba8647 0xb7c2bb83230efe 0x1e7c17681db073a 0x153c2d18363033e))))) (q (q (q (q (w 0xecc00e88910a06 0x21ec334862d013f 0x1e720edc01d112e 0x37a16fc099089a) (w 0x228439c82ed91d2 0xd8c16f81370f72 0xb7e44a83df0b46 0x37c12782050675)) (q (w 0x1cbc47b83630b46 0x37e2a7824f0cee 0xb7a014c1cd0051 0x2c206fc54f01be) (w 0x67c3d180b1823e 0x37c2de88950a06 0x37e2a7836307be 0x153c31582230ef9))) (q (q (w 0xb7e4ad8782833f 0x8140fe80630705 0x1ca439788f705be 0x88c3c185bd0cee) (w 0x67c12785a306c6 0x153c315862101be 0x194c1cc849480c7 0x225428186770e5e)) (q (w 0x18c2b785710b52 0x93c31586210b46 0x149425f40638a9e 0x67e0ae84b481bf) (w 0x153c0dc82230f01 0x1e62031c1db00c6 0x26432e81b9889a 0x121c0dc41fd83f6)))) (q (q (q (w 0x88c3bb41b986c6 0x188443f81fd0372 0x18c43e854f0b46 0x34a031c3b303b6) (w 0x17dc31681b989d2 0x21020edc01d00c6 0x20bc02a816f1562 0x2554352416f815a)) (q (w 0xd4c10c82e704da 0x1d6c0fc810503b2 0x10402a80571082 0x56c1648ac10596) (w 0x1fac26f817f0282 0x1eec448854f049e 0x7f600e862311c6 0x199a16fc53700dd))) (q (q (w 0x18c0ed889903fa 0x76e2a7801d112e 0x7f6246815d0889 0x88c1c98767033d) (w 0x3740c943238a9e 0xcee11187828327 0x18842db83df0645 0xecc0ed806309d6)) (q (w 0x1eec21e81b080c7 0x131436d815d11c2 0x21ec0d8c3b1056a 0x225c127862f0b46) (w 0x74031886f0a9e 0x18c31a862f108a 0x4242b7815483b7 0x3dc45243238bbe))))))))) (q (q (q (q (q (q (q (q (w 0x3de201843b1396 0x67a191c43d0645 0x67a1a9c3930fb2 0xd4c07b839d8fe6) (w 0xf7e2d1824f0726 0xf9e1c985a90739 0xe4c03c85bd0739 0xd8c201854f0b46)) (q (w 0x1cbc139867e873b 0xa3c01689cb0066 0x100c12785a306c6 0x9cc1ce887e84e7) (w 0x93c1f383df06a6 0x76c03180a90a9e 0x87430488b4873b 0x13941efc15d156a))) (q (q (w 0x111621e8a7a881b 0xe760ed840d0739 0x18c226c2230ee9 0x3da243c39d0a9e) (w 0x3de12785a304e6 0x187c3be850301ad 0x93c1b180f70f06 0x35e2a782230806)) (q (w 0x1ddc06b856f00f1 0xe7424384030446 0x153c2d18363049e 0x1744153407983b6) (w 0x168c04c846881af 0xe761c9819e84e7 0x10340ed80790fde 0x10341a9407983b6)))) (q (q (q (w 0x1fa1a9c06303b6 0x13ac1c986310fe6 0x18c0ed8079081a 0x153c1a9822301ee) (w 0x18c20683e680c7 0xf7c0cf406383b6 0x1fbc03c84eb0726 0x18e1d981db00c6)) (q (w 0x210203cc4df1581 0x2b40edc051156e 0x1e7c08f82f985f2 0x16f443780e106a7) (w 0x3862a7801d112e 0x9fc0edc05503b5 0x50403c427f803a 0x5fc04f887b03b6))) (q (q (w 0x225c13f801d0fd6 0x7443780e11132 0x226203cc01d0efe 0x21ea04fc26b01ee) (w 0x168c00e81b1108a 0x9ba070c54f049e 0x28405182b70c82 0x10f419184c511ea)) (q (w 0x238c23d87bb0db6 0x19c0c8811103b2 0x1fac41f836302fe 0xe4c23783e10806) (w 0xcc4448834f06f2 0x27c0708891069e 0x742a7824f0b46 0x88c00e889700f2))))) (q (q (q (q (w 0x1da2033c3b30a9e 0x5d2031c06700c6 0x5ba033c12d025e 0x153c04c879f023e) (w 0x5ba03cc01d10de 0x162c260409f8236 0x18041658525156a 0x1eec2258277072e)) (q (w 0x1adc1cf88bf013e 0xd8c0ae80790706 0x9ac15a854f0b46 0x18c437861d1132) (w 0x18f44784079803a 0x2ad40c0858b116a 0x743f5815d0812 0x38604c8352813f))) (q (q (w 0xb2c06f40f7803a 0xe7c45f83970c02 0x57407b83830d6e 0x27c3dd844b04ee) (w 0x18a4135889900f2 0x168c1b1886f0c3a 0x7415a80630a9e 0x17dc271863280f3)) (q (w 0x238c44c409f88de 0x1e206fc01d013e 0xb3c3e0409f813e 0x23a44ae80e70096) (w 0xd3c07986db0dba 0x27c44c861b1122 0x153c1b180df0f76 0x7415a883f00c6)))) (q (q (q (w 0x34c319409f80f2 0x34e237801d0bee 0x27c06983df1131 0x1e600e877f00f2) (w 0x29c20781c50439 0x1874314809f82ba 0x17dc0dc863281a7 0xf7a069c01d01a6)) (q (w 0x74069889909be 0x7403c806310f6 0xc9c0db883a80f3 0x19b439e80ed0c02) (w 0x229418186cd02d6 0x10ec1b181e10bbe 0x16a413b8109086e 0x78c0ee818e81a7))) (q (q (w 0x153c111807881bf 0x1dfc070854e80f3 0x1fa070c01d10de 0x39e1c9807f89c6) (w 0x3f4076c01d05f1 0x112c46c80ec81ef 0xfd429e40ed803a 0x27bc14285c70702)) (q (w 0x15fc103411b8fd6 0x2d20b5c5a3123a 0x69c03e85f508fe 0x15c2bd81a3034a) (w 0x7240ec875b0242 0x46c36086910532 0x13ec029879f049a 0x3b444c89ef04da)))))) (q (q (q (q (q (w 0xd8c0e0889101ee 0x1fac031854f0b46 0x21bc219877f00f2 0x1cda029c0e1003a) (w 0x14dc0e884170842 0x3b63d2801d0fd6 0x18c21d8a091131 0x10cc03c843d0f76)) (q (w 0x1b12029c053003a 0xd8c13588a505da 0x3b207bc54f0b46 0x38407b806300f2) (w 0x3b600e805310de 0x197c28080e91569 0x1adc1cf88a50ae2 0x10841b182b50706))) (q (q (w 0x3b422c84510e6e 0x1e4031854f0b46 0x14c43780e101ee 0x162c4ee40ed803a) (w 0xb2c10e826d156a 0xe7c45f839702ba 0xd8c15a83830d6e 0x3de2d1889904d6)) (q (w 0x384029801d0a9e 0x114428f87368237 0x108c12f88bb08b2 0x152a0b7c7eb02fe) (w 0x22442828525039a 0xec41b82eb0f4a 0x2f405d832108b2 0x105c21080d50e6e)))) (q (q (q (w 0x190c322853d07ea 0x5ac0ae813b043a 0x1af4328866502a2 0xd8c15a83830d82) (w 0x171c070883f0b46 0x1fac0bf81910302 0x153c12680a10146 0x3b40b7879f01fe)) (q (w 0x18c18687bb00f2 0xee00e886f0236 0x1622050c24b01a5 0x2ee237839306f2) (w 0x1eec1aa80a10059 0x47408984790eb6 0x9cc3cf883f01fa 0x22941cf86d91132))) (q (q (w 0x153c00e80bb04d6 0x14044cb88908143 0x76407740d387ea 0x20e4069853c81ab) (w 0x8740c082650bde 0x1d6c0ae817f156a 0x1fac05d80fd023a 0x2842e38079003a)) (q (w 0x4344c040a180c6 0x2843cf8979080a 0x1dfc2a7801d06c6 0x28601d8053003a) (w 0x44c3dd82030059 0x162444c82730f3e 0x3861c9837901a7 0x3b600e854f08de))))) (q (q (q (q (w 0xc410c81810515 0xfd42f885870b96 0xb413b823f13ea 0x2ec07e81130f76) (w 0x2264139879f01da 0x1fac031854f0b46 0x178a076c079003a 0x23d2077c2e907ea)) (q (w 0x22440ec83550406 0x5fc0c8826f01de 0x1d6c3dd80a30c82 0x2ec07e811d0226) (w 0x23c04c809b0f3e 0x20fc031854f06c6 0x23e076801d0fd6 0x1fac0bf85190155))) (q (q (w 0x3b403c8063003a 0x15441fa8a148137 0x1b7c47481510702 0x7641aa84790db6) (w 0x4043cf811d0eb6 0x22442d188e30f76 0x23c04d80bb01fa 0x153c00e836301da)) (q (w 0xec050807900c6 0xee00e877f00a6 0x23e53385830c05 0x108439b8537014d) (w 0x5fc28e85ed082e 0xc204dc8990b8e 0x1444532808f0282 0x23e2fb809e8063)))) (q (q (q (w 0x1cdc1ab852f0ac5 0x144401884170842 0x743f5808f09d2 0x7443787eb0136) (w 0x18c01d887b00f2 0xe4c1a14031803a 0xd240d78678811f 0x224428e8727031e)) (q (w 0x240c2fa85bb0b96 0x26e3f5883f0be2 0x26c1fa80d30129 0x10dc11f824b0482) (w 0x1eec084802d04ee 0x16a4139879f011e 0x168c1c983790bee 0x21ec03c80630a9e))) (q (q (w 0x1dfc018846f0076 0x9940bf408f803a 0x13ec14440958fd6 0x23ec2f8851d0836) (w 0x1fac47185c7012a 0x254080879e812b 0x23c44c88e30f76 0x18c2a783630726)) (q (w 0x7401d887b00f2 0x88c029803108de 0x1fcc1ce40318a9e 0x67a029c6190077) (w 0x23e1c980798fce 0x18641c98081033d 0x263a031c03100c6 0x13ac33740958222))))))) (q (q (q (q (q (q (w 0x18c3b480308137 0x27e14a855080c7 0x28609686030fcd 0x196a024c0490f29) (w 0xad432f40a386c6 0x1cda05dc8750157 0x14a442340d387d6 0x21ec263889081db)) (q (w 0x406113802081df 0x11ca08dc5390975 0x3ac08d416b8db6 0x14bc46a40eb831e) (w 0x34c309411b8a5a 0x145c27384fb0a66 0x1fac47d85f10a32 0x139a069c61b0b8e))) (q (q (w 0x68c254416f8aa6 0x14640b7414f829e 0x172c0e7818e82df 0xb8c40b41b18b06) (w 0x20841108808836f 0x125a0e6c46d0373 0x172c31b40dd81ba 0x146c21585ec83a3)) (q (w 0x776189874e83b7 0x126c2f881d10be9 0x89e119826683a3 0x19220eec1dd0bd9) (w 0x99e1a3832b0a4e 0x9be247859f0ce1 0xa1c4c284b111c1 0x22a420388c884e7)))) (q (q (q (w 0x257c36d83f502d2 0x1eac08480f30332 0x2064466859f04e6 0xd3c49584dd08b6) (w 0x207c26a85d306c6 0x1fd40db88250c32 0x20ca0b4c1cd0172 0x924294850704e2)) (q (w 0x22fc0a886db0116 0x1adc35e88e90d52 0x28c137840107ee 0x99c2d4880f1036) (w 0xd3c21d81d709aa 0x9be3e380dc8333 0x9c436888790d35 0x9bc05681910082))) (q (q (w 0x10ec2d4880f1036 0xa4407d426f8ed6 0xd3c04580830e1e 0x1dac089826e8107) (w 0x257c02285d88117 0x22c3d5810903c2 0x10041fb878d0d52 0x23340518199080a)) (q (w 0x20c292837f1032 0xd8c21d834f0452 0x1354133880f1036 0x5a40db881f03ae) (w 0x22e0e680b90fea 0x6e2051c5390c7d 0xfc416d40fb8116 0x25d411e8087810e))))) (q (q (q (q (w 0x131c158416983ee 0x6de2c888b08333 0xd9a050c1330141 0x11942a341cd8542) (w 0x8f62c882d483c3 0x57a002c0350009 0x164c4f0415f806a 0x3162cc80c484df)) (q (w 0x2782057c259015d 0x274c0f942598b32 0x12626a804883e7 0x5ba09eca430279) (w 0xa8c0d5416f8ab2 0x95e2ce82568357 0x74a139c1810a69 0x13c418541d389e2))) (q (q (w 0xa264e984fe84ff 0x2b2145c59f0575 0x28444134115822a 0x7d4003864c852b) (w 0x17cc2c6838f094a 0x84c214820d0b0e 0x189c0ff41f584c6 0x6ae27a81aa83ff)) (q (w 0x11a0c3c18704e5 0x13408a40478b32 0x22543f381e6809b 0x1efc34883d8822b) (w 0xe0c4e8826d0d82 0xe642cf84fd042e 0x21fc3f987a31416 0x79a131c23f03e2)))) (q (q (q (w 0x4540eb8263076a 0x248c23681fb122a 0xd3c292870a822b 0x75c086837f080a) (w 0x16c3d1887309aa 0x13742d9892b0c4e 0x16e49185d3022a 0x16c40687c303cd)) (q (w 0x10b202dc08b06c6 0x17dc1444115856a 0x2ea02dc08b00b6 0x2ee03184f109ea) (w 0x206a131ca2300c5 0x131c03142738446 0x98a150c88d112a 0x1aec150892b0986))) (q (q (w 0xad42cf81150d7a 0x21d4031426386c6 0x18644958a030986 0x16c3d682630076) (w 0x130c27580ba8077 0x189403c40bb86c6 0x2ec1c984c70b66 0x1f740cf40798bee)) (q (w 0x67a05dc5f70726 0x2ec0fec1fd001a 0x1e62fb80790726 0x13d405581fd10e9) (w 0xe4c03c806309e2 0x207a03cc5f706c6 0x1e401d40ab88da 0x87a01dc3b300b6)))))) (q (q (q (q (q (w 0x199c410405b8b0e 0x198c44840798076 0x372131c4c3098e 0x98c43d848d0aca) (w 0xc426180790fd6 0x1e601d888501f6 0x112c07d80f71041 0xec03c87bb1132)) (q (w 0xec0e080fa80f3 0x1bc0e2890c81ef 0x29c164840f0a76 0xe4c03c887b01ee) (w 0x1fa03cc03b01f6 0x15940bf40f78fd6 0x2244263887b091a 0x3de26187eb01ee))) (q (q (w 0xe4c07d803100f2 0x1dfa03cc03b110a 0xa2403c42638452 0x5ec4a780268543) (w 0x12340a28027818e 0x5ee26184c710f6 0x1fac069812509cd 0x292a069ca2b0c36)) (q (w 0x52c202887b0b3e 0x10f408489a70f3e 0x150c3dd82611246 0xb8c43781f111ce) (w 0x1e401d87eb06c6 0x34c44841258542 0xa84092803102f6 0xec442837900f2)))) (q (q (q (w 0x43c3b0403b8766 0xa240454079821a 0x98c404408b8766 0x4961d880fa81a7) (w 0x9dc13c81cb0531 0x22fc01980050c86 0x1b644a288d30d22 0x434202823f0dca)) (q (w 0x83404b808d12d6 0xd8c49181f10f3e 0x10ec41f88850076 0x34c09280a90762) (w 0x2024437889904d6 0x96c4f840338116 0x3ec4e981e68117 0x63a046c0330762))) (q (q (w 0x13ec24681690dc6 0x63c27d86e2812f 0x22e0f8808b0c96 0xcc3f583b101f6) (w 0x1f640f3408d811a 0xcc07d808d10de 0x822019c2e30766 0x153c046c4c714ea)) (q (w 0x18a069c0330076 0x34c0498779011a 0xde41c9865d07c6 0xe4c04d80330076) (w 0x153a046c03306f2 0x189c0198093151a 0x18a04dc03b011a 0x189c04d8779151a))))) (q (q (q (q (w 0x2361d98033011a 0x14e01980530ed1 0x23a04dc7690065 0xe4c0fe408f8bee) (w 0x2ec02985f70066 0x14c019808f098e 0x2842047c09b0c4a 0x220421d834f065e)) (q (w 0x18c27884f310d6 0x14c019808f0b52 0x234536809b0c4a 0x24ac14440538766) (w 0x14e01984e500a6 0x21bc04980e10efd 0x23627e813c80c7 0x23e02981c10065))) (q (q (w 0x3ac12e81f7012d 0x2643cf80630b8e 0xec1bc83931042 0x21ec24685650fd6) (w 0x130c0478891098e 0x14c44280330062 0xde4047889102f6 0x14c44280330062)) (q (w 0x103c29d806e80c7 0x3dc41782c9014e 0x23c44884c710f6 0x1dfc04c879f023e) (w 0x221401880630126 0x20841c9803b0066 0x6fc019403180a6 0x1db4018c3b30062)))) (q (q (q (w 0x87c13686008067 0x12f425f858b0a4a 0xe7c45f82b30596 0x20d400e403b8876) (w 0x14e01882250062 0x18e29f80a101cd 0xca029c0530066 0x63a029c053037e)) (q (w 0x1f7a047c4fd13f2 0x24e018801d00a6 0x85c2c581f701d5 0x103a04bc15d09f6) (w 0x134440f409b838a 0xc400e82250177 0x1234013405380a6 0xc400e84c306f2))) (q (q (w 0xcc0498053028a 0x2e423e8020804f 0xce1b889128063 0x14e2e387471175) (w 0x12d2049c94101b9 0x2060ae840d0102 0x34e20c84250e6d 0x2084040c0810ed1)) (q (w 0x38601883930446 0xc6a075c2251025 0x38207bc48d028e 0x22d410f40e18292) (w 0x229c2fd826d0a4a 0x22fc21d803b0af2 0xaac15388f08077 0x26e04d80a681f7)))))))) (q (q (q (q (q (q (w 0x4961218251106d 0xdac1b48199136d 0xe7c21d832b0736 0x13e0278068827b) (w 0x3840a480810efd 0x207a034c3930062 0x1dbc45c40e189c6 0x51e21489130722)) (q (w 0xbfc00780130549 0xea0b4c2c3057e 0x138c01dc5a902ba 0x1064212856682f7) (w 0x70635583968333 0xb5c2608341007d 0x229c0e086008397 0x107c49a838a8383))) (q (q (w 0x7b20fec15d07b6 0x7f417141ed848e 0x21ba104c06903fb 0x205a104c209044a) (w 0x7f6034820903fa 0xf740ff831f102d 0x21520fec06903fa 0x29b401381fd01d6)) (q (w 0x1a401381fd109a 0x161c4df85ee81d7 0x13ec24541fd8426 0x94617f82a88413) (w 0x82212ec7cf011d 0xae436842098f8e 0x6d42954045808a 0x14c10441b58bf6)))) (q (q (q (w 0x1e12029c8250c36 0x14a104c74314d6 0x22bc07d405382f6 0x2340ef84e3156e) (w 0x1db402987e313a6 0xeec23a83f5044a 0x23413e829c80a7 0x16b4418859313a6)) (q (w 0x1db42d380530e32 0x14e1dd847906a2 0x14c3b681bf103d 0x8941dd8479069e) (w 0x16b40df883080a7 0x169c02986dd125e 0x1d2a029c76d0776 0x8240fa87ab14d6))) (q (q (w 0x5ee0868111044a 0x14e3b680530212 0x207a050c0a100fd 0xe7c2c04209905a) (w 0xd3c2b684790db2 0x894031820900ca 0x14c3b683bb0b4e 0x14c0bd810900a7)) (q (w 0x13cc1d340538eda 0x1e9c046406389e2 0x6c15e408d8f56 0x61a00dc2e705c2) (w 0x238c3d5808d03e2 0x14c219843d044a 0x1fcc073408d8eda 0x6042c3853c81cf))))) (q (q (q (q (w 0x57406e8ab5043a 0x18cc1a787d707ea 0x1fcc2c980e7112a 0xe4c04687b310fe) (w 0xeec23785a70b56 0x376029843b0eda 0xc1c00d869302f9 0x1c8c35187d705c2)) (q (w 0x39e2d383bb0b5a 0xe4c21d87f300fd 0x39c1a7889482f7 0x2a401a802702f6) (w 0x10ec094888d091e 0x165c416882481cf 0x1db406e808d01ce 0x1d7a06ec0530876))) (q (q (w 0x2343d9811114d6 0x14c21d876d0726 0xbf43b5405381ba 0x14e1168053044a) (w 0x6fc02982251069 0x14fc050808d8eda 0x26a050c76d0726 0x1bc006890d09f6)) (q (w 0xb2424683390aca 0x130c050808d014e 0x14e1c9876d00a6 0x2363f984ff1049) (w 0x1db411281bf102d 0x3aa050c2e300a6 0x62412e405380a6 0x6fc02940dd831a)))) (q (q (q (w 0x17a40a740538142 0x39e1dc886e8143 0x2e441080f909fd 0x226207cc0530fd6) (w 0x22e02987eb0116 0x22e04585f70c65 0x2f405f82cf0009 0x170c1fd83e9128a)) (q (w 0x6e2002c43b06d2 0x22e07c80530116 0x186c05c82891041 0x22e02980f90116) (w 0x1d9c0f340bd88da 0x2fe01082290f06 0x22c2a6808b00d2 0x1a41ee814681f3))) (q (q (w 0x153403441298d96 0x10940fe41478116 0x23d20a7c6e1041a 0xd3c0eb84fd1332) (w 0x84114877d0ece 0xebc0a7823f03e2 0x153403c843b0b6a 0x2f407c81470252)) (q (w 0x15343ba40f98116 0x22c07c87ff0452 0xac2f5839081f3 0x48c1ee820f041a) (w 0x2e43ba881703e2 0x27ea015c7ff0452 0x8342c6838d14f2 0x83a091c3dd0426)))))) (q (q (q (q (q (w 0xe2c1c8858d0946 0xf7409182610bd6 0x22c01580f88247 0x4a611486f48057) (w 0x7c410b816109d9 0x9220a3c26d00d2 0x22fc0a8893304fe 0x14a412186d90dbe)) (q (w 0x20c13388f508f2 0x10ec1dc81d7069e 0x1df43bb87610b52 0x8a405f89b5006a) (w 0x7d403c81470042 0x9c414c407980d2 0x141400286a9024a 0x114124813d0a0e))) (q (q (w 0x1a44454895d02a2 0x1b6c36c86dd0dbe 0xd408684790dca 0x99c1a7843b0b52) (w 0x1c4a002c3b903ae 0xe442c68a7d1506 0x1e3421489130066 0xee40418529000a)) (q (w 0x206440d843b03ae 0x26d409188250156 0x186401080b90d3e 0xac03c83dd0152) (w 0x1604580bd01f2 0xb8c002402b83fe 0x131c15a8a44800b 0x89417e881a8067)))) (q (q (q (w 0x22041a7806280f3 0x139420685b280c7 0x20c11088028107 0x1f8432585428117) (w 0x22c44640bd83e2 0x22c05e881a8117 0x1e4442408b911a 0x200a045c08b00f3)) (q (w 0x5bc29040bd8452 0x28f418e84a1034e 0x2fe2d9850b134e 0x22b427884f71349) (w 0x48e1eb88c681f3 0x1802031c4c300c5 0x874192826d0866 0x180421988c2824b))) (q (q (w 0x2e440d413d89e6 0x49409e826d113e 0x18c38288bf09ca 0x29b453a886b0b6e) (w 0x1842031c3d709e6 0xad4427413d87ae 0x21d41b685991446 0x22a426186c30d72)) (q (w 0x16dc27986010e72 0x4f410a826d07ae 0xeaa09ec0631112 0xf5c09e8433128e) (w 0x49407c8738827b 0x4f410d81f11036 0x13cc1eb80631112 0x6fc05e406380f2))))) (q (q (q (q (w 0x18c3bc82730ef2 0x1432031c85d0116 0x102c02340798612 0xd7c2ad85b8808f) (w 0x105c2f682f105ee 0x8b43b8408b8b92 0x3e61168772817b 0x55c0ba88a91441)) (q (w 0x1694534876d0e36 0x157c2ad849f10ce 0x1f3c04785ed0a02 0x132c15a8225102a) (w 0x299c55387d510b6 0xbc417b812106be 0x105c24284830b92 0x3e2047c595004e))) (q (q (w 0x23e0478aa7004e 0xb8a045c35b0115 0x6a404585211406 0x2a9c43185f10bda) (w 0x105c24185c905e2 0x1522045c08f004e 0x89440980dd1236 0x484266835f0fa2)) (q (w 0x12142e482f105ee 0x23e04584170906 0x2f406ec36f13a9 0x772047c08b011e) (w 0x120c2d8855b150e 0x23c06e88550bda 0x22e04584170b92 0x23e40980271029)))) (q (q (w 0x2f602980270d69 0x376516802700b9 0x1782045c44f0115 0x12e207cc5dd0ad6) (w 0x2ca092c53705a6 0xcfc036413d82e2 0xe8c09e406d81e2 0x13e4028815b007e)) (q (w 0x7dc4a080df00da 0xfe10e81bb0436 0xa9c09e80551581 0x13e40fc89410746) (w 0xfc10d81f7043a 0x7f 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1139536064345866327),(5,119860593524869),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(11,1121527164670066785),(13,6653432566578965880630885573296198),(14,66527433515093),(16,1376296),(17,66498889919009148548358277),(18,1044931881915957381),(19,16979255381),(20,13577375657532561621039),(21,9335174022962869502039),(22,572010483016966175),(24,12080971928),(25,126035128889805808591372373),(26,548888),(28,972870438983245969),(29,124830150925638826044620887),(30,139104932995301),(31,67405547439780915565609113),(34,812122821762991257834181959685),(35,309519165702428382434689286173),(36,12101573067494434086929),(37,99136086627472197265522758),(38,716158662683533447),(39,7305671852796144656519),(41,139102516093015),(44,136903493230745),(45,16845881510),(46,981901280825409620),(47,11806425148020893155345),(49,876630),(50,36574359997423613681319968),(51,127555161366691),(52,12080840791),(53,106390084249006641368006681),(55,117661570228358),(56,1044961022799618212),(58,136904768757913),(60,13429734148748914237484),(61,139104932864215),(63,132505513828514),(64,16711860393),(65,17114800297),(66,2535603292888878138225496202870864),(67,117661972979867),(69,9445872500154771898583),(70,17046683700),(71,1139528367697461300),(72,35062427820024499074736153),(73,1409183),(74,12987016787982040104977),(75,1148545459872407714),(77,1144046262116933801),(79,111225344855152482161500193),(80,636377653311096785366848798888),(81,140203303674031),(82,1044959372793684103),(83,15973785769),(85,1139547607002906676),(87,77075699505508196780597405),(88,123709554925721),(92,1376309),(93,1080962874736451636),(94,9334710100518767632471),(95,9445881522749202407586),(96,1008926177124515936),(97,534854476883373740126638669841),(98,107599010140684363212816420),(99,125907236200617),(100,16040476847),(103,999917878961782916),(105,9335169515514951745656),(106,13577312604388730871825),(107,896314193254432900),(108,38388006850629059836379167),(109,725163654659670032),(110,9335034403677772824780),(111,837766848812695697),(112,1049437680566140980),(113,139650124464168),(114,684627416702812281),(115,1117015860943986775),(116,1153060608667254963),(117,139100301295703),(118,21103786620225480697445307646606786604),(119,1117024664285020265),(121,12986944725439730024479),(122,118761685950662),(123,1044961021926908037),(124,1711436585126035516),(125,8560050447608498405508),(128,11275280437),(131,15570878633),(133,940942028867007175288410374204),(138,12544240882069076066324),(140,99135754550050072937676868),(141,1085498916467212414),(145,1148557009912258713),(146,1148545463496663247),(147,139103322169557),(148,684627416702812201),(149,633901773527669423098173849757),(155,123709554942105),(156,1393940870584360860621218334683927534438301740),(164,12080840825),(168,3481969),(169,1026915284316102788),(170,2535603292888472296343975930331168),(172,132504440135849),(173,1044928033289609351),(175,15717068780757343856017412),(180,1031444175731146949),(181,15348127970173423124560),(182,63145550647122476797166260155119534116),(190,119687567288493311217205314),(191,140199276650658),(194,136903627374745),(197,17046683769),(199,102266259734690),(201,94569342714015),(202,77380661434362018496241826),(204,9335047913926496256052),(207,1144051208912445602),(213,3689794720588882346055),(216,9335183037310224924834),(217,54708505568580830420017237),(218,7748786679091591310113872567451711),(219,14020097521899533074524),(223,1482921),(224,63477573942413254666952139614689353790),(229,1017927326380392583),(230,32039670540121858879045636),(231,132506722255023),(232,77380587539282836839481501),(233,309519165997544756919495245870),(234,1843241),(237,9445872513899338244253),(240,77078356138419626764943519),(244,8560104494653659881605),(245,117108659953811),(246,9372026958370261155984),(249,99517480640669),(255,139104932864213),(275,860291444757594268),(282,16712081633),(283,1017928977191755954),(284,17181909233),(286,13872514559911377379416),(291,139650795937950),(296,65894242622850078675615876),(299,309521886043736398337828888605),(300,14020088513050473963612),(303,9408979012007554154658),(308,127558718374054),(309,139654620700759),(311,114852565098913881561800796),(317,8117414164280642871441),(320,34155881083313711586361373),(324,2080949),(325,7221379649562506723196548432937037),(326,14020088509751603486811),(327,4686035998007800537158),(329,1482916),(330,945824577910340334819348168748),(331,12544240884268098887705),(333,80273342496835),(335,314474552895283167754157989920),(338,887298196832829572),(339,896305396087570564),(340,950348591616016516),(341,124804368744580),(354,116561924366468),(355,125358017388676),(356,15369552041),(360,1468220762757849094),(365,981902380739747986),(366,15973810342),(367,1148549310981922950),(369,1843368),(375,923326993851793540),(377,990910679572619397),(378,932334193106534532),(381,986377388634980484),(384,126034354072504369630814285),(391,2576168112700238546999185020272672),(394,594278926303732231058777817224),(395,121510263562372),(396,76473265944715673285705885),(397,8560320698775009263749),(398,1148557009912176828),(402,122060287959206),(405,15237582624165078949967),(406,1148557008301703358),(408,3579060210201847570461),(411,14020097521899197530172),(413,139648178307125),(421,12987079847173117673559),(422,1139540462862303411),(434,102762974748767778006278212),(442,1720444882952634419),(443,1144046262788145326),(445,1873559573903409177),(447,136905171443809),(450,118761685827731),(451,881516070503235678486193799188),(463,3383639),(464,19275915559573569943653939897115901988),(475,17114800369),(481,972895730300952708),(482,54708505568580830419976277),(483,136904567431383),(486,136904097587413),(498,981897982155915292),(503,1017933926738911410),(505,1139531116677685405),(510,810745797917704222),(511,619027450555899340452879679642),(521,17114243244),(522,1044959372726550662),(546,12986944727638820446239),(547,2535600813381616266739538607964192),(548,1044959370310631559),(550,123155503644725),(563,434217),(566,16980582641),(571,127558517047431),(576,17181909221),(580,12544240884268300673106),(584,1148557009912299708),(587,1556652),(589,1139514621251829917),(617,981897982155882520),(620,76171182117838041390874820),(636,105015844151461),(637,140200551743650),(638,1139514621721690274),(639,17047134370),(647,13429788193594314162220),(657,1135039063399170220),(664,1085495068713148582),(670,77380587633858430155210914),(672,314474552157359355011298205716),(674,140199679328418),(678,140754200207513),(686,945861454095482350678835994718),(688,9335178527112722612397),(691,981897982156111924),(692,4612194980717128228900),(698,977398225181523992),(706,140204713124069),(720,309521886338924840862032855069),(727,1585320401323098129),(743,124259512541371),(744,13356122247),(768,1720444884026638398),(770,5213210682848442147901098020618372),(771,136905037226180),(796,12987052816779059044381),(797,14352044320389790793794),(798,1144046262788087982),(799,130857454837935),(803,1556649),(805,12148162733),(807,1657393389933207569),(809,3449189),(811,8892375604550803234985),(812,1085493419445690537),(816,2353026940507877405003854155259986),(819,136349643374645),(823,9187523506980572004504),(826,14499618272979467206722),(827,14020088513050473963580),(828,1842030525603495980),(830,3416373),(832,1368104),(834,1032474637598514425730978979908),(840,3547457),(841,3252549),(842,3252551),(847,136904768659609),(848,3481929),(849,3514697),(855,80273342496875),(856,756685010740740136),(857,1026900988382969956),(858,954843394345042004),(865,16711983320),(867,35394955179117357827672437754220576856),(868,1121513419298078873),(871,1134987379439861884),(872,99136086640987944151187464),(875,1143994578694602878),(883,1080944183911415920),(884,963850593599782998),(886,841834289141892124979080306756),(887,38388007003775639376035900),(890,684627416702812184),(891,307042983687519092713074475052),(892,38388007003775639510253630),(896,1008886589873487968),(901,2292184663456931934276724996833312),(902,107598678058756990325923876),(904,124826092412252981700476978),(905,810728206269186100),(906,103065538353158300222816316),(907,657604719426961424),(911,2535603292889062655211326757535792),(917,117659019165721),(922,136904768676053),(923,1117012568181407864),(934,1139534415213011097),(946,69291181921210593498186680938554630212),(950,1376377),(967,9335097462319832539309),(980,16711876777),(982,139104932995241),(983,711649014467035166),(984,1458311),(994,1026940575633997924),(997,99135939067030406135652422),(998,1148557008368713906),(1012,981897982155816976),(1020,98966516506685),(1022,136903627448473),(1044,77380144799411771899838671),(1048,125356406153333),(1050,1026919679208005684),(1052,1148550408144494758),(1056,1116972980930379896),(1060,626473226892672726680956543029),(1102,12987016787981905428505),(1103,1556661),(1108,3416421),(1110,3416445),(1111,1044931881915850887),(1118,12544308438262644121620),(1119,3383679),(1122,2535603292889062664220725840937040),(1123,140204713124056),(1126,1026919676791791668),(1127,3449175),(1131,314470019017617729175188652064),(1134,8892375604550803300525),(1135,65288635654557348558962718),(1136,17114120351),(1138,125906229543045),(1139,17114218655),(1140,3416405),(1142,9335137996365948010692),(1144,127558517047465),(1145,3514721),(1146,240188780625111996147993804832),(1147,3449173),(1150,87971199066245),(1151,4103816276144165773997616754870209056508084256),(1155,11946762375),(1156,2292179711696774792755625400336416),(1157,120960776331477),(1159,9445872513898734067869),(1162,1540277),(1164,9445872508950931939516),(1165,1482927),(1169,16980025501),(1170,1873531533873512480),(1171,2352999702199755993894608833871892),(1178,1728678),(1179,9335052421375286984858),(1180,77380587521269540660576461),(1184,163),(1185,136905372639385),(1189,954862083559333940),(1190,14093884498192559169598),(1191,9335097462319832735908),(1192,954846690396545048),(1193,116559507521589),(1198,3449161),(1199,257520848090868998546137546760),(1203,13577312605488242360361),(1205,12987079838376353505309),(1207,83571272818712),(1209,1585329197751697433),(1217,126035128867289459990429732),(1218,1153061709319880894),(1220,1148555905367113890),(1221,14020088513050675388461),(1222,11806488197315359408159),(1226,3121493),(1233,118211795779737),(1236,98967321215001),(1243,14610298737421724516418),(1245,34155881083315910609518624),(1246,118761685925983),(1248,8117414157133615865989),(1251,137454121820307),(1254,1482789),(1255,136904768675993),(1257,1482915),(1258,1139534415280120018),(1260,125906699329705),(1265,972894631594369157),(1269,14093884496545103724606),(1270,140754200223957),(1275,77078171589914098054824056),(1279,136903963369685),(1281,140754200338601),(1291,108312969494662),(1294,120960709206212),(1295,118761684983879),(1302,981902380337037398),(1305,115154464449364470646194244),(1306,1026939476592181380),(1309,118761685926095),(1315,118761685827750),(1318,14093884498194169970782),(1321,106389051190798420002734111),(1325,140754200223897),(1332,1693419988264484949),(1335,1482918),(1336,1148557009912316094),(1338,139104932995288),(1340,118761551708365),(1343,122060220833945),(1347,140754200338648),(1349,70126147164364328817426564),(1351,1139528917520195737),(1356,1657386792662138897),(1357,1121528813467664553),(1362,13872496543863466139736),(1368,1360019),(1370,1458345),(1371,1384595)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2570249 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcb2036c60d06ed 0x171c31940f188aa 0xe2209ec5f50be6 0xe920a3c169083a) (w 0x1ad20a7c2a70552 0x5be1fa8403143a 0x1d603a84e505c5 0x227c32584fb09fd)) (q (w 0x5d60f887d102e3 0x5ee0ba89531025 0x5d440987a912a5 0xf5c040817a82eb) (w 0x71416e417582ea 0x5ee0c08161092e 0x6062e085bf03a5 0x3ea0c3c3d31535))) (q (q (w 0x5740bb815b00aa 0x20c0cf4189956e 0x6e63958772831b 0x6ee09781330979) (w 0x776230845d0acd 0x79e40a8053011d 0x10520fac169058d 0x36099812f001a)) (q (w 0x1f1a08cc3070231 0x4b40988225041e 0x7f602181cc8263 0x124c1c883f501f1) (w 0x4b40384209855a 0x8a435840718266 0x4c609888408267 0xd3c201803302d5)))) (q (q (q (w 0x836116884082d7 0x392107c3d30749 0x83c10ac84107aa 0xe944a082a70552) (w 0x85e4a082a9054e 0xf5405b805705c5 0x40c08284d30e2e 0xbec10b84570f5e)) (q (w 0x3f44a082ef05ea 0x243c11287128207 0x27ac23985bb07ea 0x1c8c36788bf11e6) (w 0x134453486f90e32 0x1ad442085a5069e 0xf441eb86d70c66 0xea42198465075e))) (q (q (w 0x30415482a7075a 0x250417d82ef05ea 0x134c3d783e50a7e 0x3040878109021a) (w 0xbbc17a82fb0206 0x53a081c2911282 0xa9c22a820f042a 0x1c4a0a7c9410552)) (q (w 0x48c37a8223017e 0x182c29e40bf8c32 0x227c4d183ad085e 0x134c389891b1246) (w 0x2fc420822d044a 0xa9c15282fb0b8e 0x250415482ef05ea 0x6fc38940bf829e))))) (q (q (q (q (w 0x1812107c76d044a 0x1bd210ac5b503e2 0xf0c1eb82178446 0x8fc4ec42438172) (w 0x22b401985db0f8a 0x22742cd86b10db6 0x16ec37a86b50452 0x163c1d783d7079e)) (q (w 0xaa415581f1042a 0x1c4c152816f0206 0x30405f86cf0486 0x83c39b82a7029e) (w 0x250417782fb05ea 0x53e1df816a817f 0x21020b5c1f10f99 0x139407d416f844a))) (q (q (w 0x4ce09982159282 0x16540324243841a 0x30442086b50b4a 0x40c1ea83d707a2) (w 0x90c26980bf0dae 0x250417d82f505de 0xaa415383a880cb 0x194081c941017f)) (q (w 0xa9c1d640658866 0x250403282498552 0x12e40e1837680cb 0xf3c1c6425d897a) (w 0x98e1d7838c84c3 0x1ac2133c1d50d61 0x131c26a87c5018e 0xbbc17a82a505f6)))) (q (q (q (w 0x85413340c79282 0x1b2409986f484cf 0x4ce4a082a50552 0x140428186070f89) (w 0x192c1bf815284e3 0xd3c46285250526 0x54e0f8859b0806 0x9c40a982670181)) (q (w 0xaac0f8858f0b76 0x85406382a9054a 0x4cc06e86cf0d6a 0xbd417782fb00ca) (w 0x16403440c79282 0x31c11087128267 0x1bd2063c2150d62 0x8bc42041538486))) (q (q (w 0x12e40ae84ee842b 0xa341cb422f8982 0xf6c1c8424386d2 0x99e1fa83f90182) (w 0x11ca138c3db0719 0x9c4060834f086a 0x1ad415482a504ce 0x1c8c47984d1003a)) (q (w 0x169c05e86cf047a 0xbd40328a2d077a 0x21044a082fb05de 0x1c4a133c153018e) (w 0x6bc0c7814b0202 0x8c42c781d30b9a 0x6ac38884df03de 0x12b4349801b072a)))))) (q (q (q (q (q (w 0x1b5c21c817d09b2 0x11cc3e285010a12 0x9bc2ed85d70696 0xa6c35782ab0a7e) (w 0x742c882a9054a 0x1c6c456871909a2 0x8f439188f30d46 0xef42d380bd0d9e)) (q (w 0xbbc17a8065145a 0x31c420894105f6 0xe3a00dc34f04ce 0xa9400d810187ea) (w 0x134400e86b50552 0xbbc17a8065145a 0x31c420894105f6 0x6c13880c08037))) (q (q (w 0x7435a82a9054a 0xbd40328a2d09a2 0x21044a082fb05de 0x5ba00dc153018e) (w 0x175404f416f818e 0x12b40a580ae813f 0x140c0c087c5035e 0x1ebc04f80f90a02)) (q (w 0x11ec2398439087a 0xf6c0608431069e 0x5bc389838d071e 0xaa4152829b0556) (w 0x22b4268801d0d6a 0x54439188f30e36 0xef42d3823d0e42 0x6c2de86d702a6)))) (q (q (q (w 0x31c42080bd0d9e 0xbbc17a8065145a 0x1ad4080894105f6 0x31c42084d1003a) (w 0xbbc1548065145a 0x250417d82a505ea 0x15dc2b586608037 0x7c4483409f8af2)) (q (w 0x16602c8898815f 0x1ce03e833500e5 0x2e205ec513094d 0xdb4130405980b2) (w 0x23402c833a818f 0x8ec10f405990b2 0x7e44e3815d031e 0x287c239408d839e))) (q (q (w 0x62c02c40f985c2 0x406156838c80b3 0x54e411861913d9 0x1a20b7c8c71045) (w 0x54c40a816f07ba 0x5be501803082a7 0x23a0bec5851045 0x606411815300f6)) (q (w 0x126c1fa876506f5 0x62e30c85c70a7a 0x131c0c580910f19 0x167c3e3881f069e) (w 0x2334091876b1032 0x23c4a5817d1026 0x60440b81531046 0x24641187ad050a))))) (q (q (q (q (w 0x23c11481230ed5 0x2443fa882302a6 0x48e0e1821c8123 0x23a436d89730155) (w 0x126c3c68405052e 0x1f1c52d876b0246 0x2614409817d1032 0x186453881dd063a)) (q (w 0x23c04880f1102e 0x1a7a048c82302a6 0xe4c047806909ba 0x4cc01540699046) (w 0x208c1c9808f00d2 0x5ec31e82dc8057 0x13940ae810700d3 0x2ae411846d0122))) (q (q (w 0x6644ff40f19352 0x1dac1eb836d1476 0xac40a882301e2 0x4ce0fe86d08247) (w 0x233414080450a0a 0x149c4ae837f1032 0x1c2c48486dd0a4a 0x13541a781d708f6)) (q (w 0x252c2028a75103e 0xf5c08681231026 0x206c3c680f10ed6 0x205404888251046) (w 0x48e05587f50056 0x206c46681330911 0x11626a8819008a 0x3c4099ca8f0ed5)))) (q (q (q (w 0x141402280f19026 0x23a44ae837f1032 0x1b6c36e85250a4e 0x208c23d870b1212) (w 0xac40a8091104a 0x2ac3fa84d50246 0x1120a9c81f069e 0x1b6c47486850a0a)) (q (w 0x20641a784d501f2 0xd844de4045919a 0x23a436f848908e6 0x2064022869d0d42) (w 0x2094292852706fe 0x1fd401588150122 0x8a022c34f0156 0x137406780a10bce))) (q (q (w 0x10cc5438607091a 0x3e423982ad119a 0x1c24387895d11e6 0x2a3c409804512ce) (w 0x3f4087876b07ae 0x205441187c702a6 0xd3c26a81230056 0x2ac3fa881f03ae)) (q (w 0x2861eb86c2808b 0x1d2c020811d0169 0x204c46680490da2 0xc41eb8a8f0142) (w 0x208c4b3870912ba 0x1354091802b102a 0x12605587f5069e 0x12c368804305a1))))))) (q (q (q (q (q (q (w 0x1daa021c34f09aa 0x205407e810f030a 0x8c06740a18056 0xc411f83d70226) (w 0x110c2fc87ab0532 0x1a4436f84790866 0x8e3e386a50d42 0x233433a86970085)) (q (w 0x206c40783f70802 0x28401180f11032 0x124292852706fe 0x2094411804507ea) (w 0x48c01588150122 0x1fd440f81d7069e 0x4cc4a540238156 0x11b401140438796))) (q (q (w 0xac40a81230086 0x1ec41140239046 0x23a015c023102e 0x205c411802b03fe) (w 0x15cc1be40238046 0x23a445f82ad0aba 0x140436d86d90c0e 0x53c04284731032)) (q (w 0x8c2de84030b36 0x59c38f402b869e 0x13542018569013e 0x10e2818599069e) (w 0xae409894b0055 0x122412c857d1465 0x20644668503098e 0x51c2b340458b36)))) (q (q (q (w 0x1c4c32b808c8093 0x1fd426180a501ee 0x1234268881f09ae 0x204a03dc7c7106a) (w 0xf541ed8815003a 0x2363d487f4810b 0x522047c22d1041 0x15542f8409194fe)) (q (w 0x118c2b340a18be6 0x1db441040a588be 0x29605283aa8157 0x19e2067c2af0dd9) (w 0x18042fd85c504ea 0xd1437d82e10652 0x203c37b850f087e 0xf242d2853f1036))) (q (q (w 0x3c62e980231042 0xb8421982cb0759 0x1004180836108e6 0x12540cb80f10516) (w 0x22fc45481e70e1a 0x1c8c47986a30e32 0x16b438d88e906ca 0x20841e484cb0b4a)) (q (w 0x17fa078c5d30046 0xb441708471036a 0x1a5437e809d0006 0x18ec4db86750caa) (w 0x17ec19482e08007 0xb9204ec43f068a 0x1a54000801905a2 0x101404e89b70006))))) (q (q (q (q (w 0x15f40678489022a 0x23341b280f10aee 0x79c1c9881b101e 0x22fc38d88e90a7e) (w 0x16b439186a30e32 0x20c440c84cb0b4a 0x174c01188210792 0x10741798a348003)) (q (w 0x114c22780490ace 0xe1e8836d14fe 0x1eac0cc84630121 0xb2c08082e48033) (w 0x1041e8836d014a 0x12421387f88093 0x1bbc2d687230d46 0x1eac1fa807b0792))) (q (q (w 0xf441bc839311be 0x6600c88230b22 0x109c08487f9088d 0xfac0cc85671046) (w 0x29fc1c282d30866 0xf2403d83d107ea 0xf441b687130716 0xf4401b80f48093)) (q (w 0x1ec4f1804880f7 0x205a024c3d106da 0x242a024c0490006 0x169400188170032) (w 0xde41c9804911be 0xfac0fa400387a2 0x28ec4ff80c714f2 0xc41083cd13c6)))) (q (q (q (w 0x2ca001c3d106da 0xcda001c00307a2 0xfd44ff40198b22 0x126001876b011e) (w 0x42a03dc34514a5 0xdda048c8a9115a 0x52c149409d838a 0x90c09c40a58826)) (q (w 0x16442d381b70032 0x1c641cf871b115a 0x31e08685a08033 0x52c25481a90415) (w 0x18fc0e2821e819f 0x8cc48a40f182c2 0x33c0c740f5913e 0x440f8848d02c2))) (q (q (w 0x3240c740f781ea 0x3d407b84bb019e 0x460f8848d0022 0x12f412e816305e9) (w 0x7c424688e501ae 0xa3c38040c98022 0x1ad437486cf0dae 0x63c16d823681eb)) (q (w 0x1bc28a82f70422 0x1e003814d0952 0x7c447287b101e9 0xc5c25340f58022) (w 0x13f428881b10142 0x12ec16b80f106ee 0x1e3c0f88163097a 0xa9425340a1891a)))))) (q (q (q (q (q (w 0x239406480a10a22 0x440f8848d1282 0x2102064c0f50143 0x58c47286b10456) (w 0x32416584bd0592 0x32600881f1091a 0x844291825b031d 0x12ac25482c1019e)) (q (w 0x58c153814d000e 0x12ec25c863f025e 0x1e00881f1091a 0x13ec04384fd07fd) (w 0x2843e685c70a72 0x1c0f8848d0f1e 0x12a40a682c4810f 0xb6c178852309b2))) (q (q (w 0x7c424689890b1e 0x1c29680870022 0x7c424680ce810f 0x12340b184488143) (w 0xb8c06440f583e2 0x97425385550b66 0x3ec15382f5054a 0x1c008848d01ea)) (q (w 0x7c447280a1010e 0x1e00681f101e2 0xdbc0b480bd001d 0x1bc10f823b0b1e) (w 0x23740c781f1096e 0x1c006848d039e 0xc6c152406f8a5e 0xef436340878956)))) (q (q (q (w 0x16cc367884109ae 0x16450b85110aaa 0xb24358852d06f2 0x21c0a682a90dd2) (w 0x4403784bd02c6 0x1c006848d03e2 0x58c0438a17094e 0x44246806f097a)) (q (w 0x21a02cc007001a 0x12e40b182a7029a 0x34008848d0976 0x6c373406f800e) (w 0x2f6043814d0037 0x87c31e80cf09f5 0x2f40b184bd01e2 0x3400881f1091a))) (q (q (w 0x1bc02c806f000e 0x15542d98214800f 0x268c25384b90dea 0x53450b86b1054e) (w 0x4404380bd028a 0x1664a0848d000e 0x148a037c2d908ed 0x12a4005825b0a5e)) (q (w 0xa9450b82c10422 0xb8c3804087891a 0x1c6c45681b70806 0x169435884d714d2) (w 0x155436785b31082 0xbbc373811b0a22 0x53428080650d6a 0xfbc04384ab094e))))) (q (q (q (q (w 0x6ec0b080a1031e 0x7c425e82c90972 0x1c03780590022 0x17942914065891a) (w 0x63c2c781610a62 0x84400583ef06e6 0x53425584a90582 0x440f880a1054e)) (q (w 0x194169848d00de 0x1c45454011800e 0x1640088009025a 0x1e246800700de) (w 0x2600384b314dd 0x137c26d822b100d 0x7c40b84007800e 0x16605282888023))) (q (q (w 0x2082032c6fb00f1 0x7440a4071810a 0x218a03cc8131042 0x13e2042c855004e) (w 0xc143e5408783ee 0x1c6c4568119036e 0x16942d687230d46 0xef407340a18b22)) (q (w 0x1b60e2806c814b 0xca038c07500e1 0xefc0214033877e 0x464e980108087) (w 0x1aca03ac4330491 0x2adc41a81e9015e 0x132c26182c902ba 0x132c0038776815f)))) (q (q (q (w 0x1e116814909a2 0x2adc0a185d10d65 0x130c41a81f10312 0x1fc40f40bd8996) (w 0x2bc26880bd0012 0xe4c4a08225000e 0x7ca003c2e3003a 0x1344449400982b2)) (q (w 0x2f6005801a815f 0x962064c45504bd 0x19640c740cf8b7a 0x202a073c58b03ee) (w 0x48401c40f18102 0x3c41e987a88073 0xe1a078c1d51016 0x86207ac8e91152))) (q (q (w 0x1c44b40f783f2 0x8b444b40f181e2 0x225c057801c81f3 0x7c406b8008815f) (w 0x8943d0882303d2 0x57455b86d912d6 0x130c1d887ef0076 0x225c07c8781003a)) (q (w 0x226c3b680f110e2 0x5fa004c0af112e 0x1b3c0ad88af0336 0x1fbc0c4403b8fde) (w 0x2adc01d40af8986 0x25c26180af027e 0x225c00e84c30fde 0x1db400480f90f02)))))))) (q (q (q (q (q (q (q (w 0x8a43c04009912e 0x240088022803b 0x20201dc80b0442 0x2601d80090726) (w 0x204a01dc5a514d1 0xb8c40b854d0086 0x25e0b280310046 0x16341dc80f307f9)) (q (w 0xf74479838b102a 0x204c38783f50092 0xd3c02185510e3e 0x15dc04b86310bee) (w 0x16642e984c90a7e 0xb8c40b80230a06 0x2be0b2803103ae 0x1eac473858d0719))) (q (q (w 0x12541dc82ad01e6 0xf7445488f3102a 0x204c383870f0006 0x13241a780430aa2) (w 0x75c40b85030b32 0x25c31880af0062 0x8c2e9816505c6 0x8ac41040438a7e)) (q (w 0x204a021c043012f 0x632024c4030092 0xe4c0ea87f50f8e 0x20540c382e2815f) (w 0xf1c40a40d7815e 0x265406740f1815e 0x11640c85bd008a 0x3c440c80430119)))) (q (q (q (w 0x205406b881f07a6 0x110c187408d815e 0x12401140af8212 0x1b6a024c08d102e) (w 0x2ba019c89d0066 0x137440c40af84ee 0x207c3d487f50086 0x11a06bc5b709c2)) (q (w 0x1c4a023c10d04aa 0x1e3402680f711fa 0x424086874b0f56 0x182438580fd0222) (w 0xebc240837f0a4a 0x35c1ee88130806 0x205c40f834f0046 0x75c26a8819011a))) (q (q (w 0x10e1db881f0086 0xdf41cd801f02bd 0x1cec47488cf117a 0x24c0c882950e72) (w 0xac16782cd0f56 0x10ec14780c7015e 0x2a41d785bd0b52 0x205c01184030b36)) (q (w 0xf744098363011a 0x7e06b83d7102a 0x10c3fa80831049 0x1fd200fc01f104a) (w 0x1dac3e38229031a 0xdf433c80648087 0x18042b982750912 0x22fc00b8525149a))))) (q (q (q (q (w 0x91412984e111d2 0x55440f86db0db2 0x206c015806b053e 0x205c08780d7075e) (w 0x16f4409859b011a 0x94389402b8046 0x5740c98ab103ca 0x13601884e10f8e)) (q (w 0xcc40f84e100de 0x1eac0118813021e 0xf3c024802b0886 0x23440b876b01ae) (w 0x110c02687aa8067 0xac046881700de 0x1dac06b83cf0092 0xae019881909ba))) (q (q (w 0x2064015863102dd 0x2342e988250066 0xc2011c0430046 0xc2011c0230106) (w 0x7c011858b156a 0x62011c08f003f 0x1c4c02782cb0142 0x1d2c08b81eb1382)) (q (w 0xfd411f87f90052 0x33c33b85030c9e 0x1c409880f1036 0x1c6419584d1102e) (w 0x22b44c5872102a2 0x16442d2823d0e36 0x662de801f1042 0x2532014c01f012d)))) (q (q (q (w 0xae21d821d04da 0x29c16e804501c1 0x100c13685fd0a4a 0x20540018813043a) (w 0x16b438c88bf0056 0x1dac2d285910b7a 0xa43fa815d0046 0x7c41083c9104a)) (q (w 0x40bd80e68057 0x204c41287c709c6 0x20840f38ab50006 0x1fd4011876b003e) (w 0xcf404e40018052 0x12c165822f075a 0x207c04d834f1032 0x162c39186a30002))) (q (q (w 0x2ad410e893514d2 0x208c0f380031026 0x20942d283c90056 0x8c3b5801f1042) (w 0x601487f502ba 0xb6438980550165 0x1fd40ae8ab7148e 0x440b80710052)) (q (w 0x1eaa011c0230ed6 0x1be440c844b0032 0x9b41de881f0136 0x5743e3821d00fe) (w 0x205400080290fea 0x208401181e71046 0x20d2000c825003e 0x2ad40bd80bb01ce)))))) (q (q (q (q (q (w 0xa43fa80010986 0x600f88210f8e 0x6626f81410311 0x4fc0cd88af0e25) (w 0xe3a011c7c70312 0x22a41fa80c5055a 0x16b4281871b1306 0x1e42d383bd1046)) (q (w 0x7c410881503ce 0x8bc30683ac8053 0x1c4c01482d90057 0x207c0008135027e) (w 0x6441888190176 0xa600f88210f8e 0x205c2f983f51375 0x183c08283d50c6a))) (q (q (w 0x68401f874b064a 0x1540b981e3033a 0xb2c25782d90e26 0x161c00188130056) (w 0x7c40f88e10f56 0xa401180191032 0x86c2c581f91072 0x5fc0ae821d126a)) (q (w 0x5ca001c0010f8e 0x193c3a5805701be 0x208c2d6872102a2 0x20540f385a7077a) (w 0x206441880290006 0x7c41080bb0032 0x24d410e87c702fe 0x207c0fb81f90b16)))) (q (q (q (w 0x574000821b1072 0x600f88210292 0x6000801f0155 0x24e2001c5c70c69) (w 0x88c00040198c52 0x8e23089f6803f 0x1e516800700b9 0x164014c0b90001)) (q (w 0x19c0738ab48057 0x13740e78a030aae 0x5d43b84033891a 0xb240418068807f) (w 0x2542021c4dd02ba 0xcc02140458796 0x41a015c02b014e 0x139404181c50c7a))) (q (q (w 0x13940ae82dd0c8e 0x10e00880288067 0x4400040338066 0x12611487768023) (w 0x166445488ad02d9 0x1ff4226404d8a06 0x119c3ff87d9031a 0x8d4019404f8022)) (q (w 0x8e4019404f809e 0x11bc270866e80b3 0xa9a02ec033009e 0x23c40378557004a) (w 0x13c01984e1002e 0x273a00bcab100b2 0xa2012c03309c2 0x10a014c1f10102))))) (q (q (q (q (w 0x94014821b02ba 0x10e1bc805c8053 0x12242be89cd0931 0x176c39788f70ca6) (w 0x133c114803112de 0xad42cd804f0806 0x5a018c5bd0042 0x250400bcab50b16)) (q (w 0x124400405d82ba 0xde402280308093 0xa4021805d0092 0x1fea015c02b009e) (w 0xcc27082290e6a 0x1cd401f40318056 0xac01984e10062 0x1f540cf40318372))) (q (q (w 0xfe01980590c3e 0xfc39a87d1002d 0xac01984e102ba 0xc44a18174802f) (w 0x5e019802b002e 0x189443280250039 0x7a00ec03300b2 0x1e0400e880b037e)) (q (w 0x189400b8865004a 0x67a00bc03300b2 0x5c1c9800d0c3e 0x2e4019805909c2) (w 0x38c000400d8022 0x187c00682230452 0xa43c1803300b2 0xcc02c861f001a)))) (q (q (q (w 0x104404f8256801b 0x73200bc4c70a06 0x13200ec6d1005e 0x22b428180910412) (w 0x960058250803f 0xa6009800f0179 0x92015c52711ad 0x7644c64025801e)) (q (w 0xc619e806c805f 0x200cc3590031 0x51400040338426 0x10e4918000807f) (w 0x2022c1e10001 0x6cc0004049878a 0x13e0fd8226809b 0x202cc1fb01d5))) (q (q (w 0xc30a400182d6 0xfb406640038c2e 0xfac188873680bb 0x19e2c98aa480cb) (w 0x92004c0270011 0x652012c37106de 0x235a013c5c70c16 0x32c49b4069869e)) (q (w 0x108448c406b86e6 0x1c6006873680db 0x1d6a03cc44f0e6d 0x75c0ec80210072) (w 0x19e1de80668073 0x1fe25d82df0979 0x82040c7ad0041 0xd44493403f807e))))))) (q (q (q (q (q (q (w 0x20e2cf83bf056a 0x1c2028c0510041 0x5dc0104071828e 0x22640348890811b) (w 0x1b6314806c80d3 0x4c2047c4e911d9 0x2102048c2a5001a 0x268c36486e900a6)) (q (w 0x250415486cf0122 0x25e3d6801a8127 0x1cdc04b803d0009 0xbbc17a82fb00a6) (w 0x16367801b1282 0x1bd4106862513d9 0x1ba4367801b0126 0x23c3594005800a))) (q (q (w 0x6c26b84cb0042 0x296a01ec0910556 0x89439b801b0c4a 0x1b3c17d800501ba) (w 0x85c4a082f505de 0x189452d812880a7 0x1406e87ad0042 0x250417a82ef05f6)) (q (w 0x192047c01b0d9e 0x169c03340658666 0xbe082802e80cf 0x82012c02504c5) (w 0x794010409383c6 0x26e09f8020812f 0x8204fc4e90041 0x138c01040a189be)))) (q (q (q (w 0x2ae0ef8020814f 0x8202bc0570041 0x55c010405580aa 0x2e60a08020815f) (w 0x8205dc1730041 0xf54081402182f2 0xbd417d80dd017b 0x1b3c002894105de)) (q (w 0x423583ac818b 0xaa415380530556 0x1417a82fb01ba 0x314367894105de) (w 0x1d431c80148003 0xbd417d80dd0086 0x23cc029894105de 0x1435a803b0e46))) (q (q (w 0x11436b86cf007a 0x6c06280c10002 0xbd417d80dd00a6 0x14367894105de) (w 0x2104072808f1082 0xfc2554001811e 0x5605686f4800b 0x1ba201dc0050d65)) (q (w 0xea01ec5a7017e 0x2442d680670986 0x169c00085910556 0x36c02b80148077) (w 0x23cc2d784450fd2 0x344115803b0e46 0xf6c1fa84310e02 0xbd4012838d071e))))) (q (q (q (q (w 0x1ba415482ef05f6 0x24411289a31282 0x5605480010ba6 0x132c2b885730741) (w 0xf042c8804d056a 0xcc09a803f0d66 0x1ad43808001047e 0x27c0024025802a)) (q (w 0x15cc38a837c800b 0x9402682b50996 0x1ad42c887010782 0x143598001002a) (w 0x9600d80910556 0x1c1ea803d0091 0x400a86b5004a 0x250417a82fb05de))) (q (q (w 0x24415580050d66 0x2f400340058036 0x1ad400284030e02 0xbec1778001002a) (w 0x894115894105ea 0x1600688408003 0x12000c2170002 0x1545588005841e)) (q (w 0x25c055818e800f 0x6e2298078802b 0x86c136858b0381 0x22fc1cf8681043a) (w 0xce02b80b4804b 0x146c4a780b90631 0xf6340821a8077 0x5201fc0550165)))) (q (q (q (w 0x5610d802103ee 0x82003c681000d 0x8610e821b010e 0x7dc10e80af031d) (w 0xb72021c54509f6 0x116053852d0d02 0x12010c0210119 0x2e005800f0026)) (q (w 0x12a2007c4531051 0x2009c51d0172 0xd72000c05100aa 0x1f403981ad0626) (w 0x1c010404980c2 0x284246806f0d02 0x1fc01b8020809b 0x1a0424680a104d2))) (q (q (w 0xde340821c8043 0x1a0400a8ab10001 0x40564015814e 0x15610c81f900a7) (w 0x1d6c09a811d0091 0x1040e481d901ea 0x1ec4af88f50db6 0xd3c1df846f0882)) (q (w 0x9ea020c109056a 0x1260ec875b023a 0x45409d801d0095 0x1a2c47480f512ba) (w 0xefc02082990d12 0x7608482b5069e 0xefc36d870711fd 0x80407a4041869e)))))) (q (q (q (q (q (w 0x88c3bf83bf003a 0x1274280813c803b 0x104454801d040a 0xad43dd81090092) (w 0x21ec13682870efe 0x9942b080370922 0x168c23785c70086 0x2504111840107ea)) (q (w 0x1060068898803b 0x10c44882650921 0x18c1fa8041003a 0x225a00ec9410726) (w 0x76201801d001a 0xaa020c68111c1 0x744095402b887e 0x44c02a82830936))) (q (q (w 0xae01580ec8093 0x235a024c9410091 0x92c12082770056 0x1eec221802d0212) (w 0x343bf86330092 0xfdc23783f5069e 0xefc1c980630802 0x88c01a801d0bee)) (q (w 0x740068890803b 0x564a08014803b 0x204015c2230efe 0x173c014401d803a) (w 0x4c051803b031e 0x22644a0848d024a 0x7407784c307ea 0x16c0ed402d8056)))) (q (q (q (w 0xd63dd83f30e6e 0x18cc1df80690886 0xd2024c46f0bee 0x149404e804904ee) (w 0x2bc25e84bb05a6 0xb42fb863303a2 0x1234261846f07ea 0x2504015801d01de)) (q (w 0x4940358028805b 0xec0c786330046 0x2504246801303a2 0x1dfc02b83148027) (w 0xb4c0de81c70eb6 0x12ec07e8111021e 0x4c057802d097a 0x11bc1fa80ef091a))) (q (q (w 0x34015801d0986 0x215454786668027 0x15d2009c00d0026 0x215448583930446) (w 0xfd43cf8405003b 0x72009c00d0026 0xfd400988970806 0x199a009c221001a)) (q (w 0xf54058401d801a 0x34437801d0047 0x91c02740298026 0x22c007800a805b) (w 0x862005c6290032 0x1b4016851701d2 0x2c31484570036 0xca005c5f707aa))))) (q (q (q (q (w 0x7b405d400f8242 0x87455881350002 0x19f43408375040e 0xbc3438689117e) (w 0x168c0ea800f0eb6 0xf54126874d10aa 0x9dc21988910bee 0x2152007c4570f76)) (q (w 0x215200cc099024e 0x1a04192401b94fe 0x6400783d503aa 0xa43cf83f50016) (w 0x4c006886f003a 0x21bc0ea80148017 0x3e006801d0026 0x3bc00f80391249))) (q (q (w 0x3fc13b807110f6 0x114c22784570f76 0x22441b683d5049a 0x104442a800f14fe) (w 0xa43cf800b112e 0x4c006886f003a 0x3e4a080c88017 0x3c44b84110035)) (q (w 0x74005889908aa 0x3443780290f3e 0x13ea005c3f50026 0x2504013400f9282) (w 0x664a080428027 0x1442a8575007d 0xe4c16582d91376 0xc426040058152)))) (q (q (q (w 0x24d42c58005075a 0x21ec558821d0436 0x199c005804d0d02 0x21bc3cf810d1122) (w 0x405940058442 0x199c1ea86811562 0xac00281d5000a 0x14400340058442)) (q (w 0x20c026887a800f 0xf4442a805f0406 0x14333811d0eb6 0x3f423d86e50d22) (w 0x2e00583af069e 0x2e005826d006d 0x224400580ad0ccd 0x2e333800710de))) (q (q (w 0x2c33380070165 0x1e1108667002a 0x199c00380230009 0x8840124005801a) (w 0x10ec08684790db2 0x15c0564007869e 0x3cc3ad80db0017 0x10ec01286d9012a)) (q (w 0x218c1a7846f014a 0x199c44880070442 0x218c052889904d6 0x14a003c46f000a) (w 0x1a00dc11303d6 0x102003c2210056 0x3ba00ec0070442 0x9b4001401f8042))))))))) (q (q (q (q (q (w 0xe54c805f0a4a 0x15c04d86810175 0x34c1a640238126 0x69c0d188410396) (w 0x86c05d858b03f2 0xdc00780930046 0x934001875b00ae 0x1b94348833110aa)) (q (w 0x225c34086df02a2 0x7c010887b008e 0x1eec086834f01e6 0x2940038667003a) (w 0x2244237800510c6 0x1dc0d280ba8047 0x7243ad833f00ae 0x23d402f80d300ca))) (q (q (w 0xdc136800f0026 0x21ec02388970046 0x1b9434886810042 0xd3c19880f310aa) (w 0x11bc05280071122 0x1eec21e824d021a 0x199c0028863003a 0x3e1108007008a)) (q (w 0x11bc001884901a9 0x171c00280851122 0x4740054003800e 0xc009821c8017) (w 0x544340800b0eb6 0x3cc37286df0d22 0x10a400d87bb0212 0x11bc43180a5010a)))) (q (q (q (w 0x22441a7800f0f3e 0x140038667003e 0x193c005875a8007 0x1b7c0a8802110f6) (w 0x225c02087bb01e6 0x29400386670006 0x1e7c237800510c6 0x884448834f001e)) (q (w 0xc02280068007 0xf6c09b40038442 0x218c0018058800f 0x8444c400b800a) (w 0x93444b80d9001f 0x2dc090875b03b2 0x3fc431889107b6 0xc43780070f76))) (q (q (w 0x21ea009c0050cce 0x226400f80130186 0x764005889701b2 0x218c05b81210eb6) (w 0x93400283db1122 0x1c3dd879f01fe 0xc437866710aa 0x60c02e838a8017)) (q (w 0x225c06c88990032 0x7e401c89d50112 0x3fc005800106e2 0x14431879f049a) (w 0x1c3dd83db1122 0x199c001886f10aa 0x21bc42a83db0162 0x21ea003c6670006))))) (q (q (w 0x26400b8541001e 0x93c1d983631122 0x1443180070012 0x40fc803c800b) (w 0xc437811f015a 0x54002879f0cce 0xc43781d50cce 0x88225001a)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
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
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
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
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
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
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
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
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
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
  intro h28 h32 h36 h64 h74 h75 h91 h100 h115 h122 h123
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u51 := (R u115 Z2594 115)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2570249 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4026,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u28 Z1299 28),Z2340,(R Z3235 u64 64)⟩,⟨⟨(R u1 Z408 1),Z4154,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1595,Z2480,Z3569⟩,⟨Z781,(R u37 Z1906 37),Z2753,Z3823⟩,⟨(R u85 Z1060 85),Z2140,(R u57 Z2929 57),Z3938⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4047,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u32 (R u28 Z1405 28) 32),Z2369,Z3296⟩,⟨Z525,(R u37 (R u1 Z1677 1) 37),Z2580,Z3656⟩,⟨Z821,Z1958,Z2802,Z3862⟩,⟨(R u85 Z1106 85),Z2198,(R u57 Z2955 57),Z3959⟩⟩,⟨⟨⟨Z141,Z4098,Z141,Z141⟩,(R u32 Z1501 32),Z2391,Z3322⟩,⟨(R Z643 u5 5),Z1757,(R (R u115 Z2646 115) u123 123),Z3715⟩,⟨Z922,(R u101 Z2000 101),Z2862,Z3895⟩,⟨(R u85 Z1167 85),Z2235,(R u57 Z3112 57),Z3981⟩⟩,⟨⟨⟨Z287,Z4129,Z287,Z287⟩,Z1544,Z2425,Z3449⟩,⟨(R Z719 u74 74),(R u36 Z1839 36),(R u115 Z2678 115),Z3762⟩,⟨(R u115 (R u91 Z980 91) 115),Z2064,Z2902,Z3918⟩,⟨Z1218,(R Z2270 u100 100),(R Z3184 u64 64),Z4007⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4031,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1319,Z2344,Z3246⟩,⟨⟨(R (R Z455 u74 74) u75 75),Z4158,(R (R Z455 u74 74) u75 75),(R (R Z455 u74 74) u75 75)⟩,Z1599,Z2488,Z3615⟩,⟨(R u32 Z787 32),(R u37 Z1911 37),Z2767,Z3828⟩,⟨(R u85 Z1066 85),(R Z2164 u122 122),(R u121 Z2942 121),Z3942⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4082,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u32 (R u28 Z1411 28) 32),Z2374,Z3304⟩,⟨Z565,(R u101 (R u65 Z1703 65) 101),(R Z2589 u122 122),Z3663⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 Z1970 37),Z2815,Z3873⟩,⟨(R u85 Z1111 85),(R (R Z2220 u75 75) u123 123),(R u57 Z3011 57),Z3963⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4102,(R u36 Z160 36),(R u36 Z160 36)⟩,Z1510,Z2400,Z3331⟩,⟨Z650,(R Z1762 u100 100),Z2660,Z3721⟩,⟨Z926,Z2019,(R Z2880 u64 64),Z3900⟩,⟨Z1182,(R u36 Z2240 36),(R u121 Z3137 121),Z3990⟩⟩,⟨⟨⟨Z331,Z4133,Z331,Z331⟩,(R Z1548 u96 96),Z2430,Z3462⟩,⟨Z747,(R u36 Z1844 36),Z2686,Z3774⟩,⟨(R u28 Z1003 28),(R u57 Z2076 57),Z2910,Z3922⟩,⟨(R Z1229 u96 96),Z2299,Z3199,Z4011⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4037,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z1339 u74 74) u122 122),Z2348,(R Z3259 u123 123)⟩,⟨⟨Z472,Z4162,Z472,Z472⟩,(R u32 (R u28 Z1612 28) 32),Z2551,Z3619⟩,⟨(R u32 Z797 32),(R u101 Z1933 101),Z2790,Z3833⟩,⟨Z1076,(R (R Z2169 u74 74) u122 122),(R u57 Z2947 57),Z3948⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4086,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u21 Z1452 21),Z2379,(R Z3314 u96 96)⟩,⟨(R (R (R Z614 u74 74) u75 75) u92 92),(R u36 Z1724 36),(R u115 Z2627 115),Z3670⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1985 101),(R u115 Z2839 115),Z3877⟩,⟨(R u21 Z1132 21),Z2224,(R (R Z3099 u122 122) u123 123),Z3970⟩⟩,⟨⟨⟨Z175,Z4119,Z175,Z175⟩,(R u32 Z1514 32),Z2411,Z3339⟩,⟨Z671,(R Z1791 u51 51),(R u36 Z2664 36),Z3737⟩,⟨Z931,(R u36 Z2029 36),(R Z2885 u64 64),Z3907⟩,⟨(R u32 Z1196 32),Z2253,Z3155,Z3996⟩⟩,⟨⟨⟨Z391,Z4139,Z391,Z391⟩,(R u32 Z1557 32),Z2437,Z3519⟩,⟨Z770,(R u101 Z1891 101),(R u37 (R u21 Z2710 21) 37),Z3780⟩,⟨Z1034,(R u121 Z2100 121),(R u57 Z2920 57),Z3929⟩,⟨(R u121 (R u91 Z1265 91) 121),(R u101 Z2320 101),(R Z3207 u122 122),Z4015⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4042,(R u1 Z37 1),(R u1 Z37 1)⟩,(R (R (R u91 (R Z1390 u75 75) 91) u92 92) u123 123),Z2361,Z3291⟩,⟨⟨Z478,Z4166,Z478,Z478⟩,(R (R u32 Z1630 32) u64 64),Z2565,Z3645⟩,⟨Z808,(R u101 Z1937 101),Z2794,Z3858⟩,⟨(R u21 Z1085 21),Z2192,(R u57 Z2951 57),Z3953⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4093,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1484 85),Z2387,Z3318⟩,⟨Z618,(R u36 Z1728 36),(R (R u115 Z2641 115) u123 123),Z3708⟩,⟨Z901,(R u101 Z1996 101),(R u115 Z2850 115),Z3882⟩,⟨(R u85 Z1156 85),(R u36 Z2228 36),(R (R Z3104 u92 92) u122 122),Z3977⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4123,(R Z190 u100 100),(R Z190 u100 100)⟩,Z1532,Z2416,Z3441⟩,⟨Z699,(R u115 Z1811 115),(R Z2669 u51 51),Z3758⟩,⟨(R u115 Z969 115),Z2051,Z2896,Z3914⟩,⟨(R u32 Z1202 32),Z2261,(R Z3180 u64 64),Z4000⟩⟩,⟨⟨⟨Z403,Z4144,Z403,Z403⟩,Z1569,(R Z2460 u64 64),Z3525⟩,⟨(R Z775 u75 75),(R u101 Z1896 101),(R u101 (R u85 Z2736 85) 101),Z3811⟩,⟨(R Z1040 u92 92),Z2117,(R u57 Z2924 57),Z3934⟩,⟨(R u121 (R u91 Z1277 91) 121),Z2332,Z3231,Z4021⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4028,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u28 Z1300 28),Z2341,(R Z3236 u64 64)⟩,⟨⟨(R u1 Z411 1),Z4155,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u91 Z1596 91),Z2482,Z3570⟩,⟨(R u32 Z783 32),(R u37 Z1907 37),Z2764,Z3825⟩,⟨(R u85 Z1062 85),Z2141,(R u121 Z2939 121),Z3939⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4048,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u32 (R u28 Z1406 28) 32),Z2371,Z3298⟩,⟨Z530,(R u37 (R u1 Z1678 1) 37),Z2583,Z3658⟩,⟨(R Z827 u96 96),(R u37 Z1959 37),Z2803,Z3863⟩,⟨(R u85 Z1107 85),Z2201,(R u57 Z2956 57),Z3960⟩⟩,⟨⟨⟨(R u36 Z151 36),Z4099,(R u36 Z151 36),(R u36 Z151 36)⟩,(R u32 Z1503 32),Z2392,Z3325⟩,⟨Z645,Z1758,Z2647,Z3716⟩,⟨Z923,Z2011,Z2866,Z3896⟩,⟨(R u85 Z1168 85),Z2236,(R u57 Z3117 57),Z3982⟩⟩,⟨⟨⟨Z293,Z4130,Z293,Z293⟩,Z1545,Z2426,Z3454⟩,⟨(R Z720 u74 74),(R u36 Z1840 36),(R u115 Z2680 115),Z3763⟩,⟨(R u115 (R u91 Z982 91) 115),(R u57 Z2067 57),Z2906,Z3919⟩,⟨Z1220,(R Z2271 u100 100),Z3188,Z4008⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4032,(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R Z1336 u92 92) u122 122),Z2345,Z3247⟩,⟨⟨Z465,Z4159,Z465,Z465⟩,(R Z1603 u96 96),(R Z2511 u51 51),Z3616⟩,⟨Z790,(R u37 Z1913 37),Z2768,Z3829⟩,⟨(R u85 Z1068 85),(R (R Z2166 u74 74) u122 122),(R u121 Z2943 121),Z3943⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4083,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u32 (R u28 Z1412 28) 32),Z2375,Z3307⟩,⟨Z566,(R u101 (R u65 Z1704 65) 101),(R Z2591 u122 122),Z3665⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z1971 37),(R Z2829 u51 51),Z3874⟩,⟨(R u85 Z1112 85),(R (R Z2221 u75 75) u123 123),Z3052,Z3964⟩⟩,⟨⟨⟨(R u36 Z161 36),Z4114,(R u36 Z161 36),(R u36 Z161 36)⟩,(R u32 Z1511 32),Z2401,Z3333⟩,⟨Z654,Z1765,(R u36 Z2661 36),Z3722⟩,⟨Z927,(R u36 Z2022 36),(R Z2881 u64 64),Z3901⟩,⟨(R u32 Z1187 32),(R u36 Z2241 36),(R u121 Z3138 121),Z3991⟩⟩,⟨⟨⟨(R Z349 u69 69),Z4135,(R Z349 u69 69),(R Z349 u69 69)⟩,(R Z1550 u96 96),Z2432,Z3463⟩,⟨Z748,(R u37 (R Z1888 u5 5) 37),Z2688,Z3775⟩,⟨(R u28 Z1009 28),(R u57 Z2080 57),(R u57 Z2915 57),Z3923⟩,⟨(R Z1230 u96 96),(R u101 Z2304 101),Z3200,Z4012⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4039,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R (R Z1340 u74 74) u92 92) u122 122),Z2351,(R Z3260 u123 123)⟩,⟨⟨Z475,Z4163,Z475,Z475⟩,(R u32 (R u28 Z1617 28) 32),Z2560,Z3620⟩,⟨Z804,(R u101 Z1934 101),Z2791,Z3835⟩,⟨(R u21 Z1079 21),Z2170,(R u57 Z2948 57),Z3950⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4087,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1475 85),Z2382,(R Z3315 u96 96)⟩,⟨(R (R (R Z615 u74 74) u75 75) u92 92),(R u36 Z1725 36),(R u115 Z2630 115),Z3672⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1986 101),Z2840,Z3878⟩,⟨(R u21 Z1133 21),(R u36 Z2225 36),(R (R (R Z3100 u92 92) u122 122) u123 123),Z3971⟩⟩,⟨⟨⟨Z178,Z4120,Z178,Z178⟩,(R u32 Z1515 32),Z2413,Z3341⟩,⟨Z678,(R u115 Z1808 115),Z2665,Z3742⟩,⟨Z932,(R u36 Z2030 36),Z2886,Z3908⟩,⟨(R u32 Z1197 32),Z2255,Z3158,Z3997⟩⟩,⟨⟨⟨Z400,Z4140,Z400,Z400⟩,(R u32 Z1561 32),(R Z2456 u64 64),Z3521⟩,⟨(R Z771 u75 75),(R u101 Z1892 101),(R u37 (R u21 Z2716 21) 37),Z3782⟩,⟨(R Z1036 u92 92),(R u121 Z2102 121),(R u57 Z2921 57),Z3930⟩,⟨(R u121 Z1268 121),Z2325,(R Z3209 u122 122),Z4016⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4044,(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R (R u91 (R Z1391 u75 75) 91) u92 92) u123 123),Z2365,Z3292⟩,⟨⟨Z479,Z4167,Z479,Z479⟩,Z1659,Z2566,Z3652⟩,⟨Z810,(R u101 Z1938 101),Z2796,Z3859⟩,⟨(R u85 Z1103 85),Z2193,(R u57 Z2952 57),Z3956⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4095,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1488 85),Z2388,Z3319⟩,⟨Z621,Z1729,(R (R u115 Z2642 115) u123 123),Z3710⟩,⟨Z903,(R u101 Z1997 101),(R u115 Z2851 115),Z3883⟩,⟨(R u85 Z1157 85),Z2229,Z3105,Z3978⟩⟩,⟨⟨⟨(R Z191 u100 100),Z4125,(R Z191 u100 100),(R Z191 u100 100)⟩,Z1533,Z2418,Z3445⟩,⟨Z701,(R Z1813 u100 100),(R u115 Z2674 115),Z3759⟩,⟨(R u91 Z970 91),Z2057,Z2897,Z3915⟩,⟨Z1205,Z2262,(R Z3181 u64 64),Z4001⟩⟩,⟨⟨⟨Z404,Z4145,Z404,Z404⟩,Z1573,(R Z2461 u64 64),Z3551⟩,⟨(R Z776 u75 75),(R u101 Z1898 101),(R u101 (R u85 Z2742 85) 101),Z3817⟩,⟨(R Z1041 u92 92),Z2135,(R u57 Z2925 57),Z3935⟩,⟨Z1288,Z2333,(R Z3232 u64 64),Z4023⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4029,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u28 Z1302 28),Z2342,Z3240⟩,⟨⟨(R u1 Z421 1),Z4156,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u91 Z1597 91),Z2484,Z3613⟩,⟨(R u32 Z785 32),(R u37 Z1908 37),Z2765,Z3826⟩,⟨(R u85 Z1064 85),Z2143,(R u121 Z2940 121),Z3940⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4049,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u32 (R u28 Z1407 28) 32),Z2372,Z3301⟩,⟨(R Z533 u27 27),(R u101 (R u65 Z1692 65) 101),Z2586,Z3660⟩,⟨Z830,(R u37 Z1961 37),Z2806,Z3866⟩,⟨(R u85 Z1108 85),(R Z2217 u123 123),(R u57 Z3000 57),Z3961⟩⟩,⟨⟨⟨(R u36 Z157 36),Z4100,(R u36 Z157 36),(R u36 Z157 36)⟩,(R u32 Z1504 32),Z2395,Z3327⟩,⟨Z647,(R Z1760 u100 100),Z2658,Z3718⟩,⟨Z924,(R u36 Z2016 36),Z2869,Z3897⟩,⟨(R u85 Z1170 85),(R u36 Z2237 36),(R u57 Z3118 57),Z3983⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4131,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1546,Z2427,Z3458⟩,⟨(R Z723 u74 74),(R u36 Z1842 36),(R u115 Z2682 115),Z3764⟩,⟨Z989,(R u57 Z2070 57),Z2907,Z3920⟩,⟨Z1221,(R u37 Z2278 37),Z3193,Z4009⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4033,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R (R Z1337 u74 74) u92 92) u122 122),Z2346,Z3257⟩,⟨⟨Z466,Z4160,Z466,Z466⟩,(R u32 (R u28 Z1607 28) 32),(R u121 (R u115 Z2516 115) 121),Z3617⟩,⟨(R u32 Z793 32),Z1931,Z2776,Z3830⟩,⟨(R u85 Z1069 85),(R (R Z2167 u74 74) u122 122),(R u121 Z2944 121),Z3944⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4084,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u32 (R u28 Z1413 28) 32),Z2376,(R Z3312 u96 96)⟩,⟨(R (R (R Z612 u74 74) u75 75) u92 92),Z1712,(R Z2592 u122 122),Z3666⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 Z1974 37),(R u115 Z2837 115),Z3875⟩,⟨Z1128,(R (R Z2222 u75 75) u123 123),(R Z3073 u64 64),Z3967⟩⟩,⟨⟨⟨Z172,Z4115,Z172,Z172⟩,(R u32 Z1512 32),Z2406,Z3335⟩,⟨(R Z668 u69 69),(R u36 Z1770 36),Z2662,Z3724⟩,⟨Z929,Z2025,(R Z2883 u64 64),Z3904⟩,⟨(R u32 Z1191 32),Z2250,(R u121 Z3144 121),Z3992⟩⟩,⟨⟨⟨(R Z350 u69 69),Z4136,(R Z350 u69 69),(R Z350 u69 69)⟩,Z1553,Z2433,Z3467⟩,⟨Z749,(R u101 Z1889 101),Z2691,Z3776⟩,⟨Z1012,(R u121 Z2093 121),(R u57 Z2917 57),Z3926⟩,⟨(R Z1232 u96 96),(R u101 Z2311 101),(R Z3205 u122 122),Z4013⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4040,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u91 Z1378 91),Z2354,(R Z3262 u123 123)⟩,⟨⟨Z476,Z4164,Z476,Z476⟩,(R u32 Z1620 32),Z2562,Z3635⟩,⟨Z805,(R u101 Z1935 101),Z2792,Z3840⟩,⟨(R u21 Z1080 21),Z2181,(R u57 Z2949 57),Z3951⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4088,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1481 85),Z2383,(R Z3316 u96 96)⟩,⟨(R (R Z616 u75 75) u92 92),(R u36 Z1726 36),(R u115 Z2636 115),Z3680⟩,⟨Z883,(R u101 Z1988 101),Z2841,Z3880⟩,⟨(R u21 Z1144 21),Z2226,(R (R (R Z3101 u92 92) u122 122) u123 123),Z3973⟩⟩,⟨⟨⟨Z181,Z4121,Z181,Z181⟩,(R u32 Z1516 32),Z2414,Z3412⟩,⟨Z694,Z1809,(R u36 Z2666 36),Z3752⟩,⟨Z936,Z2031,Z2887,Z3910⟩,⟨(R u32 Z1199 32),Z2256,Z3167,Z3998⟩⟩,⟨⟨⟨Z401,Z4142,Z401,Z401⟩,(R u32 Z1562 32),(R Z2458 u64 64),Z3522⟩,⟨(R Z772 u75 75),(R u101 Z1894 101),(R u37 (R u21 Z2719 21) 37),Z3797⟩,⟨(R Z1037 u92 92),(R u121 Z2106 121),(R u57 Z2922 57),Z3931⟩,⟨(R u121 Z1271 121),Z2329,(R Z3210 u122 122),Z4017⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4045,(R u1 Z43 1),(R u1 Z43 1)⟩,(R (R (R u91 (R Z1392 u75 75) 91) u92 92) u123 123),Z2366,Z3293⟩,⟨Z480,(R u37 (R u1 Z1666 1) 37),Z2567,Z3653⟩,⟨Z814,(R u101 Z1939 101),Z2797,Z3860⟩,⟨(R u85 Z1104 85),Z2194,(R u57 Z2953 57),Z3957⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4096,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1496,Z2389,Z3320⟩,⟨Z622,Z1737,(R (R u115 Z2644 115) u123 123),Z3712⟩,⟨Z920,(R u101 Z1998 101),Z2856,Z3885⟩,⟨(R u85 Z1159 85),(R u36 Z2231 36),(R u57 Z3106 57),Z3979⟩⟩,⟨⟨⟨Z247,Z4127,Z247,Z247⟩,Z1536,Z2420,Z3446⟩,⟨Z713,(R u36 Z1819 36),(R u115 Z2675 115),Z3760⟩,⟨(R u115 (R u91 Z971 91) 115),(R Z2058 u100 100),Z2900,Z3916⟩,⟨Z1214,Z2265,(R Z3182 u64 64),Z4002⟩⟩,⟨⟨⟨Z405,Z4146,Z405,Z405⟩,(R u91 Z1591 91),Z2471,Z3564⟩,⟨Z777,(R u101 Z1901 101),(R u101 (R u85 Z2745 85) 101),Z3820⟩,⟨(R u21 Z1050 21),Z2138,(R u57 Z2926 57),Z3936⟩,⟨(R u28 Z1290 28),Z2335,(R Z3233 u64 64),Z4024⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4030,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1313,Z2343,Z3241⟩,⟨⟨(R u65 Z450 65),Z4157,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u91 Z1598 91),Z2485,Z3614⟩,⟨Z786,(R u37 Z1910 37),Z2766,Z3827⟩,⟨(R u85 Z1065 85),Z2145,(R u121 Z2941 121),Z3941⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4081,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u28 Z1409 28),Z2373,Z3302⟩,⟨(R Z536 u27 27),(R u101 (R u65 Z1698 65) 101),(R Z2588 u122 122),Z3661⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1962 37),Z2814,Z3868⟩,⟨(R u85 Z1109 85),(R (R Z2219 u75 75) u123 123),(R u57 Z3002 57),Z3962⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4101,(R u36 Z159 36),(R u36 Z159 36)⟩,Z1507,Z2399,Z3328⟩,⟨Z648,(R Z1761 u100 100),(R u36 Z2659 36),Z3719⟩,⟨Z925,(R u36 Z2017 36),Z2875,Z3899⟩,⟨(R u85 Z1171 85),(R u36 Z2238 36),(R u121 Z3132 121),Z3984⟩⟩,⟨⟨⟨Z305,Z4132,Z305,Z305⟩,(R Z1547 u96 96),Z2429,Z3460⟩,⟨Z724,(R u36 Z1843 36),Z2684,Z3773⟩,⟨(R u28 Z1000 28),(R u57 Z2074 57),Z2908,Z3921⟩,⟨Z1224,(R u37 Z2290 37),Z3198,Z4010⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4036,(R u65 Z27 65),(R u65 Z27 65)⟩,(R (R (R Z1338 u74 74) u92 92) u122 122),Z2347,(R Z3258 u123 123)⟩,⟨⟨Z469,Z4161,Z469,Z469⟩,(R u32 Z1609 32),Z2541,Z3618⟩,⟨(R u32 Z796 32),(R u101 Z1932 101),Z2777,Z3831⟩,⟨(R u85 (R Z1075 u69 69) 85),(R (R Z2168 u74 74) u122 122),(R (R (R u121 Z2945 121) u122 122) u123 123),Z3947⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4085,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u28 Z1414 28),Z2377,(R Z3313 u96 96)⟩,⟨(R (R Z613 u74 74) u75 75),(R u36 Z1723 36),(R u115 Z2626 115),Z3668⟩,⟨(R u85 (R u65 Z868 65) 85),Z1983,(R u115 Z2838 115),Z3876⟩,⟨Z1129,Z2223,Z3095,Z3968⟩⟩,⟨⟨⟨Z173,Z4118,Z173,Z173⟩,(R u32 Z1513 32),Z2409,Z3337⟩,⟨(R Z669 u69 69),(R u36 Z1774 36),(R u36 Z2663 36),Z3733⟩,⟨Z930,(R u36 Z2028 36),(R Z2884 u64 64),Z3905⟩,⟨(R u32 Z1193 32),Z2252,(R u121 Z3150 121),Z3995⟩⟩,⟨⟨⟨(R Z352 u69 69),Z4138,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u32 Z1556 32),Z2435,Z3510⟩,⟨Z760,(R u101 Z1890 101),(R Z2699 u100 100),Z3778⟩,⟨Z1025,(R u121 Z2096 121),(R u57 Z2919 57),Z3927⟩,⟨Z1235,(R u101 Z2317 101),(R Z3206 u122 122),Z4014⟩⟩⟩,⟨⟨⟨⟨Z35,Z4041,Z35,Z35⟩,(R (R (R u91 Z1389 91) u92 92) u123 123),Z2358,(R Z3263 u123 123)⟩,⟨⟨Z477,Z4165,Z477,Z477⟩,(R u32 (R u28 Z1623 28) 32),Z2563,Z3644⟩,⟨Z807,(R u101 Z1936 101),Z2793,Z3854⟩,⟨(R u21 Z1083 21),Z2191,(R u57 Z2950 57),Z3952⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4092,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1482 85),Z2385,Z3317⟩,⟨(R (R Z617 u74 74) u92 92),(R u36 Z1727 36),(R u115 Z2639 115),Z3707⟩,⟨Z898,(R u101 Z1995 101),(R u115 Z2849 115),Z3881⟩,⟨(R u21 Z1145 21),Z2227,(R (R (R Z3102 u92 92) u122 122) u123 123),Z3976⟩⟩,⟨⟨⟨Z184,Z4122,Z184,Z184⟩,Z1519,Z2415,Z3424⟩,⟨Z697,(R u115 Z1810 115),(R u36 Z2667 36),Z3756⟩,⟨(R u91 Z967 91),Z2045,Z2894,Z3913⟩,⟨(R u32 Z1200 32),Z2259,(R Z3179 u64 64),Z3999⟩⟩,⟨⟨⟨Z402,Z4143,Z402,Z402⟩,(R u32 Z1563 32),(R Z2459 u64 64),Z3524⟩,⟨Z774,(R u101 Z1895 101),(R u37 (R u21 Z2720 21) 37),Z3810⟩,⟨(R Z1039 u92 92),Z2112,(R u57 Z2923 57),Z3932⟩,⟨(R u121 (R u91 Z1274 91) 121),Z2330,Z3211,Z4020⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4046,(R u1 Z44 1),(R u1 Z44 1)⟩,(R (R u91 (R Z1393 u75 75) 91) u123 123),Z2367,Z3295⟩,⟨Z519,(R u37 (R u1 Z1672 1) 37),Z2577,Z3654⟩,⟨Z816,(R u101 Z1941 101),Z2799,Z3861⟩,⟨(R u85 Z1105 85),Z2195,(R u57 Z2954 57),Z3958⟩⟩,⟨⟨⟨(R Z139 u75 75),Z4097,(R Z139 u75 75),(R Z139 u75 75)⟩,Z1500,Z2390,Z3321⟩,⟨Z625,Z1755,(R (R u115 Z2645 115) u123 123),Z3713⟩,⟨Z921,(R u101 Z1999 101),Z2859,Z3886⟩,⟨(R u85 Z1166 85),(R u36 Z2234 36),(R u57 Z3111 57),Z3980⟩⟩,⟨⟨⟨Z284,Z4128,Z284,Z284⟩,Z1543,Z2421,Z3447⟩,⟨Z717,(R u36 Z1831 36),(R u115 Z2677 115),Z3761⟩,⟨(R u115 Z972 115),(R Z2060 u100 100),Z2901,Z3917⟩,⟨Z1215,Z2268,Z3183,Z4006⟩⟩,⟨⟨⟨Z406,Z4147,Z406,Z406⟩,(R u91 Z1592 91),Z2472,Z3566⟩,⟨(R u32 Z780 32),(R u101 (R Z1904 u69 69) 101),(R u101 (R u85 Z2746 85) 101),Z3821⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2139,(R u57 Z2927 57),Z3937⟩,⟨Z1294,Z2336,(R Z3234 u64 64),Z4025⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
