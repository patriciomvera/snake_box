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
private def s2749243 : Store4 := (node (node (node (node (node (node (lf 286727) (lf 117658348077086) (lf 286727) (lf 286727)) (lf 11879702671) (lf 5973401625) (lf 140754200363224)) (node (node (lf 82209907429036952849055752) (lf 14362894422) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 16845873339) (lf 69825498701915) (lf 3227907)) (node (lf 990895282853224602) (lf 117111747289221) (lf 130857454813350) (lf 3473749)) (node (lf 125905692565637) (lf 16040845519) (lf 140203907735727) (lf 3408255))) (node (node (node (lf 4630683653) (lf 14227767331) (lf 4630683653) (lf 4630683653)) (lf 91882494582086001678942224) (lf 136903762026649) (lf 14020088513050675347548)) (node (node (lf 46732801122323) (lf 117661971955796) (lf 46732801122323) (lf 46732801122323)) (lf 103916399665309) (lf 140202699514015) (lf 3408153)) (node (lf 2214846493) (lf 5436399625) (lf 16712016101) (lf 3473761)) (node (lf 3288670245) (lf 132506252353681) (lf 141303419363565) (lf 125353990062096))) (node (node (node (lf 1122313) (lf 16912449571) (lf 1122313) (lf 1122313)) (lf 1466515) (lf 68725987057755) (lf 1153060608667254972)) (node (node (lf 1302675) (lf 125359358771296) (lf 1302675) (lf 1302675)) (lf 69823216607263) (lf 141302345441441) (lf 3244331)) (node (lf 88521357631641) (lf 1925327) (lf 1925347) (lf 3244399)) (node (lf 10994736881380318609442) (lf 102762089264516544363790356) (lf 974899) (lf 123155503644696))) (node (node (node (lf 756688309476966532) (lf 139649252048936) (lf 756688309476966532) (lf 756688309476966532)) (lf 1564839) (lf 123709890977949) (lf 141304359002353)) (node (node (lf 10404369013426366930962) (lf 16644923512) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 581699) (lf 128108474425509) (lf 3375433)) (node (lf 1368227) (lf 15906480269) (lf 139104396091597) (lf 3408249)) (node (lf 12685025453) (lf 12618104419557713788998) (lf 8121131061) (lf 117658213859356)))) (node (node (node (node (lf 1204357) (lf 131951999451166) (lf 1204357) (lf 1204357)) (lf 16040452263) (lf 8120901717) (lf 8389615675)) (node (node (lf 7674638247921714299016) (lf 15302418532) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1548349) (lf 69825498701903) (lf 3416479)) (node (lf 86441664369572614550798350) (lf 954875284410613892) (lf 1908841) (lf 3408215)) (node (lf 8412526040113556504708) (lf 6510223439) (lf 16040714415) (lf 83572547584016))) (node (node (node (lf 11074117765) (lf 15033172003) (lf 11074117765) (lf 11074117765)) (lf 97318390276241) (lf 1117015867454570648) (lf 114852565098911132447113276)) (node (node (lf 46732801187861) (lf 15772319828) (lf 46732801187861) (lf 46732801187861)) (lf 139100905971885) (lf 12986944728738600517712) (lf 3293467)) (node (lf 2214846481) (lf 12101532535098593296452) (lf 16712016041) (lf 3309923)) (node (lf 97318121824421) (lf 5839167571) (lf 9445818464107210014928) (lf 138548129792016))) (node (node (node (lf 2751537157) (lf 98967321215016) (lf 2751537157) (lf 2751537157)) (lf 33538661834773) (lf 68725987057749) (lf 14093884496544902529086)) (node (node (lf 1761415) (lf 136354475212896) (lf 1761415) (lf 1761415)) (lf 12819226783) (lf 9445746397716005126304) (lf 3326257)) (node (lf 123705863954577) (lf 6241787981) (lf 62129722662989) (lf 3375473)) (node (lf 1433763) (lf 102762974726248130400518164) (lf 811091) (lf 131951596797976))) (node (node (node (lf 95118293049477) (lf 117659824472116) (lf 95118293049477) (lf 95118293049477)) (lf 991285) (lf 139103322218709) (lf 141304358904033)) (node (node (lf 981886983818403986) (lf 17047576702) (lf 981886983818403986) (lf 981886983818403986)) (lf 1630403) (lf 1062977070778040516) (lf 3490121)) (node (lf 55528894308389) (lf 7449747535) (lf 8855504637150434525356) (lf 3506553)) (node (lf 11611185293) (lf 14564384967) (lf 7852564565) (lf 15771861020)))) (node (node (node (node (lf 1335431) (lf 11274616867) (lf 1335431) (lf 1335431)) (lf 62125695688745) (lf 8120901657) (lf 16980599003)) (node (node (lf 1204243) (lf 16107044931) (lf 1204243) (lf 1204243)) (lf 68723570860085) (lf 69825364418639) (lf 3547567)) (node (lf 10671579279) (lf 5839118407) (lf 8121032805) (lf 3539287)) (node (lf 11745435815) (lf 7584096337) (lf 62129856913489) (lf 10939924496))) (node (node (node (lf 1006706695) (lf 876579) (lf 1006706695) (lf 1006706695)) (lf 797232803100295312) (lf 104576584825608357357961242) (lf 139105067180221)) (node (node (lf 1253523) (lf 139652204838996) (lf 1253523) (lf 1253523)) (lf 1135011022429913260) (lf 12986944728738332016672) (lf 3359007)) (node (lf 2214830105) (lf 12101532535098593280008) (lf 136905372803241) (lf 3424613)) (node (lf 792726454291169416) (lf 14430150867) (lf 9445818464106941382832) (lf 10200834072))) (node (node (node (lf 84122371432583) (lf 117659019165736) (lf 84122371432583) (lf 84122371432583)) (lf 103915996995749) (lf 68725718556749) (lf 141304358887615)) (node (node (lf 10805780617) (lf 15772450916) (lf 10805780617) (lf 10805780617)) (lf 1144019321196232862) (lf 1876195) (lf 3350935)) (node (lf 123705863905425) (lf 7315628109) (lf 68726792429645) (lf 3482023)) (node (lf 1053944579064430754) (lf 118761551708356) (lf 2056371) (lf 86871887822876))) (node (node (node (lf 25840603766799) (lf 15772057652) (lf 25840603766799) (lf 25840603766799)) (lf 991257) (lf 139103322218653) (lf 141303956250849)) (node (node (lf 51131384569883) (lf 138555109113976) (lf 51131384569883) (lf 51131384569883)) (lf 5704884293) (lf 1062977070777794724) (lf 3260747)) (node (lf 99517413531813) (lf 7449731087) (lf 69826572574799) (lf 3391869)) (node (lf 1433647) (lf 53332287348821) (lf 8121147479) (lf 139648446742556)))) (node (node (node (node (lf 873787397950718084) (lf 548899) (lf 873787397950718084) (lf 873787397950718084)) (lf 3288670225) (lf 123709622509721) (lf 16846119099)) (node (node (lf 1466515) (lf 16912449603) (lf 1466515) (lf 1466515)) (lf 4094009373) (lf 140202833862871) (lf 3375377)) (node (lf 122608365592719) (lf 963883583311200390) (lf 66528037642281) (lf 3318163)) (node (lf 11745419399) (lf 132506252353743) (lf 13577312605488510992432) (lf 13087408144))) (node (node (node (lf 11208351879) (lf 16107044899) (lf 11208351879) (lf 11208351879)) (lf 1482931) (lf 14832853147) (lf 1153060609606910172)) (node (node (lf 14429708441) (lf 131955757547606) (lf 14429708441) (lf 14429708441)) (lf 4228243487) (lf 141302345474257) (lf 3227941)) (node (lf 2214797329) (lf 1794253) (lf 876643) (lf 3195245)) (node (lf 1044931881915941000) (lf 8043744303020015894674) (lf 958547) (lf 10201096216))) (node (node (node (lf 92918464454789) (lf 15771959336) (lf 92918464454789) (lf 92918464454789)) (lf 103366241173668) (lf 105180088500219139439820828) (lf 1153061709118423230)) (node (node (lf 1269787) (lf 139653278580836) (lf 1269787) (lf 1269787)) (lf 4094042145) (lf 107598678076773038304280612) (lf 3506497)) (node (lf 303139) (lf 14832738501) (lf 110016824868412175078228012) (lf 3391859)) (node (lf 7315267629) (lf 52232641470535) (lf 137454121795762) (lf 98966515908636))) (node (node (node (lf 927837191354310790) (lf 139650057355316) (lf 927837191354310790) (lf 927837191354310790)) (lf 4094124083) (lf 9298167940976811344076) (lf 1157563659344281824)) (node (lf 121508719763613) (lf 6778560517) (lf 15637995687) (lf 3359055)) (node (lf 125906229469349) (lf 16040730831) (lf 17114734831) (lf 3506557)) (node (lf 7449600047) (lf 6510288983) (lf 141303956185305) (lf 98966650126366))))) (node (node (node (node (node (lf 286739) (lf 123155906297886) (lf 286739) (lf 286739)) (lf 16040468655) (lf 6510288981) (lf 2056315)) (node (node (lf 97316510998665) (lf 15033172035) (lf 97316510998665) (lf 97316510998665)) (lf 16845889723) (lf 53332690001999) (lf 3252619)) (node (lf 990895282853224588) (lf 125907840311429) (lf 127558517047462) (lf 3490133)) (node (lf 125906229436549) (lf 14966972559) (lf 132507191861423) (lf 3441023))) (node (node (node (lf 9463472261) (lf 14228414548) (lf 9463472261) (lf 9463472261)) (lf 97318524493969) (lf 136904298930329) (lf 14020088513050675347516)) (node (node (lf 46731190542357) (lf 123159530176596) (lf 46731190542357) (lf 46731190542357)) (lf 139100906021045) (lf 8265145767599913156766) (lf 3522841)) (node (lf 53328528793629) (lf 5973352517) (lf 15638241449) (lf 3490145)) (node (lf 2751766537) (lf 1080987069898670284) (lf 132507192107185) (lf 15771762704))) (node (node (node (lf 1677795335) (lf 16912769148) (lf 1677795335) (lf 1677795335)) (lf 12550824083) (lf 68725718605909) (lf 2089087)) (node (node (lf 1761427) (lf 15033262176) (lf 1761427) (lf 1761427)) (lf 12819325087) (lf 141302345375905) (lf 3260715)) (node (lf 123705863954589) (lf 1794243) (lf 2056427) (lf 3285391)) (node (lf 1433773) (lf 102762974726248130400632852) (lf 1007715) (lf 125354526933016))) (node (node (node (lf 1155085) (lf 12080144436) (lf 1155085) (lf 1155085)) (lf 12752142502) (lf 139103053766869) (lf 141304359002337)) (node (node (lf 87421711769747) (lf 16912449643) (lf 87421711769747) (lf 87421711769747)) (lf 680003) (lf 125909316706469) (lf 3408201)) (node (lf 1466531) (lf 1695823) (lf 139104396091565) (lf 3424633)) (node (lf 11879686285) (lf 12618104422856315822150) (lf 8389566565) (lf 123155772080156)))) (node (node (node (node (lf 1335429) (lf 136350046027806) (lf 1335429) (lf 1335429)) (lf 12819226767) (lf 5973385241) (lf 8523833435)) (node (node (lf 7674638256168252850316) (lf 1925187) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 4094124085) (lf 69825498701855) (lf 3449251)) (node (lf 10551960982613844549646) (lf 1026932878448541828) (lf 66528037642341) (lf 3424599)) (node (lf 1368103) (lf 7583965263) (lf 9372026984762365821102) (lf 85771570872336))) (node (node (node (lf 13221798021) (lf 15033720928) (lf 13221798021) (lf 13221798021)) (lf 132503030833321) (lf 8255152219) (lf 14020088509751603462204)) (node (node (lf 46732801122309) (lf 131955623329876) (lf 46732801122309) (lf 46732801122309)) (lf 139100905971869) (lf 106389051217826615441096736) (lf 3326235)) (node (lf 53328528793617) (lf 12101460473105837752328) (lf 136905372803301) (lf 3342691)) (node (lf 128104447402149) (lf 6107603027) (lf 9445818464107210014896) (lf 139647641436176))) (node (node (node (lf 1677860873) (lf 11274838056) (lf 1677860873) (lf 1677860873)) (lf 4094074901) (lf 53332555767837) (lf 14093884496544902398014)) (node (node (lf 963857191877623942) (lf 138553498501216) (lf 963857191877623942) (lf 963857191877623942)) (lf 17114325167) (lf 9445746396616225063072) (lf 3391797)) (node (lf 88521223381137) (lf 7315529805) (lf 62129722662957) (lf 3408241)) (node (lf 1532079) (lf 121510330785989) (lf 111830139851395718072385586) (lf 136349643374616))) (node (node (node (lf 112710479093893) (lf 123157382692916) (lf 112710479093893) (lf 112710479093893)) (lf 8120606761) (lf 123709890928797) (lf 141304224751857)) (node (node (lf 981886983952621714) (lf 136355548954736) (lf 981886983952621714) (lf 981886983952621714)) (lf 1728707) (lf 1062977070778040484) (lf 3162443)) (node (lf 55528894341157) (lf 5436465167) (lf 9298240007368015970476) (lf 3187075)) (node (lf 15906218149) (lf 14967038151) (lf 7852564533) (lf 131951865233436)))) (node (node (node (node (lf 1597575) (lf 11275624488) (lf 1597575) (lf 1597575)) (lf 62125695672361) (lf 136903762043093) (lf 16980598971)) (node (node (lf 1812111379) (lf 16107724912) (lf 1812111379) (lf 1812111379)) (lf 4094074925) (lf 52232641437727) (lf 3383707)) (node (lf 12819095707) (lf 5839052807) (lf 66527500738601) (lf 3440987)) (node (lf 11342766215) (lf 6510223377) (lf 62129856716849) (lf 92368640737296))) (node (node (node (lf 1122439) (lf 1925155) (lf 1122439) (lf 1122439)) (lf 1080961229026328744) (lf 14967087323) (lf 141304224653501)) (node (node (lf 14429659283) (lf 123159664394326) (lf 14429659283) (lf 14429659283)) (lf 1135011022429847708) (lf 12986944727638820388896) (lf 3408159)) (node (lf 53328528777241) (lf 12175328519692063703106) (lf 1117024664621449384) (lf 3457381)) (node (lf 1044931881915957412) (lf 14698586323) (lf 9445818463007429755056) (lf 10939990040))) (node (node (node (lf 92918464454791) (lf 123156577386536) (lf 92918464454791) (lf 92918464454791)) (lf 103366241173668) (lf 51132995575837) (lf 141304358756543)) (node (node (lf 14563942553) (lf 131956697071716) (lf 14563942553) (lf 14563942553)) (lf 516157) (lf 1876069) (lf 3375425)) (node (lf 1008894837821505688) (lf 100344827939109294114897932) (lf 68726792429613) (lf 3506545)) (node (lf 3288703013) (lf 120960574963908) (lf 1859795) (lf 10469269532))) (node (node (node (lf 43432789811215) (lf 131953475846196) (lf 43432789811215) (lf 43432789811215)) (lf 8120508441) (lf 139103053717709) (lf 1157564759124410592)) (node (node (lf 51131384602653) (lf 139654620758136) (lf 51131384602653) (lf 51131384602653)) (lf 6778626117) (lf 15638225095) (lf 3293515)) (node (lf 95119098552453) (lf 100949364644900102929432590) (lf 69826572574767) (lf 3416479)) (node (lf 4228259887) (lf 5973401685) (lf 8523800663) (lf 10603487262)))) (node (node (node (node (lf 1089541) (lf 1597475) (lf 1089541) (lf 1089541)) (lf 7583703081) (lf 136903762043033) (lf 9372081034554964132026)) (node (node (lf 1728659) (lf 16913031292) (lf 1728659) (lf 1728659)) (lf 8389107757) (lf 140202833862863) (lf 3178773)) (node (lf 8191210140627843104910) (lf 5436399685) (lf 7584161833) (lf 3375457)) (node (lf 1433767) (lf 123709085573265) (lf 13577312605488242360368) (lf 116557896908816))) (node (node (node (lf 1368199) (lf 16107462768) (lf 1368199) (lf 1368199)) (lf 12550840499) (lf 14698569883) (lf 1153060609606910140)) (node (node (lf 1253511) (lf 136353804124246) (lf 1253511) (lf 1253511)) (lf 8523341871) (lf 123709890896033) (lf 3408169)) (node (lf 53328528744465) (lf 1925325) (lf 1007723) (lf 3309933)) (node (lf 385059) (lf 1744981) (lf 1007735) (lf 13087473688))) (node (node (node (lf 92919001325701) (lf 131952670539816) (lf 92919001325701) (lf 92919001325701)) (lf 12617949348) (lf 105181121531399715726917660) (lf 1153061708313116862)) (node (node (lf 17044376608787) (lf 16107044971) (lf 17044376608787) (lf 17044376608787)) (lf 1441185969645944864) (lf 107598678058756990325784612) (lf 3522881)) (node (lf 417827) (lf 15906480325) (lf 139104396091621) (lf 3506547)) (node (lf 4094009381) (lf 103367511432038939215151174) (lf 8389599349) (lf 10469531676))) (node (node (node (lf 44531361898505) (lf 14227767363) (lf 44531361898505) (lf 44531361898505)) (lf 12819341499) (lf 9298167940976811278492) (lf 3162371)) (node (lf 121508719730829) (lf 55531042086981) (lf 15235342503) (lf 3375445)) (node (lf 125905424130181) (lf 14966972615) (lf 16175194319) (lf 3539325)) (node (lf 7449468943) (lf 66526963769431) (lf 17181909224) (lf 10603749406))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 125354929586206) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 12819226791) (lf 66526963769429) (lf 8523849851)) (node (node (lf 6493974569610265067656) (lf 15033983072) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 16845856923) (lf 69825498701911) (lf 3326211)) (node (lf 1302559) (lf 125908377182341) (lf 130857454583974) (lf 3539285)) (node (lf 8412490009117514285188) (lf 16040714383) (lf 17114718415) (lf 3506559))) (node (node (node (lf 11074084997) (lf 14362001443) (lf 11074084997) (lf 11074084997)) (lf 132503030849705) (lf 1117015867454570708) (lf 14020088513050675216444)) (node (node (lf 46732801155093) (lf 125358553464916) (lf 46732801155093) (lf 46732801155093)) (lf 139100906021021) (lf 1843297) (lf 3162395)) (node (lf 2214846489) (lf 7047094341) (lf 16712081641) (lf 3514795)) (node (lf 7046766601) (lf 1080978823360118928) (lf 141303419363537) (lf 131951059927056))) (node (node (node (lf 2751537159) (lf 17046683683) (lf 2751537159) (lf 2751537159)) (lf 1482805) (lf 51133398294557) (lf 69827243663455)) (node (node (lf 1302663) (lf 15772418144) (lf 1302663) (lf 1302663)) (lf 17114325179) (lf 9445746397716005191888) (lf 3309867)) (node (lf 88521357598865) (lf 1925339) (lf 1941613) (lf 3309935)) (node (lf 1532077) (lf 102762974708232082422267924) (lf 1007699) (lf 10201423896))) (node (node (node (lf 86321394720901) (lf 13087703092) (lf 86321394720901) (lf 86321394720901)) (lf 434217) (lf 121510733455517) (lf 141304358969585)) (node (node (lf 102815008792731) (lf 16913358972) (lf 102815008792731) (lf 102815008792731)) (lf 811075) (lf 128108474179749) (lf 3424585)) (node (lf 1859747) (lf 5436465223) (lf 139104127590605) (lf 3449251)) (node (lf 15906250925) (lf 119311441748167) (lf 8389566549) (lf 125354795368476)))) (node (node (node (node (lf 1597573) (lf 138549069316126) (lf 1597573) (lf 1597573)) (lf 16040583343) (lf 8120967257) (lf 8523833403)) (node (node (lf 7674638256168252850312) (lf 1597547) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 4094124061) (lf 69825364451415) (lf 3482023)) (node (lf 12819112095) (lf 1026937276495052932) (lf 7584161893) (lf 3473751)) (node (lf 11745435815) (lf 62128917192783) (lf 1974385) (lf 86871082516496))) (node (node (node (lf 882795696314450053) (lf 15301640227) (lf 882795696314450053) (lf 882795696314450053)) (lf 132503030833297) (lf 6241869851) (lf 141304224768221)) (node (node (lf 83417800140907063963435012) (lf 136353669906516) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 139100905906333) (lf 12986944728738600517664) (lf 3440925)) (node (lf 6509830175) (lf 12101532535097922191368) (lf 132506789388457) (lf 3375461)) (node (lf 128104984289445) (lf 6107619411) (lf 8892402629997261095088) (lf 85772107743256))) (node (node (node (lf 2751602697) (lf 13087604776) (lf 2751602697) (lf 2751602697)) (lf 3557072917) (lf 68725987057741) (lf 14093884496544365527102)) (node (node (lf 1253401) (lf 139653010145376) (lf 1253401) (lf 1253401)) (lf 17114325151) (lf 1859683) (lf 3424565)) (node (lf 123705863938201) (lf 6241755205) (lf 68727060930637) (lf 3441009)) (node (lf 1925295) (lf 990910679573217476) (lf 2056419) (lf 138548666662936))) (node (node (node (lf 918828892453707908) (lf 125356405981236) (lf 918828892453707908) (lf 918828892453707908)) (lf 335897) (lf 139103322218701) (lf 141304224751841)) (node (node (lf 1286173) (lf 138554572243056) (lf 1286173) (lf 1286173)) (lf 1859779) (lf 1044961022799544484) (lf 3195211)) (node (lf 55528894275589) (lf 7449731143) (lf 9298226494919463764140) (lf 3219847)) (node (lf 15906349229) (lf 999917878962176198) (lf 7852433461) (lf 136349911810076)))) (node (node (node (node (lf 1335443) (lf 12080021539) (lf 1335443) (lf 1335443)) (lf 3288702993) (lf 119311441764505) (lf 17114816731)) (node (node (lf 3422724115) (lf 16643981379) (lf 3422724115) (lf 3422724115)) (lf 4094074909) (lf 69825364418591) (lf 3178761)) (node (lf 14966579355) (lf 14430101703) (lf 7047258153) (lf 3178845)) (node (lf 1384615) (lf 7583965201) (lf 62129722499121) (lf 98965710602256))) (node (node (node (lf 13355786375) (lf 1335403) (lf 13355786375) (lf 13355786375)) (lf 1080961229026328720) (lf 14832853203) (lf 141304224522429)) (node (node (lf 10671562887) (lf 125358687682646) (lf 10671562887) (lf 10671562887)) (lf 1564735) (lf 141302345490593) (lf 3440927)) (node (lf 2214830097) (lf 1695949) (lf 893035) (lf 3506533)) (node (lf 1044928033423917192) (lf 14295916691) (lf 974965) (lf 92369177608216))) (node (node (node (lf 92919001325703) (lf 125355600674856) (lf 92919001325703) (lf 92919001325703)) (lf 12617949362) (lf 68725718556701) (lf 1153061709118554334)) (node (node (lf 14563877001) (lf 136354743648356) (lf 14563877001) (lf 14563877001)) (lf 4228358177) (lf 55531981545509) (lf 3408193)) (node (lf 1008894837821505680) (lf 14027432133) (lf 110016382146554406048989228) (lf 3539313)) (node (lf 4094042157) (lf 120960776315076) (lf 1859763) (lf 10940022812))) (node (node (node (lf 9961593105863934074886) (lf 136351522422836) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 1531963) (lf 121510330736797) (lf 1157564759124345056)) (node (node (lf 33537050976269) (lf 139654889193596) (lf 33537050976269) (lf 33537050976269)) (lf 6778691653) (lf 15638225063) (lf 3342667)) (node (lf 125905692598437) (lf 14027448519) (lf 13503521126143666798638) (lf 3441021)) (node (lf 3288719375) (lf 66526426882133) (lf 2039929) (lf 10940039198)))) (node (node (node (node (lf 4630585349) (lf 1335363) (lf 4630585349) (lf 4630585349)) (lf 62125695639569) (lf 136904298930389) (lf 2072701)) (node (node (lf 14161240211) (lf 17046683715) (lf 14161240211) (lf 14161240211)) (lf 8389107741) (lf 123710025097375) (lf 3326229)) (node (lf 1318945) (lf 7047012421) (lf 8121032745) (lf 3408225)) (node (lf 1368199) (lf 132506252353741) (lf 13577312604388730732592) (lf 117657408552976))) (node (node (node (lf 1630343) (lf 16643981347) (lf 1630343) (lf 1630343)) (lf 12148170899) (lf 1810525) (lf 1153060609606779068)) (node (node (lf 14429659271) (lf 138552827412566) (lf 14429659271) (lf 14429659271)) (lf 8523341855) (lf 141302345474209) (lf 3522857)) (node (lf 6509830169) (lf 1695939) (lf 1941739) (lf 3342701)) (node (lf 483375) (lf 51132995510293) (lf 974947) (lf 116558433779736))) (node (node (node (lf 92919001391241) (lf 136350717116456) (lf 92919001391241) (lf 92919001391241)) (lf 1564851) (lf 105181121517887267174711324) (lf 1148555359906676926)) (node (node (lf 32437673631771) (lf 16108052592) (lf 32437673631771) (lf 32437673631771)) (lf 1597507) (lf 107598678076771388835266596) (lf 3547567)) (node (lf 811043) (lf 13758931085) (lf 132507057823949) (lf 3252619)) (node (lf 7315365933) (lf 12617996333166656897094) (lf 8121131109) (lf 13087506460))) (node (node (node (lf 44533509398543) (lf 14228676692) (lf 44533509398543) (lf 44533509398543)) (lf 12685107379) (lf 1826911) (lf 3187075)) (node (lf 846764701413228684) (lf 97926681115943859833552900) (lf 16040648871) (lf 3391829)) (node (lf 99517413499013) (lf 16040714439) (lf 16175194287) (lf 3359103)) (node (lf 11879702695) (lf 53332287348761) (lf 17181909208) (lf 13087522846))))) (node (node (node (node (node (lf 1106053) (lf 15771877406) (lf 1106053) (lf 1106053)) (lf 11745419407) (lf 53332287332377) (lf 8389615707)) (node (node (lf 7674566190327676371080) (lf 15301640259) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 9224227824150620029082) (lf 53332690001951) (lf 3350935)) (node (lf 10551960982613844549658) (lf 1026937276964839618) (lf 130857051930790) (lf 3359063)) (node (lf 8412526037914533249156) (lf 1712209) (lf 17114718383) (lf 3539327))) (node (node (node (lf 13221568645) (lf 14362632278) (lf 13221568645) (lf 13221568645)) (lf 132503030849681) (lf 1008925627905638552) (lf 14020088513050138345532)) (node (node (lf 46731190509573) (lf 14227955796) (lf 46731190509573) (lf 46731190509573)) (lf 103915996946589) (lf 53332690051153) (lf 3277083)) (node (lf 53328528793625) (lf 5973352457) (lf 16175145129) (lf 3539297)) (node (lf 89464347790445215167578120) (lf 1728595) (lf 132507057660081) (lf 136349106503696))) (node (node (node (lf 1677795333) (lf 17046986878) (lf 1677795333) (lf 1677795333)) (lf 3557187621) (lf 53332555767885) (lf 14093884496544902529118)) (node (node (lf 1761439) (lf 131956428636256) (lf 1761439) (lf 1761439)) (lf 140200551866527) (lf 9445746397716005191840) (lf 3326251)) (node (lf 123705863954585) (lf 1053962173398220994) (lf 68727060930661) (lf 3342703)) (node (lf 1925293) (lf 102762974726246480931749908) (lf 1007667) (lf 15771828248))) (node (node (node (lf 95118293082253) (lf 116560312827956) (lf 95118293082253) (lf 95118293082253)) (lf 434201) (lf 123709890928845) (lf 141304358969569)) (node (node (lf 120407194837147) (lf 17046683755) (lf 120407194837147) (lf 120407194837147)) (lf 1614019) (lf 130307497435301) (lf 3457353)) (node (lf 1351717) (lf 6376005711) (lf 139104127590573) (lf 3473785)) (node (lf 12684992677) (lf 14967054551) (lf 8389566517) (lf 10469859356)))) (node (node (node (node (lf 1204359) (lf 139648580960286) (lf 1204359) (lf 1204359)) (lf 1450033) (lf 6510288921) (lf 17114833147)) (node (node (lf 7674638256168252833928) (lf 1925315) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 8389107771) (lf 52232909938719) (lf 3514795)) (node (lf 14966595743) (lf 1630279) (lf 62129454227497) (lf 3490135)) (node (lf 96218610196615) (lf 6510223437) (lf 62129856946257) (lf 9663963152))) (node (node (node (lf 1105927) (lf 15302156388) (lf 1105927) (lf 1105927)) (lf 132503030800529) (lf 8255168603) (lf 141304224768189)) (node (node (lf 10671562899) (lf 138552693194836) (lf 10671562899) (lf 10671562899)) (lf 851282596235411612) (lf 12986944728738600452128) (lf 3522845)) (node (lf 18143888220177) (lf 12101532535098593296392) (lf 136904835899561) (lf 3391845)) (node (lf 128104447385737) (lf 5839151123) (lf 9445818464107209818288) (lf 86871619387416))) (node (node (node (lf 79790579942186610048679940) (lf 116559507521576) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 93091568025196665124454420) (lf 68725987057693) (lf 14093884494345342271550)) (node (node (lf 10330573015638421438472) (lf 15301697636) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 140200551768223) (lf 13060772240729089523746) (lf 3506485)) (node (lf 123705863938193) (lf 7315497029) (lf 68727060930605) (lf 3457393)) (node (lf 1532067) (lf 120960776315090) (lf 2056403) (lf 139648178307096))) (node (node (node (lf 17043571204103) (lf 12080472116) (lf 17043571204103) (lf 17043571204103)) (lf 991273) (lf 123709890863261) (lf 141304224686305)) (node (node (lf 51129237069845) (lf 139654083887216) (lf 51129237069845) (lf 51129237069845)) (lf 1613893) (lf 1062975421309026468) (lf 3244363)) (node (lf 88253503491431971867082756) (lf 5302181903) (lf 1957999) (lf 3375485)) (node (lf 15906218125) (lf 1777753) (lf 8523817079) (lf 138548935098396)))) (node (node (node (node (lf 1597587) (lf 12080930868) (lf 1597587) (lf 1597587)) (lf 7583703085) (lf 136904298930391) (lf 17114816699)) (node (node (lf 1269907) (lf 16644595832) (lf 1269907) (lf 1269907)) (lf 8389107765) (lf 140202833862875) (lf 3326223)) (node (lf 14966579343) (lf 14430036103) (lf 8121098345) (lf 3277149)) (node (lf 11342766215) (lf 62128917192721) (lf 13577312605488510992464) (lf 9664225296))) (node (node (node (lf 1171591) (lf 1925283) (lf 1171591) (lf 1171591)) (lf 1466419) (lf 16846135515) (lf 139104127525053)) (node (node (lf 1302681) (lf 15772336214) (lf 1302681) (lf 1302681)) (lf 8523341883) (lf 141302345474265) (lf 3522847)) (node (lf 6509830173) (lf 1679555) (lf 909419) (lf 3178861)) (node (lf 1044931881915957384) (lf 14698602707) (lf 1007733) (lf 98966247473176))) (node (node (node (lf 84122371432581) (lf 11275165736) (lf 84122371432581) (lf 84122371432581)) (lf 12148162724) (lf 68725718491165) (lf 1153061709118554302)) (node (node (lf 118757994471560) (lf 138553766936676) (lf 118757994471560) (lf 118757994471560)) (lf 516129) (lf 107598678076773038304280644) (lf 3473729)) (node (lf 1335331) (lf 14832771277) (lf 110016824881924623630434348) (lf 3359091)) (node (lf 3288702989) (lf 1761367) (lf 1728691) (lf 92369446043676))) (node (node (node (lf 96217938927759) (lf 138550545711156) (lf 96217938927759) (lf 96217938927759)) (lf 4228358203) (lf 139103053717661) (lf 1157564758855909600)) (node (lf 85837127663781805736230924) (lf 5704818693) (lf 16040927399) (lf 3391821)) (node (lf 99517145063557) (lf 14966989007) (lf 13503584176538449985582) (lf 3473789)) (node (lf 7449485359) (lf 48934106603545) (lf 13872496543863466164312) (lf 92369580261406)))) (node (node (node (node (lf 2483200005) (lf 1597603) (lf 2483200005) (lf 2483200005)) (lf 7583703057) (lf 123709622493337) (lf 68727732019261)) (node (node (lf 46731190509587) (lf 17047249022) (lf 46731190509587) (lf 46731190509587)) (lf 68723570810909) (lf 140202833862815) (lf 3375385)) (node (lf 18144022470673) (lf 7047094343) (lf 16175145189) (lf 3440993)) (node (lf 1384489) (lf 123709085556881) (lf 132507192107241) (lf 123154966773776))) (node (node (node (lf 13356032135) (lf 16644333688) (lf 13356032135) (lf 13356032135)) (lf 1532083) (lf 53332555817045) (lf 1139548160517701820)) (node (node (lf 1761433) (lf 139652339056726) (lf 1761433) (lf 1761433)) (lf 69823216705567) (lf 141302345441489) (lf 3195179)) (node (lf 6509830161) (lf 1794255) (lf 1958123) (lf 3211631)) (node (lf 483363) (lf 102762974726248130400632900) (lf 974931) (lf 117657945423896))) (node (node (node (lf 684626317392527492) (lf 138549740404776) (lf 684626317392527492) (lf 684626317392527492)) (lf 1466535) (lf 139103322218715) (lf 141304359002361)) (node (node (lf 50029859676187) (lf 16643981419) (lf 50029859676187) (lf 50029859676187)) (lf 565315) (lf 107598678076773038304034852) (lf 3227973)) (node (lf 1351843) (lf 14832738445) (lf 132507057823917) (lf 3375481)) (node (lf 11879686309) (lf 12618104422856315822162) (lf 8121131093) (lf 116558702215196))) (node (node (node (lf 26939175837705) (lf 14362001475) (lf 26939175837705) (lf 26939175837705)) (lf 12685107355) (lf 53332690034775) (lf 3219847)) (node (lf 990879889489084556) (lf 125908377247941) (lf 130857454813382) (lf 3424597)) (node (lf 125906229502117) (lf 13893165199) (lf 140203907735759) (lf 3383707)) (node (lf 12819243183) (lf 8120901719) (lf 16712007896) (lf 116558836432926))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa5431f84770fd9 0x15c00c48f78512 0xa9c12d405180a2 0x5dc12d48f982fa) (w 0x23f6302864a91f7 0x3f247fc3a907bd 0xefa480c1e703d2 0x1dd438086210b8a)) (q (w 0x1cc4399868b0d1a 0x151c17a850d09be 0x16fc2e2864a8d1b 0x24163b9872e9207) (w 0xf761f185bf07b9 0x1b841f1c77f0e0d 0x1dc2484c3dd120f 0x243638e890b8ee6))) (q (q (w 0x2446256890f8c42 0x1402489c551089a 0x173c32a49158baa 0x24661d983ce922f) (w 0x3fc081827f01d5 0x18e42e783ce9237 0x247e3078638923b 0x1dbc490c77f0ef9)) (q (w 0x1254312864b1247 0x62492c6050be6 0x1d2a493c0af016a 0x165c31089299216) (w 0x24b632f891e9257 0x24be43a887710f2 0x24c63be877f0ebd 0x24ce383877f0df5)))) (q (q (q (w 0x1bb249ac7730da9 0x107c42949378eda 0x183c31e4939909e 0x24f63bf871a9277) (w 0x2506258893f8efa 0x1d5e34987570b95 0x198c30782a90c79 0x251633285fc9287)) (q (w 0x1bf24a3c5c909b5 0x252e38e89498ee6 0xea41f884ab0782 0x24f649e8706929b) (w 0x24f41ed494f8956 0x254e0ca850292a3 0x1b644aac7250e45 0x1bfa4abc2db0962))) (q (q (w 0x171432349598eca 0x18ea4aec3db12b7 0x198c49d495f8c1e 0x25863bf87489277) (w 0x12c24b1c7730e95 0x1c6437949658e36 0x259e0e083330d8a 0x25724b4c23d04a9)) (q (w 0x96a1b7c36f06e2 0x16e41e4495d82e2 0x1a1c36343c18782 0x252c1e246c78382) (w 0x25ae1f883a90962 0x12ca4b6c3b1079d 0xaac31e496f8e3a 0x25ce2f988f292e3))))) (q (q (q (q (w 0x9524bac477079d 0x77c0e849778472 0x1b2e3b986ca92f3 0x25ee41f88970031) (w 0x25f639987510e01 0x12ca4bfc4db078a 0x142c3e149819296 0x65428249838f92)) (q (w 0x261e1558254930b 0xf224c4c2c503a1 0x1c9438143c99302 0x263632f85fa9317) (w 0x263e0af81610369 0x1d824c8c7650ec5 0x182c32549939292 0x265e36281c0932b))) (q (q (w 0x1df24ccc4691275 0x65c0db496192c2 0x266e4c985f6832f 0x26762b1822b0b65) (w 0x624cfc90307bd 0x25aa3fec7f50ffa 0x8e44c349a1890e 0x2ec0588018930f)) (q (w 0x26961fd83dc9347 0x1dd24d3c89f1345 0x199445f49a98eca 0x13e42ff49ab9172) (w 0x18142a389aa935b 0x16724d5c6250c56 0x100c43349af8e96 0x26ce2dd86249363)))) (q (q (q (w 0x1f224dac9230c45 0x1ef24dbc7cf0cca 0x100c42749b98806 0x24d649a87709377) (w 0x6544dec265109d 0x27061f785fe937f 0x18642ec49c389f2 0x271e09687ae938b)) (q (w 0x15d419989370e7d 0x27263b2870a926f 0x1c7c4e5c7650dc9 0x19524e7c32f139b) (w 0x1d7434049d18c1e 0x1b0600286c113a7 0x15aa4eac4e90f85 0x275e27484ed03d6))) (q (q (w 0x15ac0f281eb0371 0x276e30d85d893b3 0x277615182a903a1 0x8e40cd89df84aa) (w 0x1f1c0b082650f6e 0x12942c686430cea 0x13e42fd81950f6a 0x278e38383dc93c3)) (q (w 0xc3c484c9090651 0x46a4f2c7bf090a 0x10c425680d9023a 0x1bb41998441075a) (w 0x15d43d7873f0cfe 0x191c15a82bd0576 0x1c4c38f878311fa 0x12142f987b90f8a)))))) (q (q (q (q (q (w 0x274c37744318c0a 0xf72389c333000a 0x10c44e9c68b0e16 0xc3c4f289e7871e) (w 0x15d24f2c7bf090a 0x181447e86470576 0x1f3424289e693d3 0x10c41a684a893d7)) (q (w 0x1c2c349868b0e36 0x27b61ee84850e0e 0x121418789e513d6 0x27b24f2c7cd0f7e) (w 0x27ae3e68485061e 0x1c7c218844d0951 0x25542584431890a 0x1b940d2832a93db))) (q (q (w 0xc3c4f584310d16 0x27944f387b50f9a 0xdec1bf8363061e 0x121401f82e90632) (w 0x19ac0ca87cd0f7e 0x104c2fd89e10f92 0x10c627c89c3135a 0x1892487c90f0951)) (q (w 0x279625989e1921a 0x275a0bec17d04ad 0x121c48449e7860a 0x3043da87af0a36) (w 0xbbc00c8391032a 0xc3c17489d713ce 0x13ec27c803f02c2 0x1362484c7c90f8e)))) (q (q (q (w 0xa2431149e78b86 0x136411c85c304aa 0x178c13281a30f6e 0x27be11c825693d7) (w 0x1dc437289eb065d 0x1d34344868b0e5e 0x1ed410d859d0e96 0x1f0c2a3850d032a)) (q (w 0x1f343e483911212 0x10c43e7865f0cca 0x1efc18c83350bf6 0xc3c17489ad0826) (w 0x10c64e184f9007e 0x18ac3028547136d 0x12141ed49098c4a 0x27524dbc5f3135b))) (q (q (w 0x275617782f50a8a 0xf5c4f5c4270bfd 0x27c621884f9094a 0x86c19489d50b39) (w 0x159427549d58a36 0x13e41f285fe93e7 0x27d6144825487cb 0x9524fbc2ab04b5)) (q (w 0x1edc11c85d90c5e 0xf940ca87b504ca 0xf964f887bf09f6 0x27e615282ad03a1) (w 0x192a4fdc16909b5 0x122c25889fd927e 0x1a1c34249ff857a 0xefc2e484d68d0b))))) (q (q (q (q (w 0x1a1e34486fd0e5e 0x122c500c0c70f5d 0x1bb433f873f13d2 0xefc2df83ab0666) (w 0x11242f287b90f8a 0x1e0433287cf0b1a 0xa5c4bb87b68cff 0x8fc2ec49e98512)) (q (w 0x7441db86191407 0x13a42ae855f068e 0x1f1c17782f50f86 0xe3c1c4867e8abb) (w 0x1a2c37f87710d12 0x17944f486250eea 0x112433287cf0c0a 0xcac0d283288c33))) (q (q (w 0x1a24371855d0c32 0xba44f486250ee2 0x13ec27c8161061e 0x17943df83151386) (w 0x1ed421887bd0892 0x1f3c30289f1032a 0x66c1f287cd0cca 0x1b8c3a589d4834b)) (q (w 0xefc17784e88657 0x17143e185450abb 0x1dc431289090c56 0x27a419586890dfa) (w 0xc3c0d287c90722 0x17944e184fb09f2 0x10c43de87cd0892 0x6961f281950f6a)))) (q (q (q (w 0x1c3a195c3e30edd 0x25a400c43e58e4a 0xb5447e443191f6 0x1dbc3c184ad0c4a) (w 0x1c2c349868b0e36 0xea42f983db0e0e 0xb5622485e50c0a 0x188230cc1690d19)) (q (w 0x2a41e1467f8c0a 0x17ea484c5ed0896 0x6960d289d589f2 0x12ca4f8c3910961) (w 0x145426d490d921a 0x252c256416982d2 0x281e1c884b2940b 0x151c274829710d9))) (q (q (w 0x282631086250a8a 0x12b24f0c9e10959 0x185c0e84a0b927a 0x24d649a8622941b) (w 0x283e14b854f0c45 0x1a8a374c7250dd1 0xbd41df46918d22 0x284605187d88d47)) (q (w 0xf0a509c9590ee9 0x1dd438186250b8a 0x1b34367868b0d1e 0x1a0c34080048d17) (w 0x1a0e2f2868a8d03 0x17cc1e189331359 0x121416a468b8752 0x1a3e1db89c485ab))))))) (q (q (q (q (q (q (w 0x1d1a366c2f510d9 0xd3c31047038d8e 0x13e41f485fe935b 0x2856015830c938b) (w 0x212250bc23904a5 0x8e44384a1984da 0x9b40ca88489437 0x74250fc267143b)) (q (w 0x151c42d4a218322 0x289615a86489447 0x285a360c6c10381 0x27342594a2782fe) (w 0x28ae13688609453 0x1972516c3910651 0x284c1e14a2f856a 0x9b40ca88609463))) (q (q (w 0x28d62e184d69467 0xcca51bc51511a5 0xa840e846ef8dde 0x17143124a39854e) (w 0x1bf43b883bf1477 0x1d443a74a3d8d12 0x167451fc7210e9f 0x27341944a418966)) (q (w 0xe4417a850d0966 0x29160b3825a9487 0x291e1df85c909b6 0x292617a850d0651) (w 0x292e46b865f11b1 0x293632f866511d9 0x293447a866b11dd 0x294648286e2949f)))) (q (q (q (w 0x17ea529c1e704a9 0x1d443734a558cd6 0x28460528a108dcf 0x13aa52bc0650205) (w 0x171c3254a598ace 0x1c4e21f87128b8f 0x12350c9490d41 0x217a33dc67d0cf6)) (q (w 0x28e412a467d84da 0x176252ec23914b7 0x150c5064a5f8136 0x28261778a08941b) (w 0x1dc41ed83bf0b76 0x1a4c34487070dfa 0x1794256871b0e3a 0xefa344c3a90892))) (q (q (w 0x179437e87711412 0x1a8635083c28d27 0x28260b0819b14b9 0x22d42a285c50ab9) (w 0x17944d5862b0c4a 0x21422aec7710dfa 0x13e44f549ab84da 0x27164e284a50776)) (q (w 0x282e2428a0b136d 0x26da52ec60f0cad 0xadc3814a618752 0x191c32581f90aea) (w 0x278e24289e294c7 0x654532c26d109d 0x29a60d289c514cf 0x10c250fca1f0349))))) (q (q (q (q (w 0x28ac0b0819113ba 0xba401f865f11d2 0xd6423183468863 0x104c1d883d1079e) (w 0x277a535c2e90632 0x29be0b08a6d8472 0x278a538c26d0349 0x1214258871b0efe)) (q (w 0x29ac1c883151356 0xc3c42c885b027a 0x29c40ca803f1386 0x19ac5348a1f0862) (w 0x2182218c1a513aa 0x176432e83a71416 0x113c0e8828104f6 0x9543eb81e70266))) (q (q (w 0xc3c11c8a0913de 0x270c27d84fd02c2 0xc641bd819b10b2 0x13e42ff841310a2) (w 0x217c174803f034a 0x13b2218c431032a 0x104c2ff49e3860a 0x29a60158018943f)) (q (w 0x299c0d2826d0861 0x188a218c1a5138a 0x1dac35249c5852e 0x299e49e84b08d4b) (w 0x29c62438a6b87ba 0x2182539c30507a9 0x176253ac851090a 0x197253bc3b50482)))) (q (q (q (w 0x28340e88a79858e 0x10c450e81a494f7 0xee20d2c1a504ce 0x74414085d90162) (w 0x66c4f7825503ce 0x2dc3fc44318472 0x12c453ec12d143b 0x2984383877f0e36)) (q (w 0x21cc43c8391090a 0x21dc434866b0cbe 0x17ec4e1830f10ce 0x13e42ff841b0842) (w 0xe445334a7f834a 0xcfc2188a7e94cf 0x106c21083190682 0xfc17481610bfe))) (q (q (w 0x10c60d284fb09f2 0x1fbc054844b0d15 0x11e447a81010bda 0x185c14288af117a) (w 0xa1625286130502 0x282a53fc26510bd 0x1f5c1d4812d0896 0x213c42887f710c2)) (q (w 0x18bc0804a8184ca 0x29fc32f862d1502 0xee42ec828501d6 0x97c06980b70162) (w 0x99443042858bf6 0x2a0613287d68c5b 0xcd419f82850bfd 0xfc174830f0632)))))) (q (q (q (q (q (w 0x2a0e20d85fe850b 0x15c0434285850a 0x10c40ca8284950b 0x13e427d89c3034a) (w 0x10c621085fe850b 0xa160d284f9050a 0x2a1e0d284f91505 0x16c2544c2bd12ad)) (q (w 0x26044844a8b8cd6 0x27824c0c3a90896 0x2a362f38297025a 0x5a2341c683049d) (w 0x15540ae882105ea 0x1db435f87390382 0xda42c785750e7e 0xd2c0ee82910582))) (q (q (w 0x12a432586470a6a 0x1cb43c186210c4a 0x1dfc3b2876f0e36 0x17cc1ee87070e16) (w 0x1afe24586050bce 0x278239cc2bd0c95 0x2a3e2f3829f0246 0xc62548c5470c41)) (q (w 0x5743814a9386f6 0xda40fc85cb0aea 0x7742c782910492 0x12a432388fd0a6a) (w 0x1e0c3ad86210c4a 0x1d94392876f0e36 0x1c1c385870f0efe 0x17cc1d48a610d16)))) (q (q (q (w 0x92622486050bce 0xa461bd841b0631 0x163e0d284f90861 0x922345c0b70ffd) (w 0x2dc4004703890a 0x1a2c2ff841b0e06 0x270c27c830f0b1e 0x2a4a2c7c285034a)) (q (w 0x15d21f5c2e907d6 0x1cfc36281c1141e 0x1db438c82c1057e 0x1bb4379864711fa) (w 0x1d94199876f0f06 0x1c2c22684410efe 0x179c1ee86bf0e0e 0x21ec45385f30c0a))) (q (q (w 0x213c24582491042 0x122c142830f0492 0x10c40ca89c30b1e 0x69427c831906c6) (w 0x2a32124c03f05d2 0x10c412488a10892 0x18140d289c309f2 0x2a0c2c7848b050a)) (q (w 0x18b2124c1a509f2 0x27241ed42c1832a 0x12b42dd89508b1f 0x18b6243812d151a) (w 0x18b2124c2490581 0x11244e1830f0752 0x1c7450342c1850a 0x4b42ae87730c5b))))) (q (q (q (q (w 0x13e416088b9052e 0x92433289c309f6 0x281a160c2850892 0x81c04246bf8892) (w 0x1c0e0328a848d8b 0xdfc45a89d70612 0xc64524833506ea 0x4fc3f0879d0722)) (q (w 0x1c7435f811d026e 0xa5c2ae87730dc6 0xba418788b71172 0x11241dd861d007e) (w 0x9fe13f82b08abb 0x22c08180ff03c2 0x28341218a5e8d7f 0x90e0b081fd03a2))) (q (q (w 0x1c3e30b82c50cb9 0x38c40286190fed 0x17438782b10202 0x15ac2748243011a) (w 0x6418486bf00ce 0x91430e81610e06 0x90e1dd86650bce 0x29ea30cc05d1501)) (q (w 0x23404381fd03c6 0x90c30cc7d10c32 0x4dc08e844902c2 0x254630b8a788d7f) (w 0x11e435f80b70f19 0xcfc1bd837506fe 0xba418c8341066a 0xeec30e84a5007e)))) (q (q (q (w 0x1c0c49346bf827e 0x1afa493c37506fe 0x69412482c109fa 0xa1427c84fb1386) (w 0x249e17489268d7f 0x20243d28a0f8632 0x4dc09f86bf0fd6 0xfc1748161023a)) (q (w 0xb041248665034a 0x1f441c889808d7f 0x297e0a2814b1012 0x21c1c8805d10b5) (w 0x1ab407b826500c6 0x2a44c086ff0eca 0xa5c1d484491212 0x1fac49388088d5b))) (q (q (w 0xfc17482428dff 0xdd41bd83350682 0x1ab437f861906fe 0xdd41bf847914be) (w 0xd0419a833f06f6 0xfc17481610632 0xeec30e84a509fa 0x1994160855d0892)) (q (w 0x13ec4e181a50492 0x90e35f828509f2 0x1e84160c21f05b5 0xbbc32e84e9056a) (w 0x18941df85450c06 0x1b643bc86fd0c56 0x1c8c38e87250ee6 0x11241c88a430966)))))))) (q (q (q (q (q (q (q (w 0x13f427d84f9061e 0xa1414b85e71386 0xbd427488d288f3 0x18ac1df854505de) (w 0x1c943b987790dfa 0xe4c25987230e3a 0xc641bd84790f4a 0x13ec27c803f05d2)) (q (w 0xa5c22485e71386 0xea435f8243050a 0xa1412486650aba 0x13e427d89c3034a) (w 0x92638483e08487 0x69427c8431137d 0x69427c8a830486 0x197430186928487))) (q (q (w 0x1a2438e847d0ee6 0x11241cb813f0966 0x283c3ca44798752 0x4dc09f87f90fb2) (w 0xba40b0811d025a 0x584507455d807e 0x3a230cc03f05d2 0xdfc4a8811b015e)) (q (w 0x186418c833f06f6 0x3a60a2803f05d2 0x21e407484790f29 0x1a2424387f905aa) (w 0xc3c21888670aba 0x121c3fc82cd10d2 0x1994439855d0d12 0x13ec18782d510f2)))) (q (q (q (w 0x219c14289c309fa 0x21a427c81a50862 0xaca074c243150e 0x25dc387811b83ce) (w 0x90e27e8a0913de 0xa042ec809b0771 0x8e44f781e703a2 0x66c27d82e902c2)) (q (w 0xc641a0833f12ee 0xba4543843101d2 0x27540d284f9007e 0x13b41ad84ea81d3) (w 0xa1621185fe834b 0x10f426b82ef07a9 0xa143e7437b8b86 0x3a427c88cd1466))) (q (q (w 0x18ac50983be88f3 0xa4412144fb85ea 0x9943e0886b0bfe 0xba40ca885304da) (w 0x231432f84f9007e 0x275423c866701d2 0x90e1d883d0807f 0x1ce2148c77f0e59)) (q (w 0x81c03c4479892a 0x13e618a8426840f 0x13f600a80110195 0xf0a2aec4170bf9) (w 0x37c4b3461988aa 0xa443be40df81ba 0x1a264b0859a8523 0x17ea349c41d0bf9))))) (q (q (q (q (w 0xb42356c5250ce2 0x140a35fc1c3038a 0x1bfe29086fd89a2 0x1c8e00480070195) (w 0x61c0c281e712ed 0x7420c3c72309fa 0x26a439847258b0e 0x249e26f86230e73)) (q (w 0x16ce2d784f70b65 0x24ce47f89330785 0xf12350c6a1019d 0x28c431249518bd2) (w 0x179430289bf88aa 0x162a4eac0a31387 0x29441964a0986fa 0x28c60158184941f))) (q (q (w 0x1d32519c4d10a01 0x1d242cd4a438eca 0x35c01282568e93 0x29e6509862894bf) (w 0x1d943984a7b878e 0x25f64be84d68e63 0x1b02540c07101bd 0x37406d806f00e2)) (q (w 0x1be08f81070216 0x141a038c5470c45 0x249a06dc56f061e 0x203206ec2f50a8e) (w 0x1b0645e88f5092a 0x249e26f87390c51 0x1e0c3b2870b07bd 0x2a364b0859c950f)))) (q (q (q (w 0x17fa399c7510e65 0x149430047518a42 0x9ec08d4a938ce2 0x1b9208dc25704aa) (w 0xe54198859d1486 0x68c1984a95809a 0x1d9439786e509be 0x16743a5874d0ee6)) (q (w 0x1cbe2e882548dcb 0xefc21e874d8c7a 0x2a660cd8262952f 0x17dc31289a90ec5) (w 0x2a6e2ed86051353 0x29a254ec3e30ebd 0x29a61e783d50136 0xf7a498c9310bed))) (q (q (w 0xea454ec5f7153a 0x3941434a9f87ea 0x17bc49888fc81cb 0x2a8617784da9263) (w 0xf0a551c02504b5 0x276a4c9c5f71326 0x276e17582ed0686 0x268a4bcc1ff12f1)) (q (w 0x2a7a552c0bf1102 0x24a42ce4a9f8be2 0x26d2553c6211253 0x17541294aa98512) (w 0x2ab62ea82569557 0x22f2002c6850009 0x2dc05f86c1153e 0x2c402880d68d0b)))))) (q (q (q (q (q (w 0x2abe2f9847880a3 0x2abc558c0bf1175 0xb6c369877f0efa 0x2ace4058605057a) (w 0xa0455ac5790cad 0x5f41594ab7858a 0x225c4d18ab71573 0x2acc479861d0472)) (q (w 0x51c0a687ed053a 0xaf44924abb823a 0x26261658988924b 0xaca55dcabb12ed) (w 0x7841188abd8396 0x2b060b38256957f 0x1d5436e86bd034e 0x15bc02683950b36))) (q (q (w 0x2ae40c582810cae 0x1af630e823904c6 0x1d5630e827b1571 0x23ca55cc18304ad) (w 0xa7455987550d7a 0x2ae446a850f0fda 0x225c4d189770472 0x5443d38147023a)) (q (w 0x1af655d88eb029a 0x225c3aaca5f1345 0x41a35ec6bd0472 0xf141df80ef81de) (w 0x1dfc3b286fb0d6a 0xbd41ef87070e16 0x1c1e2f483a907e6 0x11a45344ab39176)))) (q (q (q (w 0x17cc24a8ab29577 0x98a559c8bb057a 0xb2c32b8ac38412 0x2acc4564ac58c1e) (w 0x95c55c8abb11aa 0x225c05d80bf1346 0x51c405811d0472 0x2b14479814d0fda)) (q (w 0x238415482a303a2 0x95435e88f10472 0x8e444b87550472 0x1e9c0a880508d7b) (w 0x14644b86bd0432 0x1d8a35eca5304ad 0x1d842fb47559486 0x17f413780508ec7))) (q (q (w 0x95c25e8a6880a3 0xa245224a4394be 0x53455987ec948b 0x2ae446a8a5f023a) (w 0x225c4d183d70472 0x1662529c0b71016 0x18ac2b7877112c6 0xacc3f684550e1e)) (q (w 0x1af40a684b50512 0x151c2f48a5f04aa 0x198c478866911d6 0x143c11c8ab911aa) (w 0x23cc33488eb0436 0x235452188ad14a6 0x8e405d89a31572 0x1af44c444b5912e))))) (q (q (q (q (w 0x9bc25a8ab08e1f 0x8643d244b580a2 0xaf438342198436 0x1b0440688d7115e) (w 0x258e2f983d70fde 0x202440283f30d19 0x2a1a529c5e5124a 0x1f4424a8aaf07e6)) (q (w 0x18142f98a5308aa 0x2abc1ca8a8c94a7 0x1ffc455879b0a8e 0x258c3028a53114a) (w 0x3452183a70432 0x148427a81850bb2 0xacc140827b04c6 0x67c08e814d02a2))) (q (q (w 0x1424338866d0cce 0x1af405d80b70bfe 0x95414489ef02ce 0xa042ec44f58472) (w 0xbac17689db12c7 0x13d452f89a3111e 0x19b4333823904aa 0x11542f2892489eb)) (q (w 0x1340d3488f853a 0x1dc40c587730d76 0x115413d862b04c6 0x151c3f882b30f56) (w 0x5340a881670bc6 0x27bc14488d91162 0x290c0be8a5f0436 0x269c47789771572)))) (q (q (q (w 0x2ec27a889f11ea 0x19c433686670472 0x12d42ff850900a2 0x178c2a3893482fb) (w 0xa2445a811d05b6 0x297c15e86050436 0x22fc45c89771572 0x2fc5528801117a)) (q (w 0x19b43338239016e 0x5f402884b50ce2 0x115414e892480a3 0x12d636e86da82fb) (w 0xb6a27ac78705b6 0xad413146db857a 0x16724edc19b126b 0x2b144ef4a43872a))) (q (q (w 0x1c1a529c2390cc6 0x1fb446a8a8d8242 0x261c55c8495057a 0x8e405b89a31016) (w 0x294c47985f3112e 0x106445d88f111c2 0x2ace211841f115a 0x2aee24a8a8708f1)) (q (w 0x742563c5f30c0a 0x98c3348ab70336 0x80451c4ab79312 0xe1c3f6808f0e06) (w 0x2a5437284550f4e 0x23ac10d85470d1a 0x95c0b38029156e 0x179447089770d7a))))))) (q (q (q (q (q (q (w 0x145417a80d301aa 0x225c4d18ab911aa 0x202c56388f30472 0x22b41d48ab3016e) (w 0xfbc20c88bb083e 0x14613780510846 0x1892372c1df0465 0x2b144ee48978c0a)) (q (w 0x283432b4ab38472 0x27561d489d4956f 0x1f2c10d86ad0f91 0x2b26136805104de) (w 0x14843d68a8d0f85 0x125456387cd0556 0x1ebc1d485f3057a 0x2b2e1658a98951b))) (q (q (w 0x11543d68acd9472 0x1f1c29087c30d1a 0x2b3e3de85e50472 0x27ba568c03b04c5) (w 0x1f345678ad382ce 0x1f2454687cf1566 0xfbc2fd87c70d5a 0x1f2c2fe841d0f7a)) (q (w 0x2a36028826d04de 0x2a62567c5210f85 0x1f1c4ee8ad58592 0x179406e4ad78472) (w 0x14243028acf01bb 0x98c27b865a959f 0x2b663e782cd093e 0x17ec56b8acf0f99)))) (q (q (q (w 0x1af40e84acf8512 0x2b645698ace95af 0x1ef435687c9151a 0x8e42fd85fd083a) (w 0x9b4028826f0f96 0x3040628018951b 0x8e45468254959f 0x2b661f988fe951b)) (q (w 0x27bc0c384e507a9 0x1ef420e846b0bfe 0xb6c09087ad15b2 0xaf42f983d70512) (w 0x9543e787af092a 0x1dfc3b286d30e16 0x1ebc23c877d0f06 0x18142f98239033e))) (q (q (w 0x3743e1470b8f9e 0x2b3c4f78ab902ce 0xa2430282390f76 0xc6c3b982488ecb) (w 0x225c4938aa70ee2 0x10f42f18547074e 0xac53487c307a2 0x31456789ef1572)) (q (w 0x18142f982390f76 0xc8c553424995a6 0x10f42f18547124e 0x2ae40b38a690f86) (w 0x314567824913de 0xa243b287bd083a 0x1f3c30282390f76 0x1f2428d870b04aa))))) (q (q (q (q (w 0x199c33686710f9a 0x8e413787cb151a 0x926564826d00a2 0x372191c12105b5) (w 0xac4f7470b95a6 0x1c2c3de83b107a2 0x30c00c87510f86 0x14243dd82890192)) (q (w 0x25dc3e786050bfe 0x19b43e68667082e 0x1efc2ae86710f92 0x9bc13687cb0492) (w 0x57c12b405180a2 0x144385c1630493 0x1d962ef8a9e80a3 0x24c23bec469079d))) (q (q (w 0x2a430c49278bb6 0xea449949318bda 0x29a601383d09267 0x163e3c184950b1d) (w 0x9bc028826510e9 0x2a3421185fc951b 0x181427a8478953f 0xa74564c5f3057a)) (q (w 0x1f6443b88790432 0x19b433882650ff2 0x5340a88a9f0cce 0x2a34028811d028e) (w 0x2b3e30280dc8433 0x23f235bc6dd0d6d 0x2abc50e49b5936a 0x8c4d14adb8f02)))) (q (q (q (w 0x10f43ec80d70206 0x188c3108289053a 0x151c56d87730ee2 0x1dc630288650bc6) (w 0x21cc3b8875110d9 0x108c028887710f2 0x19c433686670432 0x8661328a8d153e)) (q (w 0x1443b8c0bf10d1 0x1eda10cc2650432 0x14410c89a384da 0x99440b421984ca) (w 0x25ca028c0510432 0x181423c42198be2 0x19642c08a0c88f3 0x28c412b49738cb6))) (q (q (w 0x24742eb85630ab6 0x107c23483cf07aa 0x1af427385689463 0x24742eb835b04ae) (w 0x107c23483cf07aa 0x2a3429e891c951b 0x28c6518841f08d2 0x23f2546c2f511ad)) (q (w 0x7a40c24a9f892a 0xe41034adb8052 0x81e0af8ada8073 0xc6230dc5430c35) (w 0xb9c183431985d2 0xee617583b8860f 0xc2a184c2e70611 0xb9c186430b85ce)))))) (q (q (q (q (q (w 0x162e29f858a861b 0x15aa2b4c53d0ad1 0x14f42b6456b8a7a 0x6160af81848adb) (w 0x28520c4c15f0311 0x10541214a1585ce 0x25e60af89788487 0x1562504c53f1411)) (q (w 0x14d42ab45598a6a 0x155629a85548aaf 0x5ba17ec2df05f9 0x14dc2bb416f82b2) (w 0x15d629b85748aef 0x269a267c539099d 0xfc453049a7908e 0x1c0e0a5870294c3))) (q (q (w 0x5a256dc5ef0c95 0x179430c41698bd6 0x11e62f984788c33 0x2a7a54dc5ef1535) (w 0x14f44ec4a9f8be6 0x26061f8898093b3 0x2b3a4eac3f713a9 0x178c4894acf8a1a)) (q (w 0x1a362f1868c9227 0xb521b7c49106dd 0x113c54742d587e2 0x87610e8a94951f) (w 0x1a1206ec50d01b9 0x1b0c0e046858bbe 0x1b0e37583328383 0xcca375c6ed0665)))) (q (q (q (w 0x1bcc19946ed8de2 0xcce37a83328de3 0xdca1a9c6f706a5 0x1cac26743738df2) (w 0x133e39484ce8de7 0x172a37ac7590b95 0x1dfc35845cb8eb6 0xdce3bf83728d63)) (q (w 0x1bd21a9c77306a5 0x1b7435746f58ee6 0x1b0e3b586c28d5f 0x1ae236ec76d0dd5) (w 0x1d7436f46b98eba 0x7063a181c08dbf 0x1aa2375c7430dd9 0x1c6437846a98e32))) (q (q (w 0x1a5e36886968ddb 0x1a72355c6d10d55 0x1b44364469d8da2 0xcf619e80188d93) (w 0x62175c2eb0031 0x206c00c42e785ce 0x1bc644680188da3 0x6216ec2dd0031)) (q (w 0xbb400c42e985d2 0xcde19b801885db 0x621a1c3430031 0x222400c46f7909a) (w 0x1c6643e80188df3 0x62394c89b0031 0x224c00c472b913e 0x1d6644080188e87))))) (q (q (q (q (w 0x623adc7bb0031 0x219400c475d910a 0x1db63cc80188ed7 0xd1a00cc7dd0031) (w 0x207c1a34017802e 0x3600683468ee7 0x1dca009c013068d 0x55c3684347906e)) (q (w 0x1bc641a86f08da3 0xbb216ec81d05b9 0x57437942ed82ca 0x133e0ae84ce8de7) (w 0x1be237bc8130ded 0x208c38c46f9905e 0x1ca642187288e33 0x1d0a395c8470e55))) (q (q (w 0x209c3ac47439076 0x1d6e3d9875a8eb3 0x1daa3aec82b0eb9 0x1e443b6476b902e) (w 0x663ea80188edb 0x27fa1b7c5f306dd 0x146c10e4773825a 0x1af40128184843b)) (q (w 0x5c4bd477f84ae 0x1e46470800d0026 0x1e6605d80b105cd 0x1eee05d80b112f5) (w 0x98a038c5e300e1 0x157c15947dd8236 0x96c12b84eb0476 0x206e2968179155a)))) (q (q (q (w 0x15a440fc1ed0c79 0x20de1ad85cf106b 0x11a448e83cf07aa 0x21960ff8234909b) (w 0x185c35e82b304a9 0x8f412b487d8ba2 0x151c521488182f2 0xd3c4b34885843e)) (q (w 0x136426d853503b2 0xebc18986809113 0x2362446c3df07ba 0x5dc12b489385ea) (w 0x229244fc2391137 0xa743ec49ff8a22 0x20d431c4a43852e 0x176c2ee88d6906b))) (q (q (w 0x126c1cc84c4952b 0x2b7e1da82e695bb 0x2b862ee85e110d9 0x25e2571c51110d9) (w 0x6dc0da8263058a 0x6542bc8527122a 0x18ac1bd807095cb 0x151c3a589051216)) (q (w 0x42a1bdc5e3110a 0x42c03981071502 0x2ec05886f680e7 0x2ec058876a9503) (w 0x17dc3aa859c95cf 0x14023aac517072a 0x151447b4ae9832a 0x281e2078a0691ef))))))))) (q (q (q (q (q (q (q (q (w 0x82c0424aeb827a 0x81c0814aed83fe 0x170c3104aef84b6 0x178c482890b09b2) (w 0xf0605183c095e3 0xf22579c3910661 0xcc21e4c44b0146 0x59c26d4a299452)) (q (w 0x291e2f48a4695eb 0x291a57bc1eb0ad1 0x17f2523c949120a 0x183c32c4af98826) (w 0x2bf611d825495f7 0x39257fc4811329 0x1cec2ac40e58476 0x24fc25645598dda))) (q (q (w 0x120621f848115fe 0x146628c850f11a9 0x252449089030785 0x2c06256871d0e36) (w 0xc2a581c6130c79 0xafc3254b058056 0x57426c882c857f 0x1adc0834b0782b2)) (q (w 0x151c26b4b098f0e 0xb7c17288871132 0x14ec31188e29617 0x18140384b0d8a6a) (w 0x2c4645788a5161f 0xefa589c6090c49 0x155a58ac2e305be 0x76429a86c30e6e)))) (q (q (q (w 0x1cde1668afa8aaf 0x136258bc19b13b9 0x23a458b4b198a72 0xa3c5894b1782c2) (w 0x2c6e39987669627 0x137a58ec0e10211 0x155a58fc34d06a2 0x14dc323455786a2)) (q (w 0x7d4085453b8a76 0xd4426b41f383e6 0x12c41b486469643 0x14d458c44898912) (w 0x154c0ea86229633 0x28d651a862283ab 0x752591c02b05cd 0x1be2592c55313ce))) (q (q (w 0x2c9e00680170026 0x2c8a594c5790a09 0x1d042ba4b2382be 0x14d429c84d69657) (w 0x2cbe2bf89d0965b 0xaa4598c56312bd 0x28962b78a249667 0x14023a3c7470ae9)) (q (w 0x2cca59ac57d0336 0x4c3ac4b338cc2 0x2cde45b8017001a 0x273625889cd0661) (w 0x12ca59cc5750c99 0x183459c49cf939e 0x1b744b3873f056e 0xeae1d583be8dbb))))) (q (q (q (q (w 0x193632785bb0c99 0x135a327c6130c7d 0xd64185473f8e72 0x2cee1e783d11673) (w 0x15f42824b3d8012 0x14942ff83e9167f 0x2d0e30289e09683 0x341854b458916)) (q (w 0xf3c1e88359168f 0x19542e685009693 0x2d2e29286650af2 0x3a432a85cd09fd) (w 0x19942928b4b0af2 0x2d364a483c49697 0x2d3e1d88413079d 0x28da5a8c65f12bd))) (q (q (w 0x2c8c1e84a378a36 0x10f43434b5393de 0x183c5a8863d0a8a 0x2d5e2a3859c96ab) (w 0x12b25acc3750745 0x57c1294b5b8892 0xa2451e4b5d82c6 0x151c3434a47948e)) (q (w 0x135a5afc5e90892 0x17a45aa4b61920a 0x2d8e113808a96ab 0xf0a5b2c6070c41) (w 0x2da62568b679296 0x24fe256893f0c8d 0x195a5b5c6050c8d 0x89c50681d1058e)))) (q (q (q (w 0x11cc48f422d845a 0x2acc4bb4b6d8ac2 0x2dc633a85fc96df 0x16c25b7c65f16dd) (w 0x1dc372422d845a 0x2dce103808f010e 0x1a325bac3790b15 0xd6c1854b778892)) (q (w 0xb8416f832896f3 0x291e2f18a4696f7 0x2df604680230115 0x26a25bfc18d04c5) (w 0x14024d4c5bf0b8a 0xfe32184ff007e 0xfaa4e2c9c510bd 0x25c07543eb807a))) (q (q (w 0x2e0e20d85fc9703 0x2e1625689550ed1 0x12c25c3c2710f69 0x4ee09d8b898726) (w 0x22c046802300d9 0x2e2e33685fc8047 0x264a5c6c6670bf9 0x18e24c9c3f50752)) (q (w 0x2e462ad8b8f8cde 0x214424a83ff133d 0x1b4c1f18921017e 0x17bc15e821f05b6) (w 0x19bc42e886110b6 0x1fdc08e866d0cc6 0xa240a88793028e 0x17cc3834b9392ee)))))) (q (q (q (q (q (w 0x214442a8b95892a 0x8e454080bf1572 0x213c43082bd023a 0x25dc5c98a311566) (w 0x51c0a687f70fae 0x1c1a518c81310b2 0x86409082bd092a 0x24e43eb885510c2)) (q (w 0x2ae44288a530846 0x2fc3fb8a5f130e 0x8e451880b71502 0x28c6252881310b2) (w 0xf52529c4231715 0x9a442e4b9388d2 0x28c44248a53172f 0x21840be88509463))) (q (q (w 0x108c2f28b8d0aba 0x51c3fb8a3110be 0x26ca0bec14d0fae 0x1d844c585f70ef2) (w 0x26a417a8a47077e 0x2a024d4c5e50812 0x26a442a89b39572 0x26ca4d4c23908aa)) (q (w 0x144442a89b38472 0x217413488491352 0x5343eb829d02fa 0x16ca0beca3110be) (w 0x216c25d84670ada 0x1444015837b07aa 0x26cc1318855030a 0x46c12a8257157e)))) (q (q (q (w 0x9a442482390d7a 0x1f5c14e81510f26 0x213c518885f029a 0x12ee252817d1272) (w 0x213c25d869310b9 0x1d4442a417d82fa 0x1b5448580710977 0x181415e821f05b6)) (q (w 0x199c338886110b6 0x2afe01581848b67 0x213c1ea86bd04ae 0x26cc42a85111352) (w 0x217413488490472 0x5f425e84c10b66 0x1fdc3eb8793053a 0x4740a3814d02a2))) (q (q (w 0x35a0beca3110be 0x212411c88490efe 0x21845668aee9353 0x1f5c05b87f708f2) (w 0x291c490843d08aa 0x17c42fb87610ebe 0x106449c885105ea 0x215428889a907de)) (q (w 0x176c252881310b2 0x212249cc8490472 0x26cc49c49a99366 0x28c442f82691092) (w 0x1d443bf493982fa 0x2b3601986f70132 0x15142a384ef10a9 0x2e6449486229733))))) (q (q (q (q (w 0x179442d8395043e 0xa1442786710a12 0x1e4c14483d10bfa 0x9401385d50bae) (w 0x181452f80571546 0x21245c680d710c2 0x212406b8acd0846 0x16cc2fe49298846)) (q (w 0x108c02b87930252 0x2b362a38a348b67 0x2dc3fb85b301ad 0x108c49482971502) (w 0x28c442f893910ba 0x172453d417d82fa 0x262c1e345b38b86 0x18a426b85c50e6a))) (q (q (w 0x17da1e3c5e30b66 0xdd418c45b38812 0x24a62a284f08c53 0xf4249cc4231719) (w 0x1c6c1f183df074e 0xe4c095843d0956 0xfec3c983d5090e 0x15c01387f70be2)) (q (w 0x2fc54080b710a2 0x28c606b817d10a6 0x218432f888510bd 0xf7c42a885b0be6) (w 0xf8c3a787510a4a 0x10f4254871b0e42 0x121c1fc8393074e 0x17f43c983d107aa)))) (q (q (q (w 0x214402b80270fee 0x35c05f8a81016e 0x21742188a7b8a12 0x28c60be88531462) (w 0x121c5ccc0b70fed 0x214c05f8b9b90a2 0xa5c5664b9d82fa 0x17141ef4acd8bd6)) (q (w 0x197c43085f3155e 0x149442d8acd10be 0x241448583e31242 0x1424256871d0e36) (w 0x2dc3fb84310bfa 0x10f442a83f9023a 0xf441e782ef060a 0x2a04518817d10a6))) (q (q (w 0x197c4304b9f973a 0x2b341ef885f0be6 0x1c6c482890b07c6 0xfe41c884b10e3a) (w 0x2184563885e959b 0x2b3442d86650cd6 0x21541fc80b70fee 0x2712566c2ef060a)) (q (w 0x216c32f885f0a8e 0x16ec2f9852510c2 0x1c6c48583e307be 0x214c1fc84ad0e3a) (w 0x24f41ef49c58bd6 0x10f44e24ba1895a 0x10c42848acd07aa 0x214c08e83a70bfa))))))) (q (q (q (q (q (q (w 0x2a04518817d0976 0x21424e2cb9f173a 0x27164e28a31817e 0x28c2566c39314d5) (w 0x27145cb4b9f890e 0x2e5e28b85f6938b 0x1e4c5d1c05701ad 0x2a0405b87f70256)) (q (w 0x111c3894ba5823a 0xbd44b583bf0142 0xc4c4a4875110aa 0x12c4535871d0622) (w 0x17b442b884b1022 0x2682389c3f10752 0x17b438980ab05ee 0x149452686008e27))) (q (q (w 0x12b42f9844910c2 0x25241f1871d11fe 0x25ae42d84030df6 0x52c06b80571501) (w 0x1e4c4b589090fae 0x100c38983930722 0xbd425d47138752 0x268629285fe92d7)) (q (w 0x216c5d3c66b0bf9 0x12c4224839110be 0x28c25d4c403095a 0x21744e2884f0e26) (w 0x5f4429812d04d2 0x18ac3328a228e27 0x1c74302890b10c2 0x1c4a4e2c4ad13c2)))) (q (q (q (w 0x2e640be8853173e 0x288e1cb859c8e27 0xea42f884871741 0x2dc5d288510fee) (w 0x217a202c405017e 0x29025cfc849130e 0x25ba5d5c21f072e 0x112417a8393148e)) (q (w 0x8f437b496f8a12 0x35c019877f00ae 0x25bc2ff4bad8296 0x213c5cf89bb027e) (w 0x112442f4b9f9092 0x2e7c42e8987080a 0x214c42a8bad0f26 0x1c4c424884f02fa))) (q (q (w 0x2e7c38989a8973f 0x2d402b86f69353 0x2e7e0a280d7015e 0x21845d6c66510b5) (w 0x2ea4259848b0722 0x21841c887729753 0x17145d3865f10b6 0x291c1df885f0b7e)) (q (w 0xbd45d4871d1292 0x2ea642785e91376 0x112c5c185ff0a12 0x1f5c3a88855026e) (w 0x214c38988491352 0x1a8a5d7c84f02fa 0x121c256871d1292 0x2ebc42883a907e2))))) (q (q (q (q (w 0x21542f481370896 0x214c4d487d70ea2 0x1fda5d7c84f02fa 0x2e7e3c98baf173e) (w 0x2ebe2cd8a3f0965 0x12ee42785e90975 0x26ec42a896f10bd 0x17fc427852b174e)) (q (w 0x25ac1df496f826e 0x252405c88510752 0x26ec1cb84b30e3a 0x213c225896f10b6) (w 0x1f5c0be8853026e 0x2e7c38988491352 0x2ea442a44bb8976 0x17fc28485fd0ea2))) (q (q (w 0x1c4c42484bb0fee 0x214c09b884f0896 0x12ee4d487d702fa 0x214c3eb844b0809) (w 0x25ae2888854880b 0x213c25d840510b9 0x2e82202c9a902fa 0xfec25dc3a7087a)) (q (w 0x29d41e883d512df 0x2fc2f7802b10a2 0x2b1412b88611502 0x27743eb81370472) (w 0x214c40988590556 0x10142fe885d02fa 0x2afa4d4c7131092 0x18ec1e881eb09ce)))) (q (q (q (w 0x95412d85d10bae 0x1c4c42484051352 0x26a64bb884883d7 0xac54049bb8e26) (w 0xf3c1ea85d704ae 0x10140f589bb0c6a 0x6120f5c7131092 0x2ce24ddc02b09ca)) (q (w 0xf441e787510056 0x2afe12a825b0bae 0xe404485250dc9 0x1dfc05b826302aa) (w 0xcd41ab835f0396 0x11ec15989b30236 0xf441ea83b301f2 0x214c2188a7b1376))) (q (q (w 0x8e435e825704aa 0xf542f8896e8dcb 0xac428848707a2 0x2e9454080bf0fee) (w 0x95c372885d016e 0x10140be88530472 0x7ae0f587131092 0x1af42ec84e30309)) (q (w 0xcc06b440584ae 0x1b962e28ba089c7 0x2ab4276471393c2 0x2436486862a92df) (w 0x29ee12b86bd0309 0x29da562c3b307a5 0x272456c4b3989a2 0x17cc3258b9f8f06)))))) (q (q (q (q (q (w 0x2e96301860f10c2 0x21542f482f50d0d 0x1c742fd85090a42 0x217413489a89753) (w 0x2ece29285fa9763 0x2ea4254839110b6 0x18ec31e8545087a 0x218415e8b989753)) (q (w 0x213c5d4860f174a 0x214c20d842110a2 0x2ec40f583ef02fa 0xbd4343874a974b) (w 0xe4442a85970bd2 0x167c0e8885b0ace 0xb3c21e85090ade 0x17ec32a8545058e))) (q (q (w 0x2d4432c87f70c7a 0x29d442784870c1e 0x216420d842110a2 0x2ec423e83ef1026) (w 0x7ac0be8853174a 0x167e09b89808acf 0x1a1e1e2824d09b5 0x1fdc1f1812d12c9)) (q (w 0x14024c0c0b707be 0x1a1a5a8c4ff01d2 0x1a1e2f48949120a 0xea42f983911301) (w 0x213c4308a7510b6 0x108432f866b10a2 0x214c2b38bb10836 0x159e0f583ef02fa)))) (q (q (q (w 0x2e9609684870961 0x215417a850d0d0d 0x1fdc5d2871d09a2 0xe440f583ef016e) (w 0x2ea6266817d10a6 0x2152351c5e90d45 0x1c744a486a309a2 0x1f5c22581370966)) (q (w 0xfbc5d488490556 0x214c1c8856703d6 0xb3c32c4ba982fa 0x121c307865f0fee) (w 0xb3e1eb847d14ea 0x140c430830f14c1 0x14845a885870412 0x12cc4ee871b07c6))) (q (q (w 0x112c48481371092 0x26025d8c81310b2 0xe440f583ef0be6 0x195a5dac17d10a6) (w 0x183c4c4865f0b0e 0xab41678bb510c2 0x21645d887d713f2 0x10942b383ef1026)) (q (w 0xe441eb81eb0776 0x2ea65d4817d10a6 0xb3c34385bd1301 0x1f5c15589f91092) (w 0xbd428686a30896 0x21644a48ba910aa 0x10942b383ef1026 0xe441eb81eb0776))))) (q (q (q (q (w 0x2e62167c17d10a6 0xe44167871d174a 0x5f442981eb07de 0x26063358bb2859f) (w 0xeec21282cf10b6 0xb3e1eb81eb02fa 0x14445ccc75f0bed 0x21541f185dd1753)) (q (w 0x21245cd89b307be 0x108442e82690be2 0x5f442982cf109e 0xb3e1eb81eb07de) (w 0x144421e8b850bed 0x26cc015885507a6 0x2e1611c82571502 0xaac5cd87d7026e))) (q (q (w 0x108442e82691092 0x16e41d383a9109e 0x214c1eb82cf0b7e 0x159c0f583ef02fa) (w 0xf8c1ef42cf9462 0x2e143af83a70acf 0x17c409685110bee 0x10945cd87f710aa)) (q (w 0x2fc05b89b310a2 0x212442e83ef10a6 0x7ac42e85db04d2 0x26ce0be82cf10be) (w 0x1994518c52b0bf5 0x148426884e8970b 0x21545d8c5451737 0x28f4351862b05de)))) (q (q (q (w 0x2ed62f289491216 0x2ede03b81fd0109 0x23f25dcc28912ed 0x19944308bbb8be6) (w 0xb5c42d85250bf6 0x1e0425484ad0722 0xfbc5dc8bb50e3a 0x108442784490752)) (q (w 0x26cc0f5841b10a2 0x5f442982cf10be 0x19941164bbd973a 0x14945dd88610af2) (w 0xb5c3c9885b0fee 0xe1c1c98391025a 0x1c743c084a9095a 0x2ef44248297176a))) (q (q (w 0x213c1d48449173a 0x26cc20d842110a2 0x7ac1f782cf10be 0x204c42c817d10a6) (w 0x7ae5658a5a82fb 0xff4256844f0fae 0x8e409e881310b2 0x5f43da82671092)) (q (w 0x101c5ad422d8e3a 0x5f420787b4859f 0x31459183d29367 0xf7c3fb83a70182) (w 0x21842f98605155e 0x2d3c428822d16b7 0x26cc256843d13de 0x1c743c082cf109e)))))))) (q (q (q (q (q (q (q (w 0x99c424813d0e12 0x5f43da827110ba 0x26ce1068ac2845b 0x60c06080c50ded) (w 0x178c56388550fee 0x2b543fb4ac38b72 0x2ef611c8ac7173b 0x19d43c982270b59)) (q (w 0xf4c4dd85fb0276 0x21441fe89ef094a 0xe9c5de4227969e 0x2b0c3118545044e) (w 0x242c30e88610c0a 0xa2435e89ef045a 0x204c52d89b304aa 0x12c41c3823910b2))) (q (q (w 0x1f5c5a7885107fa 0x99c424843d089e 0x1ed409e827110ba 0xa407f422782fa) (w 0x32c37b8115021e 0x4562e783b50cba 0x26ec2fd83911759 0x98c0cc811507a6)) (q (w 0x4f425882270596 0x21441fe86bd13de 0x296c4d9843d169e 0x2164409844f0fae) (w 0x217413388490472 0x4560be87b504e2 0x8e442c881303d5 0x5f43da82671092)))) (q (q (q (w 0x1c6c1f1892116b6 0x2d3c42883fd022a 0x10f422787d713de 0x9c442e82671092) (w 0x2b0a08ac17d0f6a 0xf3c0ccc85107de 0x6620f5c9ef169e 0x101427083d1143e)) (q (w 0x7ac232861b0bb2 0x8e412a82b310c2 0x60c0e1861d0396 0x6664f785e310aa) (w 0xec442883fd1585 0x95414488970332 0x9c442e823913de 0x5f43da82671092))) (q (q (w 0x212411c8acb10c2 0x242c0be87b504ce 0x2ad20ccc115045a 0x21842a3885b0cca) (w 0xa042f188970c56 0x46c55c81d110aa 0xa7430e89770d7a 0x8e44098a5b0fae)) (q (w 0xa0459c41eb90b2 0x95435e818503a2 0x8e440986f713de 0x4540cc81eb10b2) (w 0x9c442e822d1216 0x5f43da82671092 0x1fc0428792822b 0x45401d87dc80ff))))) (q (q (q (q (w 0x204c0cc8a5b0c3a 0x99c42488590472 0x2182042c17d0f6a 0x1fdc15a8a9f0e1e) (w 0xec062885104c6 0x8e440988590192 0x1c6c49082671092 0x4f4042884f059e)) (q (w 0x195a01dc17d0f6a 0x2ae44d98855138a 0x30c3eb86f71472 0x23fc1e188510146) (w 0x180c2dd85c51312 0xa2444b862510c2 0x204c42c82550d7a 0x217413388490472))) (q (q (w 0x8b4485894904e2 0xf8c22485e5080e 0x21442782cf0e36 0xec0be87b5027a) (w 0xb6c0a9807e8077 0xad4164820b03fe 0x3dc54c80630082 0x12d434886af019e)) (q (w 0x101c05184ad0e4e 0x261c3eb813d094a 0x8e412a89dd0512 0x204c01d885f10b2) (w 0x5f43da82671092 0x2be431a8b4e80c7 0xf4c015840480ff 0x21842f98ba1074e)))) (q (q (q (w 0x214431a862f0cbe 0x2e72042c25500fe 0x17cc5d085c5155e 0x24840428ab310c2) (w 0x27744f784ad0e36 0x1fc428881310b2 0x21441fe823904aa 0x4f4031884f00fe)) (q (w 0x8e412a803b10be 0x9c442e82671092 0x32a031c17d0f6a 0x26ec1e983b515aa) (w 0x277435e89ef0bf6 0x95403f881310b2 0x217413388490472 0x2160be87b504e2))) (q (q (w 0x2b540cd86ff030d 0x216c1c88a6b061e 0x21441fe80850cd6 0x10f4225884f00fe) (w 0x9543eb89dd00c6 0x204c42c898713de 0x99c4248239027a 0x5f43da827110ba)) (q (w 0x1bfa01dc03b10be 0x21601e8063833a 0x61207bc23915a1 0x1c4f786bd00c6) (w 0x9c442e803b007a 0x1ed413388490472 0x19ac518403b82fa 0x1c6c2e2856680c7)))))) (q (q (q (q (q (w 0x4562f984b10ee6 0x12b20c3c2f50781 0x13445a8419993fa 0x14842fd41eb8a42) (w 0x8b644686ee844f 0x15c4188836f06e5 0x165a1b7c92107c6 0x17cc499437392c2)) (q (w 0xec23e8b4a8783 0x5f43da827110ba 0x212411c86bc880b 0x11960be87b504ce) (w 0x196c32c89b31419 0x216423284e19312 0x8e401d847d1026 0x5f43da82671092))) (q (q (w 0x1de44aa8aea8c5f 0x21542f185470c56 0x28e43eb844f1572 0x101442d881310b2) (w 0xa24317865f10be 0x8e406086f712ee 0x9c442e82cd01ee 0x5f43da82671092)) (q (w 0x8e416682630336 0x5f43da82671092 0x242c51d8bb48caf 0x281c12a871d0512) (w 0x8e409e84490bca 0x197c42f840510b6 0x99c424840f0c5e 0x5f43da827110ba)))) (q (q (q (w 0x95c35e89ba880b 0x287c20983b107a2 0x9c442e8405109e 0x1ed413388490472) (w 0x1fdc243885102fa 0x1fda202c03b0cae 0x218453a848b018e 0x1bda01dc03b080a)) (q (w 0x101655c83cf076a 0xf12317c0f1020d 0xf8c1f0465792fa 0x1bfe1538a268d5f) (w 0x1c1c42f89870fad 0x1fdc0928495158e 0x21840e885f30592 0x11944bb898904f6))) (q (q (w 0xfbc4098859056a 0x213c2ae88510752 0xec42985fd0d26 0x21242fd852110aa) (w 0x1ed4138885d04ce 0x2164537446582fa 0x8e423282630336 0x5f43da82671092)) (q (w 0x1ed413389a88e1f 0x284c1e3496182fa 0x1f5c05184550c32 0x151c4b082891472) (w 0x98c0cd870f10be 0x216c42a82f508ca 0x213c1d486ad0a42 0x1a4c284885107de))))) (q (q (q (q (w 0x21642fd855d0bfa 0x8e401d88531026 0x9c442e82671092 0xf521e3c17d0f6a) (w 0x1dfc5b98b230972 0x10740a480c113de 0x2754557884f0fee 0x218430286710472)) (q (w 0xf1c336885f0cce 0x212407b803b10a6 0x1ed4138885d04ce 0x5264b0828902fa) (w 0x99c42483b116a5 0x1ed4138885d082e 0x119601d885302fa 0x213c22a840b030d))) (q (q (w 0x52442880c308ca 0x25643a788850f26 0x1dbc3ba87771242 0x216c269850d00e2) (w 0x199c43086050ce2 0xa241e3866d10be 0x204c42c8a390fae 0x99c42480f712c2)) (q (w 0x5f43da827110ba 0x21420a4c03b10a6 0x107420b884f13aa 0x1f5c0a488550ea2) (w 0x218440988591472 0xf1c336885f0cce 0x99c424803b10a6 0x5f43da827110ba)))) (q (q (q (w 0x98c0cd89610512 0x1ed413388490472 0x1074202414982fa 0xea4492884f087a) (w 0x1fdc2008ac71586 0xa2406180c110a2 0x2ae437b89ef04aa 0x217c33388610472)) (q (w 0x99c42483c70cda 0x5f43da827110ba 0x1d420c3c03b10a6 0x2140c34405882e) (w 0x5f43da827110ba 0x11e45548976810b 0x32442880c50fee 0x218430282671092))) (q (q (w 0x21542a385e30cce 0x217c338885b010a 0x9c442e83c70cda 0xec429817d0f6a) (w 0xb0c56a8ad6830f 0x52411c881310b2 0x5f43da82671092 0x1943bf8aec8817)) (q (w 0xb4415986f7029e 0x25dc428827b0186 0x102c3fb86bf08f2 0x1d3c28688850f26) (w 0x8e43b787771242 0x19c442d82671092 0x19b442f866710c2 0x1ed4138885d078e))))))) (q (q (q (w 0x52401d885302fa 0x5260c3808510aa 0x1ed41338bb91091 0x524311414f82fa) (w 0x21542f18547029e 0x216c42f8605010a 0x199c338866d10c2 0x214c138885d078e)) (q (w 0xee0be87b50076 0x110423f83ad1741 0x2c2c58d85f6810b 0x35a0a4c8870a16) (w 0x14a42ff414f80b6 0x2c520c3c41b02fb 0x2c8a168c4490bca 0xf4c12d8255047a))) (q (w 0x102e2b781ea878f 0x121422581370959 0x48c5d0446587e2 0x107c1e7470f890e) (w 0x1ed60bc825a8f27 0x35c06b1235 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,15089733908562725355524),(6,1053962173398220933),(9,1053962173398220935),(11,1053962173398220947),(12,702641815212294172),(17,515044718053547161499015979150),(28,113260906135695),(29,1376296),(31,1148554810150944994),(40,1843241),(49,139104932995301),(53,544759511306622051278887469189),(55,389300641935207681905832887037490209366020),(56,14020088513050473963580),(57,3189150858733424164177580376735061221398781969),(63,1139547609352544445),(66,37783285731457754704044064),(109,124255954919495),(110,37783433377473435774976036),(111,17613853160286055090968586459025743899),(114,75564874335441879479607453),(116,136902553690209),(119,708130115659372099509044879381),(123,12752167047),(138,314466089897996495040593264671),(141,1135012121605980316),(157,12986944728738331566097),(164,623990693036193246785116504131),(167,972870438983245957),(180,13134536697924198768681),(183,10773132750418941878276),(190,16711876777),(194,1026915284316102788),(195,136903627448473),(196,1026919682631049348),(203,1044931881915711623),(204,2576168112700238546999185020272672),(210,1044961022799618212),(224,14794766160564486242338),(234,114852565098911131976998957),(245,136905171443809),(249,10551960975468025610271),(259,125355601207437),(268,139654620700759),(270,4169450597801190039569),(275,17181909221),(278,3813588059840100953666047759917634908408004612),(289,118211795779737),(292,12148162723),(319,1135011022027194523),(322,136904768757913),(328,3137893),(351,115457101795695840444506143),(352,11806425148020893155345),(359,106390084249006641368006681),(360,12544348973408136634435),(362,4686035998007800537158),(366,80273342496835),(371,887298196832829572),(372,896305396087570564),(373,950348591616016516),(374,124804368744580),(382,11953940565911115702276),(387,125358554316997),(388,116561924366468),(389,125358017388676),(390,125358554259588),(396,117661570228358),(401,11806195463339580317725),(405,3121495),(409,15053020595190753755202),(411,923326993851793540),(414,932334193106534532),(417,986377388634980484),(419,119860593524899),(425,126034501605920164077404172),(439,1022576860013884418950655770703),(441,14130714927699797540944),(445,534854476883373740126638669841),(469,102762974726249779869425732),(476,981902380739747986),(480,314471832295657679477908611092),(483,8117526774614171492486),(484,2352999700990719471290939779293209),(494,1540282755513507910),(497,3383639),(498,3514711),(501,1827015),(514,136904567431383),(517,136904566497377),(536,136904768659609),(562,12987079838376353505309),(572,1720444885033213983),(576,314472436869243447634991497248),(580,7748752016770491319457928652120096),(602,3547457),(605,547233272554991255436640575520),(615,222108060508226),(624,77380661348778229594685602),(625,118757994471559),(634,1724912746170286112),(636,8265118742703144231064),(637,2535588435190296797494609988698172),(638,117658684211352),(652,1117018059497611305),(669,1720444884563615838),(682,13429734148748914294828),(683,307042983687532610109160570929),(684,2515288693821595319438654726225964),(686,140754200305879),(691,15237542081323072151634),(692,1080994217999302828),(693,1135039063399170220),(694,1135037413527748780),(698,1648379043718479918),(699,1648386740299874350),(709,1144046262788145326),(711,948300457841202021045948170271),(719,3579060210201847570461),(729,13872496543863466164309),(739,14093884494344268267571),(741,129359564235807841105625138),(780,102763306749625409193877524),(781,1144052860663316666),(788,117661771554950),(790,15348200029416728494112),(791,708130115659372115452030607389),(806,1720444884026638398),(807,1139540462862303419),(811,19275996696640531701773557191911440404),(829,14351864145614343290884),(830,138549740404761),(831,14020097521899197530204),(832,14647012050793696116740),(833,20771540421460900840649393269991833620),(834,76776087393661023037489237),(835,8458022326779910829354518493823029),(836,14130714927699528908848),(837,116558500888606),(838,37783101282031965873807396),(839,1017933926738911410),(840,3547417),(841,140754200305877),(843,3350799),(846,3350805),(848,2352987321590326626475598363656200),(849,12544240884268300673106),(850,3186971),(852,3318043),(853,3350811),(854,16712081633),(855,15237542078024470118470),(856,3383583),(859,3547423),(860,3252517),(862,12148162733),(863,139650795937950),(864,9372081014208897974367),(865,14352044320389790793794),(866,53199193175658590463164552),(867,15089914065743839068194),(868,3350833),(869,3416373),(870,1026919676791791668),(872,80273342496803),(877,11806488197315359408159),(878,4259615214973086965939501976721855833262358562),(879,3252549),(882,304568916554973918433905401888),(883,3481929),(884,3514697),(885,14794766178158820032578),(886,14942340130748496445506),(887,14610298737421724516418),(888,80273342496875),(889,224307083763778),(890,126035018231867610875183154),(891,756685010740740136),(892,1026900988382969956),(894,127558718374054),(895,125906229502109),(897,7674552683927042113669),(899,2393574425531799634093971677110301),(901,1482915),(903,292183169117072673797705031709),(905,20771581045703950444968155034079952928),(908,954843394345042004),(913,117658348617861),(914,9408915966558156980386),(916,1134987379439861884),(917,1143994578694602878),(919,16845865141),(920,3449189),(921,3481957),(923,1153061709319749791),(924,3121509),(927,115154464449364470646194244),(929,1080944183911415920),(931,1837530228068040750),(932,15200626083974682902576),(934,1153060607593250997),(935,3481969),(936,16711983320),(938,299617157098894249324284608529),(939,124826092412252981700476978),(940,963850593599782998),(941,684627416702812184),(942,1008886589873487968),(945,15348236069760230293592),(946,544992735825420373),(949,810728206269186100),(950,657604719426961424),(952,98966314860596),(953,38387896309796549677416479),(958,1139534415280120018),(959,1026920232789541001),(968,1117012568181407864),(969,1013430876733325465),(972,108312768225412),(986,125906699329705),(989,136349710581880),(1006,1135006623846416540),(1022,711649014467035166),(1037,9298244506566039773340),(1039,9445872513899875238061),(1050,77380587633869427754893516),(1051,633901773527709959895014596805),(1062,77380587588826834210062549),(1074,1080968925809049744),(1086,1148556460290384028),(1088,125906229469331),(1090,13577366650333038419985),(1092,32519705015408352836630375904680141983094006906914),(1094,8052963399303364421297108204929028),(1095,4686035992510107738141),(1097,1144039658134085701),(1099,14020097521899197399100),(1101,99517749076101),(1103,12148088965),(1147,626473226892672726680956543029),(1148,99517413433477),(1149,103366241099909),(1150,14093884498194169839678),(1151,12618104422856315822165),(1152,779213455983091866),(1153,1720444882952806462),(1154,3416421),(1155,2810185),(1156,102762273731957281459183645),(1157,3416445),(1158,2535588435190149223542019976560672),(1159,2535603292888878138225496202870864),(1160,2535603292888878138225496202870816),(1161,309521885785522518650746675232),(1162,130857454428326),(1163,1153061708313116883),(1164,120960977666261),(1165,66498963579883554308505740),(1166,9445872506202152960213),(1167,1153061709319864540),(1168,3383679),(1169,3137917),(1170,38388006981251043833643039),(1171,38388007003775639510253630),(1172,1044961020786016365),(1173,2535603292889062664220725840937040),(1174,1148557009912430812),(1175,71334740735372763992096820),(1176,102763306749625409194074141),(1177,292188911588520834529724375060),(1178,11946737727),(1179,277332120402534598015944507438),(1180,140204444491929),(1181,1148557008301686972),(1182,2892119),(1183,2576168112700718175857000131002400),(1184,14130642861308324216864),(1185,9408979012007419617453),(1186,140204444623064),(1187,107598678058756989319151652),(1188,3416405),(1189,2892117),(1190,1967626492090101650069814245589012),(1191,103668968123693699798007840),(1192,102762421305909871135719444),(1193,127558517047465),(1194,3514721),(1195,240188780625111996147993804832),(1196,3449173),(1197,14093884494345342271571),(1198,103366241132713),(1199,1153061709319864508),(1201,1017928977191755954),(1202,15200554017583478210592),(1203,2150158270771006118241827568320546),(1204,12617949331),(1205,1026913082138239016),(1206,120960776331477),(1207,1044961020786155684),(1208,9445872513898734067869),(1209,77380661380303427791585442),(1210,1139529467276443805),(1211,1540277),(1212,1053947328648847525),(1213,1116972980930379896),(1214,103065206253218178899132484),(1215,19275915559573569796066474858350149652),(1216,16980582641),(1217,8855464059666629992472),(1218,130857454583977),(1219,16980025501),(1220,1148546560659128482),(1221,3514709),(1222,140204713124072),(1223,127554691555464),(1224,3449209),(1225,299617157098853708131478446100),(1226,14093884494344268505150),(1227,14905446625006743552034),(1228,1148557008301629628),(1229,12581224458703797551192),(1230,77380587593332631719485609),(1231,945889557857612051978576912446),(1232,16712081624),(1233,98966247473193),(1234,12618117935304868028486),(1235,139648245465214),(1237,117659019165721),(1238,114852565098911131373248581),(1239,15348200035464847687728),(1240,954862083559333940),(1241,16040476847),(1242,2576175541550174941234547688718396),(1243,103367843486943064869191750),(1244,954846690396545048),(1245,1049447026616762533),(1246,116559507521589),(1247,2535603292888140214412753074626580),(1248,16712007769),(1249,314474552157359355011298205716),(1251,711652310518079512),(1252,3449175),(1253,3449161),(1254,257520848090868998546137546760),(1255,257520848017082022251433558024),(1256,1153061709319880926),(1257,1896067126075777094),(1259,623994323983129723818510745796),(1260,76171182140357687318487176),(1261,11946811455),(1262,9335106447525834768546),(1263,9335106443127586930850),(1264,2535603292888472296343975930331168),(1265,8560320698775009263749),(1266,2535603292888472287334577115463712),(1267,107598936367221066481573924),(1268,83571272818712),(1269,9187523506980572004504),(1270,15827743316089602965536),(1271,1482916),(1272,12987016787982040104992),(1273,9335097462319832735908),(1274,12148162621),(1275,139100368961693),(1276,9335106447525364908189),(1277,881448370657337264748827680809),(1279,1026937271394050132),(1280,118207700779032),(1281,137454121795771),(1282,12581116359116990382112),(1283,12987016787981905428505),(1284,1144046262788087982),(1285,314466089824209518745889587232),(1286,1148555905367113890),(1287,13171443691373076185096),(1288,810733700538114069),(1289,3121493),(1290,125358554259621),(1291,12617949348),(1292,98967321215001),(1293,15772049460),(1294,98966314582046),(1295,136904768676053),(1296,8633913990596103823522),(1297,111225344855152483302244369),(1298,14094388937636923261046),(1300,257520848017082022251299340296),(1301,139649252048921),(1302,99136086640987944151203908),(1303,1148555359906676799),(1305,130857454837926),(1306,7708197100478817945883887129886780),(1307,131956697014313),(1308,8633927506343123763357),(1310,1032479775975929111078129664060),(1311,3023201),(1312,2292179711696774792755625400336416),(1313,98966516506685),(1314,12147204133),(1315,8458212976799737115084156371116100),(1316,99136086627472197265522758),(1317,9482747975546707083364),(1318,1157565308677881968),(1319,1157562001888608368),(1320,2924873),(1321,139104932864153),(1322,139104932995304),(1323,8117414157133615865989),(1324,9335097462319832473764),(1325,8633891475896837357725),(1326,1153061709319880894),(1327,7969808689242353901701),(1328,12618144956902162473030),(1329,63473212966842433723160152819062112290),(1330,116559507521561),(1331,12654975394655268175904),(1332,972894631594369157),(1333,29319919509905216216023072),(1334,1139539360733315234),(1335,1139539360733315239),(1336,29319698144468883111936031),(1337,1031445275444158597),(1339,137454121820307),(1340,103065538357668497993728060),(1341,1026920232789540996),(1342,810732052076199969),(1343,138549740404789),(1344,92369245470760),(1345,136904768675993),(1346,62870046267194771252543621),(1347,14130737436900499054674),(1348,2576106208444387255836348590063647),(1349,76473745654672370307825840),(1350,1135032458745126981),(1351,309521885637935051961304080413),(1352,114852565098911132782731356),(1353,136905372737752),(1354,138553766912117),(1355,56497382744171945496208457852261122116),(1356,12752142511),(1357,38388007003775639376035900),(1358,299617157098853709231057199186),(1359,14093884498192089202719),(1360,107601666485341776270606372),(1361,103366240837765),(1362,89070710587478),(1363,2535603292889062655211326757535792),(1365,124807187701924),(1366,15235195044),(1367,1720444884831887391),(1368,136349710483542),(1369,77380661434353220322762914),(1371,77380661366775035649687714),(1372,125906229543045),(1373,38387896309791601807999007),(1374,1135011021691650204),(1375,1121515068766781621),(1376,12148162597),(1378,120960977641668),(1379,4686035993059998187551),(1380,38388006850629059836379167),(1381,17114218671),(1382,29319919509905215544623121),(1383,38388006967745192619638820),(1385,1482789),(1386,11946811551),(1388,1540295950055694421),(1389,14093884496545103724606),(1390,77380661380305079072653519),(1391,7859263343234412232836),(1392,125356406153333),(1393,1026919679208005684),(1394,1148550411835482248),(1395,98966315237428),(1396,130857454813353),(1397,1585329197751697433),(1398,7047444454062500708488),(1399,68916889132202542184530077),(1400,126035128867289459990429732),(1401,99136086640987944151187464),(1402,107600485893721058859302980),(1403,1080994217999302821),(1404,140754200223957),(1405,1153061709319749822),(1406,12617998517),(1407,14093884494344469831742),(1408,21103847432788343848839105142306635796),(1409,1153060607593251003),(1410,125358017388709),(1411,13135108664975164244003),(1412,14130629332913497563162),(1413,107603696131599640461901891),(1414,1711506404651393084),(1415,14020097521898996146236),(1416,940910600596194861120471334972),(1417,1711436585662906427),(1418,12544308438262711230531),(1419,9372085504066173853822),(1420,13134604256868827963428),(1422,389329884951174371177438968872876080513038),(1423,107598678058756989990314020),(1424,881448370657337264750505599044),(1425,108312969494662),(1426,7708197100478817927867835863113764),(1427,8634103167071704154212),(1428,1148550411701502118),(1429,1783487032539594798),(1430,13134604256868827963460),(1431,9445881522748665872591),(1432,9445881522748665594029),(1433,1148557009375109293),(1434,132506722255023),(1435,981902380337037398),(1437,1026939476592181380),(1438,1026939476592181395),(1439,1085495066834100390),(1440,1121528812796240038),(1441,2576175539736011349473519827648544),(1442,2576175539736011340464119670374431),(1443,8634103167071704154309),(1444,70730573144656898594324686),(1446,126034796735813694035361812),(1447,136903963369685),(1448,1121527164670066785),(1450,567633528492631396218464842760039789404228),(1451,111225787599528250737033264),(1452,1080987069898653895),(1454,12617949347),(1455,8458074323888559693652228924153924),(1456,126034796825896133218549828),(1457,72845455265533976401526924),(1458,14020088509751603462235),(1459,106691983639995675218427924),(1460,2352999702804366491168061698342932),(1461,14093884498194169970782),(1462,9445881522748665798861),(1463,9408979025202498674850),(1464,9372081033455855206616),(1466,1144046262788169902),(1467,37783101282034714652876836),(1468,130307430326404),(1469,1477237858288402499),(1470,7674638256168252850309),(1471,104465551450281),(1472,119859250970779),(1473,140754200223897),(1474,140204444623077),(1475,92369178271784),(1476,12986944728738331623441),(1477,139104932864216),(1478,140204444491992),(1479,9335178533710866424028),(1480,9335178533710396661980),(1481,1139534415280120004),(1482,314467298565548168091835555869),(1483,13872496543863466238040),(1484,15200662117170553880664),(1485,136905037226180),(1487,1724943534777884757),(1488,292183169190877665041144496160),(1489,972865490711093381),(1490,12986944725439730024479),(1491,139104932995288),(1492,15200662117170553856088),(1493,279807093712985204193801535505),(1495,2292184663456931934276724996833312),(1496,136904567193709),(1497,17181909233),(1499,52896666541324006669254792),(1501,14093884498192559169598)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2749243,get4 s2749243 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2749243 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x196a4b0c26910c5 0x18fa4d4c57f0936 0xf8c53049c588ee 0x106c1df887f0df6) (w 0xb7c17182e107de 0xb9416f89fa93ab 0x27f632f8afa93f7 0xd661e7835907a1)) (q (w 0x17fa513c12d0959 0x1444254a318a12 0x221c2f18b0a9477 0x2aa633385fa94eb) (w 0xb7c17084031459 0x2ad618484ec945b 0x241410d8391135d 0x142429484d71096))) (q (q (w 0x178c2a382e505be 0xca45288b0a935f 0xb7c17088870a1a 0x2b4629885fa9587) (w 0x17ea56bc52f0bf5 0x18d412a4b0b8a12 0x2c6e1e883d50bae 0x13b259cc5cf0c79)) (q (w 0x18143ab4b4b89a2 0x87c1ca859a96a7 0x19c4298860096b7 0x29d653a889896e7) (w 0x166a5cec5eb13f5 0xa5c3154bad8436 0x241e4838b7a976b 0x19325dcc7791769)))) (q (q (q (w 0x266c1df49419282 0x25b620a896c977b 0x17da5dfc5110bed 0x121c3fd4bc18a12) (w 0x5e412b4bc39106 0x8e4137884b178b 0x6d25e3c26910c6 0x2f2e0bd8bc9832a)) (q (w 0x22525e6c51d1096 0x16ca5e3cbc70bfe 0x9bc42545b38bbe 0x1d4444a8bc70a46) (w 0x2f3e11c8ab8978f 0x2e622f0c5e110c6 0x2f0a5e8c3e107c6 0x2f320a2c151028a))) (q (q (w 0x2ec05882dd01aa 0xf841f1875f0bee 0xfbc05f887f05c6 0x2c416e85e105c2) (w 0xb742f08bc10176 0xf8c3af80bb0162 0x2fc43f82e307c2 0x13b22f0c2e107de)) (q (w 0x212c2688bc182f6 0x224451685090a36 0x21ec168889900c6 0x225421184211106) (w 0x1c344a486e70bc2 0xb8c17083e10e12 0x2fc43f8bc707de 0x178605d80b105ba))))) (q (q (q (q (w 0x121c1c8812d14d5 0x108c5c288831122 0x17c42f98895113a 0x2dc43f87fb0bc2) (w 0x2f1c1f782e1017e 0x6d40bc89608bc3 0x227416a88989787 0x1514496889c978f)) (q (w 0x1a8c26b89b7087a 0x2b0c4a4890507c6 0x28b41c886e30dc2 0xb7c17182e10a1a) (w 0xfc444385e905ca 0x2b0e32f85fc925b 0x221c56189af1131 0xe4448383da935f))) (q (q (w 0x22742f9848507f2 0x10842188509135e 0xb8c170892d10f6 0x142c5e849078bc2) (w 0x22542f885dd07f6 0x221c17182e1120e 0x2dc3fd49078bc2 0x2ea25e6c487135f)) (q (w 0xb845e683db07c6 0xfec2ee85f105c6 0x2f3621085fc9753 0x2e9c3008665178d) (w 0x1494218887b05c2 0x2f1e33285fa8c03 0x226422489d5113a 0x21ec2f4860114aa)))) (q (q (q (w 0x2ea444a85250862 0x178444389071122 0x241e05f887e8c03 0x11e44d746018c02) (w 0x224453a872d1242 0x2e343388509113a 0x108c2f085fd0bfe 0x18044418a531132)) (q (w 0x221a4d7c0bf10fe 0x26bc44a85e10a22 0x26bc134889493ab 0xf3623483cc9753) (w 0x2f4e2348663123d 0xb7c4828ac109b5 0x26bc44a85dd05ca 0x218c11c85e1110e))) (q (q (w 0x17c44834ac19752 0x1d8a5eac9af112a 0x26bc44a85dd1582 0x17865ea85e1110e) (w 0x1d8e4d784091129 0x95c0bb80bb05b9 0x1d8c43d83d1076a 0x2ea4431823907de)) (q (w 0x17864ea85e08ec7 0x220c2f087631475 0xac3cc45e18c02 0x8e42f0881d04ae) (w 0xfe4483460192c2 0xfcc43d47639106 0x29d24d7c0bf10fe 0x1fec18284790522)))))) (q (q (q (q (q (w 0x178440e80b70f32 0x2fc43f8a531132 0x2e3444e84310a12 0x1a4c338889107de) (w 0x180444a8763135e 0x180613788948523 0x2f123b1c5310861 0x14445e847fb8472)) (q (w 0xb8c17085f10bba 0x221c05f887f0522 0x178440e8799060a 0x27562948430935f) (w 0x1e5a51dc9af112a 0xf741968145009a 0x1cb439a83e30dd2 0x17ac51d884b13f6))) (q (q (w 0x10c406b88630a12 0x26bc44a842113de 0x2c8c1828027110e 0x2ec058879910fe) (w 0xb7c40e82e1017e 0x13120a2c2910bc2 0x129c44186670846 0x11f41df889d087a)) (q (w 0xf841ee85b50be6 0xa4416f82e305c2 0xcb61c3814510f6 0x28b444c89811121) (w 0x2dea253c88305a2 0xa44374898b065a 0x2e74572884a865b 0x9c4f7889110c6)))) (q (q (q (w 0x221c1868a15125a 0x51443d85e11116 0x89e32f82268bd7 0x1b8c4a482d11132) (w 0x17ac5c28891145a 0xb8c17089b7113a 0x1cd40a2887b0522 0x29d444845eb865a)) (q (w 0x294c21187511526 0x1cd42f588830dc7 0x1b8c253432d865a 0x25240a2887b0522) (w 0x1c343738709120a 0x28c4148c907065a 0x129e5e4884a865b 0xc3450a8515004e))) (q (q (w 0xa4428485e1110e 0x146c25345eb828a 0xac27585a11122 0x1e642688509004e) (w 0x220c2f581eb0bf6 0xa44284832d0846 0x1804148c5e1103a 0x2582253c84b065b)) (q (w 0x225416e8241178a 0x17ae196884b0522 0x178401589ef12c1 0x2f0a300c291112a) (w 0x18042f5819300aa 0xa4444a832d1096 0xc32148c4a70a46 0x17840a282910c02))))) (q (q (q (q (w 0xa4624d8b2e828b 0x4c00680170e31 0xb1c072430d9152 0xb1e2958a8281cb) (w 0xcb60bc823b04a5 0x27e42be82250b55 0x8940db44a78c82 0x48c50245ab8322)) (q (w 0x24422f0c44b1212 0x17ae2f284490c0a 0x1e32300c4d112a5 0x271a371c13f025a) (w 0x2ac0024797827a 0x112451e481d8142 0x4c00b875a9097 0x297243fc7c7001a))) (q (q (w 0x9ec0e848839312 0x221e31e863903da 0x222e1c9812b0961 0x12a2300c5230c01) (w 0x179422487570e36 0xe441d485f3090a 0x106c21088251042 0x18140ae815b07de)) (q (w 0x172c1f288fe9123 0xea41f885f3090a 0x27822e5c15d02b6 0x1f4a44ec44f053a) (w 0xc3c1ee490794b6 0x272429489118a0a 0x98c15a88fd0f06 0x1f4c52d89b3031a)))) (q (q (q (w 0x20cc0ab84ad089e 0x12142f983fd0472 0x24b6136803b027a 0x98c227818d120d) (w 0x16e415a82d3112e 0xf8c49083df11fa 0x24b438e871b1216 0xff411c883302ae)) (q (w 0x9b401d84850be6 0x98c0c68a6c85a7 0xf7c48182b5120f 0x20cc0ab83e31242) (w 0x241a496c5f30472 0x241e11c883302ae 0x151441c8591160d 0x94c31f866b02f2))) (q (q (w 0x20cc0ab89dd110e 0x3c403e82da8b23 0x41c078c07501c2 0x164416487f30216) (w 0x1c4435386970d6e 0xda41ef86eb0666 0x240c57f86030b6e 0xc000864b0c9a)) (q (w 0x20c440c81bf0376 0x241c15a85f30472 0x12c41a4872d0da6 0x24b438d84ad087a) (w 0x1a5c0784591890a 0x10b437583330d4e 0x12c4256834906d6 0x6fc0dd80030002))))))) (q (q (q (q (q (q (w 0x5f2000c8311032 0x41c000800387de 0x12d435b89550216 0x122c09687870f0a) (w 0x3c629481b68003 0x42c841bb8066 0x14a42fd866d1052 0xff45c588288003)) (q (w 0x1ec4092800107de 0x1b4406180b1104a 0x2092000c89f0376 0x100c1fc882100fe) (w 0xfbc5c5882904aa 0x2ae4368407f8472 0x6fe11c80bb0162 0x16460df826d0f61))) (q (q (w 0x15744108b951049 0x15763368b8b083a 0xa404483930f1d 0x4541c389ef0efe) (w 0x2ec05888250da2 0x122c13687b1017e 0x1f4c090855d1052 0x1fc2c8882d130e)) (q (w 0x1fcc42280011022 0x81410581ff0596 0x277c15a82390592 0x611c883302ae) (w 0x29ba03fc26d1021 0x20cc11c82630336 0x7840d840018002 0x15760ca8262840b)))) (q (q (q (w 0x2c1a2c8c7fb00fd 0x14342a380710e72 0x164439cc82d0bc6 0x19c442288390c0a) (w 0xa2400088410cce 0x1fa2c8c23904aa 0x164440cc5fb0a52 0x98c4c486748b23)) (q (w 0x20cc0ab81ab0a62 0x30c368407f80fe 0x6dc1698033104a 0x9ec4c48979108a) (w 0xec0bb819504c6 0x20cc0ab807f04da 0x9542c888290d7a 0x442089ef0472))) (q (q (w 0xe444e7407f9032 0xb4e5a9884482af 0x20e434685211059 0xfbc41084490a4a) (w 0x5642fd85fd179a 0x1fc3d880011082 0x1a340df882c8b23 0xfbc21088210892)) (q (w 0x1ec4000884102b2 0x1644332883900fe 0x178c2a384d8837f 0x1c744828521105a) (w 0x5740ac83f9174a 0x1ec2346c3910a12 0x209240cc07f017e 0x6fc2ff88190d1a))))) (q (q (q (q (w 0x21042c886651072 0x1ec405b87f30002 0x24e441441bf80fe 0x6fe03f87b1037e) (w 0xa1429480511021 0xf422c8c07f0f62 0x17942e5468d8842 0x10c420d8821104a)) (q (w 0x181403f87b10bfe 0x442081bf108a 0x2dc22e5c5911052 0x172c29288391122) (w 0x6fc42285911052 0x4420807f0f62 0xf4c21e8a9a8003 0x1ec203fc2550512))) (q (q (w 0x9bc40841bf84e2 0x2ec05886d08b23 0x20f40df889f0b97 0x441e85910002) (w 0x6fe0cd8a328003 0x112c24581231601 0x16464ad83de8247 0x2962368c5290bf5)) (q (w 0x15e452e481982fe 0x20ce2988bc69063 0x191a448c35b0611 0x16ca483c605090a) (w 0xbd42888a470ec2 0x6460c88b3e8b67 0xc62496c2691079 0x2b324adc50106fa)))) (q (q (q (w 0x1fcc3c7812b090e 0xdd42e580b70e06 0xf5c187831906fe 0x99c40a412b8176) (w 0x256c4a945cb8002 0x25862e587b08f1f 0x26be00082691029 0x99440849c7907a)) (q (w 0x10c44efc529139f 0x26bc41e8001102a 0x149421849fb9042 0x27ee4fd8960942b) (w 0x28b62e584310f61 0x98a01fc579007d 0x11543414a31847e 0x5640ad829f0152))) (q (q (w 0x1a0e00088150bce 0x440a89df0bf5 0xb4a519c9af107a 0x1a8c41c86fb0cca) (w 0x5640ad844916ee 0x440a85e702ba 0x2114567883882b7 0x56c41486670ce2)) (q (w 0x27ec1d4815907e6 0x205414b89af107a 0x18020acca330002 0x4ac300415b861e) (w 0x20a43e982651022 0x20541f784230d06 0x56441689fb0002 0x17fa095c9af107a)))))) (q (q (q (q (q (w 0x26bc41e812b13be 0x4ae4b08001102a 0x5661b081ef0ad1 0x1fca0aec48511fd) (w 0xf8c38d8ba5016e 0x20e44b0839102ba 0x197c3358829108a 0x21044e38a330cda)) (q (w 0x294c3d8415d8256 0x271c1f883f71052 0x4ae0ae812b1082 0x4ae0958a2d1041) (w 0x57600089df1029 0x2ce43be412b8256 0xb4e20f81ef88d2 0x11721b0c3770995))) (q (q (w 0x17144db45698692 0x1642341c48906ca 0x98c2ea89a501b6 0x24b206dc48507f6) (w 0x4ae00088150256 0x20f23e9c6651765 0x1fce09585f102ba 0x1f4c41c85bb0e71)) (q (w 0x17ec32f8841052e 0x20f42f988450fe6 0x440a812b0be2 0x204601e83188e73) (w 0x7ac2c283d70c02 0x1fcc55488290e72 0x17cc42285f1107a 0x440a89cf0256)))) (q (q (q (w 0xfe292803e8003 0x1ec420d815d0bfd 0x271c00088250b96 0x4ae30186588003) (w 0x133a0a2c1450f71 0xb94379415d85ca 0x172e3308830899f 0x16aa379c66915b9)) (q (w 0x149c0c845ab8a4e 0x1ce623189188323 0x21f23d8c50d1109 0x178c0ea47b98c1e) (w 0x4ee207813a83ab 0x15623f9c40316ed 0x17c44c945598a6a 0x52654a8148902b))) (q (q (w 0x28d2099c1330791 0x74c59243c98bc6 0xdbe248836e83a7 0x4522c8c5f30b21) (w 0x149c2534115890a 0x16ce20485b2894f 0x36a410c65f16a9 0x9bc01d40db8be2)) (q (w 0x20a61da8b3c904b 0x2052416c5f3120d 0x101c09948158bbe 0x74e2f181d28267) (w 0xcca1b7c38b06dd 0x25c2203c43f088e 0x1cbe23b82ab0e5e 0x2742418c1590205))))) (q (q (q (q (w 0x14c452a48398cc6 0xf1440e8406907b 0x210600085ed0d46 0x2432422c52f0365) (w 0x2c9a43ec3910a8e 0x183c2ec488591a2 0x158c1548640920f 0x2466376815c921b)) (q (w 0x1f34496c0b71019 0x1540c981b492c3 0x2f4059872a92e3 0xbcc2a484d68167) (w 0xefa05ec5c90b72 0x242c4a48451135a 0x264e18583d285e7 0x26962458487117d))) (q (q (w 0x26944008485101d 0x145c28888d2935b 0x271e2c38504935f 0xf723aac5470ea9) (w 0x279c038493d927a 0x277e1fd8a9c939f 0x1c96283853f0e49 0x27421b0c361098d)) (q (w 0x7642ac44c78cbe 0x18924f3c5970b36 0x11245a249fb8536 0x108421188a11166) (w 0x1f42574a2d87de 0x1adc4aa82db0216 0x225c3bd8779096a 0x2f3203ec129057a)))) (q (q (q (w 0x22843b1877b8cea 0x22cc4d2807d0892 0x4a451680d7029a 0x2dc400861d117e) (w 0x1f64138aa500b6 0x108c516812d1165 0x1f43ce814b01ae 0x2dc552880100b6)) (q (w 0x20a203ec8bf104e 0x1a2432647639102 0xd3c2a589668d13 0x269600084db09b2) (w 0x32516c48f07bd 0x12b2519c39f0736 0x298a51ac4b10692 0x40374a3b8002))) (q (q (w 0x37e00080de80df 0x19ea444c0011111 0x4002467b8002 0x1a060008680800b) (w 0x1ca4cbc001132d 0x436340738002 0x70600081c08d8f 0x1b72446c0011119)) (q (w 0x44b346dd8002 0x8b6000822c92cf 0x128a000c0011039 0x17042e3481d8866) (w 0x171e29785fe8b83 0x22ea51ec5311515 0x1efa20ac7cb082a 0x105620a84130842)))))))) (q (q (q (q (q (q (q (w 0x23b41e282c71519 0x291e3e688bd115e 0x28d42c98369126d 0x7dc0a285370962) (w 0x1b1c20384ae94c7 0x14dc10b85930ae2 0x1540cb4a6d83ee 0x2a2e1fc8ab094eb)) (q (w 0x298c0018a938f96 0x1b2c4aa86d505b6 0x2bfc326812d0d9e 0xea365c2bd0916) (w 0x298e13286cf832a 0x2a56450841b0f79 0x2a6e457866b1155 0x99401d8a630365))) (q (q (w 0x93c0b38529041e 0x99c132803b0d96 0x192c2db85c104d2 0xea531c2bd0916) (w 0x255a54ec2650a52 0x2b062ff83ef0722 0x2b363e484211155 0x2b76210883d0f99)) (q (w 0x2a6e56e8a9b0bf5 0x2a7456085ff159a 0x99401d826711fa 0x298c15e812d0916) (w 0x2b7618d8a60959b 0xfbc1e283bb148e 0x106c56e88b8948f 0xf145238a550f92)))) (q (q (q (w 0xf8c13383ef12ae 0xb6c36a89490da6 0x16dc47e89030bfe 0x2b342948ac10c96) (w 0x4b4132803b14c6 0x259a523c2bd0916 0x5ac257859d06a2 0x15c429188d50722)) (q (w 0x1d3c28485370ae6 0xb6c36c89550dae 0xd4629388ea82d7 0x6540d8416b82d6) (w 0x87c3d3805d095f 0x19340b5820f06a2 0x59c0a2860d15fe 0x99401d86cb049e))) (q (q (w 0x9a452382670f96 0x122c2e0864b0b6e 0x1eea0b5c2bd025a 0x2b065e48a6380b6) (w 0x59c52387cb02d6 0x99401d86cb049e 0x16dc2e0826904ce 0x5ae15e848b0c96)) (q (w 0x284127c0e1020d 0x1aac38a80ef0ad2 0x28d41b483330d86 0x14dc2b4c4ad0962) (w 0x1b644aa86d30d62 0x2a2c1ef8ab08b83 0x240c4e482690f96 0x1b2e15e848b04ce))))) (q (q (q (q (w 0x1c7c1348a930ad1 0x99c0a286cb0d6a 0x23f43268537025a 0x122c325860d15fe) (w 0xea2b4c16b057a 0x24c08346b584ca 0x4261b881088127 0x1b2e19986ab049d)) (q (w 0x1a9436180e10211 0x42629b845d0e2a 0x1ad41f7817d0ad1 0x1a960be86b488bb) (w 0x1b664db830f1309 0x12c451a83690d95 0x1c441f186b70e36 0x1b2e05080a90a6e))) (q (q (w 0x17fc20d86d91171 0x1a043a046d98f92 0x26dc1b683130aea 0x1c9c35b810a8aeb) (w 0x122c1b883690962 0xbc41a9871c8e83 0x7640eb8a35071e 0x1aac0e086eb080e)) (q (w 0xb1c46b41c18d4e 0x137451e87cd117a 0x12c41de8557070e 0x1ac4482871b095a) (w 0x70407081070d66 0x15bc48185750e82 0x2a40fb820f0a6e 0x51436580ab0142)))) (q (q (q (w 0x1f32070c48b0c9a 0x38436c41c194aa 0x23f42b789030a52 0x51436585c30b6e) (w 0x193457f864b0c1a 0x38615e848b025a 0x265c35b86a9049d 0x38453682170e4e)) (q (w 0x14dc09680a90142 0x514325860d15fe 0x122c15e864d03ee 0x17d420a8a9481c3) (w 0xf8c0be83df03af 0x4b42c984b10e36 0x122c15e864d1206 0x17fc54d86d883ef))) (q (q (w 0x3bc084424f8a52 0x1c6c04984ad146a 0x93c38883e30d6e 0x170416d80e103ee) (w 0x4b413381450d6a 0x23f4326856f1206 0x122c325860d15fe 0x11742b4816b057a)) (q (w 0x1f2a070c16b049a 0x42645d80ef817e 0x1ad408481d702f9 0x3842f785f304ce) (w 0xdfc381886482d7 0xc640db8a5506ea 0x1f406a8aa5117a 0x99c3df407d87d2)))))) (q (q (q (q (q (w 0xfa43f0807d03af 0x98c01e85ff0d7e 0x2d44282891502ca 0x41432181950a52) (w 0x17842f9864d0ade 0x3842da816b1206 0x1f635a82bd0916 0x13440ca85230a01)) (q (w 0x99c03e810882d7 0x1f607085ef0be6 0xc558840f0f95 0x3842f985ef00fa) (w 0x270425640038d6a 0x7d40488b1c80fb 0x14c110875b037a 0xccc3c486ab0d92))) (q (q (w 0x16540ec83890726 0x181454784410c46 0x1f140a2848b0bce 0x7041c887c881c3) (w 0x27042588a3501c2 0x6540db81b3004a 0x2a7403e82650d6e 0xb6c10782670d6a)) (q (w 0x255415e8787096a 0xc3c0890b0f0a 0x6da070c48b025a 0x1ad454e8109832a) (w 0x1e1c25a82db041e 0x6f609682bd0006 0x1e920e0c3930f51 0x70452a83930722)))) (q (q (q (w 0x255425881bd00ba 0x2a74070848b0f0a 0x6f609680030d6a 0x6dc04683850071) (w 0x1e6c2d6805d0296 0x15142ca83931156 0x2a3c22486230fbe 0xe1c0de85e70c0a)) (q (w 0x83c35a807d0962 0x242c3c2895505b6 0x10c4082848b0f02 0x1e1c25a8a9d01c2) (w 0x270409682bd0006 0x1740844039953a 0x122c549888b0f4e 0xb6c107878512aa))) (q (q (w 0x9a401c87cb0d6a 0xc3c384b504ce 0xd4203ec12d057a 0x2a4c25840e18722) (w 0x1ad401c807d01c2 0x1e144aa826904ce 0xe096848b0006 0x2e2a01ccad111d9)) (q (w 0xe44344407d882e 0x4261c8859a81c3 0x6f624283f11601 0x1d720ecc14f0f75) (w 0x231400b800d0026 0x7de002833283eb 0x8861c483110651 0x93e0db80250365))))) (q (q (q (q (w 0x13ea163c5d10c71 0x58451043518bc6 0x135a22ec50506a7 0xfdc47f44dd941e) (w 0x1b0c38a845889f7 0x6060c084f088b3 0x15c432383670b2d 0x1d9c3a7875f1242)) (q (w 0x70c0e582ae86cf 0x120c23f86ee89e3 0x15a64c4865c8aaf 0x10261ff84091141) (w 0xf7a2bac449144d 0x141a2cac5f3092a 0xd418c45c1832a 0x67401e8506806b))) (q (q (w 0x259a344c5410a7e 0x14401d454f8a9e 0x19c41d085a88d4f 0x14f429f8b51118a) (w 0xb3440345a98a82 0x150c23e84870cba 0x209447046a98a7e 0x8cc11885a90d57)) (q (w 0x29ea118c1cd038e 0x149435545a98472 0x7340e382330462 0x150429f8ae8838f) (w 0x8c612d8870839b 0x2fc355c2710f8d 0x71c0e6852911c2 0x1ac434483188d63)))) (q (q (q (w 0xd0429f81950a0e 0x17020e3c1c70a82 0xf4a2e0c5410a7e 0x8e413146899542) (w 0x76c0ee84d88d63 0x16c0bb81b483b7 0x1ace14d896683bb 0x1b2622483f10959)) (q (w 0x1b2e2a0853f16a1 0x1b2e36582851189 0x1f1c13681cd10b1 0x121425441cd8d96) (w 0xca2365c39107f2 0x2baa36cc4d714a2 0x14a442c47158e3a 0x1a9c4624741839a))) (q (q (w 0x216613687408f4b 0x222e0e6852511b9 0x255a462c19f0d69 0xf5c35484a3145e) (w 0xd141a0853f0a86 0x2fc45b4345894a 0x2dc14483450d53 0x86c132887112ee)) (q (w 0x222c42c87c70722 0x3ec04543458e82 0x131c4af86390232 0x14fc2a1865f14ba) (w 0xc2a08cc1c70a7a 0x10841ea80d700ae 0xcec21e84491152 0x8c20e3c8590f8e))))))) (q (q (q (q (q (q (w 0x2bc4144829702ce 0x1d2c48581c70c56 0x23942f185470b3a 0x1e8c40387e90232) (w 0x47409f812d026e 0x1d0410d81cd0a12 0x12942c6833b0746 0x134c44583910682)) (q (w 0x231450d85d88233 0xfe445488b70762 0x4641a281c78806 0x4663a085410a86) (w 0x73408c852111a1 0xaf405b88068233 0x46447488590f8e 0x222c1c8821b12ae))) (q (q (w 0x99443889770512 0x121435441cd8e82 0x23a442c87c7039a 0x15244b341198232) (w 0x71c08c41cd8a96 0x4663a085410a86 0x201c42c80b70f8d 0x1a8a08cc119025a)) (q (w 0x8c631081c79426 0x1d040cf81190f49 0xcee17a83c48233 0xd1617a84430755) (w 0x167200fc01f09b5 0x20442e043ab8436 0xadc4cb43418682 0x1aac47042b78576)))) (q (q (q (w 0xea417944c78232 0x22dc05f84c685e7 0x20941eb8340898f 0x466263811911c2) (w 0x251a1a0c0270611 0x2c841df44c785ea 0x1c5c22d453d85f6 0xd14199445b8dd6)) (q (w 0x154c3114345800a 0x150610f859c8a7f 0xcca2a1c2730075 0x1234248860505e6) (w 0x14fe14d853e8a93 0x2bba2a5c0b71005 0xc440fb45c1854e 0x261c3f842f785ee))) (q (q (w 0x1aae4c387d08d53 0x7da375c19d0a05 0x29e053844508a6 0x7de1b2836d0b2d) (w 0x193215fc60d057d 0xd1426743658ae6 0x9dc3254453800a 0xc4448c44cf8c1a)) (q (w 0x114422186ee8e2f 0xbc418982f68887 0x2841d482f787c2 0x584131448f891e) (w 0x2ec3ae474182c6 0x1e9618983e08f47 0x1f023e3c0bb0e51 0x27c05347e98a96))))) (q (q (q (q (w 0x74608c81d0814f 0x28e2403c11913f1 0x4644eb48598232 0x222e08c8a6e90e3) (w 0x2622454c11912f1 0x4644ee48b78232 0x237608c8ab291a3 0x32470c11915c9)) (q (w 0x464009400d8232 0x5e08c80168027 0x2d1a472c1191691 0x46452d48e98232) (w 0x251e08c8b6e9233 0x221a270c11909c1 0x46444148878232 0x129e08c84a69107))) (q (q (w 0x15a24bcc1191465 0x46422e45698232 0x46608c835288bb 0x1e8a1a9c19f1049) (w 0x343b547a38162 0x265e05b87d09313 0xfd44fd82f312cd 0x26de2ef890b1626)) (q (w 0x8e455c80bb0031 0x26cc2b449c18fca 0x27764f7886a93af 0x9542b489b311a1) (w 0x8e44fcc60f0d7a 0x1962507c82b119a 0x198c3078943116e 0x1edc3e087cf0f9a)))) (q (q (q (w 0x9242704a138f66 0x92611c86631286 0x25ba4a1c353170d 0x1a824b7c1790a5a) (w 0x4c4c446a18082 0x23744bb4989802e 0x288613486cc9437 0x2882517c6a30f85)) (q (w 0x9c43d74a2189a6 0xb6032802c9467 0x1f3c51ac0b71359 0x28f613488789473) (w 0x28ba523c5231695 0x25244a182710ff6 0xea42f885f70ec2 0x1a8a517c3f50bbe))) (q (q (w 0x17dc3b089490752 0x29462f883f50bbe 0x1be413188f9116d 0x27c4e080bb032a) (w 0x1bbc3d286810122 0x236405b88050926 0x20943fd8a510e16 0x8458a875f07c6)) (q (w 0x17dc3b08949077e 0xfd42ef83a90be2 0x2465178239102a 0x2441a789f50c55) (w 0x1d844a483bf1216 0x177c1d485f10bee 0x1892048c23907ea 0x8e4048842f13ea)))))) (q (q (q (q (q (w 0x17c42fb87611216 0x1eda048c3f50bbe 0x1eda217c27104d2 0x56c1f0481584e2) (w 0xfd42f883a91383 0x244510ca2110da 0xf8c1d48949077e 0x177c2fb87610ebe)) (q (w 0x9a441285f107ea 0x1ca442c88fa8123 0x98c06280c1031a 0x28be11c82cd0e82) (w 0xea42698a8d1779 0x2441fa85f10bbe 0x134c3fd88d689a7 0x134e1a9809110be))) (q (q (w 0x1f3405b848f1019 0xf8c1e183bf014a 0x21dc3b0875f1292 0x24444c84d30bee) (w 0xfd42f885df0752 0x123e2c088d08123 0x8e43e787b313f1 0x134e048847d04e2)) (q (w 0x234c3f582ab0f69 0x275e30789d68b03 0x1af438588d1146a 0x8e423e83d704aa) (w 0x1c2c3318a1a93f3 0x224c1df4a0f941e 0x177c1d487fb1336 0x209450783f50be2)))) (q (q (q (w 0x24423e84d313f2 0x1f2405288728123 0x1eb405487b689a7 0x2943e1499b9422) (w 0x17406b49f990da 0xd4c5108848941f 0xefc3af83e30122 0x17c42fb87611292)) (q (w 0x9a41fa85df0752 0x203451787ee8123 0x1af44eb88d09423 0x288611c89770e16) (w 0x261c517c2710f59 0x112424389431422 0x2582508c0910896 0x28440668997130e))) (q (q (w 0x24424384490896 0x29462a384de9423 0x1f02523c179148d 0x1e8a52aca1104e2) (w 0x214c52a89dd02ee 0x17024eeca1106a6 0x66c42c45c18dfe 0x2a041318ab915de)) (q (w 0x1f5c0a685c1116e 0x8e41a988131286 0x1bfe138875a8b83 0x3040c6885911f6) (w 0xb34062874104c6 0x10f422a85c11466 0x115451782390122 0x22dc5bf47418122))))) (q (q (q (q (w 0x25dc15388591287 0x170452dc23914ab 0x13f4048843d08aa 0xf5c4ee8741020a) (w 0x22dc42c895c820b 0x41451744fd8596 0x296a082c09108aa 0x81412d47418e16)) (q (w 0x64102c17100b6 0x8e413180b1116e 0x1d0405d81950faa 0x10f422a85c1020a) (w 0x217a082c9dd0122 0x284a2e0c3530492 0x814394474184e2 0x8e413180b1116e))) (q (q (w 0x92405d81951086 0x277408285c10e82 0x24421e847d1422 0x81605b87b6820b) (w 0x41424387f904e2 0x170608288148493 0xf2426f829b02dd 0xc3c300886d0a8e)) (q (w 0x212457383e10036 0xcc402088e082df 0x21cc33484c9070e 0x1b320b7c84902de) (w 0x11f41d4816f1382 0x5341a98849087a 0xf8c3b0890b120a 0x17dc3b486e90ebe)))) (q (q (q (w 0x21ac22a87d90b82 0x9242f885df07ea 0x218c04884430d72 0x124c3fc416f820a) (w 0x4142e080b702de 0x110e165888682df 0x198c249c60f0cb2 0x21ac0b788770b83)) (q (w 0x11f408288170492 0x2461348091087a 0x416112822b03a1 0x5be16482c303a1) (w 0x92604882710f9d 0x218435cc89f134d 0x28f4048824906a6 0x261c3d640918122))) (q (q (w 0x24604887648493 0x1db23a0c16709b1 0x17402d87a11102 0x291c546476d80aa) (w 0x13543ab47a185de 0xc3c300889289ab 0x257614381d08fab 0x277605b80b10ff9)) (q (w 0x1d7226fc54509bd 0x227c508c0c1018a 0x9c444f875a9427 0x28cc06280c1104a) (w 0x1d6a517c091092a 0x28ce44f80c50182 0x296e46b89870fc9 0x192252eca330f5d))))))))) (q (q (q (q (q (q (q (q (w 0xbd415b85550ae6 0xef44fd89b70cfe 0x1cec490890b0be2 0x177c1fa82f30dda) (w 0x289428342b78c0a 0x1bd4266819504c6 0x2772179c239012a 0x2ec17980ad0036)) (q (w 0x24841f183e1061e 0x115424a80cd0c0a 0x1d7c1d482b7077e 0x124424688251292) (w 0x3340a285490d3a 0x2442fb8761145e 0xade2ef83f50be2 0x1fec179c0b71009))) (q (q (w 0xadc2a4c3c505ea 0x17dc3b089490752 0x12542f883f50bbe 0xade51788250122) (w 0x190c34280b70d55 0xf8c3d246498122 0xea432480a70ebe 0x17c41fa85df0bee)) (q (w 0x5140488491092a 0x29e15b8a2f019a 0x279c2c0896f14b5 0x1d5c3d0831b0c8a) (w 0x1a6c056809507c2 0xbd437686c302ba 0x1d3c3af83e305e2 0x2094248848d0ece)))) (q (q (q (w 0xadc51780cd028a 0x29c1df802105de 0x2442fb87611292 0xfd42ef83a90be2) (w 0x1d7c1f182f68043 0x28bc0668145091a 0x1d844a480a7077e 0xea42f880910bee)) (q (w 0x8404f83f50bbe 0x1d844a483a90a92 0x17c41fa85df0bee 0x20945178091092a) (w 0x125450e40218eca 0x5aa048c0210122 0x205204ac6011412 0x863b280210122))) (q (q (w 0x82048c15b0d99 0xe64264402184d2 0xbd426b409f8cde 0x177c30088cf014f) (w 0x8442b85390a6a 0x24141f0830f06a6 0x1d7c1d4876107c6 0x17c41fa85df0bee)) (q (w 0x2b623885c08043 0x24c422a829f14f1 0xa7e42c897682bb 0xa144f781af01ad) (w 0x2dc40587f90846 0x8e43ee42b7829a 0x27bc0d5c1ab05ef 0x2dc40587f9050a))))) (q (q (q (q (w 0x27bc40b431b8c3a 0xadc18d435382be 0x5bc5bf42b78a96 0x8e412a86bd10b2) (w 0x314060897a891b 0x21b44ac86a28923 0x78444b88450eea 0x3fc07e843d0512)) (q (w 0x5bc089890100d2 0x314060876b04c6 0xd4c1d481950a93 0x160601088750286) (w 0x140a2efc353091a 0x1926294864592b6 0x8443a867f87ae 0x28242804685818a))) (q (q (w 0x17540ca86848d37 0x177e1a9848d0bbe 0xa2456786ad1011 0x1fec12a8167100a) (w 0x202c3fc89ef0472 0x1fb405187ca8d0b 0x1aae0ca82f68d3b 0x187434285df1336)) (q (w 0x842428495056e 0x123405187e28bbf 0x177c43588030f82 0x12140108353056e) (w 0x19b436842b7892a 0x21d4361c8770bbf 0x1bd60108353091a 0x1cee3fc89871019)))) (q (q (q (w 0x1cec37a8a1310d5 0x30405180188deb 0x5dc06280b71466 0x21da3b2c23904ae) (w 0x1e8643a899b14a6 0x1f4452980a314b9 0x1e843b2880b101a 0x21ac50988028ecb)) (q (w 0x125415b86f50eca 0x2aa215bc021090a 0x21d443c86f58a52 0x8e452a88f28ecb) (w 0x1042a384dc8f4b 0x6dc47784cd061e 0x14a4356850108ba 0xb2c0ff889311b2))) (q (q (w 0xa840c689b304c6 0x1e9412a86bd10b2 0xa8601082390ff6 0x534211814f15cd) (w 0x1f7601e850289bb 0x1bd601086f510e9 0x841a982a10ec9 0x23d433384e08ecb)) (q (w 0x8e44c387a50d7a 0x183c2388442908b 0x21e443b89fd0cc6 0xd4c3b2884510ea) (w 0x26b446647658042 0x21640c682630596 0x211611c848d04aa 0x21e43fc82cd0ab9)))))) (q (q (q (q (q (w 0x175412f867e90af 0x166e51f859a8cff 0x1fe4062867f10ad 0x211443a886b090e) (w 0x841a983d70eca 0x78445b467f88fa 0x1f3a3b2c2630362 0x21164d387f10146)) (q (w 0x5dc4228a210d55 0x21d2355c47d13de 0x215e4cd80211272 0x21ac49cc4871439) (w 0x1aac43c899b10ae 0x2b1a15bc2b70cfe 0x261c47886ab8752 0x227c24848578042))) (q (q (w 0x8442b880b12b7 0x25be44f87ba90af 0x26de01088570d3a 0x170c4eeca8d09b5) (w 0xad45dd864b11ae 0x261c42c818d04c6 0x9543fd85f306a6 0x279e4f781670472)) (q (w 0x115407b80c10031 0x2b1c44b811b0d0a 0x27bc0bb83a90c3a 0x27ee11c82550512) (w 0x2ec0588a530e51 0x177c4ee88d69427 0x3043e849dd8b86 0xad405180f70032)))) (q (q (q (w 0x2774557864b14ba 0x59c3fd89fb1426 0x279c48589ef02ee 0x1c2448283e50f0a) (w 0x27762f9802111fe 0x225c22a84490fc5 0x1fbc23288ca93f7 0x1f4423288029427)) (q (w 0x1d7423280189443 0x1f02512c0bb0162 0xb6a517c7e30146 0x1e5c5d287eb0b26) (w 0x28845128a2f08ca 0x98c15a82c90c9a 0x284c41e88d1031a 0x1e144f389dd13f6))) (q (q (w 0x12d4482890b0e36 0x1c4438483e307ca 0x9540bb828911fe 0xd4c11c89b713de) (w 0x19222c9c5f3056e 0x3142c085d504be 0xea41eb8ac70d0a 0x1b0c2c9802110ea)) (q (w 0x26de010859310ea 0x2e843fc813d0409 0xea422485f3158e 0x1fe41c88ba493bb) (w 0x4f44f849e7816e 0xf8c38d89e70f6e 0x20f443985f311fe 0x109c0be49e790ee))))) (q (q (q (q (w 0x279a509c3d713f7 0xadc4db886b13ba 0x26de010859310ea 0x1f643d0888f0635) (w 0x2441df431b9336 0x4dc38e8a0b1292 0xc6c43584650896 0xea42c989b70fb2)) (q (w 0x16ec5d0431b8042 0x233409e844913c2 0x23d44d382a10f9e 0x21640c682630596) (w 0x27bc12a81770512 0xa8611c83a9130e 0x21142c9c8b70ab9 0xa844f786bd02ee))) (q (q (w 0x1bd443c47a18472 0xefc04883dc8deb 0x1c7438d894907c6 0x2461d484490aea) (w 0x21dc4dbc65f0da1 0x24605b87f90122 0x21ac010887510f2 0xc3c4a949dd8dea)) (q (w 0xeec4fd49e787ba 0x13444364a0b87ae 0x2e842dd8a9113ce 0x1c7448584490752) (w 0x1b26364871b07c6 0x21d437a89dd1415 0xd4c15b831b0f42 0x6ac14242b78042)))) (q (q (q (w 0x25ba0d5c9ef14a6 0x112c5b3431b8042 0x222237ac3a908ca 0x19343d0c3710b86) (w 0xb6c0858aaf057e 0x12d435b89050f0a 0xf94144816703e2 0x234422287110e12)) (q (w 0x24cc27d825504ae 0x125415e888f11e2 0x1f2c098895b1016 0x8e43fd88d50636) (w 0x1fb42f9883f112a 0xa744df44458042 0x215c22248898c0a 0x20fc3d24445856e))) (q (q (w 0x1a823d2c021088a 0x5c4478876508aa 0x98c16588b711a2 0x20fc11c83a9032a) (w 0x1fb409889770042 0x1e9418d87cb0042 0xadc010844511e6 0x1ff4563872a8637)) (q (w 0x2c405d82cb0f8e 0x12340bb818d04c6 0x9541a989ef10b2 0x6f2222c239130e) (w 0x1ebc401813d0892 0x6f61d48ac70d0a 0xafc326842d0f41 0xb6c083810b155e))))))) (q (q (q (q (q (q (w 0x12d435b89050f0a 0x494388870907ca 0x1b0439d893309f6 0x6f43e688d71132) (w 0x7c40c68263056a 0x12340b3828910b2 0x1fec4c389ef04aa 0x111411c83d706a6)) (q (w 0x17cc32183a90042 0x45403d8074837b 0xd34199845b0d2e 0x10b40fd837105be) (w 0x41c08583c50c9a 0x1adc4a48785019e 0x1c4438483e50d22 0x1254092893309f6))) (q (q (w 0x6f203ac5f30752 0x19fc150407b856e 0x48a03dc07b06a6 0x1ff400c875d057a) (w 0x2dc05880bb0356 0xc62091c9ef02ee 0x17fc282866d09f2 0xeec0d5c5290bf6)) (q (w 0x22a44d981bb07ae 0x98408d827b11a2 0x48c4f7823904aa 0x157415b831b00f6) (w 0x2b42091c70b0472 0xbac2ec41bb8ce2 0x2c405d87b905da 0x6aa0dec239134e)))) (q (q (q (w 0xeec17b88d11366 0x6f411c825507ae 0x6ae0ca89ef02ee 0xcc13d88a901e1) (w 0x9540d580f70326 0xc6c11c835313de 0x46a03dc12300f6 0x42a078c25511a2)) (q (w 0x1a4435b80cf0062 0x125403a88ff0e22 0x5bc30e87f9024a 0x9ec15a88170562) (w 0x4342a440318be6 0xab435f887701ef 0x190c12e8261102e 0x4b41c881148247))) (q (q (w 0x21cc26e886b0357 0xc441e87f90f6e 0xea409182b102de 0xc613d80ed102e) (w 0x79c0f085290365 0xc443c88b70247 0x205c010887504c2 0x1922018c2b700f6)) (q (w 0x1d20dec3d70176 0xbc06287f9057a 0x2454101824e805f 0x1edc017876b0a52) (w 0xac40e8861d037a 0x1ec43a8817056e 0x9042ea80ed0042 0x21d41318123047e))))) (q (q (q (q (w 0x1d6018807b0042 0x21ac24284490781 0x21dc56387f90b02 0x1d40c6825f100e) (w 0x1ec40b82b70752 0x48c4db82b080eb 0x8443a8263047e 0xc403a8879032a)) (q (w 0x3dc3fc403180f6 0x97440b83a9158e 0x76c10b82da80eb 0x116c4b3886d025a) (w 0x15cc2e1842b02d6 0xafc1a6856f0ae2 0x1e141e2864d0c96 0xf9425a8949120a))) (q (q (w 0xf0447f87110e12 0x17cc43183a9092a 0x21d443b883d10e6 0x1a407e40f78042) (w 0x5bc089810d0ed6 0x3dc3fc80c50182 0x21d415b82b500ea 0x3b403d88170042)) (q (w 0x31432440318062 0xea41eb8ac70ff2 0x1a62ea802110ea 0x6f43db802f0c91) (w 0xc413185d500d2 0x1ec43a82b707ae 0x1eda017c0ed0042 0x21dc04886c9027a)))) (q (q (q (w 0x2aa4439865f10d6 0x21e429487d30bf6 0x1ec43a802f0cfe 0x11e2017c1950042) (w 0x1b0c43540318b1e 0x1a61d486f51112 0x186403ac9490c59 0x21ac43b844b026e)) (q (w 0x17ec55488730cbe 0x1a443c85290fa6 0xadc1d4802f0fb2 0xfcc010807b10ea) (w 0x1a63fd88d4805f 0x1ee07687fb14b5 0x2463fd85df11ad 0x3de22581371741))) (q (q (w 0xea43f288c1090a 0x2443fd85e90b6a 0x842f285e900d2 0x1ee2f285e900f6) (w 0x292c4178a1b11b1 0x1a403d87fb11ae 0xfcc2f485e50042 0x1ee205864680d3)) (q (w 0xf6a048c17514b1 0x1ec3c189c902b6 0x197c4358879090a 0x17fc2fd83ef0cda) (w 0x21d443b886d0a5e 0x16dc2f285e900d2 0x841d4802f0b6a 0x2bc05a897a805f)))))) (q (q (q (q (q (w 0x4362be850080d3 0x3960e88a0d01c9 0x48e243812d1741 0x56e112818f036d) (w 0x15f422e86290b61 0x25ec11e8257035e 0x8942d5805b00aa 0x20fc1eb88d10546)) (q (w 0x1e4424e809e831f 0x18f432086110ac2 0x51c337890d031e 0x8ec0d48252813f) (w 0x11742d88505031e 0xc3c293857b133a 0x1a8c37d83e307c2 0x117c23687910732))) (q (q (w 0x6a61d4866f013e 0x18dc11285830b5d 0x1d435141af91a2 0x6f602a897a80eb) (w 0x13aa0c7c66f031d 0x7420edc55b0a5a 0x23441968aab14b2 0x80e0da81b903fa)) (q (w 0x5f20e3c1c70c49 0x15439442178846 0x4dc03a425d80b6 0x1be4057880484bf) (w 0xab644884ea8543 0xa82158c52f0509 0x96a150c805016a 0x112c12f42b790b2)))) (q (q (q (w 0xb7e4a586a284bf 0x1fac17bc44b08ca 0x18cc275431b8752 0x80a196c25b155a) (w 0x195a101c179131e 0x5c40e843338bd2 0x8ee12a825b0476 0x15342a7434d90b2)) (q (w 0x1184237801686e3 0x10ae4be83be8783 0x2dca222c5c31349 0xe640d7448d8846) (w 0x27c21e81a8835f 0x2a5c154818e813f 0x125447f87091292 0x17a41d4809f1016))) (q (q (w 0x16c02a82ec813f 0x2204296820303b6 0x161441c418f82f2 0x125c24d87908353) (w 0x10ae17a842a893b 0x1f2a06cc0d9020d 0x13e605b84dd84ce 0xfcc1d48ac71016)) (q (w 0xbc010866911e6 0x1526082824e89f7 0x7dc18980a108a5 0x1d3c1f083c509ae) (w 0x1ddc1f189590e62 0x1c40b6876f0eea 0x114417a85ed01ba 0x5b61d4854706a2))))) (q (q (q (q (w 0xf840fb83130689 0x24141f1898b0e96 0x284055872d0e6a 0x5b42e1833309ae) (w 0xea417a835108a2 0x2ee20b6c5470bda 0x17b449884551316 0xa5c44a816c868b)) (q (w 0x29a228c021005e 0x16f403887750e62 0x151c14b85ed0b76 0x84475802f08a2) (w 0x235427d80a787e6 0x2022228c02111e2 0x114e1d480b7158e 0x23ba27dc9490675))) (q (q (w 0x93406e445388a6 0xea42f6833b052e 0xa5c038877512b2 0x269a06ec453005e) (w 0xd143f8814d029e 0x37430288ef0a8e 0x37601783a90846 0xbc33882670f91)) (q (w 0xd1656787ce8677 0x93412384d50789 0x1dbc3ba8959068a 0x99c3e7860500e2) (w 0xcec14b85ed0752 0xbc338866701ba 0x1cc444984d681bb 0x23bc2a380710eea)))) (q (q (q (w 0x3742dd85bd0be6 0xa5c33886670bda 0x99c3e640dd805e 0x3740178217048f) (w 0x2c437c40dd88a2 0x108c0a6814f09c6 0x91405489f90fca 0x5340a782a08677)) (q (w 0x22243f28423158e 0x99c3e142a18752 0x236419d82a1068b 0xa8601785ed0cce) (w 0x235a19dc267005d 0xfcc22880dd0542 0xa8605b880a81bb 0x24a2228c3a9158e))) (q (q (w 0x16c5e5445385de 0x135629180210f76 0xf42a7c5850631 0x37426a84dc8b03) (w 0x19222c7c02f0042 0x184626885b5832a 0x2b1c1eb87af018a 0xea42ff84230676)) (q (w 0xf430846198a5e 0xcec3e746298c02 0x186429785ff0846 0x186613387ce8677) (w 0x163c333833b01b9 0xcec15882468677 0xfcc06e802f0b1e 0x1eec02d88e081bb)))))))) (q (q (q (q (q (q (w 0x19e433982670f96 0xac601080dd005e 0x233419dcac71005 0x18b62dd89e08b1f) (w 0x23fa319c123025a 0x17cc195c8970656 0x11244d68633101e 0x163e1d483d70b1e)) (q (w 0xcae22484850655 0x17b433280b70b1d 0x5b22c7c02f052e 0xbc0668145052e) (w 0x2f2439887408c6f 0x16f403887750a52 0x16c2a386370b76 0x17b4460875d118e))) (q (q (w 0x2022038c02f052e 0xea4091880502da 0x3340a2802f052e 0x121c319416d8892) (w 0x18cc0e388048c67 0x1c4224816d0b76 0xea405b80bb0162 0x163c01782970bda)) (q (w 0x289a038c2b101ba 0x4fc5d5416d890e 0x18de13387c08b1f 0x195e038802f01ba) (w 0xcae14b85ed0655 0x19943e4854706a1 0xa5c1d4832b0f9e 0xcae01782670892)))) (q (q (q (w 0x1f0c19585bb038d 0x1c432b844904ce 0xbc2f683a9052e 0x7ec4b340718562) (w 0x42c3268369038f 0xa2c223843f022a 0xaf435b87850526 0xf940018123025a)) (q (w 0x2dc47f880d0e22 0xa2e24288990752 0x1bd2195c03d05d1 0x23d21a8c5ed0152) (w 0x374465802f0516 0x1c6c4f8428b80e2 0x4b453388fe86d3 0x293405b880d090e))) (q (q (w 0x1c406e88cb0516 0x1754324428b8562 0x2f240b988b704c6 0x2ec058825d0f8e) (w 0x17cc47a8529032a 0x210c15883d70516 0xbc038824700e2 0x97605d861080e3)) (q (w 0xbc31b828b87ae 0x195e06e82b100e2 0x242c42584531769 0x27043fe870902f6) (w 0x14bc05b80bb0162 0x17b414b84490c66 0xf5c1dd84270752 0x1d6a229c52f0bfe))))) (q (q (q (q (w 0x30406284d11782 0xefc177825d0f5e 0x16ec312877512b2 0xea41eb863308a6) (w 0x112414b852f0bda 0x1c406e865704ce 0x1c206ec02f0562 0xbc12382b10516)) (q (w 0x2f22038c3f301ba 0xbbc5d840dd8a46 0x8422888f0848f 0x23540bd80dc8563) (w 0x1eec02d88e1014e 0xac447988f10042 0xbc13380210f96 0xac61cc8034814f))) (q (q (w 0x1b42053c3f3014d 0x22a2038c0a700e2 0x14f422d40a7858a 0x19342e1860b0ae2) (w 0x24143c286a3155e 0x23fc38483e51292 0x2dc4058495057a 0xbc2f683a90152)) (q (w 0x8444a80710c3a 0x202c24a88fe88a3 0xf1437d83e3016e 0xbc2f683a908a2) (w 0x198c479821905ea 0x1c4464866f11d6 0x170c55744518042 0x59c482878509b6)))) (q (q (q (w 0x2b645e4870907ca 0x114e24a82f501aa 0x129432185270ced 0xc4c420453d88a2) (w 0x25244e582211492 0xe445d2871d0e3e 0x14f4479866111d6 0xbc1d480b71016)) (q (w 0x8417a889500e2 0xe4c3d3422188a2 0x4b40ec81150296 0x2dc40585e10fda) (w 0x109401083a9090a 0x14f61dd83d7094a 0x5cc18789c70469 0x52c2438bc914d6))) (q (q (w 0x202c02d824f023a 0x65405b87bb03b2 0x23ac1c8859f0fda 0x88429e88f30cc2) (w 0xeec22884a5084a 0x1f2c038802f07ae 0x53c03442218042 0x53e2e1864a80d3)) (q (w 0x8d601084d50f95 0x11460b585810c01 0x88411ac23511a9 0x7ec36e42218042) (w 0x1e14085864d06d6 0xd2438883e50d6e 0xea408a812311fe 0xaf40968481090a)))))) (q (q (q (q (q (w 0x88c0e841fb8be6 0x99c11043498452 0x12541504221805e 0x20fc2e088f306d7) (w 0x2a43f6847108fa 0x23243e58071005e 0x238447944d58042 0x202c3dd849500b6)) (q (w 0x841b5453d816e 0x48405687ec8b03 0x160447980b71016 0x11f4010883f00e2) (w 0xf0c21e88868b83 0x20fc57d82cb0c1e 0x12bc0b987ba8787 0x83c10f87a700ba))) (q (q (w 0xf0c38284b505b6 0x22dc05687ed052a 0x16044798afb056a 0xea429e88eb0b82) (w 0x20fc038802f0bda 0x232423e87cb0442 0x1e421e1c4d50042 0x124c22fc45f08da)) (q (w 0x20e4010883f0b0a 0x121439b88f2895f 0x884243880b00e2 0xf0e1e1802108fa) (w 0x10b422d824d163d 0x202c15e8129020e 0x19ec34a804f016e 0xca419883130622)))) (q (q (q (w 0x252448286e70d46 0x1c44384870d0d6e 0xea410c88f311fe 0x225430e85ed033e) (w 0xe1c05580a10786 0x1c423882f50992 0xbc05487ed029a 0x8411088c90f96)) (q (w 0x1fb4038883f015a 0x84464802f0152 0xea40a78686809f 0x23fc1f287850e12) (w 0x168c28240a185ea 0x129c3dd83eb049e 0x282055c83f0a4e 0x23cc05b880b057a))) (q (q (w 0x286010802f0432 0x11c4058806b0f75 0x126c24b8791029a 0x1fb402780a1093e) (w 0x1f2c038802f0152 0x13e01088c90786 0x86447f84fb0e11 0x28601785ed0752)) (q (w 0x2840388221095d 0x841e188c9009e 0xb1c5318764815b 0xccc0b385450c82) (w 0x23fc0ca85bd12fe 0xbd41e286fb07c6 0x11b4010883f0752 0x2b424d84970f22))))) (q (q (q (w 0x884038802f0bda 0xf0c464804f0142 0x7ea027c0210f96 0x10940ec40a18526) (w 0x2b625283d70776 0x28400141078042 0x1e9c40583970143 0x4740a581410962)) (q (w 0x23cc1a887ed112a 0x86447f83e30e36 0xbc0108107029f 0x6000840683b3) (w 0x21020fdc21f1445 0xc4438e82f51292 0xe5c53584b10626 0xea406888e111d6))) (w 0x52c3d3811d112a 0x764010802f020e 0x20f 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2150175606465360032561456377667590),(1,572010483016966175),(2,1842008532686258180),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(15,881448370657337264748827418629),(16,66527433515093),(17,515044718053547161499015979150),(22,7231862353554427674757),(23,6235476935654773530676),(24,314474553264177512983009214495),(26,117661570228361),(28,9445868009745927864432),(29,1376296),(31,140204444623074),(39,41209495859030133318804961429222498328),(40,1843241),(49,139104932995301),(52,74961370570743159985479800),(53,544759511306622051278887469189),(55,47522051017481406482645614444041871364),(56,9297920179767735935061),(57,389300641935232441916208542080817074249745),(58,279804977834523941363451052064),(61,945861454095482350678835994718),(62,139104932864215),(63,35394955179117357827672437754220576856),(66,37783285731457754704044064),(72,9335097462319832473769),(73,86441664369572614550757395),(74,1144046262116794537),(79,12857055425156926763081608404348102223911404349120639813722180),(80,21103766325433756496080509084331581471),(83,140200551784613),(85,348491185593042020761257771447447431880824),(86,614069342505074554739849093205),(89,1144032513120829566),(94,13134590744420476936269),(108,10552235719785313468447),(109,945889560182117996192250732631),(110,125905424121992),(111,2150128559605231334346751075393563),(112,314470926191642827008533577776),(114,631406246227570903356657623197),(116,136902553690209),(119,136353871233048),(120,7047471485557815918748),(123,292183169190859650092744982557),(130,1085469776657326242),(131,2765522461587038712374787144844900562794897493),(132,13577312605488242499632),(134,1085495068713148582),(138,38386973837479377283317791),(140,102266125492391),(141,1135012121605980316),(145,35666890761361410375696415),(149,1153061707239112827),(153,35062427820024499074736153),(157,1585320401456799761),(162,548888),(164,76170738896019683243917379),(167,2832532227075191630909232077803685940810129461),(171,279805884528888652334325039112),(172,131957302001805),(173,8892375574860163776647),(174,2535603292888878097688151082835997),(180,13134536697924198768681),(181,15973785769),(182,12986944727638820446239),(183,105014904504479),(190,16711876777),(192,8707908163811694452869),(194,1026915284316102788),(195,136903627448473),(196,1026919682631049348),(199,9335137994713458876569),(200,132504440135849),(203,1044931881915711623),(204,2576168112700238546999185020272672),(210,1044961022799618212),(212,1148557008301703375),(213,4685981954812339216415),(215,42540427911502140972838929594485907618),(221,136905372737705),(222,74959636504734939191738488),(223,130857454837935),(224,1134986279256858705),(227,2251609936497372893390938084573199),(230,2292182188181463838263381710028846),(232,102266259734690),(233,114861087508177387602190381),(234,14020088513049668231213),(235,117657945423925),(237,9335137994716478775460),(238,8560104494653659881605),(245,136905171443809),(247,9445872500154570547388),(249,10551960975468025610271),(250,1008926177124515936),(251,13577312604388730724423),(253,13577312604388730871825),(257,9335097462316812542088),(258,98966717235224),(259,125355601207437),(267,136904298537113),(268,139654620700759),(270,4169450597801190039569),(275,140204713124069),(278,465525886210949823445562470693070667530244),(280,2535603292888878156238794932265042),(282,614069341029114341465556426776),(285,846776247426293922),(289,118211795779737),(291,136904566480965),(292,1139510221727825944),(295,1044931881915957381),(302,1121522215659315353),(303,34155881083313711586361373),(319,1135011022027194523),(322,136904768757913),(325,1121522212639285335),(328,9445881522748665897167),(335,99517480583325),(336,136349710483486),(342,70126147164364328347664516),(344,8892344071105933795465),(347,815247201072857245),(351,14093884494344268242975),(352,11806425148020893155345),(359,106390084249006641368006681),(360,12544348973408136634435),(361,9445872500154369015961),(362,4686035998007800537158),(366,80273342496835),(367,13023856230184749015122),(371,887298196832829572),(372,896305396087570564),(373,950348591616016516),(374,124804368744580),(377,125354594041886),(379,314467298934496574112361234461),(382,11953940565911115702276),(387,125358554316997),(388,116561924366468),(389,125358017388676),(390,981901280825409620),(396,117661570228358),(397,4868164580556185238746990656544853),(401,11806195463339580317725),(405,109412279795844),(406,9482765992151152500900),(409,2190757759251544668354817846444052),(411,923326993851793540),(413,554644894855761138465320394834),(414,932334193106534532),(416,116561924366473),(417,986377388634980484),(418,125354526933045),(419,119860593524899),(420,837766848812695697),(422,815247201408401565),(425,1335348),(428,118761551708365),(432,9445746396616225054880),(434,14093884491595489198127),(435,933445177517486532621052477519),(436,15200626076827186298912),(437,9150274181129967493207),(439,15237582624165078949967),(440,2535581007852476998544656895000622),(441,14130714927699797540944),(445,534854476883373740126638669841),(469,13577312604388730732585),(476,981902380739747986),(480,1013431426018943123),(481,5030456037479264294117187890356248),(483,8117526774614171492486),(484,940942028867007175288410374204),(486,9335065929974743187652),(494,1540282755513507910),(497,3383639),(498,3514711),(501,1827015),(514,136904567431383),(515,123314344747336099095494722),(516,117661972242521),(517,136904566497377),(522,977398225181523992),(533,2353026940507877405003854155259986),(535,12080840825),(536,136904768659609),(545,77380661434362018496241826),(546,32519783084352095310304041002267783739944772943908),(552,140203102224553),(553,2587181836207084593102573619732525165440573471),(556,2150173130585465956269840052797468),(558,8781695123063431332009),(559,9335169517714511872120),(562,12987079838376353505309),(572,1720444885033213983),(576,314472436869243447634991497248),(580,7748752016770491319457928652120096),(582,1121528813467279513),(583,77078356138432821441503394),(584,136350113235064),(585,9445881522747390787746),(590,9408956494009484279928),(595,633901773564598940041336864925),(602,3547457),(605,547233272554991255436640575520),(611,107598678058756989453492260),(615,14093884494344268259387),(617,8855247886883912065045),(622,136349643374645),(623,107603142224867673034489892),(624,9445881505702007373986),(625,118757994471559),(632,103915929854108),(634,1724912746170286112),(636,136350113136693),(638,9408699764637844127901),(652,1117018059497611305),(669,1720444884563615838),(671,14020088513050675290157),(672,13577312604388730732561),(673,11275280409),(676,72846340758794059572854917),(677,123155570753566),(679,1148549310981922950),(682,13429734148748914294828),(683,119687567288493311217205314),(684,307042076661112988414421516332),(686,12752142505),(691,15237542081323072151634),(692,9408965508355497230498),(693,1135039063399170220),(694,1135037413527748780),(698,106390084249006641569767455),(699,1648386740299874350),(709,1144046262788145326),(711,34156139369260889183813649),(712,115465033918161135642280023),(713,1148515773058457762),(714,12618144951954360123423),(717,13023910283276955811888),(719,3579060210201847570461),(724,125356473647236),(725,132502896582792),(729,54708505568580830419976277),(730,1121520566391873670),(739,136904567357609),(741,140204713058494),(751,139104932864169),(757,314474552895283167754157989920),(768,15369552041),(776,1121522215659315334),(780,139648178307125),(781,1144052860663316666),(788,136904567341225),(790,2535595865248236584062326535585824),(791,708130115659372115452030607389),(795,123155503644725),(802,1044959372726550662),(804,9187496479882229366918),(806,1720444884026638398),(807,1139540462862303419),(830,138549740404761),(832,1787965337157812228),(833,520009949623907065356184682592640187359264),(835,8458022326779910829354518493823029),(836,7221082576900328287710876795682852),(837,116558500888606),(838,1121513419298078873),(839,1017933926738911410),(840,3547417),(841,140754200305877),(845,76775645027643704898601126),(846,9150287705672744869909),(849,12544240884268300673106),(850,16711876661),(851,1843368),(852,1144053405720756252),(853,4686035993059998212127),(854,16712081633),(855,15237542078024470118470),(856,12752167078),(857,2535563670948496279326199804018734),(858,1376309),(859,3547423),(860,1144013822497071230),(862,12148162733),(863,139650795937950),(866,53199193175658590463164552),(867,1842030525603495980),(869,12987079847173117673559),(870,1026919676791791668),(871,1368104),(872,17181909161),(876,2353026940507877405001654595010628),(877,11806488197315359408159),(879,3252549),(881,86871083065377),(882,304568916554973918433905401888),(884,3514697),(885,127558517047431),(886,14942340130748496445506),(887,14610298737421724516418),(888,80273342496875),(889,9408924968811891458255),(890,314471832406320128971765948436),(891,756685010740740136),(892,1026900988382969956),(894,127558718374054),(895,684627416702812281),(897,7674552683927042113669),(899,2393574425531799634093971677110301),(901,1482915),(903,292183169117072673797705031709),(905,20771581045703950444968155034079952928),(906,1873559573903409177),(907,262473515126851682402793218114),(908,954843394345042004),(913,117658348617861),(914,77077359820568918949675170),(916,1134987379439861884),(917,1143994578694602878),(919,1153060607123431581),(920,3449189),(921,3481957),(924,139102919524565),(927,115154464449364470646194244),(929,1080944183911415920),(931,1837530228068040750),(932,15200626083974682902576),(934,1153060607593250997),(935,3481969),(936,16711983320),(938,2535600817613557697238882404663313),(939,124826092412252981700476978),(940,963850593599782998),(941,684627416702812184),(942,1008886589873487968),(945,972894629648474259),(949,810728206269186100),(950,6678482547141717557264),(952,98966314860596),(953,38387896309796549677416479),(957,76776087826070365852573849),(958,1139534415280120018),(959,1026920232789541001),(967,8560307181376104611974),(968,1117012568181407864),(969,1013430876733325465),(971,86871619936289),(972,108312768225412),(977,123155571048544),(984,1657393389933207569),(986,125906699329705),(988,140204578349212),(989,136349710581880),(995,1134991228535865468),(1001,17114800369),(1002,9371707167056415219781),(1006,127558516785287),(1012,123151745007640),(1017,4612194980717128228900),(1021,15369412777),(1022,711649014467035166),(1027,1139514621251829917),(1032,14362984647),(1034,98966248038452),(1036,9335097462319832539309),(1037,9298244506566039773340),(1038,8265145769249180598430),(1039,9445872513899875238061),(1040,69291181921210593498186680938554630212),(1042,1376377),(1044,125358822826131),(1046,14093884498193632993367),(1048,72544293960510362747142301),(1049,140204444623017),(1050,77380587633869427754893516),(1051,633901773527709959895014596805),(1054,139104932995241),(1058,9371648623562545864725),(1062,77380587588826834210062549),(1068,851279847053607069),(1074,1080968925809049744),(1080,76171182117838041390874820),(1086,2535588436701454094533093818335264),(1087,981897982155882520),(1089,9445881522748464136354),(1090,1026940575633997924),(1091,77380587633858430155210914),(1093,139100369043623),(1094,983027758704023977209119653892),(1097,1144039658134085701),(1099,14020097521899197399100),(1101,99517749076101),(1102,309521886338924840862032855069),(1103,12148088965),(1108,105015844151461),(1115,140200551743650),(1122,434217),(1128,1139514621721690274),(1134,9445881522745175875746),(1136,140203907162248),(1138,8412697201091874013390),(1140,1026940575633998021),(1147,626473226892672726680956543029),(1148,99517413433477),(1149,103366241099909),(1150,14093884498194169839678),(1151,12618104422856315822165),(1152,779213455983091866),(1153,1720444882952806462),(1154,3416421),(1155,1148557008368713906),(1156,102762273731957281459183645),(1157,3416445),(1158,9445872508950931742893),(1159,2535603292888878138225496202870864),(1160,103371939272156259507961943),(1161,309521885785522518650746675232),(1162,130857454428326),(1163,1153061708313116883),(1164,815249400767201437),(1165,66498963579883554308505740),(1166,9445872506202152960213),(1167,1153061709319864540),(1168,3383679),(1169,3137917),(1170,38388006981251043833643039),(1171,38388007003775639510253630),(1173,2535603292889062664220725840937040),(1174,138548733771806),(1175,71334740735372763992096820),(1177,292188911588520834529724375060),(1178,11946737727),(1179,277332120402534598015944507438),(1180,6641516970611116269620),(1181,1148557008301686972),(1182,1589822351414583366),(1183,2576168112700718175857000131002400),(1184,314470019017617729175188652064),(1185,9408641214544354812066),(1186,140204444623064),(1187,1148557009911980194),(1188,3416405),(1190,1967626492090101650069814245589012),(1191,103668968123693699798007840),(1192,102762421305909871135719444),(1193,127558517047465),(1194,3514721),(1195,240188780625111996147993804832),(1196,3449173),(1198,619027450555899340452879679642),(1199,1153061709319864508),(1200,138546786844696),(1201,1017928977191755954),(1202,15200554017583478210592),(1203,262470492037476332793191841836),(1204,12617949331),(1205,1026913082138239016),(1206,120960709206169),(1208,1044928033289609351),(1209,77380661380303427791585442),(1210,1139529467276443805),(1211,1540277),(1212,1013429776952729733),(1213,1116972980930379896),(1215,19275915559573569796066474858350149652),(1216,16980582641),(1217,8855464059666629992472),(1218,130857454583977),(1219,16980025501),(1220,981897982156111924),(1221,3514709),(1222,140204713124072),(1224,3449209),(1225,8412706206641659936900),(1226,14093884494344268505150),(1227,85772174868508),(1228,1148557008301629628),(1229,810733705034899477),(1231,945889557857612051978576912446),(1232,16712081624),(1233,98966247473193),(1235,139648245465214),(1236,9445881516150522241214),(1237,117659019165721),(1238,1144031963700273247),(1239,131956697145449),(1240,954862083559333940),(1241,16040476847),(1242,2576175541550174941234547688718396),(1244,954846690396545048),(1245,1049447026616762533),(1246,116559507521589),(1249,314474552157359355011298205716),(1250,9335178530960543547549),(1252,3449175),(1253,3449161),(1254,257520848090868998546137546760),(1255,63145550647122476797166260155119534116),(1256,1153061709319880926),(1257,1896067126075777094),(1258,136903493230745),(1259,77078356052830892477218978),(1260,76171182140357687318487176),(1261,11946811455),(1263,299617157098853710880727294034),(1264,2535603292888472296343975930331168),(1265,8560320698775009263749),(1266,2535603292888472287334577115463712),(1268,83571272818712),(1269,9187523506980572004504),(1270,15827743316089602965536),(1271,1482916),(1272,12987016787982040104992),(1273,9335097462319832735908),(1274,12148162621),(1275,139100368961693),(1276,8412526029114077519893),(1277,9187487472685860331672),(1278,1148557009912316094),(1279,1026937271394050132),(1280,118207700779032),(1281,137454121795771),(1282,12581116359116990382112),(1283,12987016787981905428505),(1284,1144046262788087982),(1285,9187487447942821503061),(1286,1148555905367113890),(1287,972870438983245969),(1288,123155973701728),(1289,9187487471583462883415),(1290,136905372639385),(1291,12617949348),(1292,98967321215001),(1293,1153061709319413922),(1294,98966314582046),(1295,136904768676053),(1296,871577493332679891421682638878),(1300,257520848017082022251299340296),(1301,139649252048921),(1302,103367511418528140333039647),(1303,8264843990133075779605),(1304,12752216230),(1306,1144031963364728927),(1307,131956697014313),(1308,9371909829040452395032),(1309,7748194942241508022846698342170668),(1310,139650057355385),(1311,3023201),(1312,2292179711696774792755625400336416),(1313,98966516506685),(1314,12147204133),(1315,125907236200617),(1319,1157562001888608368),(1320,881451091183207301929778053156),(1321,139104932864153),(1323,8117414157133615865989),(1326,815244451487399960),(1327,7969808689242353901701),(1328,12618144956902162473030),(1330,116559507521561),(1332,972894631594369157),(1333,29319919509905216216023072),(1336,29319698144468883111936031),(1337,1031445275444158597),(1338,1044931881915850887),(1339,137454121820307),(1341,1026920232789540996),(1342,810732052076199969),(1343,138549740404789),(1345,136904768675993),(1346,62870046267194771252543621),(1347,14130737436900499054674),(1348,2576106208444387255836348590063647),(1350,1135032458745126981),(1352,114852565098911132782731356),(1356,12752142511),(1359,14093884498192089202719),(1361,103366240837765),(1363,2535603292889062655211326757535792),(1364,140204444549345),(1367,1720444884831887391),(1370,70126147164364328817426564),(1371,77380661366775035649687714),(1372,125906229543045),(1373,38387896309791601807999007),(1374,1135011021691650204),(1375,1121515068766781621),(1376,9150629988593227210872),(1377,140204713124056),(1378,120960977641668),(1379,4686035993059998187551),(1380,38388006850629059836379167),(1381,17114218671),(1383,38388006967745192619638820),(1385,1482789),(1386,11946811551),(1387,140754200338601),(1388,1540295950055694421),(1389,14093884496545103724606),(1391,7859263343234412232836),(1392,125356406153333),(1393,1026919679208005684),(1395,98966315237428),(1398,7047444454062500708488),(1399,68916889132202542184530077),(1400,126035128867289459990429732),(1401,99136086640987944151187464),(1402,107600485893721058859302980),(1403,1080994217999302821),(1404,140754200223957),(1405,1153061709319749822),(1406,12617998517),(1407,14093884494344469831742),(1409,1153060607593251003),(1410,125358017388709),(1412,14130629332913497563162),(1413,17181909097),(1414,1711506404651393084),(1415,14020097521898996146236),(1416,940910600596194861120471334972),(1419,9372085504066173853822),(1420,13134604256868827963428),(1421,9482765983353985859765),(1425,108312969494662),(1428,1148550411701502118),(1429,1783487032539594798),(1430,13134604256868827963460),(1432,9445881522748665594029),(1433,1148557009375109293),(1434,132506722255023),(1435,981902380337037398),(1437,1026939476592181380),(1440,1121528812796240038),(1441,2576175539736011349473519827648544),(1446,126034796735813694035361812),(1447,136903963369685),(1448,1121527164670066785),(1451,111225787599528250737033264),(1452,1080987069898653895),(1453,1657386792662138897),(1454,12617949347),(1455,8458074323888559693652228924153924),(1456,126034796825896133218549828),(1457,72845455265533976401526924),(1458,14020088509751603462235),(1460,2352999702804366491168061698342932),(1461,14093884498194169970782),(1462,9445881522748665798861),(1465,1121528813467664553),(1466,1144046262788169902),(1468,130307430326404),(1470,7674638256168252850309),(1472,119859250970779),(1473,140754200223897),(1476,12986944728738331623441),(1478,140204444491992),(1479,9335178533710866424028),(1480,9335178533710396661980),(1481,1139534415280120004),(1483,13872496543863466238040),(1484,15200662117170553880664),(1485,136905037226180),(1487,1724943534777884757),(1488,292183169190877665041144496160),(1489,972865490711093381),(1490,12986944725439730024479),(1491,139104932995288),(1494,13577312605488242360361),(1495,2292184663456931934276724996833312),(1497,17181909233),(1499,52896666541324006669254792),(1501,14093884498192559169598),(1503,13872496543863466139736),(1508,127554691563656),(1510,140754200207513),(1511,15369412741),(1513,1148557009039925461)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2749243 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x242422581371409 0x841d481070fda 0xf0c01087cb005e 0x92c001404f809e) (w 0x2e442e681da820f 0x6a624d81a883b3 0x13e010804f0469 0x13a079c0f30c5d)) (q (w 0x2302027c02f04ce 0x5f422980bb0c22 0xf5c05b88030a52 0x18dc46685f30bda) (w 0x1c4336865f005e 0xf5c51c41db809e 0xbc13384850cbe 0x886038804f03b6))) (q (q (w 0x8d63e480b71011 0xf5c1dd80b713f5 0x93602780710cda 0x1a1a163c52f13d5) (w 0xef42da8805099a 0x1ebc05d86cb04ba 0x1c241d483d7049a 0x23fc11a83e30e36)) (q (w 0x76c01785f30442 0xc02780710cd6 0x92e01781db0496 0x13c33580a10469) (w 0xbc0ed814500e2 0xbd412e8804846b 0x71a126c0b707ae 0xa4c085864d071a)))) (q (q (q (w 0xc15e8115057e 0x284a085c5f3025a 0x8d408583bb049a 0x514038804f0cda) (w 0x76c499843f088e 0xf943c287110d6e 0x23fc3848949078a 0x17b41d485f30442)) (q (w 0xefa085c24b005e 0xc4c18889490002 0x2e94535871d0faa 0x62f683a9025a) (w 0x40e3c0b7101d 0x187452783910442 0x1c432f802f03b6 0x1f545a64001809e))) (q (q (w 0x4b45d28a6b0e3a 0x17b400081c70752 0x1f3c1c881450442 0xbc0ed861d149e) (w 0x13c038865f0216 0x13a000c02f04ce 0x1672038c0010da2 0x109c2fe410b85b2)) (q (w 0x88616f84a883b7 0x233c11ac2f50665 0x93621987908497 0x192c2b985710889) (w 0x23aa149c2bf0c9a 0x230216cc8d50a1a 0xea189c8530a26 0x3440db433384d6))))) (q (q (q (q (w 0x161c2804351832a 0xe5e38e84a8871b 0x98a1dec69b0a05 0x9f6082827d04f6) (w 0xe360e881190719 0x2cd4320856303a1 0xf0e31e85cd0c26 0x22dc2bf824d0cb1)) (q (w 0x18f42b185611106 0x1984307883f12be 0xf9609887e2849b 0x2172216c6a710d5) (w 0x2604222c87504ca 0x21c100823288a7 0x16dc49f445b811e 0x15c43a4446d96d2))) (q (q (w 0x24ba1c5c38b06de 0x10f40d1890509be 0x2e9403a89cd0e3a 0x17a405b87f9025a) (w 0x148449c886d0d9a 0x12941c881db131a 0x18741d483d70776 0x21e432f88730a36)) (q (w 0x114c35a8849085a 0x1d4c16b89ec80eb 0x4261c8810901c2 0x1fe408ac12d0229) (w 0xe4413682050347 0x212403a842d10e6 0x111403ac4530d6a 0x27421d83b883b7)))) (q (q (q (w 0x8fc5018287013b 0xa1e3318290840b 0x28b205ec50d0179 0x176c5cb4291875a) (w 0x10b62ee8a9085af 0x39221dc5e314a1 0x178c54840e590b2 0xd36385834c88a7)) (q (w 0x1c5a11dcb5d0475 0xfc437a42e585ca 0x5762f3815c893f 0xdc2257c1c313ad) (w 0x14d40e643718a6a 0x13562f889de839b 0x3c226fc5e912fd 0x19bc0d740f18e16))) (q (q (w 0x13ee29d8a3a835f 0x8b2039c11f00e5 0xaac4b4411f8802 0xf1c0038b78845b) (w 0x18fc2eb83d309ce 0x96c23b82550ba2 0x19b434943c78556 0xb9629c82e489cf)) (q (w 0x21f20e4c1c9095d 0x9b43e744af8bc6 0x23bc41d89468a7b 0x203c25a83228ae3) (w 0xf1456a82b50e0a 0x224c2f488d104c6 0x236442387f1162e 0x251a191c2890472)))))) (q (q (q (q (q (w 0x15c410d832306a6 0x261c4c0824512ee 0xe442b78bae8647 0x86c09b81eb0896) (w 0x293c3f888cd0a36 0x14842fd898d0cda 0xc8e4c3861d0646 0xc8c4308813128d)) (q (w 0x2542191c0750752 0x127c124435385ea 0x35a1e2c7c30bd2 0xc6c463449f8296) (w 0xf161e287c08637 0x4dc225856f08d9 0x231c3f5848503d6 0x234a236c5f30752))) (q (q (w 0x73411a431b8636 0x192c2b985c30c16 0xd4c37d89210c9a 0x290414c85588ae3) (w 0x4dc225848112ae 0x234c3f283910716 0xbd417889871182 0xc6a14cc5f30c3a)) (q (w 0x137c2b8816713ee 0x192c18885c30c1a 0x1bec1f1892107b6 0xbc62f983a906a6) (w 0x1f9409b844b1299 0x230446989870722 0x152a14cc29905e2 0x1bea178c485092a)))) (q (q (q (w 0x12061d483530ace 0xbc415e82f30be6 0xbce353826d078a 0xa6410d89870635) (w 0x5141e282f105e6 0x1a9c4c08a3704da 0xbce4c3846c8533 0x42218dcbcf0f45)) (q (w 0x146c10d831b0816 0x1d4421382f105e6 0x1a9c4c083d70776 0x1d4191803b0532) (w 0xbc628480708533 0x27aa179c66d0bf5 0xbcc1eb83bb019a 0x17fc47382f08637))) (q (q (w 0x14e412542f19586 0x1424125c0710a6a 0x109c33685fb15ae 0xea41eb83bb05e2) (w 0x2cb403842f1819a 0x23bc28680708647 0x142419143c591ce 0x1c0439983c5131a)) (q (w 0xea417a85e906a6 0x236412e87ce8647 0x233c038440b87ae 0x197c4c68ad70a12) (w 0xbc441e83230816 0x14bc12542f18532 0xc6c125c3a90a12 0x231c2428ad88637))))) (q (q (q (q (w 0x17ec1f1866b0cda 0xea41a9850d0df6 0x2012191c5f30496 0x234c1c880b7022a) (w 0x974236c8c1107a 0xf5c12585ff084e 0x92c17983bb0646 0x8d412e88ce8497)) (q (w 0x1c429a85390f8a 0xc6c1d483d70496 0x92e4c08872846b 0x8d614c823505e1) (w 0x2b5a14cc83d0789 0x2362178c179065a 0x11b421342f38532 0x8d218dc3d70bfe))) (q (q (w 0x137443a423587e6 0xcb605b8323846a 0x12541e2c2190901 0x8d4196880b11e6) (w 0x18041be8810865b 0x137e1eb848182d6 0x8d419688d503b6 0x162405d8318865b)) (q (w 0x14be0b58601012a 0x1eec12780a71581 0x29e28481950b96 0x23ac286845111a9) (w 0x13c1968451814e 0x237c1eb81db0646 0x9b43e54323846a 0x261c07b87ec865b)))) (q (q (q (w 0x86419180f78752 0x232411a88f3090a 0x15663538539846a 0x634112824f0921) (w 0x202c12a883f11a2 0x13c28483c5092a 0x8e411a88f311be 0x8641ef43c58646)) (q (w 0x14e41e286a68ae3 0x7640d7845e878b 0x156441f81790f6a 0x8d419183c511aa) (w 0x9b442e41af8a72 0x91446f850d005e 0x1f2c0d788eb0646 0x1fec35341af846a))) (q (q (w 0x6bc46a85390646 0x2f3c3dd41af846a 0x25241a988d503b3 0x6bc1d485710e12) (w 0x6bc1b582350646 0x25ea0d7c23511e6 0x23ec4b4823b02b6 0x27cc1a0436b8556)) (q (w 0x5e4101ca470406 0x142428688d509a2 0x93424788828683 0x9365998661107e) (w 0x121c46a85e916d1 0x202c55c81370896 0x261c05b87bb0fda 0x9b446482390f96))))))) (q (q (q (q (q (q (w 0x8d41d4885d0d4e 0x93447543c58646 0x6bc1e2804f0682 0x8d446f83bb0646) (w 0x9b43eb41af87e6 0x2e82051c9870146 0x1eb42f984850896 0x261c1d480a30f9e)) (q (w 0x4dc09e87ac8147 0x28e51780a3046b 0xc8e1fb83f10f81 0x1d419189870145) (w 0x2362051c1af0646 0x1aa4422825f179e 0x1faa12fc98711de 0x11945108ba50722))) (q (q (w 0x17cc1ef83e30e36 0xf5c4d6898104be 0x97e05b89870752 0x125415e87071181) (w 0x200c2f98121179e 0x97c46687e30eba 0x261c05880bb016e 0xfcc05181af00ea)) (q (w 0x28e1f881da80eb 0x28c1f8848501ed 0x1d446488f30432 0x28e1518afc80eb) (w 0xfc40ed870b128d 0xfac2b440f780ea 0x7440cd85870a0e 0x81645b84d1040a)))) (q (q (q (w 0x1af40e888b71531 0x76c191c2390146 0x3dc03a883f07e2 0x2324415894681ef) (w 0xfcc03a81db01ee 0x3de0e684d680eb 0x134a03ac6a700e9 0xbc0edc50d174e)) (q (w 0xf1603a81af10de 0x2943e281db00e1 0xf5c4fc8427078a 0xb1c03a81af0776) (w 0x76e03a83bb07ae 0x2944378b0b005d 0x6bc0ed866d00ea 0x1f145858070858f))) (q (q (w 0x1d40ed866d058e 0xa6420541db87e6 0x76c06686d10cbe 0x1b4403a429980ea) (w 0x2dc0508808858f 0xf160668145118e 0xc6c03a828b03b5 0x1d41dd83c50a1a)) (q (w 0xb1c335829903b6 0x974286846c8517 0x1d41eb828b11b6 0xb1c335829903b6) (w 0xe441b9853a8517 0x14dc46188db090a 0xc6e2f980710a6a 0x1d418d85090515))))) (q (q (q (q (w 0xa2e163866b0532 0x21cc286825d10d9 0xa2c437802f107a 0x294c03a81db07ae) (w 0x1d20edc3f303b6 0x97c463425d9416 0x17ec335831b0a1a 0xbcc12e81af08da)) (q (w 0x1d40ed898d05e2 0x1d42ef80750a52 0x261c34e41db87e6 0x6da12ec1db035e) (w 0xa8c4688105031a 0x234411d410592ee 0x53c034880a84bf 0x23cc24280a100d3))) (q (q (w 0x1094464889511be 0x2943e583bb07ae 0x238406880ac8143 0x28405287cb1192) (w 0x76c03a81af0b1a 0x8b447d81bc8143 0x1fb2056c2ab06d6 0x63c46a80ad05ee)) (q (w 0x13c28483a904ba 0x21d446488df00ea 0x286a056c1db0142 0x21d405688f30cc2) (w 0x2860ed883f0142 0x23cc242810700d1 0xf5c21288c911be 0x1a605287cb0776)))) (q (q (q (w 0x183c1c682a50409 0x21d405487ed00d2 0x20fc0d783bb07ae 0x143446a84d10122) (w 0x13c28480a111d6 0xd040ed88df00ea 0x13c1dd80a111d6 0x1a60ed88df00ea)) (q (w 0x2ac12785a70991 0x20fc25381950f76 0x14243378471029a 0x2a43f688df009e) (w 0x2943e5807500d2 0x14ba048c1db035e 0x23ac28688d508a2 0x13c05287cb0122))) (q (q (w 0xf5c0d7807511be 0x261c048c1db10ea 0x23cc10c809e8143 0x235403482f50cde) (w 0x28434e8075031e 0x29c0ed8091035e 0x1a7446f8075009e 0x1a60d781db0142)) (q (w 0x244034834111d5 0x237c03a83bb009e 0x2012027c3f303b6 0x25aa034c7f70a26) (w 0x209402740758a3a 0x27e24285668123 0x9a40278ae30041 0x137c04840a1809e)))))) (q (q (q (q (q (w 0x31439540a18142 0x29e44f87a2814b 0x8413885110f85 0x2c0c0e840ab809e) (w 0x144437c40ad91a2 0x2ac44f80b10176 0x284048804f0042 0x16ac01a845c8157)) (q (w 0x20ba01ac1cb0afa 0xac42d841078a22 0x8942be85ab08ba 0xe320a7c0ad0396) (w 0x22dc13185d5047e 0x83404a418f832a 0xeec2688202812b 0x5e402780210a12))) (q (q (w 0x13e04880ab0142 0xea048c48909f5 0x12c2050c6b51346 0x207c48f40ab8b36) (w 0x25e404341af8c1e 0x254a088c0e70222 0x76e29485b5007a 0x80e23184730f21)) (q (w 0x1642102c1ff03a1 0x14141f189210ade 0x29ac258830f0e36 0x21e41c8825d890a) (w 0x21d41258529131a 0x6541fe813d04ce 0xa2c133886a8517 0x6543c7428b8142)))) (q (q (q (w 0x177c13388748533 0x219a145c0a10516 0x5ec4f142a584d2 0x10bc14542ab89a2) (w 0x191c2b789108517 0xf8c242809f0b8a 0xba44a9409f9242 0x5cc5e442c785da)) (q (w 0x304163816f05e3 0x2540b542f3818a 0x1940a18110812b 0xeb405e86ee8223) (w 0xdbc0a1c3df111a 0xc2a0b5c3e3090a 0x175413142f786aa 0xc3c2b782b50a0e))) (q (q (w 0xf7c1ee85911206 0x1d6a18dc3e31242 0x314060878900b2 0x98c3d7813f05e6) (w 0xe442ea811504ba 0xfbc3e081db0f9e 0x17fc2ef898d0f92 0x10bc3e58529107a)) (q (w 0x28414587b3032a 0x20dc48e428b87ae 0xd0623b897507aa 0xd1c009801705cd) (w 0xf4a17fc30505fe 0x34474801705d6 0x27a1aac3470026 0x149c04fc5f3032a))))) (q (q (q (q (w 0x22341b68b2a86d7 0xdb62f983dd0b22 0x240a1b9c4950635 0xdb42c883df03f2) (w 0x17cc4cf436d8be6 0xf8c490836c871b 0xcd419c84a286db 0xdce1b9875e878b)) (q (w 0x6c4205c6bf10c9 0x35c015826302a2 0xf3c02d8b930bae 0x107c23482690f76) (w 0xa2c05b86a7032a 0x114613488c8884b 0x2b845cc4425884a 0x125418285170636))) (q (q (w 0x2b9c05b87f91726 0x21cc20f86a7032a 0x109443c886b10ea 0x6f2182c2190516) (w 0x3416341bd80b6 0x1ce41ce83470026 0x107c23484cb06c2 0x109605885270cde)) (q (w 0x10941e1827d06a1 0x19bc2348527032a 0xbac17383cc84fb 0x4c0068017068e) (w 0x132c1b08739073a 0x5e337841f08d2 0x1a9c134883f04f9 0x1d1a1a8c3050516)))) (q (q (q (w 0xd4422843618d8e 0x21ac13e86a686a3 0xa2c1828351102e 0x139c352886a84fb) (w 0x9f6145827d0842 0x13c13e82a51159 0x13c13e88a314a6 0x175c13142a58516)) (q (w 0xe9c2e48688860b 0x936126887486a3 0xf4a025c04b0f4d 0x7842d7439d96f2) (w 0xf521e1c3770ac6 0x183c48f883506b6 0x174457b863a884b 0x22dc2e5445d84b6))) (q (q (w 0x220c1e189d088bf 0x16e41a843c38afe 0x24742b0835488c7 0xd56234841f0e72) (w 0x22dc43f849715f5 0x11a43e78b6d035e 0x1bcc51e435586aa 0x24ea236c469083e)) (q (w 0x9c43e787b30786 0xc2a236c46908da 0x1e4c5c985d71136 0x16c2244c469083e) (w 0x2b411285830a4e 0x211a1ccc90d0732 0x11a42368399050e 0x11a420f8424850f)))))))) (q (q (q (q (q (q (q (w 0x11a41d987928733 0xde448b8792884b 0x11b624d841f098a 0x2b2247c34705d5) (w 0x8bc0db4497921a 0x128e23e83dc8937 0xf6a22fc81708bd 0x2bca170c2e105c6)) (q (w 0x2712171c04905f2 0x259a1edc4771062 0x117a108c2110426 0x84e43c8661035e) (w 0x84a22fc79907a9 0x29d4163421386d6 0x97c11285270162 0x2094109889f0e16))) (q (q (w 0xfec256843d04d2 0x97c3b685aa8427 0x17dc57085dd0e16 0x20942f882130ebe) (w 0x84e1fd84b10726 0x24141f1835107bd 0x95c3b0875f02ce 0x21cc2ee82390bee)) (q (w 0x84c1fd85f111a6 0x12c42568391087a 0xf7a109c26907f6 0xf8c4c885f70b72) (w 0x17c4109871b0e3e 0xf1c50e421387f6 0x4b409b8269132e 0x137c41242138426)))) (q (q (q (w 0x1fd412f42138426 0x7417e43518ff2 0x72200ec32f0652 0x2dc3fc83510472) (w 0x84c23e848704d2 0x84c1eb8a35104a 0xaa44a188d08393 0x5c42c942138472)) (q (w 0x20943d98213142e 0x2b6a17ec1c90472 0x17dc2db85b9150e 0x654131875f056a) (w 0xfec2f887c906d6 0xbf43e78239104a 0xcbe0e482690f6e 0x1d7c1a8c5dd0bed))) (q (q (w 0x98c04a831b0f86 0x1f3c197858d032a 0x9a43db823905fa 0x72441283fb0be2) (w 0x29740e4842e812b 0x7244128095090e 0x304052409584e2 0xf8c490838c814b)) (q (w 0x2541348ae28393 0x41c05d82c685fb 0x412197c5090162 0xa62082c2c70066) (w 0x1d8c082801102ca 0x227c197889f0852 0x12942fa83d705fa 0x120441280950a12))))) (q (q (q (q (w 0x252082c82507ae 0x20942408105135e 0x174c1e6409587ae 0x19bc1438354820b) (w 0xbf635c8878850f 0x2e4a197c3af07bd 0x107c236842505fe 0xe6217fc4690cc6)) (q (w 0x29c43543558cc6 0x209413882690f82 0xe3635380a7812a 0x2db41438739068d) (w 0x190c1aa86630352 0x6a6053841f019a 0x2540d483ff0549 0x125a143c38d0516))) (q (q (w 0xf6a0e7c1cf0396 0x1ecc0a743478b9e 0x149c5c785610912 0xd563378469121a) (w 0x4343c987b30159 0x149c1aa85cd0b9e 0x11a448681cf0232 0x149c0a741198cde)) (q (w 0x24ea0a7c66f121a 0x11a43d987cf0426 0x73c0d482fc839f 0xe341438245014e) (w 0xc0405d83368353 0x12244148b930e16 0xdcc2fb41cf883e 0x1f0c2ee819514ba)))) (q (q (q (w 0x29c2f881cf07fe 0x6a60d4838d050e 0x6a20e7c1950d61 0x46414341a984e2) (w 0x1d44d780a707ae 0x41c0a741198352 0x1d408c80cd0516 0x29c23483d7135e)) (q (w 0xbfc13e40758352 0x29c03a80950516 0x1d41c687fb07fe 0x2561fc88c880eb) (w 0x29e12280750499 0x1112083c26d0075 0x82c044411980ea 0xe4c13187a703fe))) (q (q (w 0x234408a819b070e 0x81c01282551016 0x1f2c12b85a9016e 0x29c13688f30472) (w 0x46403a885d107e 0x2dc08a880a814f 0x21d43e58a1b11e6 0x217441f86b504da)) (q (w 0x25405388eb0722 0x23ca053c0751192 0x46603a883f0646 0x111408c86430ced) (w 0xa8208cc0a700ea 0x1e9a0a7c8f3057a 0x34c0d4c39315da 0x66c1ea811504c6)))))) (q (q (q (q (q (w 0x202c10381d10c6a 0x1dfc35e82550056 0x8e42d480b704ae 0x21d413680a30f96) (w 0x46433088f30d6a 0x20fc42e8095014e 0x2604051c0751192 0x1f3c3d98946814f)) (q (w 0xa2c08cc03b04da 0x84e0518bcd0146 0x1cbc14584210681 0x28c5e6828a849b) (w 0x954239845c84fb 0x276c4ab42878e9a 0x1ecc1c8821b11a2 0x8e401d826d0f92))) (q (q (w 0x17f41f782870512 0x9345e68235090a 0x28c053821304fa 0x9b45e687c08427) (w 0x84e051821310a6 0x954015863507a9 0x8e42d4842104ae 0x1ad43e0886b049b)) (q (w 0xa4a13ec85304da 0xd645824287932a 0x96c12a85d707a2 0x26ec12b42938842) (w 0x18d41e783d50bae 0xbf621082930552 0x9f6051827d0425 0x222a17fc26d0eb5)))) (q (q (q (w 0xa2c11c82630336 0x7341d54323856a 0x1c84490874f15fe 0x12c42b9828d0e36) (w 0xe44084838b12ae 0x17cc24283f90436 0x5143e487c30f5a 0xec1368119146e)) (q (w 0xa2c1e382350646 0x272c171816a8213 0x1c7438d871f120a 0x17cc0a281370962) (w 0x4661fc8391090a 0xe441fc80b70345 0x10c417e88790496 0x9f4084865f0d6a))) (q (q (w 0x28e05180a70426 0x1a9c05140a789ce 0x143417a8b5e8147 0x88c36281b08213) (w 0x2c0328177056e 0x2b0a0b5c05d0296 0x26cc2d741a38836 0x88e0be86a6839b)) (q (w 0x92e465867111d9 0x12ba13ec34f0aa9 0x16ec0a1428d889e 0xf8c3a781f70c46) (w 0x1c8453589051216 0x121c00d871d0e36 0x2c43ff8719174a 0x21ec45380b70176))))) (q (q (q (q (w 0xe442a385e30a1a 0x248c588414387f2 0x166215bc61d08f2 0x2042171c5470a1e) (w 0x1404281857b07d2 0xc8e24686a685fb 0xd0609c81250f19 0xd3e433804f10d1)) (q (w 0xd5603a804f0e31 0xd66127805f036d 0xdce59b804f0619 0xe2e31385b70c55) (w 0x19641bc85a50745 0x10d423d43798cba 0x1a9a1c6c3d507a2 0x2282142c2850a52))) (q (q (w 0x50c4524399817e 0x2c40968719179e 0x197c3ff88ab115e 0xa1445180b70cca) (w 0xa2405d85fd0732 0x1f7a0a1c23904aa 0x22ac33a89870232 0x5dc452884f0a4a)) (q (w 0x22c40588719179e 0x229c12b80bb0286 0xa144518239019a 0x17fc28485fd0732) (w 0x98c35e88b68233 0x7ac45241438472 0x2eb41d5856f0a8e 0x1d3c0ca884f0a36)))) (q (q (q (w 0x4b41c884b10e42 0x199432f88ab115e 0x22dc55b43af890e 0x8e40cd84f70d7a) (w 0x1ffc0a183af0bf6 0xa144518823016e 0x50e08c83ef0732 0x2ec058801b0e31)) (q (w 0x12b422086ef111a 0xe241c789c912aa 0x11e43b987830f0a 0x26044578605025a) (w 0x12141f788a710f6 0x22c42f982851146 0x1ffc08c81430732 0x4541cc438f816e))) (q (q (w 0x1ffc0a188b107de 0xe3c4558391016e 0x46608c82851146 0x50e08c89bd10cd) (w 0x26f21c7c2950005 0x464433839982fa 0x219c29489bc875f 0xbc438c43db8232)) (q (w 0x2c40c780bb01aa 0xebc45888230a52 0xfbc0d541438286 0x22841ed81430bfe) (w 0x6ae05b87ff017e 0xf7c44683ad0ddd 0x1c6c2a683e306de 0x18142f986cb121e))))))) (q (q (q (q (q (q (w 0x5f442742f18722 0x228c2118398875f 0x6ae08c88670356 0x1ffc001c2970005) (w 0x22bc19188a3016e 0x50c0d588ab1302 0xdc208cc11910ce 0x1ef20a1c6090c0e)) (q (w 0x213a0d5c11904ce 0xe6633386d100a2 0xf6e08c826d0f79 0x4641eb8427075e) (w 0x6ac43343998732 0x109c0be8a648357 0x4643de83d7094a 0xebc02888a2875f))) (q (q (w 0x3140608718884b 0x177c4574435913e 0x1ffc4bb8289056e 0x228c0dd88ab086a) (w 0x22c4212884f075e 0x14a45e442b78732 0x93c115816e8733 0x6ae15b81aa875f)) (q (w 0x276215bc41716e5 0x16c1634425804e 0x2c40ca81b512e2 0x13c03a88a2886b) (w 0x11762b685ac888b 0x18d413d88a90cea 0xf74434825504ae 0x26b4256871b07c6)))) (q (q (q (w 0x29c2236c43d0d7e 0x21cc3fc88690722 0x11b433288b70d7a 0x7ac1f785f904c6) (w 0xb2c48c80a088db 0x13cc53b82830c36 0x1b4404c80150bf6 0xcfc109847b04c6)) (q (w 0xc2c1e980e90132 0xcd4004837d03d6 0x1b4404d803d0632 0xa0e4d587be8427) (w 0xc3c23686d10426 0x26400a8375083a 0x7ac18583d301d2 0xc6419a800906fa))) (q (q (w 0x10843cb809b007a 0x59428140998182 0x1d41a740e982c2 0x99437b421390d2) (w 0x584008864886fb 0x1c2c3b5837d02ca 0x543d9883f017e 0x19121bec0110016)) (q (w 0x11b60b281610022 0x9a4239c257102d 0xdf4244c15f02c6 0x5940af81a486fb) (w 0x69613686f682cb 0x11ca246c48912f5 0xdf40af816304ce 0x1124084839682c7))))) (q (q (q (q (w 0x11045b243978722 0x129e23583d488e7 0xfb2262c27112f5 0x2fc43f43ed882e) (w 0x132e133875a8993 0x25ea1cbc403072d 0x14a416344d384d2 0x6960d284df82c6)) (q (w 0xcdc26484f3898a 0x13260b18343067a 0x140c27f82090b15 0x14be20983d08413) (w 0x1bda29ac3ef07a1 0x291c37b453980a2 0xd0c286851b110a 0x58c19b833d05ce))) (q (q (w 0x14e626f85388aab 0xbac34681a50eb5 0x22120d2c16305ce 0x15662a285471736) (w 0x27bc35e81eb0309 0x11241c8892b0ade 0x7d22b0c2390bca 0x180c2ac85610a72)) (q (w 0xb9c17682390bb2 0x1c6426f855505d6 0x13240d283730e52 0x58c19e83370686) (w 0x8c62f28230834b 0x1daa29cc9d50515 0x137c37b81a504ca 0x137e279875a834b)))) (q (q (q (w 0x14ca139c27312f5 0x13ce28384ff032a 0x11040fa841f07a9 0x107c1e84533887a) (w 0xe4423f84a88aab 0xb9c299855503ea 0x145c010871905d6 0x1ca416b876912aa)) (q (w 0x2cdc1ff85f106aa 0xd0c19b833d0992 0x137c0d2897b02c6 0x5fc199876a8a67) (w 0xdc430b81f103a2 0x148c11b82790bb2 0x741ec82e50eae 0x155c43884ef0dbe))) (q (q (w 0x15142a6872b0906 0x188436584a9110a 0xbb42c6842d0c4a 0xbac17382dd0de2) (w 0x1d7c28b80210bb6 0x255437487611216 0xd5439482d70ed2 0x132459b83ff0be2)) (q (w 0x58c1a18337067a 0xe4429981a512f6 0x8de21e83d2803b 0x1c6417582e7003a) (w 0x132459b85170042 0x58c1a18337067a 0x7d200ec1a512f6 0xbac173801d0aaa)))))) (q (q (q (q (q (w 0x2cdc28b80210e32 0xd0c19b833d0992 0x137c0d2897b02c6 0x9e60d284d2803b) (w 0x42a172c41f094d 0x5fc072410b8c3e 0x50c44281f109de 0x42c1c585450a8e)) (q (w 0x12a424184870ffa 0x7d423d83910966 0x1dac1e883d3083e 0xb9c16e82ed04f2) (w 0x145c010871905d6 0x1da44aa87611216 0x17c416b87670e9e 0x181439584df07fe))) (q (q (w 0x25ec1aa8729003a 0xcf42648b37034a 0x8dc0b18343066e 0x25ec28b80210e32) (w 0xbac2648b37034a 0xd0c173833d066e 0x16dc215401d82c6 0x1884072c5c50b86)) (q (w 0x2c405d87588217 0x9a4434889f0287 0x69641282710f7e 0x5b20f8c90b0715) (w 0x144c2fb41f587e2 0x13c22488f4846f 0x241426383be84f3 0x22fa16bc5e91292)))) (q (q (q (w 0x2ce0bb804f0166 0x1d416ec9d511e5 0x2cc458896d117e 0x5e41498bcd0c6a) (w 0x2c6c272824c8167 0x10840598bcd0862 0x93625e86748167 0x19d2149c421157d)) (q (w 0x29ec52f84bd142a 0x9445e680b30842 0x93427142518526 0xed42ff872b0a56) (w 0x26ec218424d8842 0x9440c1824d0d1a 0xa4c0f38bcd0166 0xf544dd85fe8167))) (q (q (w 0x108414981e70166 0x21e4458842102fa 0x936298849a8167 0x14144d9891901e1) (w 0x8e41c98a6b061e 0x2643954127824e 0x26cc0db85050066 0x107446681d10692)) (q (w 0x65411c84130a52 0x8ea128c84710f2 0x9440e5829384f6 0x22fc1f781270f56) (w 0x21e40e781950a52 0x203c20989ad108e 0x29620e88cd014a 0x5f2029c053032d))))) (q (q (q (q (w 0x22c40bb8171014a 0x23cc05987cf10f2 0x29451587ce814b 0xf52052c8f30166) (w 0xb7435a40b38056 0x120c1c48a6a824f 0x9461d8852e832f 0xb761d8802b0a5d)) (q (w 0x22c405281270c31 0x25e04b80fc814b 0x292075c43901d5 0x9fc081412784e2) (w 0x5dc4d3427f81fe 0x294412826910f2 0x1f3a052c1270f9e 0xfe420788bf017e))) (q (q (w 0xcce1da83ce824f 0x35c1e7802715bd 0x53423582e509c6 0xcd419f847a8693) (w 0xdc62428b4286ab 0x10cc1bb83571311 0x135c17783d087b3 0x178c1d5874b120a)) (q (w 0xe4426685d30a8e 0x290c0f8874a8857 0xce4237806a83e3 0x21a4051834e80d7) (w 0x10e60728230885b 0x1c0c235c58f0f29 0xdfc1ba835508f7 0x10f428480070632)))) (q (q (q (w 0xa14435886907f2 0x148443688770a8e 0xbc2241c52510e6 0x11ea178c3f9090a) (w 0x141c130865d0706 0xde223dc28510d6 0x141c23d826107b2 0xa1419a83550b0a)) (q (w 0x2a142354379887a 0x19741e28117021e 0xa14435850704c2 0x15bc0f88596821f) (w 0x11d41af8357021e 0xbc443c83791312 0x21dc2f185470906 0x174c1d980a707f2))) (q (q (w 0x9441e888690b9e 0x10840be886f10c6 0x21b42848ae70036 0x149443983910a42) (w 0x10f4142886b0862 0x1d2c2e18b60821f 0x151c2f185971256 0x9842158506822f)) (q (w 0x239421b84330cba 0x178c17888790796 0x218c4378ae70036 0x21dc08b856f1092) (w 0xbbc210817d014e 0x21ac1c8843d021e 0x21b42928873050a 0x45e21885090a42))))))))) (q (q (q (q (q (q (q (q (w 0x9c08b849f06a9 0x151c10e879515ce 0x29c43b884907f2 0xbbc210817d10d2) (w 0x21cc142886b021e 0x10c4290886d0a4a 0xdfc3818354822f 0x1e5408b831916b2)) (q (w 0xfe443b8547043a 0xa144358869014e 0x1c210817d1092 0x1494439852110da) (w 0x43c18082ef0862 0xf22087c0bf15ce 0x242c0a58a570512 0x113c38487d9120a))) (q (q (w 0x12142f982f107be 0xfe400d886f10c6 0xeaa08bc5470bc6 0x1fe45d281f1947e) (w 0x1aba128c65d0942 0xca436c86e10b7a 0x9441308507061e 0x1e5408b88790b0a)) (q (w 0xfe42f18547043a 0xbbc18088771312 0xe9c2e983b310d2 0x2d3c1ea842d0b9e) (w 0x21cc1c8810f079e 0x1424290852510da 0x5f44248ae70862 0x43e210828510d6)))) (q (q (q (w 0x45e43b865f15f1 0xa2a10ecac310ed 0x21a443b821d0842 0x89c43b4117822e) (w 0x45c03e834e843b 0x208438a422790ee 0x183c4438807087a 0x4cc3ec42518cbe)) (q (w 0x21cc1c8850d04a2 0x1edc43685e9102e 0x87443386cd0346 0x45c43b834f1362) (w 0x20f4165822710d6 0x68c3db413390ee 0x21dc08b834f04da 0x2b0a099c1331092))) (q (q (w 0xd3c09989fd07ce 0x10c208bc877022e 0xf5c1a7828b0a42 0x14e4053413390ee) (w 0x21dc1eb834f0266 0x1edc05c87f8814f 0x250205cc13d025a 0x31c15a87f90916)) (q (w 0x14142ea856f0aba 0x21e40ca83e912a6 0x21a405c81170a52 0x17fc4398391014e) (w 0x1edc20789810a52 0x29c4348877030e 0x2fc3db40b99432 0x29c43480b9022f))))) (q (q (q (q (w 0x21ac03e8876814f 0x139c1a7407d814e 0x29c435887700fa 0x29e2df83be80fb) (w 0x13ac276835b0849 0x29c03d40b982f6 0x2e6c4a4892105de 0x21b42a2871d0e36)) (q (w 0x17941cb890f0952 0xe4403e86050892 0x114c03d886c814f 0x1c7438d890b1242) (w 0x17cc03e86050d96 0x11c28683308267 0x1ec08f886d05f2 0xf8c490836f1396))) (q (q (w 0x21bc431871b0e3e 0x11342f983910c0a 0x1ee03e81330882 0x1fcc07281a1154d) (w 0x178c1c8851b0892 0x16fc16f411f8a8e 0x219c4d880a68267 0x6862e4873e814f)) (q (w 0x249a0d1c4f511f9 0x10c340421d857a 0x844334043808e 0x11e20c841f10d2) (w 0x21d2113c17d1091 0x209443a425184e2 0x36635b80d88597 0x2dac0fc84cf0d65)))) (q (q (q (w 0x2d3a16fc6050c96 0x2fc3db8251087a 0xca6330849285e3 0xcc6482890b0791) (w 0x1aa1a7c20d0b15 0x1a0a035c14d0012 0x12c449083e30be6 0x2c438c435b890a)) (q (w 0x784102435f8176 0x6ac450420584f6 0x8140ff823a84f7 0x4dc44e436f839e) (w 0xcd41ba845c86f3 0x24641128191006a 0x14c450f8b510baa 0xf1602e849a806b))) (q (q (w 0x94a1e4c5e308e5 0x5fe0bf84eb03da 0x26c2ec828112ed 0x74204dc23909a2) (w 0x8e4268819b02fe 0x7420f6c09b002a 0x7b4280817f1366 0x8e426880150136)) (q (w 0x8240ce833c8137 0x134455c832b0a06 0x1d720f6c09b0472 0x1d64394872b05aa) (w 0xee44b142818e32 0x157c19f825903a2 0x1c0c184eb0632 0x2c008828085ab)))))) (q (q (q (q (q (w 0xcac37582808023 0x4411c84d11572 0x6743ee40118136 0x13a21e5c4d10503) (w 0x7b41e5855b05ce 0x8e426881631572 0x4600881ed8136 0x2ae437b826f12f5)) (q (w 0xc3c2818601033a 0x26c11c84d10022 0x15ac15181d08023 0x13ac181817f04b2) (w 0xba40c182d509da 0x13fc0df8161033a 0x26c11c84d10a02 0x274468895c82c3))) (q (q (w 0x241c3078587116e 0x8e4268881903da 0x60c184409d82c2 0xce42b5887109d6) (w 0x134450685d90772 0x15e404e809b0472 0x13440bf409d82c2 0x1a9c008417f8472)) (q (w 0x82427485a10bf6 0xb1c174833d05ce 0x58404d84d10796 0x8e455c817f013a) (w 0x162440885028023 0x58426880110336 0x15ec408401188da 0x13b44f182e6813b)))) (q (q (q (w 0x14741ff807e82c3 0x16842fd872912f6 0xeec0528b230ab6 0x1d6430086f70af2) (w 0x6740b0818305d6 0x8e404d809d0a06 0x13a4008846d09a2 0x140c0ce81611646)) (q (w 0x11b404d84d1013a 0x60c0b0409d8022 0x140427f819d05d2 0x44236809b09a2) (w 0x7600e8742833b 0xa040dfc1610306 0x44236809b09a2 0x9ca008c19d013a))) (q (q (w 0x13fc3ad85a10bf6 0x1bdc174824309d2 0x6fc0bc81831646 0x1344008809b02c2) (w 0xc5c375409d82c6 0xa8c2bd856a82c3 0xc0c12c84eb001a 0x67626882e71646)) (q (w 0x67427681830991 0x66c0bf81d10d1e 0x8e428184ff01d2 0x134400881610136) (w 0x434318856a81d3 0xedc0e885d90336 0xc0c12c800d0d1e 0xba40c184ed09d6))))) (q (q (q (q (w 0x58404d823902fe 0x44074831509a2 0x57c0b28ab48137 0x58404e809b0016) (w 0xcaa005c4d10022 0x148c41240118162 0x104445d409b8016 0x20943e5409d8802)) (q (w 0x43609287d081d3 0x148c28f826f10b5 0x14840ec415f8016 0x26c42e832d0016) (w 0x2e00585230a42 0x26e3de804f0f7d 0x5863cf81291005 0x28c20b2c73d04f9))) (q (q (w 0x11c43a417f916e 0x21d40108868808f 0x13c45d418390ce 0xf400e419d915a) (w 0x2eec0fc8b6a837f 0x7b629182aa83b3 0x50a04ac3ff0129 0x19845984143817e)) (q (w 0x82629883c483f3 0xf0a023c285008d 0x100c08442598cc2 0x9ce28583508213) (w 0xd8211bc5dd046d 0xc440cb427d8a6e 0xa0617a82d6832f 0x223208fc403023d)))) (q (q (q (w 0x17cc55d428585c2 0x42e2f4810a8547 0xb7a155c5f30635 0x2c6414342d58a76) (w 0x21c1008078850f 0x2ec37c4201811e 0x6540588ae303ba 0xb5e28885090c02)) (q (w 0x145c288815f0f85 0x1be20afc271085e 0x10d40588177007a 0x1204288850915c6) (w 0xdf4134815f05ae 0x1a9c01083d704e2 0xb5e45b897282bf 0x6fa0c8c1910699))) (q (q (w 0x180414c800f000e 0x145c476400f89a2 0xa66006801c837f 0xab2071c0e701c6) (w 0x39e2688a4702f2 0x2292156c1c31579 0xb8645a82df809e 0x2d8a181c60508a5)) (q (w 0x201c4e243098742 0x9de13b827c862b 0x8ce0e281cb0465 0x9f61d483f306a5) (w 0x5f218bc50d0001 0x1b4442f431b883a 0xc6e18d885e86a3 0x4286862911ad))))))) (q (q (q (q (q (q (w 0x238c200831b115e 0xd44252824b10be 0x85c3e6431b917a 0x283a10bc85f0636) (w 0x105c0be431b82a2 0x85e028885f042e 0x24b20a3c14701ad 0x65417e4351857a)) (q (w 0x85c0af88f085fb 0xede13888f086c3 0x6fe47881bf0041 0x21dc0ee832b0321) (w 0x1c6c23282690fde 0x210c04f81950162 0x1f34010850907e2 0xd8446588f1076e))) (q (q (w 0x6fc47888f5104a 0x14244218434837f 0xee605887c683bb 0x210c0c781dd02e6) (w 0x1f3447880210a12 0x23c441281bf076e 0x77613687cc837f 0x235c00586b510ed)) (q (w 0x8821dbc85f0a2a 0x2ecc0df43c38722 0xf2e29281be878b 0x3fc388812d01b1) (w 0x34c01488ff101a 0x27bc05b80b10f8e 0xfc421e844b0fde 0x203206cc3611196)))) (q (q (q (w 0xd4406c80b70246 0xf5c1e585ff084e 0x1f41f883a90776 0xf1452784850be6) (w 0xd8446581bf0b1a 0x25821e2c85f04ca 0xae42bb43cb84da 0x141a987450126)) (q (w 0x12435b89490dda 0x10fc2238407008a 0x2ac0cb87270e3a 0x4b45d283c3139a) (w 0xea444c88e3090e 0x217c10d83b707e2 0x6fc03e800b11ae 0x23b41b088cb0722))) (q (q (w 0x2c54683cb078a 0x217c0df8a7f00fa 0xf0c1a880d8800b 0xf5c00588d7084e) (w 0x23b41f883a90776 0x17f446584850be6 0x14321867500fa 0x29fc0df8361078a)) (q (w 0x238c1f88070800b 0x1161b088cb000a 0xf5c286800f11ad 0x114002858d0a12) (w 0x12605887cc801f 0x23c1c3836d12c9 0xfc444c801b0052 0xd844658a4f090a))))) (q (q (q (q (w 0x1f3402e822f0372 0x6fc00288ed0a62 0x23c0c98728811f 0x1f3400282090092) (w 0x1260df800f11da 0x23e40681c10229 0xfc45278049016e 0x6fc3e683611196)) (q (w 0xe40024049801e 0xc7c2554039837e 0x25241f1871d14c2 0x24e24283f10df6) (w 0xc74192894f14c1 0xfc41d48093077e 0x12401c4093890a 0x1f4c0df4039801e))) (q (q (w 0x23a007c00f11da 0x112c3f7814b0282 0xd8446583f10126 0x3c47a80450bda) (w 0x1ca2007c7cd0072 0x2bc26880b9016a 0x4b4286880d11ae 0xfc447188ed00e2)) (q (w 0xd8446580050f9a 0x8240ca80048073 0x143e6813f0f52 0xe41b088cb037e) (w 0x1424022400f801e 0x39a007c267001e 0x143446b84d10172 0xbc1dd88ed0a12)))) (q (q (q (w 0x14007807d11c6 0x3542134039837e 0x14241dd83d70bfe 0x3c00288e3005e) (w 0xee2022c361037e 0x17a40494049913e 0x206c225813711ae 0x1142d5834d0fde)) (q (w 0xbc01c883311ea 0x6fc002800f00fa 0x1647183611196 0x3e53485d714bd) (w 0x1a9a01cc0491049 0x22f2022c8cb0092 0x3c1dc4071817e 0x2094478408f81ae))) (q (q (w 0xd5c0448233142a 0xab4159838d00f2 0x2cc07c835502aa 0x95c35e8b23040e) (w 0x2c405d8bcf04aa 0x129402483b90472 0x2dc04780d1008a 0x108401c88f0808b)) (q (w 0x140384039808a 0x28a201cc039115e 0xe4c17a804d0a2a 0x1161f7813f116a) (w 0x219a024c48503b1 0x21ac03e811f021e 0x1360cf80a10d4e 0x134038c26f10e9)))))) (q (q (q (q (q (w 0x11241788866809b 0x23e18083d480f3 0x21b2049c41d0445 0xbc057c6290a1a) (w 0x24c43380511092 0x21ca049c3d710de 0x24e35380930376 0x21a405ac2b70d4d)) (q (w 0x101443440b98126 0x13411340d98126 0x21cc20b80d910da 0x24e04988690172) (w 0x2e6096848b0331 0x24c435807900f9 0x281c084871c80f3 0x39e15e80b881b3))) (q (q (w 0x2124026852110d9 0x17fc292887302fa 0x4dc14e828c81f3 0x43e50a877a8213) (w 0x47e243893d02d9 0x7ac2b78a7d175d 0x1084433844907de 0x21cc1c8807d01f2)) (q (w 0x146c436809310d6 0x1f4c439804d0436 0x17cc0738a1c8283 0x1f422483ef0c0a) (w 0x1084433809310d6 0x55607c841b10d2 0xbc33280af10e5 0x21e40a088490da2)))) (q (q (q (w 0x1084434886702aa 0xbe07c886f0836 0x3e41f7807b13e1 0x24c4358485027a) (w 0x9b40ed884880f7 0x1b1c0b240af8f6e 0x16fc15d86a3077e 0x2d442b78b6b0c9a)) (q (w 0xa6c29289491242 0x21cc38e871b051e 0x29c16785eb13c2 0x4f407c83ef10de) (w 0x219c2f2809310d6 0x21b2053c07d0c0a 0x1a8c1df8621048e 0x1e41f789491216))) (q (q (w 0x3e420988670bca 0x31c3fc414180fa 0x104c03c80a70916 0x24c43587b701f2) (w 0x1802053c0af10f2 0x36443680a107d2 0x219c053803f10e6 0x1f4057841300f2)) (q (w 0x21ac3db813d01f2 0x364433403f8126 0x3e403e841300f2 0x29e049886b027a) (w 0x1c8c01e80990ed5 0x157432882cd130a 0x109c03d88790da2 0x212429480a710d2))))) (q (q (q (q (w 0x3e4049886b009a 0x134443685d50f6e 0x2bd2026c02f007e 0xf7417c81b3063e) (w 0x1e544e48285045e 0x1cb41c987830dde 0x9745dd80851226 0x18142f98485013e)) (q (w 0x157443c82b5032e 0x21bc36881950cca 0xfbc049886b10c6 0x149403e85e301f2) (w 0x1edc09e80a110d2 0x21cc436809310d6 0x1c742df814080f7 0x4f41f782cf0332))) (q (q (w 0x219c03c809310d6 0x1f430280f90826 0x31c15a87f90916 0x1f4c43c80a10aba) (w 0x1344026887300f6 0x21ac01f85d5099a 0xbe01787b70126 0xbc038403f84a2)) (q (w 0x36c15a8bba809b 0xf8c4908771090a 0x17bc2ed85f70ebe 0x21240ca803f0f6e) (w 0x21d42068879009a 0x2fc1094071805e 0xbc43a807110ee 0x45a038c03f0f6e)))) (q (q (q (w 0x74c0374079807e 0x68c35b89051216 0x1f6452187870f02 0x4740a68479057a) (w 0xc6c06b84950f2a 0x16c0f687f910da 0x21dc57380b70036 0x1e443482130306)) (q (w 0x21bc038886b008e 0x21d443c85ef10c6 0x1edc0268849005e 0x5ec571401b807e) (w 0x10d4017887515ce 0xfc3db801b0a12 0x6e0268849102e 0x11e29181750869))) (q (q (w 0x79402f80270301 0x11c0d980dd0452 0x148c01e818f02ea 0x10ba013c1950c02) (w 0x11e017887500b6 0x17c41ff875510ed 0x1edc05f88690426 0x83c1148795007e)) (q (w 0x65447081b110e6 0x6c0138ae110da 0x9e0178875102e 0x9c0238ae71029) (w 0x1eda013c02f10ea 0x9c0b98ae7007e 0x161c1f5865c804f 0x175411f81d10e4a)))))))) (q (q (q (q (q (q (w 0x9c45b855d0ba2 0x6e0ca801b102e 0x6e00d802f0595 0x9e0e88a0d1405) (w 0x2e22017c60f0cf1 0xffc493403f827e 0x1882023c2bd092a 0x13622684a90696)) (q (w 0xb7a037c441126d 0x99c00d407180ea 0x17c41ff85f680f3 0x1f6233808e80f7) (w 0x3e06a80d1001d 0x23e45e8005115d 0x22aa049c6051369 0x27e4768075009e))) (q (q (w 0x29e06480c30039 0x2be45f815f1161 0x3463f0815f0fbd 0x36659b815f0619) (w 0xf3c19980b305d5 0x3761da80ca81b7 0x22ca07cc0390f99 0x1c445a4117888a)) (q (w 0x50635a801a80e3 0x106c04741558016 0x1ef20b2c5ff0862 0x5943e641758232) (w 0x5ee1f481da82cb 0x5f626885c70c02 0x232a0c0c40f1371 0x5f40aa4183842e)))) (q (q (q (w 0x17540bd895282ab 0x654328817b84c6 0x5f629485fb0bfe 0x14a42ff819502f5) (w 0x63e31b801a82f7 0x1ebc286848b01c1 0x99c3e187c90f9e 0x93c00d820f031e)) (q (w 0xfb406380a7113e 0x15bc15a81951506 0x254c2e9834f0702 0x5f40bd820d1412) (w 0x75a070c52902aa 0x19d400d818f8516 0x6660b1867504be 0x22d446c86ab1009))) (q (q (w 0x58c102823a8347 0x1f220dcc17b041a 0x2c3413380010a1a 0x266c13e898b0ef2) (w 0xcc04182c7012e 0x102c35f81890732 0x58c10283ef0e46 0x179c2ff84c102f6)) (q (w 0x19b410b801b052e 0x1eb2000c5290bf6 0x266c13387cf1386 0xea400081130202) (w 0x5ec0b1820507de 0xa5c2ff84b70982 0x17ec33682170036 0x17fc20e81ab0a52))))) (q (q (q (q (w 0xd1400d81d70a52 0x6640dc80018036 0x5f40bd820d0bf6 0x20e070852902aa) (w 0x1afc0e882930311 0x6dc01982c70182 0x58c041824f0366 0x5f40bd820d032a)) (q (w 0x2a12041c52902aa 0x6dc163840b0052 0x2dc06980d50176 0xe1404184350162) (w 0x5f4106834f16ea 0x14a42ff819502c6 0x21c205408382f6 0x35419581b70052))) (q (q (w 0x10d405880b701a6 0x19d2070c19502c6 0x14a42fd8001031e 0x58c10289770036) (w 0xdd41bf80e102f6 0x5ec01e83e90632 0x2282000c5290bfe 0x22d445c88bf159e)) (q (w 0x203c56787fe8203 0x23ba089c809100a 0xea456388e7062e 0x6aa0bec1010356) (w 0x44c080817d0346 0x3ec33a82171326 0xfbc011808b045a 0x8b433a40238512)))) (q (q (q (w 0x95401184c102a6 0x59c06086bf0312 0x93c0d9835905d2 0x6540b180e10002) (w 0xcd42e9817b0bf6 0xfa418c837f06ea 0x601e85290bfe 0x8e0f081e70365)) (q (w 0xe640d9822900bd 0x55a070c1950a52 0x47c40440fb8a1a 0x47c40241019172) (w 0x18dc08080fb116a 0x24040db811d0082 0x10f41aa80e103be 0xc2c058842707a6))) (q (q (w 0xfbc0ca816305d2 0xcd418785290bfe 0x5cc21a40418632 0x10400d40e18e46) (w 0xb345c080e10d7a 0x15a44c68aa9058a 0x174c18c833f0002 0xfac01e83e90b9a)) (q (w 0x20c4c28501122a 0x5540ca85ff02f6 0x10e2000c52902c6 0x1124020c5470a1a) (w 0x386132801a8107 0x6a07dc0010d4d 0x2b1c4024101871e 0xa24567411f816e)))))) (q (q (q (q (w 0x8e44f7825502ce 0x58c56a829e82af 0x28c087417d8472 0x1f2405f88b90232) (w 0x1c2422482808313 0x17cc0278ad901f2 0x28dc46988ef0312 0xfe44f7816710b6)) (q (w 0x231c05f88b9090e 0x6263e480b71012 0x113c1bc85bb0dc9 0x2a6409688590fd6) (w 0x251c01c88b70bc6 0x20241fc84870312 0x1af405f80b71172 0x234c0b187c912ee))) (q (q (w 0x216a0c4c239118e 0x3ec0a0818904da 0x25d20c4c1550002 0xf5c2fa84150762) (w 0x666000803a831f 0x6820d1c4030441 0x26e4085808305ea 0x178c2a383bb0892)) (q (w 0x27bc07040838f86 0x143c041817505ba 0x4043e740838f86 0x63c56189ef0f5a) (w 0xf5c2fa841505ba 0x42e00086b48203 0x68c2df85c501cd 0x9243e7844b0916)))) (q (q (w 0x26e4085801b128e 0x1f341c8810102ea 0x2fc05387c30106 0x6640c4816302aa) (w 0x20c05f8a008107 0x5d2041c19904da 0x12c2080c04f0146 0xfe42a3848503e2)) (q (w 0x1f0c07c87cf0722 0x63e0518a3704da 0x1c065817d0469 0x43c0c785a90012) (w 0xbec03b0146 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16712073385),(1,572025878662783007),(2,138546787311701),(5,1876149),(6,119860593524869),(7,959366236701008005),(8,109412279853188),(9,119860593524871),(11,9335137992516583030937),(12,702641815212294172),(13,1474612),(14,131951194325124),(15,881448370657337264748827418629),(16,66527433515093),(17,1044939029009997990),(19,9408857406568056324258),(22,7231862353554427674757),(23,9482775009797043257568),(24,314474553264177512983009214495),(26,2810232856300132921614409684774733823568224353),(28,138550613057660),(29,1376296),(31,1585320401457315857),(32,37783101282031965873807442),(33,1787965337627672585),(34,4624926720290741143810690435588113),(35,4686036011203080937503),(36,115457101809206639528173615),(37,1116971880478351369),(38,7708187196958725059795520710180941),(39,16979255381),(40,1843241),(41,1044931881915785351),(49,139104932995301),(52,8412471989218493407262),(53,8301958157964865118341),(55,20771459338869648335870904060812476462),(56,1139536064412590180),(57,47522051017484428944849675546907615249),(58,139102516093015),(60,1474585),(61,1693419988130267223),(62,1013428677710028933),(63,35394955179117357827672437754220576856),(65,136905305546849),(66,37783285731457754704044064),(71,138552828133500),(72,520009945263176621171236130499688862679072),(73,314474553264303625318252920892),(74,136354474958935),(75,846764701413171340),(76,616559731685999310212082442292),(77,1139528367697231896),(78,136353803870233),(79,1080932088410931287),(80,12080971928),(81,1139536064345866327),(82,139649050722388),(83,16107888772),(85,2292184663456931943283924251574304),(86,77380587498728999716487330),(87,9371959417022582866041),(89,990910679572848773),(90,136905372737751),(92,314473646569853337156956176415),(94,1603343596529541197),(104,8301998720048258031644),(108,68010121097625910757654649),(109,8117540287060777386118),(110,7896165846277399183494),(111,2150128559605231334346751075393563),(112,1474601),(113,72543150154257864512987270),(114,37178453918299661143834709),(115,38387896309796549945917471),(116,136350717378584),(117,995397782834733202),(119,136353871233048),(120,860287046576881820),(121,86441664509200697687007261),(123,3969690555134157295794631275832247299990831150),(124,138550612819992),(125,16712073441),(128,9335174022959848939544),(130,9335074942122001604804),(131,1376281),(132,4612194980717128253469),(133,16712073269),(134,711654505246326809),(135,9372081033454781374617),(136,68007944125088694094856325),(137,5152326319462975119373133842513950),(138,4685909892270431797279),(139,1139533865389334624),(140,136903425990740),(141,1135012121605980316),(143,564546904012769664577068261458),(145,35666890761361410375696415),(147,139646433239129),(149,1153061707239112827),(153,13023937299926112469077),(157,1585320401456799761),(160,1474728),(161,10268737622),(162,548888),(163,1013428674085724296),(164,76170738896019683243917379),(167,1144050655062589503),(170,2040037),(171,6678293380562594603093),(172,131957302001805),(173,8892375574860163776647),(174,309521886043736398337828888605),(175,123703179010133),(176,1008893187614048289),(177,163),(178,1135044010865295384),(180,13134536697924198768681),(181,6678482549341814923397),(182,12986944727638820446239),(183,105014904504479),(186,136903425425432),(189,16711663785),(190,2832533601332307211283577500034180849139982423),(191,1148520720860758178),(192,116558433886297),(193,138555176222816),(194,1026915284316102788),(195,136903627448473),(196,16712073328),(200,1085476373995528349),(203,436897548205678624),(206,1139547059529613432),(209,30528956037008634526974032),(210,14362288214),(212,5030510527697029477226265910714449),(213,1121521665768611924),(215,1153061709319733421),(222,9150346253019401756792),(227,139648245415966),(228,15237582613719718486078),(230,77380144848943668400619695),(231,12752167081),(232,102266259734690),(234,14020088513049668231213),(236,115457101809206639326847023),(237,136904366014633),(238,138548666662953),(247,9445872500154570547388),(249,10551960975468025610271),(250,12986944727638753320991),(251,13577312604388730724423),(252,1148557009375166637),(253,13577312604388730871825),(256,515045321926098099812703469702),(257,9335169515514951745656),(258,105016045478050),(259,125355601207437),(264,2292174755704676234238832587186217),(268,139654620700759),(270,38388007003775639510253599),(280,309521886043794948981678317650),(282,85772108308513),(283,13872496543862459400233),(289,118211795779737),(293,9482761497890326970464),(294,9187564009137426800776),(300,9408979020802640289954),(313,13872496543863264813144),(315,33854018477709390057422892),(316,9371513496330056687701),(317,1121521665903853652),(319,76170444013856571874582668),(321,117659019706454),(322,119998505701174801905410052),(323,34897321296803696484846055595743661010020081106975),(328,12618104421207048380447),(332,8855419053362740609158),(336,136349710483486),(337,4686022482261116076063),(338,9372085499112666628183),(341,15237758272247530455127),(344,8892344071105933795465),(351,14093884494344268242975),(352,11806425148020893155345),(355,8560050447608498405508),(359,106390084249006641368006681),(360,12544348973408136634435),(361,9445872500154369015961),(362,63473212974270073294717581424648011837),(363,9445881516150320627874),(364,1117024664285020265),(368,1139536064413335652),(369,111225787599531549271654441),(370,1013427027301343385),(371,887298196832829572),(373,950348591616016516),(374,124804368744580),(377,8560149530649665200264),(379,125358352932996),(382,1085495068713492649),(383,684627416702812201),(385,14020097521898996146268),(386,14161526950),(387,125358554316997),(388,72846082454832482526281868),(389,125358017388676),(393,8412724196295184293984),(394,76473782525628771802038429),(397,1013428674756812945),(401,136905372737689),(404,9408979020803647176866),(406,136349643374633),(407,12618104422856315822099),(408,126035128867289459990233148),(411,923326993851793540),(413,554644894855761138465320394834),(414,932334193106534532),(416,86871082541081),(417,986377388634980484),(419,626470203840253977192719188125),(420,8302007727797671534745),(423,1144046262788145343),(426,1135030266232430748),(429,1022644862607760086704482541600),(431,116558501281876),(434,14093884491595489198127),(435,933445177517486532621052477519),(436,15200626076827186298912),(437,124830482967032152816549975),(439,99517681967266),(440,2576175539736011340464121482543136),(441,9335034403677772824780),(444,37783433390982036238041117),(445,534854476883373740126638669841),(446,1335320),(453,1711436585126035516),(459,4612194980717128302677),(460,136900540399752),(462,8744783632613942902916),(469,13577312604388730732585),(471,596757223680508376757923209349),(478,9372026980913537990822),(480,1013431426018943123),(483,139102516584605),(484,14020088505353087230043),(486,9335065929974743187652),(493,136903425425449),(494,1540282755513507910),(497,3383639),(498,1008892084880678937),(501,1827015),(516,117661972242521),(522,977398225181523992),(536,136904768659609),(541,107599010140684363212816420),(545,77380661434362018496241826),(552,136354475016245),(556,2150173130585465956269840052797468),(557,594274089346039146732810502280),(559,8117540287060575985796),(561,107602515472418330764795940),(566,15571009699),(572,1720444885033213983),(580,1335417),(582,1116982327584538756),(583,65894242622850078675615876),(584,136350113235064),(585,9445881522747390787746),(587,77380587593326032837787810),(590,9408956494009484279928),(593,1540353674013499462),(599,309519165702428384635591819296),(602,3547457),(605,547233272554991255436640575520),(610,1116972980930379801),(613,684627416702812213),(618,36574286156395327020261458),(622,136349643374645),(624,9445881505702007373986),(625,118757994471559),(627,139104932864213),(632,103915929854108),(633,9150666055327692898502),(636,136350113136693),(637,945824577910340334819348168748),(638,9408699764637844127901),(652,1117018059497611305),(666,117112082825305),(670,139648178307113),(671,14020088513050675290157),(672,13577312604388730732561),(673,11275280409),(676,72846340758794059572854917),(677,123155570753566),(679,1148549310981922950),(686,12752142505),(698,106390084249006641569767455),(714,12618144951954360123423),(719,3579060210201847570461),(724,125356473647236),(729,54708505568580830419976277),(741,140204713058494),(790,2535595865248236584062326535585824),(795,123155503644725),(807,1139540462862303419),(830,138549740404761),(837,116558500888606),(838,1121513419298078873),(840,3547417),(849,12544240884268300673106),(851,1843368),(853,4686035993059998212127),(854,16712081633),(858,1376309),(859,3547423),(862,12148162733),(871,1368104),(877,11806488197315359408159),(881,86871083065377),(887,14610298737421724516418),(892,1026900988382969956),(894,127558718374054),(895,684627416702812281),(903,292183169117072673797705031709),(905,20771581045703950444968155034079952928),(908,954843394345042004),(913,117658348617861),(914,77077359820568918949675170),(916,1134987379439861884),(920,3449189),(935,3481969),(940,963850593599782998),(941,684627416702812184),(942,1008886589873487968),(958,1139534415280120018),(968,1117012568181407864),(971,86871619936289),(972,108312768225412),(984,1657393389933207569),(988,140204578349212),(989,136349710581880),(1001,17114800369),(1012,123151745007640),(1021,15369412777),(1022,711649014467035166),(1038,8265145769249180598430),(1044,125358822826131),(1046,14093884498193632993367),(1054,139104932995241),(1062,77380587588826834210062549),(1068,851279847053607069),(1091,77380587633858430155210914),(1099,14020097521899197399100),(1103,12148088965),(1115,140200551743650),(1122,434217),(1128,1139514621721690274),(1134,9445881522745175875746),(1147,626473226892672726680956543029),(1148,99517413433477),(1151,12618104422856315822165),(1154,3416421),(1157,3416445),(1161,309521885785522518650746675232),(1162,130857454428326),(1164,815249400767201437),(1165,66498963579883554308505740),(1166,9445872506202152960213),(1168,3383679),(1169,3137917),(1170,38388006981251043833643039),(1171,38388007003775639510253630),(1178,11946737727),(1186,140204444623064),(1187,1148557009911980194),(1188,3416405),(1194,3514721),(1195,240188780625111996147993804832),(1196,3449173),(1204,12617949331),(1211,1540277),(1213,1116972980930379896),(1216,16980582641),(1217,8855464059666629992472),(1219,16980025501),(1221,3514709),(1227,85772174868508),(1228,1148557008301629628),(1232,16712081624),(1236,9445881516150522241214),(1238,1144031963700273247),(1241,16040476847),(1249,314474552157359355011298205716),(1252,3449175),(1255,63145550647122476797166260155119534116),(1257,1896067126075777094),(1266,2535603292888472287334577115463712),(1268,83571272818712),(1269,9187523506980572004504),(1271,1482916),(1274,12148162621),(1279,1026937271394050132),(1280,118207700779032),(1286,1148555905367113890),(1288,123155973701728),(1290,136905372639385),(1295,136904768676053),(1314,12147204133),(1327,7969808689242353901701),(1337,1031445275444158597),(1341,1026920232789540996),(1345,136904768675993),(1348,2576106208444387255836348590063647),(1356,12752142511),(1359,14093884498192089202719),(1361,103366240837765),(1367,1720444884831887391),(1378,120960977641668),(1379,4686035993059998187551),(1380,38388006850629059836379167),(1381,17114218671),(1385,1482789),(1386,11946811551),(1399,68916889132202542184530077),(1400,126035128867289459990429732),(1404,140754200223957),(1412,14130629332913497563162),(1415,14020097521898996146236),(1420,13134604256868827963428),(1425,108312969494662),(1428,1148550411701502118),(1437,1026939476592181380),(1440,1121528812796240038),(1448,1121527164670066785),(1451,111225787599528250737033264),(1453,1657386792662138897),(1468,130307430326404),(1470,7674638256168252850309),(1473,140754200223897),(1478,140204444491992),(1487,1724943534777884757),(1488,292183169190877665041144496160),(1489,972865490711093381),(1490,12986944725439730024479),(1497,17181909233),(1499,52896666541324006669254792),(1501,14093884498192559169598),(1503,13872496543863466139736),(1510,140754200207513),(1511,15369412741),(1513,1148557009039925461)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2749243 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2f34087863501b5 0x105405d89ef04aa 0x8e42fa826d0f7e 0x5f601d816302fa) (w 0x20044d6812d1511 0xa2405b83910806 0x9b410d87bf04aa 0x63e11c88a1117e)) (q (w 0x44c492804111b1 0xa244f78167016e 0x144bb85e50892 0x46408083f30752) (w 0xec0be818f019a 0x12141cb80048203 0x1f0c3e781750136 0x5f40c7810104da))) (q (q (w 0xb8a04dc01b0076 0x11fc32e856f0422 0xf8447f81f708fa 0x136413a85bd1632) (w 0x3c43dc816703a2 0xefc17d89ef0d7a 0x2564398874f05a2 0x1dbc3ba877707c6)) (q (w 0x25dc14488590716 0xea411c850f0a8e 0x40622485e507e2 0xe4438785bb13c9) (w 0x1f0a089c0b7100a 0x4dc089817d84da 0xea412a88590fca 0x40422485e507e2)))) (q (q (q (w 0x95414482391596 0x406002823902c6 0x9b43d683f90211 0x13dc32e411382fa) (w 0x2cc1318355103a 0x108421880f10f72 0x44c4f785a9016e 0x8e456583db1232)) (q (w 0xec0b189470202 0x3c413680f881e3 0x3c60b189470076 0xeac2278af10e95) (w 0x59c42c83910fc2 0x143c2a389ef04aa 0x2b2c07888b5117a 0x8e401d809b128e))) (q (q (w 0x554041810b0036 0x62407d800102c6 0x241448589ce8107 0x197204dc5470bc6) (w 0x15bc19383210946 0x1d2c0d382e30756 0x62c04d86bb0e12 0x28344f7826302ce)) (q (w 0x25dc35e8289116e 0x23042a3850f02c6 0x214c10d82391596 0x9b442940f19166) (w 0x43c0ab81188203 0x187446081010f82 0x228a078c0f1119a 0x3c4465804f0146))))) (q (q (q (q (w 0x2fc3e040f19166 0x38442980f104da 0x554000818910a6 0x3f2000c08301f6) (w 0x61c31b408381d6 0x2dc1d4833a81c3 0xfbc31b84310232 0x149407088b30bfe)) (q (w 0x1f4c466883d0306 0x38600088c510a6 0x125418789d30f05 0x46c459819108f2) (w 0x6dc01982ed0186 0x284440182fd06de 0x20ac0ca81cf113e 0x26042c6824b0472))) (q (q (w 0x1f4c46685ff07de 0x29ea075c5250bf6 0x6c075823902aa 0x200a078c00101c2) (w 0x2dc22a88b3124a 0x1f0450a81190836 0x23342ff87e304da 0x17ec12585e30fa6)) (q (w 0x214c4c0858d0a4a 0x462075c28901d6 0x32c5638a150752 0x2b545a088031166) (w 0x25dc07588590336 0x20ac0788009000e 0x23042ff83ef0472 0x92c3e988cd02aa)))) (q (q (q (w 0x26042c685250bf6 0x38600080e10036 0x38607086ad0001 0x3ae3ba873102d1) (w 0x3c61d484850345 0xd6c256891300dd 0x12142f9882d0092 0x25543b789210c0a)) (q (w 0x15f401a40498ef2 0x1be5d98000806b 0x242075c0eb0c49 0x1c8a048c71d0f02) (w 0x8e448c8a7b15aa 0x129429289ea81f7 0x1892080c00101c2 0x2eec41681d904ee))) (q (q (w 0x1bec4c589210ef2 0xe2411886a30aa6 0x12142f980f10752 0x100c22486050bc6) (w 0x42928a8281e3 0x2e409985748217 0x2dc15a89ad1002 0x100c224860504c6)) (q (w 0x8e40ed81408173 0x81c100410f8baa 0x1e744f780d3016e 0x1ad400d80d5008a) (w 0x1bc0aa857b0b4a 0x65442880e10892 0x429285ff0216 0x26b41bc87e0808b)))))) (q (q (q (q (q (w 0x44e12a80b710b2 0x44c00d829701d5 0x14940228b51099a 0x58c2f284490cca) (w 0x384201800100de 0x21440cd82f50176 0x199405c810b032a 0x384302800100de)) (q (w 0x42c45a810b021e 0xeec080404582aa 0x172456984da8173 0x1dd44ac87310d46) (w 0x9b405089e90c4a 0x179407084490a2a 0x286302803b05ea 0x17fc06482ed05f9))) (q (q (w 0x30c0008525113e 0xc1338a0081d7 0x40607080eb0036 0x282087c17d10a9) (w 0x40408783bb0302 0x55407080450172 0x9b450f884e808b 0x28602280010a4a)) (q (w 0x14940508a1f02e9 0x28614180450002 0x26604c81910235 0xdbc0db8033058e) (w 0x3ac2ff882704f6 0x6c11c889f039e 0x19ac070852502aa 0x2e60ca800100de)))) (q (q (q (w 0x3140bd83af058d 0x149441388010182 0x1ffa080c1950002 0xc0808a1f018e) (w 0x38400085250172 0x285408c40b9808a 0x402280b90142 0x22f408581dc808b)) (q (w 0x286000806f0cd6 0x28442f80eb00f1 0x11445e810b0f9a 0x116000806f0cd6) (w 0x99c39480990035 0x934117805300b2 0x1c6c2ea813b0f52 0xdac2ff81db02f6))) (q (q (w 0x5941fc8485032a 0x149402283d7011e 0x384000806f0cd6 0x19ac29281650cfa) (w 0x1d6a029c00100de 0x30406282c30a92 0x5ec0d584310f5e 0xdac3b788970892)) (q (w 0xf5c2368155032a 0x179c00180010a4a 0x1141fc8053052e 0xe35a826701c2) (w 0x27bc48c81710069 0x12940aa842701f6 0x11b4037866b01c2 0x429285ff0472))))) (q (q (q (q (w 0xea4078811e806b 0x5540668a1502ea 0x14c07080450b1a 0x429285ff07de) (w 0xc7c00f80ce80b3 0x12c402185c905f2 0xcbc1ef83dd050a 0x1e1434889c912aa)) (q (w 0x1bbc27d87870f06 0x2444828197010a 0x178c48980490a7e 0x1eb43ed87e50fce) (w 0x8d430285f3090a 0xde42dc8ba0803f 0xd411a801f089e 0x6c2ff83ef00b2))) (q (q (w 0x17cc02986050006 0x55402283d7090a 0x407085250b1a 0x6c07588608007) (w 0x1994001826704da 0x200fc00100de 0x7d40e340359342 0xea435189490e3a)) (q (w 0x42c08c88bf04f2 0x23640708127142a 0x4332800302aa 0xc29e804380de) (w 0x116000806f0cca 0xcc0b7872300bd 0xe640bd822b045e 0x22c405284130366)))) (q (q (q (w 0x10c01a852502c6 0xc0228861032a 0x116000806f0cca 0x1141dd801f084d) (w 0xc01a80430f9e 0x384252806f0cca 0x3940ae40018002 0xe286854708aa)) (q (w 0x7e2a382f50661 0x123a01ac2550035 0x78c0364043801a 0xa62022c08d010e) (w 0x11bc1e084610026 0x3fc03283a48093 0x10ea029c00701c6 0xbd4482801f148a))) (q (q (w 0x4c02140598a1a 0x10e10f86da8027 0xea41f88449077d 0x2345be806080bf) (w 0x1be11e801a80c3 0x6a03cc41f00f9 0x5c400d407d854e 0x23e129801a810b)) (q (w 0x6a048c2570035 0x96c00d409991f2 0x2e60bb801a8143 0xaba063c2390035) (w 0x5e400d40e1848a 0x396154801a81c7 0x6a075c9870035 0x27bc00d40f190b2))))))) (q (q (q (q (q (q (w 0x3fe551801a81f7 0x6a080c6bd0035 0x234400d410b8236 0x44e46e801a821f) (w 0x6a08cca5f0035 0x246400d411b913e 0x49e577801a823f 0x6a03fc07f0035)) (q (w 0x16cc00d41338ff6 0x5565e7801a8283 0x6a0abc24509e1 0x13f400d415d92d2) (w 0x5a61e3801a82cb 0xa92056c0ad0035 0x73c00d4171848a 0x5de24b801a82eb))) (q (q (w 0x6a0b5c16b0035 0x91413f417993ea 0x5f60c8801a82f7 0x6a005c00b0035) (w 0x3e400d40398072 0x3e007801a81f3 0x196a00dc0590035 0x1ffa017c65d005e)) (q (w 0x5d202cc075009e 0xd2404a418182ca 0x107c1a4418787de 0x10cc1ab87908313) (w 0x63e05f875a8317 0xbcc163802301fd 0x5d406080c502de 0x17745df4023832a)))) (q (q (q (w 0x1602780048323 0x40a068c0d10fd9 0xe8403040838106 0x40e00088ba80c3) (w 0x8020cac3b51675 0x246c19f83390746 0x2400380b700ca 0x69408140078296)) (q (w 0xcd41cd80448297 0xed41d98012808b 0x13602682d48027 0x110a074c54301d1) (w 0x26a20cbc60f0ca6 0xaec1b241998cd2 0x68627382e08337 0x107c1e78017068d))) (q (q (w 0x1fb40d1c14d08e2 0x69e14487cb052a 0x1efc14a81a30fc1 0x19b404e81a707fe) (w 0x2761f7828903de 0x139c40581bd028d 0x124a0a3c77d076a 0x198c5e98565093a)) (q (w 0x2cc22f41a388d2 0x157405140b381f6 0x18c42ad85d7110e 0xb4c48e877d02ae) (w 0x2cc3378017029a 0x25420087cb08d2 0x20fc1eb819d07de 0x1e9c0908042802f))))) (q (q (q (q (w 0x2cc35a831b028e 0x1fb20abc83f08d2 0x25441f8157030e 0x55e1eb819d07de) (w 0x235416c836301ed 0x66c2db85c30c16 0xafc5398079001a 0x51c22f8495155e)) (q (w 0x1b5449089050d4e 0xbbc41f88950da6 0x1df41d9846907aa 0x5c47583d7033a) (w 0xfbc04a84010f96 0x29cc3dd400d8be6 0x10043e580b3013a 0xfbc04a8469107e))) (q (q (w 0x55a04ec3d7033a 0x1f2c00b88eb001a 0x2132006c09d0802 0x3447986630346) (w 0xfbc1eb819d107e 0x1eba006c017012a 0x142422480230246 0xfd401083a90f82)) (q (w 0x17c43d9800502be 0x8e0638034802f 0x46c3ad409d84d2 0x5c0d280c90186) (w 0x5e13485f501d2 0x3de06180c90eb5 0x9a408d8075034a 0x31c0b282628247)))) (q (q (q (w 0xf74187817c828f 0x1e0c06d89c907de 0x249423c8495087a 0x17743d981470f9e) (w 0x36e06380910f86 0x48c085c10b02e9 0x9a400b87bd018e 0x36a0abc5f501d2)) (q (w 0x1ebc0ab811f031a 0xa243d9875b0182 0x1efc04e81230f9a 0x9a4063811b01ee) (w 0x5c3de85f501d2 0x1f3c2848046813b 0x1ecc08f814702b6 0x1ebc0858193018e))) (q (q (w 0x1efc04e80c50066 0x46c09187cd01ee 0x17d407480170f7a 0x9a40058269018e) (w 0x11e0058982802f 0x840d2811b014d 0x11c2fa80e90f7a 0x1efa04ec269002e)) (q (w 0x26c3b080f700f6 0x48c0b385dd0f9a 0xd404887c30512 0x11c3e480c70266) (w 0x9a404e811b002e 0x11e2023c5f501d2 0x64203dcb0f1246 0x10f4492409d87fe)))))) (q (q (q (q (q (w 0x14042a78502814f 0x22ec35588ac81b7 0x3a61f78419083e 0x192a07bc3950a81) (w 0x69445d410b9612 0x38e071803a8247 0x1e9a037c06f0121 0x17c00241339746)) (q (w 0x15602a803a80bf 0x20a0a3c1b50075 0x71403e8067012e 0x1f440b587fc80cf) (w 0x1ffc0af880a80fb 0x4cc4bd40839002 0x1e64172835e812f 0x4ce05880bb0032))) (q (q (w 0x4cc5d1800f0f35 0x2e8c3ac415781ae 0x25c0ab815f0f3a 0x2c405d80bf171a) (w 0xb340ba86a682af 0x5d40b1816482b7 0x4843d741658d4e 0x4343d6416b8262)) (q (w 0x107c0ab410d82d6 0x474090812901a2 0x56c0b2810d0002 0x1ffc20f8ba282af) (w 0x1ff409a815f0f1a 0x4744cb880b1002 0x58c0ab416b821a 0x43405d80b102d6)))) (q (q (q (w 0x55e0ad800102ca 0x49c07f84b908b5 0x2b2c27080f10cd2 0x1940c0800b018e) (w 0x1d6c3c4806780ce 0x474092812906fa 0x43406480c30932 0x49e0ad8157017e)) (q (w 0x1fd43fe80670681 0x32408681270f5e 0x55c05f84990186 0x1f02033c11d02b6) (w 0x4363cb8803024a 0x31c0b18acb023d 0x4dc09687d0824f 0x1fa409087e282af))) (q (q (w 0x19c06680b702ae 0xf943e04157824e 0x19c0938157046a 0x1ffc0af880080cf) (w 0x3440908082824f 0x20e20f84230832 0x1ff409a80570f19 0x15c3c541578fa2)) (q (w 0x55c09081290032 0x47427180d70162 0x57c3cd40198106 0x62041c79d0f4e) (w 0xc8c3c84019816e 0x7419e834302be 0x5540a58133066e 0x2ec05f80cd06fa))))) (q (q (q (q (w 0x4a404b414b8162 0x7204bc11d1016 0x46606383230232 0x4ce0a1815f0265) (w 0x3c0418129024d 0x46404b813300ae 0x2fc05d80b101aa 0x3b4066837d023a)) (q (w 0x872007c0b70032 0x57c3ff89ff092a 0xe403380af034a 0x52c05f80b701d6) (w 0x35c20f83ef01da 0x20e00c811d001e 0x20c40580e911e5 0x2dc00780d70846))) (q (q (w 0x47400c80eb0072 0xea4451400f80ce 0x3ac0c18421158e 0x4b43f188c9119a) (w 0xfbc00780670242 0x64000880a8033 0x6605f8103016e 0x20e3ae812d0ff9)) (q (w 0xe204bc6e302c1 0x125415e8313124e 0x2334459811b022e 0x55405f8067025a) (w 0x25c5d1801907de 0x2dc05d80b10106 0x1fa057c11d001e 0x1ffc1d380fb1646)))) (q (q (q (w 0xe4034802109aa 0x26b402c85dd00fa 0x200c4008805026e 0xfbc00c80af101e) (w 0x20c0aa80971746 0x2fc05b80bb0162 0x3c033811d018e 0x3fc08880fc801f)) (q (w 0x9c4023401980ca 0x1e7a01cc00f0043 0x1f0202cc789027a 0x98a033c139027e) (w 0x5bc0788025176e 0x40401a809100ca 0x31c1be875b00d3 0x20ac0348a1080fb))) (q (q (w 0x314060807d027a 0x31c086806700b2 0x14a02cc00f023a 0xc241cd839f0092) (w 0x12603b806516fa 0x7f402480610039 0x1dc06080c5031a 0x12606382c904c6)) (q (w 0x3c400c80010921 0x64000883e8033 0x4943e540198092 0x16400c80011016) (w 0x660078039023a 0x3043ad811b0d4d 0x1e2409487af018a 0x12600c8059001e)))))))) (q (q (q (q (q (q (q (w 0x12409c80010f4d 0x1f2a00cc0390032 0xe400087ed0262 0x1232007c00f0032) (w 0xdf200cc2e70002 0x20f441f4039820e 0xe4394801d0912 0x1d6403a897a8073)) (q (w 0x1ca400c82430d1a 0x72024c03905d6 0x18c0514053907a 0xd0c03a879100a6) (w 0x7401c8337067a 0x19ac57c40538e52 0x74024875b098a 0x12602987590e52))) (q (q (w 0xec3358b8305fd 0xd0c0248373107a 0x1ca401c833d066e 0x5401c4053803a) (w 0xe61bb818a802b 0xb2006c3ff0019 0x17c404e402d80ae 0x166000814e80af)) (q (w 0x13ca030c29702f1 0x143400f40638002 0x10e0948042803f 0x372009c0130a69) (w 0x14c401d40678762 0x1de114803a80d3 0xea03ec22b0075 0x21401d407f82e6)))) (q (q (q (w 0x216296803a8107 0xea04bc5230075 0x8bc01d409d8a4e 0x2be112803a8147) (w 0xea060c1ad0075 0x16c01d405d80ba 0x2e605c803a80b7 0xea062c18d0075)) (q (w 0x6c401d40d58326 0xee0db803a81bb 0xdca074c19f0309 0xcdc19e8343031e) (w 0x1ca40668049002a 0x56029897b0dfe 0x1d6a024c0e309d9 0x17ea029c7fd016e))) (q (q (w 0x12437c406980d2 0x17c405f875881d7 0x15c28480ea81db 0x176c17680190bee) (w 0x14a075c5f1002a 0x3ac3b4895502da 0x107c21e875d04de 0xcf400983d107a6)) (q (w 0xdf43ac82eb066e 0x33400c82690486 0x12604280488027 0x4c38c80ed0281) (w 0xbb402486f9002a 0x36200cc01d0032 0x64224875d031e 0xcdc00a80130e32))))) (q (q (q (q (w 0x3341be833d0686 0x25ea009c26904de 0x4e00980158002 0x4c37f40198996) (w 0x760618013802a 0x12603e80af03a1 0x3da029c0f50101 0x1d43de40818a8a)) (q (w 0x1b3c15540858f9a 0x36605880128187 0x2fc45940eb8176 0x3b620883ff0f82) (w 0x3b407ac0011191 0x3f605c80fa81db 0x5207fc0b90141 0x1d7200ac0bb0162))) (q (q (w 0x9a405d80b101fa 0x2a083c0011192 0x3b411b88c104d6 0x248423c854a821b) (w 0x232c083810d0ebe 0x23242f883d7022e 0x27401d41078002 0x4228403b8d9e)) (q (w 0x2ca402d8010821b 0x20ac367809d0076 0x2332008c107119a 0x124367810702fe) (w 0x9bc008807d1056 0x1bf2008c0011192 0x3ea083c6cf012e 0x9bc460810d01c6)))) (q (q (q (w 0x26a071c0011192 0x31c07d806102ce 0x142c2fb876104d2 0x176c00888c701c6) (w 0x232408b85f11196 0x461eb80ed0002 0x443e0827101e9 0x15402d80188023)) (q (w 0x39404180a08033 0x98410280dc80ab 0x64024803a81c7 0x245413180b1058a) (w 0x1262bc809d0d9e 0x1b3c1318101116d 0x3961348163018e 0x25c37e803d01b5))) (q (q (w 0x39204bc6cf09a2 0x28c01d40db84de 0x99c00080ee81cb 0x3d600088ea81df) (w 0x3c2086c16303a1 0x58c45b40f182c6 0x43e0b1810e8223 0x47a089c1630225)) (q (w 0x58c392411782c6 0x46e0b1816e8233 0x962056c1630159 0x58c0bb411f82c6) (w 0x49e0b18328824b 0xb5a094c1630409 0x58c013413182c6 0x4ce0b18314804f)))))) (q (q (q (q (q (w 0x65a09cc1630311 0x58c059413f82c6 0x1260b180488167 0x5fa071c16301c5) (w 0x4bc067414182c6 0x462067c7a70096 0x18543c8412f87d6 0x52e31687128287)) (q (w 0x30c38d8ba50541 0xe442528095090a 0x137447582651176 0x1e9a0a7c0ef11e6) (w 0x1eec01f805b01ca 0x121426e80c30e36 0x3bc45d809511e6 0xfe132814f094a))) (q (q (w 0xba072c09705b1 0x2d6c160856f056a 0x1eec03f8026805f 0x98c18280dd0baa) (w 0x2ac10786cf0b0e 0x254307865d0ade 0xde2013c391094a 0x23c433c85e70256)) (q (w 0x1e9c02e8487004e 0x1c843a780e5005e 0xe445d28727096a 0x13e440588eb012a) (w 0x3bc45d8137052a 0x9e26e84a5007e 0x17403f86cf01b9 0x9c08887bb00ee)))) (q (q (q (w 0x12d414a802f0f4e 0x394390874f0e4e 0x202c09b8391174a 0x25401f84dd09f2) (w 0x23ac25280ef1176 0x15bc10780aa804f 0x6403f850701ba 0x9043dd83eb0232)) (q (w 0x121c13185d5047e 0xfc26e80e50d9e 0x23ac25280950722 0x22ec27c880b026e) (w 0x37203bc02701de 0xe0c02e808903d2 0x80c01c820f0f4e 0x44409f89570582))) (q (q (w 0x23c40138077056a 0x1b3c04b88d50212 0x2e944568727096a 0xfc47583910b3e) (w 0xa5409b84a5012a 0x22ec27c880b090e 0x80a013c4dd01de 0x183c09386550afe)) (q (w 0x12401340398cc2 0x9e132803f09ba 0x129401788f703f5 0x183c077819d11d6) (w 0x1c3dd402f807e 0x1754097400780ba 0x4cc13181c30396 0x7ec0178545027e))))) (q (q (q (q (w 0x1d3c36780070f4e 0x2e943938721096a 0x183c05b880b025a 0x22ec04a819d08ee) (w 0xe4401387ed094a 0xfc26e80e511d6 0x10f4003402f81de 0x23543d884af0f4e)) (q (w 0x2e94390874f012e 0xa5c05b880b025a 0xfc26e802f11e2 0x129407788bb012a) (w 0x23ac1c880270fda 0x12401f400784ca 0x1e13284dd000e 0x4fc0fc811f0405))) (q (q (w 0x9e01c85cb0222 0x22ec006800702e1 0x2045e9402f81de 0x1b5c3a7802f01ca) (w 0x1c46480ef11d6 0x3843678140805f 0x23cc3318999035e 0x23ac234802f0086)) (q (w 0x2dc40587ed052a 0x1c46484dd115a 0xe604b88f2805f 0x87c14a88f11592) (w 0x107c06b81510f4e 0x202c09088bb11d6 0x137400388c9016e 0xdec46a403f81de)))) (q (q (q (w 0x2b2447980e5007e 0x1e9c10f802f11e2 0x23ac45d80d702a2 0x48414a80ef083e) (w 0x22b405b880b0fda 0xbe00388c909ba 0xbc00cc0b10031 0x6406b402f89ba)) (q (w 0x22b420f802f029a 0xbe26e80071192 0xc4e1803911a9 0xfcc1d488eb0152) (w 0x22ec0178005052e 0xc3c083400381de 0x202c03d803111aa 0xea4479821909f2))) (q (q (w 0x22ec002829707e6 0x1fc0bd403181de 0x10f43d3802d00ca 0x151c020874b01ee) (w 0x25c46a8307003e 0x39405b87bb00d6 0xc3f6814d0062 0x13c00283f3052e)) (q (w 0x22ec01783bb0752 0x137400388c901de 0x340b8400391d6 0xc07788bb004e) (w 0x1adc039401f800e 0x2b243c38457042a 0xaf423c8495124a 0x6640a18658804f))))))) (q (q (q (q (q (q (w 0x1f403f80dd04c2 0x23cc334849d0262 0x179c3dd8079004e 0x1fb414a801f11e2) (w 0x4740a8814d0f4e 0x22ec46f889501ae 0x202c20f800301de 0x137400388c9016e)) (q (w 0x23ca00cc4dd0032 0x2dc4058ac70092 0x141d4800309ba 0x22ec00c88ad07e6) (w 0x1c464805101de 0x1e234819c8007 0x3b2001c0010005 0x654009401987fa))) (q (q (w 0x9e3388068803f 0x2332001c2690005 0x36c458402d81b6 0xc60028084805f) (w 0x43201cc00300dd 0xc047403f8c9e 0x12600180908087 0xd2027c0030131)) (q (w 0xc05040358006 0x19600180c680bb 0x402034c00301e1 0xc087406b8006) (w 0x1ce001811280df 0x57203bc003022d 0xc05640798006 0x1f6001812480f7)))) (q (q (q (w 0x2a03fc00302d1 0xc07d400b8006 0x21600180f88103 0x2e200dc0030035) (w 0xc007408f8006 0x24600180b2801f 0x8a041c0030105 0xc07f40238006)) (q (w 0x1560018054812f 0x23c2001c00301f9 0xbc45640998306 0xb601688c8805f) (w 0x22b2050c1350581 0x2dc19640a984de 0x2b605f80208157 0x122059c0970025))) (q (q (w 0x32400e80b9811e 0x2b4196401d80ca 0x31e091801d017e 0x2ca027c04f0235) (w 0x4063407980f2 0x2ec00180d88167 0x51a023c0470193 0x2743dd808f00b6)) (q (w 0x11c47587cb0d9e 0x3540378078811f 0x28c04640d5818a 0x32c3d380370066) (w 0xe1c21488290276 0x46c38d81530962 0x1fc06a82630186 0x67409e805500ca))))) (q (q (q (q (w 0xf5c13888eb11e2 0x23c00c80cd090a 0x23a051c00b0166 0xbdc0e640cb84e2) (w 0x10f421483d516f2 0xd4057828906e2 0x2cc1eb80b900ee 0x1c6a06bc00b00ca)) (q (w 0x35c45682cf0186 0x178c09e83790fda 0x19cc06588d511d6 0x64051861d0c0a) (w 0x1214321808f019a 0x23e000800b0166 0x28e1ea84bb07a1 0x202c06981a90229))) (q (q (w 0x2540518ad51532 0x3a40158029004a 0x8c040806b00de 0x1d43e58065001e) (w 0x23c24285f3010a 0x23c136800b0166 0x2cc04780050152 0x28e04a80b2804b)) (q (w 0x2b1405b80d31235 0xac014843d07aa 0x18407483710012 0x194007808100d6) (w 0x1f2c2f183790fda 0x1214051826f11aa 0x23c00586050166 0x26047826d004a)))) (q (q (q (w 0x11241f880e70541 0x17cc13788ad0f96 0x2413686050166 0x26000808f004a) (w 0x23aa012c0310f95 0x1d400a4029813e 0x19405c8025010a 0x1c446b402b8166)) (q (w 0xda2018c00b11aa 0x121401580190186 0xae059800f0012 0x241432585b7050d) (w 0x202c36986d51242 0x59c02c8ad505b6 0x20403a828900de 0x51401280850046))) (q (q (w 0x19424285f30c86 0x146400783d70062 0xac136800b0436 0x30a015c0b30012) (w 0xfec139875f04de 0x14018802b115a 0x2cc24285f307ae 0x3243e1402b8012)) (q (w 0xf24026406b8016 0x242c4908955161e 0x1d843af876906ce 0x17cc026c2730a16) (w 0x178c0a28605090a 0xc00a40718a8e 0x1ac04a80710f96 0xe01580090166)))))) (q (q (q (q (q (w 0x1ae005827111a9 0x12142f981490099 0x151c2f186050c3a 0x24d4049404d8016) (w 0x1dc06280350512 0x1341bc80650fda 0x6403585e30a8e 0x2cc24285f30006)) (q (w 0xe01586050012 0x66005826f11a9 0x19402c80610125 0x1c2026c6430f96) (w 0x178c2a3804d07f6 0x9b424285f30032 0xac00480b30006 0x1bc01f40038002))) (q (q (w 0xc00880b28013 0x2c05688b48007 0x4405a88d48023 0x2c4698003116a) (w 0xf5c0d080308023 0x2c00188d70022 0x10f449288048033 0x1f9404880b7053a)) (q (w 0x176c3e1841f0272 0xc0af88a50032 0x46138800b0022 0x234c00886ad11a9) (w 0x1f2a008c00b0006 0x9c0634017802e 0x22e200cc00300a2 0x1f22015c019017e)))) (q (q (q (w 0x3d400c802b04e2 0x2e7c23c40198032 0x142f9880b092a 0xa2401a402b8032) (w 0x19405c84908063 0xaf424a81c8806b 0x107c05d801e807f 0x14403280b9002e)) (q (w 0xac4282404d8016 0x27401d857d0b62 0x1c06a807d015e 0x9c402883d70cde) (w 0x1e00c8003009a 0x154418880df08b1 0x272431181f307ba 0xeb43b781d50d6e))) (q (q (w 0x2b2408587870f06 0x11e4563803f124a 0xc2528495057a 0x178c30280190be6) (w 0x1244405403b8022 0x1c47880310076 0x9c446f88950802 0x641dd80b9009a)) (q (w 0x3c032800300a2 0x1254061875e800f 0x22b43ff800d00ae 0x440028085016e) (w 0x3600180510032 0x1d7c4908aaf0d15 0x57c4ff84090bee 0xc00c85f307ae))))) (q (q (q (q (w 0x2c00885e30c0a 0x22b405b802a8063 0x1c00b800d0062 0x2b1c01a880a801b) (w 0x22b400283a907ee 0x64003800d04e2 0x144013800300a2 0x29c40440078006)) (q (w 0x19405b809100c2 0x442ee8029083e 0xc475815f1156 0x23ac01080070032) (w 0x4a003c001000e 0x8405d80b10172 0x36001806500a2 0x46001841f0121))) (q (q (w 0x17342e9839d0c71 0x1c2c6803d00c6 0x15403d89b30172 0x2c032800308d2) (w 0x118c30182a2802f 0x1245bc81670c72 0x4400b806707a6 0x19405c800308d2)) (q (w 0x2c059803f0e5a 0x2841ca8052802f 0x1e9c02580cf043e 0x1fc3f6800f000e) (w 0x1a7c34c86d3057a 0x440128401007e 0x2e4248880b08d2 0x26400288ad00ca)))) (q (q (q (w 0x2cc0068003094a 0x18c2e9877c8033 0xc3218045069e 0x8600580070b1a) (w 0xf344d985d300c5 0x564036835d0012 0x11a403280070b1a 0x9e005807f0006)) (q (w 0x3045bc81050779 0x4a40ff805d0012 0x8426180270112 0xc23480070b1a) (w 0x98c03f80550172 0xcc032803d01aa 0x860058643006e 0x21c0ff81590011))) (q (q (w 0x8425f84c1011a 0x1c2c68033006e 0x98c02a800308d2 0x2600580d500ca) (w 0xc2c1ae84c10115 0xf4c00f820b05ee 0x1e4033806f0252 0xb6400b80190012)) (q (w 0x124440582630802 0x1c2c680b901aa 0x4401288d500ca 0xc252809908d2) (w 0x2cc0068005115a 0x2600180510016 0x3cc18880bd08b1 0xc0c1ee85950522))))))))) (q (q (q (q (w 0x241448589c9161e 0x1e1c3c087830d6e 0x1f2c54f84950802 0x124400a82b51016) (w 0xeec05c86cf04c6 0x2cc2f98003094a 0x235444a88df00ca 0x2c0038009001a)) (q (w 0x202c02784908023 0x1b3c13182b5153e 0x6c22a878101a2 0x22b41d483f30082) (w 0x2cc1eb80030022 0x2400688d500ca 0xc028800b000e 0x9c402340038002))) (q (q (w 0x16c0718096800f 0xcc071400981d6 0x19401c80430026 0x20c004801d0e46) (w 0x1b3c1318111059a 0xc032800711e6 0x2613780078002 0x202006c26d000d)) (q (w 0x2512008c003014a 0x198403940138842 0x2b2c03487ec802b 0xfe4243814b089e) (w 0x2fc04285e30206 0xa2400a802d11aa 0x2dc01180131016 0xc005800f00ca)))) (q (q (q (w 0x3c00087ca801f 0x3e00680110012 0x1c00783db005d 0x9bc475400f8006) (w 0x14400780070002 0x428c400f800e 0x1ba009c00b000e 0x21400880231596)) (q (w 0x1d2a006c00d00ca 0x2d5c0b380610136 0x19400488d50102 0x86c009802d0722) (w 0xc005800f001a 0x1c0288001000e 0x1c13788f28013 0x2ac40540038006))) (q (w 0x11244a4871d03ea 0x17a4063800500be 0x36c46488d505ea 0x2c00380090006) (w 0x800700a2 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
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
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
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
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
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
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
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
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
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
  intro h28 h32 h36 h64 h74 h75 h91 h100 h115 h122 h123
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u21 := Z1042
  have u85 := Z1043
  have u92 := (R u28 Z1394 28)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u51 := (R u115 Z2594 115)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2749243 := ⟨⟨⟨⟨⟨⟨(R u1 Z10 1),Z3971,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u85 Z1158 85),(R u36 Z2232 36),(R (R Z3104 u92 92) u122 122)⟩,⟨⟨Z379,Z4084,Z379,Z379⟩,(R u85 Z1482 85),Z2385,Z3321⟩,⟨(R Z720 u74 74),Z1756,(R (R u115 Z2642 115) u123 123),Z3712⟩,⟨Z928,(R u101 Z1998 101),Z2841,Z3882⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3995,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1205,Z2265,(R Z3179 u64 64)⟩,⟨⟨Z469,Z4114,Z469,Z469⟩,Z1532,Z2428,Z3433⟩,⟨(R u32 Z780 32),(R u36 Z1825 36),(R u115 Z2675 115),Z3761⟩,⟨(R u28 Z1000 28),Z2057,Z2887,Z3910⟩⟩,⟨⟨⟨Z141,Z4013,Z141,Z141⟩,(R u121 (R u91 Z1277 91) 121),Z2332,(R Z3210 u122 122)⟩,⟨⟨(R u91 (R u75 Z550 75) 91),Z4133,(R u91 (R u75 Z550 75) 91),(R u91 (R u75 Z550 75) 91)⟩,Z1573,Z2480,Z3521⟩,⟨Z804,(R u101 Z1896 101),(R u101 (R u85 Z2745 85) 101),Z3821⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2139,(R u57 Z2922 57),Z3931⟩⟩,⟨⟨⟨(R Z191 u100 100),Z4033,(R Z191 u100 100),(R Z191 u100 100)⟩,(R u91 (R u75 Z1384 75) 91),Z2359,Z3292⟩,⟨⟨(R Z643 u5 5),Z4157,(R Z643 u5 5),(R Z643 u5 5)⟩,(R u37 (R u1 Z1672 1) 37),Z2571,Z3652⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1941 101),Z2793,Z3859⟩,⟨(R u85 Z1104 85),(R Z2194 u11 11),(R u57 Z2950 57),Z3951⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3977,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1168 85),(R u36 Z2237 36),(R u57 Z3112 57)⟩,⟨⟨Z402,Z4088,Z402,Z402⟩,Z1500,Z2390,Z3331⟩,⟨Z748,(R Z1760 u100 100),Z2647,Z3718⟩,⟨Z934,(R u36 Z2016 36),(R u115 Z2851 115),Z3895⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3999,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1220,(R Z2274 u100 100),Z3183⟩,⟨⟨Z478,Z4119,Z478,Z478⟩,Z1544,(R Z2456 u64 64),Z3447⟩,⟨(R u32 Z785 32),(R u36 Z1839 36),(R u115 Z2682 115),Z3773⟩,⟨Z1016,(R u57 Z2067 57),Z2906,Z3916⟩⟩,⟨⟨⟨(R u36 Z157 36),Z4017,(R u36 Z157 36),(R u36 Z157 36)⟩,Z1294,Z2341,(R Z3233 u64 64)⟩,⟨⟨(R u91 (R u75 Z558 75) 91),Z4138,(R u91 (R u75 Z558 75) 91),(R u91 (R u75 Z558 75) 91)⟩,(R u91 Z1596 91),Z2485,Z3551⟩,⟨Z812,(R u37 Z1907 37),Z2765,Z3826⟩,⟨(R u85 Z1065 85),Z2143,(R u57 Z2926 57),Z3936⟩⟩,⟨⟨⟨Z290,Z4040,Z290,Z290⟩,(R u32 (R u28 Z1407 28) 32),Z2367,Z3298⟩,⟨⟨(R Z669 u69 69),Z4161,(R Z669 u69 69),(R Z669 u69 69)⟩,(R u101 (R u65 Z1698 65) 101),(R Z2588 u122 122),Z3658⟩,⟨Z898,(R u37 Z1961 37),Z2802,Z3863⟩,⟨(R u85 Z1108 85),(R u75 Z2205 75),(R u57 Z2954 57),Z3956⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3981,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1189,(R u36 Z2243 36),(R u121 Z3137 121)⟩,⟨⟨Z406,Z4095,Z406,Z406⟩,Z1507,Z2399,Z3339⟩,⟨(R u75 Z761 75),(R u36 Z1770 36),(R u36 Z2661 36),Z3724⟩,⟨(R u115 Z969 115),(R u36 Z2028 36),Z2865,Z3899⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4005,(R u1 Z89 1),(R u1 Z89 1)⟩,(R Z1229 u96 96),Z2299,Z3193⟩,⟨⟨(R u91 (R u75 Z541 75) 91),Z4123,(R u91 (R u75 Z541 75) 91),(R u91 (R u75 Z541 75) 91)⟩,(R Z1548 u96 96),(R Z2460 u64 64),Z3460⟩,⟨(R u32 Z789 32),(R u36 Z1844 36),Z2691,Z3778⟩,⟨(R Z1036 u92 92),(R u121 Z2093 121),Z2910,Z3920⟩⟩,⟨⟨⟨Z172,Z4024,Z172,Z172⟩,Z1319,Z2346,Z3246⟩,⟨⟨(R u75 Z596 75),Z4143,(R u75 Z596 75),(R u75 Z596 75)⟩,(R Z1603 u96 96),(R u121 (R u115 Z2516 115) 121),Z3613⟩,⟨Z821,(R u37 Z1913 37),Z2770,Z3830⟩,⟨(R u85 (R Z1075 u69 69) 85),(R (R Z2167 u74 74) u122 122),(R u121 Z2941 121),Z3940⟩⟩,⟨⟨⟨Z308,Z4045,Z308,Z308⟩,(R u32 (R u28 Z1413 28) 32),Z2371,Z3307⟩,⟨⟨Z681,Z4165,Z681,Z681⟩,(R u36 Z1723 36),(R Z2593 u122 122),Z3666⟩,⟨Z920,(R u37 Z1974 37),Z2814,Z3874⟩,⟨Z1129,Z2224,(R u57 Z3002 57),Z3960⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3989,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u32 Z1199 32),Z2256,(R u121 Z3150 121)⟩,⟨⟨(R u75 (R u65 Z446 65) 75),Z4099,(R u75 (R u65 Z446 65) 75),(R u75 (R u65 Z446 65) 75)⟩,(R u32 Z1514 32),Z2414,Z3392⟩,⟨Z770,(R Z1813 u100 100),Z2665,Z3756⟩,⟨(R u91 Z979 91),Z2045,(R Z2881 u64 64),Z3905⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4009,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u121 (R u91 Z1265 91) 121),(R u101 Z2311 101),(R Z3205 u122 122)⟩,⟨⟨(R u75 Z545 75),Z4129,(R u75 Z545 75),(R u75 Z545 75)⟩,(R u32 Z1561 32),Z2475,Z3491⟩,⟨(R u32 Z794 32),(R u101 Z1891 101),(R u37 (R u21 Z2719 21) 37),Z3811⟩,⟨(R Z1041 u92 92),Z2112,(R u57 Z2917 57),Z3926⟩⟩,⟨⟨⟨Z179,Z4029,Z179,Z179⟩,(R (R Z1339 u74 74) u122 122),Z2351,(R Z3260 u123 123)⟩,⟨⟨Z618,Z4147,Z618,Z618⟩,(R u32 Z1620 32),Z2563,Z3618⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1936 101),Z2778,Z3835⟩,⟨(R u21 Z1080 21),Z2181,(R (R (R u121 Z2945 121) u122 122) u123 123),Z3944⟩⟩,⟨⟨⟨(R Z352 u69 69),Z4049,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u21 Z1452 21),Z2376,(R Z3316 u96 96)⟩,⟨Z713,(R u36 Z1728 36),(R u115 Z2630 115),Z3680⟩,⟨Z924,(R u101 Z1987 101),(R u115 Z2837 115),Z3878⟩,⟨(R u21 Z1144 21),(R u36 Z2228 36),Z3095,Z3964⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3972,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u85 Z1159 85),(R u36 Z2234 36),Z3105⟩,⟨⟨Z391,Z4085,Z391,Z391⟩,(R u85 Z1488 85),Z2387,Z3322⟩,⟨(R Z723 u74 74),Z1757,(R (R u115 Z2644 115) u123 123),Z3713⟩,⟨Z929,(R u101 Z1999 101),Z2842,Z3883⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3996,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1214,Z2268,(R Z3180 u64 64)⟩,⟨⟨Z472,Z4115,Z472,Z472⟩,Z1533,Z2430,Z3439⟩,⟨Z781,(R u36 Z1829 36),(R u115 Z2677 115),Z3762⟩,⟨(R u28 Z1003 28),(R Z2058 u100 100),Z2889,Z3913⟩⟩,⟨⟨⟨(R u36 Z150 36),Z4014,(R u36 Z150 36),(R u36 Z150 36)⟩,(R u121 Z1280 121),Z2335,Z3211⟩,⟨⟨(R u91 (R u75 Z554 75) 91),Z4135,(R u91 (R u75 Z554 75) 91),(R u91 (R u75 Z554 75) 91)⟩,(R u91 Z1591 91),Z2481,Z3522⟩,⟨Z807,(R u101 Z1898 101),(R u101 (R u85 Z2746 85) 101),Z3823⟩,⟨(R u85 Z1060 85),Z2140,(R u57 Z2923 57),Z3932⟩⟩,⟨⟨⟨Z247,Z4036,Z247,Z247⟩,(R (R (R u91 Z1389 91) u92 92) u123 123),Z2361,Z3293⟩,⟨⟨Z645,Z4158,Z645,Z645⟩,(R u37 (R u1 Z1677 1) 37),Z2577,Z3653⟩,⟨(R u85 (R u65 Z873 65) 85),Z1958,Z2794,Z3860⟩,⟨(R u85 Z1105 85),(R Z2195 u11 11),(R u57 Z2951 57),Z3952⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3978,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1169 85),(R u36 Z2238 36),(R u57 Z3117 57)⟩,⟨⟨Z403,Z4092,Z403,Z403⟩,(R u32 Z1501 32),Z2392,Z3333⟩,⟨(R Z749 u11 11),(R Z1761 u100 100),Z2658,Z3719⟩,⟨Z936,(R u36 Z2017 36),Z2856,Z3896⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4000,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1221,(R u37 Z2284 37),(R Z3184 u64 64)⟩,⟨⟨Z479,Z4120,Z479,Z479⟩,Z1545,Z2457,Z3449⟩,⟨Z786,(R u36 Z1840 36),Z2684,Z3774⟩,⟨Z1019,(R u57 Z2070 57),Z2907,Z3917⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4020,(R u36 Z159 36),(R u36 Z159 36)⟩,(R u28 Z1300 28),Z2342,(R Z3234 u64 64)⟩,⟨⟨(R u75 Z560 75),Z4139,(R u75 Z560 75),(R u75 Z560 75)⟩,(R u91 Z1597 91),Z2487,Z3564⟩,⟨Z814,(R u37 Z1908 37),Z2766,Z3827⟩,⟨(R u85 Z1066 85),Z2148,(R u57 Z2929 57),Z3937⟩⟩,⟨⟨⟨Z291,Z4041,Z291,Z291⟩,(R u28 Z1409 28),Z2368,Z3301⟩,⟨⟨(R Z670 u69 69),Z4162,(R Z670 u69 69),(R Z670 u69 69)⟩,(R u101 (R u65 Z1703 65) 101),(R Z2589 u122 122),Z3661⟩,⟨Z901,(R u37 Z1962 37),Z2803,Z3866⟩,⟨(R u85 Z1109 85),(R u75 Z2214 75),(R u57 Z2955 57),Z3957⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3982,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1195,Z2252,(R u121 Z3138 121)⟩,⟨⟨(R u1 Z411 1),Z4096,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u32 Z1511 32),Z2400,Z3341⟩,⟨(R u75 Z762 75),(R u36 Z1774 36),Z2662,Z3737⟩,⟨(R u91 Z970 91),(R u36 Z2029 36),Z2869,Z3900⟩⟩,⟨⟨⟨(R u75 (R u65 Z116 65) 75),Z4006,(R u75 (R u65 Z116 65) 75),(R u75 (R u65 Z116 65) 75)⟩,(R Z1230 u96 96),(R u101 Z2304 101),Z3199⟩,⟨⟨(R u75 Z542 75),Z4124,(R u75 Z542 75),(R u75 Z542 75)⟩,(R Z1550 u96 96),(R Z2461 u64 64),Z3462⟩,⟨Z790,(R u37 (R Z1888 u5 5) 37),(R Z2699 u100 100),Z3780⟩,⟨(R Z1037 u92 92),(R u121 Z2096 121),Z2911,Z3921⟩⟩,⟨⟨⟨Z173,Z4025,Z173,Z173⟩,(R (R Z1336 u92 92) u122 122),Z2347,Z3247⟩,⟨⟨(R u75 Z598 75),Z4144,(R u75 Z598 75),(R u75 Z598 75)⟩,(R u32 (R u28 Z1607 28) 32),Z2541,Z3614⟩,⟨(R Z826 u96 96),Z1931,Z2771,Z3831⟩,⟨(R u21 Z1077 21),(R (R Z2168 u74 74) u122 122),(R u121 Z2942 121),Z3941⟩⟩,⟨⟨⟨Z309,Z4046,Z309,Z309⟩,(R u28 Z1414 28),Z2372,(R Z3313 u96 96)⟩,⟨⟨Z687,Z4166,Z687,Z687⟩,(R u36 Z1724 36),(R u115 Z2623 115),Z3668⟩,⟨Z921,Z1983,Z2815,Z3875⟩,⟨(R u21 Z1131 21),(R u36 Z2225 36),(R u57 Z3011 57),Z3961⟩⟩⟩,⟨⟨⟨⟨Z35,Z3990,Z35,Z35⟩,(R u32 Z1200 32),Z2259,Z3155⟩,⟨⟨(R u75 (R u65 Z447 65) 75),Z4100,(R u75 (R u65 Z447 65) 75),(R u75 (R u65 Z447 65) 75)⟩,(R u32 Z1515 32),Z2416,Z3412⟩,⟨Z774,(R u36 Z1819 36),(R u36 Z2666 36),Z3758⟩,⟨(R u115 (R u91 Z980 91) 115),Z2046,(R Z2884 u64 64),Z3907⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z4010,(R u75 (R u65 Z128 65) 75),(R u75 (R u65 Z128 65) 75)⟩,(R u121 Z1268 121),(R u101 Z2320 101),(R Z3206 u122 122)⟩,⟨⟨(R u91 (R u75 Z546 75) 91),Z4130,(R u91 (R u75 Z546 75) 91),(R u91 (R u75 Z546 75) 91)⟩,(R u32 Z1562 32),Z2476,Z3509⟩,⟨Z795,(R u101 Z1892 101),(R u37 (R u21 Z2720 21) 37),Z3816⟩,⟨(R u21 Z1049 21),Z2117,(R u57 Z2919 57),Z3927⟩⟩,⟨⟨⟨Z181,Z4030,Z181,Z181⟩,(R (R (R Z1340 u74 74) u92 92) u122 122),Z2353,(R Z3262 u123 123)⟩,⟨⟨Z619,Z4154,Z619,Z619⟩,(R (R u32 Z1630 32) u64 64),Z2565,Z3619⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1937 101),Z2790,Z3840⟩,⟨(R u21 Z1081 21),Z2191,(R u57 Z2947 57),Z3947⟩⟩,⟨⟨⟨Z360,Z4081,Z360,Z360⟩,(R u85 Z1475 85),Z2379,Z3317⟩,⟨Z717,Z1729,(R u115 Z2636 115),Z3707⟩,⟨Z925,(R u101 Z1995 101),(R u115 Z2838 115),Z3879⟩,⟨(R u21 Z1145 21),Z2229,(R (R (R Z3100 u92 92) u122 122) u123 123),Z3967⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3973,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1166 85),Z2235,(R u57 Z3106 57)⟩,⟨⟨Z400,Z4086,Z400,Z400⟩,(R u85 Z1493 85),Z2388,Z3327⟩,⟨Z724,Z1758,(R (R u115 Z2645 115) u123 123),Z3715⟩,⟨Z932,(R u101 Z2000 101),(R u115 Z2849 115),Z3885⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3997,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1215,(R Z2270 u100 100),(R Z3181 u64 64)⟩,⟨⟨Z475,Z4116,Z475,Z475⟩,Z1536,Z2435,Z3441⟩,⟨(R u32 Z783 32),(R u36 Z1830 36),(R u115 Z2678 115),Z3763⟩,⟨(R u28 Z1009 28),(R Z2060 u100 100),Z2893,Z3914⟩⟩,⟨⟨⟨(R u36 Z151 36),Z4015,(R u36 Z151 36),(R u36 Z151 36)⟩,Z1288,Z2336,Z3225⟩,⟨⟨(R u91 (R u75 Z555 75) 91),Z4136,(R u91 (R u75 Z555 75) 91),(R u91 (R u75 Z555 75) 91)⟩,(R u91 Z1592 91),Z2482,Z3524⟩,⟨Z808,(R u101 Z1901 101),Z2753,Z3824⟩,⟨(R u85 Z1062 85),Z2141,(R u57 Z2924 57),Z3934⟩⟩,⟨⟨⟨Z284,Z4037,Z284,Z284⟩,(R u32 (R u28 Z1405 28) 32),Z2362,Z3295⟩,⟨⟨Z647,Z4159,Z647,Z647⟩,(R u37 (R u1 Z1678 1) 37),Z2583,Z3654⟩,⟨(R u85 (R u65 Z875 65) 85),(R u37 Z1959 37),Z2796,Z3861⟩,⟨(R u85 Z1106 85),Z2198,(R u57 Z2952 57),Z3953⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3979,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1170 85),(R u36 Z2240 36),(R u57 Z3118 57)⟩,⟨⟨Z404,Z4093,Z404,Z404⟩,(R u32 Z1503 32),Z2394,Z3335⟩,⟨(R u75 Z756 75),(R Z1762 u100 100),(R u36 Z2659 36),Z3721⟩,⟨(R u91 Z967 91),Z2019,Z2859,Z3897⟩⟩,⟨⟨⟨(R Z87 u74 74),Z4001,(R Z87 u74 74),(R Z87 u74 74)⟩,Z1224,(R u37 Z2285 37),Z3187⟩,⟨⟨Z480,Z4121,Z480,Z480⟩,Z1546,(R Z2458 u64 64),Z3454⟩,⟨(R u32 Z787 32),(R u36 Z1842 36),Z2686,Z3775⟩,⟨Z1028,(R u57 Z2076 57),Z2908,Z3918⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4021,(R u36 Z160 36),(R u36 Z160 36)⟩,(R u28 Z1302 28),Z2343,(R Z3235 u64 64)⟩,⟨⟨Z565,Z4140,Z565,Z565⟩,(R u91 Z1598 91),Z2488,Z3566⟩,⟨Z816,(R u37 Z1910 37),Z2767,Z3828⟩,⟨(R u85 Z1068 85),(R Z2164 u122 122),(R u121 Z2939 121),Z3938⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4042,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u32 (R u28 Z1411 28) 32),Z2369,Z3302⟩,⟨⟨Z671,Z4163,Z671,Z671⟩,(R u101 (R u65 Z1704 65) 101),(R Z2591 u122 122),Z3663⟩,⟨Z903,(R u37 Z1970 37),Z2804,Z3868⟩,⟨(R u85 Z1111 85),(R Z2217 u123 123),(R u57 Z2956 57),Z3958⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3983,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u32 Z1196 32),Z2253,(R u121 Z3143 121)⟩,⟨⟨(R u1 Z414 1),Z4097,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u32 Z1512 32),Z2401,Z3351⟩,⟨(R u75 Z763 75),(R u115 Z1808 115),(R u36 Z2663 36),Z3742⟩,⟨(R u115 (R u91 Z971 91) 115),(R u36 Z2030 36),Z2875,Z3901⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4007,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1232 u96 96),(R u101 Z2307 101),Z3200⟩,⟨⟨(R u75 Z543 75),Z4125,(R u75 Z543 75),(R u75 Z543 75)⟩,Z1553,Z2471,Z3463⟩,⟨(R u32 Z791 32),(R u101 Z1889 101),(R u37 (R u21 Z2710 21) 37),Z3782⟩,⟨(R Z1039 u92 92),(R u121 Z2100 121),(R u57 Z2914 57),Z3922⟩⟩,⟨⟨⟨Z175,Z4026,Z175,Z175⟩,(R (R (R Z1337 u74 74) u92 92) u122 122),Z2348,(R Z3258 u123 123)⟩,⟨⟨(R u75 Z600 75),Z4145,(R u75 Z600 75),(R u75 Z600 75)⟩,(R u32 Z1609 32),Z2551,Z3615⟩,⟨(R Z827 u96 96),(R u101 Z1932 101),Z2776,Z3832⟩,⟨(R u21 Z1078 21),(R (R Z2169 u74 74) u122 122),(R u121 Z2943 121),Z3942⟩⟩,⟨⟨⟨(R Z323 u5 5),Z4047,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1447,Z2373,(R Z3314 u96 96)⟩,⟨⟨Z688,Z4167,Z688,Z688⟩,(R u36 Z1726 36),(R u115 Z2624 115),Z3670⟩,⟨Z922,(R u101 Z1985 101),(R Z2829 u51 51),Z3876⟩,⟨(R u21 Z1132 21),Z2226,Z3052,Z3962⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3991,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1201,Z2261,Z3158⟩,⟨⟨(R u65 Z450 65),Z4101,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u32 Z1516 32),Z2417,Z3420⟩,⟨Z777,(R u36 Z1821 36),(R u36 Z2667 36),Z3759⟩,⟨(R u115 (R u91 Z982 91) 115),Z2051,(R Z2885 u64 64),Z3908⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z4011,(R u75 (R u65 Z129 65) 75),(R u75 (R u65 Z129 65) 75)⟩,(R u121 Z1271 121),Z2329,(R Z3207 u122 122)⟩,⟨⟨(R u75 Z547 75),Z4131,(R u75 Z547 75),(R u75 Z547 75)⟩,(R u32 Z1563 32),Z2477,Z3515⟩,⟨(R u32 Z796 32),(R u101 Z1894 101),(R u101 (R u85 Z2736 85) 101),Z3817⟩,⟨(R u21 Z1050 21),Z2135,(R u57 Z2920 57),Z3929⟩⟩,⟨⟨⟨Z184,Z4031,Z184,Z184⟩,(R u91 (R u75 Z1379 75) 91),Z2354,(R Z3263 u123 123)⟩,⟨⟨Z621,Z4155,Z621,Z621⟩,Z1659,Z2566,Z3620⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1938 101),Z2791,Z3854⟩,⟨(R u21 Z1085 21),(R Z2192 u11 11),(R u57 Z2948 57),Z3948⟩⟩,⟨⟨⟨Z363,Z4082,Z363,Z363⟩,(R u85 Z1478 85),Z2382,Z3318⟩,⟨(R Z718 u74 74),Z1737,(R u115 Z2639 115),Z3708⟩,⟨Z926,(R u101 Z1996 101),(R u115 Z2839 115),Z3880⟩,⟨(R u85 Z1156 85),Z2230,(R (R (R Z3101 u92 92) u122 122) u123 123),Z3968⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3976,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1167 85),Z2236,(R u57 Z3111 57)⟩,⟨⟨Z401,Z4087,Z401,Z401⟩,Z1496,Z2389,Z3328⟩,⟨(R Z747 u11 11),(R Z1759 u100 100),(R (R u115 Z2646 115) u123 123),Z3716⟩,⟨Z933,Z2011,(R u115 Z2850 115),Z3886⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3998,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1218,(R Z2271 u100 100),(R Z3182 u64 64)⟩,⟨⟨Z477,Z4118,Z477,Z477⟩,Z1543,Z2437,Z3446⟩,⟨Z784,(R u36 Z1836 36),(R u115 Z2680 115),Z3764⟩,⟨Z1012,Z2064,Z2901,Z3915⟩⟩,⟨⟨⟨(R u36 Z156 36),Z4016,(R u36 Z156 36),(R u36 Z156 36)⟩,(R u28 Z1290 28),Z2340,(R Z3232 u64 64)⟩,⟨⟨(R u91 (R u75 Z557 75) 91),Z4137,(R u91 (R u75 Z557 75) 91),(R u91 (R u75 Z557 75) 91)⟩,Z1595,Z2484,Z3525⟩,⟨Z810,(R u101 (R Z1904 u69 69) 101),Z2764,Z3825⟩,⟨(R u85 Z1064 85),Z2142,(R u57 Z2925 57),Z3935⟩⟩,⟨⟨⟨Z287,Z4039,Z287,Z287⟩,(R u32 (R u28 Z1406 28) 32),Z2366,Z3296⟩,⟨⟨Z648,Z4160,Z648,Z648⟩,(R u101 (R u65 Z1692 65) 101),Z2586,Z3656⟩,⟨Z883,(R u37 Z1960 37),Z2797,Z3862⟩,⟨(R u85 Z1107 85),(R u75 Z2203 75),(R u57 Z2953 57),Z3955⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3980,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1182,(R u36 Z2241 36),(R u121 Z3132 121)⟩,⟨⟨Z405,Z4094,Z405,Z405⟩,(R u32 Z1504 32),Z2395,Z3337⟩,⟨(R u75 Z757 75),Z1765,Z2660,Z3722⟩,⟨Z968,(R u36 Z2022 36),Z2862,Z3898⟩⟩,⟨⟨⟨Z88,Z4002,Z88,Z88⟩,Z1227,(R u37 Z2290 37),Z3188⟩,⟨⟨(R u75 Z539 75),Z4122,(R u75 Z539 75),(R u75 Z539 75)⟩,(R Z1547 u96 96),(R Z2459 u64 64),Z3458⟩,⟨Z788,(R u36 Z1843 36),Z2688,Z3776⟩,⟨Z1031,(R u57 Z2080 57),Z2909,Z3919⟩⟩,⟨⟨⟨Z162,Z4023,Z162,Z162⟩,Z1313,Z2345,(R Z3236 u64 64)⟩,⟨⟨(R Z587 u11 11),Z4142,(R Z587 u11 11),(R Z587 u11 11)⟩,Z1599,(R Z2511 u51 51),Z3569⟩,⟨Z818,(R u37 Z1911 37),Z2768,Z3829⟩,⟨(R u85 Z1069 85),(R (R Z2166 u74 74) u122 122),(R u121 Z2940 121),Z3939⟩⟩,⟨⟨⟨Z305,Z4044,Z305,Z305⟩,(R u32 (R u28 Z1412 28) 32),Z2370,Z3304⟩,⟨⟨Z678,Z4164,Z678,Z678⟩,Z1712,(R Z2592 u122 122),Z3665⟩,⟨Z904,(R u37 Z1971 37),Z2806,Z3873⟩,⟨(R u85 Z1112 85),Z2223,(R u57 Z3000 57),Z3959⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3984,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u32 Z1197 32),Z2255,(R u121 Z3144 121)⟩,⟨⟨(R u75 (R u65 Z443 65) 75),Z4098,(R u75 (R u65 Z443 65) 75),(R u75 (R u65 Z443 65) 75)⟩,(R u32 Z1513 32),Z2411,Z3390⟩,⟨(R u75 Z768 75),(R u115 Z1811 115),(R u36 Z2664 36),Z3746⟩,⟨(R u115 Z972 115),Z2031,(R Z2880 u64 64),Z3904⟩⟩,⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z4008,(R u75 (R u65 Z125 65) 75),(R u75 (R u65 Z125 65) 75)⟩,Z1235,(R u101 Z2310 101),Z3204⟩,⟨⟨(R u91 (R u75 Z544 75) 91),Z4128,(R u91 (R u75 Z544 75) 91),(R u91 (R u75 Z544 75) 91)⟩,(R u32 Z1557 32),Z2473,Z3467⟩,⟨(R u32 Z793 32),(R u101 Z1890 101),(R u37 (R u21 Z2716 21) 37),Z3810⟩,⟨(R Z1040 u92 92),(R u121 Z2102 121),(R u57 Z2915 57),Z3923⟩⟩,⟨⟨⟨Z178,Z4028,Z178,Z178⟩,(R (R (R Z1338 u74 74) u92 92) u122 122),Z2349,(R Z3259 u123 123)⟩,⟨⟨(R (R Z617 u74 74) u92 92),Z4146,(R (R Z617 u74 74) u92 92),(R (R Z617 u74 74) u92 92)⟩,(R u32 (R u28 Z1612 28) 32),Z2562,Z3617⟩,⟨Z830,(R u101 Z1933 101),Z2777,Z3833⟩,⟨(R u21 Z1079 21),Z2170,(R u121 Z2944 121),Z3943⟩⟩,⟨⟨⟨Z334,Z4048,Z334,Z334⟩,(R u21 Z1449 21),Z2374,(R Z3315 u96 96)⟩,⟨Z697,(R u36 Z1727 36),(R u115 Z2627 115),Z3672⟩,⟨Z923,(R u101 Z1986 101),(R Z2832 u51 51),Z3877⟩,⟨(R u21 Z1133 21),Z2227,(R Z3073 u64 64),Z3963⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3992,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u32 Z1202 32),Z2262,Z3167⟩,⟨⟨Z466,Z4102,Z466,Z466⟩,Z1519,Z2418,Z3432⟩,⟨Z779,(R u36 Z1824 36),(R u115 Z2674 115),Z3760⟩,⟨Z989,Z2052,Z2886,Z3909⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4012,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u121 (R u91 Z1274 91) 121),Z2330,(R Z3209 u122 122)⟩,⟨⟨(R u91 (R u75 Z548 75) 91),Z4132,(R u91 (R u75 Z548 75) 91),(R u91 (R u75 Z548 75) 91)⟩,Z1569,Z2478,Z3519⟩,⟨(R u32 Z797 32),(R u101 Z1895 101),(R u101 (R u85 Z2742 85) 101),Z3820⟩,⟨(R u21 Z1053 21),Z2138,(R u57 Z2921 57),Z3930⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4032,(R Z189 u100 100),(R Z189 u100 100)⟩,(R u91 (R u75 Z1381 75) 91),Z2358,Z3291⟩,⟨⟨Z622,Z4156,Z622,Z622⟩,(R u37 (R u1 Z1666 1) 37),Z2567,Z3635⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1940 101),Z2792,Z3858⟩,⟨(R u85 Z1103 85),(R Z2193 u11 11),(R u57 Z2949 57),Z3950⟩⟩,⟨⟨⟨Z365,Z4083,Z365,Z365⟩,(R u85 Z1481 85),Z2383,Z3320⟩,⟨(R Z719 u74 74),Z1755,(R (R u115 Z2641 115) u123 123),Z3710⟩,⟨Z927,(R u101 Z1997 101),Z2840,Z3881⟩,⟨(R u85 Z1157 85),(R u36 Z2231 36),(R (R (R Z3102 u92 92) u122 122) u123 123),Z3970⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
