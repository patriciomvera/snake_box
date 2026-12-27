import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s2752700 : Store4 := (node (node (node (node (node (node (lf 1161947396767268868) (lf 123155503644696) (lf 1161947396767268868) (lf 1161947396767268868)) (lf 18143888220177) (lf 1630403) (lf 68726792429645)) (node (node (lf 684626317392527492) (lf 16912769148) (lf 684626317392527492) (lf 684626317392527492)) (lf 127005875364007) (lf 100344827939109294114897932) (lf 139104999932092)) (node (node (lf 83418980840616371454885892) (lf 14362173526) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 16040583343) (lf 136903762043093) (lf 3309867)) (node (lf 101715631349911) (lf 101716973658265) (lf 123709555343520) (lf 3539297))) (node (node (node (lf 2483200005) (lf 117658213859356) (lf 2483200005) (lf 2483200005)) (lf 123705863905425) (lf 125908377182341) (lf 1648378493627121710)) (node (node (lf 17043571204103) (lf 116560312827956) (lf 17043571204103) (lf 17043571204103)) (lf 8560118009301034123428) (lf 14027448519) (lf 3227907)) (node (node (lf 6641530511650192507012) (lf 15772467302) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 11879686289) (lf 137453719216282) (lf 3522871)) (node (lf 10404368998033204142098) (lf 9224227824150620029082) (lf 1044961022799544484) (lf 3244399))) (node (node (node (lf 4764803079) (lf 123155906297886) (lf 4764803079) (lf 4764803079)) (lf 55528894341157) (lf 963883583311200390) (lf 130857723101360)) (node (node (lf 26939175837705) (lf 15772074038) (lf 26939175837705) (lf 26939175837705)) (lf 4094042157) (lf 14027448465) (lf 3244301)) (node (lf 100615582834835) (lf 103915996995749) (lf 121510733455517) (lf 3342663)) (node (lf 103914654638229) (lf 103915996946589) (lf 1071984270166999206) (lf 3441021))) (node (node (node (lf 22541666164743) (lf 14227767331) (lf 22541666164743) (lf 22541666164743)) (lf 8412526040113556504708) (lf 1679555) (lf 16980599003)) (node (node (lf 801725406134829203) (lf 15435874376) (lf 801725406134829203) (lf 801725406134829203)) (lf 15906349229) (lf 120960776315076) (lf 3522845)) (node (lf 7895918115861830975622) (lf 101717107957911) (lf 53332690034775) (lf 3375445)) (node (lf 105014031999119) (lf 12819325111) (lf 136904835916005) (lf 123154966773776)))) (node (node (node (node (lf 1597573) (lf 15771828248) (lf 1597573) (lf 1597573)) (lf 6509830173) (lf 55530505183301) (lf 16980484325)) (node (node (lf 24740957921293) (lf 11274879016) (lf 24740957921293) (lf 24740957921293)) (lf 8486322024707295297670) (lf 14832738501) (lf 16779165886)) (node (node (lf 99516339626131) (lf 125359358771296) (lf 99516339626131) (lf 99516339626131)) (lf 3288719401) (lf 136903762043033) (lf 3244337)) (node (lf 101715631349897) (lf 833265998702641304) (lf 1876069) (lf 3457381))) (node (node (node (lf 9463472261) (lf 10469859356) (lf 9463472261) (lf 9463472261)) (lf 303139) (lf 1630279) (lf 1958095)) (node (node (lf 9961593105863934074886) (lf 126455917625396) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 8560118009301034107016) (lf 13893165199) (lf 3326211)) (node (node (lf 47830433718291) (lf 16644923512) (lf 47830433718291) (lf 47830433718291)) (lf 12550840499) (lf 53332555767885) (lf 3350935)) (node (lf 120409073885339) (lf 68723570860085) (lf 1612349146718330950) (lf 3482023))) (node (node (node (lf 4765048839) (lf 136350046027806) (lf 4765048839) (lf 4765048839)) (lf 88255274414894044026257412) (lf 40136939708425) (lf 2056371)) (node (node (lf 7674638247921714299016) (lf 14228676692) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 7315234853) (lf 15101206673) (lf 3457297)) (node (lf 118208171548823) (lf 846777897163571364) (lf 123709890928797) (lf 3457353)) (node (lf 8117414155484147122316) (lf 851282596235411612) (lf 1908841) (lf 83572547584016))) (node (node (node (lf 40133852209157) (lf 15033172003) (lf 40133852209157) (lf 40133852209157)) (lf 30239321546759) (lf 1925327) (lf 16846119099)) (node (node (lf 46730922074131) (lf 16912449608) (lf 46730922074131) (lf 46730922074131)) (lf 4228259887) (lf 990910679573102740) (lf 3309861)) (node (lf 7896026205551422750854) (lf 105015642742935) (lf 52232641437727) (lf 3539285)) (node (lf 855771900802154638) (lf 12819292319) (lf 16712016101) (lf 138548129792016)))) (node (node (node (node (lf 1335443) (lf 10469269532) (lf 1335443) (lf 1335443)) (lf 88521357631641) (lf 55531042086981) (lf 16980484269)) (node (node (lf 86321394720901) (lf 125355600674856) (lf 86321394720901) (lf 86321394720901)) (lf 10920940892388331929608) (lf 8707854109071898083468) (lf 8389599329)) (node (node (lf 117108525703317) (lf 136354475212896) (lf 117108525703317) (lf 117108525703317)) (lf 3288702993) (lf 136904298930329) (lf 3424565)) (node (lf 7969714099905612644488) (lf 1531963) (lf 1603338648727093284) (lf 3408231))) (node (node (node (lf 11074117765) (lf 10940039198) (lf 11074117765) (lf 11074117765)) (lf 1466531) (lf 47833655336967) (lf 16040911023)) (node (node (lf 113810124972175) (lf 13087719478) (lf 113810124972175) (lf 113810124972175)) (lf 1532077) (lf 53331750412361) (lf 3514795)) (node (lf 30238247673863) (lf 12550824083) (lf 51132995575837) (lf 3473729)) (node (lf 981886983952621714) (lf 4094009373) (lf 13208364209916567142438) (lf 3449251))) (node (node (node (lf 13355786375) (lf 12080021539) (lf 13355786375) (lf 13355786375)) (lf 99517145063557) (lf 99135754491495030974873608) (lf 25233924200)) (node (node (lf 1543675923) (lf 15436636262) (lf 1543675923) (lf 1543675923)) (lf 11879686309) (lf 696339) (lf 3408153)) (node (lf 100615985488019) (lf 846777897163456660) (lf 139103053717709) (lf 3195211)) (node (lf 52228882915351) (lf 1135011022027194524) (lf 66527500755017) (lf 10939924496))) (node (node (node (lf 40134926016521) (lf 15435874339) (lf 40134926016521) (lf 40134926016521)) (lf 56628540137479) (lf 5436448837) (lf 8389369917)) (node (node (lf 29139004497941) (lf 126458065109076) (lf 29139004497941) (lf 29139004497941)) (lf 7449600047) (lf 1540282755446259734) (lf 3408169)) (node (lf 1261025489527685140) (lf 855785096552431766) (lf 6510321745) (lf 3539287)) (node (lf 18144022470673) (lf 516157) (lf 1117020816129425576) (lf 10939990040)))) (node (node (node (node (lf 872488965) (lf 100066027552796) (lf 872488965) (lf 872488965)) (lf 123705863954577) (lf 11953940565911115702276) (lf 130307497500845)) (node (node (lf 112711552868493) (lf 138549740404776) (lf 112711552868493) (lf 112711552868493)) (lf 101716168335497) (lf 7449747535) (lf 211114555015264)) (node (node (lf 99516339626117) (lf 15772450916) (lf 99516339626117) (lf 99516339626117)) (lf 11879702697) (lf 1117015867454554264) (lf 3359031)) (node (lf 7969822190145161560200) (lf 12685107355) (lf 128108474179749) (lf 3178861))) (node (node (node (lf 13221798021) (lf 13087522846) (lf 13221798021) (lf 13221798021)) (lf 55528357437477) (lf 127008023109831) (lf 15906709713)) (node (node (lf 927837190414786694) (lf 123157516910646) (lf 927837190414786694) (lf 927837190414786694)) (lf 1532067) (lf 53331750363153) (lf 3383707)) (node (lf 47832447049751) (lf 169328817643540) (lf 123709890978005) (lf 3178821)) (node (lf 85837127663781805736230924) (lf 68723570810909) (lf 128108608413863) (lf 3187075))) (node (node (node (lf 13355901063) (lf 1597475) (lf 13355901063) (lf 13355901063)) (lf 125905692565637) (lf 647245) (lf 16711876792)) (node (node (lf 188435) (lf 14227767368) (lf 188435) (lf 188435)) (lf 12684992677) (lf 1744981) (lf 3244315)) (node (lf 118208171532423) (lf 170428463505430) (lf 9298167940976811344076) (lf 3342667)) (node (lf 88521357615255) (lf 4228309039) (lf 66527500738601) (lf 13087408144))) (node (node (node (lf 84122371432581) (lf 1925283) (lf 84122371432581) (lf 84122371432581)) (lf 127005338443943) (lf 7315497029) (lf 139105067049149)) (node (node (lf 46732801155093) (lf 138552693194836) (lf 46732801155093) (lf 46732801155093)) (lf 16040468655) (lf 118761685827734) (lf 3522857)) (node (lf 88520954929301) (lf 136901614297269) (lf 123709622460577) (lf 3375457)) (node (lf 2214846489) (lf 499745) (lf 1958123) (lf 13087473688))))) (node (node (node (node (node (lf 1106053) (lf 125354526933016) (lf 1106053) (lf 1106053)) (lf 2214830105) (lf 1859779) (lf 68726792429613)) (node (node (lf 756683911430455428) (lf 98967321215016) (lf 756683911430455428) (lf 756683911430455428)) (lf 127005875298439) (lf 14027432133) (lf 139104060407996)) (node (node (lf 86321931657363) (lf 15772336214) (lf 86321931657363) (lf 86321931657363)) (lf 16040452239) (lf 119311441764505) (lf 3326251)) (node (lf 119307280507017) (lf 136901614280873) (lf 1013430876934635680) (lf 3375461))) (node (node (node (lf 4630683653) (lf 123155772080156) (lf 4630683653) (lf 4630683653)) (lf 725166411895472272) (lf 954875284410613892) (lf 1958119)) (node (node (lf 25840603766799) (lf 117659824472116) (lf 25840603766799) (lf 25840603766799)) (lf 8560081976655523119240) (lf 16040730831) (lf 3252619)) (node (node (lf 1237015) (lf 136354877866086) (lf 1237015) (lf 1237015)) (lf 11879653521) (lf 1810525) (lf 3359035)) (node (lf 87421711769747) (lf 1548349) (lf 1062975421309026468) (lf 3285391))) (node (node (node (lf 4764852231) (lf 125354929586206) (lf 4764852231) (lf 4764852231)) (lf 55528894275589) (lf 1035941177349128326) (lf 130857454665904)) (node (node (lf 82209907429036952849072136) (lf 136351656640566) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 3288702989) (lf 15101206733) (lf 3326221)) (node (lf 118207768879251) (lf 103916265447589) (lf 139103053766813) (lf 3375433)) (node (lf 6936696433977169445004) (lf 139100905971885) (lf 1044962122311188646) (lf 3539325))) (node (node (node (lf 40133852209159) (lf 14228414548) (lf 40133852209159) (lf 40133852209159)) (lf 1368103) (lf 1794253) (lf 16980598971)) (node (node (lf 1220629) (lf 876616) (lf 1220629) (lf 1220629)) (lf 8707709976289488437388) (lf 120960776315028) (lf 3490079)) (node (lf 7896026205551489900690) (lf 105015777091751) (lf 53332690001999) (lf 3391829)) (node (lf 720663361889681550) (lf 12819325087) (lf 16712016103) (lf 125353990062096)))) (node (node (node (node (lf 1204359) (lf 136349643374616) (lf 1204359) (lf 1204359)) (lf 2214797329) (lf 55531042054213) (lf 15906676941)) (node (node (lf 42333143965709) (lf 116559507521576) (lf 42333143965709) (lf 42333143965709)) (lf 1384489) (lf 15906480325) (lf 2048190)) (node (node (lf 117108525670547) (lf 126458870415456) (lf 117108525670547) (lf 117108525670547)) (lf 3288719377) (lf 136904298930389) (lf 3309873)) (node (lf 119309428072601) (lf 1116994424628740248) (lf 59930162274341) (lf 3506533))) (node (node (node (lf 10000343173) (lf 136349911810076) (lf 10000343173) (lf 10000343173)) (lf 319523) (lf 47834058006599) (lf 1958063)) (node (node (lf 87420906365063) (lf 12080472116) (lf 87420906365063) (lf 87420906365063)) (lf 876591) (lf 16040714383) (lf 3350935)) (node (node (lf 17044108140551) (lf 16912449643) (lf 17044108140551) (lf 17044108140551)) (lf 12148170899) (lf 68725987057749) (lf 3375425)) (node (lf 837756402579759250) (lf 4094074925) (lf 1612349146718330918) (lf 3252619))) (node (node (node (lf 79187223900077411688054791) (lf 138549069316126) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 99517413531813) (lf 57729259986953) (lf 1859763)) (node (node (lf 7674638256168252850316) (lf 14362894422) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 7315365933) (lf 1008921229322190992) (lf 3277077)) (node (lf 100615582834823) (lf 846777897163571348) (lf 139103322218701) (lf 3490121)) (node (lf 8117414157133615890572) (lf 1135011022429913260) (lf 66527500755045) (lf 85771570872336))) (node (node (node (lf 40134925950981) (lf 15033720928) (lf 40134925950981) (lf 40134925950981)) (lf 56628540153895) (lf 1794243) (lf 2072701)) (node (node (lf 29139004465171) (lf 117661971955796) (lf 29139004465171) (lf 29139004465171)) (lf 3288719375) (lf 1761367) (lf 3227943)) (node (lf 1253401) (lf 855785096552530086) (lf 12913148743045081579550) (lf 3359063)) (node (lf 855771350710796430) (lf 12819226783) (lf 15638241449) (lf 85772107743256)))) (node (node (node (node (lf 1597587) (lf 10940022812) (lf 1597587) (lf 1597587)) (lf 88521357631633) (lf 55531042021381) (lf 15906480301)) (node (node (lf 95117487743109) (lf 126455112319016) (lf 95117487743109) (lf 95117487743109)) (lf 10920940892388331913224) (lf 1695823) (lf 1024121)) (node (node (lf 99516071190661) (lf 138553498501216) (lf 99516071190661) (lf 99516071190661)) (lf 3288670225) (lf 1008925627905638552) (lf 3473717)) (node (lf 7969822190145161576596) (lf 4228358203) (lf 13134568226422339960868) (lf 3457383))) (node (node (node (lf 13221601413) (lf 92369580261406) (lf 13221601413) (lf 13221601413)) (lf 1859747) (lf 56629748359175) (lf 16040714415)) (node (node (lf 113811198713999) (lf 12214403126) (lf 113811198713999) (lf 113811198713999)) (lf 1925293) (lf 44535523123217) (lf 3522821)) (node (lf 47830433718279) (lf 6863008549520194945170) (lf 68725718556701) (lf 3506497)) (node (lf 1286173) (lf 8389107741) (lf 1612349146650951718) (lf 3473785))) (node (node (node (lf 11208351879) (lf 12080930868) (lf 11208351879) (lf 11208351879)) (lf 125906229469349) (lf 12101532526851584983048) (lf 136904835801273)) (node (node (lf 1812111379) (lf 1597547) (lf 1812111379) (lf 1812111379)) (lf 12685025453) (lf 745559) (lf 3473689)) (node (lf 118208171532435) (lf 1499191) (lf 121510330736797) (lf 3244363)) (node (lf 52231030431759) (lf 1564735) (lf 66527500754985) (lf 92368640737296))) (node (node (node (lf 40134926082057) (lf 15436374118) (lf 40134926082057) (lf 40134926082057)) (lf 88858040197222780681601030) (lf 6241787981) (lf 68726792364093)) (node (node (lf 46731190542357) (lf 14227955796) (lf 46731190542357) (lf 46731190542357)) (lf 7449468943) (lf 119311441649815) (lf 3424553)) (node (lf 1261021641035644936) (lf 855784546461073558) (lf 12986944728738600452128) (lf 3277149)) (node (lf 2214846493) (lf 4228259873) (lf 893035) (lf 92369177608216)))) (node (node (node (node (lf 1409359877) (lf 13087506460) (lf 1409359877) (lf 1409359877)) (lf 88521223381137) (lf 125908377247941) (lf 139104127393965)) (node (node (lf 95118293049477) (lf 100067638165556) (lf 95118293049477) (lf 95118293049477)) (lf 101716705222821) (lf 7449731143) (lf 3162371)) (node (node (lf 117108525670533) (lf 136354743648356) (lf 117108525670533) (lf 117108525670533)) (lf 11879702673) (lf 778331) (lf 3408183)) (node (lf 17044376608787) (lf 16845873339) (lf 130307497435301) (lf 3244397))) (node (node (node (lf 1105927) (lf 10603790366) (lf 1105927) (lf 1105927)) (lf 29139809902597) (lf 118211393151111) (lf 130857723298000)) (node (node (lf 927837191354310790) (lf 125356540198966) (lf 927837191354310790) (lf 927837191354310790)) (lf 1053944579064430754) (lf 12396644407632502292496) (lf 3457287)) (node (lf 47832446984199) (lf 169328347742228) (lf 139103322218715) (lf 3227973)) (node (lf 88521223397525) (lf 103916399665309) (lf 127008828350631) (lf 3219847))) (node (node (node (lf 13356032135) (lf 1597603) (lf 13356032135) (lf 13356032135)) (lf 125906229436549) (lf 745549) (lf 136904768684216)) (node (node (lf 10134659219) (lf 14362001480) (lf 10134659219) (lf 10134659219)) (lf 11611185293) (lf 1531274456545656852) (lf 3391773)) (node (lf 118209782210711) (lf 170427993604118) (lf 8265136760400524181660) (lf 3391821)) (node (lf 105014166282395) (lf 4228309023) (lf 57731139051561) (lf 9664266256))) (node (node (node (lf 92918464454789) (lf 16643981347) (lf 92918464454789) (lf 92918464454789)) (lf 100616656707719) (lf 5167947789) (lf 139104127525053)) (node (node (lf 29139004465157) (lf 123159664394326) (lf 29139004465157) (lf 29139004465157)) (lf 12819226791) (lf 118761685827734) (lf 3162411)) (node (lf 101715094462613) (lf 101717107875993) (lf 123709823844560) (lf 3408225)) (node (lf 53328528793625) (lf 401441) (lf 1925347) (lf 10201137176))))) (node (node (node (node (node (lf 1204357) (lf 126454038577176) (lf 1204357) (lf 1204357)) (lf 53328528777241) (lf 1613893) (lf 13429720636300764741676)) (node (node (lf 756688309476966532) (lf 100066832859176) (lf 756688309476966532) (lf 756688309476966532)) (lf 6715398561535624495238) (lf 14832771277) (lf 16846282943)) (node (node (lf 99516071190675) (lf 136353804124246) (lf 99516071190675) (lf 99516071190675)) (lf 8781505959783715618958) (lf 136904298930391) (lf 3391789)) (node (lf 101715631349909) (lf 136901614280857) (lf 15504023779) (lf 3391845))) (node (node (node (lf 4630814725) (lf 125354795368476) (lf 4630814725) (lf 4630814725)) (lf 1008894837821505688) (lf 1026932878448541828) (lf 16040911055)) (node (node (lf 43432789811215) (lf 123157382692916) (lf 43432789811215) (lf 43432789811215)) (lf 8560118005452542083208) (lf 14027448463) (lf 3260675)) (node (node (lf 17044108140563) (lf 138553901154406) (lf 17044108140563) (lf 17044108140563)) (lf 797232803100295312) (lf 53332555817045) (lf 3391803)) (node (lf 102815008792731) (lf 4094124085) (lf 1062977070777794724) (lf 3309935))) (node (node (node (lf 2617434119) (lf 126454441230366) (lf 2617434119) (lf 2617434119)) (lf 88253503491431971867082756) (lf 1035945575395639430) (lf 129757943038128)) (node (node (lf 6493974569610265067656) (lf 138550679928886) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 7315267629) (lf 123709085556881) (lf 3293455)) (node (lf 87421443301511) (lf 103916265447573) (lf 123709890928845) (lf 3408201)) (node (lf 8117288054694580748428) (lf 139100905971869) (lf 1071984270166769830) (lf 3383707))) (node (node (node (lf 40134925950983) (lf 14362001443) (lf 40134925950983) (lf 40134925950983)) (lf 30239724216359) (lf 1695939) (lf 2056411)) (node (node (lf 15944596496403) (lf 1925192) (lf 15944596496403) (lf 15944596496403)) (lf 1433647) (lf 118761551593620) (lf 3178789)) (node (lf 7896026202252887867526) (lf 105015777091735) (lf 53332690001951) (lf 3473749)) (node (lf 855771900802187414) (lf 105015642808479) (lf 15638257833) (lf 126453501706256)))) (node (node (node (node (lf 1335431) (lf 138548666662936) (lf 1335431) (lf 1335431)) (lf 6509830169) (lf 46734143692805) (lf 15906676909)) (node (node (lf 9887797121270329483268) (lf 117659019165736) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 10920940892388331929636) (lf 13758931085) (lf 1949886)) (node (node (lf 117110136283283) (lf 15033262176) (lf 117110136283283) (lf 117110136283283)) (lf 3288703017) (lf 123709622493337) (lf 3375413)) (node (lf 119309428007049) (lf 1116994424628641944) (lf 1603340847951945796) (lf 3539301))) (node (node (node (lf 11074084997) (lf 138548935098396) (lf 11074084997) (lf 11074084997)) (lf 1351843) (lf 56630151028807) (lf 16040714415)) (node (node (lf 113809185431687) (lf 136351522422836) (lf 113809185431687) (lf 113809185431687)) (lf 10994736881380318609442) (lf 1071971074416623758) (lf 3416479)) (node (node (lf 30238650343447) (lf 16913358972) (lf 30238650343447) (lf 30238650343447)) (lf 12550856883) (lf 53332555767837) (lf 3408193)) (node (lf 981886983952629915) (lf 4094074909) (lf 13208364209916567142438) (lf 3375481))) (node (node (node (lf 10134560903) (lf 11274616867) (lf 10134560903) (lf 10134560903)) (lf 95119098552453) (lf 12101532530700077023300) (lf 16779067570)) (node (node (lf 7674638256168252850312) (lf 15033983072) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 7315234829) (lf 712789) (lf 3277079)) (node (lf 118207768879239) (lf 828761849185206420) (lf 123709890863261) (lf 3539273)) (node (lf 1302559) (lf 1135011022429913244) (lf 57731273498697) (lf 86871082516496))) (node (node (node (lf 22541666230281) (lf 15301640227) (lf 22541666230281) (lf 22541666230281)) (lf 56627600613383) (lf 1053962173398220994) (lf 8389501021)) (node (node (lf 46732801122323) (lf 123159530176596) (lf 46732801122323) (lf 46732801122323)) (lf 7449485359) (lf 6376054855) (lf 3309863)) (node (lf 18143619768341) (lf 855785096552530070) (lf 1843297) (lf 3473751)) (node (lf 1318945) (lf 860289795624386718) (lf 136904835899561) (lf 86871619387416)))) (node (node (node (node (lf 873787397950718084) (lf 92369446043676) (lf 873787397950718084) (lf 873787397950718084)) (lf 123705863954589) (lf 11953868503918762827780) (lf 139104127590605)) (node (node (lf 95118293082253) (lf 11275165736) (lf 95118293082253) (lf 95118293082253)) (lf 101716168335525) (lf 5436465223) (lf 1024097)) (node (node (lf 117108257235077) (lf 126459138850916) (lf 117108257235077) (lf 117108257235077)) (lf 11215841098488869093392) (lf 1117012018962530456) (lf 3506485)) (node (lf 7969822186296669536392) (lf 1414164371881811994) (lf 130307766132933) (lf 3506535))) (node (node (node (lf 11074183301) (lf 98966650126366) (lf 11074183301) (lf 11074183301)) (lf 1351717) (lf 56630687883271) (lf 16040960233)) (node (node (lf 113810124955783) (lf 116560447045686) (lf 113810124955783) (lf 113810124955783)) (lf 1433763) (lf 53331750395977) (lf 3547567)) (node (lf 47832447000599) (lf 1482805) (lf 68725718491165) (lf 3522881)) (node (lf 33537051025429) (lf 33538661785629) (lf 128108608643271) (lf 3506553))) (node (node (node (lf 13355835527) (lf 12214255651) (lf 13355835527) (lf 13355835527)) (lf 99517413499013) (lf 12101532530700077023240) (lf 16712007896)) (node (node (lf 172051) (lf 16644595832) (lf 172051) (lf 172051)) (lf 11879686285) (lf 712723) (lf 3490073)) (node (lf 118209782145171) (lf 34638307581975) (lf 139103053717661) (lf 3260747)) (node (lf 86441664369572614550798358) (lf 4228341815) (lf 57731273269289) (lf 98965710602256))) (node (node (node (lf 92918464454791) (lf 1925155) (lf 92918464454791) (lf 92918464454791)) (lf 100617059377319) (lf 7315529805) (lf 1711436585126035516)) (node (node (lf 29138736029701) (lf 15772319828) (lf 29138736029701) (lf 29138736029701)) (lf 11879702695) (lf 14497276102) (lf 3457321)) (node (lf 1261025489527685128) (lf 101717107974313) (lf 123709890961617) (lf 3211615)) (node (lf 53328528793629) (lf 516145) (lf 909419) (lf 98966247473176)))) (node (node (node (node (lf 2483101701) (lf 10469572636) (lf 2483101701) (lf 2483101701)) (lf 123705863938201) (lf 117111747289221) (lf 9298226494919463764140)) (node (node (lf 112710479093893) (lf 13087703092) (lf 112710479093893) (lf 112710479093893)) (lf 128105521160357) (lf 5302181903) (lf 3187075)) (node (node (lf 117110136348821) (lf 138553766936676) (lf 117110136348821) (lf 117110136348821)) (lf 97318390276241) (lf 16846135515) (lf 3473719)) (node (lf 32437673631771) (lf 12819325107) (lf 1062977070778040516) (lf 3342701))) (node (node (node (lf 1543577607) (lf 116558836432926) (lf 1543577607) (lf 1543577607)) (lf 55528894308389) (lf 127007486173319) (lf 130857723297968)) (node (node (lf 1187857) (lf 126456051843126) (lf 1187857) (lf 1187857)) (lf 1417261) (lf 15101206735) (lf 3178765)) (node (lf 84023517546408279781031942) (lf 1387141674136010772) (lf 123709890977949) (lf 3293509)) (node (lf 103914654638235) (lf 139100906021045) (lf 131407143297191) (lf 3391869))) (node (node (node (lf 1122313) (lf 589859) (lf 1122313) (lf 1122313)) (lf 6641602578041397330052) (lf 1486246157188972620) (lf 136904768684216)) (node (node (lf 10403094675) (lf 15033172040) (lf 10403094675) (lf 10403094675)) (lf 15906218149) (lf 121510599237829) (lf 3440925)) (node (lf 118209782145159) (lf 1396149973036613654) (lf 9298167940976811278492) (lf 3178833)) (node (lf 105014166282391) (lf 4228243487) (lf 66527500509225) (lf 116557896908816))) (node (node (node (lf 92919001325701) (lf 16644333688) (lf 92919001325701) (lf 92919001325701)) (lf 127005875314855) (lf 7315628109) (lf 139105000063196)) (node (node (lf 46732801187861) (lf 125358687682646) (lf 46732801187861) (lf 46732801187861)) (lf 11745419407) (lf 14430027926) (lf 3195179)) (node (lf 119307280507029) (lf 136901614297257) (lf 123709823844512) (lf 3440993)) (node (lf 2214846481) (lf 1441185969645944864) (lf 2056427) (lf 116558433779736))))) (node (node (node (node (node (lf 1335429) (lf 10201423896) (lf 1335429) (lf 1335429)) (lf 2214830097) (lf 46734412161093) (lf 13429788191944845393964)) (node (node (lf 15944059559941) (lf 13087604776) (lf 15944059559941) (lf 15944059559941)) (lf 8486285992611741450374) (lf 15906513101) (lf 2048238)) (node (node (lf 117108257235091) (lf 138552827412566) (lf 117108257235091) (lf 117108257235091)) (lf 1450033) (lf 123709622509721) (lf 3211569)) (node (lf 119307817394325) (lf 136901614182553) (lf 8634112179769926238370) (lf 3424613))) (node (node (node (lf 78582687194285503361908741) (lf 126454307012636) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 1335331) (lf 1026937276495052932) (lf 16040911023)) (node (node (lf 43433863667727) (lf 125356405981236) (lf 43433863667727) (lf 43433863667727)) (lf 8560118009301034123400) (lf 16040714439) (lf 3293443)) (node (node (lf 30238247673875) (lf 16643981419) (lf 30238247673875) (lf 30238247673875)) (lf 12282405043) (lf 68725718605909) (lf 3522875)) (node (lf 120407194837147) (lf 8389107771) (lf 1892455) (lf 3342703))) (node (node (node (lf 4764917767) (lf 10604077086) (lf 4764917767) (lf 4764917767)) (lf 88255274378863047984037892) (lf 44535120453701) (lf 2056419)) (node (node (lf 7674566190327676371080) (lf 1597512) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 4094009381) (lf 14027432081) (lf 3408145)) (node (lf 100615985504407) (lf 103915996881045) (lf 139103322218709) (lf 3424585)) (node (lf 8117414157133615939732) (lf 139100905906333) (lf 1071983720075411622) (lf 3244417))) (node (node (node (lf 22541666164741) (lf 14362632278) (lf 22541666164741) (lf 22541666164741)) (lf 56628003282983) (lf 1794255) (lf 2056379)) (node (node (lf 29138736029715) (lf 16643981384) (lf 29138736029715) (lf 29138736029715)) (lf 3288719399) (lf 120960574849172) (lf 3227941)) (node (lf 7896026205551489900678) (lf 101717107859607) (lf 52232909938719) (lf 3490133)) (node (lf 855771900802187406) (lf 12819292335) (lf 136904835915945) (lf 136349106503696)))) (node (node (node (node (lf 1597575) (lf 86871887822876) (lf 1597575) (lf 1597575)) (lf 6509830161) (lf 55530236715013) (lf 16980484301)) (node (node (lf 9887797121271134814221) (lf 123156577386536) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 10920940888539839889416) (lf 15906611405) (lf 16779165886)) (node (node (lf 99516339658901) (lf 15772418144) (lf 99516339658901) (lf 99516339658901)) (lf 26941055115281) (lf 136903762026649) (lf 3391797)) (node (lf 6789122479188201341064) (lf 1116994424494424216) (lf 1603340847951945764) (lf 3359079))) (node (node (node (lf 13221568645) (lf 10603487262) (lf 13221568645) (lf 13221568645)) (lf 1368227) (lf 56630687899719) (lf 16040911055)) (node (node (lf 96217938927759) (lf 138550545711156) (lf 96217938927759) (lf 96217938927759)) (lf 1433773) (lf 1712209) (lf 3482023)) (node (node (lf 47830836387863) (lf 138555109113976) (lf 47830836387863) (lf 47830836387863)) (lf 12282388627) (lf 68725718556749) (lf 3440961)) (node (lf 981886983818403986) (lf 8389107765) (lf 1612345848116068390) (lf 3408249))) (node (node (node (lf 11208302727) (lf 11275624488) (lf 11208302727) (lf 11208302727)) (lf 125905692598437) (lf 12101424440460528091144) (lf 2039929)) (node (node (lf 7674638256168252833928) (lf 15302418532) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 90673421238059478307602444) (lf 745557) (lf 3375385)) (node (lf 118209782161559) (lf 846776247694688404) (lf 139103322218653) (lf 3162443)) (node (lf 34636696870935) (lf 1135011022429847708) (lf 57731273498665) (lf 9663963152))) (node (node (node (lf 40133852274697) (lf 15302156388) (lf 40133852274697) (lf 40133852274697)) (lf 56628540203047) (lf 1679437) (lf 8389500989)) (node (node (lf 15944596496389) (lf 125358553464916) (lf 15944596496389) (lf 15944596496389)) (lf 7449468967) (lf 6376054807) (lf 3375401)) (node (lf 10330320810210796666888) (lf 828762948696850582) (lf 6510338129) (lf 3490135)) (node (lf 18144022470681) (lf 4228358193) (lf 16712016041) (lf 10200834072)))) (node (node (node (node (lf 1089541) (lf 98966515908636) (lf 1089541) (lf 1089541)) (lf 123705863954585) (lf 11953940561512800755716) (lf 139104127590573)) (node (node (lf 112710479126669) (lf 136350717116456) (lf 112710479126669) (lf 112710479126669)) (lf 101716705222823) (lf 6376005711) (lf 991329)) (node (node (lf 117110136316053) (lf 15301697636) (lf 117110136316053) (lf 117110136316053)) (lf 97318524493969) (lf 1117015867454570648) (lf 3522869)) (node (lf 7969822190145161576584) (lf 12819341499) (lf 130307766132901) (lf 3539303))) (node (node (node (lf 13221666949) (lf 100066161770526) (lf 13221666949) (lf 13221666949)) (lf 29140078370853) (lf 12027736550504854511622) (lf 16040927441)) (node (node (lf 113811198828687) (lf 117659958689846) (lf 113811198828687) (lf 113811198828687)) (lf 1532079) (lf 44535388905489) (lf 3358983)) (node (lf 47832446984211) (lf 169328817643556) (lf 105181121531399715726917660) (lf 3547567)) (node (lf 85837127663781805736280084) (lf 68723570810925) (lf 131407277777095) (lf 3539321))) (node (node (node (lf 11208417415) (lf 12215148598) (lf 11208417415) (lf 11208417415)) (lf 125906229502117) (lf 12101532530700077006856) (lf 16712007864)) (node (node (lf 1812127763) (lf 16913031292) (lf 1812127763) (lf 1812127763)) (lf 15906250925) (lf 745491) (lf 3522841)) (node (lf 100615985488007) (lf 170428463505446) (lf 139103053652125) (lf 3293515)) (node (lf 86441664369572614550765582) (lf 4228341791) (lf 66527500738633) (lf 100065222246416))) (node (node (node (lf 92919001325703) (lf 1335403) (lf 92919001325703) (lf 92919001325703)) (lf 96218610196615) (lf 5436448781) (lf 139105067180221)) (node (node (lf 46730922074117) (lf 136353669906516) (lf 46730922074117) (lf 46730922074117)) (lf 12819243183) (lf 14497276054) (lf 3506473)) (node (lf 1261025489527668744) (lf 101717107974297) (lf 123709890896033) (lf 3318163)) (node (lf 18144022437905) (lf 499761) (lf 1941739) (lf 100065759117336)))) (node (node (node (node (lf 4630585349) (lf 116558702215196) (lf 4630585349) (lf 4630585349)) (lf 123705863938193) (lf 125907840311429) (lf 1957999)) (node (node (lf 112711552966797) (lf 12080185396) (lf 112711552966797) (lf 112711552966797)) (lf 6789194545579406164104) (lf 7449862223) (lf 3195139)) (node (node (lf 117110136283269) (lf 15435915366) (lf 117110136283269) (lf 117110136283269)) (lf 11879686313) (lf 14832853147) (lf 3506487)) (node (lf 50029859676187) (lf 12819325083) (lf 1062977070778040484) (lf 3211631))) (node (node (node (lf 2617319431) (lf 117658348077086) (lf 2617319431) (lf 2617319431)) (lf 55528088969221) (lf 127008023044231) (lf 1071986469257216176)) (node (node (lf 26939175854089) (lf 12214689846) (lf 26939175854089) (lf 26939175854089)) (lf 3288703013) (lf 123709085573265) (lf 3195149)) (node (lf 87421443301523) (lf 1387141674136010772) (lf 139103053766869) (lf 3342661)) (node (lf 121508719730843) (lf 139100906021021) (lf 1071984270166999238) (lf 3416479))) (node (node (node (lf 40133315338247) (lf 1335368) (lf 40133315338247) (lf 40133315338247)) (lf 8412490009117514285188) (lf 1695949) (lf 2072827)) (node (node (lf 10403111059) (lf 15301640264) (lf 10403111059) (lf 10403111059)) (lf 12684992653) (lf 121510599237781) (lf 3490077)) (node (lf 6715326495144419672198) (lf 105015777091763) (lf 9298154428528259072156) (lf 3211601)) (node (lf 105014032031895) (lf 105015911309471) (lf 15638257893) (lf 117657408552976))) (node (node (node (lf 92919001391241) (lf 16912449571) (lf 92919001391241) (lf 92919001391241)) (lf 100617059360903) (lf 7315496973) (lf 139105000063164)) (node (node (lf 46732801122309) (lf 126458199326806) (lf 46732801122309) (lf 46732801122309)) (lf 16040452263) (lf 123709622509781) (lf 3244331)) (node (lf 88520954929289) (lf 136901614297241) (lf 123709823778976) (lf 3514795)) (node (lf 6509830175) (lf 1614019) (lf 1941613) (lf 117657945423896))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xd42498c5551055 0x24ce08c82550782 0xd4249ac32706d9 0x70a49bc11904a2) (w 0x1e1249cc2d905b6 0x1dac278493b8f7e 0x5d449ec6cf0d72 0xce24a0c565127f)) (q (w 0x1f143b5494381f2 0x1abc3c985ae8ed7 0x175413584f10eda 0x1f1438c46af885e) (w 0xd644a3c6cf128b 0x252e07c894982e2 0x17023dec7bf0f79 0xdc212494d8c96))) (q (q (w 0x19f427084e30c12 0x3740d5494f8cc2 0xe640d840dd8376 0xd620ddc1c50396) (w 0x197c33e49518272 0x25560a484f692a7 0x255e0d181090385 0xeb44acc0f10671)) (q (w 0xbec1b1828892b7 0x257e4a988ae92bb 0x23624b0c217032d 0x258e3fd88e70a1e) (w 0x138a36dc7bf0db5 0x1ec436e4965822e 0x1efc39646dd8e22 0x25a6304895292cf)))) (q (q (q (w 0x225a4b5c65f0d01 0x1a024b6c381070a 0xaea4b7c65f0786 0x143446c497187d6) (w 0x1ec4388497391ba 0x1e4c3d4876c8e23 0x25d64a2870c8edb 0x1d8a4bbc3e906d9)) (q (w 0x18242ce49798f7e 0x6e436e833c92f7 0xff44b3870e8dbb 0x220c1c388ac92cf) (w 0x197c33f496d92da 0x25fe2e5890892fb 0xcfa4c0c9450e55 0x1c461fe872f0e22))) (q (q (w 0x207a4c1c24b0575 0xd5a4c2c817022e 0x182434149878e32 0x1ac635886de9313) (w 0x1b7e47c8117115d 0x117438087770ead 0x18ac15d498b855a 0x9ec1b7498d8bf2)) (q (w 0x434195834a931f 0x264e08680149323 0x18f24cac24b06a1 0x1c0a4cbc6090c56) (w 0x1eba381c2ad0d56 0x1a024ccc70f0f7e 0x444450499b878a 0x138a4c2c985021e))))) (q (q (q (q (w 0xb4415d499d8aaa 0x26863df870e933f 0x235643e88d50029 0x268e44a837b117d) (w 0x26962ab860f0d05 0x1d9c4d3c77f0e29 0x1e243d487649353 0x26b61e2834a9357)) (q (w 0x1d9a4d7c3e10575 0xe0c32b47678efe 0x8b411782a49363 0x26d62ff86829367) (w 0x85c4dbc5470af9 0x26ee3e2878e9373 0x26fe2d789bd8f06 0x15ea4e0c6610a41))) (q (q (w 0x1c0415649c38a96 0x27162a3896a8e03 0x24424e3c2170b01 0x15f24e4c88f070e) (w 0x153c4cd49cb8a3e 0x20c441c8014939b 0x8c41b788569073 0xc9c4d649cf845e)) (q (w 0x1f063d887c0935b 0x241a4c9c11f1325 0xe1445049d18d2a 0xde43fb49d38ffa) (w 0xe1444d49d58fea 0x23e24eac9d506fe 0x1efc37849d78d2a 0x1ec439749d98e1e)))) (q (q (q (w 0x19a432649db8de6 0x27760ff87ec8cd3 0x1a1a3a3c7b10e8d 0x1a5440689df8cbe) (w 0x278e03887c893c3 0x1bfc4f2c7ab0d41 0xf0c15d49e78002 0x1bce3d886f293d3)) (q (w 0x1d4a3d8c3bd13d1 0x279622e800113ca 0xd324c1c9830699 0x16f44f049e9864e) (w 0x1d8c3df874493c3 0x69c2a185208ec7 0x27b619482ba93d7 0xcc619886630c99))) (q (q (w 0xaea4f7c097018d 0x16424f8c3bf078e 0x1aac35449f3847a 0x1aae19580e08d53) (w 0x117435e87b90e9d 0x1ab43c2858c93eb 0x1dbe3bf876e8d5b 0x8f414647858e3e)) (q (w 0x27e619682ba93ef 0x1fdc3fa89d51269 0x27f6330864c93f7 0x27fe11e85db0b21) (w 0x250a500c6951019 0x184c2364a03875e 0x1004321863d0942 0x190c16b863a940b)))))) (q (q (q (q (q (w 0x28262808654940f 0x13c2505c0950191 0x281c30e47858f0a 0xa5c1424a0d8c76) (w 0x199c15d4a0f85ea 0x250609789409423 0x1bdc509c77f0e95 0x1b5e35a86d6942b)) (q (w 0x3cc40b4a1782ee 0x1a8c35080009433 0x1a8e35c89868d43 0x18f432184870c39) (w 0x1cc1068176930f 0x28762ed84529437 0x287250fc1a503c9 0x102c4534a1d80e6))) (q (q (w 0x102c4594a21913e 0xc9c1a44a239176 0x1be635a86f8944b 0x52390c6b50e41) (w 0xd2c49b8a278656 0x28ae07c833a9453 0xab235ac6b50e2d 0xde44f4471793ce)) (q (w 0x1bfe37f82ac93cf 0x1172516c07308a5 0xeec15d47538ea6 0xe0c5148a2f8782) (w 0xd2c1288a269453 0xe6c4c14a2786a2 0xd3a4c1c5fd0c92 0x28c61e2899b0c92)))) (q (q (q (w 0x1994519c1a70a41 0x28de2de89de946b 0x281451cc6650d0d 0xd8c1428297130e) (w 0x24b432b868d05f6 0x16e402d822f146e 0x18642cf42978b7a 0x199c14a846d0576)) (q (w 0xd8c34382850cca 0x100432b868d05f6 0x16e4496805b045e 0xa5621c85bb0b7a) (w 0x1c3e38787bf0da1 0x277c14a498782ee 0x1d1214ac5bd052e 0x1a5414a42979276))) (q (q (w 0x28ee49d86f0852b 0xd2a51ec0350695 0x1ea43a44a3f85b2 0x2862520c6d30e93) (w 0xde45124a1981f2 0x1cc03787d29487 0x291e1bc8934948b 0x1b42524c6170b3d)) (q (w 0x1a6c0004a4b92f2 0xde432b469b8d3a 0x1bd63d486f48d3b 0x144c32a4a4d8da6) (w 0x13642dc856d149f 0x17f45084295852a 0x29461148a2a9423 0x28a61178a290509))))) (q (q (q (q (w 0x2502529c13102e9 0x38c0b8494183f6 0x295e1ed835c94ab 0x283a52cc65f0d11) (w 0x4bc41b4a0f845e 0x2976034817694b7 0x100432184a10881 0x113e202844e94bf)) (q (w 0xcac273802f0029 0x92c169834d0552 0x1932530c993144e 0x28a42ae8a6113da) (w 0x110422f846708d2 0x289c32d89830a02 0x16e413e82790706 0x8bc02d89930b76))) (q (q (w 0x1a5444c45bb8802 0x264e21085a08cb7 0x231238cc71906b5 0x16e450449ed8d2a) (w 0x16f42dc8a5e944f 0x289e51382f500b6 0x16ec513869d0509 0x16e402d822f0ada)) (q (w 0xe6c1e745bb946e 0x16ec4eb4a2785c2 0x5da2ddca37052a 0x176c1474a2981ea) (w 0x1ae438c4a5f847a 0x28dc14a89d68d73 0x298604a80ca852b 0x269e36a89a70671)))) (q (q (q (w 0x20ea520ca4102e9 0xc840654a63825e 0x20ec039883294cb 0x29a6197864c94cf) (w 0x1fa2535c3e30d1d 0x5d4416806f1416 0x1c3414c820d12b6 0x1f1415d82850d9e)) (q (w 0x1a3438c866705f6 0x231450781350d0e 0xa66483822f04c6 0xa641b1c3630d19) (w 0x1a5432b88af11d2 0x11a425084a90872 0x27842de85b900b6 0x110214cc5bb146e))) (q (q (w 0xa5414c84011412 0x190a14ac5b900b6 0xdfc2208a0f0942 0x100432a86570a12) (w 0xa542de85b900b6 0xa663e286ee852b 0x19722ddc3130fd1 0xf6c1ab4719870e)) (q (w 0x282e17e80c493c3 0x29aa1e5c3990795 0xbf405c4a378cce 0x29ae16c83ce8173) (w 0xf361e682b107a1 0x1a321e8c50f0ca9 0x16c117828505f6 0x19945028a1094db))))))) (q (q (q (q (q (q (w 0xce2537c22f0bfa 0x29bc3434a7192ea 0x29b413c805b141e 0x1952507c5b90b7a) (w 0xd8c5074a6d8a0a 0xd8e2dc86570b7a 0x16e62d0848b0b3d 0x102c1488a1508a5)) (q (w 0xbf405d45bd80e6 0x28565268176941f 0x582537c0730521 0x2062539c011001a) (w 0x142c32c4a7581e6 0x29e6282865894ef 0x33253dc64b0b45 0x67c4c54a7d815e))) (q (q (w 0x292c0b74a7f833a 0x2a062f1865682df 0x2a0e002800302c1 0x1e1a3b1c76308ad) (w 0x28f452147878f82 0x102c2c847c1864e 0x2a160aa88d4947b 0x2a1e039806d0fb5)) (q (w 0x1d2e3a5877f0f29 0xac4194825f0691 0x16402d836e9513 0x2a3614b84529517) (w 0x6ba547c5850b81 0x13c0cb4a918a3e 0x3f41dc833c9527 0x2a5e3bf878a952b)))) (q (q (q (w 0x19fa54cc19f036d 0x1ea43c94a9b8bfe 0x2a7625e85808f27 0x1e3a54fc53d0af9) (w 0x52c14342998532 0xdac1b6822f05ea 0x2a860518a7e8f1f 0x66c05080a30e2d)) (q (w 0x7c40ea81d7033a 0x2a8e21485c68147 0x2a52552c61f0d0d 0x1ea43c44a958e26) (w 0x65c01581928f13 0xd2c1cb8a6a954f 0x2bc1824a6b869a 0x2aa6140836a860b))) (q (q (w 0x13da0d2c1a50741 0x174c4704aab89fe 0x182433f4aad8bba 0x2ac62838196955f) (w 0x23c4559c4cd11fd 0x267e17b899e956b 0xd2255bc11709c9 0x192c1a64ab98c96)) (q (w 0x1aa635480009577 0x115a16bc2d70b45 0xa0c1b74abd80e2 0x2b0605781e8957f) (w 0xdac3158623050d 0xf9c4d74ac38d12 0x2b1615b83ce935f 0xdaa563c25b0699))))) (q (q (q (q (w 0x197c1f3868905fe 0x24d417d836e9593 0x2b2415d4acb864e 0xaea566c3c3077a) (w 0xd32567c6631596 0xc0b44a3f947e 0xe6c3264169800a 0x1cd639b873495a3)) (q (w 0x16ba569c9af1269 0xc9c5664ad5885e 0x2a5e54b86d4959b 0x3120b7c16f09b5) (w 0x58a56bc04f00a6 0xdaa0b1c1670016 0x144432c416780ae 0x2b6e2a384e295b3))) (q (q (w 0x139256ec5850b7d 0xecc40c4adf805e 0x18ac5084ae1918a 0x209a571c68d0d16) (w 0x2072572c9250766 0x1a2a573c8e90766 0x51c4bb4ae987a6 0x25c45714aeb864e)) (q (w 0x168a4b8c623146e 0xf8c3454aed8c8e 0x2472577ca110576 0x97a578c8e90816) (w 0x283a579c03105b6 0x14c05c4a0f80a6 0x2bce1168af28173 0x110a199c2310665)))) (q (q (q (w 0x100c2c344438802 0x110620084408b0f 0x1092211c3ff0845 0xffc213442587fe) (w 0xa161178284884f 0xa1a144c22f0511 0x10042224287845e 0x17de2fb861c888b)) (q (w 0x97212fc22d04bd 0x8b4130425d845a 0x1876117895c84c3 0x2baa4aec677144d) (w 0x140c55b4a2786ee 0x267e116899e956f 0x1812303c5f30c0d 0x8ac13946058be6))) (q (q (w 0x916114824484e7 0x91a310c5f50c41 0x8a412442478452 0x1f061bc87c08493) (w 0x295a575c5cd15a9 0xacc5024a578272 0x281615c8a888567 0x16f24a7c46b129d)) (q (w 0x1a9c00045bd8bb6 0x1a7e34f80008d4f 0x9a000c6a50001 0x1adc02540278d66) (w 0x12e35d804a8d4b 0xab2359c6fb0559 0x1c1416742ad8dfa 0x1ade3918394859f)))))) (q (q (q (q (q (w 0xe5235dc7250729 0x1d3c22e43958e4e 0x1bf63a8845c8df7 0x1172382c75508b9) (w 0x1d6422e47238eae 0x12063ad848088bb 0x1ada352c7c50d49 0x1efc16746b78f8a)) (q (w 0x1aee3df86ba859f 0x1b22240c7bf0901 0x1ea402546c98f52 0x1b563bf86d48097) (w 0x1b82371c77f0dc5 0x1cdc01346e18e6e 0xe5639b8394804f 0x1bea359c7b90d65))) (q (q (w 0x1eec35f46fb8f72 0x1a7e3dd869e8d7f 0x1bf2156c7bb0559 0x1eac37346fd8f76) (w 0x1bae3d586ea8dcf 0x2392c7ab0e75 0x1e8c38240018f46 0x1b163bb86c48e0b)) (q (w 0x1a9a393c7770e79 0x1ddc39146a78eee 0x1b0e39486c28e47 0x52232c4650029) (w 0x216400a43ff87fe 0x1cde46980148e53 0x52200c4010029 0x118400a44038806)))) (q (q (q (w 0x11ae235801488c3 0x5239dc8870029 0x231c00a473d919e 0x1d4646480148e9f) (w 0x523aac8d70029 0x22c400a47579196 0x1d6e46880148eb3 0x523bbc7f90029)) (q (w 0x227400a477f919a 0x1ea63ec80148f47 0x11b200ac81b0029 0x216c23640138026) (w 0x26004846c8f57 0x1eaa007c00f08d9 0x8cc2c3446d90f2 0x1ca611387288b0f))) (q (q (w 0x100a39bc8770e6d 0x213c39d44038466 0x1cf6437873c8e77 0x1d423d5c85f0e9d) (w 0x22043aa475190c6 0x1d5e43387568eab 0x1d6a3acc8570eb1 0x1fc43bb475b90e6)) (q (w 0x1dfe435877e8eef 0x1ea23d1c8530f45 0x204c00a47a98fa2 0x1ee6231894e802b) (w 0xff23ddc23d0675 0x1efe1ed89511302 0xcda2c9c23d0b25 0xebc41647c5847a))))) (q (q (q (q (w 0xb412f47d1875a 0x1f123ecc34d147e 0x4c46a47f99342 0x206e4948009001e) (w 0xffa42cc93b0b1d 0x235242dc14b0282 0x254243cc14b0282 0x18341e7488787b6)) (q (w 0xd441a6859f0652 0x22762f582531576 0x22c630584c30c75 0x199c51f83cf0695) (w 0x266419c48c78c92 0x232e195834c9193 0x26bc1b648cd84a6 0x234620284e4919f))) (q (q (w 0x234e44f842f1151 0x235e2f286230c79 0x277c345830107d9 0x12dc240494f8cbe) (w 0x180429a84090116 0x1206128834c8117 0xecc40b4981864e 0x12f42bd4a89875e)) (q (w 0x20ec1ed88b295eb 0x227c2eb88a695ef 0x24742eb88e895f3 0x188c2f2894c95f7) (w 0x2bf6202858c929b 0x2940ea8aa103ad 0xeb43df40a583ae 0xf6c53889508f7f)))) (q (q (q (w 0x188c13e85c094e3 0x1c4c3c4858e9543 0x2c062aa868295ff 0xd22581cad706dd) (w 0x28141948b05806a 0x2c1e39c8414940b 0x2c261a88af30395 0x279626884cf13c9)) (q (w 0x136a585c0f309b5 0x2c360bb8a4b9496 0xce2587c52d01e6 0x140432c4b119342) (w 0x99c13687169627 0x2c5e32f868a962b 0xd2c01a82dd04bd 0x1a0c34086490692))) (q (q (w 0xca4502834a9633 0x2c6e09386a0940b 0x5da0d0c0d70341 0x9ac2d54b1d81de) (w 0x69619481a4963f 0xd560ba83550521 0x2c8611582290519 0x3824f5c66113d5)) (q (w 0x4240d1832b02a6 0x1be436b83549647 0x4f400086cc86ab 0x3a409886a8827b) (w 0x1b360bb817501ee 0x1eca592c12706b1 0x17fc4be4b278dea 0x3a409281709653)))))))) (q (q (q (q (q (q (q (w 0x2cb64a283589657 0x1a02597c12d1291 0x43654b318cc6 0x1b2e09681748003) (w 0x2cce24580390849 0x138a59ac26b0b5d 0x14fc40d4b37823a 0x197c4be8681091e)) (q (w 0x39607286a69673 0x2cee039840b08ad 0x5d259ec26906b5 0x21b259fc0610256) (w 0x4c458d4b418b1e 0x54c0ac88d49637 0x2a160ae8a849687 0x17cc37d87990c0d))) (q (q (w 0x1d7637d875c968b 0xc125a3c2c50c0d 0x188c4ef430587ca 0x2c5a5a5c8bd1693) (w 0x8a41474b4d87d2 0x10443564b4f8456 0x408044118c02 0x4065a588c48003)) (q (w 0x16aa5a5c0470b5d 0x5da5a8c2ed05ce 0x2d2a5a9c06701ee 0x1b5c3db4045808a) (w 0x2d5632881751697 0x1c225abc3e90d15 0x11d45a347098d42 0x2d661e98356968f)))) (q (q (q (w 0xa3a5adc6230c85 0x19243404b5d80e6 0xbac0eb4b5f869e 0xfa442542eb85d2) (w 0x2d8e039845496c3 0x11525b2c5f30b1d 0xe41ff4b678962 0x2dae039817696d3)) (q (w 0xa3a529c06114a5 0x3c39e4b6d8042 0x1a3a5b7c0090026 0x19c1494b718c46) (w 0x1bd41484b73847e 0x29341494b758da6 0x188c2e24b7782ee 0x2da61168b6896f3))) (q (q (w 0x11d623884750d59 0xd6a5bdc5f30b19 0x18a44ef4b7d825a 0x2e06308897c96ff) (w 0x281415d4b838786 0x2c426080ca970b 0x2bf657e84e6970f 0x1c025c4c6230b81)) (q (w 0x17025c5c309061a 0x1d5a5c6c6270502 0x240c0098009001e 0x2e0c4d7868a971f) (w 0x26bc58b4b918cbe 0x24a443e8b909727 0x2e125cbc92f172b 0x18ac4ef4b858f62))))) (q (q (q (q (w 0x21f45c18b851733 0x2e5c1c6892f1252 0x155c2a1881a9253 0x5ac34a8928970b) (w 0xa42494c6970516 0x1d2422b4b978532 0x28ec1474b9b8da6 0x2e7e1358b9d8b22)) (q (w 0x16ba5d0c26b051d 0x9ac2e78b1f0936 0x1e5c3908b7c8937 0x48c21484fa9747) (w 0xf041f38ae2974b 0x2e444744ba7945e 0x2ea6472885f0d2a 0x56c4bb4bab80e6))) (q (q (w 0x13942448424975b 0x140868baf89c6 0x2ece331867e9763 0x173c1358ba3163d) (w 0x277c30f862311c2 0xa2c533869511d2 0x2bba533c0731166 0x2e0c58b89df0602)) (q (w 0x2c964a38b249747 0x2ed634a8ba311d1 0x239442f88df14ce 0x23a2533cbab00e6) (w 0xc9c5d64bab8d2a 0x2ede32f864c975b 0x275a5d4cba91165 0x2a5c0bb4bb99722)))) (q (q (q (w 0xd2c11a80e30b22 0x22044968ba7144a 0x204a496c327105a 0x18d45c8897d078a) (w 0x24b649689df0bf2 0x2c4c43188f51771 0x1f0412f4a9786f2 0x17125d3c379144a)) (q (w 0x1a544964bb98c4e 0xfd4148492d961e 0x1ab25ddc6d30dea 0x24b434e4bbd8bfe) (w 0xde42ed8a970816 0x2a5e34a891c925b 0x24b448c886f1722 0x1ec4308867e925b))) (q (q (w 0x1640af4bbf8576 0x2ec45e0c4f709ea 0xca43264bc38a02 0x169c4a7865f0b0e) (w 0x230434a8101118a 0x1a82080c929125a 0x2cfe59f8b2b16a6 0x40653381011751)) (q (w 0x1d24272840508a5 0x5d420086d3023e 0x13d409181590852 0x2f162808bb109ee) (w 0x215c4608ba313d9 0x299c5d4892d0202 0x2421241019252 0x138c27284891183)))))) (q (q (q (q (q (w 0x23844398bc4925b 0x1a341e9835d04d6 0x17242f184430c52 0x2f0c0ac84f51412) (w 0x1b3c4a2816b06a6 0x140427b812302ea 0x1a1c32385c09753 0x23c45e1c5e30c46)) (q (w 0x25141ae826304d6 0xf6c09681750d9e 0x1a1c32385be978b 0x2f0c3118295178f) (w 0x1c843cb4bc38bc6 0x16ac5e5c3571793 0x2b8a5e6c6870c3e 0xf045178bcf87d6))) (q (q (w 0x218c5d189d697a3 0x2f165e2883d11ea 0x251e0ba894706b9 0x2c6c3508b2502e9) (w 0x24a45d48bc4964b 0x2eaa5d4c10114ce 0x20ea5e2c3d3162e 0x2f144a3812d176a)) (q (w 0x217c5e188e104d6 0x148c58648e591ca 0x12d42678722976b 0xa4459d8b8b0962) (w 0x176c36986f50e92 0x10dc2588b3a978b 0x16f41aa8b9f0e9a 0x1d0437f83f50472)))) (q (q (q (w 0x294c5a986cd1636 0x102c2ed8bc502ea 0xd522dec3d907aa 0xd565bd878d07ea) (w 0x8a45cf8bc310e1 0x102c2ed83550b7a 0x21cc5d1884486ab 0x2cea2dec9251242)) (q (w 0x24ec3a4858d168e 0x1e6c1ab871b0e3a 0x176c5cf823f164a 0x1b364a381310816) (w 0x1bba2decbc30b79 0x1b3414889218d46 0x276c1fe46cd8bb6 0x16f2592c29113b7))) (q (q (w 0x251c09686950d9a 0x28ec2c8435586aa 0x1b42366c229169e 0xf140ba897d177a) (w 0x16f44928827025a 0x9ac34a8b0f1786 0x176c20586cd06aa 0x4b44a3435591ca)) (q (w 0x2e8c1e988430b7b 0x21bc34a891d162e 0x2f0c48a46cd9232 0x24a41aa86cd04d6) (w 0x4060808a671752 0x16f21aac50109c5 0x2e5c2d745bd87b6 0x5d2366c5cf04d6))))) (q (q (q (q (w 0x1a3a472c291149a 0x17f43434a3b894e 0x8c411683488bfb 0x17e62fc85fc949b) (w 0x13f22fec6490699 0x2d1e0918a678852 0x525a9c52b1189 0x4025bdc11d023e)) (q (w 0x2bcc0e14101841a 0xc6c0654b97869e 0x2f1608684009753 0x161a5bdc10d16f5) (w 0x43427245878bf6 0x2c16582834a8bf7 0x2a6a5e9c12306b9 0x18a45064a9b8746))) (q (q (w 0x2f365748bcc941b 0x2f325eac10113a1 0x15444a94bcd8cbe 0x2f345ea4bd78c1e) (w 0x22dc5e188ff04d6 0x23f446d85db0d3a 0x1a225e6c1011252 0x2e9a5ecc62b07d6)) (q (w 0x1a225d3c379159a 0x1ec41f1897d0c6a 0x16f441f8bd9177e 0x2e0c5d388b704d6) (w 0x178c47f8bd50cbe 0x83443389030516 0x40446d8bcd00e6 0x28bc1a541019252)))) (q (q (q (w 0x2ac0624903823a 0x19fc16e8a429253 0xde432f8acd174e 0x2f365bf8b8e974f) (w 0x20fa5eac3d3162d 0x1d0421b4bdb825a 0x1024300858c886f 0x1d061ed83588813)) (q (w 0x122c2124bdd825a 0x2f8631085a897bf 0x2f8e09683db03ad 0xd5a5f2c61d0545) (w 0xd6a5f3c3d904de 0x12542d44be984e2 0x1e7c3104beb8932 0x33401480ca97db))) (q (q (w 0x32e16482448053 0x136a550c5e51541 0x17025f7c41301ee 0x110a1b1c5bf06c6) (w 0x16de2db8bf1894e 0x19625f9c0df0361 0xbfc3444bf58a12 0x2fe62fb864097ef)) (q (w 0x25525fdc6090cf9 0x53c27b4bfd8a0e 0x300623d81b897ff 0x13e2601c0790331) (w 0x27d40464c05829e 0x22242e8889293eb 0x302634b888e980f 0x105e34d8739082d))))))) (q (q (q (q (q (q (w 0x302e1a68a3f04bd 0x16c2606c095019d 0x95c2cf4c0f9376 0xa542e04c118c1a) (w 0x16142cf42958b7e 0x30562f486569827 0x305e2f085850b39 0x306605782f50189)) (q (w 0x306e1b5826315d5 0x59e1938167148d 0x307632f8acd0d01 0x2c2a60fc4af0c81) (w 0x15c1434b0b8816 0x17842c282949843 0x308e1648b44852b 0x3096278876d0b51))) (q (q (w 0x138a613c40509c1 0x26ec2d44c2989fe 0xbe617c868c9857 0x1a0a616c2f5050d) (w 0x4645634c2f8a8e 0x30ce20584da9863 0x1b2a61ac22b06ad 0x1eb2365c06d03ee)) (q (w 0x1b540b84c37928a 0x30ee19c8c398e2a 0x30f6270803709c5 0x5c2587c205161d) (w 0x8142968c3f9496 0x8742be4c4181e6 0xd2c1958b689887 0x3c40b84c4586a2)))) (q (q (q (w 0x31261068170988f 0x312e079852d09b5 0x7a2626c62b0d19 0x2592627c68d0606) (w 0x1eb432849658a1a 0x314e264857e98a3 0x255262ac6230d0d 0x2740dd4c578a06)) (q (w 0x3166314868c813b 0x316e2c084a503d1 0x97262ec0fd0671 0x18bc2e34c5f85ba) (w 0x318e2cd84e698c3 0x2f62632c65f1399 0x153c4b54c678cbe 0x31ae25f858098d3))) (q (q (w 0x13da636c6b50f19 0x129c4ef4c6f8a02 0x31ce1c2834a98e3 0x31d6271848909c9) (w 0x13d263bc50f0cb1 0x172432a4c798872 0x31f630f85a898f7 0x195263fc5e30ca9)) (q (w 0x15142744c818bc2 0x32162f486549907 0x8642c04c878a0a 0x13d402c84f69913) (w 0x13ea646c5011917 0x1b8c38f4c8f8876 0x2f741ed81d51923 0x188c2df4c93825a))))) (q (q (q (q (w 0x167a64bc585192b 0x108c2d04c998c12 0x1a2c0ed857c9937 0x327610a857c83b7) (w 0x195a64fc6230529 0x328e1c18ca18bde 0x167a652c5ed0cad 0x12bc2bd4ca78686)) (q (w 0x32ae31c857a9953 0x32b6304860f0849 0x5d2657c5ef0ca9 0x10ec27e4cb180de) (w 0x32d6088899c9967 0xa741a74cb78a06 0x6f4340429d8696 0x75464883589973))) (q (q (w 0x2ece3048bb29923 0x323a65dc2f70c81 0x80c0b84c8f829a 0x8742a781c6997b) (w 0x33063328520997f 0x1a32661c4c30af5 0xe1432c4cc58946 0x33262f7865c998f)) (q (w 0xcda665c38717e9 0x197c5574ccd875e 0x17bc1c38656999f 0x131c04b80ce99a3) (w 0x33561e2898899a7 0x335e32284a30c79 0x17c266cc62d0c79 0x18a43214cdb8516)))) (q (q (q (w 0x337e22184f499bb 0x1672670c12306b5 0x188262fc5a118be 0x144432e4ce385de) (w 0x339e189829299cb 0x254a674c54709c1 0x9f41b74ceb8a8e 0x33be08b834c99db)) (q (w 0x1962678c0511809 0xdfc63b4cf386fe 0x33de18983fc99eb 0x33e612981050699) (w 0xdca67dc61f14b1 0xdd41a54cfd87d2 0x117c25e8a0c99ff 0x240098750941b))) (q (q (w 0x69247ac8f5001e 0x284451781a587c6 0x3406190831b0576 0x340e08281130ea1) (w 0x34162a680970389 0x341e12983290691 0x972684c50b0ca9 0x342e2ce82d90072)) (q (w 0x262433e86470b3e 0xbbc1394d0d8c12 0xd32687c5a90b5e 0x34461938379023a) (w 0x2b3433f85971485 0x27722cbc69d0cbe 0x3fc35449dd841a 0x4c3bb4d1381da)))))) (q (q (q (q (q (w 0x20264048009001e 0x6ba4e0c53b1381 0x26bc52c439f873e 0x345e09a83589a2b) (w 0xe5c15d4d19928a 0x346e340867d05c2 0x78a0f7c1ef188d 0x141c27d4c47873e)) (q (w 0x2cf41234d1d829e 0x1bfc35386e70276 0x13344304b3d8e02 0x143c690c8651a3f) (w 0x8a46664d238a12 0x5c45a58650999b 0x349e53c88689a4b 0x10bc575876d09e1))) (q (q (w 0xd2c06d87288edb 0xdac13a87b10f82 0x21d41138a4702ce 0x2e9a3e0c379064e) (w 0x1ec41a489af0496 0xc9c113887507ce 0x95c4d74d2986f2 0xf9c3d883491a52)) (q (w 0xde41938875044e 0x21d411385969a53 0x21d41138ba706f2 0x19622cbcd290f82) (w 0x1a5443447c186f2 0x349e34a8d269a53 0x348653c8a771a41 0x165c43f8d2906f2)))) (q (q (q (w 0x1cc21789408b2f 0x2b561158ad49a57 0x263a240c11f0901 0x1a4c43d498f82ba) (w 0x34be1148a3c9a5b 0x1ca2698c69710f5 0x5da699c1050226 0xac1524b4b9696)) (q (w 0xa045474d3584a2 0x132411080cc951f 0x34e603681769a6f 0x89c3498b9110fd) (w 0x165e2cb887b10ea 0x21ea69dc60f12f9 0x128c0044d3d97ea 0x50c0c087290b02))) (q (q (w 0x346c2a5853b09ee 0x197c4ef8b170602 0x2172394c875044e 0x322c3944d3f8bba) (w 0x350669f884c8e53 0x94c6a1c6091825 0x175c2e8886d10e2 0xef44a74d458b92)) (q (w 0x35166a2885c9a8f 0x2f5461a4d499a82 0x352c4a28c509a97 0x31462cb88551a92) (w 0x20ba394c7291a7a 0x2586091813912c2 0x30de3288c3706b5 0x1745a74d3d8456))))) (q (q (q (q (w 0x34f43db89610df2 0x1ca4432884d0ca2 0x196443d859710aa 0x85c69981929a93) (w 0x4e44b0882f00ee 0x25862cb88550246 0x21ec2cb8d3d10a9 0x21946a489610cb2)) (q (w 0x351443d47298e52 0x1ca46a087290cb2 0x1942394c65910f6 0x16023d9c6f50f66) (w 0x34ce11089618992 0x1ecc59083130f9e 0xe0443d884d1a7e 0x2192394c729070a))) (q (q (w 0x14344308507099a 0x96c21147298e52 0x34242cf859d0a96 0x21b42c289890c12) (w 0x21742ea85db10e2 0x172432b8383109a 0x21b23d9cc5110f6 0x17542ed88711a86)) (q (w 0x21343d9834310ba 0x21ec2e486570706 0x1cc42e47b398a2 0x17fc30b8b408f9f) (w 0x319c3d88aef12fa 0x21d41138b7d105e 0x1bbc4a286f11276 0x1ecc42e8073051e)))) (q (q (q (w 0x1ca43f782290456 0xd6a394c59710aa 0xe0c69047b3826a 0x314443d8729109a) (w 0x16ac1e98cfa8e53 0x2d064a289bb186a 0x1754039828f0dde 0x8a4115887110ba)) (q (w 0x213432b83850fde 0x33ee2cb88551946 0x18c457782571491 0x217403985bd105e) (w 0x8ac0808585052a 0x1fbc1068875044e 0x328c4268657070a 0x165c42a872910d2))) (q (q (w 0x1f3c0ba429599f6 0x4d41ad871f0daa 0xe143f7820d052a 0x165c42a822b0cae) (w 0x328c426872910d2 0x33ee3e7828e852b 0x4d41ad871d0dea 0x328c42682290456)) (q (w 0x165c42a82950b92 0x21c456a885c9a43 0x348c32c4d3d8bc6 0x348669087ef070a) (w 0x17843778b4110e1 0x1fbc0398101169e 0x21541158bf510ba 0x213439488690b2e))))))))) (q (q (q (q (q (q (q (q (w 0x219414a85c91946 0x17a40804b419a42 0x34845a083850fde 0x21a4651884d052a) (w 0xa2c1c642958e52 0x2d0634b88688e53 0x21ea690c62314b1 0x2fd214ac29518a2)) (q (w 0x1a5443f4c51870a 0x141463f4d23852a 0xd6c5d285ae9a7f 0x2e9611589451376) (w 0x17245d286ef19f5 0x141469f88710caa 0x165c42a82290456 0xe143f78383109a))) (q (q (w 0x33ee30f868c974b 0xa5443f8ba51a51 0x34a62458422974b 0x2e9414a8d2710fd) (w 0x2b643d987ee974b 0x21942cb88550456 0x172469e4d27974a 0x1c743c986571a7b)) (q (w 0x349e5d288651a4e 0x219468fcd091a3d 0x1f3c5a74d3f974a 0x1bd469f87cf8b92) (w 0x1fbc09a835b0e3a 0x349c1c18385109a 0x21942cb88550456 0x21643784597974a)))) (q (q (q (w 0x2d3e1c28c7690b3 0x21a25d2c22b0f65 0x16ca2cbc5971a46 0x8ac346861f14ce) (w 0x21fc2cb8d2c94cf 0x9e45dc4295852a 0x80610081768b2f 0x2ee62e084a70881)) (q (w 0xa5442889a11999 0x8a41158b5c9a47 0x21b464f887096bb 0x1f3c6844c9f8baa) (w 0xdf4426869510d2 0x1bc4430869310f6 0x1ecc42a47cf9a46 0x348c38d822b0f9e))) (q (q (w 0x195431b868c8f67 0x21a443d850d138e 0x19523e7c6950d26 0x1f3c4304d279a7a) (w 0x30d41e987b30fde 0x21541ad8139105e 0x1f3e1158d230e36 0x1fbc3e7837f1a59)) (q (w 0x2a0443847b38f66 0x348c3c8885d15aa 0x1f3e349887b0f66 0x1a4c43d87b30cad) (w 0xd8a3d9c7cf0b92 0x144432a47cf8c46 0x348e1be865695ab 0x13343d94d3d8bde))))) (q (q (q (q (w 0x2174697886c8f67 0x2c841f783369a7f 0x1c8437c86b5186a 0x35061bf8ad8986b) (w 0xe8c408854f0d01 0x8a419d833701fa 0x27c26a1c29510a2 0xcda6a2c68118ce)) (q (w 0x155432f86810746 0x1b5462480f11022 0x4d438d871f1342 0xa544288229174a) (w 0x1ecc43f84cd10c2 0x20442aa8d449a93 0x5dc09780f1105e 0x21d411386d502ea))) (q (q (w 0x1334430829510a2 0x1ecc43f865f00e6 0x2d7452f8c9e9a8b 0x21441158d450dee) (w 0x305a37bc073052a 0x1bdc4264c1789ba 0x21746a4885506fa 0x195c1e887ef041a)) (q (w 0x347c43484cd10c2 0x20442aa84e68def 0x347e35a8796993f 0x35162668cf510c1) (w 0x2baa6a4c5e90ded 0x21744388b5d0532 0x8ac6a4886d0bc6 0x35143f786f70b92)))) (q (q (q (w 0x3c42028c9e96bb 0x24ec19d859101c6 0x1e5c3c886b5193f 0x2174436887115d6) (w 0x8a411585ed0bce 0x1334430829510a2 0x1bdc2e487b310fe 0x35345ae884c9a9b)) (q (w 0x31da5aecd450fde 0x35343f78d45870e 0x30d26a6c4cd10c2 0x172414a88510452) (w 0x213437b8b5d10aa 0x143c6934c359a9a 0x30d43cb84cd10c2 0x1c6c4d08c9e986b))) (q (q (w 0x8a461a87ef174a 0x1334430829510a2 0x1ecc43f8b5d10aa 0x21b237bc6f70b92) (w 0x1a0237bc6f71a92 0x14344dc4b5d8aaa 0x1ecc43f869710d2 0x1bdc43d84cd10c2)) (q (w 0x8ac1ad8139105e 0x143456d482f8fde 0xcec0718b411373 0x8a4417871b1342) (w 0x1ecc43f84cd10c2 0xa5442886f710f6 0x1bdc698482f8fde 0x4441d688108def)))))) (q (q (q (q (q (w 0x30d614a88511372 0x25ac4a982e11725 0x2e4e2a38875044e 0x1ecc43f86f710d2) (w 0x20bc42a84cd10c2 0x2e945c98854905f 0xe8c19b870d128a 0x2184114854712d6)) (q (w 0x21443d9887f099a 0x21a23d9c82f052a 0x1a1a37bc7b30dee 0x188c1b187b38c8e) (w 0x178c3e743638bc6 0x20be2ed8d2e8f9f 0x21c41ab83d314cd 0x1b540b881231786))) (q (q (w 0x1c3438a89451376 0x3e4528820d10aa 0x332c32b87ef06fa 0x8ac2f78a6d10d2) (w 0x1bdc432829510a2 0x217407c8a1a94cf 0x141428488690fde 0xa5442886f710ca)) (q (w 0x17242f48d3e9437 0x1e2436a8a1b0caa 0x299c42687130e2a 0xd5c1f78b209437) (w 0x20bc3c687210df2 0x17a442a886d10ba 0x2fd432a837f0b92 0xcdc52887ef0a12)))) (q (q (q (w 0x2194114822b1436 0x2144533884d0dee 0x11242d743ef852a 0x1bd43c4828f0b22) (w 0x8ac38687131376 0x2674408482f8452 0xcec43f83ad01c6 0x21c44178ccd066e)) (q (w 0x17a42f1886d10ba 0x21441148a090b92 0xfbc4308501052a 0x2822417c6f710ca) (w 0x2184417884d0bde 0xfbe37b886507de 0x2152417c0e311a1 0x8ac091814f06b6))) (q (q (w 0x2192426c6f710ca 0x34c2436c6f709ee 0x2fcc65f4a1b87de 0x3f433186611022) (w 0x21a461a88611a86 0xcdc07183a31436 0x213438d89a10676 0x2194114886d0292)) (q (w 0x213614a88510dee 0x21342838a1b10d1 0x108a37bc6f710ca 0x2d74430484d8072) (w 0x8a419b8a510746 0x1a0a430c29510a2 0x26bc4f888658c22 0x89c2a78b1707ce))))) (q (q (q (q (w 0xfbc43d8b4110ea 0x352c4ba8860844f 0x1fbc11388550cbe 0x130c32242278dee) (w 0x112c42e48558c1e 0x188c43885b30b56 0x1a1c30f820302ee 0x1b5438689bb0456)) (q (w 0x2044078833b0e2a 0x214437b87ef044e 0x89e32f8229052a 0x2962114c4ff15b5) (w 0x89c43f422b8c56 0x89c1f78d2c844f 0x59e1bc8166844f 0x260214ac1171a05))) (q (q (w 0x172c2d743ef86ea 0x16ce2e580448897 0x33e237bc21f1a09 0x17942cb47ef8702) (w 0x1ee629f87b88b2f 0x231a3dfc1f30f7d 0x7e45f148118cbe 0x11a62348a0c90a3)) (q (w 0x307242ec5db1675 0x7e4649486186f2 0x21b62e78b9e90d3 0x2c7a3f7c32b0fdd) (w 0x17a468648718b9e 0x174c2ec891490eb 0x89c07780e490f7 0x3be2a78cd481cb)))) (q (q (q (w 0x15543418c6316bd 0x139a43fc11d078a 0xf145af86831666 0x301a463c555023a) (w 0x278c3fd4981955a 0x232432849e3950e 0x34402287169193 0xcec19b82e90726)) (q (w 0x1ad41ab835b051a 0x89c13587210df2 0xa34160833685d3 0x9ac37c86b505d2) (w 0xbc4490828c8583 0x21c413585cf16a2 0x11406886a685d3 0xcec2c8835b0046))) (q (q (w 0x1bbc4d0893b128a 0x9ac2e7823d0de2 0x6c19d40d1844e 0x1052160c6b50582) (w 0x112423c86a709a2 0x1e342c8858f003e 0x34414780410582 0x173c2d787010e4e)) (q (w 0x17d411e82e904d6 0x1052068c22710e2 0x11e43a9872513ca 0x133c58342e9844e) (w 0x11e417484d70d36 0x1e342c8858f0892 0x21c42fa849b0582 0x173c2d7828f0082))))))) (q (q (q (q (q (q (w 0xcea174c22704d6 0x89c20b42f18486 0x1410a81b08727 0x2bcc12f81c90396) (w 0x19842a1899a882b 0x11262c3864c882f 0x164223cc48b0d05 0xc5226bc33b18da)) (q (w 0x16aa384c2270e12 0x166421242ed85da 0x16a22cccc750072 0x4d40b94717885e) (w 0x248648c8b6e8e4f 0x2b8a4cdc53b0a96 0x277c31582e11a36 0x2dfc4cd896b0cfa))) (q (q (w 0x246632f886f1232 0x9ca4cdc5071a65 0x2f241ad4a0d807e 0x47c5e24a1b95d6) (w 0x926372824894a3 0x64a533c1131805 0x139a556c143020a 0x15342bf4b07884a)) (q (w 0x13fc6744b1f8986 0x2cee1938cfe9643 0x233608688cd1761 0x2d0626284bf0011) (w 0x4bc5a8c1f902e9 0x28e11380a296bb 0x2c5253fc22714fd 0x89c34d4b15844e)))) (q (q (q (w 0x1a7e113869e8d37 0x1aa24f2c22713c9 0x89c35046a9844e 0x1a9e11386a68d43) (w 0x292380c2270e01 0x89c38140a5844e 0x1bfe11386fe8e07 0xab2359c2270d65)) (q (w 0x89c09e42ad844e 0x262e113898a827b 0x2cfa5b7c2271715 0x89c0004b3f844e) (w 0x2c6e1138b1a8003 0x2cf25c5c2271a25 0x140c4824227844e 0x143c3ff4b3d9016))) (q (q (w 0x1ff259ecb3d0a02 0x1c025c9c8eb0a12 0x1a843d04b9f8d4e 0x193c59e8b92974b) (w 0x23f411e888c9727 0xc40d881c8978b 0x1ba201ac005006a 0x9ca0e4c2470d4e)) (q (w 0x1dfa123c6ff0dd6 0x243c0098009001e 0x1bae354845c84e7 0x243e2ab85431011) (w 0xa8223cc48908f1 0x207a5f1c2a7005a 0x1632601c0f901e2 0xddc5654a8d951a))))) (q (q (q (q (w 0xce401081c8980f 0x188c2214c1d866e 0xadc1e44c358942 0xdd45124c63855e) (w 0x233c13a89f89927 0xddc56349f986e2 0x26bc3474c9f8226 0x33361d68c5c997f)) (q (w 0x1202375c4070dd5 0x1ad419d4cd586ea 0x177c2e04cf98f6e 0x340e11e829299ff) (w 0x2c9e3288b270521 0x34160cb80db0331 0x5d2686c26b06ad 0x323466f4d1383ee))) (q (q (w 0x34b613582909a4f 0x30861b58c2106d9 0x662697c6d503dd 0x276419b4d31822a) (w 0x108a69fc23d0526 0x15c5494d43806e 0x35262a4857e9527 0x352e3db87211a2d)) (q (w 0xd3a6a6c5471879 0xc9c1b5429b8536 0xb1c165858e9a9f 0xb2e20589f2858f) (w 0x13f26a8c4350b5d 0x52427d4d5382b6 0x355e38187a69aab 0x1bb26acc05b0885)))) (q (q (q (w 0x343e68786ed8d4e 0x11326adc0f91621 0x15726aec58d052e 0x357e27084e50222) (w 0xcda6b0c03504bd 0x1542214d6392ea 0x358e11e8d6280ab 0x16326b2c3d31a2d)) (q (w 0x912065c5910196 0x1acc3cc4d678dd2 0x8e418682929ad3 0x1d763ae84ba9ad7) (w 0x35b611f84130b21 0x1a4031869f0e0d 0x3e44644d6f862a 0x35ce03984569ae3))) (q (q (w 0x35d637f82690d41 0x35de09481330d51 0xa226bcc3751269 0x35ee154829f0bca) (w 0x35426bec13b0d41 0x1f414f4d5184e2 0x360620684da9aff 0xb0611e82c1051d)) (q (w 0x1a826c1c6b51999 0x4bc6924d8581fe 0xbf41434d8783f2 0xfa46c4c1e900a6) (w 0x203a6c5c21519fa 0x28c26c6c81919fa 0x1a4c4924a318a9e 0x364610c8c529b1f)))))) (q (q (q (q (q (w 0x14de38287730a6d 0x188c382c3e90d19 0x364e462884b0ee7 0x365611e83ad067d) (w 0x20326cbc20302ed 0x1fd440087eb18ca 0x22e451388409b33 0x43c1bb89ac9b37)) (q (w 0x36761bb836e935b 0x2b3a6cfc6931255 0xa0c2e14acf8bf2 0x2db600d8b6c9b43) (w 0x368e00d80210525 0x314a6d2c3271b39 0xeac19f4da7843e 0x177c64b4da9846e))) (q (q (w 0x14bc29387529b57 0x36be2a789689b5b 0x168a6d8c3a9066d 0x6d41fe4db38cf6) (w 0x36d60298286836b 0xdaa6dbc6971225 0xcfa6dcc231045e 0x33fa1dac237076a)) (q (w 0x16c267fc5850c46 0x21dc5c845b184d6 0x36ee49588bf0bf2 0x20026dec14b0ea9) (w 0x191c2ce4d9b9b36 0x37062ef859c9b7f 0x98c1358cff1249 0x37062c28dc09b87)))) (q (q (q (w 0x27c215dc5f90575 0x17e451749f18bf2 0x25c62fc8970945f 0x26ba4cfc5f9133d) (w 0x17e43d849af8bf2 0x2bbe2fc8aee8f63 0x2b4a566c5f91599 0x17e44674ad38bf2)) (q (w 0x262fc8008919f 0x4a007c5f9001d 0x17e45c840138bf2 0x2e8e2fc8ba29723) (w 0x24b25dfc5f9177d 0x17e45e8492d8bf2 0x23062fc88c097a3 0x2e9a481c5f91205))) (q (q (w 0x17e44304ba78bf2 0x346e2fc8d1a90c3 0x340268ac5f91a29 0x17e45a04d018bf2) (w 0x32fe2fc8cbe9683 0x21ca2fcc5f913f1 0x27e6117886f19fe 0x22926e2c13f0ea9)) (q (w 0x243d14d9b9b36 0x2064513880e9b8f 0x372e1ec87009b93 0x1d626e6c69311d1) (w 0x1a2a6e7c0090026 0x314c3eb4dd1935e 0x375600987549ba7 0x277a6ebcb8312e1))))) (q (q (q (q (w 0x376e4858dd98c5e 0x24009800f0eb5 0x377e1f58aee9bbb 0x378e4b78de1962e) (w 0x371a6f2c5e516f1 0x25426e3c013001e 0x1cea6f3c7b70e42 0x2bba6f4c0090026)) (q (w 0xfac6264deb97b2 0x2cea6f7c7b11bdb 0xca44a74b3b959a 0x37c41258de09be3) (w 0x2cee59d834b06a2 0x51405a8c4703d1 0xca44c6868e816b 0x3c6ea498d8c92))) (q (q (w 0xeac3804c478012 0xecc40a4701874a 0x200407c88a49bab 0x1f2e10587ca9bc3) (w 0x3c00480130f55 0x8c4116834c9be7 0x313e1f58c4e9beb 0x28643f580fd0fe9)) (q (w 0x37de5a4890a9433 0x2694341854304e5 0x26bc31489f10c22 0x37e61f3886b1046) (w 0xdba6fdc6931225 0x2652539c22f14e6 0x26561f389af145e 0x25aa6cec27b1b39)))) (q (q (q (w 0xf9c68d4dfd93e2 0xaea6ffc65f0d16 0x7ba700c319063e 0x315448541ef825e) (w 0x38161298c929c07 0xf7e1f283df0575 0x1a1a703c30707f9 0x26bc2fc4e09894e)) (q (w 0x382e30889528bf3 0x24009800f0029 0x383e16c86829c1b 0x1a0253aca750fed) (w 0x4643bb4e118f62 0x3672709c7eb0212 0x36f44624d9d864e 0xeac12083369b7b))) (q (q (w 0x38564d78b168483 0x20542a78c4f1bf9 0x313e42788991066 0x373a6f4c00f1bd1) (w 0xeac0e44dcf801e 0xc9c67641c9804a 0x1bae20686ea99db 0x385e0a881570efd)) (q (w 0x386607480f70d51 0xaea70dc4bd0afd 0x36fa70ec3df143e 0x36fe5fd85eb0c12) (w 0x387e0a382170325 0x8b442989e710f9 0x170e5dc85c29c43 0x2ee641580f31015)))))))) (q (q (q (q (q (q (q (w 0xdac14f82d3135d 0x208c07988009c47 0x389e43c8ad29c4b 0x22a2376c6ed1419) (w 0x3cc3f64a0d9502 0x26c0e14e29901e 0x179e2f386568137 0x1702715c24f1491)) (q (w 0x14f440d4e2d8c4e 0xaec50881a49c5f 0x38c65038a10834b 0x239a719c4c90b05) (w 0x17ac2cf4e35885e 0x185c15d4e378c12 0x2ae452482ba9c73 0xaa417a87b11a0e))) (q (q (w 0x37bc1a84d07854a 0x1f403b87549bdf 0x43c51783509c77 0x37d46f7894e9c7b) (w 0x341a6f7c351077a 0x11724d9c2531366 0xdc6944d079c32 0xaea694c5a10b3e)) (q (w 0xd2c1a883290496 0x14f42a680129c7f 0x2e6e5cd81749c83 0x2bba721c74908a9) (w 0x14446644bcf979e 0x1f403b84029993 0x1fbc2f589b31c6e 0x315449147ef84a6)))) (q (q (q (w 0x38be2a68e2e9367 0x2292722c66d0b19 0x1bc22a4e478d2a 0x15fc62984af0faa) (w 0x392e2c287ce9c93 0x393629d854b1b8d 0x5ca727c06302e5 0x5146e24e5180ba)) (q (w 0x394e10587e69b8b 0x333272aca8b0801 0xbd414449a99352 0x18166b486049caf) (w 0x206a50fc3e3143d 0xf941b94d69897a 0x3966261858287cb 0x5c2664c3871991))) (q (q (w 0x17b46914e5b83f2 0x179e1be85e69a47 0x39760fc83db1295 0x237272fc6951215) (w 0x2c40664e618d2a 0xce40e48a2a9cc7 0x152c40d41c981f2 0x2f9c3104a2b8a76)) (q (w 0x399662a89230b52 0x372a733c54f1bf9 0xfac52c4dcb87aa 0x185c4be4e698c62) (w 0x27c47008cd89cd7 0x380466b4e6d877e 0x17ac3048e6d1766 0x39b668d868a99af))))) (q (q (q (q (w 0x39be45e8d411215 0x144a738c5110b01 0xdf432c4e73870e 0x396e0978e5a9ceb) (w 0x2bba73bc9f10d01 0x2f644f8867f0c22 0x8b471b4e798cbe 0x39ee00184229c6f)) (q (w 0x2af273ec9bb05d1 0x17a448a4abd8972 0x1be473e4e7f8bc6 0x8f42c7878d0f06) (w 0x3a061ce864c9cfb 0x1eea741c53b1bd1 0x39ac5774e858d6a 0x3a1e58b83eb0f62))) (q (q (w 0x3a2644785d91211 0x213c2ec8c9910dd 0x3a2e2e4822d0466 0x3a3645385d91105) (w 0x1bd43c98d6d05d1 0x8f438d871d1276 0x265e4cb88909d1f 0xcfa748c23d1235)) (q (w 0x183c3224e938e1e 0x3a5e2a186809d2b 0x39a430883e30575 0x18f274cc97d1a42) (w 0x29f274dc61105a6 0xf1c70a4a7d8636 0x3a7e3158d149d3b 0x1e24750c5cf0b1d)))) (q (q (q (w 0x25f43088dd09d47 0x34526e8c65f10fa 0x381c3204ea58c6a 0x3a9e10188229c0f) (w 0x195c32a837f0a25 0x3a963088ea49d53 0x18d64be863513bd 0x12bc2ff84291ab9)) (q (w 0x3ab6752897c9d57 0x2132737ce6f1009 0x191c2ce859f08f2 0x3abe2f48609155e) (w 0x15fa1dfc3bf129d 0x177c6094eb18c72 0x1b41058b769827 0x38e63318e389d67))) (q (q (w 0x185630a85570cf9 0x1a0a75ac06102e9 0x38e64f886811c72 0xf2275bc26d0521) (w 0x186c3414eb9872e 0xf9230dc9f10576 0x383c52443e58502 0x153c71c4a498c2e)) (q (w 0x38e63188a8e9c1f 0xa4275dc237066d 0xc9c66a4ebd84ce 0x3afe2818bfe99ab) (w 0x353264fc327193d 0xdd46764d4d89fe 0x27ce2e789f299db 0x34b271bc2331c6d)))))) (q (q (q (q (q (w 0x14046934d2d8ba6 0xb2e2ed82ca9a4f 0x692539c23114e5 0xe043f741a5945e) (w 0x29365268e3e8fdf 0x2d26f8c3271be1 0xdd44ca40b58016 0x38fe0968e5c932b)) (q (w 0x39f2176c26f05d9 0x8f41744e5d8b9e 0x2960f880a485d3 0x231a0f8c3811675) (w 0x173438b487f90fe 0x2636118898c918f 0x3a3a05ac4670169 0x178434e4b3b8b9e))) (q (q (w 0x39f61c28ad88bc3 0x29ca393c0730e4d 0xd4c71089cf02fa 0x2b3473589ae82fb) (w 0x30841f4817d174e 0xde419a86591592 0x2e0c6f5417d864e 0x2b26743894e94e7)) (q (w 0x2efa710cc67129d 0x2f665ec87b1140a 0x2c661e2854f1631 0x190a735c4a10b7d) (w 0x108c2d24e878c5a 0x82c03781769d1f 0x3b0e18c86449d83 0x3432751cea30e25)))) (q (q (q (w 0x1bd41744ec592ea 0xe1c32c4ec79376 0x3b2e4d78ae29d93 0x37f2766c64906e5) (w 0x2b0470e4ecf9bda 0x2f242d74ac187be 0x197c43e8a729c3b 0x1e763ce860694e7)) (q (w 0x792768c6b90d9d 0x34cc3f341e5834e 0x8343f54ed38626 0x2bbc41c4ed58412) (w 0x11b40048013001e 0x3b5e4ef86290c56 0x20ea76cc5e9149d 0x3b6e5c1865f1bd6))) (q (q (w 0x161a502c3bd1409 0xbec67f4edd9692 0x28fc7134edf9a42 0x21f41bb8327193e) (w 0x3b865bf82729c4f 0x10522f0c5e102f9 0x1a0c5af866305ba 0x153c4e683c5082e)) (q (w 0x1fcc0798814882b 0x3b9607e88189dc7 0xfb2773c0fd104d 0x6d40ea4ee9872e) (w 0x1c7c4a286e30e56 0xadc71041b583e6 0x3bae32f89b29c43 0x3bb641985d91085))))) (q (q (q (q (w 0x21ec44885cb1125 0x16146858c1290f7 0x17e61bd85f89a17 0x23824bfc97f1215) (w 0x237a777c5d70b96 0x2372778c9150ba2 0x2292779c90b0ba2 0x375c41b4ef58d2e)) (q (w 0x2cc415d4dd790ae 0x3bbc7784b318f62 0x3bc600988389ddf 0x2e2611782331711) (w 0x3c00980090805 0x3be675488f69def 0x1eea77dcd0911b9 0x30e419d4efd9342))) (q (q (w 0x24f40b8433b8252 0x151c0f6857c927b 0x8c4117836e9873 0x3c0605881e89dff) (w 0x3c0e29d854b11e9 0xa845f182dd04c1 0x14fc2a8881a84c3 0x3c1617b82ba97c7)) (q (w 0x1b4a783cd1b1a41 0x15447064e439c86 0x3c2e2aa8f098a7e 0x3c362a3854f103d) (w 0x345a787c7010671 0x3c46367894517aa 0x135a789c46f1315 0x155473b4f15881e)))) (q (q (q (w 0x3c00983fe9cef 0x3c5e210841b08da 0x24fa78cc8c109cd 0x114a78dc0630862) (w 0x4cc75a4f1d88e2 0x15543308a328267 0x8f411b82269467 0x8de1058cb0844f)) (q (w 0x2692658ce9711e9 0x4d452d4e979d3a 0x27c469d8cb094b7 0x197c4318e691bb2) (w 0xce41d688229963 0x26da6ecc0e30222 0x1f1448d49b78a1a 0x10946744e69912e))) (q (q (w 0x27664ec833e9d6b 0x1a0278fcd6312a1 0x24c61d183ad1262 0x17fc11e8ea30f89) (w 0x3a8e4b489531236 0x39b632f887d1cd9 0x2f8a790c25f069d 0x9ac35c4f2396fe)) (q (w 0x38c4ce882a8d73 0x34643678e5b03de 0x26844ad499d87b6 0x3c465e895b8da2) (w 0x3b3a793c1351e4b 0x2124793882b0aaa 0x7ba4cec87d133a 0x2124415895b92b6))))))) (q (q (q (q (q (q (w 0x230c6e88b4d1d3a 0x13c24cec87d133a 0x1c7c3b78e359c6a 0x3b3e2b28139110e) (w 0x1d1c19c882f0899 0x15cc3c0877d0d6a 0x18f432085c9095e 0x380415d85230c22)) (q (w 0x1a341f583e31a36 0x239c40d842f0c52 0x197c498887d0f72 0x1df65eb8ecf1092) (w 0x2c5c1e984ef06b1 0x24c419c870d128a 0x2e9473244ef8cbe 0x1d0c39089bb1aa2))) (q (q (w 0x1014217844d0e9a 0x18f427285c911ce 0xaec5f186110c52 0xfac1f18d1b1c02) (w 0x38c07580fb162e 0x1df42b7856309de 0x3b3c424887d0cbe 0x1f9a277c2091246)) (q (w 0xb4c18986410982 0x1844395897d07fa 0xf8c68682bb128a 0x18a434683d307d6) (w 0x13bc44b8ea317c6 0x197c498887d0412 0x13be4918ecf1092 0x202c2778cb51055)))) (q (q (q (w 0x3c8c68d44ef933a 0x2c5c2b7c87d0cbe 0x20be74e8c630efb 0xcd427788c31ba2) (w 0xf9c2b744ef90fa 0x13ba4cec8c30adf 0x307c2b944ef9692 0x13ba5d2c5230cf6)) (q (w 0x177c68544ef8d2e 0x379c3284c1f8c12 0x1ae609c86b8996b 0x4e468b8d2f0e3d) (w 0x4e43c288869a17 0x1e1441788c28f0b 0x21f419a8923085e 0x2684734482f9092))) (q (q (w 0x10a438d8edf0b2e 0xd4c3c2895107da 0x267469083d31092 0x197c4988d21072e) (w 0x214405f83148b2f 0xff45ae82410e0e 0x1b3c386869f0dc6 0x346421a871f0e56)) (q (w 0xf6c3c289511cba 0x230c172891b0bfe 0x3a746fe896912a6 0x39c07a882b0aaa) (w 0x258c0978c3b12b6 0x13342cb8923105e 0x212432f893110fa 0x28c2188708817f))))) (q (q (q (q (w 0xbac07d82410f8a 0x29c44d086e312c6 0x1c7c4ad87bf0336 0x2544648882b0e36) (w 0x246c09c83db0f0a 0x1a0455788c30aaa 0x15940ff80bf1ba2 0x24c449384cd1092)) (q (w 0x37b43be40bf8cbe 0x2fe2778697017e 0x10c05486c516dd 0x75c278819d093a) (w 0x1b8c3b7831303aa 0x295c395871f07fa 0xf6c09c826b0d72 0x2a64a288868087))) (q (q (w 0x1ec417280431dd5 0x159443e89270746 0x225c43f882b03ea 0xb964248b951186) (w 0x10c31083b11aad 0x7540eb819d05e6 0x1c7c3c986e310e2 0x4e41358a570e3a)) (q (w 0x124c48d89b307b6 0x225c1728b39155e 0x21240fa8565124e 0x230c32f887f1056) (w 0x139a021c8ad172a 0x45c24081d797be 0x138a172c28b12da 0x8ac3d842eb8a2e)))) (q (q (q (w 0x2f7a115c87d115a 0x139c17283411afe 0x254c08b828b12da 0x1fbc43e83bd1c02) (w 0x1dac71a42f3915a 0x7d42b28ba50ef2 0xef4700887f1056 0x1bc473434190fa)) (q (w 0x38c17543b18fce 0x34643678e5b093b 0x13ac1a082f31016 0x2e5446183db0272) (w 0x10c11582fb0c56 0x22b43d8856d1092 0xd1415042f390fa 0x19ec17282eb068e))) (q (q (w 0x3b7c2f288d7129a 0x8ac17d82f31246 0x13ac1de87b11c02 0x10c456887d0ada) (w 0x21f408b81f08457 0x1e9431041f1915a 0x3c6c612826f01ca 0x1724473842f0eda)) (q (w 0x2934194829a85cb 0xb9432183191c02 0x396c2b980e3095e 0x202c68c86cf0ef2) (w 0x7d42b2887d03e2 0xf6c09c887f1056 0x18a42498b951186 0x22b44b585231672)))))) (q (q (q (q (q (w 0x26cc32f8aaf1236 0x2fc42480430456 0x22b2021c65f0d2e 0x10c05f869714e6) (w 0x8c4119864c8087 0x197c740894e817f 0x17a40f8c587162e 0x143c1e88c7f19e6)) (q (w 0x2a0460a81f083eb 0x4bc61d41f18712 0x2024104883901e2 0x3c240098009001e) (w 0x318c58b8d1b0a7e 0x2fc0fa81f11d3a 0x7c61d1865f17ae 0x8ae6318ee9162d))) (q (q (w 0x7c469e829b877e 0x3b5c685875883e3 0x3c40483d3135e 0x3c2458b80130012) (w 0x1a0430885550a7e 0x197c05f81f112fa 0x19020f8c1f517ae 0x2062172c61105a6)) (q (w 0x2dfc0f842eb875a 0x2dfc6e341f18086 0x318c68d853f05e7 0xd064298bd70cbe) (w 0x227c44d86af1419 0x25f21a3c8830712 0xf9c3088e770682 0xd06429865f135e)))) (q (q (q (w 0x3372069c0d310d1 0x14fc2b98dc7095e 0x6cc11586810a46 0x1f5419180d30002) (w 0x227c00d806300de 0x1b3c3bc8e5b16ba 0x226c1a380a90bde 0x7fc0978b170682)) (q (w 0x7c441a87f50aca 0x197c2668bd703ea 0xac41f640018086 0x2fc68d401b855e) (w 0x34e633865f162e 0x2c5c1f183e90665 0x2400784030c9a 0x14fc5bf80130cbe))) (q (q (w 0x60008bd701a6 0x7c632f83eb1a35 0x1be435a8b6d0f75 0x8f472e8ea10f1a) (w 0x22ca0fac26b0b9e 0x5da115c8371a56 0x1ad43e243419c86 0x7d454d87c4868f)) (q (w 0x34341f887c487c7 0x297a1f8c7210d6a 0x5da277caeb0532 0xeb407885979d26) (w 0x1b1652084548d73 0xeb407889a71891 0x36fc3308f168e13 0x38741ad476d97f6))))) (q (q (q (q (w 0x10bc13585d50edf 0x1fcc4b68c768ef3 0x14fc404477d8c9e 0x2f5c3f680d316fe) (w 0x137c0018f208fdf 0xbec3d88b31050a 0x1abc5e18804905f 0x1fec19a877d0272)) (q (w 0x1abe5a787ef0aca 0x1abc3fb85e1174d 0x193c2758b4f0fe2 0x29641e983588bc3) (w 0x30943b8861f0e42 0x1734217813509e2 0x37ac41946af9122 0x265a3b8c84f0aca))) (q (q (w 0x2abc3d88b1705ee 0x1dc435785890bd2 0x2e0c32f8779109e 0x2dba357c5e1026a) (w 0x3940da81d5033a 0x1c7c0308c490dc6 0x2a45be89470d9e 0x9ac76d856507b6)) (q (w 0x222442f88e3103a 0x4d443f820d0d5e 0x2f0c44941b58bc2 0x1cc788817483ab) (w 0x75609a820d03aa 0x19541a184dd0b49 0x25a430485e9155e 0x1f3c43946af8cbe)))) (q (q (q (w 0x2f0c47047718466 0x1abc60a41d583aa 0x17840da81d48d5f 0x215c6f5822a836b) (w 0x13ac2d3817d110a 0x7565c1865f0c9e 0x192c214882f16f1 0x31fc6908dd71282)) (q (w 0x22cc03985e30f9e 0x1dc45d38885117a 0x2e0c35781b503aa 0x2eec4a341b58bc2) (w 0x6d400041d582ea 0x122c27441b58086 0x6d465180008457 0x10142c940018086))) (q (q (w 0xe8c61785ff09ce 0x151c77e80e30ff2 0x6d63d780439276 0x19422c9cc6d067d) (w 0x3a2c43781b5836a 0x1abe4358e148bc3 0x25140f888871081 0xcdc485870d1a42)) (q (w 0x17fc35788b903ea 0x8f44358e0b12a6 0x14fc77041f1914a 0x2f5c1d181f10efb) (w 0x7d470147ef8002 0x17fc30886af1172 0x223c48487ef12fa 0x1fbe000865f114a)))))))))) (q (q (q (q (q (q (w 0x1fbc417c77d12d1 0x32d23f7c00117ae 0x58c627888507b6 0x6cc74e8a33037a) (w 0xe643dc83c90a1a 0x151c275866b1982 0x58c0da891882c7 0x58c62a887a82c7)) (q (w 0x6d20b1c6110cee 0x2dfc4908de90bb2 0x213a0b1c60f02c6 0x1fbc67581630bc2) (w 0x20d41ed8d4a82c7 0x28d432887f51136 0x1ee41e4850d1d3a 0x2dfc6e38cc10732))) (q (q (w 0x214c7468bd71c16 0x58e3f7854702c6 0x318c0fa8e9d1185 0x17fc62a8e6d1246) (w 0x21f42a3865f19d6 0x58c48d88ad112e 0x1cc5ae41638fde 0x151c0b1896a836b)) (q (w 0x1fbc2a389690fde 0x194435687ae82c7 0x45c27384050bc3 0x1fbe1358aea8cef) (w 0x19443d689bb1c06 0x345445c88dd0cbe 0x2e0c43587b10c56 0x1df44b548519222)))) (q (q (q (w 0x3a244478bd710a2 0x40b189111212 0x217e26087e090a3 0x44288bd7105d) (w 0x214608b89b8905f 0x6ac002810d03ad 0x2dfc40481d79982 0x28145eb8ceb1bc6)) (q (w 0x21fc428838d0fe2 0x20bc0b183530a8e 0x21ee74f8b3090d3 0x25bc42887f10fee) (w 0x20bc0b188690a8e 0x2dfc0eb8de890d3 0x213c5eb8ceb1bc6 0x37ba0ebc54710fe))) (q (q (w 0x33ac2a384e71666 0x80c2ec8d2491af 0x6ac6608e0d1242 0x151c43f8de316fe) (w 0x80c692491997ae 0x43448c8e8b1026 0x281443f88d701c6 0x75c48cc16b071a)) (q (w 0xd4c09a838d140a 0xe3446b493182d6 0x25bc05f887a91af 0x296a43dc65f0a8e) (w 0x21ec42b89191bc6 0x151c4b583bd03ae 0x58c41788691262 0x4340d58cc083af))))) (q (q (q (q (w 0x21ec5bf88d71036 0xadc43f8bd714e6 0x151c4b7887d1662 0x8fc207859090af) (w 0x214442b48698bb6 0x58e0b1882f03ae 0x20bc0b1854712d1 0x24ec6ec8afc82c7)) (q (w 0x19443db87af0d6a 0x23720ebc9530bfe 0x2146484882f8bae 0x75e48488a503ae) (w 0x21444a985ff0ced 0x2f5c3be890903ae 0x37f4633884083af 0x3c4390882317ba))) (q (q (w 0x21ac32888c90f6e 0x1a041d189111002 0x98233bc8a50cbe 0x348468d82f705f6) (w 0xe2c33b85c912fe 0x244443586af1172 0x19de4a98e0b0cbe 0x20bc275849d1a49)) (q (w 0x80c68a88b9026a 0x21fc59888230c56 0x24244358e0b0cee 0x75c3be89111002) (w 0x4488816317ae 0x14fc2a8827283af 0xaea33bc76d093b 0x198c7158e0119b2)))) (q (q (q (w 0x198e2f586090c8e 0x18f466283971c01 0x198c55786290c76 0x75c30485eb0cee) (w 0x75e0b1800110d6 0x1944777865f1e0d 0x38c19c89a10f5e 0x27141d18c6309c6)) (q (w 0x151c28689b7043a 0x221c6f687ec8d5f 0x1edc1cc87210576 0x175c40486511982) (w 0x1fec5eb896b1c16 0x1abe2a386af1006 0x371c1e483991981 0x8745eb896b1c16))) (q (q (w 0x1abc2a387f5136e 0x382c2fc8dce8d5f 0x1ee4271817917ae 0x17e62a3850d136e) (w 0x17e42a38dff0fed 0x1c846b245f98d5e 0x194431587b70d1a 0x31541cc8eef0576)) (q (w 0x175c46446af9982 0x3c644908df301c6 0x3922357c3a30d5e 0x284c46983c9037a) (w 0x33043da8c550732 0x2be444f8dc70ca2 0x2f5c4b58e0b0d5e 0x2d72357c5470cbe)))))) (q (q (q (w 0x22cc6e986d700de 0x3a740de87b7106e 0xaec1e486511bda 0x330462a83991dde) (w 0x151c705896b0cbe 0x4c74e81208efb 0x1df46e780091e32 0x5ac2a38bd712d6)) (q (w 0x17e62fc86af0bf2 0x17e405fc65f017d 0x140868b068bf3 0x1dda357ccc10356) (w 0x175c07188391b0e 0x3c640078013022e 0x1abc4908df30012 0xadc43f8bd71bc6))) (q (q (w 0x2fc2a3896f1662 0x3c476045f98bf2 0x151c61e8eb48efb 0x17e65bf85f8905f) (w 0xe2c0de8eb104c1 0x1aba130c3990792 0x1a3417d826110fe 0xc643158ded1a2a)) (q (w 0x1ee473683990a1a 0x25ac705881b1982 0x21f42a38bd719d6 0x2dfc0b181d70bf2) (w 0x4c3 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,139102515896407),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(13,105015575683230),(19,130868728892618215167950853),(20,7674638256168252850309),(26,544759510679549850211432243333),(33,1032518465624091931632480985129),(34,1612345848115683335),(37,128450951049373550557331463),(42,126457663250575),(69,126035128835749417312296977),(77,56825896815999337094086789),(78,4462669916623847844076646281920645),(81,47522051017480196892684665266186100740),(82,47522051017484428797194651016978677777),(84,227054990057503),(90,7637672709877778292871),(92,113260906021007),(95,2072739),(101,881501563393400291938766487556),(104,886396201694690895436865437737),(105,16980344991),(110,837758051981418645),(114,1823973793681547270),(119,1139536614907093149),(128,8412530502476195242009),(153,10330568516987066195975),(158,25993897505195122300600324),(177,1139547059462144087),(179,1121500773102297223),(180,963870386419851397),(183,227806659411078104409348145160),(190,626472923997139574609195368568),(208,10404368998033204142103),(210,6678505075586893078685),(218,10330568534579856269337),(221,544759509646406076895413289100),(228,6247229771624791122836547262627846),(234,257508152414182966754057306120),(235,1139547060200710231),(237,9224385467731710042267),(242,8080529676185585819798),(247,10330568523584068886553),(248,5132004293359033829209294191951913),(250,3984960646211910934569),(256,10330307299411780313096),(275,421967749017621098016838501415330152333316),(276,1139534415213011092),(277,8744747601617900642452),(283,1261048029516054545),(288,169331569106989),(290,10773132750418941878276),(291,262460819745340580137078677510),(292,14315123789751604518916),(302,810742502202318980),(303,1026915284316102788),(304,1139547060469145687),(313,1008926177124515936),(322,819750800968704134),(323,1035923583082487942),(324,1035927981531652230),(330,815235655193903188),(331,2924873),(332,2941225),(333,1139514621788848286),(334,8597029514596345782420),(342,1769972931565568044),(345,8781695134059420057773),(349,102266259734690),(352,589428548463732511108972005697780283940902),(355,1603338648727035949),(357,13134536690777708732457),(359,126034501461787381667758092),(363,8449626707038779580580),(370,1139541561568633005),(372,886454532439467932373360123908),(373,819740898182479925),(374,13208337187765825708079),(376,1387164214124249093),(377,1139530566183845940),(380,12752134319),(386,71937838568131166416920721),(408,139103389048979),(409,837769598330101906),(413,26296092093637178211598355),(416,257515709381291294091886362632),(419,1950114168015593513),(426,1121517267924459668),(433,2040039),(457,30225949719762040749342724),(458,1950092727538901018),(463,981889732597473426),(472,1116971880478351369),(474,11363433064927097757716),(479,1139514621788668061),(485,1135011022027194523),(486,138551150149788),(488,136904768659609),(495,860288145685758111),(497,762647537981720837778584281129),(498,8523220018653901873302),(503,824258248953725061),(504,15975344294123119484969),(511,887298196832829572),(512,896305396087570564),(513,124804368744580),(516,13134644787616005333065),(520,15385147564608570695757),(522,76472970819332340091953300),(523,139102919237789),(529,116561924366468),(530,125358017388676),(531,125358554259588),(539,15053002578593220976646),(544,117661570228358),(545,126457663250566),(546,126458200121478),(548,137454390378674),(549,13208413748962578186278),(551,12101951365465422479368),(558,1837526928123871308),(560,923326993851793540),(562,932334193106534532),(564,1135034664748851407),(565,986377388634980484),(566,119860593524899),(570,1878058225996800077),(572,139101979844796),(576,7859141737249454235781),(589,13208332683068297371689),(590,9335061429123894853728),(619,3837377668280903565332),(631,255046176679795866753950859272),(667,307041169819187842248950251548),(695,9335169511115428651128),(707,15436906723),(713,1607818055877165076),(715,18135842811238431282331656),(716,8597155632979373236372),(728,108202919607636518030991401),(729,13208413748962577801223),(731,131407277514886),(732,1044961022799618212),(733,1134986279256465449),(734,2029313002488157380616),(737,8560329705974331129990),(752,544994935519879236),(755,136904701305001),(763,1135037413527748780),(765,972894630655205523),(766,1130504673687797908),(770,32947139744644019507281964),(771,1639378441399271468),(778,1139548160047816861),(781,76472675581357917373481117),(782,1035932930072174726),(784,201218077605934),(794,16980451516),(813,138549740183592),(817,9335183030711477412002),(820,124259512311986),(827,76473007708334482619965536),(845,213856219611140),(846,136904768413877),(847,216055242866692),(848,218254266122244),(849,227053312335910),(850,124824173590529663033212935),(851,222652312633348),(852,224851335888900),(853,815236205016940691),(854,1878060425221546052),(856,3514653),(857,1751958533056086060),(858,3547445),(859,1860020734991491098),(860,1955517018993930215432),(861,1878035133500973082),(863,3219725),(865,3350797),(866,257515709381291294091886379016),(868,3481873),(869,10330424401798923231249),(870,31133566412661804285370376),(874,3514649),(875,3547417),(877,3416349),(878,227799103071321209012989624332),(879,9297848145814540156980),(880,3547421),(881,3514655),(883,3252517),(885,262470492295739760873408970758),(886,133711428365661814103054794756),(889,3449129),(890,3481897),(891,8301958157414907936913),(892,3547433),(893,1751958535203831884),(894,1769972933713313868),(895,1783483730447679532),(896,1819512527668027438),(897,1842030525603495980),(898,15973408927),(900,436878302859436054),(903,2531609),(904,18740564052032768300023828),(907,13208364209916567281737),(908,1121523865060974745),(912,3547447),(913,1824016129241759820),(914,3252549),(915,84628017435285879810891796),(916,1116994424628510761),(922,3547457),(923,80273342496875),(925,756685010740740136),(926,1026900988382969956),(928,170427993546774),(931,3449161),(932,3481929),(933,2941257),(935,729663412976517192),(936,954843394345042004),(937,1783483732595425356),(938,1134987379439861884),(939,963850593599782998),(940,819735405523927094),(941,1035908187637710950),(942,32040076400018327283007504),(945,12581147876616525348872),(947,3514709),(949,3383639),(950,9335083946572275892393),(951,3837386676579804168214),(952,16711442534),(953,15503646879),(955,684627416702812184),(956,3800421132487614603286),(958,10330505473189151449105),(959,1008886589873487968),(962,423386198426705951),(963,3121509),(964,3481957),(967,569509848836932697064733999257),(969,3481959),(974,1837536825003573292),(977,810728206269186100),(980,657604719426961424),(981,80273342496840),(984,1139514621721690274),(985,1949923),(988,139102919524565),(989,1387164214124421140),(990,3416445),(991,3209981195945246973981),(992,136903694672053),(994,1387164214594281513),(997,702640708921819161),(999,16711999714),(1000,138548934582325),(1004,68915560935102388437680265),(1015,108202661339699891323461673),(1020,1878056573977665577),(1028,981897982155882520),(1032,1130504673687732372),(1037,1117012568181407864),(1047,9335079445721628975308),(1052,711649014467035166),(1062,116561924366501),(1066,1139538264174731440),(1068,1337628469937086500),(1069,7268841412844082880644),(1070,99135643833552435346219033),(1071,1008921229388414992),(1072,9335174018562809831586),(1074,139102986404013),(1076,1603336997580382213),(1078,31133566403654604560826376),(1080,13208364209366676987945),(1082,9335174023513095176360),(1084,9150409303414520447096),(1085,1139534415078547637),(1091,170430141227039),(1102,76170776073269245562290324),(1112,1071984270032773325),(1120,1026940575633998021),(1123,13208364209366677250121),(1124,544992733543440404),(1125,828761848245551251),(1126,7969952807730374058131),(1127,6789226075725002719382),(1128,118761551200325),(1129,1035926876180766772),(1130,1116972980930379896),(1138,257506036793998641153001570312),(1146,981901280825409620),(1153,64382089111547529435299997),(1159,9335047910074916995096),(1172,53198639737299335484866695),(1174,8412697201091873980564),(1177,828761848849604741),(1178,855785096552554646),(1179,6936804533563372576901),(1180,6383316631413488566420),(1181,3416421),(1182,28412966809682178847457300),(1183,28412966809682178847457288),(1184,3579060201952221798408),(1185,1387155418501259289),(1186,3383607),(1187,18740379517029239962648584),(1188,2287643980713353723924),(1189,25691961310803128658108438),(1191,139100704653470),(1193,16980476124),(1194,118761685508249),(1195,56826191963905616159858828),(1196,1387141674135953433),(1197,391842306719981593),(1198,138004615635100),(1199,1062970470419103796),(1200,123709554950289),(1201,977347095474798616),(1202,1013430876733087897),(1203,1391646373744869408),(1204,16980418780),(1205,16980345020),(1206,833250051756556328),(1207,139102986346669),(1208,127005137059999),(1209,977365238222061640),(1210,2548021),(1211,828762948696793238),(1212,3416405),(1213,1139538264443338948),(1214,16980476092),(1216,126455112474729),(1217,621503028255454755554388623508),(1218,689132662241525788),(1219,1391629878721413128),(1220,139103590645948),(1221,32039854985043497118449708),(1222,104465752809644),(1223,7932928714643804070023),(1224,959370087072440467),(1225,8560320698775009263749),(1226,57732960210173972947640468),(1228,3088693),(1229,123709487784081),(1231,105015844151461),(1232,3416373),(1233,833250050884157480),(1234,139101979771037),(1235,154485410668564),(1236,187472437223453),(1237,2924885),(1238,1139511323186667673),(1239,105015642783906),(1240,136904768397481),(1242,139102986403949),(1243,1139534415078359193),(1245,3383655),(1246,2941285),(1247,1607842248488697894),(1248,139103322202266),(1249,1139534415280079053),(1251,1013428677374107801),(1252,8264974595073636040744),(1253,1013430327178428571),(1254,1139548159779184797),(1255,101166009729078),(1256,138552827191382),(1257,9187433413538822389784),(1258,1121498015665127448),(1259,138552692973652),(1260,1337602078234935316),(1261,1337603178216423456),(1262,86871619936289),(1263,2072814),(1264,170427993604127),(1265,83572547723273),(1266,3911092592480805240836),(1267,1121496924677243028),(1268,828762948898160788),(1269,139102919057565),(1270,138550679707702),(1271,62871706505693199774892168),(1272,1139514621251829917),(1273,13134545706772720951337),(1274,262470492037476320695745093636),(1275,89464348029142593159110694),(1276,10939580516),(1277,75262642718388286111776792),(1278,139103389311154),(1279,13134536684180303421481),(1280,138548666441752),(1281,1387177410411536409),(1282,9335079424828760301736),(1283,130857454665901),(1284,136904768676053),(1285,53199193175658590463164552),(1286,1121497474365440052),(1287,113260906135695),(1288,138000387637410),(1289,3514697),(1290,1337586683192967176),(1291,1950076232515354632),(1292,810733705034899477),(1293,31133566489232894025056278),(1294,99135643779503741924089881),(1295,842261101920100502),(1296,1026919676791791668),(1297,1026920776303419446),(1298,846777897297813668),(1299,100617461948569),(1300,10330415389651463372805),(1301,9335169517714511872120),(1302,99135754459968184181399577),(1303,851279847053607069),(1304,9335065910730000933012),(1306,120960977199261),(1307,15973441695),(1308,1949915),(1309,137452846637246),(1310,13134550210373489336356),(1311,828761849185280148),(1313,1121499673590669476),(1314,756683907134595081),(1315,1121500773102297238),(1316,9335097462319832858797),(1317,1265562078530797588),(1319,9187523506980572004504),(1320,7859209291242790887558),(1321,10330424401798990340103),(1322,1261089811427696662),(1323,1396163716931960863),(1324,16980492478),(1325,819741999438700567),(1326,10330505461644010881029),(1327,89464237222577360865640456),(1328,62870636653085369849487502),(1329,711616574712389655),(1330,7674624745369370738828),(1331,65288783476248604302254213),(1332,137454121574547),(1333,76169374120719644240347284),(1334,136904768757975),(1335,89464347903039054343880729),(1336,3210003715043230998548),(1338,6715317487940734992405),(1339,136904298897592),(1340,136904298913976),(1341,1062975419295621284),(1342,7674633752569565028488),(1343,262466865186095392525568417819),(1344,16711999672),(1345,963857191877664901),(1346,9150553435095270719608),(1347,79167588868105),(1348,98966516506685),(1349,896317493198864519),(1350,32644834507266018540814344),(1351,8781695141208258961583),(1352,995397782700515474),(1353,7969822193993922060423),(1354,15643401971191922327581),(1355,138553766740065),(1356,703177750965524787600768081940),(1358,123709555335328),(1359,1013430327178428573),(1360,127008761110697),(1361,1071983720075149383),(1362,2048111),(1363,7969822190145161576581),(1364,8523251547150365376687),(1365,123709488275606),(1366,65289927187903518518485139),(1367,139105000005820),(1368,68010010282024888819695752),(1369,126458199326805),(1370,126458200227942),(1371,968391031027835033),(1372,1022420481855627428),(1373,1022418282630906004),(1374,99135754568056224505733137),(1375,8523224525002509566087),(1376,453138044166158352911577563281),(1377,619027450408347908060094939270),(1378,1135011021691650204),(1379,8449437547608159715461),(1380,9335083927878497640610),(1381,828762948898250902),(1382,9334903782793958301858),(1383,626473526762809314453939830934),(1384,124257499046066),(1385,6789226077374270161046),(1386,136904768757913),(1387,6494006103054195196039),(1388,136904298659993),(1389,1139534415280119956),(1390,1071984270167023814),(1391,972894627433619589),(1392,1135007172124975158),(1393,12752093346),(1394,1135033560404377661),(1395,138548934672445),(1396,2048063),(1397,13208332683068834390054),(1398,1130533264211607716),(1399,95669055668383),(1400,1135032458745126981),(1401,125355601207437),(1402,123709823844559),(1403,100066161918015),(1405,1135032458745421929),(1407,1391671665465532452),(1408,1139540462392541341),(1409,3732416506929978754610264835981447),(1410,846777897163571333),(1412,4624934140076169162931527503552660),(1413,102762421323924269040902169),(1414,27808430103891370167140360),(1415,3579051193653321211912),(1416,229252201357332),(1417,136903627808952),(1418,262474420308376188456381071364),(1419,2072766),(1420,76472970819333990231900317),(1421,1787959290313760772),(1422,10330320812410021150725),(1423,123708816752797),(1424,1139534415213011140),(1425,968373436358566035),(1426,257510268735388608101024530440),(1427,4464580466589988864008),(1428,16980082797),(1429,10330559504839942021139),(1430,227053312335894),(1431,2287643980713756401684),(1432,9335043392732535292066),(1434,13208337187766832390185),(1435,990910679572979869),(1437,93997782959226897801060393),(1438,977398225181523992),(1439,119996218156261733401092121),(1440,1013429776952729733),(1441,9150553421901131186296),(1442,4575283472122610548780),(1443,14428987415),(1444,2072807),(1445,1697874653382606856),(1446,16980041887),(1447,136903493329049),(1448,1261024939771871240),(1449,9297978721614351212598),(1450,4464580457792821968904),(1451,16778715295),(1452,170437120548902),(1453,127558852673712),(1454,1261055726500126728),(1455,9335043396581295685780),(1456,1135012121739755550),(1457,99135754491495030974652441),(1458,1603340298196131876),(1459,99135754568059523376398344),(1460,108312969494662),(1461,10330505466592283009044),(1463,1819512527466668073),(1464,16779108542),(1465,89464348029139843910148101),(1466,10367538570177045381128),(1467,257506036793989633953746812936),(1468,127558852591782),(1469,959366236432547868),(1470,1396146123605008409),(1471,2072783),(1472,16980082861),(1473,16980025517),(1474,9335169515514481582200),(1475,7637744768021773295756),(1476,15571148963),(1477,1842018980395655174),(1478,1044962122311065775),(1479,981902380337037398),(1480,139100503318690),(1481,1121515609998917656),(1482,1139547057448984696),(1483,4624854909797813294788254985568404),(1484,2072751),(1485,257515709381282286892631638024),(1486,31435797858550565071781896),(1487,32038674249289996760563716),(1488,89464348038150891455676424),(1489,139100368945311),(1492,7674633752568625479820),(1493,16912228424),(1494,968375087236817055),(1495,1026939476591673476),(1496,1026939476591943827),(1497,139103590383803),(1498,66796287786463161051414536),(1499,16980394162),(1500,9150287705672744869909),(1502,1878131343721537604),(1503,9335178503470605254818),(1504,7969961813828573528210),(1505,16711999585),(1506,8412679160296561352741),(1507,130857454854342),(1508,2941239),(1509,197366498385958),(1510,1139530566855131222),(1511,11544051871),(1512,851279846248276125),(1513,1396198901773951014),(1514,2072639),(1515,16980287693),(1516,626473226154672392882445631647),(1517,7895918079571503816727),(1518,170427993546777),(1519,130307430326404),(1520,110629920831926336854999086),(1521,9335169515514951745656),(1522,4706088538198292787914485678538886),(1523,170431214968879),(1524,1396172513024851975),(1525,1612345848116158543),(1526,215511728767022),(1527,12544240884268098854917),(1528,131407076188294),(1529,981886983952621719),(1530,136903627571353),(1531,137451705589927),(1532,76171108312835801694470316),(1533,139105000005852),(1534,123709487833241),(1535,118761685704857),(1536,703177750449056501326776868884),(1537,954848886466486293),(1538,972895730301067417),(1539,824258249356419222),(1540,123156577591336),(1541,68915560935102388437680260),(1542,62870636653085369849487496),(1543,15237506058024617820198),(1544,1044961022799421613),(1545,129757876101284),(1546,16711983288),(1547,75264340174670879870623957),(1548,52896666541324006669254792),(1549,7261573110939566468578862659461193),(1550,762601289559132618884565319686),(1551,9335092958717722132648),(1552,69520245219352135872135336),(1553,4575283472122610548773),(1555,120960776314949),(1556,1013430876867567764),(1557,1860047126223708230),(1558,1035925232349929606),(1559,1139540463198052540),(1560,8449437547608159789189),(1561,12544240884268099248148),(1562,131405666902150),(1563,544992733207773206),(1564,1139534415280119841),(1565,2213847997219260776468),(1566,120960776315013),(1567,27808430103891370167156756),(1568,3579051193653321211926),(1569,1013430876934217881),(1570,7268863942938726662278),(1571,1135026966690889852),(1573,12544222866020157857817),(1574,1556655),(1576,136903627546777),(1577,123709823385745),(1578,2048231),(1579,118211795476633),(1580,1695934),(1581,68010047279112320812572822),(1582,1387155418501259293),(1583,70126147164355531113824388),(1584,1040455772629680294),(1585,103915929854108),(1586,139103321890973),(1587,16979976351),(1588,139103321948317),(1589,1013428677307007121),(1590,2924853),(1591,136903627808918),(1592,16980238535),(1593,9187325324955051303060),(1594,118761551667348),(1595,136903493353625),(1596,127008090284239),(1597,16711876713),(1598,1612420065218322502),(1599,16711999704),(1600,136904701681880),(1601,8302007727800557535380),(1602,16711983320),(1603,136904567431383),(1604,1013428677374107793),(1605,14497276039),(1606,136903627808903),(1607,972895730904801415),(1609,846777347407683748),(1610,127558852821190),(1611,127558852845766),(1612,1139538264443338916),(1613,70126147164364328817426564),(1614,1013430876934234269),(1615,1031424932129742981),(1616,16711614633),(1618,136904567095465),(1619,71335183677961894706487477),(1620,123709823844433),(1621,1067481219892740312),(1622,139104127328388),(1623,16711876777),(1624,9335092949369859842132),(1625,118211392749703),(1626,4464580488031875031071),(1627,1139528917520195737),(1628,9335178522160960610459),(1629,1071986467646464175),(1630,1261023840260243476),(1631,1126030761008660642),(1632,14765744282),(1633,123709823844557),(1635,136903694655641),(1636,136904298537113),(1637,136903627448473),(1638,169330495365149),(1639,16980418748),(1640,16711491737),(1641,7563957791726800871560),(1642,959367338091946117),(1643,9335083939422497161373),(1645,1117020816129425449),(1646,127557309161648),(1647,1035946675981107334),(1648,170434436194342),(1649,201218077605927),(1650,1121523865665077401),(1651,10920940888539705516040),(1652,1139534415280120004),(1653,139104060448981),(1654,1040432131384615062),(1655,7859141737249454194841),(1656,7969961814377993674887),(1657,136903694672025),(1658,136903493345433),(1659,11806195463339110563857),(1660,207261498900500),(1661,1556591),(1662,824256599485046934),(1663,15504023718),(1664,6678518580888015708305),(1665,89464348029142593159110664),(1666,7969822190145161552008),(1667,262470492295739762519723646982),(1668,136904768757973),(1670,1396172513494884393),(1671,7261360160767892013333686882713604),(1672,9187437916045448609949),(1673,10330316306611169271816),(1675,1396163717401862169),(1677,9335178522162974015650),(1678,1013428126947401881),(1679,2941237),(1680,16980435134),(1681,136904567087273),(1682,4464580457792821968916),(1683,1121522765482598606),(1684,8560320698774942154901),(1685,31133418915280303409061913),(1686,89464975227449398050234376),(1688,65289853400915678338285701),(1689,123709554892945),(1690,70124486754712069675851909),(1691,8301827550826086908040),(1692,10330361346455935025169),(1693,16980222140),(1694,16711606441),(1695,31435797822528365793714184),(1696,136904298651801),(1697,116561924366485),(1698,136903493230745),(1699,1139514621788856478),(1700,1013427028106674333),(1701,1697904892435685401),(1702,1139534415213011077),(1703,855785096552554662),(1705,118210789040287),(1706,972895730300870809),(1708,126457663250599),(1709,1878047777884643353),(1710,32644834507269867032854596),(1711,623989487689483388551498858649),(1712,37887460549781589250162963966414012573),(1713,1400675013476393001),(1715,14905203422929881440260),(1716,9150598490336890814584),(1717,10920940921525658525704),(1718,13134550210373489074181),(1719,1480737233094692327419541605974025),(1720,4464580486932229169177),(1721,99135754491495030840434713),(1722,2150079035656061487387155575750660),(1723,1842020078028251140),(1724,855784546662424726),(1725,455616947075850039990990995590),(1726,14647106637931078631428),(1728,12544200348022356475909),(1729,238049972101149),(1730,14647097629632178044934),(1732,69520245147285744533102742),(1733,569520426900938313425690534038),(1734,53803323994527478711566364),(1735,138553901129830),(1736,123709823377553),(1737,1135034108012314654),(1738,11363649242107258052628),(1739,1261023840260227080),(1740,5608368697541545656344),(1741,8264573720276410548248),(1742,6752323575429251383431),(1743,16912425067),(1744,8560329705973257527431),(1745,10920940892388331790341),(1746,824258248752439446),(1747,123709823361169),(1748,1387137825308483604),(1749,15504023750),(1750,14610384314611744284750),(1751,139103590686877),(1752,1387177408666705956),(1753,76473007717346079250292900),(1754,1035923583082487951),(1755,138553498501241),(1756,104465954168995),(1757,99514124689462),(1758,76167972019532010070442038),(1760,129757876101316),(1761,9298190405637694103591),(1762,9297875169613139968124),(1763,981897982156111924),(1764,6678424000340991131676),(1765,1819512527802261548),(1766,16912425032),(1767,981897982156128310),(1770,756690507694317608),(1773,1139533864919416928),(1774,1035947774888738918),(1775,105014904504479),(1776,8264952076524132671509),(1778,127006881947814),(1780,981897982156013608),(1782,1433759),(1784,139100369084574),(1785,119860593524808),(1786,101167217795220),(1787,139103254134880),(1788,76473376643203860638990364),(1789,138553498476640),(1790,1139531663682060445),(1792,102266461036706),(1794,1031427681043259561),(1795,96722847282313285153030176),(1796,16778911943),(1798,981897982155915292),(1799,9335083949318437355677),(1800,9335178522162302927010),(1801,6678405983748827086872),(1802,139100503244962),(1803,8264965591174996852832),(1804,1842018978516606982),(1805,123709823770784),(1807,68010047175525681025196180),(1808,16980033711),(1809,3833831032339546779526326211854472),(1810,8264843990133075779605),(1811,74961850249151015686406264),(1812,5829873772402676318229),(1813,9335097462319832473769),(1814,1044962122311000230),(1815,9150598491985956544632),(1816,9261337509270817980578),(1817,1013430876934242449),(1819,139103590228131),(1820,1044962122512392367),(1821,9297920205609078169724),(1822,55617266207344130883035289),(1823,382836208453279769),(1824,1013431426018943123),(1826,13134644787616005464132),(1827,123157382930484),(1829,16711999717),(1830,9335065932723052249140),(1831,10330505457795518857223),(1832,1261083213888143380),(1833,1116971880478416921),(1834,60150848751903525773131908),(1835,1035927981732978822),(1836,1013430876934611104),(1837,1261055726500126740),(1839,126458870603878),(1840,15033409608),(1841,62871780364728738858016904),(1843,1139534412461129885),(1845,8781695141208057848015),(1847,9187514432703187828760),(1848,1121520016233332889),(1849,75263897389754469116747945),(1850,136903694672041),(1852,139099093852317),(1853,116561924366471),(1854,136904298635417),(1855,136904834859108),(1857,76472860120867245636517928),(1858,1950114167545733140),(1859,1044949476652220591),(1863,71335183677954199131553924),(1864,9150611947249232846885),(1866,1139538263033880752),(1867,1139523417948831901),(1868,1139537711935537311),(1869,1139541563179245741),(1870,1139514621855809693),(1872,13134568225872583925796),(1874,1139541013490491554),(1875,1008892084880678937),(1876,9187523506980572004535),(1877,71636566447463096423882820),(1878,1139538811447337122),(1879,1139547610292060348),(1881,31433842382078812268691473),(1883,89464348038147043164749831),(1884,860291444757594268),(1885,1387141674136084521),(1886,89464348038147043567673352),(1887,118211795673241),(1888,1261048029516038161),(1889,1062977069368336553),(1890,1391668913867513897),(1891,1052373858783932617113202925572),(1892,136903694557337),(1893,12282331298),(1894,1130507972356915350),(1896,154485075001366),(1897,74961702823801818335027241),(1898,85772108308513),(1900,9187509996181689893016),(1902,16980410595),(1905,6198808653876867432469),(1906,6715317451105015078933),(1907,8486204891529061244949),(1910,8412471989218493407262),(1911,126459139006569),(1912,65894058146376852752597022),(1913,1035951067718557792),(1914,123157382897716),(1915,124809201172684),(1916,70125962642880394783817812),(1917,1121523864859050056),(1918,1878056573507805204),(1919,101167352012950),(1920,7637807818416556523665),(1921,9335065932723455115348),(1922,860289795288826018),(1925,1139532216055480348),(1926,1139534415614607388),(1927,14906356378520221237268),(1928,1265650589350944793),(1929,61961359370360222938153004),(1930,31435797881075160144052229),(1931,1031444175731146949),(1934,99135754496000829826842632),(1935,250090184359889945071926452255),(1938,29139004497942)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2752700,get4 s2752700 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2752700 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x38dc5fd86630ed9 0x58c0eb854704c2 0x75e09a876e82c7 0x10bc0eb426184d6) (w 0xf4c67d438b84d6 0x1eb46a58c2b0793 0x198e06d81208bf3 0x197c34083a303e1)) (q (w 0x1a040698d4703e3 0x223c1a989090cbe 0xfc43cb87ee8d5f 0x31fc452890b0edb) (w 0x223c0b1850f169e 0x9ac485476f8002 0x1abe00086ae90a3 0x34c4d8829b0d01))) (q (q (w 0x58c2f783530cbe 0x7c2357c6af0537 0x34f4447886b10c2 0x24240b186af1172) (w 0x3c440b841f18002 0x1abe09a820301e2 0x1dbe0b18d450edd 0x1cc0ea826b1bb5)) (q (w 0x43b78801026a 0x200435788a490af 0x26c4430c0010ede 0x80c42b888f0bde) (w 0x12740b1876f1002 0x1dbe00085551046 0x215e101823d0d71 0x161c1a586790c99)))) (q (q (q (w 0xde419385e309be 0x215c452869d0f82 0x33d4447880100e6 0x58c3b788b91a7a) (w 0x42aa88231212 0x7c600088dd03e2 0x262443a8647194d 0x17a43048bfb182a)) (q (w 0x169411a86b889bf 0x200426e820300e6 0x182445283d10caa 0x1554411888f0bd2) (w 0x305c63f467989be 0x4d40ea826b1216 0x200445c820300e6 0x208c33c8b4f0d3a))) (q (q (w 0x237444784df0aaa 0x58c0f885e90c12 0x26c445246798002 0x2004357c8230d5e) (w 0x19dc6a288b919ae 0x58c2f486791a7a 0x7c60f8800110d6 0x218414d85551045)) (q (w 0x34f454083831172 0x17342ed890b111e 0xa6e0f881630002 0x31fc3048c1709bd) (w 0x19e644785d51216 0x19da38cc50f0e31 0x1abc33c886b19ae 0x348c45c87191002))))) (q (q (q (q (w 0x414d89090cf2 0x23740f885c902c6 0x2f7c67441f18002 0xa6e1a2811f185e) (w 0x138a33bc3130f7d 0xd4c1c489b7030a 0x19e62858a770a8e 0x142c4db818515b5)) (q (w 0x142c56d418594ee 0x1c667528cea8d5f 0x27ca3b7c60f105d 0x138438984050f12) (w 0x30bc1d1833910c3 0x1fcc35780e30ede 0x19e44ea8e6f030a 0x142c2a3800118fe))) (q (q (w 0x60b181f114ee 0x32aa0c2c84f0e31 0x218419f46798a8e 0x38c33c8c2f0746) (w 0x19540c2823d0d5e 0x29dc0b583890a8e 0x38cc3f241858a16 0xa4c4228313042a)) (q (w 0x1b44378882716ba 0x1cc11e804310ae 0x151c0c288e11126 0x1c62021c50b18fe) (w 0x142c32a804310a6 0x29dc000816b0712 0x2b6a000c16303e2 0x29dc00080438536)))) (q (q (q (w 0x60b181f10a16 0x210c3f186771049 0x85c110821d1176 0x2d8a0c2c9b719ea) (w 0x5dc36987491952 0x30e403986af01c6 0x10bc45381851006 0x142c2a386551cfe)) (q (w 0x142c53b804311be 0x58c0f880011122 0x7c428586550bde 0x17a4684400182c6) (w 0x58c0f880010087 0x58c0f8850b18f6 0x22844e98bd88003 0x1e5c09c83f1107a))) (q (q (w 0x218c3f782610ef2 0x23dc32f888b0bb6 0x133400088ef0d2e 0xd1c3cb4163885e) (w 0x277c0c2c61f118e 0x3a94450867f0746 0x58c45a8ef902fa 0x23dc43184eb11e2)) (q (w 0x222c46c88ef0d2e 0x426688ed0cbe 0x32c4054883c82c7 0x3a6c3e28eb90e1a) (w 0x348431185e30746 0x1e0a0bec001099a 0x17fc41e858f0152 0x8f40be897d1d32)))))) (q (q (q (q (q (w 0x22d40b5838513a6 0x178c63f8ea90a26 0x222c2ed81631502 0x1a5c47b886309d6) (w 0x446c88ef11da 0x39cc32a4163899a 0x13ac2f78ca102fb 0x4476869711ee)) (q (w 0x2cc20b1c163099a 0x18ac68d41f192de 0x3c0c130c9df162e 0x218c14dc65f16fe) (w 0x19e6266800107e3 0x17541c5416382c6 0x16c45e48d0c8717 0x277c58b861f07a6))) (q (q (w 0x307c478842f0baa 0x22d432a8513070a 0x17a47578c151d52 0x23dc46c816309d6) (w 0x4476888b0d2e 0x5f460a45b1899a 0x16c434b88f70bda 0x426684eb11da)) (q (w 0xb02000c67902c6 0x3c7a0b1c6f904d6 0x3b141f1417d87b6 0x16c650389ae8583) (w 0x339a33ccddf18b1 0x1dbe11a86af80e2 0x218625783070c81 0x36ca18dc31b0575)))) (q (q (q (w 0x2478b80130806 0x21fe2a8853f001e 0x231a46bc0b103cd 0x19c6bb49198c3e) (w 0x24c60338b1c9243 0x18824a6c0671451 0x16a42d787a704ce 0x13b626a84ed0d52)) (q (w 0x25463538be71e1d 0x247a4bfc1371af9 0x2fb24cbc5f5118e 0x231c57586fd05de) (w 0x7c20c4997932e 0x17e24cec455089a 0x39c35449b3885e 0x2d3445f49b781ea))) (q (q (w 0x120c2ce49b9908e 0x10bc5164487890e 0x10646bb873e938b 0x28b6101893102ea) (w 0x3492519c15706e5 0x25fc5f44a4181e2 0xf546e586ff0d4e 0x10bc26a8d0e92ff)) (q (w 0x170402d8440949b 0x29743534a738b7e 0x8fc0134a5d81ca 0x28ce1418a329537) (w 0x2be615c82b703e1 0x2bf613e83751a9d 0xa7a526c9bb1499 0x94471e83171416))))) (q (q (q (q (w 0x1fc10d80070122 0x2d2449543178702 0x2432583c91f0d26 0x2b1c0804b1d8d2e) (w 0x55444a88070e6e 0x2b4c0b38afd029e 0xc9c43b8a3f135e 0x24041bc8a79121a)) (q (w 0x2cce1bc8a809663 0x31bc4794b399156 0x31e44604b6d81f2 0x138c63a84210a82) (w 0x23cc414850109ca 0x201c39b80f901e2 0x38c0a7815502ba 0x23062848cf28e6f))) (q (q (w 0x22ac39b8b6d100e 0x22fc48080e31662 0x176c20584d68e6f 0x392c48b4b31847a) (w 0x140447188f31662 0x22fc2f3889518fe 0x240445f87371672 0x1cdc58389268e6f)) (q (w 0x1a5c4934737923e 0x129c4ef8d9e923f 0x169c27a8c8b0886 0x3dc03986ec960f) (w 0x13f40918d2502ea 0x354c42381f91656 0x16a42d584290866 0x1edc3d686d71376)))) (q (q (q (w 0x22fc2fa82ab0ca2 0x13fc47988e30ba2 0x240439b8b1d160e 0x2b1e08f8ac6960f) (w 0x22fa59cc6951255 0x305448b4ba59a7a 0x238c5d288951662 0x2e9658988f301f2)) (q (w 0x2b3634e8acd1d59 0x24345d288ab1672 0x21dc583892714f2 0x25f2583c901117e) (w 0x20a470a8617078e 0x5dc36889a1199a 0x21dc5988073122e 0x1a5449580f9041a))) (q (q (w 0x2db4742461791c6 0x2edc5b283610f1a 0x225448b8587047a 0x2ce41bc88ab06fa) (w 0x23cc50485c90bd2 0xde444a88ab0c2e 0x22fc480891f06fa 0x201c58387370b4e)) (q (w 0x1a4c6dd838e86c3 0x2cc448b46178c9e 0x23cc53685e911c6 0x13d2414cb6d18de) (w 0xd943468b3997e2 0x1414455882902ba 0xa2c30b892706f2 0x1bb230bc807117e))))))) (q (q (q (q (q (q (w 0x26ec0bb85ab00d2 0x1eb409581250dae 0x17443288d250f6e 0x2aac47980f911c6) (w 0x26e458b81f906ca 0x249c45586931256 0x185c44a837d06ea 0x201c2d385f50556)) (q (w 0x13fc27a42ab917e 0xd84155890c8c2f 0x1cdc4808807160e 0x10a468e8b1c8557) (w 0x19443d689bb0b52 0xdfc4d189270ba6 0x247a1b0c8bf0bea 0x13da1b0c36117ea))) (q (q (w 0xd8448686ed8a0e 0x1bb21b0c8bf029e 0xd841554829829e 0x1942155c9010e6e) (w 0x189456e43619696 0x16a44de8b648e6f 0x22ae2fa85cf047a 0x35d248fc0f902e1)) (q (w 0x89c19b426584ca 0x232113c7210d6a 0x6f40d549a388fe 0x6f60ec80df0732) (w 0x18e432a41d98d02 0x18e6330853b0cfa 0x1484330853b03b5 0x110a0edc53b0cc2)))) (q (q (q (w 0x6f40d584fb0016 0x270462a86810732 0x119c2be821d03b6 0x23f20d5c53b0cc2) (w 0x19f42ff8bfb0bc2 0x236c47e85d70816 0x14ec3308bfb0356 0x32e44e041ab899a)) (q (w 0x88c29d86610afa 0x13240d581db0afa 0x13da0d5c53b0af6 0x14ec2be866103b2) (w 0x18e448241bd9382 0x133429d857b037a 0x447541ab8356 0x14841cc80dc83b3))) (q (q (w 0x76429d866115b6 0x15f433081bd0d02 0x6ae0d581db0a76 0x284c0ba8b4708a9) (w 0x6f63db87b50dae 0x76610581f90f99 0x22840edc4cd1145 0x297c17382928bc3)) (q (w 0x161a173c23d00e6 0x102c2c645b58b6a 0x26e625386408c73 0x22224decaff0f75) (w 0x344a4e0ca4513c6 0x133447a4add80da 0x3c2214aff971e 0xc0af4b078942))))) (q (q (q (q (w 0x28d62a08a34963b 0x16fa222c4f30889 0x75a279c62f0872 0x33fa5a5c271086a) (w 0x3aea5b2cdab00b6 0x15241cf43b7876e 0x16ba1cfc57d1396 0x16cc0ba803f0082)) (q (w 0x10608e8c28807f 0x13d25b6c40109e9 0x2e9628286550b6e 0xa4a5d3ce9d1d59) (w 0xa4e189807113b6 0x19640b580011725 0x23b434a88f906fe 0x1c343e249db9a82))) (q (q (w 0x2a965528c2a9777 0x127c27680f51e29 0x1dac4dd8c2b09e2 0x8f4277826d1776) (w 0xebc69e888b00e6 0x10bc2e689db0ffa 0x127e47783f111f2 0x26ec204851b132d)) (q (w 0x1b4436784971276 0x169c49f81750d8a 0x308224bc42f0b9a 0x7e441e83e91bda) (w 0x34f44458073092e 0x127c450832706f2 0x276c3fe83f111f2 0x13ba1f8c5a711de)))) (q (q (q (w 0xdb41be888b00e6 0x291c32482631142 0x20f41f4868b1d9a 0x1ff41f88123025e) (w 0x1f3a1b6c8ef13b6 0x190a1f8cb710c8e 0x178c31184c90642 0xebc0fc82930fba)) (q (w 0x1ff443183d3135e 0x20f411e85db13b6 0x447c83f10ee6 0xfc459988a087e3) (w 0xdb447885e71116 0x178c754436d91de 0x222a1f8c8f109d6 0x276c27585131cea))) (q (q (w 0x26ec48c8688893f 0xebc0918bbb1d9a 0x83400088f9092e 0x13bc41e826307d2) (w 0x228424f80731282 0x144c1f8842f0f82 0x276c3fe836d11da 0x228a1b6c4eb11de)) (q (w 0x17a462f43f18002 0x13b629e846c893f 0x5244ef85b709f5 0x21ba278c5090caa) (w 0xf6c160851b8bd2 0x197c32a84f11072 0x1e8c1c3873b0a12 0x2fd41bf8759070a)))))) (q (q (q (q (q (w 0x1dc4008800d000e 0x26843e2851a89e3 0x146e1d789e10e36 0x142428d89551061) (w 0xe143d183870e76 0x34003837f0eb2 0x13c444086550022 0x1cec3ac877104d6)) (q (w 0x445fa838706fe 0x13c6284800d000e 0x146e6868bc90fdd 0xe141a684cd0529) (w 0x219c116800d0462 0x133443145e789e2 0xebc113476b98ee 0xf543cb813700d6))) (q (q (w 0x286c277888107b2 0x1eac000851b0fde 0xdfc39d875904d6 0x219c43b876b070e) (w 0x342f387a309e2 0x21f43b88011000e 0x1c1e88422844f 0x17a42d0859f0916)) (q (w 0x89c4378233045a 0x122e3f8822790fa 0x170a276c54d09d9 0x13c6119822f001a) (w 0x428dc6931101 0x179e34b886a8b87 0x21cc31189df0a35 0x170e2e1848a8a37)))) (q (q (q (w 0x2fac39dc42d0899 0x1e8e05f88808ed7 0x141c2f3486f8d26 0x1c3ab814f09ee) (w 0x22022f3c011001a 0x15f248cc693162e 0x21ac28382170a96 0xfb434986971102)) (q (w 0x443ab82b9056a 0x170c2f3800d000e 0x122c48c87f10916 0x6ac5bf846c856b) (w 0x1a5c440886b0a0e 0x3b46c242b98d26 0x1d5c15a82b881db 0x1c008848b0b86))) (q (q (w 0x194215ac7f1001a 0x110c27e42b98ba6 0x122e346862908db 0x16e22e1c4a10885) (w 0xd3a2dcc233045a 0x2cc22f3c85316f6 0x3b1c38947f181f2 0x39c5cf49198e1a)) (q (w 0xedc13483a901ea 0xb9c52f83370f76 0x8f443b86f90d6a 0x152427442e780e6) (w 0xede242857c8753 0xe8c1d783b30bcd 0x179e116800d0462 0x34e243bc5390af9))))) (q (q (q (q (w 0x152402049418416 0x265e4da858c8083 0x13d24dac15b1581 0xc9c5db4ac18a0a) (w 0x3a407b86a69667 0x2ede28084e496f7 0x13825ddc4ff09c1 0xb4416b4bd98a92)) (q (w 0x2f7e2878d5e85af 0x2d21d4c50d0751 0x449740b5842e 0xdd413d829e97db) (w 0x305e0a58d9c97e3 0x1a7a60fc9a11999 0x24ec51e4c2581ce 0x1a40318a4c9853))) (q (q (w 0x1cde21c8736949b 0x1ae22ccc59909c9 0x9ac1ad46b98406 0x8341d785969873) (w 0x17a4305859c9893 0x9c47688174989f 0x15145834c5f80c6 0x2c1e2be85810a72)) (q (w 0x225d0c0731741 0xd8263dc5530a82 0x151472c4c9180e6 0x36c06f81c29947) (w 0x6c628f81b0994f 0xf2e0e283cb0395 0x197220cc4710831 0x8f426b4ca98bd2)))) (q (q (q (w 0x356c1d189969957 0x150427149979276 0x27cc13589be9963 0x103c48c49bf8b9e) (w 0x2822207c7c5137e 0x4441d449bf8bd2 0x32e66c187808753 0x184039847b0725)) (q (w 0x5dc0dc84db01b2 0x1ac43b381711262 0x23b2030c0f30daa 0x13642b68c7715b2) (w 0xe4e2a484e281b3 0x16dc662c3650d19 0x141464584f71582 0x2e943464cd794f2))) (q (q (w 0x141464584f706ca 0xd9427b4ba594f2 0x339e34988ae99b3 0x33a622f84670ab9) (w 0x371a641c41b1905 0x39c42be84bd0a72 0x33ae10b85111946 0x33ac4508bf503b5)) (q (w 0x9ac607872a83b7 0xff430f842f0baa 0x2ba434388a31152 0xc4c544895518aa) (w 0x205c0ed89d5040e 0x227c457851d0a7a 0x13247268dc70faa 0x220c0b584c3097a)))))))) (q (q (q (q (q (q (q (w 0x144410b857d1992 0x2b520edc511138e 0x153404e451d8bd2 0xc0c05d409d88c6) (w 0xc0e25084f48177 0x1c43668d411135 0x178c45488d3113e 0x3324441851d114e)) (q (w 0x234e3ea83130caa 0x228c26680d91141 0x34cc4694a8997ea 0x234e66488830a22) (w 0x1bbc27d894517a5 0x1c436682910852 0x22a42e4889f04d6 0x234c4518c7f0caa))) (q (q (w 0x2a244ea831307b6 0x34cc44188350faa 0x14440b58cc903b6 0x171a0edc51d114e) (w 0x3ae431a47d58f66 0xdfc62b8cb70036 0x18d64578b131412 0x2824469c5ef0711)) (q (w 0x13e231ac6351626 0xd7c1b2864d0b6a 0x2c4c504865f0c6a 0x2c5c4df8501115e) (w 0xd7e45783f1115e 0x10141f8c073161d 0x17a460a85a513aa 0x348c44188a1113e)))) (q (q (q (w 0x14241c445b59136 0x17a431ac6550cae 0xc5f24a898516 0x1224587842300ba) (w 0x16943fa8585080a 0x17b46658ca51c56 0x3ae41698a891106 0x16d41a981b31142)) (q (w 0xd7c2f0897d12be 0x16d64578b17115e 0x150c6e3863313bd 0x16d440b861513e2) (w 0x197c429895f12fa 0x182445745b5915e 0x2a2618082ba92bf 0xb6458b89df072e))) (q (q (w 0x22bc429897d0b6a 0x17b41c445b592be 0x147432c8a6d174a 0x17842da88a50a0a) (w 0x2e9446945b586be 0x14140ed865914da 0x25f61af85e112bf 0xbca56ace21115d)) (q (w 0x28f2179c5570a86 0xaf412288a90b9a 0x1a9c57786e91786 0x49c03488350f12) (w 0x2c3c5978765007a 0x205c50c8b0b1882 0x2b5468d852305e6 0x229c32f88531136))))) (q (q (q (q (w 0x288444f828b07a6 0x1fd410685b51142 0x22bc1af85e11996 0x2b5669e897d114a) (w 0x187c1358bcb10e1 0x18d42f189df1152 0xf4c2da88a71136 0x22bc2f08ad51106)) (q (w 0x27545fa4ae986be 0x2ba41a983f10fea 0xbcc44f8a21102e 0x228432f88531a36) (w 0x16d4457835f0bc2 0x2b54441897d114a 0x319c1f3894e85e7 0x2c5c45782f3056e))) (q (q (w 0x131c74a42f3915e 0x16d63318bae86bf 0x17542d7874b1439 0x12f42618dc68bc3) (w 0x205e18982908e97 0x2b024bec5ef14d9 0x28862828c8b0b6e 0x191432182e11511)) (q (w 0x56c5554a89872e 0x2ba6219845295ab 0x2dca01bc037084d 0x3b4242cc23f10b2) (w 0x2f0e529813104d2 0x37025e5c49b13c9 0x110a5e9cf170c16 0x2ea5f2c4f51916)))) (q (q (q (w 0x18c35040bb8956 0x140c27a44ab80d2 0x329625189de981f 0x32966528e4d1de9) (w 0x33ae6d58b650881 0x1baa652cca519cd 0x228267dc433085a 0x229429c8d0b899a)) (q (w 0x20d41f4889a9a1f 0x1d2a41ac12f026a 0x170a687c8a51a1e 0x228c64584f518fe) (w 0x22b445285751a1e 0x14244aa4575994a 0x255628084f4914b 0x22b417986950ae9))) (q (q (w 0x1145f44575994a 0x1cde2ef873697d3 0x15f24dac2131369 0x27922bac5810aea) (w 0x5541b74ca581ee 0x45456f4d0f865e 0x1b3618986cc95bf 0x323463780db0801)) (q (w 0x15146e34d1392aa 0x98632f82609a2b 0x140461e8d1306a9 0x346e77a88ac9a33) (w 0x317268ac5391a29 0x15ea690c7810d6a 0xa6c4764c35986a 0x218c349869711f2)))))) (q (q (q (q (q (w 0xcc24684228537 0x22641c3880c8067 0x218e07a8c24891b 0x30960a581410ea1) (w 0x348e1cb82d31e09 0x20824e0c9c102e5 0x1102697c7ff01e2 0x4ac3504a3b9476)) (q (w 0x28443264125824a 0xadc0088585064e 0x4346944d398562 0x95c2cf82e1069e) (w 0xc9c2c282810576 0x1932140cd390022 0xc9c06d83730d0a 0xa062c282810b82))) (q (q (w 0x95c2cf82e1069d 0x1a1471c82ba8d0b 0x16140088d390502 0x2b4415d4281864e) (w 0x167c694860d069e 0x1a5447d4ad184b6 0xa0c56884009a73 0x17042df8a8f045e)) (q (w 0x188c14083270b0a 0x95c6948684951f 0xffa342c3270b0a 0x96c568c5a11326) (w 0x17042df82830802 0x2a3c27882810b0a 0x100464a44f18c46 0x16141408ad104b6)))) (q (q (q (w 0x2a3e2d3858913f2 0xaea21fc43f1b41 0x107c0048669171a 0x1a14200825b0b42) (w 0x10fc5478281064e 0x13c464b84390b0a 0x8b42dc8c9a8503 0x10fc5478281000e)) (q (w 0x203a140c58509e2 0x52c55f443f83f2 0xa062ef828089e3 0x16e61938a3f119d) (w 0x1ff4342c4cd0ffd 0x222c266888c951f 0x2b4678b859c957f 0x23dc5c6c4cd1209))) (q (q (w 0xa0c21e8c60992b 0x41c08a84648507 0x14e42a28de8887b 0x325e196899e98c3) (w 0x80264dc6951221 0x4cc350420181e2 0x338c2d449319262 0x134434d444b8896)) (q (w 0x16a603180690dca 0x136a671c54f04c1 0x151440d4ca5994a 0x146c1134d298a72) (w 0x12762a3849c844f 0x1112166c2cd1345 0x153c6d3444580b2 0x268e2858bd88a37))))) (q (q (q (q (w 0x27230dc5570c35 0x17544e2409d800a 0x2a266918a88938b 0x32aa5d0c5d51741) (w 0x37d42dc4bd98b9e 0x32ae1898eb28b73 0x270219dc0e70675 0x173c0b149c182d6)) (q (w 0x317e0988c5e82c7 0xfa526c0731499 0x1744492403f8b96 0x3e44574d4591d2) (w 0x199462a4d47901a 0x353e43789ae9a97 0x176648e85d91131 0x191c50882f50b81))) (q (q (w 0x363c2e88dcc85eb 0x354625e84ac8b83 0x354e47485dd1131 0x1d62562c2af1589) (w 0x23ba602c401180a 0x12426abc8fd099a 0x163a6afc09f0c26 0x5542364d65857e)) (q (w 0xee44ac4d758016 0x15242858c9c92b3 0x35de29e8c42993b 0x37ca6bece7d113d) (w 0x138a6bfc5390a8a 0x13245d4410b8216 0x361600088fe9753 0x322c221c4431581)))) (q (q (q (w 0x363e22f8d878a0a 0x3614282854f0af5 0x363c1818ddc9b3b 0x361428281ab1b3a) (w 0x36762a78cc29b1f 0x37746cfc3030af5 0x36142a781ab1b3a 0x130c70d8ddc9b3b)) (q (w 0x265c3684da18a9e 0x24547778ec10816 0x105c4548bfb01f2 0x15fc4708da10cc2) (w 0x13fc4788507100a 0x363c4918d9d1b0a 0x19862a7851b0fca 0x260470786091d85))) (q (q (w 0xd826d0c5c91dde 0xa747434db380de 0xd412f8ddd0632 0x25bc5af89a50c92) (w 0xf144e6841715f2 0x38c07c88a903e2 0x7b42a78daf1b66 0x20142bc8da1042a)) (q (w 0x1f9427f88f10a0e 0x36146ce88e10a36 0x19844398d8f1246 0x7c6000882c806b) (w 0x97e22a841908a5 0x48c0a38c391189 0xa762668906828f 0x1434283857991f2))))))) (q (q (q (q (q (q (w 0x19942428c468cc3 0x316c4e3868b0afa 0x25be10b851107a6 0x128468685c71249) (w 0x2b64623848d0946 0x27360b586470cca 0x14e45afc4cd11f1 0x273434384a3188e)) (q (w 0x14444e3857d090a 0x25bc1ab8263042e 0x273666382f292df 0x6441cf80050105) (w 0x316c05a843d03c6 0x121462384a5097e 0x220410b88770afa 0x20e06c83870a22))) (q (q (w 0x14e405ac4bd188d 0x14442be41e3890a 0x1fa433b8906873f 0x604110882d18de) (w 0x212c0f1839f043a 0x5ac2468cf5118a 0x36606c8385115e 0xd4c53688d314f1)) (q (w 0x39c20f1c16b066a 0xe7e0c080d981b2 0x10f66378c571626 0xd740cd82c304c9) (w 0x1ac40db86dd0e22 0x1f440f98391128a 0x8f41f6870d0e2a 0xd4c495848d199a)))) (q (q (q (w 0xf4c41680fd1096 0xe442db865c8723 0x11ac180891d002e 0x50c343868b190a) (w 0x13d464586650246 0x311c4528d7709ee 0x39c429184850606 0x23e428288810afa)) (q (w 0x22621c8c80d087a 0x1cb41fe83131992 0x1f441ed8ccd1342 0x884416884b0fd2) (w 0xe440f6821d042e 0xe46406843d11f2 0xd3c0ee801b079d 0xc0c32486670b02))) (q (q (w 0x311c343868d0b32 0x151429c85b714a2 0x25546378c8d0082 0xbcc28288811a32) (w 0x3214578404194da 0x14144748073161a 0xbcc53c83831132 0x10f61a9804111f2)) (q (w 0x20b407981ed0a46 0x12961a9804111f2 0x322c3328c350d0d 0x15ec1818c4709ea) (w 0x141466146778a0a 0x23141bf8a788e23 0x141440689cd0722 0xe440f184a48723))))) (q (q (q (q (w 0x7740af87111c82 0x16dc66b868d118a 0x2b046458a6d09ee 0xe440b5850508be) (w 0x9ac63c8924894b 0xe0c44c806d128e 0x78c1ed82f314f2 0x7b41c888c5025a)) (q (w 0x141462383030b02 0x335c32a45b79096 0x87c10a87e90b6e 0x14f462383030b02) (w 0x141427b45b78a0a 0x2296510868c8e23 0x234e5368a7906ca 0xe442af81e30081))) (q (q (w 0x16dc38888d3118a 0x80c0f1843c8083 0x10429c88f901e6 0x20b438888d3118a) (w 0x19dc1c885230b6e 0x15f424285808083 0x141402084a503c7 0x27942558ae88083)) (q (w 0x133c268876b0ea6 0x10f603787e88723 0x22642f78d0911f1 0x12960208907099a) (w 0x20b411085bb0f7d 0x16ee2ed8d028b6f 0x221c425814712dd 0x32740414147894a)))) (q (q (q (w 0x2d7c041c511138e 0x1c4621084e48cef 0x2b640bd84cd11f2 0x1d5400b82e9123a) (w 0x273433b8145027e 0x1e4c37a84a50a22 0x29da0a3c1470e3a 0x10414e439f873e)) (q (w 0x1c469f891c853b 0x24943f48c810626 0x1f440a38b4111d2 0x4fc43b8c9d0eaa) (w 0x6042e489c7028a 0x29dc684839f118a 0x129414e88f919ea 0x1044838511139a))) (q (q (w 0x51c04180d8828f 0x36410e85b681b3 0x33d404188c51096 0x241c28889cd094a) (w 0x23e2041c1470082 0x20e04180d9853a 0x23a20a3c4c3188d 0x241c63f89250716)) (q (w 0x20c40684a50082 0x82c47240418a16 0x10406c429d80da 0x1eec07a82e88083) (w 0x1e4c37a871b1342 0xe7e1ad80d98e3a 0x16de282850b0af1 0x23143f887c105e5)))))) (q (q (q (q (q (w 0x203425288e90082 0x19de48e85b70106 0x10144ff82971389 0x15241aa84e9120e) (w 0x249445780f1105a 0x20342528c7f0f82 0x23a402088c50106 0x19dc47c891d0b6e)) (q (w 0x15242be429781c6 0x2ddc41681ed11a7 0x1f04457823d10ae 0x176c041880d00e6) (w 0x23e447484a5123a 0x10446285b70cee 0x15242c14297852e 0x1fa4416821f0992))) (q (q (w 0xa5c457831310ae 0x129447480730f82 0x23e448e8083101a 0x10446285b70cee) (w 0x1a6a020c5b7190a 0x8406586e501aa 0x1482010c93b0b22 0x241a041c1a70a7a)) (q (w 0x1b7c3aa84cd029a 0x3563308d050332 0x1edc39087411b79 0x221c48342978246) (w 0xa5c0a08143118a 0x1c8406a82171096 0x2ab42bc40d58f6e 0x19840bf8e3b119a)))) (q (q (q (w 0xf3c194834c852f 0x9441a8829f05a6 0x179415444a58226 0x251439583fd060e) (w 0xe8c562835d0512 0x944252835104c6 0x23141ed81130006 0xff4596872a894b)) (q (w 0xf6c1a883a30a43 0x21c414c828c8b6f 0x1a1c492861f04d6 0x24742ec881118aa) (w 0xc4c2db823504b6 0x53c46284a51132 0x7b409184cd120e 0x85c42582210fd2))) (q (q (w 0x19840898199043a 0x198410b81988533 0x16de34b892e894b 0x2f9c4bf45d99226) (w 0x1b7e332868a8cef 0x1d061f781411b79 0x2312466c3811941 0x35432847418e82)) (q (w 0x1a5c489829715f6 0x24bc1c08335113a 0x1d041a98169119a 0x38046bd40d589d6) (w 0x12041a88329158a 0x37140a2807d04a2 0x22043a0835301aa 0x3561c084cd11f2))))) (q (q (q (q (w 0x28fc1cc8ac50575 0x5a619586ab1322 0x38ec0ca86611b6d 0x2334497888102d2) (w 0x133447c838101aa 0x5a656f8dc481ab 0xa5e0a681430ea9 0x328c43b80b5138d)) (q (w 0x259205ac2170cc2 0x120c2bd44818a72 0x1514286811709d2 0x311c2868af48cc3) (w 0x1aae48984810cc2 0x17da192c2f70649 0xc9432086430b2a 0x34cc346801b09ca))) (q (q (w 0xc9625e850d0c52 0x45c1bb8381016a 0x244c2408661188e 0x45c1a98324816b) (w 0x7342408661188e 0x52c5358ac2864b 0xc9446285b9064e 0x152408b88111102)) (q (w 0xc9605a89130d56 0x85c25281690325 0x2d4489850d022e 0x5a4192884a82d3) (w 0x260c70484f482d3 0x3544838881158a 0x241c55b8c8f188a 0x152405a816901aa)))) (q (q (q (w 0x12043308c470d56 0x2d608b89130a1a 0x2d434b8b4f125d 0x35614c8db6816b) (w 0xe040ca88cb1c75 0xa5c0bf80d482d3 0x23e4266890702d2 0x38ea06ac381016a)) (q (w 0x241c06a8199155a 0xe0405a88f9099a 0x3542838db681ab 0x2d447c84cd120e) (w 0x1a5c376891281ab 0x241c06a8251052e 0x35605a88f9099a 0x3540b4cc51125d))) (q (q (w 0x2d447c84cd120e 0x1334628890681ab 0xc962db80b511f2 0x1d542668c8b120d) (w 0x3540c38113020a 0x1baa0c3c0b511f2 0x1762252c4cf09a2 0x61c0cb85070a12)) (q (w 0x44c08282971c76 0x1334483838101aa 0x136a06ac0b511f2 0xc9c1b74187894a) (w 0x16560a184f6894b 0x352c0a345b78a0e 0x9ac4928581153a 0x141c44c83db06ba))))))))) (q (q (q (q (q (q (q (q (w 0x1edc39084cd120e 0x53c42588c50ca2 0x3546a981230292 0x23e426689071b6e) (w 0x36dc28384f7016a 0x2d447c84cd120e 0x23e4266890702d2 0x5a448340d5816a)) (q (w 0x5a605a88f9099a 0x241c14b817f0531 0x35405a88f9099a 0x13dc483416982d2) (w 0x5fe05a88f9099a 0x5fc06a818102d1 0x244c26689070a0e 0x2d605a88f9064a))) (q (q (w 0x80c586853113c9 0x21b4219842d047e 0x240403985e101e6 0x115a06ac26b0816) (w 0x27420b4c29110c2 0x26ec438861f13be 0x1a220bfcc330ec2 0x5fa14cc5fd16b2)) (q (w 0x38c08788210a5a 0xc962fe868682ff 0x1644451823502fe 0x17662ed87890596) (w 0x1cc43682350649 0x102c2ec43258816 0x8d40bf82988bb3 0x9ac1658a3d1146)))) (q (q (q (w 0x1a7a2fec5d90e3a 0xbb4310879f09a2 0x8d4147828d00d6 0x10cc451817f0532) (w 0x21c424d85af02c6 0x1e343c186f91376 0x23ec2ec871d0bfa 0x23f413589010a22)) (q (w 0x11cc1c8417f982a 0x284c3b3885d09b6 0x102c3c1878b1376 0x136c23e89e48533) (w 0x1d240b442ed8816 0xbb43b487650df2 0x38c14c86390bfe 0x10cc2168325047e))) (q (q (w 0x1cc2f088a310da 0x102c0bf87ff0fe2 0x305447e826b1202 0x38c176863882d3) (w 0x1e441a889791276 0x20842198871145e 0x3542f0861f0c56 0x2404433826b02d2)) (q (w 0x8fc11a840b0baa 0x17c4329823d1146 0x35614585890b4e 0x14cc0b4c2031619) (w 0xf9c0b3875682ff 0x208451781190212 0x2b34071890702fe 0x35445b89e71486))))) (q (q (q (q (w 0x228c11a840b10ce 0x169c2f88653047a 0x195c14580730b12 0x5ac28a85db0b22) (w 0x287442e849509b2 0x1b0c04740d58816 0x1be45b98cab0586 0x133c013852f08ba)) (q (w 0xa643b3823f09b6 0x125406a878d0f16 0x102c2ed885d143a 0x2a0447f81b300e6) (w 0x13640b585151202 0x1145e5813c804f 0x5cc6b681f909a2 0x24ec20889bb02ee))) (q (q (w 0x1d343a287430dae 0x240454088ff004e 0x5ac28a80730bb6 0x2c64483402789b2) (w 0x1fc44518589004e 0xa2c26c816b0a26 0x148c5de867c804f 0x5dc586865f0da2)) (q (w 0x176c01388210406 0x2792022c0730816 0x2f0c24a80d59ada 0x24ec3a4885d143a) (w 0x2c3436886d30a62 0x102c2ed820302ee 0x3194410413d80e6 0x1141bc88b7027a)))) (q (q (q (w 0x1fc44518901120e 0x13640b585150a26 0x5fe297875c808b 0x287426d84cf092a) (w 0x284c3b3894110ba 0x102c3c6878b0dae 0xbb672284da8533 0x15b414c840b0bb6)) (q (w 0x149c0bf43259202 0x1a7c0478a9a82ff 0x102425d875f0d7e 0x9c1bc88b7024e) (w 0x80c02384951042 0x25046b5885d143a 0x1be43a4817702e6 0x176c3b487650dae))) (q (q (w 0x228c28a80730816 0x15b402282990fe2 0x240426c816b0a26 0x13640b58513064a) (w 0x98c5ce4027808a 0x8d454183df06d6 0x279c2dc8c0b147e 0xa2c4338379064e)) (q (w 0x99453740458b12 0x5b41ac408f96de 0x4b426781a082db 0x1b5c390816d02ea) (w 0x3a435086d901e6 0x1be46b58dcb01ee 0xe545bd85db00e6 0x35ac4808dcb011e)))))) (q (q (q (q (q (w 0x3a42ed80730df2 0x24120b6cb7b01ee 0x68645b80450d26 0x5ac20585db02da) (w 0x38c3f888a300e6 0xe9c04781a082db 0x102c4808b7b02da 0x35ac3f888a302d6)) (q (w 0x38c2ed80730df2 0x29ba047c0f701d2 0x294c134835d07e6 0x241402288b70262) (w 0x176c071808f0d26 0x228c039816b0816 0x1be436b87210fe2 0x7b44b087de808b))) (q (q (w 0x11401381771282 0x228c08088fb00e6 0x11636b85890fe2 0x1f7c410854f1c65) (w 0x5dc4a081ed0406 0x40447d8073004e 0x1b5c2c487f11146 0x2082047c045120e)) (q (w 0x23c07180f3082a 0x23ec1458045120e 0x16243f888a30202 0x40420a88fa808b) (w 0x3e407988a31042 0x23e2c4828b01c6 0x133c24a84b70a6d 0x1b4c3a4885d143a)))) (q (q (q (w 0x1cc2058177161a 0x23c480820b0ada 0x38ca0b6c9070366 0x5b43ef81a1843e) (w 0x241c04780270a9e 0x19443e0890482db 0x11409e87b7116e 0x40447d816d1042)) (q (w 0x2404483808f004e 0x1fc445185db0b12 0x1da43c682ec804f 0x9c20585db008a) (w 0x176c20480d4811f 0x217450e8495008e 0x2404022874d0f1a 0x341a023c0270816))) (q (q (w 0x10da06ac4330812 0xc4c472416d9c32 0x1bf43af84bb0416 0x3540b680490812) (w 0x217450e84cf092a 0x114080874d0f1a 0x228c013808f008e 0x162448080730fe2)) (q (w 0x5da013c40b0bb6 0x1152022c1711242 0x1e8437e84ab1e3a 0x22b2023c6210f3e) (w 0x16c4344408f8d26 0x188c6a586470e96 0x2d9a06ac8530f9e 0x1074274416d8856))))) (q (q (q (q (w 0x9a620289c484cb 0x342c14cc5ef1a11 0xc6e190831a85db 0x342a06ac5e301a9) (w 0x20d462c43259a12 0x18dc2bd4359892e 0x20d43468d1507bf 0x15d40f6849706b2)) (q (w 0x229c26688a10a16 0x35445483250bd2 0x76c3fa807305e6 0x283206ac2ed1106) (w 0x35444d83890716 0xbb444181db0fea 0x257c45140d5913e 0x140af40d581aa))) (q (q (w 0x119c63f8cde83b7 0xc966898bae85db 0xd6622f84670ab1 0x35617980d51c8d) (w 0x2992179c5dd16c5 0x16a406543f3812a 0x23a204c17700d2 0x3934130408f81aa)) (q (w 0x107601982e2882b 0x10ae1ad8b470b5d 0x346a21bc3d90d65 0x80c204447381aa) (w 0x214c20a88ae8813 0x23e04784730c52 0x22b404789df19cd 0x4c4727408f81aa)))) (q (q (q (w 0x1bc0fb8b5481ab 0x156254805483ef 0x12f43468d230c81 0x14ec2a58b8f0c52) (w 0x219c5fd8609155e 0x22416744158cbe 0x180c1638239061e 0x259c19c40899276)) (q (w 0x2e3a163c0fd075a 0x982167c53b0a96 0x2dfc167830f90ce 0x1a5c47d8693120e) (w 0x11ce01388ea859f 0x11f62c285df1821 0x281a25dc4ff10ed 0xddc2dc45378c3e))) (q (q (w 0x15d611a82e28ab3 0x23a2d8c54504c9 0x60c56f45d99022 0xe7e135839e8307) (w 0x34322f1c0e71629 0x1c3c10040d981b2 0x2824446420192b2 0x1ba406545fd9116)) (q (w 0x123e24785f68ca7 0x207a330c0f919f1 0xdc2355c821099a 0x23a359c04f009a) (w 0x2d440646bf977e 0x1b6600088fa8d87 0x250a374c6951171 0x14140d546eb874a))))))) (q (q (q (q (q (q (w 0x1d0602089128ddb 0x160a1b6c36d11b1 0x153c3414583898a 0x1d7e19a83888e97) (w 0x236a3e7cc51011d 0x23f454788eb0fe2 0x3cc0b447f5957e 0x2aa2408c53302d3)) (q (w 0x4406483587ce 0x20743f8882490a7 0x220e3f8891c90c3 0x23a44dc9870f75) (w 0x6c40e141018202 0x1a7634e808e913b 0x221b6c36d11d5 0x27fa44fc54d0a7a))) (q (q (w 0x228611e8a950f12 0x1972451ca2f0395 0x155c47a48a78a12 0x446d48a98a86) (w 0x26c404748ad91d2 0x17de17085f6915f 0x232e195810d069d 0x992466c50109c1)) (q (w 0x2c5a132c00918f6 0x39c21cec9fd073a 0x1a321dbc511076e 0x331c04748e58c5e) (w 0x2af4614874491eb 0x256626086429243 0x222a4afcc73011d 0x27da4b2c8890816)))) (q (q (q (w 0xfac0f349678dea 0x2540d241e7815e 0x2f6a1f5c1e70386 0x2e24200496f826a) (w 0x260e6ea889892ff 0xd3a4c3c3b31041 0x26c634386490b32 0x23f209ec0f30279)) (q (w 0x87c2c1447388e6 0x27360968b508b07 0x22b24fbc1f9128d 0xf6c59748ad8a02) (w 0x14fc2a88bcc93ff 0x28a438782f0941b 0x1cc44d42f180d2 0xbc607a82f09137))) (q (q (w 0x23a510c6950af1 0x8742af43838706 0x119c22f857b0b02 0x42e2a4810a9453) (w 0x10da3e5c2030f95 0x15342c1443787aa 0x14146358a9f1bd2 0xd8c58389548b07)) (q (w 0x2d3c0474a538a0a 0x104c12184d694d7 0x104e63884f48487 0xacc320860d0be1) (w 0x31226bc4a10872 0x2c1404745f18176 0x2a0e28b8c749503 0x160425e8c610af9))))) (q (q (q (q (w 0x7de09681f6952b 0xa606680290109 0x298406280510b85 0xa2028c055012a) (w 0x23a014c0550b86 0xedc6f44a61823a 0x22340a68a9d05da 0x60454a888b099a)) (q (w 0x160a176c51115b2 0x9c401043b7843e 0x82c11b89470da2 0x3b8c1db87d3148a) (w 0xd8c449840b0fe6 0x24ec33686388043 0x291410586d1161a 0x222420587d31382))) (q (q (w 0x20cc1018b2e8b07 0xedc2648c89102a 0x22243f980210b06 0x223c04787c1110a) (w 0x48c27b40218d2a 0x22442e48021076f 0x223c45283d30bd2 0x33641c440218d2a)) (q (w 0x22344528021066a 0x223c4458655099a 0x7740ed40218d2a 0x322c19288a506ca) (w 0x213c6438a951556 0x2c4c27585fd0a0a 0x104c6f441db9116 0x141442782610a96)))) (q (q (q (w 0x8432c43258dda 0x136419280219132 0x820edc50503b6 0x3592010c88d0002) (w 0x39438583150c06 0x1b3c3c183fd1cb6 0x20cc1ed8b2d0e56 0x87c10c88151306)) (q (w 0x125c137806f148a 0x10bc09a8b4b03ae 0xd8c449889903da 0x1a3463083de864b) (w 0x29121c4c3e918b2 0x3c9424b8815043e 0x23c1c48833025e 0x224419288850f82))) (q (q (w 0x2a542e485e903da 0x1fcc44480211a12 0x444c83631126 0x15a422e4021911a) (w 0x9c405286a90ace 0x286c188808b0dc6 0x3ec075871b0e3e 0x221c1ed81390f7e)) (q (w 0x20cc3e9881514e2 0x85c110821d1122 0x342454a85e91112 0xebc1b18893112a) (w 0xdfc442864f12da 0x133444540a595b2 0x226401080a5064b 0xc92010c88d0002)))))) (q (q (q (q (q (w 0x8644680210a16 0x14140ed82ed09ed 0x67435b40218042 0x76e26189c2814b) (w 0x22640d58b7f1bd2 0xbb601088970d26 0x22440478965132d 0x222c42789691c22)) (q (w 0x152c74143258cbe 0x260432887af064a 0x2c5c1808b7f0c46 0x13fc28387f313be) (w 0x2234010889705da 0x225c34988990002 0xbb660480218042 0xc963158cbb0d11))) (q (q (w 0x197c34482e51d71 0xe264d48c3285cb 0x2a242f483df9122 0x23c07e85231112) (w 0x197c24283250f62 0x2f5c4458d3b109e 0x183c4a98557102a 0x104e58b82ed112e)) (q (w 0x3f429183df1111 0xd8c5bf8d271116 0x213c1308543102a 0xbb444b8001111a) (w 0x13f4001802887bf 0x2d341b28423044a 0x18d42d285090996 0x30542f48c850c8a)))) (q (q (q (w 0xaec04782d907be 0x19ec1cb8d230f62 0x2c5c18083631a4e 0x213c130854313be) (w 0x44468b7f1bd2 0xa601082ed112e 0x2e042c3839d0575 0x349c18080291d5e)) (q (w 0x213c6f48b1713be 0xbb444b8b7f06c6 0x196c2098001111a 0x23a010c021111e) (w 0x291c0474029821e 0xbb62338be4821f 0x228a180c32b011d 0x4542d8411d823a))) (q (q (w 0xfa436f432b8a1a 0xf7e09c8778873b 0x23a1e0c3c1011d 0x92c047425584aa) (w 0xcce19a83328497 0x23a1c2c385011d 0xd3404743498692 0x104e499808e869b)) (q (w 0x23a2c1c935011d 0xde4047434b8696 0x45e08b808e86f3 0x23a1a7c34f011d) (w 0x255c047435186a2 0x17f649b808e8b63 0x23a090c3350241 0x42404741198232))))) (q (q (q (q (w 0x416082808e8213 0x23a086c10d011d 0xd1404741138226 0x47e08f808e868b) (w 0x23a1c0c381011d 0xdd4047425184a2 0xdde1bb808e86eb 0x23a193c327011d)) (q (w 0xeec04743298652 0xef61de808e8777 0x23a129c253011d 0x96c047425784ae) (w 0xe3e19a838e84b7 0xf3212ec33504b9 0xd0c04743cd866a 0xf161e2808e8687))) (q (q (w 0x23a1e1c3c3011d 0x290c0474635944a 0x19ee517808e8cb7 0x23a376c9e7011d) (w 0x2adc04747d3944e 0x205651f808e8fe7 0x23a3d8c7b1011d 0x2b2c047483395a6)) (q (w 0x221655c808e909f 0x23a444cabb011d 0xfbc047488b9646 0x1f663ec808e87df) (w 0x23a447cb91011d 0x2e8c04748919706 0x22565d8808e9127 0x23a44bcbd1011d)))) (q (q (q (w 0x59c04748999206 0x228e584808e82cf 0x23a481cb97011d 0x30c40474933975a) (w 0xa5614a808e926b 0x23a49bcd35011d 0xcd443a494799de 0x255e4f4808e90eb)) (q (w 0x23a4b2cd11011d 0x3bc047496d9a02 0x105e20b808e81df 0x23a4c0ca67011d) (w 0x3354047498394a2 0x270e649808e9383 0x23a4f3cc07011d 0xcd463149e9993e))) (q (q (w 0x289e6bc808e944b 0x23a517cacf011d 0x28c404749ad935a 0x28fe6d2808e9463) (w 0x23a521c3351bc1 0x26340474a459be2 0x286619a8a18931b 0x23a523ce13011d)) (q (w 0x6940474a5199da 0x299e702808e834b 0x23a4cac995011d 0x38f40474a719b92) (w 0x2a6e5ca808e952b 0x23a54fcac9011d 0x28140474aa99c4e 0x21ee43d808e940b)))))))) (q (q (q (q (q (q (q (w 0x23a556c3351d71 0x2be40474ab795fa 0xc5e18b808e9573 0x23a55dcacd011d) (w 0xcd424f47c18f82 0x198e19a8662893f 0x23a1e5c3350795 0x302c0474abd982e)) (q (w 0x2b0e5f8808e957f 0x23a2fdc5fb011d 0xcd42da49919322 0x2b26599808e8b6b) (w 0x23a565c3351a8d 0x304404745b98b72 0x2b1e563808e959b 0x23a140c281011d))) (q (q (w 0x129404744818902 0x2d605a808e894b 0x23a361c6c3011d 0x232c04745598ab2) (w 0x11f623e808e9197 0x23a1f5c3eb011d 0x2cdc04749b19362 0xb9619a82e4959f)) (q (w 0x23c2047c11d011d 0xbb208ec8f706c6 0x155447543358a0e 0x191424185a495a7) (w 0x26ac58544838c16 0x1a042ff85230c72 0x2477846818cfe 0x2acc08e49ab801e)))) (q (q (q (w 0x199c194864c9567 0x2ade4ca8ab695bf 0xeee19483bb069d 0x2be6372819b0d35) (w 0xe4a0d6c51f0359 0x2dac47343938a1a 0xfac0f3867a8a3f 0x2bf629e8da687d7)) (q (w 0x1e1e2c687870ce9 0x4582c695125d 0xe361c68abe960f 0xf8a55fc215163d) (w 0xe041a84b099a3e 0xb146b24b198226 0x35346568b20858b 0x1d9c26d4b23985e))) (q (q (w 0x227644e81ca9667 0xd6e1ad81cf06ad 0x1f0e35a87c30ce9 0x241a59bcd41116d) (w 0xeb41d788210e96 0x7c4f9474b8746 0x246437a8789051e 0x17fc3a587c50e26)) (q (w 0x2cdc2e7826b03ea 0xd8c47f888d178a 0x24142888ec911fa 0x1d2e39a8cf6803f) (w 0x7c56cc38515b1 0x7e482851d120a 0x164259bccd11209 0x2e9c4104b418f12))))) (q (q (q (q (w 0x305447e8b3101fa 0x18f25a3c65710ce 0xba252cca591a46 0x8e3dd89f30046) (w 0x3f458887910b55 0x18ac13589f11042 0x296445b8b930c3e 0x2abc1bf86550746)) (q (w 0x219c60a85e90c12 0x22341b188ff02d6 0xba632f8905166e 0xf8c1fa89670e25) (w 0x2e4a1f1c26b0582 0x22dc1bf8cf3168e 0x197c17488fd07c6 0xd8c47f816b11b6))) (q (q (w 0x274459b888d120a 0x236a174c01f11f6 0xd8c47f82e90baa 0xba659b888d120a) (w 0x281432f8b990d7d 0x2cdc4338907182a 0x1a5448282e9070a 0xb3c1f1c01f11f6)) (q (w 0x1afe014819887eb 0xebc3e885491225 0x1f4600082ce8f77 0x157477b860915a1) (w 0x198e33184f68abb 0x22da446c69711a9 0x15724b3ca5b12de 0x37ea2aec5550a7e)))) (q (q (q (w 0x4d461d49d18db2 0x183412b85a4940b 0x9ac67f892294b7 0x44824b4784c6) (w 0x11409989b6969f 0x4ce1bc8aba808b 0x2a0c4bb838f14c1 0x9541a7438f8c92)) (q (w 0xd3a4dbc3c104ab 0x3e47604a8384ae 0x24408c81ca9577 0xd8c2338d868397) (w 0x2d4612b8eca88cf 0x16cc07b8b7b1acd 0x1a0a07bc2371d82 0x19cc26d45b3878a))) (q (q (w 0x253c2c38ade8ce7 0x277c44788930c46 0x1026079840896b3 0x2362002c0051639) (w 0xd8c6ee4b1d8716 0x28643fe4b5f9036 0x128c7354b679806 0x31a434086aa8947)) (q (w 0x447585cd0cbe 0x193c1c18a771566 0x3324547468186c6 0xe0c53b8d570d02) (w 0x2dae16789048d03 0x29da340c6810002 0x148c4a94b738706 0x173431c85ff1616)))))) (q (q (q (q (q (w 0x194a4a9c36311fe 0x5dc093806914ba 0x1da436b8cbd01aa 0x23fc2e6820312a6) (w 0x356079840b06c6 0x2c2c03485310721 0x26ec509876702ee 0x1e343c1878b0dae)) (q (w 0xe46079840b0b9a 0x2dcc47f88eb01aa 0x80c480828b06c6 0x23f441087ff16d6) (w 0x35634083c50002 0x406a82cf166d 0x414c890481ab 0x2aec6c887de8a63))) (q (q (w 0x38fc41f89970da2 0x2082329c5cd0816 0x148c2a784db1352 0x23ac20580f90ca6) (w 0x2acc6648a8f0002 0x14c46ab8c9506c6 0x19da06ac2cf01aa 0x406a44d589aa)) (q (w 0x138423c882e81ab 0xd1427144798a8e 0x29dc28584790ebe 0xd162a38001120a) (w 0x11cc1b1838b1565 0xd4c1a28c95151e 0x7a06ac0d50042 0x1f4400fc0d50002)))) (q (q (q (w 0x17345a0876481ab 0xdaa1a2cc330816 0x267223cc327132a 0x14c63a9875d0e4a) (w 0x18e2329ca670041 0x4c434d46398b9a 0x2d4c45a4131824e 0x167c323867e8d03)) (q (w 0x236a2cfc6090bd2 0x7e20a864f003e 0x2c4441086d11b2d 0x137c03983a30a9e) (w 0x3e43fa88db1d5e 0x1ffc34e8d0911d6 0x34f4010864f07c6 0x11ca20ac01f116e))) (q (q (w 0x10542f488db0e32 0x7c45b8d3d0042 0x193c1f187ff10ce 0x20844338e9c803f) (w 0x236c03988fd10ae 0xf8c3ff85e90202 0x105600f88fb0c9e 0x25aa392c919066d)) (q (w 0x215c4108555082a 0x3d439288b70fea 0x236c039820d0b2e 0x23ec080828b178a) (w 0x1ffc2f488fd003e 0xd8c47f864f07c6 0x178e2f18a5e882b 0x1b5c37c8177129a))))) (q (q (q (q (w 0x1a0c2ff858f0f1a 0x10541d183a50756 0x1cc42b88210aaa 0x40446d87f5178a) (w 0x24042e485e911fa 0x23ec106836311fe 0xf8c3ff828b003e 0x178c0bb44158c9e)) (q (w 0x163c3c686d70df2 0x11cc0398b010bfe 0x193c1f187ff1202 0xd8c47f85cf0b12) (w 0xeb441088db047a 0x8341d183a50756 0x23ec32783e30ffe 0x3bf436843ab803e))) (q (q (w 0x23f41d580f5129a 0x23ec10683a3199e 0x193c1f187ff003e 0x3d403385968757) (w 0x1e245948ea080cf 0xd8c47f833f0e26 0x333c47e8bc50756 0x2b4c69745e38516)) (q (w 0xf8c3ff85e301f2 0x22da2f1c96b0c9e 0x23f45e287251d3a 0x34bc475855510ea) (w 0x23fc43380f501f2 0xf8c14587ff06c6 0x178e2f183ab0c9e 0x8342cb807311b5)))) (q (q (q (w 0xf8c3ff801f11f6 0xeae2f183ab0c9e 0x169426ec4dd0a25 0x8d45e2860909be) (w 0xa2c00f86550756 0xeae20a864f07c6 0x18242d284dd0ca9 0xf8c3ff810109be)) (q (w 0xa2c00f88fb0c9e 0x2e8226ec4150756 0x3052289c073142a 0x15721a1ceaf0686) (w 0x13741a1855116fe 0x10541d5810109be 0x193c1f187ff0516 0x22ba1d5c01f11f6))) (q (q (w 0x8220ac0210bde 0x328401044dd995e 0xc3e506830e89bf 0x7c32783e3149d) (w 0xc3c1d580210bde 0xc3e6e583fc803f 0x250c2028b330e29 0x157607c8c3a8757)) (q (w 0x2daa024c04908a5 0xaa401045e3803e 0x94e12980208553 0x1a0e08283010699) (w 0x2352392cbc91669 0x24820a1c143029a 0xe823aec5db0816 0x30340d243a18652))))))) (q (q (q (q (w 0xd2a3e8ca7d12da 0x9ac61b47f58c92 0x1de03b802090cf 0x16523aec23d0eb9) (w 0x103c41245958a12 0x103c39e48759032 0x103c48448af8eb2 0x27642dd440f9172)) (q (w 0x4441c94901847a 0xe4e30686408223 0x20ca152c2a50041 0x9ca490c14f06ee) (w 0xd8c47f49538c1e 0x1ec413a8e22933b 0xc9c1f78a810056 0x19ea4ecc25106ea))) (q (q (w 0xc9c6dc836b04ea 0x1f4c4224a0d86ea 0x1e40624a15900a 0x50417e88390122) (w 0x28343c7836b0296 0x20542dc867b135e 0x1b0c348884912be 0x29c43e689ad0052)) (q (w 0xc9c1a987d306ee 0xb460c42fd856a 0x20543bb81a50122 0xdac52381510dda) (w 0xc9c1bc8167021e 0x2ac143469187d2 0xfa44da81e9055e 0xe3c5fb808e8157)))) (q (q (w 0x145c132408f8aa6 0xc1651a83050c66 0x3b5434886971015 0x83c17e89dd0f92) (w 0xad40f6820903fe 0xe3e349880a85fb 0xe3c348c37914ed 0x56c3ff84cd0ffa)) (w 0xbf44008b4d0d86 0x289c6c483728ddb 0x7b419383e90dda 0xddb))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2072663),(2,819742003801809029),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(13,105015575683230),(15,139104932773974),(16,1376296),(17,7261984144513478249273217291558953),(19,64681257979041852273532953),(20,86321931657268),(25,14228693133),(26,1139537164662710374),(27,125358554259605),(31,886449697400281292996817920007),(32,138555177050236),(33,136904567431381),(34,123622995624119417853706265),(35,446468910588905716490641411514942850539538),(36,99135754459967082723344391),(37,128450951049373550557331463),(40,69520577224711166858862737),(42,15436669071),(48,8701401335782853755795872046882841),(51,18135842833758628912242693),(59,84121834545192),(65,1126023616598892701),(68,1032479775533247762063293653009),(69,126035128835749417312296977),(71,102032532432200174776907052967258606026069693620321446630308020276),(77,56825896815999337094086789),(78,68009641239055924328562821),(81,47522051017480196892684665266186100740),(82,15237289861050295115805),(84,227054990057503),(85,313095504281747061800474938660696909594769),(90,138548733771828),(92,113260906021007),(93,131402243891334),(95,2072739),(101,881501563393400291938766487556),(104,886396201694690895436865437737),(105,16980344991),(106,9335079445721493610551),(108,31133566376633007601950745),(110,837758051981418645),(114,1823973793681547270),(118,1787975784867209222),(119,1139536614906896436),(123,32704221404320528530961052081034044844719034540049),(128,8412152194057900466201),(130,84122639949876),(132,86321663205428),(133,1013428677709635731),(134,117107988783156),(135,1121500773102043188),(136,123709353599129),(137,84122639835188),(139,117108257234996),(140,86321663090740),(142,116556286443604),(143,117107988668468),(144,5756068780064155664437),(146,1787946096174227460),(152,1751930493294796804),(153,1139547607204642868),(158,262473816841721173208018952217),(161,9150553418602596302968),(163,9298172442926567243900),(177,1072164276793168497290850508841),(179,1121500773101920308),(180,3394583752916225695752),(182,99135754568063921825587208),(183,227806659411078104409348145160),(190,30528586948984429892411423),(191,309517049897758600050170773520),(193,959350843404001413),(194,591766472344901004296142102569),(195,841831266642862133021270769670),(208,1013430876934217873),(210,6420241645857945133108),(213,139103322202328),(214,995397782834741403),(216,995397782834733202),(218,10330568534579856269337),(221,544759509646406076895413289100),(222,933471773221264109028178599944),(228,6247229771624791122836547262627846),(229,66497856775238581174181940),(234,257508152414182966754057306120),(235,31435871731111196889497625),(236,86871082541081),(237,139103322177741),(241,123709555318944),(242,8080529676185585819798),(243,788217906391629969),(247,10330568523584068886553),(248,85770229178396),(250,3984960646211910934569),(251,36573843294902875569987601),(256,4611924725152235003912),(275,10939998310),(276,1139534415213011092),(277,8744747601617900642452),(283,1261048029516054545),(288,169331569106989),(289,3837377677626752270341),(290,10773132750418941878276),(291,262460819745340580137078677510),(292,14315123789751604518916),(293,95119098552372),(296,92919806599220),(297,125905154768936),(298,6936777507566152359988),(299,125905692565556),(301,125905155432500),(302,774711505958502453),(303,6653432566578965862610439078215684),(304,16980344994),(306,65894427121817113412665477),(308,99139185689483229163495449),(313,1008926177124515936),(320,127008962437172),(321,1040455772629557383),(322,819750800968704134),(323,1035923583082487942),(324,1035927981531652230),(329,257513593355233567821487407121),(330,689132665597231156),(331,9298127371192272715900),(332,136904298897577),(333,14228070484),(334,31433842382079911780335633),(338,8560118003803140194344),(340,8560118009300698333224),(341,7181353014),(342,1769972931565568044),(345,8781695134059420057773),(346,1335320),(348,206716307038249),(349,102266259734690),(352,626473221542612510257459929129),(354,1603338648726937645),(355,3136225744847800369181),(357,13134536690777708732457),(358,1207024624592855044),(359,14362288214),(363,1031448572636569773),(370,9335124472370241437749),(371,71947771614140412462423805525211029529),(372,963854440950579253),(373,819740898182479925),(374,126458535805143),(376,3726571094801333297157),(377,99136381680793537099407385),(378,75868876875959185482023074),(380,12752134319),(382,8486326485968006422552),(384,12013690932),(385,118761685917903),(386,185596095311121048811739793621216755843082120823185541),(391,1000352269719136422296327389216),(395,6235706646177697013812),(397,102266460979345),(402,137454792868015),(403,12282388532),(404,12550823988),(405,1013427027905290373),(408,139103389048979),(409,837769598262722613),(410,1035951624051941529),(413,3209972179399069605907),(416,257515709381291294091886362632),(417,9335174023512558182452),(418,31133566511757490439618580),(419,1950114168015593513),(420,846777896962129972),(421,846777896961998900),(422,828760198978109492),(423,846774597487591476),(424,846777896022474804),(426,1121517267924459668),(428,1135030266232471759),(429,1396146123605008411),(431,1139538262832316561),(432,4464580457792821952520),(433,2040039),(438,9187505487084369928276),(442,101717107875892),(443,101717107744820),(444,136901614297140),(448,101716168220724),(449,136901614182452),(450,136901614051380),(452,30528771529025053276741652),(453,3800421132487614603289),(454,5030602137376220988588450584231988),(455,136349643415576),(456,7241082702925541322193140550180889),(457,1071982619355644077),(458,1950092727538901018),(462,14698340511),(463,31133566345106709893292054),(464,9224227824150619832372),(468,1013427027301343385),(469,59542991199769006644076564),(472,1116971880478351369),(474,11363433064927097757716),(475,14497275927),(477,842263300809064500),(478,139100906020916),(479,1139514621788668061),(480,103915459944500),(481,139100905906228),(482,139100905775156),(484,909375),(485,623988277066311086771828523061),(486,138551149953077),(488,136904768659609),(495,3800421132487614603295),(497,117658012811350),(498,8523220018653901873302),(501,401140935628019559487767715892),(503,824251650474549300),(504,29319587400947447055491097),(505,7674624745370176069774),(506,14362550358),(511,887298196832829572),(512,896305396087570564),(513,124804368744580),(516,484608615584889532387473642854987707162649),(519,37887541590262628033770625578773684265),(520,15385147564608570695757),(521,828757449729155124),(522,16710533160),(523,139102919041076),(524,11953940565911451246596),(526,71334445664062866655125668),(529,116561924366468),(530,125358017388676),(531,125358554259588),(533,108210298805166112460169254),(539,1751958533391704108),(542,9297807599670575439881),(543,711654505246326809),(544,117661570228358),(545,9187514500331140137094),(546,126458401448087),(548,137454390378674),(549,906280312082334367367880622150),(551,12101951365465422479368),(558,1837526928123871308),(560,923326993851793540),(562,932334193106534532),(563,136904298946775),(564,1135034664748851407),(565,986377388634980484),(566,1035946125620854918),(569,68916667879307815548166169),(570,1878058225996800077),(572,455617249049014493970571624500),(574,127008962355252),(576,1013430326977044532),(577,1044961021390094500),(579,1044961022799651021),(581,1035946124547113094),(582,9298280511169976664088),(583,1135037413527888044),(587,2535556246633138598848614415646728),(589,13208332683068297371689),(590,1139532216055480416),(591,75264081897717704300724277),(593,1044962122311278799),(594,828762947891413044),(597,1787969185918369801),(605,1013430327111753888),(618,767554864691576685100643221508),(619,5030626907058704307453291515977896),(622,16711876648),(623,16711614504),(630,1013431426018992285),(631,255046176679795866753950859272),(632,8523224525002509590663),(633,1044962122311327951),(649,255037713018322819097787834388),(653,139103321694353),(654,136904567431321),(655,84633957498539099587551252),(656,2287666511357417881622),(664,3657466509564589096996329255478437743019212816),(667,127557308883055),(684,824242854515867700),(686,3136216737647471829014),(695,9335169511115428651128),(698,8707709976289488240677),(700,138552828133500),(705,855785096552300596),(707,15436906723),(713,1607818055877165076),(714,136903627317395),(715,18135842811238431282331656),(716,1049457474728665236),(719,1139547610291863716),(724,1319601424962887689),(728,56825417196149820548546612),(729,1139540462862049332),(730,564565947767408215844591796277),(731,123709487784083),(732,828762946817654836),(733,89464237222577361335427080),(734,2029313002488157380616),(736,138553901129833),(737,126457864577158),(748,1130504672009945140),(752,255046176163273530137538510873),(753,16980295766),(755,117108928127037),(760,591788537418144567137638875270),(763,1135037413527748797),(764,113945095885364726375833625),(765,972894630654926900),(766,6936804526965497307188),(770,32947139744644019507281964),(771,1639378441399271468),(778,1139548160047816861),(779,123709488275654),(781,9334975841486903722141),(782,1035932930072174726),(784,201218077605934),(794,846777897297674292),(796,13134568225872584286281),(809,1031427681042202664),(813,1121499673590530100),(816,1697903792319922201),(817,65289927061786785295138869),(820,124259512311986),(825,102763306844201000429395988),(827,6287809451553396204344469270708228),(828,113810997526687),(829,851275997957562420),(832,9298113876332685008950),(833,828752501658509364),(834,117657945415704),(840,1121520016569065524),(845,213856219611140),(846,136904768413748),(847,216055242866692),(848,218254266122244),(849,227053312335910),(850,124824173590529663033212935),(851,222652312633348),(852,224851335888900),(853,117661972529180),(854,1878060425221546052),(855,10920940906132227260433),(856,3514653),(857,855785096552194183),(858,3547445),(859,1860020734991491098),(860,238710573406298120),(861,1878035133500973082),(863,65288783381671362859958324),(865,138546787024920),(866,257515709381291294091886379016),(868,3481873),(869,10330424401798923231249),(870,31133566412661803815411720),(874,3514649),(875,3547417),(876,139103255052384),(877,3416349),(878,227799103071321209012989624332),(879,1794238),(880,3547421),(881,3514655),(883,3252517),(884,123157517148214),(885,1387155418434150425),(886,69519986852328062367047704),(889,3449129),(890,3481897),(891,8301958157414907936913),(892,3547433),(893,1751958535203831884),(894,1769972933713313868),(895,1783483730447679532),(896,1819512527668027438),(897,1842030525603495980),(898,15973408927),(900,436878302859436054),(903,2531609),(904,1031443076219043973),(907,13208364209916567281737),(908,9335101963719564255394),(912,3547447),(913,1824016129241759820),(914,11474343244838134538281),(915,84628017435285879810891796),(916,1116994424628510761),(922,3547457),(923,127008962699471),(925,99135754595081671299113028),(926,1026900988382969956),(928,138555176222816),(931,3449161),(932,3481929),(933,15975159623997469229073),(935,729663412976517192),(936,954843394345042004),(937,1783483732595425356),(938,1134987379439861884),(939,963850593599782998),(940,819735405523927094),(941,1035908187637710950),(942,30528955996465790372356113),(943,833265997897203765),(945,12581147876616525348872),(947,3514709),(949,108210962388052655999623236),(950,31133566489232894025179177),(951,10921215642754074615825),(952,16711442534),(953,15503646879),(955,684627416702812184),(956,3800421132487614603286),(958,10330505473189151449105),(959,1008886589873487968),(962,423386198426705951),(963,37782916828106975731023932),(964,3481957),(967,569509848836932697064733999257),(969,3481959),(974,1837536825003573292),(977,1335420),(980,657604719426961424),(981,80273342496840),(984,1139514621251829812),(985,1949923),(988,139102919524565),(989,9298154425771694202933),(990,3416445),(991,3209981195945246973981),(992,136903694671924),(993,1391681011582730300),(994,1387164214594281513),(997,85771570913305),(999,136903627317300),(1000,515032023742086849088814383156),(1001,100615985504308),(1002,130857387475110),(1004,68915560921586090655162420),(1015,108202661339699891323461673),(1016,3726625148993387438105),(1017,968391031027605556),(1018,1130506872912248884),(1020,1878056573977665577),(1028,981897982155882520),(1032,4612068861781056102408),(1034,828760199582089268),(1035,10920940888539839733768),(1037,1117012568181407864),(1044,123709488029849),(1047,9335079445721628975308),(1049,6789226072425796649012),(1050,1040432681274720431),(1052,711649014467035166),(1062,116561924366501),(1063,828762948495392820),(1064,8486511133003174191143),(1065,83571205922840),(1066,1139538264174731440),(1067,3726481016211514793992),(1068,32644834507252272698957829),(1069,7268841412844082880644),(1070,99135643833552435346219033),(1071,1008921229388414992),(1072,68914527485019968474677273),(1073,1769943792292634630),(1074,139102986404013),(1075,4464580496827498176534),(1076,1603336997580382213),(1078,31133566403654604560826376),(1079,1335417),(1080,13208364209366676987945),(1082,37886689664686391772209301811915726876),(1083,1013430327178862752),(1084,9150409303414520447096),(1085,1139534415078547508),(1087,76473007694823683738017956),(1089,623990693146725068796143673369),(1090,1022420481855488052),(1091,170430141227039),(1092,1022418281489924148),(1093,968361341596360756),(1094,1116972980930379873),(1095,139100503162932),(1096,16979959860),(1097,139099093852212),(1098,1026939476591665204),(1099,851269400686469172),(1100,64382089098034530724585524),(1101,30528070408617470642561044),(1102,465521675725584822268471689356),(1103,1013431426018943109),(1104,309515538334565630801816657949),(1105,4624934140076169104380334099824692),(1106,1121524415421145278),(1107,1121523864993988761),(1108,9335047913376740253780),(1109,3948067158065498464297),(1110,1121515618522071112),(1111,310367761530363595476730972761572304658473),(1112,1071984270032773325),(1120,136903627563161),(1123,13208364209366677250121),(1124,544992733543440404),(1125,959370085729984564),(1126,1121517267924459716),(1127,6789226075725002719382),(1128,118761551200325),(1129,1013428677709660317),(1130,1116972980930379896),(1131,7637807818416556556433),(1138,15503843518),(1146,136903694426164),(1152,250085953045702788528489005064),(1153,4624854908890749959165362425724980),(1159,9335047910074916995096),(1164,93393320049403090404974596),(1167,10330559516384881221654),(1168,7932924204995788873780),(1172,53198639737299335484866695),(1174,8412697201091873980564),(1176,983009019209883096316450643986),(1177,968375087236636724),(1178,8449437545957482864692),(1179,70124486700667223738982452),(1180,6383316631413488566420),(1181,3416421),(1182,28412966809682178847457300),(1183,28412966809682178847457288),(1184,1261030437329993745),(1185,1387155418501259289),(1186,3383607),(1187,7859141735599247138868),(1188,2287643980713353723924),(1189,25691961310803128658108438),(1190,10330415394599735599109),(1191,139100704653470),(1192,51513832081297834987249344203748065284),(1193,9335119977568653656160),(1194,136903627808966),(1195,828762947757178932),(1196,1071984268555976849),(1197,391842306719981593),(1198,138004615635100),(1200,123709554950289),(1201,977347095474798616),(1202,9187437916044307701812),(1203,963870386418819095),(1204,16980418780),(1205,16980345020),(1206,6530877072654526980148),(1207,963857185367072791),(1208,127005137059999),(1209,977365238222061640),(1210,2548021),(1211,828762948696793238),(1212,3416405),(1213,1139538264443338948),(1214,136904298913961),(1215,8560329691126360490116),(1216,65288783381669163299807284),(1217,7859209280796557885492),(1218,689132662241525788),(1219,963856090553565245),(1220,139103590645948),(1221,32039854985043497118449708),(1222,104465618534452),(1223,7932928714643804070023),(1224,959370087072161844),(1225,8560320698775009263749),(1226,57732960156126928792879156),(1227,8458391268877382425687335111139353),(1228,3088693),(1229,123709487784081),(1230,136903559790678),(1231,105015844151461),(1232,3416373),(1233,1121520016569172125),(1234,139101979771037),(1235,154485410668564),(1236,187472437223453),(1237,981897982155931678),(1239,105015642783906),(1240,71939683422703414664134708),(1241,113945095885364726577160217),(1243,6567820099297731452980),(1244,1062963875161890992),(1245,3383655),(1246,32644834507255021478117396),(1247,136904567349461),(1248,959367337286344756),(1249,846777346602336308),(1250,99135717629532080812924953),(1251,1013428677374107801),(1252,8264974595073636040744),(1253,1013430327178428571),(1254,1261038134314082312),(1255,101166009729078),(1256,123159664599136),(1257,9187433413538822389784),(1258,1121498015665127448),(1259,138552692973652),(1260,9334876752948447191092),(1261,1121512867729973332),(1262,86871619936289),(1263,2072814),(1264,170427993604127),(1265,83572547723273),(1266,3911092592480805240836),(1267,824254949345116212),(1268,1031424930250530868),(1269,139102919057565),(1270,138550679707702),(1271,62871706505693199774892168),(1272,1139514621251829917),(1273,13134545706772720951337),(1274,262470492037476320695745093636),(1275,18740379517028690206834696),(1276,10939580516),(1277,75262642718388286111776792),(1278,139103389311154),(1279,247715573772001300),(1280,138548666441752),(1281,1387177410411536409),(1282,26296350433634148407255060),(1283,130857454665901),(1284,136904768676053),(1285,53199193175658590463164552),(1286,7010614028955859263540),(1287,113260906135695),(1288,138000387637410),(1289,3514697),(1290,8486326488716785467416),(1291,1950076232515354632),(1292,702645110458195989),(1293,31133566489232894025056278),(1294,99135643779503741924089881),(1295,842261101920100502),(1296,138552828133473),(1297,1026920776303419446),(1298,103915594154037),(1299,855784545856962612),(1300,76170628643448889009627289),(1301,9335169517714511872120),(1302,46525008308859377800759587000132247560),(1303,626473526762809309505466318900),(1304,9335065901383682261044),(1305,8523251546600273862791),(1306,120410818732189),(1307,15973441695),(1308,1949915),(1309,1126017567943016582),(1310,13134550210373489336356),(1311,824250001542791220),(1312,36573843204818238504640534),(1313,8264825944947502260245),(1314,139100234694708),(1315,5608481308422950846488),(1316,9335097462319832858797),(1317,1265562078530797588),(1318,1022569908321455219912766332937),(1319,9187523506980572004504),(1320,1040432130579152948),(1321,1121520016703529120),(1322,1261089811427696662),(1323,1396163716931960863),(1324,9335124487766290178210),(1325,1044961020786090036),(1328,117108525670452),(1329,711616574712389655),(1330,7674624745369370738828),(1331,1031427681043161140),(1332,137454121574547),(1333,136903493099572),(1334,136904768757975),(1335,89464347903039054343880729),(1336,5756073231430671646748),(1337,8781695141208057888974),(1338,6715317487940734992405),(1339,136904298897592),(1340,136904298913976),(1341,1062975419295621284),(1343,262466865186095392525568417819),(1344,846777896961876020),(1345,8449455560357066211380),(1346,9150553435095270719608),(1347,79167588868105),(1348,1044949475578585250),(1349,896317493198864519),(1350,32644834507266018540814344),(1352,995397782700515474),(1353,7969822193993922060423),(1354,55617007907890002828402740),(1355,138553766740065),(1356,703177750965524787600768081940),(1357,1139547057448484916),(1358,123709555335328),(1359,9335083927878497484852),(1360,127008761110697),(1361,1071983720075149383),(1362,1860124092037652550),(1363,7969822190145161576581),(1364,74961850249135622187843636),(1365,123709488275606),(1366,860291444220592181),(1367,139105000005820),(1368,68010010282024888819695752),(1370,126458200227942),(1371,69822218352273220539940916),(1372,139102986395700),(1373,10330559527381406785553),(1374,824251650810110004),(1375,123708816744605),(1376,136904298913990),(1377,55314850262481736611979316),(1378,138551150108828),(1379,8449568153646620778548),(1380,139103389016116),(1381,9297843628468399939605),(1382,1044961022799355956),(1383,990910679572783156),(1384,71335183677961896652873934),(1386,1013428127954034847),(1387,6494006103054195196039),(1388,136904298405940),(1389,1139534415280119956),(1390,10330361345906179227665),(1391,15168135220),(1392,1135007172124975158),(1393,12752093346),(1394,1135033560404377661),(1395,138548934672445),(1396,99135754595077822269685767),(1397,13208332683068834390054),(1398,1130533264211607716),(1399,95669055668383),(1400,1135032458745126981),(1401,125355601207437),(1402,123709823844559),(1403,100066161918015),(1404,10809931654726976323588),(1405,1135032458745421929),(1406,123709756252305),(1407,981902380739707084),(1408,1139540462392541341),(1409,3732416506929978754610264835981447),(1410,138555109081185),(1411,136347495702615),(1412,888917421988829625818294951977),(1413,102762421323924269040902169),(1414,27808430103891370167140360),(1415,3579051193653321211912),(1416,229252201357332),(1417,136903627808952),(1418,262474420308376188456381071364),(1419,2072766),(1420,6936736970222039244852),(1421,1787959290313760772),(1422,64076868860713881187983385),(1423,123708816752797),(1424,1139534415213011140),(1425,1139534415213011132),(1426,257510268735388608101024530440),(1427,4464580466589988864008),(1429,10330559504839942021139),(1430,227053312335894),(1431,2287643980713756401684),(1432,3726625148993387438100),(1434,13208337187766832390185),(1436,1076486769276018822),(1437,93997782959226897801060393),(1438,977398225181523992),(1439,119996218156261733401092121),(1441,9150553421901131186296),(1442,4575283472122610548780),(1443,9150616450848994435111),(1444,2072807),(1445,3837386685925652897799),(1446,16980041887),(1447,139104865665144),(1448,1031424931056074804),(1450,4464580457792821968904),(1451,16778715295),(1452,139103523061812),(1453,127558852673712),(1454,1261055726500126728),(1455,981897982155620454),(1456,1135012121739755550),(1457,99135754491495030974652441),(1458,15504023687),(1459,954848893110493205),(1460,108312969494662),(1461,16644751446),(1462,7969961802832651796612),(1463,1819512527466668073),(1464,16779108542),(1466,10367538570177045381128),(1468,127558852591782),(1470,1396146123605008409),(1471,2072783),(1472,16980082861),(1474,9335169515514481582200),(1475,7637744768021773295756),(1477,1842018980395655174),(1478,136353804124245),(1481,1121515609998917656),(1485,257515709381282286892631638024),(1487,32038674249289996760563716),(1488,89464311009554755215458329),(1490,136904298913975),(1492,8301823051074750234764),(1493,16912228424),(1495,1026939476591673476),(1497,139103590383803),(1498,66796287786463161051414536),(1499,1121514519011033236),(1500,9150287705672744869909),(1501,1013430876867567812),(1504,7969961813828573528210),(1507,130857454854342),(1511,11544051871),(1513,8523427206229543993549),(1514,2072639),(1515,16980287693),(1516,3800484180133484503060),(1518,170427993546777),(1519,623997043697225916067610132633),(1520,110629920831926336854999086),(1521,9335169515514951745656),(1522,126458334470350),(1523,170431214968879),(1524,13209264929842041118727),(1525,1612345848116158543),(1526,136347764326487),(1527,12544240884268098854917),(1529,981886983952621719),(1530,136903627571353),(1532,76171108312835801694470316),(1533,139105000005852),(1534,123709487833241),(1535,118761685704857),(1536,703177750449056501326776868884),(1538,534855082711522775972787028022),(1543,118211795796121),(1545,129757876101284),(1546,16711983288),(1549,7261573110939566468578862659461193),(1550,762601289559132618884565319686),(1551,229253879078941),(1552,69520245219352135872135336),(1553,4575283472122610548773),(1554,7822243730107432730708),(1555,120960776314949),(1556,15385052987366054633508),(1557,1860047126223708230),(1558,1035925232349929606),(1561,12544240884268099248148),(1564,1396172513025007638),(1565,2213847997219260776468),(1566,120960776315013),(1567,27808430103891370167156756),(1568,3579051193653321211926),(1569,1013430876934217881),(1571,1135026966690889852),(1572,37782510770018034500403208),(1573,12544222866020157857817),(1574,1556655),(1575,1121522216464916676),(1577,123709823385745),(1578,2048231),(1579,118211795476633),(1580,1695934),(1582,1387155418501259293),(1583,3800358072195683131399),(1587,16979976351),(1590,2924853),(1591,136903627808918),(1594,118761551667348),(1595,136903493353625),(1596,127008090284239),(1598,1612420065218322502),(1601,8449622214436684669076),(1602,16711983320),(1603,136904567431383),(1604,1013428677374107793),(1605,14497276039),(1608,36573843294895179055702036),(1610,136353804877944),(1611,860288146155643045),(1612,1139538264443338916),(1613,136354475253880),(1614,1121520016568869021),(1617,1013428677710028960),(1618,6896281736338326593711902633959430),(1619,6936696433976968110220),(1620,136904567357624),(1624,986407079945412756),(1625,118211392749703),(1626,4464580488031875031071),(1627,1139528917520195737),(1628,194069506990109),(1630,1261023840260243476),(1631,1126030761008660642),(1632,14765744282),(1633,123709823844557),(1634,130854300344471),(1637,136903627448473),(1638,169330495365149),(1639,16980418748),(1641,7563957791726800871560),(1644,972895729831321783),(1645,1117020816129425449),(1646,127557309161648),(1648,170434436194342),(1649,139103321735325),(1650,1121523865665077401),(1652,1135030266232430748),(1653,127008962691278),(1656,7969961814377993674887),(1658,136903493345433),(1661,262474421489152474352848510994),(1662,824256599485046934),(1663,15504023718),(1666,7969822190145161552008),(1668,136904768757973),(1670,1396172513494884393),(1671,968375087236694163),(1673,9187446939736102576260),(1675,1396163717401862169),(1676,1121517267924459682),(1678,1013428126947401881),(1680,1589817401732931613),(1681,105016045478050),(1682,4464580457792821968916),(1683,1121522765482598606),(1684,9150598491986426708088),(1685,31133418915280303409061913),(1686,89464975227449398050234376),(1688,65289853400915678338285701),(1689,123709554892945),(1691,8301827550826086908040),(1692,123159664631894),(1693,16980222140),(1694,16711606441),(1695,31435797822528365793714184),(1697,116561924366485),(1698,1135033558257049705),(1700,1013427028106674333),(1701,1892571),(1703,105015642783865),(1704,1071980420265459854),(1706,972895730300870809),(1708,126457663250599),(1709,1878047777884643353),(1710,32644834507269867032854596),(1711,8117504253867792375965),(1712,37887460549781589250162963966414012573),(1713,1400675013476393001),(1716,9150598490336890814584),(1719,1480737233094692327419541605974025),(1720,4464580486932229169177),(1721,99135754491495030840434713),(1722,1035946125621125267),(1723,1013430327178403993),(1726,1121520012541624372),(1727,1013431426489106504),(1728,12544200348022356475909),(1729,238049972101149),(1730,139103657705574),(1733,569520426900938313425690534038),(1734,53803323994527478711566364),(1736,123709823377553),(1737,1135034108012314654),(1738,11363649242107258052628),(1740,5608368697541545656344),(1741,8264573720276410548248),(1743,1013430876934693071),(1745,10920940892388331790341),(1747,123709823361169),(1748,1387137825308483604),(1749,15504023750),(1750,14610384314611744284750),(1752,1387177408666705956),(1754,1035923583082487951),(1756,104465954168995),(1760,129757876101316),(1761,9298190405637694103591),(1765,1819512527802261548),(1766,16912425032),(1767,981897982156128310),(1775,105014904504479),(1778,127006881947814),(1782,1433759),(1787,139103254134880),(1788,76473376643203860638990364),(1790,1139531663682060445),(1795,96722847282313285153030176),(1796,16778911943),(1798,981897982155915292),(1803,8264965591174996852832),(1804,1842018978516606982),(1805,123709823770784),(1807,68010047175525681025196180),(1809,3833831032339546779526326211854472),(1810,8264843990133075779605),(1812,5829873772402676318229),(1814,1044962122311000230),(1815,9150598491985956544632),(1816,9261337509270817980578),(1817,1013430876934242449),(1823,382836208453279769),(1832,1261083213888143380),(1833,1116971880478416921),(1834,60150848751903525773131908),(1835,1035927981732978822),(1839,126458870603878),(1840,15033409608),(1841,62871780364728738858016904),(1843,1139534412461129885),(1850,136903694672041),(1852,139099093852317),(1853,116561924366471),(1855,136904834859108),(1863,71335183677954199131553924),(1864,9150611947249232846885),(1867,1139523417948831901),(1870,1139514621855809693),(1875,1008892084880678937),(1877,71636566447463096423882820),(1879,1139547610292060348),(1883,89464348038147043164749831),(1886,89464348038147043567673352),(1887,118211795673241),(1888,1261048029516038161),(1893,12282331298),(1894,1130507972356915350),(1897,74961702823801818335027241),(1898,85772108308513),(1900,9187509996181689893016),(1902,16980410595),(1906,6715317451105015078933),(1907,8486204891529061244949),(1910,8412471989218493407262),(1913,1035951067718557792),(1917,1121523864859050056),(1919,101167352012950),(1920,7637807818416556523665),(1925,1139532216055480348),(1926,1139534415614607388),(1929,61961359370360222938153004),(1931,1031444175731146949),(1938,29139004497942)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2752700 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe3e1a989fb071d 0xa1c405837906dd 0xc9c1c783e70d26 0xde41688b02871f) (w 0xf0404a880b0cb6 0xb4619389af0d26 0x257e04a832115ad 0x316426489ef001d)) (q (w 0x284415d83a10352 0x14c13f867b12be 0xe3c1688373009e 0x14e3f582b5064e) (w 0x1ff20d4c5491b4d 0x5743ff81a9099a 0x7f43e480530fd6 0x1bb43f681f31b32))) (q (q (w 0xb460f682fd1002 0xf0404a8ca71139 0x1324063438f8562 0x12fc31984ac818f) (w 0x330433d8809088a 0x1ff42a4810b038e 0x5543ff80df099a 0x31c04b80910eee)) (q (w 0x2ea433d40c7856a 0x214048802d069e 0xad44008327018e 0x28440598808805b) (w 0x274059ccbf0cca 0x37c37b80b2813b 0xb405d809d0eee 0x14c1688a47071e)))) (q (q (q (w 0x366440082b503da 0x1f240f987eb05fa 0xb637687ed03fa 0xaec3bb80df0741) (w 0x9d41c785fd0fea 0x265423c8583141a 0x14e1ba87eb148e 0x26bc18e824b1585)) (q (w 0x14c13d807506d6 0x7f43e4802d06ea 0xc9c37687ed03e6 0x2ac2016c2b503da) (w 0x13344108053829e 0x2761bb881f1046 0x20f42668053107d 0x2a5404e81f31082))) (q (q (w 0xc9c157824b128e 0x14e03f837703da 0x270404ec4cd1079 0x2af40f9883f1072) (w 0x14c41981411242 0xad41bb82fd0fa6 0xc5c35540b3805a 0xc8c5078d368177)) (q (w 0x31e03f877f08ca 0x2cc06389c10175 0x2484419836b0282 0xad41938053135e) (w 0x2af41bb87d305fa 0x28343554053805a 0x63c711814f06d2 0x9444e0807d1632))))) (q (q (q (q (w 0xddc0f683270226 0x1ea40fe88388167 0x50408285588177 0x2af43e980b30176) (w 0x81c0f987cc8167 0x1f4c15a80530166 0x27441f4053805a 0x16c5498d1d0a1a)) (q (w 0x1f4c4f38a3f050e 0x143404e40b386ee 0x20fc41c89810177 0x2cc0a7814b0282) (w 0x81c0f988410f9a 0xddc3e982fd03da 0x2102063c053005a 0xc4c59340bb8176))) (q (q (w 0x6643e6884900ba 0x98c05d89810f82 0x210c4d785cf06d6 0x20fc41c89e90826) (w 0xa40a7814b0282 0x210450a880f0166 0xddc3e982b5064e 0xea461240b38042)) (q (w 0x5040a5801510b6 0x26040c187dc8177 0xddc4c281990176 0x1f7c4c087568217) (w 0x53c1bb810b099a 0xfd2085c1410296 0x306a0c1c02d029e 0x104c4dd88ef135e)))) (q (q (q (w 0x25cc05d87ad13d2 0xc9c55a84cd0572 0x53c28686ab06ee 0x71e26688f68177) (w 0x143428881830176 0x7f401082b50216 0xbf402980c70166 0x308205dc02d03da)) (q (w 0x26bc3c7836b1416 0xa4048838f00f2 0x2ec41187e10efe 0xad4193814b0282) (w 0x2cc0fe83770fa6 0xbf40168053018e 0x3474355407983da 0x63c01481171046))) (q (q (w 0x28fc143804f00b6 0x14c063807913ce 0x7b417e802d06ee 0x289c0578db4805b) (w 0x203c6c683e903d2 0x7b419383530f96 0x14e016820303f2 0xa1c1f382ff0d19)) (q (w 0xfcc25484fc80b7 0x20f425f84cd107e 0x14f42a685491356 0x16c1b989af1b4e) (w 0x362c41881d903da 0xb40fc832700a6 0x12fc0568a6480b7 0x25429e854d001e)))))) (q (q (q (q (q (w 0x362c41889af1b4e 0x28443454079864e 0x1e41b9827f12be 0x362c0ec883100b6) (w 0xb40fc81ed064e 0x42441c405b80a6 0x20cc4ca827b0826 0x289c4bb8eff06de)) (q (w 0xc9c029805b06ea 0x23b2029c02d03f2 0x23ec04b84cd011e 0x3c0451380ab04e6) (w 0xfa467e81e5021e 0x208c43587e11082 0x5ac0f6832700a6 0x80c0fc820d0416))) (q (q (w 0x1f640624053805a 0x30b41438935015e 0x4640ab832706ce 0xc1202dce170122) (w 0xdac1bc811905f2 0x95203cc3e9064e 0x23b403c81a50cf6 0x21ac193805b099a)) (q (w 0x56c47d8e170232 0xdd450685fc80b7 0x210470b83e900b6 0x270a02dc8230fc2) (w 0xdac13a81a50496 0xc9c1ba8a0d1b72 0x2143e8407987d2 0x31646c884c909da)))) (q (q (q (w 0x1e603c83e90f52 0x316455f86df0011 0x9e01388da810b 0x55c0a8808500f1) (w 0x7e4101805300b6 0xb40b5820b041a 0x27203cc3e903da 0x227a042c83f0352)) (q (w 0xe3c4d78da718b2 0x5540ae88390232 0x1e40ec8831010a 0x7e4101805300b6) (w 0xb40b5820b041a 0x204c577407983da 0x38340d788d6810b 0xac435585450a72))) (q (q (w 0xadc54881e6811f 0x2740478084813b 0x56c0a88d9107d2 0x16c03c87cb101e) (w 0x8340fc820300a6 0x7b4016816b0416 0x32fa029c773005b 0x70c3fa8bf30562)) (q (w 0x20d454a867b15e6 0xc9c1bb82270052 0x1f5202dc2810b4e 0x16c0b0805700b2) (w 0xb40f686231a96 0x24dc1f7405980a6 0x37942f282331caa 0x9f41ba83271542))))) (q (q (q (q (w 0xd4202cc02d00b2 0xf9c4d7867b1272 0x18c4346405b86ca 0x16c48180798cf6) (w 0x4406d80df156e 0xa040f6832700b2 0x7cc3f64059805a 0x10fc3f5405b8406)) (q (w 0x1434085408580b6 0x7b40f981fd0d56 0x23e0298059010a 0x1f3441e850d1301) (w 0x20fc41c8207099a 0x27604281ed14e2 0x50404e8227011d 0x164042837709e2))) (q (q (w 0xb42d3832706a6 0x199c347405980a6 0x70c44f81b10c5e 0x1e603c80910396) (w 0x202c047c6931b31 0x15b4016836303f2 0x14c02c814f00b6 0xe3c4d7807880b7)) (q (w 0x20c441c81d90232 0x574042805b0fda 0x14c02c814f02aa 0x2002029c02d03da) (w 0x1664ee884103f2 0x244202dc14f02b6 0xd8c106807993a2 0x16e016805300b6)))) (q (q (q (w 0x16c40586971b35 0xd8c1a98059039a 0x6c202dc053005a 0x2bcc0e18b7107c2) (w 0x19ec54a87f51146 0x5040148835156e 0x16c3e98377044e 0xa042d381ed064e)) (q (w 0x7fc407405b805a 0x7cc411409d8412 0x5ac3e9809d1b36 0x27602d805306a6) (w 0x2ae76a8ea71001 0x14e029805b013a 0x16e01687730109 0xc8427e84d71355))) (q (q (w 0x20c41b18ecb163e 0x20f2042cd4b0c46 0x21441f84cd1a92 0x29440fc81d90992) (w 0x7b401680530ee6 0x15b40d9808e810b 0xb404283631016 0x9543bb408580b6)) (q (w 0x83c3e480950b62 0x7b40d98801148e 0x23e33d8059034a 0x16c43bf811904a9) (w 0x82c10687e1012a 0x8bc0d2867b011e 0xfa451983e519fa 0xc9c02d808500b2))))))) (q (q (q (q (q (q (w 0x16e016805303da 0x2161bb80290b71 0x41400a81f31071 0x13c404285b90226) (w 0x14c02d87d306ee 0x1f82016c327005a 0x2002029c7c9041a 0x202a02dc20b041e)) (q (w 0x202a042c84903f2 0x16ca047c82b0406 0x211204ec54f0c22 0x842e98eed0502) (w 0x20fc53c8840815b 0x305401080010202 0x20f2057c3791a7a 0x2ce0718e290452))) (q (q (w 0x358205dc6971081 0x27420b8a311572 0x2cc1e2854f01de 0x20fc0b580bb01c6) (w 0x27605788490002 0x2741b080731075 0x21240168021015a 0xaea04ec84b015e)) (q (w 0x299c12585870662 0x213c52887b10c6a 0x263c4ec883902aa 0x441f809d06ea) (w 0x276193884b1062 0x254a056cd4f162d 0x224405640af8202 0x19fc55780ae815b)))) (q (q (q (w 0x155c2a18dce815f 0x2ee2aa88a88167 0x110a063c5eb12f5 0xd8c643842508be) (w 0x37e2c489f881b7 0x37c39e82e70719 0x1edc36b872701c6 0xd8c46a85dd0ca2)) (q (w 0x843d5838b10e6 0x5ac1a983ff0462 0x1a4c3aa40df8eae 0x41643788d481df) (w 0x271206dc3ff01b6 0x1dc401087f90e8a 0x21f4348850b1cea 0xad439e84050d26))) (q (q (w 0x1eac00087550bce 0xffc06d87570836 0x194414c887c8217 0x1d6c2e6842f0bf2) (w 0x42c3ac80df1bca 0x117c220822f056a 0x1d5c3d580010eaa 0xffc20d873d01b6)) (q (w 0x407740df884a 0x1d5c06f804311aa 0x13343a840df81b6 0x36c3ab80df01df) (w 0x37e34a877e81b7 0x36e1ff87a301b6 0x1d52085c0010ead 0x5ec27c40bf817e))))) (q (q (q (q (w 0x1dfc272888d17ea 0x100406d8b210a06 0x1d540858755017e 0x43e00087548217) (w 0x139427085550241 0x544080802082a3 0x282428085e90bde 0x1dfc0858777111a)) (q (w 0x1d5c3aa80db1642 0x2fc3a7410b821e 0x84063873c821f 0x36c20185dd0bae) (w 0x80c733801482a3 0x141c3bb80f91a4a 0x277c5b681230c56 0x11ac57f840109fa))) (q (q (w 0x1d4405f846508c2 0x1dfc08781510216 0x33820a8c7550d2e 0x13e4135873d1676) (w 0x1424010849f180a 0x100406d84031996 0x54440d8b5f0ea2 0x1184235810b15fe)) (q (w 0x265a0abc0bf08ca 0x247c61f86d10a46 0x586106840b01f2 0x5840bdc12309f9) (w 0x1734010897d0efe 0x206c5af84010fe2 0x1d542358aff02a2 0x43c05f846508c2)))) (q (q (q (w 0x55c3bb810b0ea2 0x31e063849e8217 0x206c063810b0e79 0x11ac06d840302a2) (w 0x2fc23284610eaa 0x29e4080877e818f 0x43e000801e8217 0x14a05fc011017d)) (q (w 0xd8c693405380b6 0x54608d826480b7 0x18120abc45f17a5 0x3fc12141838be6) (w 0x63e0998a9e81ff 0x5fa0d8c5cb0895 0x84c1f5417f8a56 0xd4c4e788ce8367))) (q (q (w 0xe1c01041c3864e 0x820ecc65d0397 0xc7c01041e58bde 0x7a6126802083cf) (w 0x820fec24b0041 0x17ac01041ff8bda 0x89e2f28020841f 0x82117c37d0041)) (q (w 0xc6401042318646 0x1fe03f80208467 0x8203ec07d0041 0x1d4010407b80f6) (w 0x90e128802080eb 0x82125c37b0041 0x9d4010424d86ea 0x95613b802084a3)))))) (q (q (q (q (q (w 0x82132c2790041 0x93c010427584fa 0x9de13d8020849f 0x8213cc3810041) (w 0xa84010427b8706 0x9fe14f802084fb 0x8214cc2a70041 0xa2c14240218546)) (q (w 0xa1e1458286850b 0x1d7a12ec28b04b9 0x17d4023428b8516 0x31c05f8b58808f) (w 0x2b243ac429f8eaa 0x278444988388543 0x1edc39080bf04d6 0x37043ad820f0ca2))) (q (q (w 0x16742e485e911aa 0x1d5420180db0c12 0x100c150829f018e 0x1a5405fc755018e) (w 0x2fa14fc273018f 0xa8e46a82a18d26 0xa7a153c2530b41 0x1184232846b190e)) (q (w 0x1a4c46a429f91aa 0x168416e825c856f 0x14240ec42d18b3a 0xa7e150829e85cf) (w 0xa9a142c2fb0509 0x79467242a7841e 0x2fc06f82f98396 0x1d5a06fc2a111aa)))) (q (q (q (w 0x2354284850f01de 0xf5468642fd8542 0x180c4a289bb01a2 0x1cf43e281f50e1a) (w 0xe143ac82d1075e 0x100c06d80bf06fe 0xa8446a83630eb6 0xa8446a865d01be)) (q (w 0xbf447a40d185fa 0x3ba0fac2a111aa 0x1d6c21788af19ea 0x2fc1d787ab06c6) (w 0x3442f480df03ea 0x2462077c2a111aa 0x2f7c3e2875101fe 0x3bc1748ac1180a))) (q (q (w 0x17a439e81f5075e 0x37c17e80d10b92 0x1d6c200846108d6 0xa8446a8363056a) (w 0x2fc33580db02d6 0x37e536877e81a3 0x3443bb87f10f55 0x7d62f482d081df)) (q (w 0x3bc39e829f020a 0x1682077c40301b6 0x83c14f8105845a 0x8b6077840301b6) (w 0xb4639e85d70f55 0x356a174c22d0ca2 0x3e420586390ce6 0x35c217ec93b12f2))))) (q (q (q (q (w 0x3e4330858b0ce6 0x1eaa17fc7af12f2 0x24ec17f858d0816 0x2fc16882e90f5e) (w 0x8b439e80d10eee 0x79406380de845b 0x8b446a80ef01bf 0x1d440f28a0881df)) (q (w 0x1cc624422d81de 0x7d439e823d0f56 0x4844d1877f045a 0x36c05f8bb701c6) (w 0x1d4406887770806 0x48615180ef81de 0x1cf411e80730d71 0x19542f481e50f56))) (q (q (w 0x2fc00a869311aa 0x36c4d180d10eee 0xa8a00ac0bf056e 0x1dfa00ac0150a16) (w 0x5600a80bf818e 0x1d4409084cd0ead 0x31e20a8015802a 0x1ddc063838b0f55)) (q (w 0x31e1b1875b01a2 0x1d441bc8a77017d 0x540638759099a 0x37c3ab40bf91aa) (w 0x412063c8d5017e 0x100c06d829f0bd2 0x36e05f875711aa 0x3443bb83790215)))) (q (q (q (w 0x2fc3ab801511aa 0x57a06fc0db018e 0x2294529810583ba 0x1dfc536850509ee) (w 0x36c06380df0202 0x2fc3ab80d10eee 0x1ea2085c01511aa 0x14140f6820b12c2)) (q (w 0x36c06381010efe 0x2fc3ab80d10eee 0x13ea090c01511aa 0x178421485050246) (w 0x1eac08587510816 0x2fc3ab81010efe 0x9ac06d873d002a 0xd8c3ad80df0eb2))) (q (q (w 0x31c068877711aa 0x1eac039812103aa 0x173c06f875904d6 0x1d6c06380db0e7a) (w 0x3443bb88d506c6 0x82063c2a1017f 0x3b2a06dc1e7049e 0x307c41640df9102)) (q (w 0x4866c187b68217 0x26da0eac3c1069d 0x26a0fac6490232 0x7746ef81df0782) (w 0x2ee454c409b8232 0x250c1e241df9056 0x15aa116c6b50746 0x25e43bd857303a2)))))))) (q (q (q (q (q (q (q (w 0x35c34f8c4b0eea 0x6dc00c847708f6 0xe8c22d85290372 0x224a0e8c03d099a) (w 0x1ad443e88491286 0x11640e8429f8746 0x23406083fc83a3 0xff2046c0190746)) (q (w 0x73c0e8808d0586 0x35c34d86bd053e 0x14b40dc81b70032 0x2ee40bb8171007a) (w 0x1b5c370822d1056 0xf61d1816b0e6a 0x6600e80190db9 0xaea00ec23d1379))) (q (q (w 0xa3a046c1e70466 0x1d1437880650092 0x3061d783388093 0x35e299840b0f0d) (w 0x4c0078009017d 0x193c0f18a9d08ce 0x14146cf40bf8a0a 0x182c20d85a4839f)) (q (w 0x236c0008dcc83a3 0x8b62a2841b1776 0x118c0ab8d850b81 0x17442a2841b1776) (w 0x118c0ab422d845a 0x1f9c1188644853f 0x1c5436a8ec10543 0x130c40583af067e)))) (q (q (q (w 0xa8e33e892f01c6 0x94c568864709ce 0x17540e8860b046a 0x8b4473829f1246) (w 0x106c231845f0b92 0x8b6285850d0a8a 0x1c5c22a84990a61 0x1b4c4dd874909a6)) (q (w 0x139c07181770d9e 0x11bc2488097011e 0x8b42c484d90ada 0x2414491842f124e) (w 0x1cc2a2841b1776 0x142c286880b11ce 0x2f630584c5017a 0xb6c1118aed16ad))) (q (q (w 0x12442bf8ecb013e 0x230c05e84c30c16 0x1434405887d0716 0x106c5dd89051246) (w 0x27e28588e70a8a 0x139c11a82a304a5 0x83c56885a50c8e 0x1434231845f0c16)) (q (w 0x142c47385450836 0x27e2318157013e 0x124416d803104b9 0xc6261860b0b46) (w 0x34140cb814b018d 0x52e53187fa817b 0x2022081c103018d 0x40a0abc5390a8a))))) (q (q (q (q (w 0x53c0cb819319e2 0x4fc0634103954e 0x1e4c011413f828a 0x1c744d0893b0dea) (w 0x7fc17340238e36 0x65e08d8d12828b 0x2ebc0028cc50cb1 0x3214484422d8b12)) (q (w 0x16c253822d053f 0xe7c26e422d92aa 0x2db445c84211212 0x1394116815302b6) (w 0x242c4358c8b032e 0x31bc09183631002 0x1404d8c58832f 0x31bc4358589175e))) (q (q (w 0x2b3c2a9827314c2 0xa7c1b182ed032e 0x259204dc91106a6 0x22e2116c15516d2) (w 0x13d421d822d0136 0x29842a984e504e6 0xd8c1768197159e 0x1d0204dc91118de)) (q (w 0x106c2744197821e 0x17a4488422d8aa6 0xade20588a08547 0xb4648889c918ed) (w 0xe7a16dc1e503b1 0x1c9468642e7826a 0xbfe21087f285d3 0xb2a05ecd310179)))) (q (q (q (w 0xd42182c23d0b26 0x79218bc1130486 0xc6632a86590516 0xc761548e570549) (w 0xa6218fc1ff0cad 0xa661b8836f192e 0xcb41b882510575 0xaa2191c8cf135e)) (q (w 0xcc60f2832d83ce 0x28f219fc1cb09bd 0x242419b85cd18da 0x8d40fe824f075e) (w 0xdd626688ec86cf 0x23743b688b919ea 0xcfe1b1890b067e 0xcfc2668a6b11d9))) (q (q (w 0x193c15183d0867f 0xa8e1ba833f1212 0xd5a19fc25312ad 0x1e2186c30d1b96) (w 0x24a203cc4eb0546 0xa6415242a380ea 0xdac691827c8533 0xdee24e826086eb)) (q (w 0x3bcc3498b491225 0xe0625089b886fb 0xf144768e251a49 0x413980af17ae) (w 0x2be0b58b7f0cbe 0x21ac76588671171 0x28e405743839122 0x2be1c1890b0c46)))))) (q (q (q (q (q (w 0x2bc09680ad1171 0x21ac449884103f2 0x121419240ad9226 0x183c69d867d0f62) (w 0x2ecc2c340af8cbe 0x27f458b8325872e 0x9cc62a8a45129e 0x2b44008921015e)) (q (w 0x197c43588931122 0x2b648986d916fe 0x1edc35a87c51211 0xe0e1d6890b0572) (w 0x25a4666853f11d9 0x343445c8df90706 0xae43db87210d6a 0x2c5c62a83d31216))) (q (q (w 0xae21c1c65f1472 0x2f5c4768df70242 0x4865bf838304e6 0x242432889990f89) (w 0x208c4d286150746 0x2b41c182730242 0x2b64898b7f0cbe 0x9cc51c8df9162d)) (q (w 0x208c5bf886b1d2e 0xae62a182608243 0x1e6c303863911b9 0x23b41d1833901da) (w 0x9cc2378bd7134a 0x22e45f482410572 0x2dfc43588230242 0x24ec3db86b50e42)))) (q (q (q (w 0x19443d689bb0f5e 0x4864898b491216 0x9065bf886b06f5 0x23b44848ccd0241) (w 0x19443db86b50482 0x18ac4f841219226 0x33341078a591046 0x1ad40908609199e)) (q (w 0x2b443586510f6e 0x2b6489824111da 0x29144a783250c99 0x2b44498b17111e) (w 0x1a4c489865f1692 0x28e2056c86b06fa 0x1dac61141218c56 0x11b2120c6390b22))) (q (q (w 0x7f41544273829e 0x13e12a804f0576 0x95631483030c85 0xa5e281829709ed) (w 0xc0e11382651c59 0x31a056c6970159 0x26004800f0026 0x2dfc130854b0a76)) (q (w 0x19ac3d180ad001f 0x326442a884c8027 0xe6c323808d0b3a 0x19ac3d1898917f6) (w 0x34b2192c20f0c12 0x190a1bdc0710626 0x8cc2e2863d1d56 0x99611382650c4e))))) (q (q (q (q (w 0x13d21bec8651d95 0xe412e43838702 0x3c5c5eb882e8073 0x6ac59085471b3e) (w 0x2bd40a3438589fe 0x51e28383350af6 0x1fa46d38ccd1059 0x1b5c35a8acb1d82)) (q (w 0x203405686510f6e 0x19121c3c6930026 0xe36107860d03ce 0x2f3c4628bdd1095) (w 0x1a4c3d1838d1d96 0x82c0de438f8026 0x12bc26487e900de 0x37c19381d4837b))) (q (q (w 0xdec35788c5046a 0x3cc4168da70fd2 0x1a4c1c78c9101c6 0x19443db86f90e42) (w 0x2b4009857f03da 0x20b46d387e883ab 0x1a4c056840901ee 0x26ec3db86d70026)) (q (w 0x28f431c82c90f5a 0x3de32887af1276 0x217470c84750f39 0xfc16480f71922) (w 0x24745788639147a 0x2b42bf81ed03aa 0x1b5c009869311d2 0x26ec3d7893b0f6e)))) (q (q (q (w 0x19443da8a130f5a 0x20341c38651037a 0x24944748d45028e 0x4c05686930536) (w 0x153454e8c46807f 0x19443d7810b043a 0x2b428380b5066a 0x3de00986931a8a)) (q (w 0xd8464880630391 0x136c26883f90816 0x1edc35a8acb1192 0x203432887af12f2) (w 0x82085c6930026 0x98c02e87e90462 0x212c5be89cd03ee 0xe347658bcf118a))) (q (q (w 0x1e8c009820f04a6 0x9ac21541478d26 0x1eb44dd87b70e42 0x19ec41641c98ca2) (w 0xd8407180f3069e 0xb41938b51055e 0x1cc0e488c501be 0x4c34987a3028e)) (q (w 0x19443db86d70e42 0x115c2d48244828f 0xb2412084751ae6 0x30a43568bef099e) (w 0x25e4474891d15e2 0x6f40a341c99276 0x26ec509810b0392 0x19443d787ad0f6a))))))) (q (q (q (q (q (q (w 0x23a46a280f7101a 0x2b4349829b124a 0xfe01f85230026 0x15e207bc4bd1451) (w 0xfe009803f0d26 0xbdc210848f0701 0x42e00d83ed09ca 0x77475f829702f2)) (q (w 0x51e25386870cce 0x260c2cc895d069d 0xc6c52086430702 0x20b40a38223101a) (w 0x12840918c8b1a8a 0x31640ee886f03da 0x2bd42a48a9d1556 0x129c34386670c92))) (q (q (w 0xfc27f8be50c2e 0x31a0a3c013015a 0x16dc75f81790216 0x31640ee8af51916) (w 0x199c27f8a9d1556 0x42e30b84a70d0e 0x11320a3c693028d 0x5e62bd84af184e)) (q (w 0x231418383931d95 0xf4c4258cb507fa 0x31643148207138e 0x1eec62381f1097a) (w 0x5e429c85450a92 0x14342b68d330fd2 0x10bc0b582b5015a 0x284c3db8735124a)))) (q (q (q (w 0x2d416786510f6a 0xfc00981470d26 0x1c0c0ce8394837b 0xff43d3884b0622) (w 0x12f410381b1138e 0x1eec62381f10926 0x5e429c85450a92 0x34cc34687e907a6)) (q (w 0xfc056850d0ada 0x1edc39a842f1256 0x2bac17787b51426 0x6f448e88c70c3e) (w 0x351432887ad1376 0x23a40a382cf016a 0x5e60098693124a 0x1144a6873f0831))) (q (q (w 0xe340f682f3138a 0x162421780ad0afe 0x132421e8454808b 0x28b40f841b1895e) (w 0xbcc4e2854908e2 0x6c41c6804500e6 0x1b5c50988c51d96 0x19443db87b51366)) (q (w 0x1e8c01f84d9015a 0x24940a382cf085e 0x1162c480130d26 0x51c16789b30ca1) (w 0x6c60098693124a 0x3c5a0dec12f16a9 0xfa45ab8aed18b2 0x13243f441c9873a))))) (q (q (q (q (w 0x6f4039806f071a 0x18340e4802d1096 0xfc0568ecb04ae 0x1a4c0a382cf0f46) (w 0x212a01fc0450026 0x231c5ae861f0e0a 0x1eb436b89bb149a 0xfc48e86510f6e)) (q (w 0x23144928147059e 0x214c34980130362 0x4c34988e91a8a 0xfe0a382cf02f2) (w 0x36c40ce86b70e19 0x22c462340458772 0x28420a3c5df0e6e 0x99404685bf0566))) (q (q (w 0x199c3238623044e 0x311c10e8b1e82f3 0x3f428380f7105a 0x2cc42bc88f91596) (w 0x2afc42541b191f2 0x4f45aa882d025a 0x2b400986931256 0xdc1a7413d80e6)) (q (w 0x267c16a82d30922 0x231406f86130c82 0x1a342bf81ed027a 0x6c436186670c92) (w 0x31545788afb02f2 0x188c0a3891d0f46 0x352c47488f90af2 0x2b42618693007e)))) (q (q (q (w 0x5a441640378026 0x1cc01b85230a9a 0x2bec0bc81b10d86 0x188c0a38af1123a) (w 0x23a447c857918aa 0x2b46a586930f46 0xfb201bc013007e 0x13f417d836903c2)) (q (w 0x311c21c85c71aa2 0x1a343238667006e 0x2b46a5857918aa 0x1a4c009803f0c46) (w 0x128417d8e30806f 0x36ac67f81470882 0x1e8c6a585df16ca 0x37e311868d18aa))) (q (q (w 0x2d5409a812f1b25 0xb3c539822700e6 0x143427f81ed101a 0x1514261857b0afe) (w 0x23a43118d4b188e 0x1a4c62a8647006e 0x4f600980ad007e 0x163a0a3c4ff18f1)) (q (w 0x1fa418d86410bfe 0x188c3d1823d0d5e 0x12f448e8c550cce 0x1ebc49d87b70df2) (w 0x37c23482270ca2 0x23a4056803f027a 0x20520b4c6930026 0x2314394872701c6)))))) (q (q (q (q (q (w 0x2d7442587730cf2 0x5a436180b500e6 0xb3c32887b70dae 0x4f42348227028e) (w 0x192401b88e90f46 0xfc34980df18aa 0x2bec00980ad0c9e 0xfc00980ad01be)) (q (w 0x177c45840138d26 0x2d6c50382f4806f 0xac040403f8c46 0x23e4441880c8057) (w 0x2b633686388103 0x186412c841f15d9 0x24941c588c481bf 0x1a342538be4827b))) (q (q (w 0x336a0b4c4ff0c2e 0x12f431486430726 0x13e027827c82f3 0x220d8c5390afd) (w 0x184c32041bd897a 0x106c01841d58986 0x22018c6470a8a 0x13fc54e84bb1946)) (q (w 0x1dc03e801483c3 0x18d20fbc32f03e3 0x574252424183fa 0x902122c24d04ee) (w 0x23ea120c24d0786 0x322c59c425980f2 0x296c5e742658d1a 0x1f40634297841e)))) (q (q (q (w 0xeec119804f0552 0x1a0c1078029152a 0x1f32027c25304f2 0x22119c21f042a) (w 0x78c004429b83b6 0x141c19a80f7043a 0x316436f800883c7 0x2c60588008856b)) (q (w 0x120c00484bd19b9 0x1902164c20f04a6 0x199404142cf8c52 0x1c00680c68107) (w 0x183474740078022 0x2dfc487837c801b 0x463fb880d1d3a 0x3a74004854306f9))) (q (q (w 0xcb216acb7f1d2e 0x87435f42f383fa 0xda4691827e85ef 0xc4612c880085f7) (w 0xfc27984c30011 0xc6e6a58c550c8e 0x2dfc0578a390011 0x2f1c04682b2865b)) (q (w 0x89c3118a3712e2 0xedc61c43619a96 0xdf62688b1486f7 0xe1e3328c790011) (w 0x19a21c7c3c11505 0x368c6c043938652 0x69e0d381b2872b 0x23120d9c4370491))))) (q (q (q (q (w 0x2d94142424996c2 0x6ac14d428599fe 0x18ac3d8429b96fe 0x1602196cccf065a) (w 0x5e4004439f843e 0xc8410f8afd163e 0x352c01b80088743 0x56465940378c46)) (q (w 0xee60378d6e8753 0x9841e1c53f0011 0x521e8cbd716fe 0x1d403d81c50346) (w 0x8c46698553012e 0x356402b84fc802b 0x7ac00581ae80af 0x83c00d848e80eb))) (q (q (w 0x199c04682550702 0x18a457a81dd0d0e 0x2aac1e88be502d2 0x1c0f0861709fe) (w 0x1c113831a8347 0x24c03d80c8835f 0x2341c682230b6a 0xf844d783e91d7e)) (q (w 0x5a40f08aab0346 0x185c64585c300aa 0x6bc5f28af50a92 0x24b203dc00709fe) (w 0x205c3ed40938cca 0x34608a80d08193 0x456281811718e9 0xeb44898cb71045)))) (q (q (q (w 0x2c40664169875e 0x22058c21319a6 0x2c666980b10982 0x8f461440cd8462) (w 0x7162ab80088347 0x195a066c2130199 0x1c1304255845e 0x2c141e8c52304c3)) (q (w 0xf96117831e87c3 0x12ac1f5c42d0ea5 0x1d145958177089a 0x8bc26f43ed8da2) (w 0x2bc42e68d5c87df 0x184c3228487123a 0x24258842d0c0e 0x1b7c4c587990c8e))) (q (q (w 0xf6421b8c590d16 0xd8c492892b07a6 0x35721f9c2bd11d2 0x1d4c30384b1085a) (w 0x2bc41788b1b0f36 0xfd6474892b123a 0x1834127841d0b49 0xfcc4a543f983ce)) (q (w 0xfe448e85cd07ea 0x23a40f283a3074a 0x23e41b18925041a 0xc3a1d2c1e7057a) (w 0x5dc03483b90d4e 0x251436a872d17ce 0x1c3438a89a1024e 0xaf41d289431876))))))))) (q (q (q (q (q (q (q (q (w 0x317c71f884b179e 0x3e410683ef0d02 0x23a41b189251256 0x282447c85290a4a) (w 0x2032187c00703ca 0x794187848d114e 0xc3e1e883e10d2a 0xe9611e859313e5)) (q (w 0x1a2c24580571d99 0xd8c1f4815b18b2 0x14241bf810282b7 0x148c13089248207) (w 0xee61f083630d2a 0x23e2081c14f0205 0x148c0038d1904c2 0x326401c859c87e7))) (q (q (w 0xf8201ccbfb0c8e 0xe21f9c69507e6 0x3af201cc5e90c12 0x10b4391898b16de) (w 0x1bac6d4857108aa 0x1b4c4d086f50e92 0x175403981770da2 0x2b2c406820d11d2)) (q (w 0x14a429283d11256 0xffe2848c8487eb 0x3b41f543f587ea 0x284c0248571089a) (w 0x27cc5ec878b1276 0x8f44958af111d2 0x1494294891d0b9e 0xee41f983d107ea)))) (q (q (q (w 0x3b6187869507c2 0x8a40f081c11645 0xd601a890a8383 0x34620ffc1ff0ca9) (w 0x330c0044229800e 0x73e28281cf08ce 0x148c114830f91da 0x1fc448443b981da)) (q (w 0x269c0bb43e18072 0xa2c0ad805907d7 0x1fc40398909182a 0x290c3a083af11ba) (w 0x5ec0b943f39002 0x1441b3802100ba 0x20041b1890b11ba 0x290c06087150daa))) (q (q (w 0x84c04a82a30512 0x5ee0f381e506c6 0x5ec3f08abb11b9 0x56c06087150daa) (w 0x20045218bcf1bda 0x98c2d6417b800e 0x17409184990532 0x5c4760817f092a)) (q (w 0x1b443c883ed02ee 0x237417e85cd0816 0x22e41178c151212 0x5ec42080591c7e) (w 0x14bc29383f303ca 0xd8c485890d0e82 0xee41e888011486 0x3214207417b81da))))) (q (q (q (q (w 0x40c6aa88dd0852 0xd8c48583af0422 0x2cec14f41038a12 0x230445c826b13c2) (w 0xd8c48581031082 0x142416d41038a12 0xf443a0817b0206 0x148c0e783b901da)) (q (w 0x5ee13087408207 0x14041aa8c3d0cc5 0x191c524417f861e 0x1844484867d0bd2) (w 0xa8e46e83e10fe2 0x148c411853302f5 0x148c0bf817b839e 0xa7a0bfc10301da))) (q (q (w 0xd8c4858509074a 0x38c168840502d2 0x73c47688cd06aa 0x5a4291817a82d3) (w 0x3b4291810302fe 0x130c1c38c548207 0x5a657a857b17ca 0x244447b84ff0a46)) (q (w 0x1f9a0bdc0ed0206 0x5fe4058abb0a36 0x85470d8abf0011 0x148c17ec08305a3) (w 0xc3e07681031222 0xb5449783af1ab5 0x2aec3688e3f1186 0x202c6d388e70fce)))) (q (q (q (w 0x5ec1878849000e 0x40c07689110a46 0xc3e2838c4282f7 0x148c076891102f6) (w 0x307c368417b8206 0x244427f88f70a3e 0x202c078808f01da 0xd56081817b1056)) (q (w 0x76c0d58d9f0011 0x24441aa816883b7 0xd56291810301da 0x24bc299807b11ed) (w 0x24440bd882b03b6 0xd54291810301da 0x4943e3869883b7 0x1f9c0348d911092))) (q (q (w 0x1b4465e8abb02ee 0x23dc47385331ab6 0x23c1d681db09fe 0x5ec415880b01e2) (w 0x148c08180ed1222 0x5ec283816882f7 0x148c07681031222 0x23bc06c88b481db)) (q (w 0x50a06ccb93023a 0x133c67d410380fa 0x1a4587417b89a2 0x150400441db881a) (w 0x74c2b943558aa6 0x27fc42440c38186 0x2dfc5f1826083a7 0xe1e34a892f06cf)))))) (q (q (q (q (q (w 0x2c4436883b7123d 0x3c41c388f70a32 0x202c106882b075a 0x155413043a59222) (w 0xf43b48c32876f 0x25a44d280f91236 0xae45c2881b11ee 0x1a544978b7f076e)) (q (w 0x239c488820d01da 0xf640583a5000e 0x6e411d819f13e9 0xed436d8597036e) (w 0x3c40bb86d11342 0x2c44368851e874b 0xaea1dcc3ad076b 0x1c4f842bb800e))) (q (q (w 0xf86003867a87a3 0x1ec21f6c007135d 0x1c57743f3800e 0x10060038ae287eb) (w 0x225a201c0071125 0x1c44c4409800e 0x105e003896c881f 0x28ba20cc0071305)) (q (w 0x1c0d2441b800e 0x63e003818e834b 0x37f220ec0070c35 0x1c74e441f800e) (w 0x109600387188843 0x2a22099c0070265 0x1c6ef442b800e 0x10ee0038d22886f)))) (q (q (q (w 0xbd221ec0071d95 0x1c5e742f5800e 0x11060038a58887f 0x19e2221c0071cf1) (w 0x1c0274445800e 0x2be00380ae809f 0x338a16ac00705a9 0x1c007444b800e)) (q (w 0xbee00382fa801f 0x232008c0070021 0x1c14b408d800e 0xfe003803e852f) (w 0xc6a15cc0070571 0x1c1ba431b800e 0xc8e003832286eb 0x69a1b0c00706c1))) (q (q (w 0x1c19641a7800e 0x12f455d82a0800f 0xc946ad8a2b0da2 0xf4304838511ee) (w 0xa8610788e71016 0x2122196c07b0079 0x10f421f88c31c7e 0xf3419688f707f2)) (q (w 0xeb4405820f0542 0x26a458542a19056 0x23da1c2c80b11ce 0xa8448d8385065a) (w 0xc92150c0ed1056 0x5a2196c54f0382 0xf41c2c4ff0a92 0x190c3148e2e879b))))) (q (q (q (q (w 0x1f9c2648da70462 0x3e458886d11576 0x24bc1d783cd11ee 0x202c01e820f065a) (w 0x5fa196c2a111ce 0x23dc07c840b1496 0xf440580ed0382 0x38bc2ff82ce82ff)) (q (w 0x369c11885cd0f0e 0x6bc3f389230992 0x102c6ad86d11576 0x24bc1d783cd11ee) (w 0xa84196891b02fe 0x239c405803d01da 0x23c07883b882ff 0x706405817f1056))) (q (q (w 0xe82150c03d0896 0xfd43f380090e6e 0x82c58f80831bda 0xed448d81ed010a) (w 0xf3447b80f90fe2 0x704150892f075e 0x202c01e88e702fe 0x5fe08381f0807b)) (q (w 0x2fa42d7842d13c9 0x1d9c26d840d080e 0x317438d87910e2a 0x2c5a0e0c0fd1622) (w 0x18242d2824f155a 0x83c26d8405199e 0x1c543b38c331236 0x3f407688e7199a)))) (q (q (q (w 0xa86415838711ee 0xa8413585d50381 0x3b41c388f7160a 0x20ac1d688e7124e) (w 0xf4283829a8543 0x3de07b8be4859f 0x2444283807b059e 0x1ee01e89230542)) (q (w 0x141c167810b17c9 0xf449182a11222 0x1c344a2837a8217 0x1ec08588f7199a) (w 0xf415089110a0e 0x244203dc9231056 0x1fc265410b870e 0xe3412782a9090a))) (q (q (w 0xa860f3820f12d2 0x2d14167c4b10e75 0x6e42c6819f08fe 0x1b843a48789036e) (w 0x102c2e687690eca 0x2124150891b1866 0x239c3358b7f169a 0x92c19182bd1222)) (q (w 0x248c1d68b05029e 0x42c47b80fd0412 0x20ac03d88c31222 0x13f20cfc0ed007a) (w 0xff202ac0c500aa 0xc4c25c80710186 0x62c0c680548187 0x2a2c2118a7a80ab))))))) (q (q (q (q (q (q (w 0x53c13984fd0006 0xdbc02b8286818b 0x31424485a30c96 0x30c3f38bff00aa) (w 0x10f416982df05b2 0x25a46678849144a 0x8245bf8b4d0c12 0xf403d88c3029e)) (q (w 0x1cb4182891b1a42 0x3b40cf8b110d8e 0x3f41d6891111ce 0x2c14415810b11ee) (w 0x20a446140559222 0x1ee01e805500f6 0x24445828b4900a9 0x1540d7807a80ab))) (q (q (w 0xc4c69f891a818b 0x1f9c2e485df00e2 0x31403d899b0636 0xf447383ad00aa) (w 0x21c18a40559056 0xab437f87070d42 0x66c13883fd0586 0xeb41ad83db033a)) (q (w 0x107440d407b97ce 0x2c145bf89eb18ce 0x21e1088149143e 0xae440d83bf1349) (w 0x1a544978b7f05aa 0x154043803c818b 0x21e4888055018a 0x141c1878a9d1c5d)))) (q (q (q (w 0xf402a8087043a 0x24445a48b04807b 0x21e3b184da80ab 0x5dc2238c2b0d9d) (w 0x5ec5b140c5961a 0x1cc04386d30e92 0x30ca062c0c5010f 0xfaa085c8ed1486)) (q (w 0x53e07c83ad0406 0x31603980c502ed 0x16920bdc9db1169 0x183412783a30756) (w 0x23c20c5c0f907f2 0x23b20c6c9150fe2 0x22ea0cfc9090fe2 0x2f5c00442038fe2))) (q (q (w 0x7ec44d420996fe 0x80e10188b483f7 0x7ee47781fb1079 0x2c4c62c836518dd) (w 0x2aec42f863a8423 0x2c4400486d10c5a 0xe8c1e885570a86 0x17a475786090546)) (q (w 0x2374039814f1046 0x2312139cc8711da 0x215c41342a18dd2 0x22e201ac915006a) (w 0x2f92151c28b14ee 0x2c4c0f2828b0422 0x8461b185011412 0x2c5c06d80570c39))))) (q (q (q (q (w 0x2ab202bcb7f087e 0x17402b8b170036 0x2d9c58886d102ee 0xe8c220862b07a2) (w 0x8341b18eaf0c12 0x305411781e50422 0xab634a892480af 0x212a15cc18b13ad)) (q (w 0x10fc4eb86951c7e 0x8bc02b82a10572 0x794108856d182a 0x3334221882680af) (w 0x1da409686b5108a 0x3e42058c33187e 0x238448a88bd11e2 0x54c23642b9841a))) (q (q (w 0x156c4fe83330016 0x79c3088645090a 0x2dfc21f84430562 0x207c09687088017) (w 0x54e45a883d0176 0x49c39086b512a1 0xbc40b081278ed2 0x211c62f85cd1866)) (q (w 0x83471f883b1086 0xb340dc416181f2 0x49437086c10587 0x31043b4806f0c72) (w 0x30cc0a781db0722 0x2cc40c8a2305d6 0xaac45d88b3106e 0x2c0a980f902c2)))) (q (q (q (w 0x2dfc130822f0572 0x8342b684eb09be 0x2ce1b1858703ca 0x30cc1788127187d) (w 0x1a5448e892b15e2 0x275c1068c5f01f2 0x4965d5856d0542 0x17409183310645)) (q (w 0xd145868c3f046a 0x3e434a891d15e2 0xab4092822f13ae 0xd8c02b80b31756) (w 0xe9202bc211041a 0x10146b982cf096a 0x1ccc3c085a50186 0x1b5c11a86c90e92))) (q (q (w 0x5dc2cb86d30daa 0x20f440f80730baa 0x2ce10688d911e2 0x207403087151999) (w 0x2c44368817700e6 0xb541d18b670166 0x8341b18eaf0c12 0x56c2f485890422)) (q (w 0x305414583530556 0x61a030c4eb00ae 0x1bd425883f71d6e 0x1b4c04389791622) (w 0x275c07c81770da2 0x2eac15680730baa 0xa2c1a982ab00c2 0x8341b184eb182a)))))) (q (q (q (q (q (w 0x362030c0570422 0x21e01e84eb17aa 0x1cc38d8d0d1165 0xf4c1d1814f1622) (w 0x110c58b8b8110c2 0x22ca059c0f9087e 0x21c05981610406 0x8441b183190572)) (q (w 0xf4076806100ae 0x2ce0fd88d8810f 0x1c5436086b10585 0x173c00e8d95167e) (w 0x1b4447088df1076 0x64588806d00e6 0x2cc43083ad029e 0x21c0ad82d516ce))) (q (q (w 0x15c108820d06c6 0x66076803d00c2 0x645d586950101 0xf4108805700c2) (w 0x10fc420401981da 0x8bc45c8e3f0316 0x321c47685e9182a 0x1641d783ea803b)) (q (w 0x1cc139815b0e82 0x2374521801d0516 0x84460a8c8711da 0x22e471f8840803b) (w 0x3c117800b11da 0x7941b184df04c2 0x1da435a8a028017 0x23b448488dd0216)))) (q (q (q (w 0x794005874114da 0xd8c00e85870422 0x15e0cf88dc8017 0x99432c8cd90515) (w 0x7400580570a0a 0xd8c07682110032 0x93c21f400b807a 0x1ec20287ed0b4a)) (q (w 0x1d9c0dc81b709b6 0x1cb438d87150d62 0x3b543f58b110672 0x182448783a316ce) (w 0x201c5bf82611d5e 0x8443fe8363100a 0x305411787f703ca 0xe243f540199402))) (q (q (w 0x2dfc130890f16ce 0x644018a010ffa 0x17c200cc2110ff6 0x16942118003005e) (w 0xb4c16c82df06be 0x1b1c06187c9087a 0x8945888cb90e5a 0xe8c2208b670fd6)) (q (w 0x1ff4757860905aa 0x17a43fd82110ada 0xa2c0ad89dd0fda 0x765008019182a) (w 0x58c00883af0f89 0x28643c687910d6a 0x200c59882cb0346 0x201c00c85d5003a))))) (q (q (q (q (w 0x1ff43fd8363100a 0x87c3e440118422 0xebc15b82930fd6 0x20341e981ed047a) (w 0x2fc40185c903ca 0x321c536829b114a 0x1ff400888010a0a 0x3b400587fb0422)) (q (w 0x2804400400b807a 0x29dc0c084f68023 0x278200cc50903c2 0x9ac425891d0046) (w 0xab44f6801d8d2a 0x2304504820903ca 0x14241768c8518ae 0x714130402386c6))) (q (q (w 0x2cc477382ad16fe 0xbb447088f1122a 0xb6c642802306c6 0x70441240578a12) (w 0x18646f891711de 0x187c0308b0910e1 0x155c69d83a305ca 0x195400484850b92)) (q (w 0x32145bf865f04c2 0x186135836305da 0x99421483d305d1 0x2a5c2e7801d1aaa) (w 0x3214011836300c2 0x7602b850905b6 0x240dd8b7f06b1 0x1174077846f0122)))) (q (q (q (w 0xb3c2678149029a 0x86c3a28b8b09ee 0x3b943eb81a30092 0x288c2ea823d01c6) (w 0x22cc45d8b310eba 0x15b41b182ed0b2a 0x15c28482db190a 0x740bd84eb0556)) (q (w 0x358c686401d8046 0xa7c45c83db075e 0x6442087411216 0xd8c1768c570412) (w 0x66460850905b6 0x78c3a082b7104d 0x242c47889150536 0xd8c642801911c2))) (q (q (w 0x208a011c50905b6 0x23b42ab8b3101fa 0x3c00488dd053e 0x641768b7f04c2) (w 0x1261b1850905b6 0x81c18983d3058d 0x78c3f18265104a 0x6447789091336)) (q (w 0xd8c2848c8505b6 0x21a446c40578092 0x1c4c48c878901fe 0x2062030c5cf0f8a) (w 0x22e445982b703c6 0xebc02b806102f6 0x6401180490e82 0xd8c16d88c1003a)))))))) (q (q (q (q (q (w 0x3b401e800b0a12 0x665f689048017 0x27c641401d8016 0x4bc1d78c3a8047) (w 0x80201ec00b120a 0x2c5a7404980e6 0x1a5400c4057960a 0x25aa00cc00b1222)) (q (w 0x231c48d40618842 0x1a34261861f071a 0x10f41f48923056a 0x239c36789bb06c2) (w 0x3c450288c30032 0x2c04789051056 0x1ee00e83af1016 0x10f41f480990569))) (q (q (w 0x8642648231019e 0x1df40bb87e700ba 0x230c00c88e700f6 0x241441580f1140a) (w 0xebc405800b011e 0xf4424407b803a 0x23c078807b007b 0x1ee00e880b1056)) (q (w 0x2062a48a3505a1 0x230c09a855d11ee 0x64405800b120a 0xad2043c01d075e) (w 0x21c048c3e9157e 0x5ca04cc01900f6 0x352428a409f934e 0x132410a8c890167)))) (q (q (q (w 0x26410587e70187 0x1ec00c880b0016 0x1694257844e8133 0x83c1c6860d049e) (w 0x33e21784971236 0x188c6a582b316f1 0x33c491822704ea 0x221c461843d03ce)) (q (w 0x1b3c36989450e92 0x202c09788e716ba 0x33e00e800b120a 0x132410f80b30b01) (w 0x212404280cf0762 0x202c005807b0132 0x9a4576407b8032 0x1d2430689230133))) (q (q (w 0x1b4c21e877316ae 0x5dc48d82351186 0x3c442b86b9140a 0x2c482882b011e) (w 0x1ec039801d075e 0x21a059c80b11ce 0x2cc04880c31ca6 0x21e00c880b0016)) (q (w 0x21c405895b1091 0x202a059c00b120a 0x740438085007a 0x30e332881a807b) (w 0x246c62c868b0062 0xc4c1fe85bb07a6 0x23dc2a48da70fce 0x2cc415803d01f2))))) (q (q (q (q (w 0x1b4c36a86f50e66 0x21c4248085036a 0x239c482807b00e6 0xebc00c880b0016) (w 0x7dc14c4019803a 0x92c113827506de 0xc608380d0803b 0x2c5a01ec55500c1)) (q (w 0x21dc6b440618ade 0x14344e3807b9946 0x15c4888087842e 0x98c02540b38032) (w 0x10c4050805f0097 0x16241078c1d0042 0x17e53f86ba8043 0x8448d808b1316))) (q (q (w 0x28c18585670ad2 0x249c0c882210fce 0xf6c02b89110032 0x1b8c183871d0272) (w 0x3ec07580e30e3e 0xcdc15f82350182 0x24bc443871b1342 0x230c3df83ad0002)) (q (w 0x12a045c00b120a 0x307413e84310142 0x34a2025c589041e 0x12c2718189153a) (w 0x1f403f87e7175e 0x244428688e700ba 0xc1c09c801900ae 0x30407580e30e3a)))) (q (q (q (w 0x268419b82bf046a 0x449788870e36 0x2cc42487bf075a 0x12e00589051186) (w 0x98c48d8a1b1245 0xaa413f8021044e 0x6411081810fce 0x1c7409c80571222)) (q (w 0x1c6c4d08337046a 0x230c0058905110e 0x8403d85808043 0x3ac15f804b0116) (w 0x24bc4d080c1066e 0x1efc000871b060e 0xeb40598849110e 0x239c461800b120a))) (w 0x6402b89110a1a 0x43 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2072663),(2,819742003801809029),(3,16980418612),(4,14631420108),(5,14429388853),(6,70126147101309533907353732),(7,2072801),(8,138553498730520),(9,121),(10,4320660849356812362560594879356968),(12,136349643374645),(13,105015575683230),(14,8523220004908327936040),(15,139104932773974),(16,74961259948803515536965661),(17,8449622212786879889528),(19,7895661374394757095449),(20,86321931657268),(21,684629066641383558),(22,12281348129),(24,117108257235078),(25,14228693133),(26,5132019151054479178384711916658696),(27,127008962781390),(28,76473745600619275146928169),(30,139102516600989),(31,138004280434896),(32,138555177050236),(33,136904567431381),(34,37781219524963819183136797),(35,54500599432166288004794450709317885970),(36,37781625326305245489471505),(39,1031410636598706216),(40,69520577224711166858862737),(41,123155504037921),(42,136354945826936),(43,136347495702581),(44,123155906756641),(45,136903627808974),(47,567608601877285641903590570562675447947293),(48,1139547059462267000),(51,18135842833758628912242693),(58,539799287967762448274496274567),(59,84121834545192),(60,123155570753623),(62,84121834528808),(64,123709353615517),(65,123709756268701),(66,1116979579208007713),(67,9150598487584755884152),(68,1032479775533247762063293653009),(70,12483698728),(71,1116978479696379937),(72,123707340349597),(73,9261292464478787059860),(76,54503439296368982955200902276212662297),(77,554662427527168857867843207264),(78,6752219967892031258649),(79,2213847993370768736264),(82,15237289861050295115805),(84,227054990057503),(85,123155772538913),(86,107599010095646717134938185),(87,16980222004),(88,65892951143574597874622600),(90,138548733771828),(92,113260906021007),(93,1139532215585316948),(94,65289853400928323191906440),(95,136904298913952),(96,169333179719700),(97,1130539859737935992),(98,149741855825782716295497441554986657062932),(99,9798992004),(100,89465823782189733696028680),(101,881501563393400291938766487556),(102,8043496574799511093288),(105,16980344991),(106,9335079445721493610551),(107,309517654655852341340592898077),(109,8560320669634796781608),(110,837758051981418645),(111,1130529414310109317),(114,1823973793681547270),(123,76170813151424222244536473),(128,8412152194057900466201),(129,74961333605192469249458216),(130,57732923226604486394003590),(132,86321663205428),(134,117107988783156),(135,16980582614),(136,123709353599129),(137,84122639835188),(138,968391031631585332),(139,117108257234996),(140,86321663090740),(142,116556286443604),(143,117107988668468),(144,1794223),(152,1751930493294796804),(153,139104932519988),(158,623991299749632836744430034969),(159,87421443301508),(161,9150553418602596302968),(162,1121522215726293032),(163,1040455223410860239),(165,711652309847310359),(168,8043753310768690602117),(171,8302030245798761136152),(179,1121500773101920308),(180,123709823844567),(182,99135754568063921825587208),(183,227806659411078104409348145160),(188,74961887331804642649940009),(189,1121512865716142134),(190,30528586948984429892411423),(191,7859002108066067292200),(193,4021840609816753848364),(194,591766472344901004296142102569),(198,569521334664871854867128590361),(199,1139547610291847220),(203,136903559970912),(208,1013430876934217873),(210,783720903834050612),(211,8080390062947131596852),(212,123709353599121),(213,139103322202328),(214,995397782834741403),(215,127008694263848),(216,1013430326977495200),(217,262473513798528463865146286084),(218,10330568534579856269337),(222,123709689569484),(225,828762948294066228),(227,136353669906519),(228,8707894644215846830239),(229,136901614051368),(231,136904298954967),(232,1044961021927202980),(233,74959230527696495052005396),(234,1071980420131061933),(235,31435871731111196889497625),(236,1121523865060843560),(239,386601978054487695099226113023435073650719),(240,123709488275616),(241,76170813151423672286945433),(242,16712015912),(243,11879686184),(244,95118829854760),(247,10330568523584068886553),(248,689131016530862120),(250,1130498624762978356),(254,95118829191208),(255,136904567357480),(257,564564737697516615993705963545),(263,15638241320),(275,15638257704),(276,136903963369685),(277,8744747601617900642452),(278,8449581680390233628820),(280,11879456808),(281,1013398437380734992),(283,1261048029516054545),(288,1139511322648936488),(289,90718635196456),(290,968374534258720808),(291,262460819745340580137078677510),(292,1135012117779759134),(293,101717107744808),(294,101717106917416),(295,125905692565544),(296,100617059360808),(297,125905154768936),(298,136904768413736),(299,125905692565556),(300,123159664861280),(301,125905155432500),(302,774709854475821097),(303,6653432566578965862610439078215684),(304,2072796),(306,126458334470334),(308,99139185689483229163495449),(314,127005875298344),(315,100616522227752),(316,101715093651496),(317,136901613223976),(318,8560118009300832780328),(319,6789194543930004275240),(320,127008962437172),(321,1040455772629557383),(322,1040457420823248937),(323,1035923583015108649),(324,1035927981531652230),(325,833265996822650921),(329,257513593355233567821487407121),(330,689132665597231156),(331,1031432077478101032),(332,70124486763717618589302824),(334,31433842382079911780335633),(337,616558521579313298657136517161),(338,8560118003803140194344),(339,1031448572635545640),(340,8560118009300698333224),(341,7181353014),(342,138553900974177),(346,1671358),(347,37782658488106155097006109),(349,12483674284),(352,626473221542612510257459929129),(354,1603338648726937645),(356,8449622215533712015400),(363,1031448572636569773),(371,31133566489222998286213145),(374,126458535805143),(377,8560118007649551155240),(378,9261337509272361509036),(379,68010047175511386971242548),(380,136904298405928),(381,472950223541218124266982146088),(382,123709823377565),(383,8449577176787116400692),(384,12013690932),(385,127008761045032),(390,122112945239815046927032358),(392,123159664394264),(395,6936804518167793008680),(398,574473698252265853157117050920),(399,136904567095336),(401,828762948294066216),(402,9335083949321524772904),(403,12282388532),(404,12550823988),(405,1013427027905290373),(410,1035951624051941529),(413,3209972179399069605907),(415,8449437548705657290792),(416,257515709381291294091886362632),(417,9335174023512558182452),(419,1950114168015593513),(420,846777896962129972),(421,846777896961998900),(422,828760198978109492),(423,846774597487591476),(424,846777896022474804),(426,121510330744989),(433,2040039),(435,139104865656952),(438,9187505487084369928276),(442,574461306762619314506298589224),(443,101717107744820),(444,136901614297140),(446,262474421304563420480881876996),(448,129756265242800),(449,1062968273745338544),(450,123709488275613),(453,3800421132487614603289),(454,125908041441320),(455,8449410521610939695156),(456,7241082702925541322193140550180889),(457,124259512311860),(458,6896752157180290783000830541111301),(462,14698340511),(463,1013428677374091409),(464,74961887331785949676970025),(468,118211392823431),(475,16980287645),(477,842263300809064500),(478,139100906020916),(480,103915459944500),(481,1139532216055480524),(482,139100905775156),(484,909375),(485,623988277066311086771828523061),(495,3800421132487614603295),(496,103915527053364),(497,117658012811350),(498,136904567087144),(501,2213847997219260760072),(502,12819292332),(503,16711606312),(504,29319587400947447055491097),(505,139100905914420),(506,11678351519),(508,8560320691076750221352),(511,136904567349401),(512,1556652),(513,16979845172),(516,103914520420404),(519,7859141735599918260276),(520,15385147564608570695757),(521,828757449729155124),(522,16710533160),(523,797224555756265524),(524,959376132037197876),(525,76473819184913245789143092),(527,139102986289309),(529,116561924366468),(530,1139538813930610871),(531,125358554259588),(533,127557309030589),(539,12819202207),(541,12819341489),(542,1499308),(543,1409183),(546,13892944031),(548,137454390378674),(564,1135034664748851407),(569,68916667879307815548166169),(574,127008962355252),(576,1013430326977044532),(577,1044961021390094500),(583,1135037413527888044),(587,2535556246633138598848614415646728),(589,13208332683068297371689),(593,1044962122311278799),(594,828762947891413044),(618,767554864691576685100643221508),(623,16711614504),(631,255046176679795866753950859272),(649,255037713018322819097787834388),(654,136904567431321),(655,84633957498539099587551252),(656,2287666511357417881622),(667,127557308883055),(698,8707709976289488240677),(700,138552828133500),(707,15436906723),(719,1139547610291863716),(733,89464237222577361335427080),(734,2029313002488157380616),(737,126457864577158),(748,1130504672009945140),(752,255046176163273530137538510873),(753,16980295766),(763,1135037413527748797),(765,972894630654926900),(779,123709488275654),(784,201218077605934),(794,846777897297674292),(809,1031427681042202664),(813,1121499673590530100),(827,6287809451553396204344469270708228),(833,828752501658509364),(834,117657945415704),(840,1121520016569065524),(845,213856219611140),(846,136904768413748),(849,227053312335910),(850,124824173590529663033212935),(851,222652312633348),(852,224851335888900),(854,1878060425221546052),(855,10920940906132227260433),(857,855785096552194183),(860,238710573406298120),(865,138546787024920),(866,257515709381291294091886379016),(869,10330424401798923231249),(870,31133566412661803815411720),(874,3514649),(875,3547417),(877,3416349),(880,3547421),(883,3252517),(884,123157517148214),(889,3449129),(890,3481897),(892,3547433),(893,1751958535203831884),(894,1769972933713313868),(895,1783483730447679532),(896,1819512527668027438),(897,1842030525603495980),(900,436878302859436054),(903,2531609),(904,1031443076219043973),(907,13208364209916567281737),(912,3547447),(914,11474343244838134538281),(916,1116994424628510761),(923,127008962699471),(928,138555176222816),(931,3449161),(932,3481929),(933,15975159623997469229073),(950,31133566489232894025179177),(951,10921215642754074615825),(953,15503646879),(956,3800421132487614603286),(962,423386198426705951),(964,3481957),(969,3481959),(985,1949923),(988,139102919524565),(990,3416445),(991,3209981195945246973981),(993,1391681011582730300),(999,136903627317300),(1015,108202661339699891323461673),(1020,1878056573977665577),(1032,4612068861781056102408),(1034,828760199582089268),(1037,1117012568181407864),(1044,123709488029849),(1064,8486511133003174191143),(1067,3726481016211514793992),(1068,32644834507252272698957829),(1070,99135643833552435346219033),(1073,1769943792292634630),(1078,31133566403654604560826376),(1080,13208364209366676987945),(1082,37886689664686391772209301811915726876),(1083,1013430327178862752),(1084,9150409303414520447096),(1085,1139534415078547508),(1087,76473007694823683738017956),(1090,1022420481855488052),(1091,170430141227039),(1092,1022418281489924148),(1093,968361341596360756),(1096,16979959860),(1098,1026939476591665204),(1101,30528070408617470642561044),(1106,1121524415421145278),(1109,3948067158065498464297),(1110,1121515618522071112),(1123,13208364209366677250121),(1125,959370085729984564),(1128,118761551200325),(1129,1013428677709660317),(1130,1116972980930379896),(1138,15503843518),(1146,136903694426164),(1152,250085953045702788528489005064),(1176,983009019209883096316450643986),(1177,968375087236636724),(1181,3416421),(1182,28412966809682178847457300),(1183,28412966809682178847457288),(1184,1261030437329993745),(1186,3383607),(1187,7859141735599247138868),(1188,2287643980713353723924),(1196,1071984268555976849),(1201,977347095474798616),(1203,963870386418819095),(1204,16980418780),(1207,963857185367072791),(1210,2548021),(1212,3416405),(1215,8560329691126360490116),(1219,963856090553565245),(1222,104465618534452),(1224,959370087072161844),(1225,8560320698775009263749),(1229,123709487784081),(1230,136903559790678),(1232,3416373),(1235,154485410668564),(1240,71939683422703414664134708),(1245,3383655),(1247,136904567349461),(1250,99135717629532080812924953),(1253,1013430327178428571),(1254,1261038134314082312),(1257,9187433413538822389784),(1258,1121498015665127448),(1259,138552692973652),(1261,1121512867729973332),(1263,2072814),(1265,83572547723273),(1266,3911092592480805240836),(1268,1031424930250530868),(1275,18740379517028690206834696),(1278,139103389311154),(1280,138548666441752),(1281,1387177410411536409),(1282,26296350433634148407255060),(1283,130857454665901),(1289,3514697),(1291,1950076232515354632),(1294,99135643779503741924089881),(1296,138552828133473),(1297,1026920776303419446),(1306,120410818732189),(1309,1126017567943016582),(1314,139100234694708),(1319,9187523506980572004504),(1322,1261089811427696662),(1323,1396163716931960863),(1325,1044961020786090036),(1328,117108525670452),(1332,137454121574547),(1333,136903493099572),(1334,136904768757975),(1335,89464347903039054343880729),(1338,6715317487940734992405),(1339,136904298897592),(1340,136904298913976),(1344,846777896961876020),(1346,9150553435095270719608),(1347,79167588868105),(1350,32644834507266018540814344),(1355,138553766740065),(1357,1139547057448484916),(1358,123709555335328),(1361,1071983720075149383),(1362,1860124092037652550),(1364,74961850249135622187843636),(1365,123709488275606),(1370,126458200227942),(1373,10330559527381406785553),(1375,123708816744605),(1376,136904298913990),(1378,138551150108828),(1379,8449568153646620778548),(1382,1044961022799355956),(1386,1013428127954034847),(1388,136904298405940),(1389,1139534415280119956),(1390,10330361345906179227665),(1391,15168135220),(1392,1135007172124975158),(1394,1135033560404377661),(1395,138548934672445),(1396,99135754595077822269685767),(1397,13208332683068834390054),(1402,123709823844559),(1403,100066161918015),(1404,10809931654726976323588),(1406,123709756252305),(1408,1139540462392541341),(1411,136347495702615),(1413,102762421323924269040902169),(1414,27808430103891370167140360),(1417,136903627808952),(1418,262474420308376188456381071364),(1419,2072766),(1421,1787959290313760772),(1422,64076868860713881187983385),(1423,123708816752797),(1426,257510268735388608101024530440),(1430,227053312335894),(1431,2287643980713756401684),(1434,13208337187766832390185),(1438,977398225181523992),(1441,9150553421901131186296),(1443,9150616450848994435111),(1445,3837386685925652897799),(1446,16980041887),(1447,139104865665144),(1451,16778715295),(1454,1261055726500126728),(1455,981897982155620454),(1458,15504023687),(1461,16644751446),(1466,10367538570177045381128),(1471,2072783),(1475,7637744768021773295756),(1478,136353804124245),(1481,1121515609998917656),(1485,257515709381282286892631638024),(1487,32038674249289996760563716),(1488,89464311009554755215458329),(1490,136904298913975),(1493,16912228424),(1495,1026939476591673476),(1497,139103590383803),(1498,66796287786463161051414536),(1500,9150287705672744869909),(1504,7969961813828573528210),(1514,2072639),(1515,16980287693),(1518,170427993546777),(1520,110629920831926336854999086),(1522,126458334470350),(1525,1612345848116158543),(1532,76171108312835801694470316),(1533,139105000005852),(1534,123709487833241),(1536,703177750449056501326776868884),(1543,118211795796121),(1545,129757876101284),(1546,16711983288),(1550,762601289559132618884565319686),(1556,15385052987366054633508),(1557,1860047126223708230),(1565,2213847997219260776468),(1566,120960776315013),(1567,27808430103891370167156756),(1574,1556655),(1575,1121522216464916676),(1577,123709823385745),(1578,2048231),(1580,1695934),(1583,3800358072195683131399),(1587,16979976351),(1596,127008090284239),(1598,1612420065218322502),(1602,16711983320),(1603,136904567431383),(1604,1013428677374107793),(1605,14497276039),(1610,136353804877944),(1612,1139538264443338916),(1613,136354475253880),(1614,1121520016568869021),(1617,1013428677710028960),(1618,6896281736338326593711902633959430),(1620,136904567357624),(1624,986407079945412756),(1632,14765744282),(1645,1117020816129425449),(1652,1135030266232430748),(1653,127008962691278),(1658,136903493345433),(1662,824256599485046934),(1668,136904768757973),(1671,968375087236694163),(1675,1396163717401862169),(1684,9150598491986426708088),(1685,31133418915280303409061913),(1689,123709554892945),(1692,123159664631894),(1697,116561924366485),(1701,1892571),(1711,8117504253867792375965),(1722,1035946125621125267),(1723,1013430327178403993),(1726,1121520012541624372),(1727,1013431426489106504),(1730,139103657705574),(1736,123709823377553),(1738,11363649242107258052628),(1747,123709823361169),(1749,15504023750),(1750,14610384314611744284750),(1761,9298190405637694103591),(1765,1819512527802261548),(1782,1433759),(1795,96722847282313285153030176),(1796,16778911943),(1807,68010047175525681025196180),(1810,8264843990133075779605),(1815,9150598491985956544632),(1817,1013430876934242449),(1823,382836208453279769),(1832,1261083213888143380),(1839,126458870603878),(1840,15033409608),(1841,62871780364728738858016904),(1853,116561924366471),(1855,136904834859108),(1864,9150611947249232846885),(1879,1139547610292060348),(1894,1130507972356915350),(1897,74961702823801818335027241),(1900,9187509996181689893016),(1902,16980410595),(1917,1121523864859050056),(1925,1139532216055480348),(1926,1139534415614607388),(1929,61961359370360222938153004),(1931,1031444175731146949),(1938,29139004497942)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2752700 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12e415821d11a5 0x244400c850d0042 0x39ec2d2402180ae 0x36c127860d0512) (w 0x840e3407b841e 0x2f2010c00b120a 0x92c10b8e1f02fe 0x294123407f8a1a)) (q (w 0x26ec38b85af05de 0x9fc11a833d0e1a 0xa6415e81e70b92 0x10bc1b883d30646) (w 0xc4491803b04ee 0x249c0ca801d01c6 0x21241a9800b120a 0x87441583ad00fe))) (q (q (w 0x84286824b017a 0x7600c80571222 0xda462c80c30d15 0x10f40f381e904fe) (w 0x92c00e88790656 0x15c488802111ce 0x6b4271401d8032 0x64c10e83230562)) (q (w 0x41c0a0832f01c2 0x143403f801d03e2 0x8412580571222 0x2c48281c70032) (w 0x36241800c803b 0x2c4828ed30f7d 0x21c424850d003a 0x12c00c80571222)))) (q (q (q (w 0x15c48880190a1a 0x2c48281c71186 0x241428681c68043 0x15c48880190016) (w 0x16ec3fc86f08063 0x138c06e857c8077 0x130c158881b1982 0x64043857b087a)) (q (w 0x15c4888af50042 0x241401881c70097 0x151c64a40318016 0x99c02f818280ff) (w 0x19d42288291096e 0x10143de87470de6 0xb5c396872f047a 0xff4149864719b6))) (q (q (w 0x1a1c50382bd02f2 0x3164314843d07a6 0x34a44248493097a 0x8400c8927010e) (w 0x1754482842f075a 0x7418988e700e2 0x24bc291882b040e 0x2444491803100fe)) (q (w 0x24140e3800b00ae 0x18464a405f8016 0x1fe2868d3280c3 0x17c045c7e7038e) (w 0x15c4888019120a 0x1434025405f8016 0x12e00c80571222 0x17242ef8e910525))))) (q (q (q (q (w 0x316462a83d3007e 0xeb4473801d097a 0x17c3b9884903e6 0x20ac02b89110042) (w 0x23dc694804a8143 0x28401b891b056e 0x239c02b8911003a 0x84030892f1056)) (q (w 0x2414045805f0016 0x15c48880190016 0x24142a481c68033 0x244400c80310016) (w 0x2c087401980ae 0x33d44ed401d8032 0xc611d80668043 0x241a025c3e30ffd))) (q (q (w 0x1a541884057803e 0x1860bd87fc80bf 0x15c0f28d091a71 0x19e00c800b11d6) (w 0xfa462c8f1709cd 0x1a5402b408b873a 0xe7a050c00b0032 0xec18987df0992)) (q (w 0x642858057075e 0x1ae441040a38016 0x23f411e80730146 0x28447d8d090bd2) (w 0x19c005801911d6 0x1f0a033c00b11b6 0x364432285230bfe 0xfd43ef81e70992)))) (q (q (q (w 0x20fc36a8abb1bda 0x7945018e3f0e2a 0x19c02b8d39075e 0x22da050c0190016) (w 0x6400580a107de 0x2aea050c00b11b6 0x313a051c0f9134e 0x3644323855f0912)) (q (w 0x2965ab839d0122 0x29441f81f907d5 0x305414580a30fbe 0x7c0b5847300e6) (w 0x34e41d780a101f2 0x6402b806709b2 0x7e00588db0016 0x2492033c1351291))) (q (q (w 0x641b1800b1b0a 0x199478980088143 0x1a2c31482bd1256 0x158c3468401162e) (w 0xf4c1ea83d90ac2 0x4d41068067127a 0x10bc0058197003e 0x19e00c801f0142)) (q (w 0x28e5fd86471931 0x17403780cd0fd1 0xfd415e84d48167 0x1b3c6f68945165a) (w 0x4d451a80b302ea 0x15943c240b39256 0x20b410680b31096 0x19c07a801d0e82)))))) (q (q (q (q (q (w 0x640508f25085e 0x2c527801f026a 0x19e00c81e502d6 0x640f288ad0ca9) (w 0x319c05d841e8167 0x43c47c40bb96fe 0x6400580670166 0x28d472880cc80cf)) (q (w 0x2ac02c80530daa 0x5ac0608a050e2a 0xc52059c3af026a 0x8dc60e8aeb04de) (w 0x1b3c386879307fa 0x345c596871d0e56 0x2f662f81351b96 0x30619b82bf07f9))) (q (q (w 0x1c6c4a289a10e56 0x10fc4208bdd07b6 0x1a9c38380bd057a 0x39c07a8c5f10c6) (w 0x18a44ac40c3921a 0x28d411880150012 0x30c0f6805900a6 0x3c434a890b1046)) (q (w 0x7940b580b301c6 0xebc00c8363003e 0x275c47640159cc2 0x56033866b002a) (w 0x277c13086290785 0x43c462405397ae 0x5400c800b00cf 0x5600a88b90d2a)))) (q (q (q (w 0x34241928f251e19 0x640f2800b01aa 0x3422059c01f026a 0x33600c80c383ca) (w 0x2cb4395870d0181 0x3041e984008183 0x1a9c38380bd057a 0x30ec07a80e710c6)) (q (w 0x23cc1d7813518be 0x190c3148008817b 0x2afc264823115fa 0x7e4105883d0fba) (w 0x23c4792881f017a 0x7940598741019a 0x542b6801906c6 0x2362059c01f026a))) (q (q (w 0x2ce00a80b3019a 0x5405980cd1169 0x5600c81e504aa 0x54059c4cd003d) (w 0x21dc54e8008802b 0x30628580bd9946 0x3c5c62740cd83da 0x1a5405040cf8012)) (q (w 0x34634a813c8143 0x136442b88190176 0x20dc60a82031176 0xd8c050838b1a56) (w 0xa2c039801f0032 0x63205dc16b002a 0xd8c4858c1514ee 0x80a06cc0150032))))) (q (q (q (q (w 0x3641c58c150546 0x5ac00c828b0176 0x238205dc015003e 0x6405d80d986c6) (w 0x37660a88de81b7 0x7c06e82e71165 0x5400c80bb0516 0xe205dc0db02d6)) (q (w 0x642aa8b01078e 0x30448440398c12 0x3762f48efa81b7 0x134c37d40e191be) (w 0x12c43a4825f0e72 0x5dc1a086d3096a 0x3c4102889b0062 0xc621785d500e6))) (q (q (w 0xe740048bd70559 0xd8c05d83e918b2 0xe415640ed8032 0x21140978709104e) (w 0x5400f891501da 0xab2076c01906c6 0x3b442b8827007a 0x2ec00c836311e2)) (q (w 0xc2076c01500e6 0x2dfc43f4031875a 0x8d448b859f12d2 0x1a5435c80311256) (w 0x7c00a80ed00e6 0x2dfc78540318032 0x357a077c82d12d2 0x46c1a0825d095e)))) (q (q (q (w 0x2404581d101c6 0xe7462c8f1706aa 0x3bc01c884b0492 0x1cc05d83530bd2) (w 0x209201cc019002a 0x2ec01c891d007a 0x1a54695820d0062 0x5407685d5085e)) (q (w 0x3b641b64031803e 0x5ac00c800b0062 0x2f82018c56d0176 0xd1c3a6879702da) (w 0x1aa435387a70e02 0xcec133826d01ea 0x8f427788ab1136 0x175410680730062))) (q (q (w 0x7c076842f002a 0x1fe436881b48063 0xebc4138091108a 0xd448a874110ae) (w 0xd8c478890b0086 0x1cc00c80bb003e 0x1a2a01ac031002a 0xe7462c80cf0c8e)) (q (w 0xe6021884107d2 0x86441280490fc5 0x242442180db0122 0x2ec02987410072) (w 0xe600c8031002a 0x1d2402382ef0b5d 0x159c07389bb1856 0x27c36786d30ad2))))))) (q (q (q (q (q (q (w 0x4bc0fc81b5127e 0x14c3a083af0072 0x10bc00a85d500e6 0x64018801f006a) (w 0x207c02487dc8073 0x2d3404880a50af2 0x2ec005836d002a 0xc401c88ed0032)) (q (w 0x30ac29b843c808f 0x6d436286cf095e 0x11c41e812f03f2 0x2c01c836d0bd2) (w 0x175403980190176 0x7c01a842f002a 0x1e5c63e86888073 0x125c09183471d9a))) (q (q (w 0x13bc131842f0baa 0x9a2023c3af00e6 0xf2c1a38d5f0e9a 0xfec480404981c6) (w 0x131c04b83550092 0x82c06087e11046 0x1d041d7804703da 0xe7462c800917ae)) (q (w 0x2c2c4836d07d2 0xd401c88570176 0x7c00a80730062 0x8cc71940478032) (w 0xebc01d83130f9a 0x142c01e85490e82 0x1cc05d8841101e 0x1d0201dc019002a)))) (q (q (q (w 0x4bc0fc849700a6 0x215c1b680470076 0x6400580390b12 0x5401880730176) (w 0xc6059801f006a 0x31643148a0707d9 0x245eb8baa806b 0x2ec1f4839d18b2)) (q (w 0xf45d540398062 0xe40a58709103a 0x7c05d803102d6 0xe400e8a208073) (w 0x2a1c42b40398016 0x30464e8219103a 0xee00c8031002a 0x3c40f7870f1b29))) (q (q (w 0x2b740d087da807b 0x20742a487f90da2 0xec41d814b007a 0x34242128741075e) (w 0x5ac07088dd0a16 0x2ec0188015003e 0xc446c80390032 0x143c0ec40158166)) (q (w 0x7c0298a00803f 0x7e00a801903ca 0x7943fe81cb0cad 0x7e00c8015003e) (w 0x2802018cb7f0011 0xc200ec015003a 0x321454b8bd70f72 0xc600c801d0a1e))))) (q (q (q (q (w 0xc43b6869500cd 0x54025801d0042 0x28400f80190016 0x740878a20803b) (w 0xb0200ec00b0032 0x2eac459865f17aa 0x3643fd88df06fe 0x258c00c8c850cb2)) (q (w 0x7600f8015003a 0x2c00a80c30621 0x85c060401f8032 0xe64ba88868063) (w 0xd8c48a817d1089 0x2c00a804b0032 0xf7c3b688428077 0xebc14580310076))) (q (q (w 0x641a980d50e82 0x2c00a83110096 0x6ac004403b803e 0x1a3201ecbd716fe) (w 0x5402583e9030a 0x1fe440140478016 0x5400c850b190a 0x1e9c02287028093)) (q (w 0x10f431083d3057a 0x15ec0ab849318b2 0xbbc264821f0fd6 0x1abc4638aeb0f92) (w 0x12c02486f10f22 0x201c32a85c90016 0x200c02387ed047a 0xd8c402850b190a)))) (q (q (q (w 0x11600a83af0032 0x11454e81570af9 0x6400a850b0fee 0x3ec0448b9e808b) (w 0xf741eb826d01d6 0xa4c27789010de2 0x1f5c03883130d5e 0x7b410e822110ea)) (q (w 0x12c21788bf075e 0x22ec11e800b002a 0x11e00c8363117a 0x2f2024c9cb1981) (w 0x840188837008e 0xec01e8741008a 0x321432a86590b92 0x74188850b003e))) (q (q (w 0x7e00c800b002a 0xc419b80391075 0x1fec3a0823d075e 0x195401e80e103ca) (w 0x74188850b0096 0x6400f800b002a 0x1fec01088b28063 0x6400a801f0062)) (q (w 0x1db464288ee803f 0x12c1b188f100c2 0x1ff417c85110016 0x7c46c8019002a) (w 0x2c00a801d0622 0x76266804a8033 0x2e00c800b002a 0x2a00ac69500f1)))))) (q (q (q (q (q (w 0x9441b5400b8026 0x7e2f189068033 0xe0a010c4c30379 0xf0a018c0090bee) (w 0xd414240398aa2 0x33ac2ef84bd11ca 0xee29a8c00806b 0x12f401fc03f18a9)) (q (w 0x85c05e4037806e 0x19457440458a1a 0x328c0d88008808f 0x99c5754053953a) (w 0x19e00587ce80cb 0x2c05a800b000d 0x2260058a6a80f3 0xaec045c00b0725))) (q (q (w 0x1cdc18182a71e2e 0x25e005858508fa 0x27e00989bf125d 0x27a050c11f0e21) (w 0x2d3c04fc00b000e 0x3052052c013125e 0x294059c00b04f6 0x23a434e813c816b)) (q (w 0x29402b83630bd2 0x2d403c880d013e 0xef45d940578016 0x43c02b40798016) (w 0xf3a02bc09f014a 0x2c107804f159a 0x27e009880a809f 0x19ac4a38329009d)))) (q (q (q (w 0x94c444835100ae 0x13e0058279022e 0xbfc052c14309ed 0x2d6005804b167a) (w 0xc4c13585d51649 0x7b449183b300e2 0x2a7401a882b0fce 0x8c40d81111a66)) (q (w 0xf6c00a850d0902 0x13ac473811700ae 0x96c4c940158016 0x1a5402b40238016) (w 0x21c27582590177 0x4c05a80151092 0xd3200ac09f009e 0x282027c301021a))) (q (q (w 0x2ec48840878016 0x232a05ac0130143 0x185c46a85c30856 0x74404b82b51916) (w 0x13fc0438253041e 0x2c0098905016a 0x13e005804e812f 0xd3a05ec3d30569)) (q (w 0xca41cc81ed14aa 0xaec6948c531982 0x190c31586290592 0x1f9c11884c9071a) (w 0x239c59686cf046e 0x2f400a8097026a 0x2d4107825303a2 0x13a04bc00b0026))))) (q (q (q (q (w 0x1bd45d082350e52 0x31641e9835d0e3a 0x57c135816b06a6 0x322c5f281231686) (w 0x5ac1a985a71556 0x21c4738097002a 0x241405d891109fe 0x106427a40b58026)) (q (w 0x31e469484e31916 0x244427f80b51246 0x2c00989050176 0xbd42cd863e816b) (w 0x25fc51d804f0bf6 0x36ac14287290946 0x177c312802316ca 0x248c2c2835308fa))) (q (q (w 0x2447380970716 0x15b428b822d1962 0x540b580b509d6 0x8e0058a610026) (w 0x8c48884eb0069 0x5405a838b1246 0x8e00988e7012e 0x1ca420c85d91475)) (q (w 0xd4c5b28dab050a 0xe2c49184eb02d6 0x239c04b8015016a 0x5600580230026) (w 0x9f4152843b0d65 0x8e0058277049a 0x21c0aa815d018d 0x2aa2043c4ff1556)))) (q (q (q (w 0x54461880b022e 0x8a04bc00b0026 0x2b1c46a8023841e 0x94c1268653009e) (w 0x4c00a88c3064e 0x21c050404f8016 0x4c00a88c3120a 0x2a943a48098810f)) (q (w 0x17540da86cf0da6 0x7244244099885e 0x10f412b860d0132 0x239c0438097009e) (w 0x5446182811246 0x26fc00ac00b0026 0x21e6428014809f 0x21c28580bb11f5))) (q (q (w 0x52027c04f002a 0x17a04bc00b082a 0x13ac02b80870a16 0x37202fc015009e) (w 0x17c02b838b0d2a 0x397c00a804f012e 0x541b180570086 0x15c02186e8809f)) (q (w 0x114a021c015009e 0x1bbc035828f004a 0xde460a40258e86 0x560058043002a) (w 0x10e063807d0639 0x2c566864b071d 0x15e003892e809f 0x17e009800b0d2a)))))))) (q (q (q (q (q (q (q (w 0x1b0a02bc00b00ad 0x1a54035c00b000e 0x23e403c818e810f 0x2c3203cc00b002a) (w 0x1c4744097880a 0x285c3cb40998016 0x187c02785ab01c6 0x191c1f88687105a)) (q (w 0x10fc52d8acd080a 0x370c2ea85bd1096 0x2640398007124a 0x17a41b1820d0166) (w 0x25a003c00b00f2 0x148c53a820d00e6 0x28c1e2827b0b4a 0x3abc60a86090686))) (q (q (w 0x1c45a88b3118a 0x17a4043816b002a 0x1a1a003c00b00be 0x1a54003405f8c52) (w 0x274c2888ca8800f 0x1e600580150ffa 0x1e4043c01311ed 0x1e6003801511da)) (q (w 0xd2204bc00b0781 0x2c1a640998016 0x2d600584128143 0xd3a05dc00b0695) (w 0x2c1a840bd8016 0x33e0058a608187 0x44a06dc00b0219 0x2c08f40dd8016)))) (q (q (q (w 0x39e005832681c3 0x95a075c00b0651 0x2c1e240ed8016 0x3c6005863481df) (w 0x275207ac00b0cb5 0x2c1f040f98016 0x3f6005869c81f7 0xfca07fc00b1029)) (q (w 0x2c44241078016 0x436005888a8217 0x2242089c00b0bb1 0x2c201411b8016) (w 0x4960058894823f 0x402093c00b0811 0x2c20741018016 0x5060058166827b))) (q (q (w 0x24ca0a1c00b1501 0x2c20b41498016 0x53600589e88297 0x29120a7c00b0835) (w 0x2c4c641538016 0x56e00581a482af 0x21ea0aec00b1535 0x2c099415f8016)) (q (w 0x58600589908267 0x2b32065c00b0195 0x2c14041638016 0x5b60058d7c82cf) (w 0x1b0a0b9c00b0949 0x2c23e417b8016 0x5fe005848082fb 0xa52084c00b0211))))) (q (q (q (q (w 0x2c4d841818016 0x61600583768307 0x2b620c3c00b06f1 0x2c01441898016) (w 0x45e00581168053 0x23d208cc00b0231 0x2c1dd418b8016 0x63e0058ade831b)) (q (w 0xd0a0c8c00b14b5 0x2c13d41958016 0x67e0058252832f 0x2720d0c00b04f1) (w 0x2c121409d8016 0xb6005802c8347 0x70a0d2c00b0d21 0x2c12641ab8016))) (q (q (w 0x6c600581fc835b 0x2ba0dac00b0d05 0x2c16440af8016 0x6ee00586528373) (w 0xc5a0dec00b067d 0x2c17b41c18016 0x71600582408387 0xa5a0e3c00b05e5)) (q (w 0x2c12241c98016 0x74600581f48397 0x6ca0ecc00b071d 0x2c0d341b38016) (w 0x2e0058114834f 0x27a08ac0131221 0xe6c34541db990e 0x2340758099072e)))) (q (q (q (w 0x6d402180770552 0x83c0cf85a70342 0x2004536809e8087 0x1a14021820f000e) (w 0x2442021c0790086 0x1c188801307fe 0x1c41d98b2480ef 0x20ac1e98313040e)) (q (w 0x266c0f182650fce 0x141c00988e70baa 0x19ac2d3801500ce 0x9ac351409984d6) (w 0x76009801c81d7 0x1ac02180770132 0x76c400404380f2 0x10c34280070086))) (q (q (w 0xd8c08a404380f2 0x1ae02180071216 0x10c49185df006d 0xde009806b0a3a) (w 0xdc4028363013d 0x10145da40378086 0x16940518e250156 0x3abc0ca807301de)) (q (w 0x5ac30480b311ba 0x10e2f4801511da 0x1ae21f87b302c5 0x5ac42080590b79) (w 0xb8c1838a6e80b3 0x208c3cb80970df2 0x101401988110b56 0x3b430681910c3e)))))) (q (q (q (q (q (w 0x175402c843f00d6 0x2cc13588dd00e6 0x23b401b80431226 0xd8c48585e9002a) (w 0xce00380131222 0xfe2021c19709bd 0x83c00a843f024e 0xaec09081b880d7)) (q (w 0x67c027818d011a 0x38c5974077841e 0x2124042807707b6 0x1ae643816b00d6) (w 0x34241802f00f5 0x10fc0e48ded03ce 0x74c107819f002a 0x23dc0358bb9011e))) (q (q (w 0x5ac00a85a70026 0x360198c87006e 0xaec305808b16bd 0x5f439b83031826) (w 0x4c0cf89230b0a 0x360198c87001a 0x15a017c119018d 0x1ae64380578026)) (q (w 0x2d4211810b0b45 0x49c55f80ed0c1a 0x16f203bc015087e 0x1e60b58849010a) (w 0x103428981b301d5 0x5f4491407b8d9e 0x23c408851f00f6 0x1dc15e882b1772)))) (q (q (q (w 0x239c0398079087e 0x4c47b8927168e 0x321c006872900d6 0xcc0b580150b12) (w 0x43c64a400d806e 0x23aa035c0150af2 0x37b40ad4077963a 0x540598c9480f3)) (q (w 0xe2c01a892280f7 0x20fa01ac90511ce 0x13a045c96f13ee 0x2afc03c81911a86) (w 0x1014408404f802a 0x13c1fa88210322 0x13e00a88eb1bda 0x13c41f83db0115))) (q (q (w 0x236c47f807304d6 0x1da027c5e906c6 0x13c55a8015099a 0x1ac03d803506c6) (w 0xdc00a800d0026 0x14140ff400d8066 0x321c26688b68067 0x22d445c80131186)) (q (w 0x1e0038015001a 0x363fd816d11cd 0x241201ac741125d 0x40c0c94037933a) (w 0x141c014821d0386 0x51440040298342 0x8c0c040338066 0x6ec0cf80150ffa))))) (q (q (q (q (w 0x8e00381ad037a 0x83c083825106e9 0x6b40cf80e7125e 0x4c1f280070376) (w 0x6d4063404f800e 0x1c0d6819f029a 0x1ae00381cb013e 0x13c03586950065)) (q (w 0x23da00ec023003a 0x54107801301fa 0x326c0274023800e 0x1c10780fd0026) (w 0x71c264802a8067 0xcc107843d071a 0x1c0d681bd0396 0x4c5c6801d02d6))) (q (q (w 0x1c0d6831f0046 0x8e00a8086803b 0x8c015c1871829 0x2dd44a04023800e) (w 0x326c02b403380da 0x14cc062404f8026 0x19045dc882b0c3e 0xc4c3f384c90742)) (q (w 0x13ac155802d060e 0x10f4306805706a6 0x13c414880b0046 0x4c49188e70baa) (w 0x1ae00e800702ce 0x39c07181d91771 0xe541be406d800e 0x29bc1fe8671074e)))) (q (q (q (w 0x1b544bc86f50e66 0x147c2ea86d10da6 0xaac01688e700d6 0x248c02b835309d6) (w 0xaf4405801d02ce 0x13c414843d00da 0x15e0118013000e 0x37c1318a8506e5)) (q (w 0x1bd415a868b14de 0x15c2ea86d307a6 0x1b4473806b0a3e 0x13c414843d1016) (w 0x8c016801d01ce 0x4c00381671246 0x1e0158006803b 0x13345b5401d803a))) (q (q (w 0x7400a80870047 0x8d407a4007800e 0x765628286802b 0xae0b08143018d) (w 0x13e06d80e1018d 0x15e07081a30141 0x31a017c109005d 0x1b60e8806b8752)) (q (w 0x16a03dc2c50629 0xd7202dc22919d2 0x13d409184290e4a 0x1fea045c26b09ee) (w 0x4c48d40998112 0x66403e813e8143 0x4945e0407d8326 0x9d422440a3800e))))))) (q (q (q (q (q (q (w 0x31c0aa8d0f029e 0x6b40e581c50286 0x3292055c00701ce 0x2c32059c9790822) (w 0x23dc5dc85330816 0x5ba062c82b02d6 0x23dc5dc85330816 0x1f206dc82b02d6)) (q (w 0x1f610b850d022e 0xaa01ec50b0079 0xd8c0a0836b003a 0x202a00ec18701ce) (w 0x282015c1970342 0x4c01540a1800e 0x5ec009836681bf 0x6840e08bae81c3))) (q (q (w 0x54c4fe40eb800e 0x2be5bf80af0012 0x34a076c5a70b0e 0xe608d84450072) (w 0x47c00380ed125d 0x2ba069c013125e 0x1a5406940af823e 0x44c704800881db)) (q (w 0x3dc08b800b181e 0x4540148507066a 0x4c405890501da 0x34c33585a701be) (w 0xa634a81148017 0x23423480310305 0x13c30b84a708be 0xbb400384ff1916)))) (q (q (q (w 0x161c27f818f17ca 0x454069866b0b4e 0x1c009890501da 0x24ec05680b28063) (w 0x2e6c36882710966 0x173403782370b7a 0x2360fc812d0816 0xad4314801b17f1)) (q (w 0x8c46d38b1f1c5e 0x2343f3821f0992 0x249c33580a1039a 0x239c00580d31186) (w 0x4540098031010e 0x17a046c00701da 0x2afc03c800900da 0x234424810d0106))) (q (q (w 0x4c48280ed022a 0x32c09886e480bf 0xe442998069187e 0x20ac04780c51772) (w 0xc4043840b00be 0x249c46188e70b9a 0x34c005816b0026 0x123c115400b8142)) (q (w 0xc600385f705c2 0x843148d290af5 0x1a6266808680bf 0x2c07681150222) (w 0x381a036c0131016 0x2cb4395802100be 0xc409c83db03e6 0x5fc03e80eb1092))))) (q (q (q (q (w 0x230c33581170a1a 0x4541d9880b0056 0x4c036882b0d2a 0x2c03480d30016) (w 0xff4385807a8057 0x6a441583b301ca 0x1e0c11b81710fce 0x2cb4488872b0d9e)) (q (w 0x34c0fc83db0d2a 0x4d426680871696 0xac21781d704de 0x28447385cd0016) (w 0x125a018c0131186 0x244202fc20b00de 0x5ac106808f0102 0x34a402e8e6280d3))) (q (q (w 0x8c46c884970432 0x1a458389110992 0xc4424805f0fce 0x4d447384cd010e) (w 0x2c00988c30056 0x29a2005c0a101a6 0x62015c0c70226 0x660d680e707ce)) (q (w 0x3c2015c04f0055 0x1341f681b105f6 0xac13b836f06d6 0x6b40738057027a) (w 0x41c055402b8032 0x202c41480288063 0x2c00c8031125e 0x2a1419140298026)))) (q (q (q (w 0x1360d681b10346 0x15e01780fb0185 0x13f40f383811ae9 0x239c2e680d70bfe) (w 0x246c54280c70356 0x13402b882b0766 0xc449781ad0396 0xac043801916d6)) (q (w 0x169c2c3800b0026 0x18c352405f800e 0x1a6c053842d0256 0x1b9437386ff0df6) (w 0x6dc065819b033a 0x1804370878903be 0x35c3b487610eca 0x239c2e6840b1616))) (q (q (w 0x5cc0d58263057a 0x212448d8927005a 0xa40b58bb90292 0x15c41585330766) (w 0x24bc0d681cb009a 0x21c00c8b6b0062 0x161c00580130056 0x1c02f80170b4e)) (q (w 0x6dc57c80ca80d3 0x1d9403186e10f12 0x102c58580db0ed2 0x1a409188e70b9a) (w 0xecc299805f002e 0x13402b882b1772 0xc4497802902d6 0x2dac0a481cb1092)))))) (q (q (q (q (q (w 0x21c00c802d035a 0x169c2c3800b0056 0x133400380131236 0x161c005802b010e) (w 0x152005c0070b4e 0x24140058923035e 0x5e0098b070026 0x89c6a58021007d)) (q (w 0x2c00b89111246 0x382005c0430026 0x45446c86950132 0x258c0c587fa802f) (w 0x3200bc0170c9e 0xa72006c0170026 0x40200bc00b0626 0x6003800b0002))) (q (q (w 0x66109814b0161 0x237400680011755 0x4f41f38c4c8053 0x412015c18701ce) (w 0x2aac0f088a51916 0x1c28581250caa 0x846bf80488063 0x32201fc053153a)) (q (w 0xea021c00b150e 0x1e942c686fd01ca 0x190431085ff0f3e 0x134c1fe83070612) (w 0x132410f881d15ce 0x126c21a861f0086 0x1e4c3958b3510e2 0x251436d893b0dea)))) (q (q (q (w 0x7e452b871b0e3a 0x173c471883b15ee 0x2c46f88b304d6 0x5c3ed403b800e) (w 0x4d401f803b0432 0x173c135803111b6 0x142c01e80d90082 0x340b5801311ce)) (q (w 0x2c459802911be 0x4c473400d800e 0x2364014800d034a 0xa634a817a801b) (w 0xc6044811506ce 0xd8c2c380af0051 0x1c01888011016 0x1c5d740298026))) (q (q (w 0x2dc0df81ea8063 0x10dc0ab815b0176 0x30f40a880b502ca 0x33c65880310006) (w 0x402001c007024a 0xc6003800b160e 0xc401dc36301a1 0x1c006803f8202)) (q (w 0xd8c42840438016 0x12645c891100b2 0x2c00680730086 0x145c39480028087) (w 0x404275803b0016 0x1c00583b702d6 0x23ec280809a8007 0x24441b1890b0716))))) (q (q (q (q (w 0xedc02180031172 0x34014801302d6 0x402440038016 0x3400980730086) (w 0xfa000c00b0052 0x23ea01dc00b000e 0xd8c02d890b0716 0xe401d88b91222)) (q (w 0x3400980030002 0x2492000c00b0052 0xd8c34a809d1a56 0x1c00581010062) (w 0xe6099815c8007 0x2c4c47d812f092d 0x1d041b181871216 0xc48489111082))) (q (q (w 0x1c01c802d00e6 0xac00e40038016 0xfa401c8031003b 0x2442015c00b0006) (w 0xc1f4802b003a 0xa400080130072 0xd5a000c00b001a 0xc3414682390cee)) (q (w 0x1c8437c80250d4e 0x4dc09d87971376 0x2e4c3bc87ef085e 0x23cc04387fd0316) (w 0x47413588ef0b9a 0xe003800b0026 0x1c005838b0201 0xe009811d0006)))) (q (q (q (w 0x1841b684eb0201 0x21c4768003116a 0x2c003800d0002 0x140c58cda8003) (w 0x240ee814708d2 0x14e40278baf056a 0x5a40f08c8b0a8a 0x12c59e8aab001e)) (q (w 0xe003800b0026 0x1604381890ff9 0xf6c41583b30a41 0x7b410e83130272) (w 0x230c49787e71092 0x11456d802100a6 0x5fc286818900fe 0x1b3200ec00b022e))) (q (q (w 0x30410c87c913c6 0x1e5c3908a570fda 0x201413587ef085e 0x200c3fb880b06c6) (w 0x140018013003a 0x1c0058001001a 0x61407f843c8007 0x69404f80e7022e)) (q (w 0xe0008003000a 0x188c34683d31659 0x15140ee82b4800b 0x13fc0b481e10146) (w 0x7e42de401d9556 0x96005826b00e6 0x21c4014c3c907f9 0x1bbc37a89bb0e62))))))))) (q (q (q (q (q (q (w 0x8643ef831314de 0x3274060898703da 0x17341358025107e 0x22dc01b88fd003e) (w 0x2c0b5801d120a 0x14367401f800e 0x248c042800582ea 0xe2c09a807302d6)) (q (w 0x2a436740258016 0x941b1884516ba 0x96005838b00e6 0x5ac491808f0009) (w 0x15142bd4005826a 0xf4c34682b50c6e 0x1b54189873307fa 0x7b410c81750fca))) (q (q (w 0x142c32a80c115ca 0x94040800506c6 0x1cc09a838b01aa 0x24a002c0070016) (w 0x187c31086870926 0x2c00388c700ca 0x284c46889c4804b 0x38c3d080250f2a)) (q (w 0x9600589411262 0x26ec3998029118d 0xc4c01286cf0daa 0x2b8440c82190fae) (w 0x259c09480810182 0x10406688bd092e 0x230c1b1803d0a16 0x7400f80051176)))) (q (q (q (w 0x2c039816b0026 0xf4c0454005800e 0xd8c2e6850504ca 0x47447788b500ee) (w 0x3400280870026 0x1c00580010006 0xc840a38178800b 0x5a40f082231a52)) (q (w 0xe1421e84ff15aa 0xa1a00ec00b034a 0xe7467e80b900ea 0xabc158809107d2) (w 0x34a421e88491b22 0x125c2348123025e 0x39c039892319b6 0x246c2b6815f006a))) (q (q (w 0x7e003800b034a 0x1f9a012c6230d19 0x25c6d380bd0ede 0x246c2ed80cf0a92) (w 0x2f2014c0070016 0xb741708283009e 0xc1c0ea86410012 0xa441583b307fa)) (q (w 0xb40738c550c8e 0x15b40af8035034a 0xfb46a580210c46 0x1bd4399802507a6) (w 0x21245ae86d30daa 0x74482801f0ee6 0x1cc0b581a50026 0xb4000800d0006))))) (q (q (q (q (w 0xdb2001c00b000a 0x140018087174a 0x452000c0070002 0xe00580070202) (w 0x2ba002c4d90001 0xc34a817b1dba 0x2c1c00380131222 0x1602001c0131222)) (q (w 0x141c10e8d770042 0x4c007892e801b 0x109c2a68d5e801f 0xad434584c303a2) (w 0x2f200ec007000a 0x199c06e801b079e 0x3154052868d0c92 0xa4413589230c46))) (q (q (w 0xa4c39782350de6 0x176c0e683db07fa 0x141c461866b1236 0x81c18988e700e2) (w 0x20ac1d9899b0fce 0xc0078013001a 0x2122006c0070016 0xc009800d17fa)) (q (w 0x28743238aa2801b 0x248c3a4862318aa 0x2734131826b0da6 0x246c20581f90b7a) (w 0x400580730026 0x1ac717401b800e 0x10fc08682fd016a 0x2044415801b1092)))) (q (q (q (w 0x34405872900e6 0x246c473840b1186 0x4001800f0026 0x29ba006c0070016) (w 0x216407486f1162a 0xe9c3378b0d0d5a 0x1cc2ed840b0ce2 0x279200dc0010016)) (q (w 0x1d1c42e804717d6 0x1cbc11f89bb0822 0xff4149872b0e5a 0xe843f383130036) (w 0x176c20589271246 0x246c03980c5057a 0x2c000800f0026 0x2200dc007000a))) (q (q (w 0x13f421c8e2f1abe 0x840e88427150a 0xf4c00d8d4b18aa 0x202c03980c5003a) (w 0x340168829087a 0x239c001891b001e 0x2c00380050026 0x1fea001c0010046)) (q (w 0x1c00588dd0202 0x184c2ba886c800b 0x2e1c00c800900ba 0x2c109814b012a) (w 0x13f40ac802e8013 0x52c0288009034e 0x2621f81270426 0x2c6c3788dad0165)))))) (q (q (q (q (w 0x1f84189801714de 0x8fc21684330012 0x21b42f080591046 0x102c2ed826b1022) (w 0x243448588b9006a 0x4408080731212 0x19c002864f06c6 0x1c005800109d6)) (q (w 0x30a404b8014800b 0x5dc40886d11046 0x237401a840b00e6 0x193c00881011212) (w 0x61c07f80e3005a 0x1c005800101ce 0x1407e843d0b92 0xd8c2c380af00ce))) (q (q (w 0x1600384eb0006 0x209418980f30065 0x210c64482150fc6 0x39fc13580730b7a) (w 0x62445d88df1006 0x2c00081ed0b92 0x17240454009800e 0x36005826507a6)) (q (w 0x1f9442286d70d95 0x287410f82150e9a 0x2b044088429104e 0x2014470840b00e6) (w 0x240c48363001a 0x61c05f81cf0aee 0x2c2828a6d14f2 0x1d2c3eb400d8002)))) (q (q (w 0x2a3410f874d0cde 0x20442148819143a 0x22cc51180731582 0xf4c004800d01f2) (w 0x99402081ed0aee 0xd8c2c380af017e 0x29e40c38505039e 0xc0028a6d0b92)) (q (w 0x1600380010016 0x193c025802711f9 0x40058003000a 0x84cd000e) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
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
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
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
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h32 h41 h44 h58 h64 h100 h111 h120 h122 h123 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u41 := posOk (f:=f) (i:=41) ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mpr h41)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u105 := (R u41 Z2064 41)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u57 (R u41 Z2921 41) 57)
  have u61 := (R u57 (R u41 Z2924 41) 57)
  have u49 := (R u57 (R u41 Z2926 41) 57)
  have u25 := (R u57 (R u41 Z2928 41) 57)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u33 := (R u41 (R u37 (R u1 Z1677 1) 37) 41)
  have good : Claims4 f s2752700 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z3931,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,Z788,(R u101 (R u65 Z1698 65) 101),Z2770⟩,⟨⟨(R Z189 u100 100),Z4014,(R Z189 u100 100),(R Z189 u100 100)⟩,Z980,Z1931,(R (R Z3207 u122 122) u128 128)⟩,⟨⟨Z484,Z4127,Z484,Z484⟩,(R u85 Z1170 85),Z2252,Z3524⟩,⟨Z597,Z1434,(R (R Z2486 u111 111) u128 128),Z3764⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3951,(R u1 Z43 1),(R u1 Z43 1)⟩,Z821,Z1758,(R (R Z2830 u56 56) u63 63)⟩,⟨⟨Z305,Z4039,Z305,Z305⟩,Z1037,(R u101 Z1985 101),Z3321⟩,⟨⟨Z506,Z4149,Z506,Z506⟩,(R u120 Z1224 120),(R (R Z2325 u105 105) u111 111),Z3579⟩,⟨(R Z640 u5 5),Z1496,(R Z2591 u122 122),Z3821⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3972,(R u1 Z92 1),(R u1 Z92 1)⟩,Z901,(R Z1813 u100 100),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨Z365,Z4060,Z365,Z365⟩,(R u21 Z1078 21),(R u120 Z2047 120),Z3375⟩,⟨Z541,Z1319,Z2362,Z3651⟩,⟨Z709,Z1543,(R Z2642 u123 123),Z3876⟩⟩,⟨⟨⟨Z149,Z3995,Z149,Z149⟩,Z934,(R u101 Z1890 101),(R u121 Z3137 121)⟩,⟨⟨(R Z455 u105 105),(R Z4107 u100 100),(R Z455 u105 105),(R Z455 u105 105)⟩,(R u85 Z1111 85),(R (R Z2164 u105 105) u122 122),Z3458⟩,⟨Z560,Z1370,Z2383,Z3707⟩,⟨Z767,(R u127 Z1592 127),Z2675,Z3909⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3935,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u32 Z793 32),Z1724,(R u120 Z2790 120)⟩,⟨⟨Z261,(R Z4022 u100 100),Z261,Z261⟩,Z988,(R u101 Z1936 101),(R (R u127 (R Z3259 u123 123) 127) u128 128)⟩,⟨⟨Z491,Z4133,Z491,Z491⟩,(R u32 Z1187 32),Z2259,Z3547⟩,⟨Z608,(R Z1441 u96 96),Z2541,Z3780⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3955,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 (R u1 Z836 1) 21),Z1765,(R u127 (R u120 Z2840 120) 127)⟩,⟨⟨(R Z323 u5 5),Z4043,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1041,(R u101 Z1997 101),Z3327⟩,⟨⟨Z516,Z4157,Z516,Z516⟩,(R u121 Z1268 121),Z2340,Z3613⟩,⟨Z654,Z1507,(R (R Z2615 u49 49) u59 59),Z3830⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3978,(R u1 Z104 1),(R u1 Z104 1)⟩,Z908,Z1822,(R u121 Z2941 121)⟩,⟨⟨Z402,Z4082,Z402,Z402⟩,(R u21 Z1083 21),(R u120 Z2057 120),Z3395⟩,⟨Z545,(R Z1336 u122 122),Z2368,Z3656⟩,⟨Z722,(R Z1547 u96 96),Z2647,Z3895⟩⟩,⟨⟨⟨Z156,Z3999,Z156,Z156⟩,Z944,(R u101 Z1896 101),(R u121 Z3150 121)⟩,⟨⟨Z463,(R Z4112 u100 100),Z463,Z463⟩,(R u21 Z1131 21),(R Z2169 u122 122),Z3495⟩,⟨Z564,Z1384,Z2400,Z3715⟩,⟨(R Z775 u111 111),(R u127 Z1598 127),(R u120 Z2684 120),Z3916⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3941,(R u65 Z31 65),(R u65 Z31 65)⟩,Z804,Z1729,(R u120 Z2794 120)⟩,⟨⟨Z284,Z4026,Z284,Z284⟩,(R Z1014 u28 28),Z1957,(R u64 Z3276 64)⟩,⟨⟨Z498,Z4138,Z498,Z498⟩,(R u32 Z1196 32),Z2268,Z3566⟩,⟨Z613,Z1447,(R (R Z2565 u49 49) u58 58),Z3786⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3962,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 (R u65 Z873 65) 85),Z1774,(R u127 Z2850 127)⟩,⟨⟨Z335,Z4052,Z335,Z335⟩,(R u85 Z1062 85),Z2016,Z3337⟩,⟨Z520,(R u121 Z1280 121),Z2347,Z3617⟩,⟨(R Z670 u69 69),(R u32 Z1514 32),(R Z2619 u59 59),Z3861⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3983,(R u65 Z118 65),(R u65 Z118 65)⟩,Z923,Z1841,(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59)⟩,⟨⟨(R u1 Z408 1),Z4090,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u85 Z1103 85),(R u57 (R u41 Z2074 41) 57),Z3433⟩,⟨Z550,(R Z1340 u122 122),Z2372,Z3663⟩,⟨Z737,(R Z1552 u96 96),Z2655,Z3899⟩⟩,⟨⟨⟨Z160,Z4003,Z160,Z160⟩,Z956,(R u37 Z1906 37),(R u64 Z3174 64)⟩,⟨⟨Z471,Z4117,Z471,Z471⟩,(R u21 Z1144 21),(R (R Z2195 u44 44) u59 59),Z3509⟩,⟨(R (R Z588 u28 28) u44 44),(R Z1392 u123 123),(R u64 Z2449 64),Z3724⟩,⟨Z779,(R u64 (R u32 Z1610 32) 64),(R Z2697 u100 100),Z3921⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3945,(R u1 Z36 1),(R u1 Z36 1)⟩,Z812,(R Z1737 u33 33),Z2798⟩,⟨⟨Z289,Z4032,Z289,Z289⟩,Z1023,(R u37 Z1961 37),(R u64 (R (R Z3285 u56 56) u63 63) 64)⟩,⟨⟨Z502,Z4143,Z502,Z502⟩,(R u120 Z1215 120),(R Z2275 u100 100),Z3572⟩,⟨Z617,(R u85 Z1481 85),Z2583,Z3810⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3968,(R u65 Z71 65),(R u65 Z71 65)⟩,Z896,Z1808,(R u120 Z2897 120)⟩,⟨⟨(R Z349 u69 69),Z4056,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1069 85),Z2029,Z3341⟩,⟨Z531,(R (R (R Z1311 u25 25) u28 28) u58 58),Z2356,Z3632⟩,⟨Z697,Z1519,Z2630,Z3866⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3990,(R u65 Z129 65),(R u65 Z129 65)⟩,Z928,(R u37 Z1873 37),(R (R (R Z3101 u122 122) u123 123) u128 128)⟩,⟨⟨(R u41 (R u1 Z421 1) 41),(R Z4103 u100 100),(R u41 (R u1 Z421 1) 41),(R u41 (R u1 Z421 1) 41)⟩,(R u85 Z1107 85),Z2117,Z3445⟩,⟨Z556,(R (R (R Z1364 u25 25) u28 28) u59 59),Z2376,Z3670⟩,⟨Z751,(R u32 Z1558 32),Z2662,Z3905⟩⟩,⟨⟨⟨Z178,Z4008,Z178,Z178⟩,Z969,(R u37 Z1911 37),Z3194⟩,⟨⟨Z475,Z4122,Z475,Z475⟩,(R u85 Z1159 85),(R (R Z2220 u105 105) u123 123),Z3515⟩,⟨Z592,Z1424,Z2479,Z3758⟩,⟨(R u32 Z783 32),(R u64 (R u32 Z1622 32) 64),(R u101 (R u85 Z2742 85) 101),Z3927⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3932,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u32 Z789 32),(R u101 (R u65 Z1704 65) 101),Z2771⟩,⟨⟨(R Z190 u100 100),Z4017,(R Z190 u100 100),(R Z190 u100 100)⟩,Z982,(R u101 Z1932 101),(R (R Z3210 u122 122) u128 128)⟩,⟨⟨Z486,Z4128,Z486,Z486⟩,(R u85 Z1171 85),Z2253,Z3525⟩,⟨Z600,Z1435,(R Z2487 u128 128),Z3775⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3952,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z824 u96 96),(R Z1760 u100 100),(R u127 (R u120 Z2837 120) 127)⟩,⟨⟨Z308,Z4040,Z308,Z308⟩,Z1038,(R u101 Z1987 101),Z3322⟩,⟨⟨Z512,Z4151,Z512,Z512⟩,(R u120 Z1227 120),Z2329,Z3589⟩,⟨Z645,Z1500,(R Z2592 u122 122),Z3823⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3973,(R u1 Z101 1),(R u1 Z101 1)⟩,Z903,(R Z1814 u100 100),(R (R u120 Z2910 120) u128 128)⟩,⟨⟨Z378,Z4062,Z378,Z378⟩,(R u21 Z1079 21),(R u120 Z2051 120),Z3380⟩,⟨Z542,Z1325,Z2365,Z3652⟩,⟨Z718,Z1544,(R Z2644 u123 123),Z3879⟩⟩,⟨⟨⟨Z150,Z3996,Z150,Z150⟩,Z936,(R u101 Z1891 101),(R u121 Z3138 121)⟩,⟨⟨Z459,(R Z4108 u100 100),Z459,Z459⟩,Z1128,(R (R Z2166 u105 105) u122 122),Z3465⟩,⟨Z561,Z1372,Z2387,Z3708⟩,⟨(R Z772 u111 111),(R u127 Z1595 127),(R u120 Z2678 120),Z3910⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3937,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u32 Z794 32),Z1726,(R u120 Z2791 120)⟩,⟨⟨Z262,Z4023,Z262,Z262⟩,Z989,(R u101 Z1937 101),(R (R u127 (R (R Z3260 u111 111) u123 123) 127) u128 128)⟩,⟨⟨Z492,Z4134,Z492,Z492⟩,(R u32 Z1190 32),Z2261,Z3550⟩,⟨Z610,(R Z1443 u96 96),Z2560,Z3782⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3958,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 (R u1 Z842 1) 21),Z1770,(R u127 (R u120 Z2841 120) 127)⟩,⟨⟨Z331,Z4044,Z331,Z331⟩,(R u21 Z1052 21),(R u101 Z2000 101),Z3328⟩,⟨⟨Z517,Z4158,Z517,Z517⟩,(R u121 Z1271 121),Z2341,Z3614⟩,⟨(R Z665 u69 69),(R u32 Z1511 32),(R (R Z2616 u49 49) u59 59),Z3854⟩⟩,⟨⟨⟨Z113,Z3979,Z113,Z113⟩,Z920,Z1828,(R u121 Z2943 121)⟩,⟨⟨Z403,Z4084,Z403,Z403⟩,(R u21 Z1085 21),(R Z2059 u100 100),Z3417⟩,⟨Z546,(R Z1337 u122 122),Z2369,Z3658⟩,⟨Z723,(R Z1548 u96 96),Z2649,Z3896⟩⟩,⟨⟨⟨Z157,Z4000,Z157,Z157⟩,Z945,(R u101 Z1898 101),Z3158⟩,⟨⟨Z465,Z4114,Z465,Z465⟩,(R u21 Z1132 21),Z2170,Z3501⟩,⟨Z565,(R Z1389 u123 123),(R Z2408 u63 63),Z3716⟩,⟨(R Z776 u111 111),(R u127 Z1599 127),(R u120 Z2686 120),Z3918⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3942,(R u65 Z32 65),(R u65 Z32 65)⟩,Z805,Z1732,(R u120 Z2795 120)⟩,⟨⟨Z285,Z4027,Z285,Z285⟩,(R Z1015 u28 28),Z1958,(R u64 (R u32 Z3277 32) 64)⟩,⟨⟨Z499,Z4139,Z499,Z499⟩,(R u32 Z1199 32),(R Z2271 u100 100),Z3568⟩,⟨Z614,(R u21 Z1449 21),(R Z2567 u58 58),Z3789⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3963,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 (R u65 Z875 65) 85),Z1775,(R u127 Z2852 127)⟩,⟨⟨Z336,(R Z4053 u100 100),Z336,Z336⟩,(R u85 Z1064 85),Z2018,Z3338⟩,⟨Z521,Z1282,Z2348,Z3618⟩,⟨Z671,(R u32 Z1516 32),(R (R Z2620 u49 49) u59 59),Z3862⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3984,(R u65 Z126 65),(R u65 Z126 65)⟩,Z924,(R Z1842 u44 44),Z3098⟩,⟨⟨(R u1 Z411 1),Z4093,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u85 Z1104 85),(R u57 (R u41 Z2076 41) 57),Z3436⟩,⟨Z551,Z1341,Z2373,Z3665⟩,⟨Z744,Z1553,Z2656,Z3900⟩⟩,⟨⟨⟨Z161,Z4004,Z161,Z161⟩,Z957,(R u37 Z1907 37),Z3178⟩,⟨⟨Z472,Z4118,Z472,Z472⟩,(R u21 Z1145 21),Z2205,Z3510⟩,⟨(R (R Z589 u28 28) u44 44),(R Z1393 u123 123),(R Z2457 u44 44),Z3746⟩,⟨(R u32 Z780 32),(R u32 Z1614 32),(R u37 (R u21 Z2710 21) 37),Z3922⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3948,(R u1 Z37 1),(R u1 Z37 1)⟩,Z814,Z1755,Z2799⟩,⟨⟨Z290,Z4034,Z290,Z290⟩,Z1026,(R u37 Z1970 37),Z3317⟩,⟨⟨Z503,Z4145,Z503,Z503⟩,(R u120 Z1218 120),(R u41 (R u37 Z2287 37) 41),Z3574⟩,⟨Z619,(R u85 Z1482 85),Z2586,Z3813⟩⟩,⟨⟨⟨Z88,(R Z3969 u100 100),Z88,Z88⟩,Z897,Z1809,(R (R u120 Z2906 120) u128 128)⟩,⟨⟨(R Z352 u69 69),Z4057,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 (R Z1075 u69 69) 85),(R Z2035 u56 56),Z3345⟩,⟨Z532,(R (R (R Z1312 u25 25) u28 28) u58 58),Z2358,Z3635⟩,⟨Z698,Z1532,Z2636,Z3868⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3992,(R u65 Z130 65),(R u65 Z130 65)⟩,Z929,(R u37 Z1875 37),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R u65 Z434 65),(R Z4104 u100 100),(R u65 Z434 65),(R u65 Z434 65)⟩,(R u85 Z1108 85),(R (R Z2143 u44 44) u58 58),Z3452⟩,⟨Z557,(R (R (R Z1365 u25 25) u28 28) u59 59),Z2377,Z3672⟩,⟨Z753,(R u32 Z1559 32),Z2663,(R Z3906 u100 100)⟩⟩,⟨⟨⟨Z179,Z4011,Z179,Z179⟩,Z970,(R u37 Z1912 37),Z3204⟩,⟨⟨Z476,Z4124,Z476,Z476⟩,(R u85 Z1166 85),(R (R Z2221 u111 111) u123 123),Z3517⟩,⟨Z594,Z1428,(R (R Z2482 u111 111) u128 128),Z3759⟩,⟨Z784,(R u64 (R u32 Z1626 32) 64),(R u101 (R u85 Z2745 85) 101),(R Z3928 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3933,(R u65 Z21 65),(R u65 Z21 65)⟩,Z790,Z1712,(R Z2776 u56 56)⟩,⟨⟨(R Z191 u100 100),Z4018,(R Z191 u100 100),(R Z191 u100 100)⟩,Z983,(R u101 Z1933 101),(R u127 Z3252 127)⟩,⟨⟨Z488,Z4130,Z488,Z488⟩,Z1180,Z2255,Z3528⟩,⟨Z603,Z1436,(R u121 Z2516 121),Z3776⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3953,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z826 u96 96),(R Z1761 u100 100),(R u120 Z2838 120)⟩,⟨⟨Z309,Z4041,Z309,Z309⟩,Z1039,(R u101 Z1988 101),Z3323⟩,⟨⟨Z513,Z4152,Z513,Z513⟩,(R Z1229 u96 96),Z2330,Z3591⟩,⟨Z647,(R u32 Z1501 32),(R Z2593 u122 122),Z3824⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3974,(R u1 Z102 1),(R u1 Z102 1)⟩,Z904,(R Z1815 u100 100),(R (R u120 Z2911 120) u128 128)⟩,⟨⟨Z400,Z4063,Z400,Z400⟩,(R u21 Z1080 21),Z2052,Z3388⟩,⟨Z543,Z1326,Z2366,Z3653⟩,⟨Z719,Z1545,(R Z2645 u123 123),Z3881⟩⟩,⟨⟨⟨Z151,Z3997,Z151,Z151⟩,Z941,(R u101 Z1894 101),(R u127 (R u121 Z3143 121) 127)⟩,⟨⟨Z460,(R Z4109 u100 100),Z460,Z460⟩,Z1129,(R (R Z2167 u105 105) u122 122),Z3488⟩,⟨Z562,Z1373,Z2389,Z3712⟩,⟨(R Z773 u111 111),Z1596,(R u120 Z2680 120),Z3911⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3938,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u32 Z796 32),Z1727,(R u120 Z2792 120)⟩,⟨⟨(R Z270 u5 5),Z4024,(R Z270 u5 5),(R Z270 u5 5)⟩,(R Z1011 u28 28),(R u101 Z1938 101),(R (R u127 (R (R Z3262 u111 111) u123 123) 127) u128 128)⟩,⟨⟨Z495,Z4135,Z495,Z495⟩,(R u32 Z1193 32),Z2262,Z3563⟩,⟨Z611,(R Z1445 u96 96),(R (R Z2562 u49 49) u58 58),Z3783⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3959,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 (R u65 Z862 65) 85),Z1771,(R u120 Z2842 120)⟩,⟨⟨Z333,Z4047,Z333,Z333⟩,(R u21 (R Z1059 u5 5) 21),(R Z2009 u111 111),Z3331⟩,⟨⟨Z518,Z4159,Z518,Z518⟩,(R u121 Z1274 121),Z2342,Z3615⟩,⟨(R Z668 u69 69),(R u32 Z1512 32),(R Z2617 u49 49),Z3858⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3981,(R u65 Z116 65),(R u65 Z116 65)⟩,Z921,(R Z1839 u44 44),(R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123)⟩,⟨⟨Z404,Z4086,Z404,Z404⟩,(R u21 Z1086 21),(R u57 (R u41 Z2067 41) 57),Z3427⟩,⟨Z547,(R Z1338 u122 122),Z2370,Z3660⟩,⟨Z724,(R Z1549 u96 96),Z2650,Z3897⟩⟩,⟨⟨⟨Z158,Z4001,Z158,Z158⟩,Z946,(R u101 (R Z1904 u69 69) 101),(R u64 Z3172 64)⟩,⟨⟨Z469,Z4115,Z469,Z469⟩,(R u21 Z1133 21),(R u41 Z2181 41),Z3505⟩,⟨Z566,(R Z1390 u123 123),Z2435,Z3721⟩,⟨Z777,(R Z1600 u96 96),Z2688,Z3919⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3943,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z807,(R Z1734 u33 33),Z2796⟩,⟨⟨Z287,Z4028,Z287,Z287⟩,Z1017,(R u37 Z1959 37),(R u64 (R u32 Z3280 32) 64)⟩,⟨⟨Z500,Z4141,Z500,Z500⟩,(R Z1205 u56 56),(R Z2273 u100 100),Z3569⟩,⟨Z615,(R (R Z1470 u25 25) u61 61),Z2579,Z3791⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3964,(R u65 Z69 65),(R u65 Z69 65)⟩,Z883,Z1785,(R u120 Z2886 120)⟩,⟨⟨Z344,Z4054,Z344,Z344⟩,(R u85 Z1065 85),Z2022,Z3339⟩,⟨Z522,Z1288,Z2349,Z3619⟩,⟨Z677,Z1517,Z2623,Z3863⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3985,(R u65 Z127 65),(R u65 Z127 65)⟩,Z926,(R Z1843 u44 44),(R (R (R Z3099 u122 122) u123 123) u128 128)⟩,⟨⟨(R u41 (R u1 Z415 1) 41),Z4098,(R u41 (R u1 Z415 1) 41),(R u41 (R u1 Z415 1) 41)⟩,(R u85 Z1105 85),(R u57 (R u41 Z2080 41) 57),Z3437⟩,⟨Z554,Z1358,Z2374,Z3666⟩,⟨Z747,(R u32 Z1554 32),Z2657,Z3901⟩⟩,⟨⟨⟨Z173,Z4006,Z173,Z173⟩,Z967,(R u37 Z1908 37),(R (R Z3183 u58 58) u61 61)⟩,⟨⟨Z473,Z4119,Z473,Z473⟩,(R u85 Z1156 85),(R (R (R Z2217 u105 105) u111 111) u123 123),Z3512⟩,⟨(R (R Z590 u28 28) u44 44),Z1422,Z2472,Z3752⟩,⟨Z781,(R u64 (R u32 Z1615 32) 64),(R u37 (R u21 Z2716 21) 37),Z3923⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z3949 u100 100),(R u1 Z38 1),(R u1 Z38 1)⟩,Z816,Z1756,Z2804⟩,⟨⟨Z291,Z4037,Z291,Z291⟩,Z1030,(R u37 Z1971 37),Z3318⟩,⟨⟨Z504,Z4146,Z504,Z504⟩,Z1220,(R u101 Z2310 101),Z3577⟩,⟨Z621,(R u85 Z1484 85),(R Z2588 u122 122),Z3817⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3970,(R u1 Z90 1),(R u1 Z90 1)⟩,Z898,Z1810,(R (R u120 Z2907 120) u128 128)⟩,⟨⟨Z353,Z4058,Z353,Z353⟩,Z1076,(R u120 Z2045 120),Z3372⟩,⟨Z538,(R (R Z1313 u25 25) u58 58),Z2359,Z3639⟩,⟨Z700,Z1533,Z2639,Z3874⟩⟩,⟨⟨⟨Z141,(R Z3993 u100 100),Z141,Z141⟩,Z930,(R u37 (R (R Z1888 u5 5) u33 33) 37),(R (R Z3104 u122 122) u128 128)⟩,⟨⟨(R u65 Z437 65),(R Z4105 u100 100),(R u65 Z437 65),(R u65 Z437 65)⟩,(R u85 Z1109 85),Z2154,Z3454⟩,⟨Z558,(R (R Z1366 u28 28) u59 59),Z2379,Z3689⟩,⟨Z756,(R u32 Z1561 32),Z2667,Z3907⟩⟩,⟨⟨⟨Z181,Z4012,Z181,Z181⟩,Z971,(R u37 Z1913 37),(R (R Z3205 u122 122) u128 128)⟩,⟨⟨Z478,Z4125,Z478,Z478⟩,(R u85 Z1167 85),(R (R (R Z2222 u105 105) u111 111) u123 123),Z3519⟩,⟨Z595,Z1429,(R (R Z2484 u111 111) u128 128),Z3760⟩,⟨(R u32 Z785 32),(R u32 (R Z1627 u28 28) 32),(R u101 (R u85 Z2746 85) 101),Z3929⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3934,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u32 Z791 32),Z1723,(R Z2777 u56 56)⟩,⟨⟨Z258,Z4021,Z258,Z258⟩,Z985,(R u101 Z1934 101),(R (R u127 (R (R Z3258 u111 111) u123 123) 127) u128 128)⟩,⟨⟨Z489,Z4131,Z489,Z489⟩,Z1182,Z2256,Z3546⟩,⟨Z604,Z1440,Z2537,Z3778⟩⟩,⟨⟨⟨Z61,Z3954,Z61,Z61⟩,Z830,(R Z1762 u100 100),(R u120 Z2839 120)⟩,⟨⟨Z320,Z4042,Z320,Z320⟩,Z1040,(R u101 Z1996 101),Z3325⟩,⟨⟨Z515,Z4156,Z515,Z515⟩,(R u121 Z1265 121),Z2335,Z3596⟩,⟨Z648,(R u32 Z1504 32),Z2594,Z3825⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3975,(R u1 Z103 1),(R u1 Z103 1)⟩,Z906,Z1819,(R u121 Z2939 121)⟩,⟨⟨Z401,(R Z4080 u100 100),Z401,Z401⟩,(R u21 Z1081 21),(R u120 Z2053 120),Z3393⟩,⟨Z544,Z1331,Z2367,Z3654⟩,⟨Z720,Z1546,(R Z2646 u123 123),Z3889⟩⟩,⟨⟨⟨Z155,Z3998,Z155,Z155⟩,Z943,(R u101 Z1895 101),(R u127 (R u121 Z3144 121) 127)⟩,⟨⟨Z462,(R Z4111 u100 100),Z462,Z462⟩,(R u21 Z1130 21),(R (R Z2168 u105 105) u122 122),Z3491⟩,⟨Z563,Z1375,Z2395,Z3713⟩,⟨(R Z774 u111 111),(R u127 Z1597 127),Z2682,Z3915⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3940,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u32 Z797 32),Z1728,(R u120 Z2793 120)⟩,⟨⟨(R Z271 u5 5),Z4025,(R Z271 u5 5),(R Z271 u5 5)⟩,(R Z1013 u28 28),(R u101 Z1939 101),(R u127 (R (R Z3263 u111 111) u123 123) 127)⟩,⟨⟨Z497,Z4136,Z497,Z497⟩,Z1194,Z2265,Z3564⟩,⟨Z612,(R Z1446 u96 96),(R (R Z2563 u49 49) u58 58),Z3784⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3961,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 (R u65 Z868 65) 85),Z1773,(R u127 Z2849 127)⟩,⟨⟨Z334,Z4048,Z334,Z334⟩,(R u85 Z1060 85),Z2011,Z3335⟩,⟨⟨Z519,Z4165,Z519,Z519⟩,(R u121 Z1277 121),Z2346,Z3616⟩,⟨(R Z669 u69 69),(R u32 Z1513 32),(R (R Z2618 u49 49) u59 59),Z3859⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3982,(R u65 Z117 65),(R u65 Z117 65)⟩,Z922,(R Z1840 u44 44),Z3052⟩,⟨⟨Z405,Z4088,Z405,Z405⟩,Z1102,(R u57 (R u41 Z2070 41) 57),Z3432⟩,⟨Z548,(R Z1339 u122 122),Z2371,Z3661⟩,⟨Z736,(R Z1550 u96 96),Z2651,Z3898⟩⟩,⟨⟨⟨Z159,Z4002,Z159,Z159⟩,Z954,Z1905,(R u64 Z3173 64)⟩,⟨⟨Z470,Z4116,Z470,Z470⟩,(R u21 Z1142 21),(R u41 Z2183 41),Z3508⟩,⟨(R Z587 u44 44),(R Z1391 u123 123),(R u64 Z2443 64),Z3722⟩,⟨Z778,(R u32 Z1608 32),(R u120 Z2691 120),Z3920⟩⟩⟩,⟨⟨⟨⟨Z35,Z3944,Z35,Z35⟩,Z810,(R Z1735 u33 33),Z2797⟩,⟨⟨Z288,Z4031,Z288,Z288⟩,Z1020,(R u37 Z1960 37),(R u64 (R u32 Z3283 32) 64)⟩,⟨⟨Z501,Z4142,Z501,Z501⟩,Z1214,(R Z2274 u100 100),Z3570⟩,⟨Z616,(R u85 Z1475 85),Z2580,Z3792⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3965,(R u65 Z70 65),(R u65 Z70 65)⟩,Z894,(R Z1791 u33 33),(R u120 Z2891 120)⟩,⟨⟨Z346,Z4055,Z346,Z346⟩,(R u85 Z1066 85),Z2024,Z3340⟩,⟨Z528,(R (R (R Z1310 u25 25) u28 28) u58 58),Z2353,Z3620⟩,⟨Z694,Z1518,Z2626,Z3864⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3986,(R u65 Z128 65),(R u65 Z128 65)⟩,Z927,(R Z1844 u44 44),(R (R (R Z3100 u122 122) u123 123) u128 128)⟩,⟨⟨(R u1 Z417 1),Z4100,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u85 Z1106 85),(R u57 (R u41 Z2083 41) 57),Z3439⟩,⟨Z555,(R (R (R Z1363 u25 25) u28 28) u59 59),Z2375,Z3668⟩,⟨Z749,(R u32 Z1556 32),Z2661,Z3902⟩⟩,⟨⟨⟨Z175,Z4007,Z175,Z175⟩,Z968,(R u37 Z1909 37),Z3193⟩,⟨⟨Z474,Z4121,Z474,Z474⟩,(R u85 Z1157 85),(R (R (R Z2219 u105 105) u111 111) u123 123),Z3514⟩,⟨(R (R Z591 u28 28) u44 44),Z1423,Z2476,Z3756⟩,⟨Z782,(R u64 (R u32 Z1621 32) 64),(R u101 (R u85 Z2736 85) 101),Z3924⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3950,(R u1 Z39 1),(R u1 Z39 1)⟩,Z818,Z1757,Z2806⟩,⟨⟨Z293,(R Z4038 u100 100),Z293,Z293⟩,Z1036,(R u37 Z1972 37),Z3319⟩,⟨⟨Z505,Z4148,Z505,Z505⟩,(R u120 Z1221 120),(R u101 Z2311 101),Z3578⟩,⟨Z622,(R u85 Z1487 85),(R Z2589 u122 122),Z3820⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3971,(R u1 Z91 1),(R u1 Z91 1)⟩,Z899,Z1811,(R u120 Z2908 120)⟩,⟨⟨Z359,Z4059,Z359,Z359⟩,(R u21 Z1077 21),Z2046,Z3373⟩,⟨Z539,(R (R Z1314 u28 28) u58 58),Z2361,Z3641⟩,⟨Z707,Z1536,(R Z2641 u123 123),Z3875⟩⟩,⟨⟨⟨Z148,(R Z3994 u100 100),Z148,Z148⟩,Z932,(R u101 Z1889 101),(R u127 (R u121 Z3132 121) 127)⟩,⟨⟨(R u65 Z443 65),(R Z4106 u100 100),(R u65 Z443 65),(R u65 Z443 65)⟩,(R u85 Z1110 85),Z2156,Z3456⟩,⟨Z559,Z1368,Z2380,Z3690⟩,⟨Z762,Z1591,(R u120 Z2674 120),Z3908⟩⟩,⟨⟨⟨Z184,Z4013,Z184,Z184⟩,Z979,(R u37 Z1915 37),(R (R Z3206 u122 122) u128 128)⟩,⟨⟨Z479,Z4126,Z479,Z479⟩,(R u85 Z1168 85),Z2250,Z3521⟩,⟨Z596,Z1430,(R (R Z2485 u111 111) u128 128),Z3763⟩,⟨(R u32 Z787 32),(R u101 (R u65 Z1692 65) 101),Z2753,Z3930⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
