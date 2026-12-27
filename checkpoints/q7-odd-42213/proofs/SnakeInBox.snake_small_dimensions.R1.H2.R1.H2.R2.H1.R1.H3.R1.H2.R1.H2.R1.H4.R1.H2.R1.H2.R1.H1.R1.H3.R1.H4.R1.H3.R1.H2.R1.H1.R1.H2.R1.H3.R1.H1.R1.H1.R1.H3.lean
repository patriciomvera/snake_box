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
private def s2752704 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 6715398561535624495238) (lf 136904298930391) (lf 3416479)) (node (lf 113810124955783) (lf 103915996995749) (lf 1612345848116068390) (lf 125354929586206)) (node (lf 118209782145171) (lf 1135011022027194524) (lf 130857723297968) (lf 126456051843126)) (node (lf 855771900802187414) (lf 14832771277) (lf 3277077) (lf 16913358972))) (node (node (lf 13221568645) (lf 8560118009301034107016) (lf 68725718556701) (lf 126453501706256)) (node (lf 14161207443) (lf 105015777091763) (lf 66527500755017) (lf 14228414548)) (node (lf 88520954929289) (lf 1614019) (lf 1024101) (lf 15436636262)) (node (lf 2214797329) (lf 16040714439) (lf 3326251) (lf 2214797329))) (node (node (lf 1122313) (lf 15906349229) (lf 139103053652125) (lf 125354526933016)) (node (lf 117110136283283) (lf 136901614280873) (lf 909419) (lf 98967321215016)) (node (lf 120407060603027) (lf 8412670172895966150788) (lf 2056379) (lf 117661971955796)) (node (lf 1351843) (lf 14698586323) (lf 3375433) (lf 1351843))) (node (node (lf 1155085) (lf 3288670225) (lf 1876069) (lf 123155772080156)) (node (lf 47830433718279) (lf 1548349) (lf 1957999) (lf 12080185396)) (node (lf 121508719730843) (lf 12101424440460528091144) (lf 8389599329) (lf 126458870415456)) (node (lf 8412490009117514285188) (lf 1761367) (lf 3375457) (lf 8412490009117514285188)))) (node (node (node (lf 1597573) (lf 10920940892388331929636) (lf 123709622493337) (lf 86871082516496)) (node (lf 1187857) (lf 846777897163571364) (lf 131407277777095) (lf 11274616867)) (node (lf 118209782145159) (lf 12819325111) (lf 129757943038128) (lf 138550679928886)) (node (lf 1318945) (lf 13758931085) (lf 3490073) (lf 1318945))) (node (node (lf 13221666949) (lf 1532077) (lf 139103053766869) (lf 86871619387416)) (node (lf 15944596496403) (lf 105015642742935) (lf 66527500509225) (lf 15033720928)) (node (lf 6789122479188201341064) (lf 1613893) (lf 827445) (lf 16644595832)) (node (lf 123705863954589) (lf 53331750412361) (lf 3408183) (lf 123705863954589))) (node (node (lf 40134925950981) (lf 11879702695) (lf 53332690034775) (lf 138548666662936)) (node (lf 117108257235077) (lf 1116994424628740248) (lf 2056427) (lf 11274879016)) (node (lf 837756402579759250) (lf 47833655336967) (lf 139105067049149) (lf 14227955796)) (node (lf 1351717) (lf 14698569875) (lf 3162443) (lf 1351717))) (node (node (lf 95118293082253) (lf 97318390276241) (lf 130307766132901) (lf 138548935098396)) (node (lf 47832446984199) (lf 8389107741) (lf 16040911023) (lf 125356405981236)) (node (lf 8117288054694580748428) (lf 12175328519692063703106) (lf 3227907) (lf 138553498501216)) (node (lf 56628003282983) (lf 188022327394326) (lf 3359079) (lf 56628003282983)))) (node (node (node (lf 1335443) (lf 101716168335525) (lf 1117015867454570648) (lf 100065222246416)) (node (lf 7674638256168252850316) (lf 846777897163456660) (lf 1071984270166999238) (lf 12214255651)) (node (lf 1253401) (lf 12819292319) (lf 1859795) (lf 14228676692)) (node (lf 2214846489) (lf 1695823) (lf 3490079) (lf 2214846489))) (node (node (lf 9597689991) (lf 1053944579064430754) (lf 139103322218709) (lf 98966247473176)) (node (lf 29138736029701) (lf 855785096552431766) (lf 16712016103) (lf 15436374118)) (node (lf 7969822190145161560200) (lf 97926681115943859833552900) (lf 16712007896) (lf 14362001480)) (node (lf 88521223381137) (lf 15101206735) (lf 3375425) (lf 88521223381137))) (node (node (lf 40134926082057) (lf 11745419407) (lf 12986944728738600452128) (lf 92369446043676)) (node (lf 117110136348821) (lf 12685107379) (lf 15906676909) (lf 125355600674856)) (node (lf 981886983952621714) (lf 127007486173319) (lf 139104999932092) (lf 123159664394326)) (node (lf 99517413531813) (lf 121510599237843) (lf 3391829) (lf 99517413531813))) (node (node (lf 112710479093893) (lf 797232803100295312) (lf 1062977070778040484) (lf 98966650126366)) (node (lf 87421443301511) (lf 139100906021021) (lf 16040911055) (lf 138550545711156)) (node (lf 52231030431759) (lf 1695939) (lf 3326211) (lf 136354743648356)) (node (lf 96218610196615) (lf 118761685926086) (lf 3244399) (lf 96218610196615)))) (node (node (node (lf 4630585349) (lf 8560118009301034123428) (lf 1126020867820241050) (lf 116557896908816)) (node (lf 10134659219) (lf 170428463505430) (lf 1071983720075411622) (lf 1597603)) (node (lf 1261025489527668744) (lf 1441185969645944864) (lf 1024121) (lf 15033983072)) (node (lf 2214830105) (lf 5302181903) (lf 3457321) (lf 2214830105))) (node (node (lf 11208351879) (lf 15906250925) (lf 139103322218653) (lf 10201137176)) (node (lf 99516071190675) (lf 136901614297269) (lf 15638241449) (lf 16643981347)) (node (lf 50029859676187) (lf 125908377182341) (lf 2072827) (lf 876616)) (node (lf 725166411895472272) (lf 123709085556881) (lf 3522881) (lf 725166411895472272))) (node (node (lf 92919001325701) (lf 8781505959783715618958) (lf 123709555343520) (lf 13087506460)) (node (lf 1237015) (lf 12819325083) (lf 139104127590605) (lf 138549740404776)) (node (lf 85837127663781805736230924) (lf 1035945575395639430) (lf 16779165886) (lf 15772336214)) (node (lf 99517413499013) (lf 990910679573217428) (lf 3473751) (lf 99517413499013))) (node (node (lf 113809185431687) (lf 12550856883) (lf 1892455) (lf 10603790366)) (node (lf 118207768879239) (lf 139100905906333) (lf 16040927441) (lf 116560447045686)) (node (lf 105014166282395) (lf 1053962173398220994) (lf 3383707) (lf 138553901154406)) (node (lf 127004935774343) (lf 118211594469526) (lf 3482023) (lf 127004935774343))))) (node (node (node (node (lf 1106053) (lf 8486285992611741450374) (lf 123709622509721) (lf 3383707)) (node (lf 113811198828687) (lf 103916265447589) (lf 13208364209916567142438) (lf 126454441230366)) (node (lf 100615985488007) (lf 1564735) (lf 1071986469257216176) (lf 12214689846)) (node (lf 855771900802187406) (lf 15906513101) (lf 3375385) (lf 138555109113976))) (node (node (lf 11074117765) (lf 10994736881380318609442) (lf 123709890978005) (lf 136349106503696)) (node (lf 12013756563) (lf 105015777091751) (lf 57731273269289) (lf 14362001443)) (node (lf 101715631349911) (lf 1630403) (lf 1024085) (lf 1925187)) (node (lf 6509830169) (lf 16040714383) (lf 3391797) (lf 6509830169))) (node (node (lf 22541666164743) (lf 8707709976289488437388) (lf 8265136760400524181660) (lf 126454038577176)) (node (lf 99516339658901) (lf 136901614280857) (lf 1941739) (lf 100066832859176)) (node (lf 120409073885339) (lf 1630279) (lf 16846119099) (lf 123159530176596)) (node (lf 1368227) (lf 14295916691) (lf 3457353) (lf 1368227))) (node (node (lf 9887797121270329483268) (lf 97318524493969) (lf 13134568226422339960868) (lf 125354795368476)) (node (lf 47832447000599) (lf 4094074909) (lf 1648378493627121710) (lf 116560312827956)) (node (lf 121506840682645) (lf 12101532526851584983048) (lf 1024121) (lf 15033262176)) (node (lf 8412526037914533249156) (lf 52232641372183) (lf 3514795) (lf 8412526037914533249156)))) (node (node (node (lf 1204359) (lf 10920940888539839889416) (lf 136903762026649) (lf 9663963152)) (node (lf 82209907429036952849072136) (lf 846777897163571348) (lf 128108608413863) (lf 11275624488)) (node (lf 6715326495144419672198) (lf 12819325087) (lf 2056419) (lf 589891)) (node (lf 18144022470681) (lf 15906611405) (lf 3522841) (lf 18144022470681))) (node (node (lf 13221798021) (lf 1433763) (lf 121510733455517) (lf 10200834072)) (node (lf 15944596496389) (lf 855785096552530086) (lf 15638257893) (lf 15301640227)) (node (lf 7969714099905612644488) (lf 55530505183301) (lf 696373) (lf 16912449603)) (node (lf 88521357598865) (lf 53331750395977) (lf 3473719) (lf 88521357598865))) (node (node (lf 22541666230281) (lf 12819243183) (lf 53332690001999) (lf 86871887822876)) (node (lf 117110136316053) (lf 1116994424628641944) (lf 1941613) (lf 116559507521576)) (node (lf 981871590655615122) (lf 56630687883271) (lf 139104127525053) (lf 15772319828)) (node (lf 29140078370853) (lf 8043744303020015894674) (lf 3244363) (lf 29140078370853))) (node (node (lf 112710479126669) (lf 11879686313) (lf 128108474179749) (lf 10603487262)) (node (lf 87421443301523) (lf 33538661785629) (lf 1958095) (lf 126455917625396)) (node (lf 8117414157133615939732) (lf 1695949) (lf 3252619) (lf 126459138850916)) (node (lf 56628540153895) (lf 1540282755446259734) (lf 3457383) (lf 56628540153895)))) (node (node (node (lf 1597587) (lf 101716705222823) (lf 14832853147) (lf 9664225296)) (node (lf 7674638256168252850312) (lf 1499191) (lf 1071984270166999206) (lf 12215148598)) (node (lf 1261025489527685140) (lf 12819226783) (lf 1859763) (lf 14362001475)) (node (lf 53328528793625) (lf 5436465223) (lf 3522847) (lf 53328528793625))) (node (node (lf 10134560903) (lf 11879686309) (lf 123709890928797) (lf 100065759117336)) (node (lf 46732801155093) (lf 855784546461073558) (lf 15638257833) (lf 1925155)) (node (lf 1269787) (lf 125908377247941) (lf 16712007864) (lf 15033172040)) (node (lf 123705863938201) (lf 123709085573265) (lf 3440961) (lf 123705863938201))) (node (node (lf 92918464454791) (lf 16040452263) (lf 123709823844560) (lf 98966515908636)) (node (lf 117110136283269) (lf 12685107355) (lf 16980484301) (lf 126455112319016)) (node (lf 1286173) (lf 127008023044231) (lf 139104060407996) (lf 125358687682646)) (node (lf 125905692598437) (lf 121510599237829) (lf 3539285) (lf 125905692598437))) (node (node (lf 112711552966797) (lf 12282405043) (lf 1044961022799544484) (lf 100066161770526)) (node (lf 100615985504407) (lf 103915996946589) (lf 16040911023) (lf 12214362166)) (node (lf 86441664369572614550798358) (lf 1794255) (lf 3350935) (lf 138553766936676)) (node (lf 127005338443943) (lf 118761685926038) (lf 3285391) (lf 127005338443943)))) (node (node (node (lf 4630814725) (lf 8560081976655523119240) (lf 1810525) (lf 117657408552976)) (node (lf 10403094675) (lf 170427993604118) (lf 1908841) (lf 589859)) (node (lf 88520954929301) (lf 1597507) (lf 991333) (lf 15301640259)) (node (lf 53328528777241) (lf 14027448519) (lf 3506473) (lf 53328528777241))) (node (node (lf 11208417415) (lf 12684992677) (lf 139103053717709) (lf 116558433779736)) (node (lf 117108257235091) (lf 136901614297257) (lf 136904835899561) (lf 16644333688)) (node (lf 87421711769747) (lf 954875284410613892) (lf 16980599003) (lf 1925192)) (node (lf 1335331) (lf 14027432081) (lf 3547567) (lf 1335331))) (node (node (lf 92919001391241) (lf 1450033) (lf 1013430876934635680) (lf 10469572636)) (node (lf 47830433718291) (lf 12550824091) (lf 139104127590573) (lf 100067638165556)) (node (lf 88521223397525) (lf 57729259986953) (lf 2048190) (lf 136353804124246)) (node (lf 125906229502117) (lf 972894631594852500) (lf 3490135) (lf 125906229502117))) (node (node (lf 96217938927759) (lf 6863008549520194945170) (lf 61029808136231) (lf 116558836432926)) (node (lf 118209782161559) (lf 851282596235411612) (lf 16040927409) (lf 117659958689846)) (node (lf 105014166282391) (lf 1679437) (lf 3178765) (lf 16643981419)) (node (lf 100617059360903) (lf 123709622509781) (lf 3252619) (lf 100617059360903))))) (node (node (node (node (lf 1204357) (lf 8486322024707295297670) (lf 136903762043033) (lf 83572547584016)) (node (lf 927837190414786694) (lf 103916265447573) (lf 1612349146650951718) (lf 136350046027806)) (node (lf 118208171532423) (lf 4228309023) (lf 130857723101360) (lf 15772074038)) (node (lf 855771900802154638) (lf 14832738501) (lf 3408153) (lf 855771900802154638))) (node (node (lf 13221601413) (lf 1433773) (lf 139103322218715) (lf 138548129792016)) (node (lf 14161240211) (lf 105015777091735) (lf 66527500738633) (lf 14362632278)) (node (lf 119307280507017) (lf 1728707) (lf 1024053) (lf 1597547)) (node (lf 6509830161) (lf 1071971074416623758) (lf 3506485) (lf 6509830161))) (node (node (lf 40133852209159) (lf 1433647) (lf 9298167940976811278492) (lf 15771828248)) (node (lf 117108525703317) (lf 136901614182553) (lf 1958123) (lf 11274838056)) (node (lf 102815008776339) (lf 56630151028807) (lf 2072701) (lf 125358553464916)) (node (lf 1466531) (lf 14698602707) (lf 3490121) (lf 1466531))) (node (node (lf 86321394720901) (lf 11879702697) (lf 128108474425541) (lf 126454307012636)) (node (lf 47832446984211) (lf 8389107765) (lf 1958119) (lf 117659824472116)) (node (lf 121508719763613) (lf 12101532530700077023240) (lf 1024097) (lf 15772418144)) (node (lf 8412526040113556504708) (lf 188022797295686) (lf 3539297) (lf 8412526040113556504708)))) (node (node (node (lf 1335431) (lf 10920940892388331929608) (lf 136904298930329) (lf 10939924496)) (node (lf 6493974569610265067656) (lf 828761849185206420) (lf 127008828350631) (lf 12080021539)) (node (lf 7895918115861830975622) (lf 105015642808479) (lf 2056403) (lf 1597512)) (node (lf 2214846493) (lf 14832738445) (lf 3391773) (lf 2214846493))) (node (node (lf 1105927) (lf 1532079) (lf 139103053766813) (lf 10939990040)) (node (lf 29139004497941) (lf 855785096552530070) (lf 136904835916005) (lf 15302156388)) (node (lf 7969822190145161576596) (lf 55531042054213) (lf 2039929) (lf 16913031292)) (node (lf 123705863954585) (lf 53331750363153) (lf 3506487) (lf 123705863954585))) (node (node (lf 40133852274697) (lf 16040468655) (lf 53332690001951) (lf 10469269532)) (node (lf 99516339626117) (lf 1116994424494424216) (lf 16980484325) (lf 117659019165736)) (node (lf 981886983952629915) (lf 127008023109831) (lf 139105000063196) (lf 136353669906516)) (node (lf 29139809902597) (lf 1744981) (lf 3342667) (lf 29139809902597))) (node (node (lf 112711552868493) (lf 11879686289) (lf 130307497435301) (lf 10940039198)) (node (lf 100615582834835) (lf 103916399665309) (lf 1958063) (lf 12080472116)) (node (lf 8117414157133615890572) (lf 1679555) (lf 3260675) (lf 15301697636)) (node (lf 56628540203047) (lf 1540282755446259734) (lf 3506535) (lf 56628540203047)))) (node (node (node (lf 873787397950718084) (lf 101716705222821) (lf 14698569883) (lf 13087408144)) (node (lf 7674638256168252833928) (lf 34638307581975) (lf 1044962122311188646) (lf 1597475)) (node (lf 1261021641035644936) (lf 860289795624386718) (lf 1728691) (lf 14362894422)) (node (lf 2214846481) (lf 6376005711) (lf 3375401) (lf 2214846481))) (node (node (lf 11208302727) (lf 12685025453) (lf 139103322218701) (lf 10201096216)) (node (lf 46732801187861) (lf 101717107974313) (lf 136904835915945) (lf 1335403)) (node (lf 17044376608787) (lf 117111747289221) (lf 16711876792) (lf 15301640264)) (node (lf 123705863938193) (lf 14027448465) (lf 3473729) (lf 123705863938193))) (node (node (lf 92919001325703) (lf 16040583343) (lf 123709823844512) (lf 100066027552796)) (node (lf 6641530511650192507012) (lf 16845873339) (lf 16980484269) (lf 11275165736)) (node (lf 33537051025429) (lf 963883583311200390) (lf 16846282943) (lf 126458199326806)) (node (lf 99517145063557) (lf 121510599237781) (lf 3359063) (lf 99517145063557))) (node (node (lf 9961593105863934074886) (lf 12550840499) (lf 1062975421309026468) (lf 10603749406)) (node (lf 118208171548823) (lf 139100905971885) (lf 16040714415) (lf 13087719478)) (node (lf 86441664369572614550765582) (lf 1925327) (lf 3482023) (lf 15435915366)) (node (lf 100616656707719) (lf 972895731106496662) (lf 3309935) (lf 100616656707719)))) (node (node (node (lf 10000343173) (lf 8560118005452542083208) (lf 68725718605853) (lf 123154966773776)) (node (lf 14161191059) (lf 1396149973036613654) (lf 57731273498697) (lf 1335368)) (node (lf 101715094462613) (lf 565315) (lf 991317) (lf 15302418532)) (node (lf 2214830097) (lf 16040730831) (lf 3522857) (lf 2214830097))) (node (node (lf 13355901063) (lf 11611185293) (lf 121510330736797) (lf 117657945423896)) (node (lf 99516339626131) (lf 136901614297241) (lf 16712016041) (lf 16912449571)) (node (lf 102815008792731) (lf 1026932878448541828) (lf 16980598971) (lf 16643981384)) (node (lf 303139) (lf 15101206673) (lf 3227973) (lf 303139))) (node (node (lf 756683911430455428) (lf 3288719401) (lf 15504023779) (lf 116558702215196)) (node (lf 30238650343447) (lf 16845856923) (lf 130307497500845) (lf 12080144436)) (node (lf 103914654638235) (lf 57729796874249) (lf 1949886) (lf 138552827412566)) (node (lf 125906229436549) (lf 990909030104334484) (lf 3539287) (lf 125906229436549))) (node (node (lf 113810124972175) (lf 1482805) (lf 1612349146718330950) (lf 117658348077086)) (node (lf 100615985488019) (lf 1135011022429913244) (lf 15906709713) (lf 123157516910646)) (node (lf 105014032031895) (lf 5436448837) (lf 3293455) (lf 16644923512)) (node (lf 127005875364007) (lf 136903762043093) (lf 3449251) (lf 127005875364007))))) (node (node (node (node (lf 1335429) (lf 1384489) (lf 136904298930389) (lf 85771570872336)) (node (lf 927837191354310790) (lf 103915996881045) (lf 128108608643271) (lf 138549069316126)) (node (lf 118209782210711) (lf 105015911309471) (lf 130857454665904) (lf 136351656640566)) (node (lf 855771350710796430) (lf 15906480325) (lf 3473689) (lf 855771350710796430))) (node (node (lf 11074183301) (lf 1417379) (lf 123709890977949) (lf 85772107743256)) (node (lf 1220629) (lf 101717107859607) (lf 57731139051561) (lf 15033172003)) (node (lf 101715631349909) (lf 1859779) (lf 827477) (lf 16643981379)) (node (lf 88521357631633) (lf 1712209) (lf 3359031) (lf 88521357631633))) (node (node (lf 22541666164741) (lf 7449468943) (lf 9298154428528259072156) (lf 136349643374616)) (node (lf 99516071190661) (lf 833265998702641304) (lf 1925347) (lf 13087604776)) (node (lf 120407194820755) (lf 56630687899719) (lf 139105067180221) (lf 126458065109076)) (node (lf 1859747) (lf 14430134419) (lf 3539273) (lf 1859747))) (node (node (lf 112709673787525) (lf 11879702673) (lf 130307766132933) (lf 136349911810076)) (node (lf 47832447049751) (lf 4094009373) (lf 16040911055) (lf 123157382692916)) (node (lf 6936696433977169445004) (lf 12101532530700077006856) (lf 991329) (lf 136354475212896)) (node (lf 1368103) (lf 188022797295638) (lf 3391845) (lf 1368103)))) (node (node (node (lf 1597575) (lf 10920940892388331913224) (lf 1008925627905638552) (lf 98965710602256)) (node (lf 7674566190327676371080) (lf 846776247694688404) (lf 131407143297191) (lf 12080930868)) (node (lf 7896026202252887867526) (lf 12819292335) (lf 2056371) (lf 14227767363)) (node (lf 53328528793629) (lf 8707854109071898083468) (lf 3522845) (lf 53328528793629))) (node (node (lf 4764852231) (lf 1532067) (lf 123709890928845) (lf 92369177608216)) (node (lf 46731190542357) (lf 828762948696850582) (lf 128108608659625) (lf 15435874339)) (node (lf 7969822190145161576584) (lf 55530236715013) (lf 136904835801273) (lf 14227767368)) (node (lf 123705863954577) (lf 12396644407632502292496) (lf 3522871) (lf 123705863954577))) (node (node (lf 40134926016521) (lf 12819226791) (lf 1843297) (lf 10940022812)) (node (lf 117108525670533) (lf 12819341499) (lf 15906676941) (lf 123156577386536)) (node (lf 981886983818403986) (lf 118211393151111) (lf 139105000063164) (lf 138552693194836)) (node (lf 55528894308389) (lf 1531274456545656852) (lf 3178833) (lf 55528894308389))) (node (node (lf 95118293049477) (lf 11879653521) (lf 1062977070778040516) (lf 92369580261406)) (node (lf 118207768879251) (lf 139100906021045) (lf 16040714415) (lf 136351522422836)) (node (lf 1302559) (lf 1794253) (lf 3293443) (lf 15772450916)) (node (lf 100617059377319) (lf 119311441649815) (lf 3539303) (lf 100617059377319)))) (node (node (node (lf 1409359877) (lf 6789194545579406164104) (lf 16846119067) (lf 9664266256)) (node (lf 1812111379) (lf 170428463505446) (lf 1071984270166769830) (lf 1335363)) (node (lf 1261025489527685128) (lf 516145) (lf 137454121795762) (lf 15033172035)) (node (lf 6509830175) (lf 7449747535) (lf 3424553) (lf 6509830175))) (node (node (lf 10134610055) (lf 11879686285) (lf 123709890863261) (lf 13087473688)) (node (lf 83418980840616371454885892) (lf 101717107974297) (lf 16712016101) (lf 1925283)) (node (lf 32437673631771) (lf 125907840311429) (lf 136904768684216) (lf 15435874376)) (node (lf 123705863905425) (lf 15101206733) (lf 3506497) (lf 123705863905425))) (node (node (lf 84122371432581) (lf 16040452239) (lf 123709823778976) (lf 10469531676)) (node (lf 7822122132367603810436) (lf 12819325107) (lf 15906480301) (lf 136350717116456)) (node (lf 85837127663781805736280084) (lf 1035941177349128326) (lf 2048238) (lf 14362173526)) (node (lf 125906229469349) (lf 990910679573217476) (lf 3408215) (lf 125906229469349))) (node (node (lf 87420906365063) (lf 12148170899) (lf 1062977070777794724) (lf 13087522846)) (node (lf 100615582834823) (lf 139100905971869) (lf 16040960233) (lf 12214403126)) (node (lf 88521357615255) (lf 1794243) (lf 3547567) (lf 136354877866086)) (node (lf 127005875314855) (lf 118761685827734) (lf 3342703) (lf 127005875314855)))) (node (node (node (lf 11074084997) (lf 8560118009301034123400) (lf 53332555767837) (lf 125353990062096)) (node (lf 10403111059) (lf 1396149973036613654) (lf 57731273498665) (lf 14227767331)) (node (lf 119307280507029) (lf 581699) (lf 991285) (lf 15435874371)) (node (lf 6509830173) (lf 14027448463) (lf 3309867) (lf 6509830173))) (node (node (lf 13356032135) (lf 15906218149) (lf 139103053717661) (lf 123155503644696)) (node (lf 117108525670547) (lf 101716973658265) (lf 1117020816129425576) (lf 16912769148)) (node (lf 120407194837147) (lf 1026937276495052932) (lf 2056411) (lf 16912449608)) (node (lf 319523) (lf 14430150867) (lf 3342661) (lf 319523))) (node (node (lf 756688309476966532) (lf 3288703017) (lf 8634112179769926238370) (lf 117658213859356)) (node (lf 47830836387863) (lf 9224227824150620029082) (lf 9298226494919463764140) (lf 13087703092)) (node (lf 103914386186389) (lf 12101532530700077023300) (lf 16779165886) (lf 125359358771296)) (node (lf 6641602578041397330052) (lf 990910679573102740) (lf 3318163) (lf 6641602578041397330052))) (node (node (lf 113811198713999) (lf 1387141674136010772) (lf 1612349146718330918) (lf 123155906297886)) (node (lf 118208171532435) (lf 1135011022429847708) (lf 130857723298000) (lf 125356540198966)) (node (lf 720663361889681550) (lf 14027432133) (lf 3457297) (lf 16912449643)) (node (lf 127005875298439) (lf 119311441764505) (lf 3187075) (lf 127005875298439))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x199a1f2c34707c9 0xbcc1484785887e 0xab23c3c0cd03b2 0x754148478984e6) (w 0x8f40b3478b819a 0x18042f3478d8476 0x15e42ea83ea8bcf 0x11343c7c1170b06)) (q (w 0x175630185d48f23 0x17ac24047938b82 0xfac2bac5d90aea 0x1e561a384a303d6) (w 0x160c3cbc6030b4d 0x44c3cdc2990f33 0x1e7e28984928f3b 0x155a3d0c0e30225))) (q (q (w 0xa419e47a38a1a 0x15341eb83d9099a 0x5223d2c3c10a76 0x5420adc15b0136) (w 0x1e9e0b4816d05a6 0xf9c3d4c5d50b05 0x153428683d88f57 0x1ebe07382988f5b)) (q (w 0xfca3d8c5390a99 0x2f40b340f581ea 0x39c1f447b38276 0x93c15182048f6b) (w 0x1ede3d886f0840b 0x1cba3dcc1ad025d 0x1eee31c873d0816 0xf622c6c6010b19)))) (q (q (q (w 0x13343d847bd8196 0x1f0629c85508f7f 0x1f0e15f82c30dad 0x1f1629c82f50aa1) (w 0x17623e3c3130461 0xab23e4c5eb0bf2 0x18042e847cb8622 0x1b0416286ee8ba3)) (q (w 0x14e42a747c38f86 0x1f3e3cb85b08f9b 0x1f4632980cb0cb9 0x8823e9c4cd0aa5) (w 0x13b411847d583ae 0x9dc14547d7898a 0x74414847d98182 0x133427685008fb7))) (q (q (w 0x88c2b985a08fbb 0x1f7e1df83d88b43 0x1b8a3f0c2f70aa1 0x1f463e880c3018a) (w 0x8c23f1c43f07b1 0x18042d147e58466 0x1aec39480148fcf 0x1fa626985528e53)) (q (w 0xbdc14547eb8882 0x1fbe18482308fdb 0x8723f8c2c10a65 0x11523f9c1c10386) (w 0x1fde0d687f58862 0x10623fcc6030bd1 0x10d422947fb8a76 0x88e2cf82228ffb))))) (q (q (q (q (w 0x11522cfc1ad08b1 0x10e43f047ff8826 0xf240a084189003 0x19b433b80148283) (w 0x71415786928cef 0x9cc3f648038386 0x20162b2875c8fdb 0x201e31d82c30dc5)) (q (w 0x202631882b90c65 0x202415e82c30db5 0x202e2b2874e9013 0x165e2cb85fd0b65) (w 0x18a22a1c5430a2d 0x14e42ab45b3832e 0x20362b286490bfb 0x8c2407c04f0c09))) (q (q (w 0xa32408c2ef05ea 0x123c406481384e6 0x2056035808e901b 0x205e17882f90461) (w 0x17222b8c5730ae1 0x15ce1b4857b0bfe 0xa2c183823b0461 0x15ee1398789051a)) (q (w 0x176a40cc2790a2d 0x206e2d685db8bc6 0x18cc31888090f11 0x207e29d8516903b) (w 0xde2410c5650c91 0x141c280839b09ae 0x8e427f48238646 0xff429842398a0e)))) (q (q (q (w 0x209e40d83ea904b 0x20a627f823909bd 0x20ae12482130401 0xa6a416c5410461) (w 0x37c3c8482f9036 0x184c0d386568f23 0x20ce2f185c49063 0x4642c5c5770b15)) (q (w 0x20de0578652906b 0x15a62b585690001 0x1404283838309bd 0x15ae25383628707) (w 0x150a41cc13d0301 0x1442b5483b878a 0x1b8419686e88ad7 0x1bfc19686f6907b))) (q (q (w 0x21061398288907f 0x16ba2cec5770b39 0x7cc11845778aee 0x210e05781188b5f) (w 0x204a422c1db1081 0x1441b148138572 0x172e2e58368908f 0x212617982ed0461)) (q (w 0x212e29f813f0831 0x155a426c48f0bf9 0xe0c411884f8a7e 0x93c15182010426) (w 0x21343c085330aba 0x123c245803f0386 0x8c426e84708427 0x14fc2a0821106f2)))))) (q (q (q (q (q (w 0x93c15185570402 0x70c19185330aba 0x123c2458781007e 0x1612108c34d091a) (w 0x8421c1c5a30c02 0x159424782130bfa 0x84e419835e8423 0xa2a246c0af0cb5)) (q (w 0x8ec14544dd804e 0x18063c382308b47 0x20da2e1c5f90b85 0x28c13d47818166) (w 0x214615c8840906f 0x11c2429c2b90f11 0x17442c2485589b6 0x215e0d181168ba3))) (q (q (w 0x166242cc2b90a65 0x216e2c385998bf2 0x113c42ec40f0a61 0x84610883cd0916) (w 0x1e843d4c7a907d1 0x20bc1f4485f81c6 0x20b2430c0e3105f 0x64c3c8482d8992)) (q (w 0x218e05381128f23 0x1562432c3050539 0x70c41548678a72 0x21a6181829c9057) (w 0x1b62435c0df0ce5 0xce4239486d8aca 0x21c62b2870890df 0x21ce12082d505fd)))) (q (q (q (w 0x21d60e784a70415 0x15e62bc85a70535 0x84642682111015 0x19e22d3c0690121) (w 0x9b4048487781be 0x19e4028866e90f3 0x21f6185855e90f7 0x1d740f388610e11)) (q (w 0x2206151855c90ff 0xd342b2853310fe 0x2034247848b0686 0x20941aa480d909a) (w 0xfc108880d0646 0xe6c28342118916 0x101415e83551056 0xfc19185310a66))) (q (q (w 0x846108848f0916 0x1652406c6030b81 0x98431246038c06 0x21fe1628536909b) (w 0x232441c3bf07e5 0x150443e488584a2 0x2161288084910f 0xa7e14f881b07d1)) (q (w 0xbfa40dc1ab0125 0x8a418048898476 0x102c29842fd85fa 0x804127855c8603) (w 0x20b2445c03f0386 0x70c264853f1046 0x7cc01f882b0aae 0x208e245848f1116))))) (q (q (q (q (w 0x208a415c4010a61 0x122c299848f1102 0x11cc1c384708917 0x2bc0cc885e891f) (w 0x22061df83da9047 0x832445c251010d 0x34086488d80a2 0x2bc32a488f8022)) (q (w 0x224e20385349123 0x24a44ac4010a69 0x12c4299489780f6 0x14001810c9133) (w 0x9cc26e88509137 0x22761e283f089bb 0x185e028804b0c2d 0x17162e285e30bd9))) (q (q (w 0x8a413a81e10511 0xf401f82ae913f 0x228e01581e09143 0x53a452c45d0925) (w 0xd409748a78826 0x4c400f828c9153 0x17e42f548ab818e 0x22b61d884588bd7)) (q (w 0x80a301c6030bd1 0xab40e1824901ee 0x13842ab48af8556 0xa2c16788889163) (w 0x1ec12c4889851a 0x22ce0fe82aa84b3 0x220a09ec13d05bd 0x13342a748b587f6)))) (q (q (q (w 0x4be201812e916f 0xf6a3f2c24b0fc9 0x144c14448b98196 0x22f6289828c9177) (w 0x245cc3bf1171 0x7fc15745718ae2 0x23061a3829e917f 0x80a461c07b0309)) (q (w 0x156415584ed09ca 0x1fbe18787ee918b 0xa32463c22d05fd 0x94c15548c983ba) (w 0x14e418785591197 0x1e2412782ae919b 0x233411848cf84e6 0xa32468c2f505de))) (q (q (w 0xb5428b45a38b46 0x16e62dd85b891a7 0x120246ac7ef0f11 0x9cc46848d7868e) (w 0xd401c808c91a3 0x17a4406836291b3 0x2c00180d68bd3 0x236e01d82aa901b)) (q (w 0xf6246ec40d0a69 0x117424848df8862 0x238e01083da91c3 0x19522c9c5bb0b25) (w 0x20b2472c70905d2 0x239e2ae855b09da 0x23a63bc82e90cc9 0xa64475c3030ab5))))))) (q (q (q (q (q (q (w 0x1334451828c91db 0xf7c3d6851509aa 0x32c20484310f7a 0x9cc07987ca9147) (w 0x1f1e3e388e691df 0x11d2443c4e5110e 0xc2c2ad48f18a16 0x1dca479c82d0462)) (q (w 0x78247ac73f065a 0x222a011c023047a 0xe4042488b8072 0x8e0e08022810b) (w 0xd5a13dc1c504f5 0xc9c22f43578646 0xd56191835488bf 0xd021e5c3250795))) (q (q (w 0xc8419d43418642 0xcf6190833c8677 0x80219fc321067d 0x70c10142018386) (w 0xd6619183588407 0x78226fc4c309bd 0x7040ef41e18382 0x78e0e081e283bf)) (q (w 0x8120f2c1c103c9 0xb6c41b42058386 0x151e2a38872906f 0x22e2439c2b711dd) (w 0x7043f248b987fe 0xcc618e83308fcb 0x1372260c4c109c5 0x127446b44dd8572)))) (q (q (q (w 0x2196073886489c7 0x1e9244fc22f113d 0x233c2bd47a586ee 0x15be2b780008af7) (w 0xda2000c56d0001 0x17341b4456d8b92 0x15fe2fc857e86d3 0x16422c4c5e30b11)) (q (w 0x16ec2c745918bc6 0x15b62ff856c8b1f 0x22ddc5fb0b79 0x177c2be40018be6) (w 0x15be2ef856e8afb 0x521b8c3710029 0xc8400a4325864a 0x16f634a80148643))) (q (q (w 0x522e4c7250029 0xc8c00a431b8636 0xc9e19380148647 0x521b6c36d0029) (w 0x1b1c00a437786ee 0x177e38e80148b9b 0x522f1c70d0029 0x1cb400a45f38e22)) (q (w 0x17ee38a80148bf3 0x522ffc6f50029 0x18dc00a46958e42 0x1b1e38c80148c6f) (w 0x5236fc6df0029 0x196400a46158c2a 0x4e0098378802b 0xde232cc69906f1))))) (q (q (q (q (w 0x3c1bc40098012 0xde635b8658801f 0x20da22fc1c708bd 0x6ec2de4659838a) (w 0x172635a85c88b7b 0xc9a18dc6970635 0x1a2c2e64327838e 0x177e35685de8b9b)) (q (w 0x17ca2f1c69d0bc5 0x1afc2fc45f38d42 0x17ee35285fa8bf3 0x1a522ffc6930bfd) (w 0x18b431b46958d62 0x1a6635486c68c6f 0x185235bc68f0dbd 0x193c00a460d8c1a))) (q (q (w 0x18561b787a4802b 0x13ac00780090649 0xc62363c3c30f46 0x1b7e18287af0f9e) (w 0xf0426184d30d8d 0x130e21883d90f5a 0xa342d1801f03c1 0x3c00987288d8f)) (q (w 0xc8237ac77d0012 0x1ca2386c0f701da 0x1eba388c0f701da 0x15dc14c4715860a) (w 0x9d426882fe8e33 0x22f4148828d08e2 0x13fa38ec4b903ae 0xa2a27fc4cf076e)))) (q (q (q (w 0x143c2a085a305fe 0x1c963f782ac8e43 0x1cb637083470dd5 0x1e9625984e50a01) (w 0x17f42ad82550629 0x75414647af8a72 0x1dca41bc2730f9f 0x114a477c5190a36)) (q (w 0x147c37448f78762 0x12cc3cf48f98a36 0xb8c36f479f89ca 0x13940fb84928dbf) (w 0x23f621f855291f7 0xa2247fc8d9055d 0x227c13a8901804e 0xa44011816c913f))) (q (q (w 0x17462e883ce9207 0x107c05789058232 0x24261fe8534920f 0xa2a485c5390ab5) (w 0x17ca44fc275113e 0x2ac08c490d817a 0x24460f5847e921f 0x82209ec2750279)) (q (w 0x1542104c1bf037a 0x42c049138a7a 0xe1c015833c8003 0x24560f584808b03) (w 0x245e06080d30635 0x154248cc0d107b1 0x10a437a491b8716 0x14e43e685510716)))))) (q (q (q (q (q (w 0x247e06983d8923b 0x45a2b7c0a90add 0x164c0b9492180a2 0x3fc08287289247) (w 0x15b62b685ce924b 0x17f212cc30d04b1 0x249e38085cf89ca 0x15aa494c3111215)) (q (w 0x82a495c31f063a 0x2da496c1bf037a 0x249c38440018002 0x249e188855a816f) (w 0x82a497c4e50a0d 0x143c2a8493180a2 0xc443434933851e 0x24de0288364926b))) (q (q (w 0x177a49cc02b0641 0x24ee0048013001e 0x125a49ec4e50abd 0x70449c449789ca) (w 0x24fe06e829a9273 0x1f324a0c4eb0bf9 0xbd617a894389aa 0x124a4a2c89f0461)) (q (w 0x13b4408494789ca 0x88a4a4c7c10bfa 0x124a111c25d04be 0x17ea12ec4e903fa) (w 0x1d640098009001e 0xbd43f7855a84bf 0x1df435d894b8a72 0x25124a7c783129b)))) (q (q (q (w 0x13b42fe49459022 0x1aec17a894512a3 0x253c16587830efa 0x159c10381110aca) (w 0x180e301820c8efb 0x24fa4a2c1eb0415 0xfda4a7c5ef0aee 0x1cfa4a9c0d90686)) (q (w 0x1cec34e85651296 0xe1419e495580a2 0x3044abc3d907b6 0x14f42a74959800a) (w 0x7ac4a7891092b7 0x13842728737093e 0x21ec2b2873f0bfa 0x21ee02886f7040e))) (q (q (w 0x242c2fe825511e5 0x159439f894f85ea 0x1cec34e873510f6 0x1cfa39dc95500a2) (w 0x252c405487b8aca 0xae448486a10e96 0x210426e81e092ab 0xc5c106495d8572)) (q (w 0x255218bc5870b32 0x15943b949558a4e 0x1dbc356894b12bf 0x13542a7495592aa) (w 0x42a4b0c2311022 0x258e1f983f1007a 0x25961df83fd12b2 0x2400780130649))))) (q (q (q (q (w 0x13ac21684410a2e 0x17f44a4845f04ea 0x1c2423c87af0a72 0x1a4c3828565016e) (w 0x1df44aa89070caa 0x4444b286f9107e 0x2de3be873b12aa 0x170c1ed832906c5)) (q (w 0x45c191858701a6 0xfc406c81050686 0xefc1fe895907e6 0x1c144a78870907f) (w 0x1df44aa80b70d26 0x1c16004833c816f 0x21c61ec83db070a 0x7ac39b86b1107d))) (q (q (w 0x13ac2ae8303053a 0x209424d84b106ae 0xa4c4b2810507e2 0x45c2c187970222) (w 0xefc1fe83f301b2 0x155c2858492820b 0x1d1c41fc4b109ca 0x1e5c14e81e703d6)) (q (w 0xc1406e81170b06 0x155c28584909293 0x12c441f84e50422 0x25562bb85ee907f) (w 0x155c270847f052e 0x259e18988e692cb 0x1d2c350894f1015 0xa724a4c9490cf6)))) (q (q (q (w 0x25223ccc1170f32 0x2dc39d877d020a 0x252620d8904820b 0x83610685970631) (w 0x1a042cbc0dd0f31 0x1dcc485894f0606 0x25a63b786ad0aca 0x25a40f5883f0ed5)) (q (w 0x1cec082877d0a4e 0xff41ec40b7816e 0xc142cb4105877e 0x1cee17b87ea8b2f) (w 0x127c0f586030901 0x216e42d81168c07 0x155a4b4c3a10abd 0x70414444c98992))) (q (q (w 0x1314264496b838a 0x35e0b180d6898b 0x132606880d30029 0x59a05bc1a3016d) (w 0x2424b6c28f0046 0x304191409184ce 0x132606084c892df 0x145a4b8c5650bf1)) (q (w 0x131c22f497388be 0x131e06083da88bf 0x1f32480c9010515 0x36414e491b9236) (w 0x20b443e823092eb 0x20a243ec26d04ce 0x23ac4b2482989d6 0x201605b880492cb)))))))) (q (q (q (q (q (q (q (w 0x1ec24b2c53912c9 0x20124bbc4d30876 0x20fc3aa81eb12ca 0x1cc425388590df6) (w 0x259605b877d0ea6 0x15622c7c58f02ad 0x25724bcc4ed0626 0x15624aec2b911a2)) (q (w 0x204418587cd09ee 0x165c33e897912c2 0xbd44ae86fb03d6 0x12c43aa88050a72) (w 0x68c3528759040e 0x2dc398896500a2 0x212414540b78efa 0x8fc428475981a2))) (q (q (w 0x14e4468895d0a9e 0x21f4283477d8572 0x21f64a0825e900b 0x19f24aec3031215) (w 0xc1414c496581ba 0xe1c19e497b81ba 0x816102821a92fb 0xe4e1cb839308f9)) (q (w 0x124a1cbc4b311f5 0xd5a245c4910916 0x25fe24488fb8742 0x14d24c0c09f02a1) (w 0x94c2ac4983880a 0x261e21883de930b 0x155a4c4c4cd0a99 0xb4c0a7498b92fe)))) (q (q (q (w 0x263e02b8130931b 0xfca031c57300c5 0x159c3674573878e 0xd1c458847c9323) (w 0x264e03480949163 0x265626881db08e1 0x84624882110925 0x14ca4cbc45d08e1)) (q (w 0x11742374999896e 0x924046499b895a 0x954465499d80f6 0x9cc46d88529197) (w 0x14e4468855091b7 0x26861d38504933f 0x8424d1c03b0405 0x11f2108c4ad08ba))) (q (q (w 0x20b24d2c3eb0f92 0x1fbc2ae855b1196 0x1f7e1fd87de934f 0x80a126c24d0ab9) (w 0x10c42a949a98492 0x211617988449357 0xa5a4d6c0cd1191 0x38c1f449af837e)) (q (w 0x26ce02686129363 0xc7c1d383bd06c2 0x26cc08b49b5863a 0x26de22e85169367) (w 0x26dc4dcc5290e35 0x115438b49bb86ae 0x105c1b989ba937b 0x10541f8827d0cb2))))) (q (q (q (q (w 0x26fe295870e9377 0x241a4ddc9bb07fa 0x1c2c38b870f00a2 0xfcc0c5840107fa) (w 0x51c04f86570cea 0x105420b831d0282 0xa41ec41418826 0x241c4de414787ae)) (q (w 0x1c3c385831d00a2 0x4fc32b8199123e 0x10541f9810b02ee 0x1b140a0831b0826) (w 0x1b7416186350582 0x148c39549c19376 0x241c32b87e11387 0x1c5c38780510346))) (q (q (w 0x270420083fd0e16 0xb0c16086350d8a 0x105c18e89bb0dba 0x13a430049bb8826) (w 0x1c6c4db82110cb2 0xd5c2c385c30ad6 0x3740c983f9022e 0x4fc0a186750216)) (q (w 0xc743918697063e 0x105420b83730de6 0x14420087171376 0x18d40a0831b0e16) (w 0x66c4834141880a 0x1440a086570327 0x1c2c38b86350e1e 0xc74200840507fa)))) (q (q (q (w 0x17462e881128283 0x1806057819b083e 0x5dc09f8657137a 0x36418e81110216) (w 0x27c18d81470e1e 0x241e20a841307e6 0x14d24dbc5650e55 0x195a0a0c9bb0282)) (q (w 0x27c0858601027e 0x26f631a831d01b2 0xfc429b84b506ad 0x26ec20a8373080a) (w 0x18d20a0c1410d8a 0xd5a483c141120e 0x100438b8373107e 0x26f41fc49bb920e))) (q (q (w 0xff438b870f1376 0x10540a089070802 0x195c09f86748283 0x44a483c0ad0e2a) (w 0x68c08949bb815a 0x45c02886c4937b 0x15dc47649c18582 0x38c18f89b10bba)) (q (w 0x14ca476c713082e 0x107c1e749c58936 0x245436243cf815e 0x126c25884bd0e3e) (w 0x19d24e3c5eb063e 0xb0c17d813f0e2a 0x271c29949c985a6 0x17642bb89c91397)))))) (q (q (q (q (q (w 0x15442a682410bba 0x19d24e4c4170826 0x27241f480e712f2 0x154412082d30462) (w 0x1c8c34b831f0a9a 0x1c3a4e4c413082e 0x14d420589cd8a46 0x18d44e489b6939f)) (q (w 0x1bcc0a0871311da 0x184c13086de9393 0x6cc0db86750cae 0x1b743628189035a) (w 0x1c5c16182c508aa 0x1c4c20989c90a6a 0x1bcc0a088ed0c6a 0x10344e4871693a3))) (q (q (w 0x1bcc0a088ed0c6a 0x6b422a414193a2 0x272618f89b091db 0x1ef24e8c4ed0ab9) (w 0x147c36e47bd8812 0x155a48bc91713a7 0x90411889d589da 0x1a5c2a8854d05a6)) (q (w 0x275e20984170e46 0xef422b49d98e56 0x1ed618f87b493b7 0x504393856313b1) (w 0x1b740ee828e8283 0x276628d851f0e36 0x1c8c34b89d112c1 0x13942ab49dd8a72)))) (q (q (q (w 0xb4c17b814e93bf 0x248e49185dc93c3 0x3d61df83ff01e9 0x1caa4f1c5670e2d) (w 0x1c43d349e58ac6 0x6cc0d6814a80e3 0xc7c49183ec8f4f 0x248e28e870e87db)) (q (w 0xb644f3c4eb0ab9 0x27a60a5814d0026 0x158c39584311245 0x10e421a89e893d7) (w 0x4c004831a93d3 0xe7c0c249ed8762 0x13c424c49ef88b2 0x27ce09d865693e3))) (q (q (w 0x27b24fac31f1229 0x11b41ee49ed876e 0x26d64da870a93ef 0x1c5c4fcc5391001) (w 0xb4c3e049fb8ace 0x27724f4c14d13d2 0x5144eec9610626 0x159c38b853913d2)) (q (w 0x27720a2c7230d2e 0x277629c87230d2e 0x5124f4c7190bb9 0x5164f2814113f6) (w 0x274a4f9c9f30ce9 0x146c38d4145828a 0x245c1ee833913a7 0x27644f086dc93f7))))) (q (q (q (q (w 0x27ec28a89170a3e 0x504491831b0862 0x5164f1814513ca 0x52c114822d11e5) (w 0x245e3918697029e 0xb4c40b897902a1 0x14e448b843f0aa2 0xfb24ecc7230d2e)) (q (w 0x1c6a1f6c0e7089a 0xa3c0ee89e18a4e 0x14ac36e82f7019a 0x14e44bc4917922e) (w 0x1c3c48b831a93f7 0x1b7218dc14113b2 0x276617b89178a56 0x38c0cc80af0ba1))) (q (q (w 0x100420687130c6a 0xb6c4ee45d1863a 0xc6c32c82db02a2 0xff41f942db8282) (w 0xfe41d085fc8637 0x1c8c009809f014a 0xb0c14546599236 0x14c4258897293bb)) (q (w 0x25ce391854f099a 0x27ce0cb819f13e5 0x25ce05180a512e5 0x102c4ee89170e1d) (w 0x177438c80e30c6a 0x102c221855093fb 0x4ec4fe89b10c6a 0x1c5c4f983ed0cea)))) (q (q (q (w 0x25cc4758133063e 0x23ae04d80a31236 0x106c21c85d10cad 0x23ac20385510e1e) (w 0x174632c871312e6 0x101c31a88230e1d 0x174232cc31f081a 0x27ec40845d18a72)) (q (w 0x204448b48eb8dba 0x1c3c391869713f6 0x5e4485491b8816 0x27c04d891b025a) (w 0xf6c232833c9237 0x1c3c20583010876 0x14e428b854d0a56 0xb0c36e82fb0482))) (q (q (w 0x26c002813b1236 0x28e16980a3014a 0x1c542d685db0f69 0x15ca051c0a30cea) (w 0x28c389809f080a 0x2941f940a38ba2 0x163c2e94465813e 0x195c05783cf083e)) (q (w 0x1c5c38789f313b2 0xc74232840107fa 0x195a1e7c2e10266 0x14ac36e82f71046) (w 0x196446f441f863e 0x26f405688ea88cb 0x38c39186970b16 0x119438b89b10bba))))))) (q (q (q (q (q (q (w 0xb4c18f8657029a 0x1c5a232c41f0e1e 0xc140c8840707da 0x4ec0b0867507b2) (w 0x1c4c20f870f08ca 0x29404d8133079e 0xb6c2e880a30c6a 0x51439381410de6)) (q (w 0xf641c283da8137 0x1cac2b287168147 0x4ee20585348267 0xfc2099c09b0265) (w 0x128c4fa42db869a 0xfb60d189c0879f 0x1f1a20fc2d90ab5 0x107a232c7230d2e))) (q (q (w 0x126c29842dd85ba 0x1c6c1628998883f 0x15ce1e7849d0d8a 0x239a2c7c72313d9) (w 0x5342e8c22905b2 0x163c22c859f0366 0x4cc0a0840d0d2e 0x14c20a0c1450e4e)) (q (w 0x211c362414d8962 0x174e25685308b1f 0x1c9a32cc42f07bd 0x12f436247c78a62) (w 0x1cac29286dc9047 0x15ac38548eb8136 0x1c7c4fa85ed1066 0x225416086c50962)))) (q (q (q (w 0x246e24d831d063e 0x25ce2f685db1361 0x27d441149d9863e 0x1c4c4ec84b10e3e) (w 0x24aa411c49b1236 0x1c4c38589b10f26 0x14c43f884010d8a 0x27323c9c31f1046)) (q (w 0x27d2411c531080e 0x12b4362871f12e6 0xc7c411849b0976 0x246e25b85309047) (w 0x208c389892b8802 0x18d447587930e36 0x26c39581330282 0x26e37981450e4e))) (q (q (w 0xef433a81af08b1 0x9842bb8613127e 0x27d40f586030bde 0x4ce38d849b063e) (w 0x5061f8803d07e5 0x26c0a2c3fd077e 0x208e25b89e08f27 0x245a3c9c7930e1e)) (q (w 0x17a41e748eb8fe2 0x18d438580510946 0x23ac3628531080a 0x514387831d063e) (w 0x5cc2c885ac939b 0x276606e897b060a 0x1e4c04d89cd0de5 0x27b62728490939b))))) (q (q (q (q (w 0x129c38d89f388ba 0xd4c0fc86c50e16 0x1c3a4fac353092e 0x117429883fd13c2) (w 0x27fe266847093fb 0x82c29181c90e56 0x1441b185c70b3a 0x1014387863513c2)) (q (w 0xc7418f853107fa 0x11ca500c49503ce 0x28043854a038676 0x27f424a81f90d8a) (w 0x273438f835313ea 0x3a0fcc09b0f26 0x115422c84370762 0x2c391814f0352))) (q (q (w 0x5e422a479385ba 0x105c20981798ab6 0x13cc18a47938f26 0x54420b85570ab6) (w 0x26c00582dd0f26 0x1e4c41f87168f27 0x27360d484548f27 0x184c27289b51009)) (q (w 0x27040c881a10cea 0x38c39186970a5e 0x17642e185dd0b16 0x14be385831f1362) (w 0x14cc24d84b50b1d 0x170c18e870b0a5e 0x14be18f89b10bb2 0x1c5c38583ed1395)))) (q (q (q (w 0x17742ec858b0a5e 0x1c4c18f80e31362 0x14cc25689e08b1f 0x18d420582c30e1e) (w 0x1394108458f8b1e 0x270620589be900b 0x13942ac850b0915 0x15dc14c8303138e)) (q (w 0x38c4d885dd0bb2 0x163c36e89c10c6a 0x7e43c98713063e 0x12f4299458f8de6) (w 0x1b144e0c2c10f27 0x1b742ec85eb079e 0x101c38789c90a56 0x272e385840d0c6a))) (q (q (w 0x1c5a4fac4bb0a65 0xa0c23849fd9396 0x28161d384529403 0x26324f0c91b13c1) (w 0x10c43d689ab01a2 0x281e27e8452931b 0x10c40058615131a 0x27f44f0870f0a62)) (q (w 0x134c19e498d8e2e 0x1eb44c389e1899a 0x26e436e4a098862 0xb4c0af814e9417) (w 0x18545048a0b0fa6 0x27f4001800b0862 0x26fc38f898d0e2e 0x57e38f898d0dba)))))) (q (q (q (q (q (w 0x2c3d380f10309 0x263602681168f4f 0x26ce0c481af1365 0x26c42ee858b115a) (w 0x1e9c31a80e3063e 0x52c0a7808105b2 0x1c3c2178433001e 0x2c39184130a46)) (q (w 0x11520a5c71713fa 0x26c42ee858b1366 0x18d23d3c31f01c6 0x5223d3c7a711da) (w 0x174634b81b30ba2 0x17642e189b508a5 0x11542e886351362 0x57c395814b0f4e))) (q (q (w 0x27f438b800b063e 0x26c38587130e3e 0x52e2c786f303f2 0x24c16e823708c9) (w 0x184c03b81ab011e 0xeb402086750c6a 0xd8c3da89c9074e 0x17b441985db06be)) (q (w 0xc7418f84a3079e 0x9bc03b881a82bf 0x1541d383ad0c26 0x14e44e7872a8357) (w 0xd7c2e087f91162 0x18d416281ab138a 0xc7c3da89c90cea 0x9bc28341ab863a)))) (q (q (q (w 0xe9c1d684e10c26 0xc7418f835f08fa 0x68c0718116846f 0x79c10f82c50c6a) (w 0x14c28384e1090a 0xd741d6861304de 0x17742c5831f074e 0x170c2f589c7046e)) (q (w 0x26da16ec1ab0bb2 0x18d21aec509099a 0x9bc309804d0ae6 0x1b741f687d488cb) (w 0xed400789bd120e 0x38c02686130776 0x11941ae85730c6a 0x1c6c16e83610082))) (q (q (w 0x17ac4e38237093a 0x17642bb858b0b86 0x57c36281ab0bba 0xc74391831f0e16) (w 0x1bcc0fc87130136 0x52e0a5858f0e3e 0x57e29e8417029d 0xffc0d5c0c50fc5)) (q (w 0x159c39341f9877e 0x275c0a742378296 0x10c40af855105a6 0x8dc38b809b0016) (w 0x26e0a587271246 0x14e43e089d5102d 0x26c21c87230d2e 0x50204dc2370e2e))))) (q (q (q (q (w 0x26c4f2415f8a1a 0x279204dc14b0e4e 0xf0c1ec414b8f7e 0x27ac0a589d2846f) (w 0xb76266895a8297 0x44a1aec24b0a09 0x14fc20c43618332 0x114a20bc3c107db)) (q (w 0xb0c29a4465876e 0x1c2c1e7871e890b 0x52c3e343cf8962 0x4cc028870a8ae7) (w 0x1b1431a8531096e 0x26e2099c2c10586 0x4cc36e8573096e 0x52c393814d0e3e))) (q (q (w 0x52c39385350de6 0x15ce1e281408267 0x1b744e5852f0e3d 0x1bcc20087130a56) (w 0x101c387840d0c6a 0x4ce0a587270266 0x22da0a5c2c51305 0x121436e452f8a72)) (q (w 0x14c425b871b0a52 0x14cc16189168b1f 0x208c2c7840b0e1e 0x163e2c7840b0e1e) (w 0x174625e82c50a65 0xeee1dd806b0129 0x9bc10d878d11cd 0x13432b86131062)))) (q (q (q (w 0x29c05686750082 0x68c4de897b022e 0x218414c81e70606 0x1a5c18f87f10dba) (w 0x162c2bb80e30136 0x27242ec89c70bba 0x1c5c385858f0c6a 0x215a04dc6f30266)) (q (w 0x162c04d86c500a2 0x1bcc4e480e30bba 0x1c5c385858f0c6a 0xbdc45b409b8266) (w 0x2dc4e185d98a72 0xc740c986570136 0x18d402881330e2e 0x1c3c48b870b0b1e))) (q (q (w 0x184e04d8713104a 0x184c24d85e9079d 0x1bcc18e831f00a2 0xc7e385858f0c6a) (w 0x1c4a1e7c4bd11d5 0x1b1425e809b104a 0xf3c387409b863e 0x26e18f86c50136)) (q (w 0x26c393813313c5 0x14241ce85008137 0xc7e27785008267 0x141a1e7c207097d) (w 0xd5c1f844bf89d6 0x163e1e283f289df 0x14da2f4c0fb1105 0x9841074613881a))))))))) (q (q (q (q (q (q (q (q (w 0x195e21883d68c6b 0xa3234bc4310f61 0xaf429a46c58196 0x1c2e15e813a8de7) (w 0x1c4e0eb80b90519 0xaca38bc4e110cd 0xad4145471b8622 0xdac1d888288e3f)) (q (w 0x2400985f28e47 0x4f2395c74b001e 0x20b4424813d8616 0x1d2e13682670462) (w 0x1e9e05c80c70be5 0x5a621b806b02d1 0x1ed60eb82750511 0x77a3e3c4070a61))) (q (q (w 0x1f56237823b0056 0x1f4c2a6850b08e2 0x34414647e3899a 0x214240dc2730572) (w 0x14e4468854f08d2 0x68c2d9446990b2 0x3c00986368a9f 0x1fea2d9c6450012)) (q (w 0x53a322c425078a 0x14342ad42d985b2 0x208e3f788668ff7 0x1e5c414c0e30531) (w 0x90416782309063 0x26ea42bc5510a9a 0xb640bf418b8316 0x12dc29386aa9107)))) (q (q (q (w 0x22c6205869f0a66 0x23ae2d685db07cd 0x1a9a476c1d70d55 0x1f241f54907912a) (w 0x16f248bc34709c6 0x204426e828b0132 0x214c46d82ab03de 0xae413986b30376)) (q (w 0x1fbc0e8877c89bb 0x1acc18788110512 0x248e15c82730376 0xa2449181db0fdd) (w 0x1acc0dd830f1022 0x11a2491c2b904e6 0x1df415c86b30376 0x248c26e86b30376))) (q (q (w 0x137615c853488d3 0x241a491c5650d4d 0x148c34f49078aca 0x1af415c889312b7) (w 0x11a435e892308d2 0x1441a3879088d3 0x235e0df88d69367 0x1ae23e7c0d30f9d)) (q (w 0x31c2de49b58ac6 0x7410e49b78172 0x7f445249b983aa 0x26ee27085fc914b) (w 0x26fe1de81b70125 0x146c35e84cd0d55 0x12c08c49c38a32 0x271e00485bc938b))))) (q (q (q (q (w 0x6ec2b1894b0d79 0x11a623486b90d66 0x3c4e4c4d30f99 0x17f42b983a105de) (w 0x11a435983f70f5e 0x273e4c186b89397 0x6ec07c894f1395 0xf1c4e349cb8d66)) (q (w 0x1acc1fb83f30742 0x11641ce8008938f 0x271c07781230b7a 0x95442b8435084a) (w 0x6ec29c85fd1216 0x10c43d645bd8d66 0x271e28e89c30d3e 0x16f2254c4a90d35))) (q (q (w 0x12a434445bd9396 0x2756266899693a7 0x128435586af03ae 0x1eba252c49b094a) (w 0x129434d49d785de 0x278e4ae89ae894b 0x271a4f2c47f0d5d 0x16f44e789cb136e)) (q (w 0x271e28a828c8b7b 0x36407387b90cd5 0x272e28e869e8f73 0x14d435c81bb1146) (w 0x6b44db812c9147 0x39c3dc866b00aa 0x1ee6234869101b2 0x132c362846311d9)))) (q (q (q (w 0x261c3d685150652 0x1a7c065843111be 0xa6c2d485e70a3a 0x11a434881bd037e) (w 0x228c3dc85350d72 0x1ae22d4c5bd0d46 0x274c2d48535094a 0x129629a86b90b52)) (q (w 0x147433587f70d3d 0x6fc2ca879710ca 0x1ee61de84588b53 0x98430587f7836e) (w 0x1a2425485a90412 0x129416182bf0d72 0x11a434885bd0d46 0x1ae420489ca8413))) (q (q (w 0x19aa104c209081a 0x2bc08980dd129e 0x14e4400864d0332 0x16b42c486b30376) (w 0x1a44104862b13c6 0x270c3d844a588d2 0x1296252869f0862 0x11bc21a81dd0675)) (q (w 0x1f4c26687c708e2 0x129c35786ab08ba 0xb04344869b0946 0x129435c849b0a66) (w 0x1abc4ea86aa8953 0xa0c34d84a3094e 0x14cc16086890952 0x12a625286b90936)))))) (q (q (q (q (q (w 0x193434f81991085 0x162429c88010f8e 0x6f40df820b0b36 0x14cc16086890952) (w 0x129435c82090c56 0x16f6028869a8b53 0x14cc16086890b52 0x129435c82090c56)) (q (w 0x16543cb89e28b53 0x12a434d80510416 0x82431581bd037e 0xa6a254c4690d22) (w 0xd1c4b9460b81c6 0x1aac35786a309c6 0x12ec25a88950d36 0x16a425486890582))) (q (q (w 0x82431584a50d72 0x8262348691037e 0x26bc23f83030e2d 0x1654252c7970ff2) (w 0x1a6c25180510416 0x18ac0de81bf0d5e 0x270434485330586 0x2152254c4690d22)) (q (w 0x13cc47984b583b6 0x1a6c02885970cd6 0x6fc05b845d0422 0x18ac0d186b30376) (w 0x270434485330586 0x11a434882090d4e 0x16f408b42118952 0x38c14d85ad0b12)))) (q (q (q (w 0xb0c31581a30422 0x11a434881bf0a66 0x270434482090d4e 0x12a62de820a8423) (w 0x38c14d85ab0b32 0x270434481bd037e 0x11a434882110936 0x1abc46b869a8b53)) (q (w 0x22c429a47178962 0x16a62d4862b0586 0x12b42ca84a50d5d 0x18ac02880b7125a) (w 0x1a440df89830d36 0x1a2410486a708d2 0x1a8c108849b1382 0x12dc05b44a58b52))) (q (q (w 0x16a425282c30c56 0x1a9c4e086890422 0x81c16542118412 0x16a62b386a6894b) (w 0x16a2421c4e510cd 0x82610886b90412 0x6fc27084f313c9 0x16a616189828423)) (q (w 0x228e10485650d79 0x1202458c4010299 0x1e5c3fc829b12a6 0x165425448d7837e) (w 0x1abc298849b11ae 0x6f40df84011162 0xb0434484690d22 0x1572254c2c30c56))))) (q (q (q (q (w 0x12a449148b189c2 0xcea254c2090d7a 0x241c35e48d7870e 0x18aa254c4a90412) (w 0x1a440df88dd0c16 0x23b625486a308d2 0x17ac299849b0e2d 0x12a435188ed0b56)) (q (w 0x1af43e3895a8e2f 0x16f449648ed8412 0x16ac2cc88ed0936 0x1a2431580e30536) (w 0x6fc38b82c10586 0x12a435184690d22 0x12a6161813a88d3 0x1a9a2dec1bf0c15))) (q (q (w 0x1af44da84691146 0xe841aa42098412 0x149434644698926 0x6fc498460b8412) (w 0x201435741bd837a 0x122a357c4a30d56 0x1034298471789ca 0x228e15d8532900b)) (q (w 0x14ac34648ed897a 0xaf446e49078412 0x15444fd88169247 0x241c3e3869e925b) (w 0xd6c10885569263 0x14e42a8881710c2 0x45c056864d087e 0x16b42f58589137a)))) (q (q (q (w 0x6fc2de80e30b56 0x82434686b30376 0x182c35e89070d3e 0x10fc49642118346) (w 0x37c056866b0c9a 0x6ec2c481170232 0x1a7c104868d0d66 0x1af429c8051120e)) (q (w 0x21d435741bb8c16 0x6fc0dd859b037a 0x6ee02882090d1a 0x1a220dec3d31335) (w 0x84434882bb0376 0xc0431581a30d36 0x1a9c483869f0a66 0x14341ee41bb9262))) (q (q (w 0x6ee25b81ba837f 0x4ea108c5290d55 0x14a4346435b858a 0x6ec355459b8412) (w 0x147c35c41bb8b36 0x82434681bb0b37 0x16f628585568377 0x182e25884e50916)) (q (w 0x842315c4b10e2d 0x8243468825096e 0x6ec35189070d3e 0x846015833a8377) (w 0x1422326c4d50aa5 0x166a335c4d3076e 0x6ee104868d0376 0x8261df83fb11bd))))))) (q (q (q (q (q (q (w 0x236a2cdc4ed10cd 0xefc18d46898572 0x1a3606587a68637 0x5a2348c2b5106d) (w 0xafc3894169836a 0x185621486148d37 0x1c8234fc18d0dbd 0xdd439146a38a72)) (q (w 0x1a9e15c899e86eb 0x1a6a355c19113b1 0x127c488469b84ee 0x1ace1e189588d5f) (w 0x35a35cc4b70fc5 0x15ba06bc0030016 0x27da2b7c1bb0156 0x15442a989330a1a))) (q (q (w 0x1af606882f7087e 0x154c286858107b9 0x34417b87e11266 0x203c31c46df887e) (w 0x10b43f046178c2e 0xe1c2a947138a76 0x11c41c282108aa7 0xd1c06d83e88e2f)) (q (w 0x1c8e3d581128e43 0x28c015846b0679 0x1e9e1a3847c88d7 0x24ea3d5c0e30229) (w 0xd1c1f4476f8ede 0x1f8e069896e8fc3 0x263a407c3c507f1 0xcf41ee4837818e)))) (q (q (q (w 0xedc21b845690c3 0x236e1fd865690eb 0xf7238fc2730e3d 0x64408b49078a22) (w 0x6ec2b8491181be 0x15a60dd85688ae3 0x88a2d0c1bb0b41 0x6ec00042238376)) (q (w 0x191c1ff875a8003 0xff4205863c8377 0x101431d41bb8376 0x24b629681bb0e82) (w 0x24c63a981cf0d99 0x4c004800f0d31 0x15c41b447658eca 0xf1c08083f286d3))) (q (q (w 0x154e1c285529267 0x24ee10f801f0431 0x254e05980ad0cb9 0x233a2d7c1c30b5d) (w 0x13941ab4959856e 0x37c391495b8736 0x8b417d496f8322 0xad44204973844a)) (q (w 0x112c22485ca931f 0x31c15b88c88893 0x267e3f7855e8897 0x124a4d7c2b50f9d) (w 0x39c14f49b58956 0x270e0f58296936f 0x13ba4e5c58b0229 0xab24e7c145077e))))) (q (q (q (q (w 0x62a156c2ab1346 0xa419d418b8b12 0x22a601d88a89347 0x236a4e9c43308ad) (w 0xefc0a348db877e 0x85414749d58862 0x276613982aa842b 0xa2414680c305fd)) (q (w 0x16862d085f693c7 0x1f822fbc03f06ad 0x15b41d749e58baa 0xd9e0288366875f) (w 0x15b606d80e10ae1 0xd7a4f5c2b50f11 0x3a42b449f78656 0x27f602c821681d3))) (q (q (w 0x15b42b8834b07d1 0xe412882028697 0x1c6c188856d830a 0x27e43bc4a098352) (w 0x192a505c7610cca 0x1de2506c6550e36 0x6bc4ed4a0f8ac6 0x1394188855c9423)) (q (w 0x3c00986b69427 0x27e43244a158012 0x27e6318863f0c4e 0x285e37e88730cfd) (w 0x1fb606182b70fd9 0x1ba250cc2b7055d 0x1dfa50dc6f10f7e 0x7fc24a4a1d8ac6)))) (q (q (q (w 0x28861398a18943f 0x27ca511c1b513b5 0x10e43254a258956 0x55418c4a278d0e) (w 0x28a601c820282ab 0x28ae0e281c30555 0x72e0e582eb04fd 0xbae22e84e51369)) (q (w 0x252a4dac1eb0905 0x1dfc38184c50d6a 0x10d44a08a14945b 0x13143738a1b084a) (w 0x285e50b863e942b 0x17f250dc50b08dd 0x12ac2374a2f89e6 0x7ac17587789463))) (q (q (w 0x11745184a3383ce 0x8c626282309463 0x205a2bdc4c50af5 0x13144244817898a) (w 0x221e26288869093 0x1fba3f2c4c50fc9 0x131440847ef898a 0x23ce26288f29023)) (q (w 0x2352468c4c511a1 0x131439248d5898a 0x2626280088e4b 0x4a007c4c5001d) (w 0x13144a54013898a 0x253e262894e9297 0x21c24b0c4c512c1 0x13143824871898a)))))) (q (q (q (q (q (w 0x1d6626287588e0b 0x1a9a3bec4c50ef9 0x13144d346a7898a 0x215e2628856934f) (w 0x1d2a411c4c51045 0x13144cf474b898a 0x131626285ae933f 0x70c35682eb0d61)) (q (w 0x28d607585f88b5f 0x1ada50bca170dcd 0x21cc3254a378012 0x158c39f4a398caa) (w 0x28f63f7855a9477 0x221a51fc0130bf1 0x13c42fe488785ea 0x3c34a4a418ec2))) (q (q (w 0x23ca521c0090026 0x291e4858a458626 0x12cc24b4a498f8a 0x4c0078a369497) (w 0x2400985cc946f 0x29364bc88f28b9b 0x2044527c31313a1 0x1c7e468871e94a3)) (q (w 0x291a529c2750f5d 0xa2c1488a5303a2 0x220c0c2471f8e3e 0x157a040c0f10102) (w 0x1f5e28782750fae 0x220e004800f147d 0x181a51fc8690ab5 0x133423b46078342)))) (q (q (q (w 0x7041464a478972 0x2d43184a55838a 0x1da205ac7810c4e 0x223c15747818ac6) (w 0x21243ed488f8386 0x28623edc30f0fde 0x205c3e04a1983ea 0x994135823094af)) (q (w 0x296e0eb898e94b3 0xc1e18683070461 0x1ec252ec3a10aad 0x3c00a4a5f89aa) (w 0x18ca530c0090026 0x33431b48919122 0x2862531c627017a 0x1fbc4854a1984e6))) (q (q (w 0x173600785cc94cb 0x299e07e81030d31 0x8c2534c3b108ad 0x286a41cc3071072) (w 0x286e4c484b9099a 0x1aea535c23f0461 0x29b60e0868f1026 0x29be3f087c909c5)) (q (w 0x191a234c4690929 0x1fba24ac667015e 0x29c61558217046a 0x29ce33080af0c7d) (w 0x1baa388c71111a9 0x2bc3144a759132 0x1bc0b34a778c96 0x29e60e9885480df))))) (q (q (q (q (w 0x4f2274c4e90925 0x20b209ec231105a 0x15d44d84a7b8472 0x9940f8821e8aeb) (w 0x26c61a3873c843f 0x29f626684b908e1 0x1ed445d88550461 0x87411082491022)) (q (w 0x22ee52882908f6b 0xa4253fc8d708e1 0x1eba540c0c31092 0xa441778a551176) (w 0x75c3f987b49177 0x1f263e487a68f6b 0x235a3f9c9cb0bb9 0xa623984710052))) (q (q (w 0xa4413a81d10461 0x10dc00948d78516 0x1e5c14c49cb884e 0x2a162e183649507) (w 0x160a4b3c96711e5 0x149c3b849e593ca 0x1e0c4688a5b150f 0x1c1c35d82b50a46)) (q (w 0xc9a544c9c10a3a 0x1ed453e805900aa 0x1a6e0eb869b0972 0x2a1a545c9df0eed) (w 0x10d44c44a8d8d36 0x29f4010833b0a16 0x75c25c87b5148e 0x1e0c1e685270ee2)))) (q (q (q (w 0x8628e87670a3a 0x1ddc22e84af0051 0x823dac73d068e 0x9d411840218a46) (w 0x12bc4088855051e 0x1ddc3da8a2f08ba 0x217c3b8834703ae 0x199c24a85270332)) (q (w 0xf3439e85391002 0x1e0c32387670d76 0x12be40888b6892b 0x843e185230929) (w 0x8628e8a89040e 0x15943c182bf1519 0x180224ac51d0042 0x176452386670652))) (q (q (w 0x191c0718a8703ae 0x842b28783092a 0x864e0851d1512 0x125628e87930ddd) (w 0x1bc22ecc5650dcd 0x18aa300c0210a46 0x131427447b588ba 0x149c37444c58462)) (q (w 0x113c50a846110ab 0x217401086010a8a 0xf841e684950f86 0x147437784bd040e) (w 0x10d451b40218042 0x3c451a4495884a 0x1f263e483e48c03 0x82450c8a10645)))))))) (q (q (q (q (q (q (q (w 0xec437a4a2f8a56 0xc3618682b2946b 0x44a22dc3b708b5 0x12ec4514a478322) (w 0x2a262b287609147 0x25ba546c5650c7d 0x27a41f34a8f889a 0x109421a86f493d3)) (q (w 0x2a4e4bc88169523 0xc7a26dc4db0f99 0x2a56178881714b2 0x2a5416e8a590265) (w 0x156a099c4b9099a 0x24a43424a9590ae 0x103422c4a97889a 0x2a6e162840e9533))) (q (q (w 0x1542523c0df148d 0x70453e4a9d902e 0x12c425b876a94fb 0x2a8625b86fe953f) (w 0x1f82551c2d70a2d 0x136c47947f38fe6 0x2a9648583131022 0x9fa3eec7dd0da1)) (q (w 0x8d428043838706 0x99c44b4aa789aa 0x2aa629586e0912f 0x208a532c2f914c9) (w 0x135451e4aab89da 0x28f629c86bb0f9a 0x266a556c4f71045 0x1c5e25b845d0e2e)))) (q (q (q (w 0x1f324cdc1990cc1 0x2a4e26685391526 0x14cc29882bd081d 0x2ab626a8aac955f) (w 0x2ac63e684f70bf9 0x1f32559c52b10a9 0x154c1084ab5955a 0x22dc285846f08e2)) (q (w 0x1eba55bc4b7099a 0x113c50a42f185e2 0x15141f083cd155e 0xca410985ec942b) (w 0x142423b89b5074e 0x2a9c11a823b09c2 0x39c3388a9305f6 0x242c18182cf053e))) (q (q (w 0x128c50a86db03d6 0x14ac34786eb0e5a 0x12dc35c8717156e 0xf345598461099a) (w 0x14ac36042139552 0x13f422b42138426 0x84c29586ee8dd7 0x1c5e25589968427)) (q (w 0x110626c84410a99 0xbea26cc043022d 0x7f4186472d859e 0x265e27988a4861b) (w 0xb7c05284150795 0x26ba052c2791032 0xffc2f4427984e6 0x112e139844a882b))))) (q (q (q (q (w 0x29f22f4c3fb13a9 0xff44e74819838e 0x223e0e2888e935f 0x1a6a09ec8490279) (w 0x25ac46b469b857e 0x15ee52a857a91af 0x2024e7c27314a5 0xad43ed40818016)) (q (w 0x1c7e15f871e8fb7 0x1e9a35ec6bd0dbd 0x7143eb46df893a 0x2061b980808f4f) (w 0x23723ebc4ad10b1 0x1443d549d58586 0x200c08f888e8f57 0x1fba401c29314da))) (q (q (w 0x200c3be88d109b6 0x14d446682ad0622 0x136e13982b904fa 0x200e2e7821307c2) (w 0xa62447c2f51499 0x28563cb82998606 0x26f4529c5831216 0x21a2536c0e30ec2)) (q (w 0x21a62c1890b0f2e 0x12ba53ec0e3137a 0x1aa429c85fd09da 0x1eba257c1eb14fa) (w 0x12bc3af4a93954a 0x29b40f58a7d0a4e 0x29b64fd87ae895f 0x196c0cc88690f41)))) (q (q (q (w 0x12bc400873703d6 0x12be37b853901c6 0x18e23d0c9bb0d5d 0x149c36844af895e) (w 0x1a2c547866f154a 0x200c25786c890d3 0x2582257c2130b9e 0x149c39a49bb8616)) (q (w 0x84c25782c31332 0x2a9429386fe895f 0x1443f980df0ce6 0x149c55047f38d26) (w 0x1fcc404853314fb 0x1eaa3f9c27d0e02 0x1eae3f980e314a6 0x25e4408889f12c1))) (q (q (w 0x2664293876a92f3 0x1902529c6430586 0x149c3168629154a 0x1a0418989ba951f) (w 0x26644ddc5390d5a 0xa7c0738a8f0586 0x149c1a3890b0606 0x1d7a14fca5303d6)) (q (w 0x26da529c64113aa 0x1eac14f49b7860a 0x2004328429f8fe6 0x21a442f86cf0332) (w 0x266436847ab8a72 0x18bc3f9c2c30a4e 0x1b4c36183470f56 0x173c40184af053e)))))) (q (q (q (q (q (w 0x103c29a429f8426 0xe6c24844af8572 0xa7e517829e8f57 0x200e0d0804d0231) (w 0xaca42fc7ef11cd 0x28bc10948698a1e 0x2a3e5278a5691cf 0x20e618388c31071)) (q (w 0x223e29c86bb111d 0x1cf2461ca51116d 0x230c3424a51853e 0x7ac29389b70ee2) (w 0x29444ef8777068e 0x253438385390d76 0x1b5a461c29f11ce 0xa7e14f88c3145e))) (q (q (w 0xa243e6889f14d5 0xa2615b88cd11a2 0xa2209fc13f0301 0x68c313418184e6) (w 0x7ac5374289833e 0x14c426e8a7c9187 0x23361e683e1081e 0x4c00788f30ced)) (q (w 0x13ac27683790012 0x27a422688e78bfa 0x1c4c39d890b0606 0x2bc32749e985ea) (w 0x149c4dd4a518c5a 0x26ee4f4890b01ce 0x1992535c5270c81 0x38c32d86631186)))) (q (q (q (w 0x5344dd8a6b015e 0xf341f088cd081e 0x233625b885c9187 0xf8446189bb879a) (w 0x19e2461c213053e 0x29ae17a8539149a 0x258244fc2ef113d 0x29540c0853914da)) (q (w 0x2664161889f014e 0x84c14f88c30586 0x19444f486c28303 0x18bc36180af01c6) (w 0xa7c1e683e1095e 0x6043f981810426 0x12be54381818426 0x1fce421824f05d5))) (q (q (w 0x1a12461c24b0ab9 0x1cf41a389b713f6 0x20443f9877703d6 0x14e44a688b70e0e) (w 0x168c38849e98d76 0x1aec15b82730896 0x1b5c4f484ae8e23 0x1d920c0c1810426)) (q (w 0x1c4c39d84af9282 0x26dc33f471394e6 0x1d841a389fb03d6 0x227c44c873312c2) (w 0x1b3c29c87130586 0xa7c354877d0dfa 0x1c4e10981810ece 0x26ea39dc7d709b5))))) (q (q (q (q (w 0x122a3ebc9990586 0x26de22e84ad09e2 0x84c38983e10fad 0x18e20c0c1810ece) (w 0x2bc328448d891a 0x7ac46047138c5e 0x16ac2f587a08faf 0x198c33281eb147e)) (q (w 0x1e8629c80af01c6 0x173c3d0852714a5 0x2944389877d1122 0x14e4400844f13aa) (w 0x145c00983ca8f43 0x1f044e48275084a 0x12d427988110462 0x117425689b70916))) (q (q (w 0x2bc321448b8a72 0x39c3eb848b1416 0x12345528a77060a 0xf8452887131122) (w 0x200422783cd0a8a 0x1cec4ea87a10a72 0xa7c1f082130f42 0xb3c18a429f8302)) (q (w 0x123614f8a868917 0x16442d8815502e5 0x5560c685ad0f2e 0xec427588c30a09) (w 0x1efc3e68a911022 0x12340c084cd0d76 0x6065178213053e 0x602109c5391515)))) (q (q (q (w 0x1f5438b41818a3a 0x159c373429f88ba 0x1a4c4438672891b 0x20444898230895b) (w 0x1c5e0098676896b 0x1e860e181c7128d 0x3c0098009064d 0x1f5e18382b28fab)) (q (w 0x1152400c7c70e65 0xf7a443c4310312 0x70c1574027804e 0x1f40c248c1838a) (w 0x109421a872a9187 0x24ec11f81e49227 0x10ec37a41e58432 0x92c118493b8852))) (q (q (w 0x26ee5428586928f 0x27a6214843b14c1 0x10e432e4a0b887e 0x25744144a3f8862) (w 0x2a724aec5830f2e 0x4c1904a51887e 0xce41998379001e 0x4c19283dc94a7)) (q (w 0xde400780090e0a 0x1141a4878e8e0b 0x38607084d88693 0x1faa26cc1a11319) (w 0x38c435478f94ca 0x1fd620487f48fd7 0x195a435c5290ee1 0x1e142a8498d867a))))))) (q (q (q (q (q (q (w 0x21aa3c2c2e105c6 0x1aec54a4a6d8f7e 0x7841474a6f8a72 0x29f64a0893a94ef) (w 0x25ea2bcc1eb0af1 0x23ae071844d11d6 0x160c2ea87e10e79 0x25ee07180ad06c2)) (q (w 0x25ec333843f151d 0x23ae35d88eb0d0a 0x199c4b7c0ad12dd 0x2a5c4948a650d0a) (w 0x1aec4758707147a 0x26c41f548eb8eee 0x1c542d685db12f7 0x21aa4d8c44d01ce))) (q (q (w 0x8c426a85010972 0x1574189830b14b2 0x1aec30a86f509d6 0x1ddc4bb89b10d0a) (w 0x14141da8622950b 0x1f3418c823504c2 0x8c43cb84d50b62 0xc0c189830b1386)) (q (w 0x29b449d84eb0aba 0x1aec0cf8a850dae 0x26c434285390f0a 0x13b43d147858eee) (w 0x199c21f81ab14ae 0x23ac32386bb0f0a 0x14e453e88568357 0x23ae48587858d76)))) (q (q (q (w 0x28f44d8ca6512e6 0x1aec13e81ab0e0e 0x1c1c18787848357 0x6ae2e781aa8f0b) (w 0x106c2a589a108a1 0x6ae2b381aa9343 0xa7e26684ab053d 0x16b22bcc0e70af1)) (q (w 0x62e07388290316 0x1c52414c3ab13ed 0x1c1a413c0e7104e 0x1ddc1a388271362) (w 0x26c634286bb04fa 0xa4c18a87f310d5 0x210c16787851086 0x199c21f8a6c8f0b))) (q (q (w 0x1e144d887bb12de 0x21aa3c2c6850302 0x1a142268785116e 0x293c47547858a72) (w 0x6ae0d585670f0a 0xbc03a857d0445 0x5d41f581370732 0x16442ed826102e6)) (q (w 0x21942d885ad0632 0xc1407381eb0af2 0x1d63cb8714805f 0x2044122802f0425) (w 0x113435d877b05c2 0x1b5c35e8667031e 0x84e342894d0e0e 0xbc26082e70b41))))) (q (q (q (q (w 0x5cc0ba8137048e 0x16b42f585910d5e 0x39c0f588650b56 0xe443b88a8b060a) (w 0x1b5c109891d116e 0x1a140c7844d0ef6 0x1c1c29c86bd0cce 0xf72017c6ef129a)) (q (w 0x32c3e7817592fa 0xf62109c2070f86 0x166c40842458822 0x25f2123c6bb0dde) (w 0xf74109828113fa 0xa0606582070f86 0x1cf4195832f06d1 0x87c1c8849b08c6))) (q (q (w 0x1bd40e4802d00aa 0xf0436287cf0e52 0x4e414085150786 0x164c2f38173026a) (w 0x132c1f385dd0bae 0x199c3bd87270f62 0x1c1c07389770d7a 0xbbc52c8811129a)) (q (w 0x1dc410387c30d76 0x25ea02ac6ef0d36 0x11344d085e10baa 0x296435e8667031e) (w 0x91209ac6bb05de 0x160c52380a70f46 0x4d402a86471062 0x1af4333818f07c2)))) (q (q (q (w 0x2534383830501ce 0xbc123824f09da 0x20442278685089a 0x86202ac6bb0dde) (w 0x84c1228287050a 0x13143cf854b0a22 0x1ddc3f984b30f4a 0x2964123824f00aa)) (q (w 0x113c1f082ef1022 0xbc37782f50d76 0x1aec065871e80ab 0x17d426041358dde) (w 0xd244d281ed0ade 0x126c39e8347122e 0x9d410a41ed8e4e 0x141c1328a5911ae))) (q (q (w 0x114405383a703da 0x20c42c185e1148e 0x113435d81350c8e 0x39c35e8667031e) (w 0xe444a68707060a 0x1f0420d891d09d6 0x14e445b87710dde 0x1a1401780551516)) (q (w 0xbe29c85670356 0x6ac2b3888f0ddd 0xf0428b402f805e 0x1560e281c706f2) (w 0x3c3d783251545 0x14e402a80130012 0x117c4a081359216 0x53437984b70c2a)))))) (q (q (q (q (q (w 0x63e4bb840b0602 0xbec00280bf02e9 0x1ec428b82d104f6 0x4d421483c114be) (w 0xb1c44c899908be 0x1c8a09ac9770a72 0x19dc05680df089a 0x2400785b3033e)) (q (w 0x215c21489e90026 0x4d453289731216 0x14e44bb8055031e 0x25cc245890a826b) (w 0x23b40f6c2f10357 0x62c2ff4135826a 0x16cc18187ef11ce 0x242c0098009001e))) (q (q (w 0x135421f842913d2 0x15409a87cd0aa2 0x25040c789770a72 0x250451b4135805e) (w 0x14e44b988570852 0x29d20c5c68f12ee 0xb1c37086db0f2a 0x62c3e642138d82)) (q (w 0x1fbc18784d514a2 0x1aaa0c5c68f0a72 0xe9c25f4097812e 0x106c2148451146e) (w 0x40a981ab0aa2 0x134307826f012e 0x24443708017008a 0x12f42c185e1148e)))) (q (q (q (w 0x62c36d821300ea 0x11340cb80df1216 0x4d436e86710c62 0x14e40c08977031e) (w 0x8a418a4001805e 0xdcc4734017844a 0x297c485885700aa 0x27ec4bb816f0a72)) (q (w 0xc2c188827a808b 0xde419285171216 0x14e4004800f064e 0x11421489410026) (w 0x215a000c00112ee 0x1c8a04bc5390626 0x26cc37b4135815a 0x26ec08c418b8ce6))) (q (q (w 0x6ae1c18118831f 0x294a109c2e3015a 0x8564c48a1b0a76 0x87e1a381eb105d) (w 0x14b431787c30275 0x250421485b2848b 0x91e4bb8629008a 0x8041ea800314ed)) (q (w 0x9ee1278811096a 0x39c3ca883f0c85 0x113431c827d048a 0x1df2122c4a9048e) (w 0x18b412286330e76 0x91629683e10952 0x13842bb829910cd 0x38c1f589a50bba))))) (q (q (q (q (w 0x91e368849d068e 0x1a2c2268a4d0cdd 0x242c12587dc8503 0x118425b88b71022) (w 0x87c3458281048e 0x91407182f50a72 0x5cc09b8222848f 0x26f42c8856f02aa)) (q (w 0x1e642c185ad0086 0x11341828075127e 0x1ce432d81eb14d6 0x68c12386c90d3a) (w 0x91404d80e30d7a 0x20fc36940438526 0x1444ae811680eb 0x1d607181a300ea))) (q (q (w 0x14c414183d308ed 0x1efc26684b7116e 0x18ac35841378a72 0x20fc39b4155838e) (w 0x4dc4cc407580ea 0x9140218074826f 0x1a4c526818a8087 0xf8423c84db0d86)) (q (w 0x1d617a85390a5a 0x144c1a1827b092d 0x53442184ad0f22 0x1bdc02884b10c56) (w 0x5543be86c30e02 0xbd409b804300ea 0xc5c3cc4043848a 0x10c0004075822e)))) (q (q (q (w 0x25543574043805e 0x10c4e08000826f 0x14341eb4001805e 0x10e21484ae805f) (w 0x1b9c0aac5290ebd 0x10c3df41738002 0x44bb81730087 0x1dc429486ee82e7)) (q (w 0x144488418b91f2 0x62a122c73d0447 0x5ce0b984310f7e 0x1d9a0c5c1eb09c5) (w 0x91e000875f0a36 0x412389770085 0x32c20484c28087 0x130c47b8054848f))) (q (q (w 0x1eb428683870862 0x32c20487bd130e 0x3040ba427b8862 0xf041f68149000a) (w 0x1a5c52489410b66 0xb2c316889f12ee 0xa4c21886bd04f6 0x12d20bac04302e6)) (q (w 0x18b431982819556 0x5d421887c504f6 0x22ea0bac04302e6 0x1c141e083dd0b02) (w 0x1a5c4bb84311282 0xa6628d876e84f7 0x29244a08149082e 0xb464bb84310d7a)))))))))) (q (q (w 0x304168851b0d59 0x444165889f04f6 0x9ee165827a85a3 0x1f144a080550501) (w 0xa064bb85390862 0x5cc021817505a2 0x91e35d824682eb 0x3041e0814907d9)) (q (w 0xa044a0827b0dea 0x8b435e8977111e 0x10c43e286bb096a 0x5cc0218175048e) (w 0x2e7 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,139102515896407),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(11,105015575683230),(16,92914571714612),(17,125355601207437),(19,8117540287062857785477),(20,8560320698774942154901),(23,1130524467246309572),(33,1139547060200710231),(34,139102986608799),(42,1126017018657079459),(49,2150158270771006118234128973406212),(55,56825896815999337094086789),(56,4462669916623847844076646281920645),(58,257508152414182966754057306120),(64,7637672709877778292871),(66,113260906021007),(72,7674633752568625479820),(75,1139531664822911135),(77,1491011),(81,972894631594926228),(82,619038331847659695132846284983),(90,810733705034899477),(91,8412530502476195242009),(107,8154415732221512163463),(112,10330568516987066195975),(116,119989097627488584571437060),(122,118211795476633),(130,1121517267924459668),(151,68010010282024888819695752),(153,9335083939422497161373),(154,28412966733120985450618902),(155,11474370266437979136041),(157,136903493353625),(158,6678505075586893078685),(159,8080529676185585819798),(160,118761685926023),(162,136903627808903),(163,990910679573217413),(165,136903627448473),(166,16711999704),(170,125359358738485),(173,837758051981418645),(175,138003206561927),(180,8301958157414907936913),(185,9335169519363242131543),(188,9224385467731710042267),(192,16979255381),(197,108202661339699891323461673),(199,257515709381291294091886362632),(201,3579051193653321211912),(213,18135842811238431282331656),(221,977398225181523992),(222,75264340174670879870623957),(223,1130524467044843668),(229,11363433064927097757716),(239,810742502202318980),(240,1026915284316102788),(241,1026919682362613892),(242,586853704731351957705168593062),(246,1139514621788848286),(252,1139528917520195737),(256,819750800968704134),(257,1035923583082487942),(258,4706088538198292787914485678538886),(260,1139534415213011092),(262,257510268735388608101024530440),(264,116561924366501),(265,1955517018993930215432),(266,9335083946572275892393),(271,3800421132487614603286),(273,10330568534579856269337),(280,102266259734690),(283,990910679572709523),(284,130857454665901),(290,84633957498564388959019033),(294,12752134319),(300,71937838568131166416920721),(302,1044962122311065775),(303,981902380337037398),(316,959367338091946117),(320,1139534415078547637),(324,85772108308513),(332,1026940575633997945),(335,9335092958717722132648),(342,69520245219352135872135336),(364,981889732597473426),(365,1040450275608510671),(366,139103590383803),(373,15504023718),(378,16980025517),(382,138551150149788),(384,136904768659609),(387,860288145685758111),(390,8523220018653901873302),(397,136903627808918),(399,1062977069301235887),(400,887298196832829572),(401,896305396087570564),(402,950348591616016516),(403,124804368744580),(408,11953940565911115702276),(413,116561924366468),(414,125358017388676),(415,125358554259588),(416,1026937276964839556),(421,1012738319093439244299231444996),(426,117661570228358),(427,126457663250566),(428,126458200121478),(429,136903493230745),(430,1071986467646464175),(432,1261023840260243476),(435,99135754491495030840434713),(438,923326993851793540),(440,932334193106534532),(442,1135034664748851407),(443,986377388634980484),(444,119860593524899),(457,1612345848116158543),(459,127008761110697),(471,262472305868950137102397882384),(477,7563957791726800871560),(485,981902380739747986),(487,1117020816129425449),(498,1540287703718486089),(502,120960977617050),(522,118211795673241),(527,16711876713),(544,1139548160047816861),(548,119687567288493311217205314),(549,1031424932129742981),(557,1013430876934611104),(559,15436906723),(562,123709823844557),(564,8560329705974331129990),(565,70427898945374174525563028),(578,136903694655641),(582,123157382897716),(583,1044961022799618212),(586,9335065932723052249140),(594,1116994424628510761),(596,136903493329049),(602,9335043392732535292066),(607,127557309161648),(608,201218077605934),(609,9335065929974742794388),(611,7969952822025031950483),(612,959366236432547868),(620,1261048029516054545),(622,136903694672053),(623,1135037413527748780),(625,13208332683068834390054),(628,1044962122311000230),(631,8486475169637500305542),(639,1071984270032773325),(663,16980418748),(673,1017933926403367090),(675,138004615635100),(679,86871619936289),(681,139101979844796),(692,1787965337157812228),(693,99135643779503741924089881),(694,69520245147285744533102742),(696,1842008532686258180),(697,120411020517511),(698,31435871731111196889497625),(699,3547447),(701,6789226077373397647508),(703,3481873),(708,3514649),(709,3547417),(710,3416349),(711,120411020517526),(715,2029313002488157380616),(716,3481897),(718,3547433),(719,1013428677374107801),(721,828761849185280148),(723,62870636653085369849487502),(724,136903627546777),(727,10939580516),(729,981897982155882520),(732,3547457),(733,3252549),(734,1949923),(737,3481929),(738,2941257),(740,80273342496875),(741,14610298737421724516418),(742,981897982156013608),(743,2072807),(744,16711491737),(745,136904701681880),(746,3383639),(748,123157382930484),(749,3514711),(751,1026900988382969956),(753,80273342496840),(756,1139534415213011077),(757,3481959),(761,954843394345042004),(763,126457663250599),(764,1134987379439861884),(765,963850593599782998),(766,2072814),(767,819735405523927094),(768,9297875169613139968124),(769,31133566412661804285370376),(771,702640708921819161),(773,2040039),(774,657604719426961424),(777,1121523865665077401),(778,139102919524565),(779,83572547723273),(794,10920940888539705516040),(795,684627416702812184),(802,1139534415481462938),(806,139102986404013),(811,9335065929974743187652),(812,8302007727800557535380),(821,1139538264174731440),(827,711649014467035166),(836,1121500773102297223),(838,815235655193903188),(840,824258248953725061),(842,1035908187637710950),(843,139104060448981),(844,1008886589873487968),(847,3209981195945246973981),(849,1130504673687732372),(851,9335174018562809831586),(855,13208364209366676987945),(857,1026939476591943827),(859,810728206269186100),(860,9335174023513095176360),(862,139102516584605),(866,7859141737249454194841),(867,68915560935102388437680265),(879,13208364209366677250121),(885,1067481219892740256),(890,1117012568181407864),(898,68916889267328125742186644),(901,136903493345433),(902,7268841412844082880644),(904,74961850249151015686406264),(905,6198808653876867432469),(906,170430141227039),(907,65894058146376852752597022),(908,238048428613654),(909,824256599485046934),(910,76170776073269245562290324),(912,12618036865012607426579),(914,6789226075725002719382),(916,1116972980930379896),(917,981901280825409620),(918,860291444757594268),(933,6678518580888015708305),(940,64382089111547529435299997),(946,1008926177124515936),(960,138553498476640),(963,828761848849604741),(964,855785096552554646),(965,6936804533563372576901),(966,6383316631413488566420),(967,1139523417948831901),(969,16711614633),(971,3383607),(972,18740379517029239962648584),(973,154485544902678),(974,2287643980713353723924),(976,15571148963),(977,1949907),(979,104465752809644),(980,154487222747158),(981,8781695141208057848015),(982,9335115471769868869780),(983,139100704653470),(984,16980476124),(985,56826191963905616159858828),(986,16711999717),(987,1062970470419103796),(988,123709554950289),(989,977347095474798616),(990,8302025742199402438809),(991,16980418780),(992,16980345020),(994,139102986346669),(995,136904768757973),(996,4058752127208505663561),(997,828762948696793238),(998,16980476092),(1000,689132662241525788),(1001,139103590645948),(1002,124809201172684),(1003,55314924062969931588952214),(1004,959370087072440467),(1005,57732960210173972947640468),(1007,1013430876867567764),(1008,1540287703248609302),(1009,7859209291242790887558),(1010,105015844151461),(1011,3416373),(1012,139102986543292),(1013,819741999438700567),(1014,1139511323186667673),(1015,105015642783906),(1016,136904768397481),(1018,1139534415078359193),(1019,123709554892945),(1020,3383655),(1021,1728702),(1022,1139534415280079053),(1023,1013430327178428571),(1024,1121523864859050056),(1025,1261048029516038161),(1026,136904768757913),(1027,9187433413538822389784),(1028,1121498015665127448),(1029,138552692973652),(1030,954848893111279751),(1031,120410953269398),(1032,1139514621721690274),(1033,1121496924677243028),(1034,62871706505693199774892168),(1035,1139514621251829917),(1036,139103590228131),(1037,9187437916045448609949),(1038,75262642718388286111776792),(1039,1139534965237235890),(1040,138548666441752),(1041,1139541559890772130),(1042,136904768676053),(1043,423386198426705951),(1044,99135754586083817758990406),(1045,136904768757975),(1046,138000387637410),(1049,3514697),(1050,1950076232515354632),(1051,65288783476248604302254213),(1052,453138044166158352911577563281),(1053,1017933926738911410),(1054,1026919676791791668),(1055,16711999585),(1056,846777897297813668),(1058,8449437548707872874653),(1059,99135754459968184181399577),(1060,851279847053607069),(1061,990912328638914717),(1062,1134986279256465449),(1063,1949915),(1064,1121499673590669476),(1065,1121500773102297238),(1066,125356405858356),(1067,9335178522162974015650),(1068,136904768413877),(1069,1337586683192983560),(1070,9187523506980572004504),(1071,12282331298),(1072,68916889244808478203216004),(1073,1261089811427696662),(1074,1396163716931960863),(1075,16980492478),(1076,1130507972356915350),(1078,138549740183592),(1079,8560320698775009263749),(1080,68916815471344631917691028),(1081,100617461948569),(1082,123708816752797),(1083,711616574712389655),(1084,7674624745369370738828),(1085,16912228424),(1086,1139530566855131222),(1087,1121523865060974745),(1088,972895731307806868),(1089,1135026966690889852),(1090,53199193175658590463164552),(1091,1139534415280119841),(1092,76169374120719644240347284),(1093,113260906135695),(1094,89464347903039054343880729),(1096,6715317487940734992405),(1097,136904298897592),(1098,136904298913976),(1099,7674633752569565028488),(1100,16711999672),(1101,963857191877664901),(1102,120411020517574),(1103,9335079424828760301736),(1104,60150848751903525773131908),(1105,136904567087273),(1106,8781695141208258961583),(1107,995397782700515474),(1108,7969822193993922060423),(1109,65288783476258500376731781),(1110,123709555335328),(1111,569509848836932697064733999257),(1112,1556591),(1113,8523251547150365376687),(1114,123709488275606),(1115,139105000005820),(1116,968391031027835033),(1118,1022418282630906004),(1119,8523224525002509566087),(1120,101167352012950),(1121,7637807818416556523665),(1122,619027450408347908060094939270),(1123,1135011021691650204),(1124,8449437547608159715461),(1125,1076461478293684399),(1126,9187509996181689893016),(1127,828762948898250902),(1128,9334903782793958301858),(1129,1017928977191755954),(1130,6789226077374270161046),(1132,6494006103054195196039),(1133,1139534415213011140),(1134,136904298659993),(1135,9335065929974743187604),(1136,1071984270167023814),(1137,7969952822021810364549),(1138,1135007172124975158),(1140,1135033560404377661),(1142,16711606441),(1143,16913301625),(1144,1130533264211607716),(1145,95669055668383),(1146,1135032458745126981),(1147,123709823844559),(1148,15302295673),(1149,131407076188294),(1150,1139540462392541341),(1151,3732416506929978754610264835981447),(1152,846777897163571333),(1153,4624934140076169162931527503552660),(1154,27808430103891370167140360),(1155,1022438075987951764),(1156,136903627808952),(1157,2072766),(1158,64079746868077093224218708),(1159,10330320812410021150725),(1160,1261055726500126728),(1161,9335065932723455115348),(1162,13208337187766832390185),(1163,31133566520765789206003734),(1164,8117540287063797440669),(1165,16711983320),(1167,8117540287063797440645),(1168,10330505466592283009046),(1169,136904298651801),(1170,9150553421901131186296),(1171,16778715295),(1172,16980041887),(1173,136904567431383),(1174,1121515609998917656),(1175,127558852673712),(1176,8412679160296561352741),(1177,118761685704851),(1178,1135012121739755550),(1179,99135754491495030974652441),(1180,108312969494662),(1181,9335169515514951745656),(1182,16779108542),(1183,1396146123605008409),(1184,2072783),(1185,16980082861),(1186,89464348038150891455676424),(1187,860289795288826018),(1188,66796287786463161051414536),(1189,139100503318690),(1190,1139547057448984696),(1191,139100368945311),(1192,2072751),(1193,954848886466486293),(1194,2941239),(1195,8412688192243149996164),(1196,824258249356419222),(1197,131405666902150),(1198,1265650589350944793),(1199,138553766740065),(1200,9335178503470605254818),(1201,65289927304997658451706002),(1202,7895918079571503816727),(1203,11544051871),(1204,137452846637246),(1205,103366442524835),(1206,4624854909797813294788254985568404),(1208,1134987379439861857),(1210,1396198901773951014),(1211,16980287693),(1212,626473226154672392882445631647),(1214,130307430326404),(1215,131407277514886),(1216,981886983952621719),(1217,136903627571353),(1218,137451705589927),(1220,139105000005852),(1221,137454591467654),(1222,626466576952128180762808254596),(1223,846777347407683748),(1224,123156577591336),(1225,62870636653085369849487496),(1226,1044961022799421613),(1227,1044962122512392367),(1228,16711983288),(1229,1008892084880678937),(1230,52896666541324006669254792),(1231,1126030761008660642),(1233,116561924366485),(1235,828762948696899746),(1236,1035925232349929606),(1237,1139540463198052540),(1238,8449437547608159789189),(1239,1121522765482598606),(1241,31133418915280303409061913),(1242,108202919607636518030991401),(1243,136904701681871),(1244,70124486754712069675851909),(1247,8301827550826086908040),(1249,1396172513494884393),(1250,10330361346455935025169),(1251,950360688592978068),(1252,16980222140),(1253,1013431426018943123),(1254,1013430876934234269),(1255,139100369084574),(1256,1556655),(1257,1013427028106674333),(1258,136904298635417),(1259,1139514621788856478),(1260,855785096552554662),(1261,123709823385745),(1262,9187325324955051303060),(1263,2048231),(1264,139104127328388),(1265,623978001639660807331530440857),(1266,1265568125979009046),(1267,1695934),(1269,855784546662424726),(1270,127558852821190),(1271,68010047279112320812572822),(1272,1040455772629680294),(1273,127558852845766),(1274,136904567095465),(1276,5608368697541545656344),(1279,1139538264443338916),(1280,71335183677961894706487477),(1281,70126147164364328817426564),(1282,123709823844433),(1283,1067481219892740312),(1284,569520426900938313425690534038),(1285,1139532216055480348),(1286,53803323994527478711566364),(1287,138553901129830),(1288,123709823377553),(1289,15503646879),(1290,227061969379350),(1291,8264573720276410548248),(1292,6752323575429251383431),(1294,16912425067),(1295,8560329705973257527431),(1296,824258248752439446),(1297,123709823361169),(1298,15504023750),(1299,8302030215556687446044),(1300,1035923583082487951),(1301,104465954168995),(1302,99514124689462),(1303,11342110805),(1304,129757876101316),(1305,9298190405637694103591),(1306,9150598490336890814584),(1307,981897982156111924),(1308,6678424000340991131676),(1309,16912425032),(1311,1139534415614607388),(1312,1139533864919416928),(1313,1035947774888738918),(1314,105014904504479),(1316,1139531664151822495),(1317,127006881947814),(1319,1433759),(1321,1031444175731146949),(1322,101167217795220),(1324,102266461036706),(1325,1031427681043259561),(1326,16778911943),(1327,16980345005),(1328,981897982155915292),(1329,6678405983748827086872),(1330,1139514621855809693),(1331,8264965591174996852832),(1332,123709823770784),(1335,1139547059931955320),(1336,3833831032339546779526326211854472),(1337,8264843990133075779605),(1340,9335097462319832473769),(1341,9261337509270817980578),(1343,70126147164364328347664516),(1344,55617266207344130883035289),(1345,227053312335894),(1347,136354743648341),(1348,126458870603878),(1350,123155503882264),(1353,9335083927878497640610),(1356,1121520016233332889),(1357,75263897389754469116747945),(1359,136904834859108),(1366,1139541013490491554),(1367,9187523506980572004535),(1368,16980451516),(1370,1139538811447337122),(1371,1139547610292060348)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2752704,get4 s2752704 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2752704 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10c0b984310f7d 0x10a421d876482e7 0x8c2123c21502eb 0x14f453c8a59063e) (w 0x9ee25c84cd0a16 0x18543d684d30e09 0x14e44bb80548597 0x14060886080ab)) (q (w 0xb461e083ed0292 0x1af44bb8a490532 0x10c43e284b5045a 0x263202ac8f900aa) (w 0x15214cc431028e 0x1bac0f240559282 0xb4c17d82c902ba 0x79435e82d083cb))) (q (q (w 0x293c411855d049e 0xb4c204826509da 0xf041f6861514de 0x1a5c3e08a5f0dea) (w 0x15435d843112ee 0x1564a081730086 0x20644c4827b0429 0x5cc021843100aa)) (q (w 0x1560f585748087 0x5ce0f583470ae9 0x1b9a0f2c3031161 0x1144eb82158a52) (w 0xa4c3af85390aa2 0x10c254821484f7 0x7ac3b042c98002 0x9ee000827a85a3)))) (q (q (q (w 0x1143f881ed0aa1 0x10c25e82930a72 0x1aa43538214808b 0x1d7c021827b0dfa) (w 0x257408941ed8002 0x44e0718199015a 0x14403a81eb1481 0x4164863f01c6)) (q (w 0x18fc08986e6842b 0x1fc413dc0010592 0x66410a86cf097a 0x5d402182c90c7e) (w 0x5d6000843f0cc2 0x73e0cc81cf0425 0x117c14585490a2d 0x9cc25883d507a2))) (q (q (w 0x1b9c42c84dd0572 0x1b3c31f8051039e 0x5d437e88ed0e16 0x10fc330875f0086) (w 0x439981ed0002 0x1ae42858a0082eb 0x13344c489990fa6 0x72410941ed896e)) (q (w 0xf4c0cc805108ee 0x1b9c18085310c7e 0x198436784b7099a 0x532109c1ed087e) (w 0x1d40f58761037a 0x1bf40cc805101c6 0x84c25488590c7e 0x1b3c0f6843f0cc2))))) (q (q (q (q (w 0x5d425b84cd0e66 0x1b9a109c0010086 0x44e33081130fe2 0xd6c37e81330c7e) (w 0x12dc10988ed048e 0x5d400086a90086 0x11421f866082eb 0x226416086fd04f6)) (q (w 0x129c3b086cf11da 0x5d40218001093a 0x13340de81ec808b 0x1b3c2518761029a) (w 0x84e205887e837b 0x6f43548133048d 0x1bf4109863f0226 0x1143af81bd1146))) (q (q (w 0x5d424d80430002 0xa62000c0010e66 0x143432b40458a1a 0x34c4d5855112fa) (w 0x98434f4113850a 0x49c4a082ca8267 0x10c414982c70fea 0x1a5a0bac4071126)) (q (w 0x14a440441bd955a 0x10c000889302ea 0x10c447b82ca82eb 0x6f210ac4070427) (w 0x101c29885290d1e 0x224c0ba8111058e 0x44a0bac0430002 0x5d4089c2130862)))) (q (q (q (w 0x10c00084071126 0x187c099866282eb 0x6dc0d986ff0d02 0x84e3fa870b035a) (w 0x161c2e18a05126d 0x14410a80a70232 0x1ba41098641110e 0x10c42988a9f068e)) (q (w 0x224c0898735080e 0x40ba86d1080e 0x101c29884bd0086 0x1f1a089c0430002) (w 0x40898175896e 0xde419241138086 0x101c20f81128427 0x25e2000c0430002))) (q (q (w 0x14a433d86e3100e 0x1a8402a821f01ce 0x1d3429c86cb094e 0x60400087450ace) (w 0x13843e44043868e 0x1d0c33d844d0bfa 0x1be449484a70302 0x1cbc3a287470086)) (q (w 0x40c087430d96 0x44429488068087 0x10c44c814d081e 0x1d0c2b3874d07c2) (w 0x10e0c080010e8a 0x1e4c02aca9b0a61 0x159c3a683e1097a 0x10c0c080010e86)))))) (q (q (q (q (q (w 0x242c27688568087 0x250448981138bfa 0x91e35082158a72 0x10c13dc1810002) (w 0x5ce25181728087 0xc0c4da89551385 0x128c2fe890b09c2 0xb0c14f8747068e)) (q (w 0x2abc37c8531081e 0xf8425b8ab71332 0x159c3a6872f0086 0x60400087430d96) (w 0x12ec02a8998853f 0x1d0c14f85670e9a 0x10c000818107c2 0x29144f3400184f6))) (q (q (w 0x72402786348087 0x99e133823080ab 0x154213dc07d0305 0x25ac347402f805e) (w 0xb26023890e853f 0xcc2072c0e501d1 0x661b2835f0032 0x1fea074c347108d)) (q (w 0xf044254097812e 0x7fc08182b28597 0x7dc15a89d885cf 0x98c442821685e3) (w 0x1c03281d51502 0x6c615f805b0362 0x1dd42b185cf0efd 0xbee2b3876284c7)))) (q (q (q (w 0xc2e37682b91131 0xc2c29487b50ed9 0x98c3bd430b8e06 0x1dea131c7750616) (w 0x17f450e430b8ace 0xfc40a083570742 0x14743a4431788f2 0xc5c195c3bf063f)) (q (w 0xc5c1fd831e862f 0x98e3ab826305f6 0x1dfa17dc0d31191 0x26643b643178aca) (w 0x234455a431f8a52 0x1bb418b832f90b2 0x1dec44a8763063e 0x1d5c38186b504c6))) (q (q (w 0xc7e294876c84c7 0x209425b82b90dda 0xae4376852b0e92 0x98c38187570616) (w 0x158c51682cc8693 0x242e4435b8a5a 0x12dc18f4369801e 0x23ec1f8431f9056)) (q (w 0xae418f86ec8707 0x1c0c103835b0ef6 0x215c21a8368863f 0x14e435a89330b1e) (w 0x147c376435b9216 0xaec15a83698ef6 0xc7e381831f0daa 0x242c1d0830f06b5))))) (q (q (q (q (w 0xfc21adc3f70bfa 0x1d8a1ccc3bf07f6 0x1d5c1318349063e 0xaf415b836884c7) (w 0x260c185431f8e06 0x100c1ad430b863e 0x1c0c07d830b0ec6 0x1dec19583f28617)) (q (w 0xcae07d88950806 0xc2c19583170ec5 0x1d5c3818263063e 0xc2e27388e084c7) (w 0x27c169815d0291 0x14c20a4c55102ee 0x14ec212854d09fa 0x14ec212817882bb))) (q (q (w 0x1064352809682ef 0x429d81770c8a 0x5242c74097884a 0x191421284550a76) (w 0x5240ae875a8293 0x14740c0842508a6 0x5de000874082bb 0x237c20c82d302b5)) (q (w 0x5dc212853b0782 0x115429d81490aa2 0x25e0ae8097084a 0x5260e281c70a2d) (w 0x56e0d081910c11 0x57637181810dc9 0x14120bbc48708bd 0x60439541798742)))) (q (q (q (w 0x3c1ab431784be 0xc085431f8736 0xb2e21582ca8657 0x12421a4c3ef06b1) (w 0xbaa1acc4f1069a 0xf5a01fca25007e 0xb621adca53085e 0xb6622a87ff0866)) (q (w 0xfc21b4c0d10fbd 0xc941f843d18a2a 0x25fc1f843d58646 0x24b21f3c4010a62) (w 0xaf429a81110002 0x248c3a185650e9e 0x91c290874e87d7 0x279408b42478e8a))) (q (q (w 0x105e04c810c87df 0x103c26e85290dc5 0x91e3a283eb048e 0x106605689e506c1) (w 0xde220fc0010dc9 0x89c4f14463884e 0x121e11781c1038a 0x14c429484b70d59)) (q (w 0x260c16186b7080a 0x122e008800d000e 0xa3424381810d19 0x70400681c50586) (w 0x1ada243c48b0d4a 0x1c00684870a52 0xcea243c6bb0022 0x11c41c380070602))))))) (q (q (q (q (q (q (w 0x71c0e084b708e6 0x121e35d84870d5a 0xefc0a4448b8c5a 0x118e21b84628293) (w 0x71c0e1800d08d1 0x125e2b186be88d3 0x14e40a444ad8002 0x12be2b386a88293)) (q (w 0x1ac427285fd092d 0x12b6256848a8963 0x1afa1a2c34506bd 0x12d62b1835f8292) (w 0x2972257c403095d 0xfdc1f983570a1a 0x12c423c84af001a 0x7042668474895f))) (q (q (w 0x3ec25744c5838e 0x4400680070bf6 0x158c48586be895f 0x135621a84548997) (w 0x1afc3548403035a 0x8ac18a85630ace 0x1c00885fb045e 0x122c25684af001a)) (q (w 0x8ae24584cb0c5a 0x100c04b894106f1 0x158c2b386bf0d52 0x122c25685fb0456) (w 0x18b400680070022 0x13ac1ab83f88457 0xde62ad855d0a1a 0x123a201c39b06ad)))) (q (q (q (w 0xf7a245c1c70382 0x34417f448f8866 0x714113829f051a 0x716347822f0382) (w 0x2712113c42308a9 0x10cc1b4422f8342 0xda60838838853f 0xf5a256c40107e1)) (q (w 0x102424744af87f6 0x2060d68080891f 0x85e15a81f5042d 0xa2a265c0f71431) (w 0x216c10744db8196 0xc2e1a6830a89fb 0xa6a235c46b07b5 0xac013451183d6))) (q (q (w 0x12dc267846e804f 0x108c217831e8a37 0xfda18fc45508b2 0x1444a2453b8742) (w 0x10f421580088a7b 0x116e217845a8a93 0x152e04c809f02cd 0x131a209c41302a1)) (q (w 0xdf419844c78786 0xdf625b85368663 0x20922b7c42b07b1 0x3142474575896e) (w 0x4ec46e8742818b 0x225209dc3cd089e 0x12241fb448f8576 0x12262ad8557054a))))) (q (q (q (q (w 0x25fc2bcc2a50ab9 0x14340af83f3095a 0x122644a84010912 0xfcc15283e70ab9) (w 0x2254200850d02be 0x14405a890487cf 0x1b8441e841b086e 0xedc25b86e308a6)) (q (w 0x64418d858f146e 0x155c33882a50a76 0x20241f389270ab6 0x10041498895057a) (w 0xf9e415848f0d82 0x1112247c5630de1 0x19622bec36b06e6 0x12dc40245818666))) (q (q (w 0xdbc21b80708b23 0x21e12b808680e3 0xe7412bc7a307e1 0x1e5c4ba45938736) (w 0x166e1a1859507ee 0x2ac22d0c5bd0931 0x3d40fc80170e5a 0x1bc44848825057a)) (q (w 0x16b625e82c683f3 0x7e60fc8909104a 0xa9428b817707e9 0x209429c81f90542) (w 0xefc1fe86f11212 0x107c378890b0aea 0x1440c941778de2 0x11dc404832903f3)))) (q (q (q (w 0x1b8c37084b71332 0xa8636d88a30d82 0x14c42998405058d 0x81220fc207096e) (w 0x64c19d80410006 0x18c422e8329070a 0x52c4fa8a7908ee 0x8d420f86c10976)) (q (w 0xa4c0a986e30e5a 0x5743e687b70542 0x1bc448586f102ee 0x28dc27a85fc8297) (w 0x194c2208817085a 0x1a3c3db87cd0296 0x1bc20a5c6f10a72 0x9541184193899a))) (q (q (w 0x242c2fe82cf040b 0x1a3c3e6814b0476 0xb1a0a5c1930de2 0x14d441583e70976) (w 0x52c37384010b22 0x52e378817702ba 0x5dc0a588550dc5 0x12042e2856a8297)) (q (w 0x25fc256415d8946 0x5de200850d02be 0x142428382410409 0x41c45a4193859e) (w 0x294c2678a30840b 0x22742b983568477 0x21e1d180868543 0xe8e512803f06a9)))))) (q (q (q (q (q (w 0xf9e37185230295 0x107e1fe83bf07e1 0xda2185c4ab0615 0x3244714369834e) (w 0x12ee13086028883 0x51418d80990645 0x14e4089456b883e 0x51c2b581048227)) (q (w 0x1bba082c3bf07fa 0x256c2294147891a 0x1d3c10a8742891b 0x85635085630ace) (w 0x9601283890675 0xe2636c82c50c91 0x171607b80ed0be5 0x8d61678235128d))) (q (q (w 0x172631e80ad0cbd 0xe3a2ebc96906a9 0x150a033c33500ce 0x1fbc05243c98792) (w 0x9cc22e82b3059e 0xf0c28682290022 0xa2a2a1c0a1078e 0xa8e13982cf0546)) (q (w 0x1e241418a7f08e5 0x1434002845d014a 0x29605083c70786 0x27405282a30a85) (w 0x2944168516814b 0x8b4008845d04e6 0x30401440a58452 0x76c2388241051e)))) (q (q (q (w 0x9cc22e81fd0462 0x145a0fec0a50022 0x26404e82b30aaa 0x11740fe849304e6) (w 0x11c4120828e813b 0x265c11841fd83b6 0x44052809d03fa 0x234a04ec27308ba)) (q (w 0xdcc14782310796 0x11c41aa802909a2 0x7fc191800303ba 0x124c24888a50386) (w 0x139404e827308ba 0x76c01481fc814b 0xc82014c27308ba 0x7740fec47310de))) (q (q (w 0x124c24881ff0646 0x294234809d08ba 0xc8c4f640a589ca 0x117404e81fd03ba) (w 0x7f623c84610b5e 0x8c2151c353143d 0xcdc004883b04ba 0xa419181dd08e6)) (q (w 0xa8c0fe809d04e6 0x2944f9834d08ba 0x7042458a028053 0xa8c0fe8029000e) (w 0x207a014c45d014a 0x644325409d878a 0x7f607b88be814b 0x1c92014c4ab0051))))) (q (q (q (q (w 0x18f212ec2730b46 0x11ba151c63b0302 0x6043ad433794a6 0xd444f843538e9a) (w 0x3241b841ff83fe 0x10bc2e640bb8176 0x3842b440c98846 0x147435040e18592)) (q (w 0x4400085fb0292 0xb2624b800d000e 0xd46211842f0de9 0xd221e5c4b1090d) (w 0x140384349807a 0x3a625180e880e3 0x14f20c9c2350325 0x295412e44698946))) (q (q (w 0x11c629f89de84bb 0x124a243c2c90fdd 0x926285882d0492 0x124650784a11475) (w 0x1d12249c225118d 0xe3a24bc7530302 0x17a258c07309ae 0x273229ec0050016)) (q (w 0x1b822a1c433080e 0x2fc11b455593aa 0x2461de8090817f 0x12b211bc0010ea9) (w 0x164c229456986ae 0xd9419883628b5f 0x3cc28887088663 0x14743a740f381b2)))) (q (q (q (w 0x220a2f0c4090a23 0x156c22a853f0702 0x103418189ef0b3e 0x12643bc45e7835a) (w 0xe241ce839b1386 0x142c29f88dd1106 0x149c3a744998222 0x246c21185f58ee6)) (q (w 0x12642ab839d1106 0x10342cf84550702 0x179c14b81e7035a 0x1266242814a852f) (w 0x4ac16c800500b9 0x27bc04080bb02fe 0xe04441839f0766 0x1afc0d6822708aa))) (q (q (w 0x17609d82c5081a 0x108c040c3b11105 0x103422a40bb8702 0x1894099875c8257) (w 0x48c0db86690636 0x1a1c05d812b0366 0x4441c4870b0e12 0x2ee09d82c30de2)) (q (w 0xa4c41585ad1129 0x2a62095c11104fa 0x4ce09180bb8176 0x3d618d80f51212) (w 0x3d409dc52b0e9d 0x5c17f40f58c92 0x150422c828f02f6 0x157423585930a1e)))))))) (q (q (q (q (q (q (q (w 0x25fc3f188830aae 0x51414f842f0846 0xefc082841f0636 0x20ac0a584010d7e) (w 0x241448d88f482ff 0xa7e200873f00a2 0x52c44a82c10db2 0xb66149817f0e9e)) (q (w 0x19a405781890836 0xe26149817f0e9e 0x15cc29f848d0aad 0x114c2c98883113a) (w 0x1004232439f8802 0x114c1db839e891b 0x78414780d70802 0xc167814b0582))) (q (q (w 0x42c00b83150256 0x9540bd82a50e12 0x48c2ad891b0c92 0x225428683c70f46) (w 0x107c1fb84ad07a2 0x2bc33440d78802 0x1b6420d8437053e 0x1d3c27c84bd08a6)) (q (w 0x1004415897f028a 0x48e06b81890aae 0x100432480f50931 0xe22091c12301eb) (w 0x12344e580f50256 0x1574384817b0216 0xfcc1ab897f0912 0x48c286815f1056)))) (q (q (q (w 0x444200836b01ae 0x145416d40d781ea 0x7240f5828f0ef2 0x12c13084fd0f32) (w 0x225424d82c10db2 0x4ac182814b1056 0x62407a870901ba 0x1004441859308b2)) (q (w 0x14ac378404b8d0e 0x12c20084dd0247 0x6a40b181650c4a 0x220c2c98459036a) (w 0x100421984270e9e 0xc6c2c784468097 0x5dc2ae41458802 0x225415281638ab6))) (q (q (w 0x4ac0bf41659056 0x59438480f5088e 0xb620bbc04b028a 0x1d3c05781990256) (w 0x59438481770846 0x106c0258669028a 0x1162025c39f01ea 0x35c07ac4550702)) (q (w 0x1d3a025c4010096 0x28bc36c84bd0f8e 0x35e36c804b0eba 0x19a40db884d0d3d) (w 0x51629387728257 0x5cc3bc89b70745 0x149c3b983e101ae 0x1a1c079829682cb))))) (q (q (q (q (w 0x1922079c0d70e2a 0x149c3b981650b22 0x167c2a1805c82cb 0x59439f405d881a) (w 0x5fe02e874f02ef 0xce41ed84e10f45 0x5941a3874f0906 0x14c439f811d0936)) (q (w 0x17e4294877311ba 0x12640bf80f101d6 0x17ac06b81eb081a 0x224a075c0f30b56) (w 0x5dc38440f18266 0x12c3ae88dd057a 0x4ce294877281e7 0x1c2407587790ba6))) (q (q (w 0x3cc3a7870b01e2 0x12c3ae840d0932 0x3ac02e80ba81d7 0x2ec0d9812a8177) (w 0x1c2c02e87090d0e 0x1d74206849901ae 0x1d3a02ec0eb0096 0x1cfa02ec05d01e6)) (q (w 0x5343bc80bb82e6 0x192406b804b0eba 0x1d72075c40700ba 0x1d3c39f81650096) (w 0x101c2fa404b81d6 0xc1c422880c81d7 0xabc34382030af6 0x36406f8789119e)))) (q (q (q (w 0xa413986490d7e 0x189412c868681e3 0x96c13081e71222 0x2124107820b1196) (w 0x204c14586690392 0x165408a80a7015e 0x3c43f085d50b06 0x3ac01487790946)) (q (w 0x1afc0a582b904e6 0x1440258709040e 0x17432480d70e7e 0x101c3a784010eba) (w 0x174203813a80bb 0x14a426e814a80bb 0x1dcc02e804b0e12 0x35e21984548097))) (q (q (w 0x12e02e891b0095 0x17618c8a830b61 0x3ae2f081ad0261 0x12c078c51d0f05) (w 0x3cc41f876881e7 0x1b6208ac77901e2 0x3c205dc1150176 0x2ec32482c31332)) (q (w 0x2ee0a2812301e2 0x52c15c89990289 0x45607880bb0e12 0x14ca091c53f0ab5) (w 0x3c405d8709057a 0x3cc1e683e110ba 0x12dc09940bb81e2 0x28bc07881150176)))))) (q (q (q (q (q (w 0x3c615f87928177 0x1e0c15f871d11dd 0x145445540f181e2 0x45630080f38882) (w 0x4ae07c80ef0bf1 0x116c11380810b3d 0x6b416187830bc2 0xf0421187bc8103)) (q (w 0xf7c1bf84528277 0x51621784090196 0x514441840911ed 0x9c20a6c7690276) (w 0x119c26f41658496 0xf6c0b285050a0e 0x1fdc2ae87a3002e 0x5961d8840909d6))) (q (q (w 0x32c15b82bf0102 0x1da409d81451106 0x32c14981648103 0x5bc09d81451106) (w 0x3dc44488c4828b 0x514384825d04e6 0x10cc06586a30d7e 0x5160408769029a)) (q (w 0x6b407581150259 0x12c3c184090196 0x1a1a040c0810ed2 0x10cc0788081028a) (w 0x2060658769029a 0x2042b384a90f05 0x1e0a075c5110103 0x2ec3ae80eb0b52)))) (q (q (q (w 0x2412040c0810e9e 0x158c37740eb8332 0x45619a83de81e3 0x1f1a096c8cb0559) (w 0x9b41334145897a 0x37c3d48910829b 0x5de3e383e682cb 0x5dc25b85210dd1)) (q (w 0x1408541778296 0xefc2b5895682ff 0x52c0bb85d8836b 0x5de434855e8297) (w 0x44a078c14b01e1 0x79c0bb41b7892a 0x5de23e848109c2 0x1bc20a3c14b028d))) (q (q (w 0x51c275868f036e 0x17f424740f181e2 0x3c60a586ef01e2 0xec42ae82350a09) (w 0x109421a825f09d6 0x1a944c484cd116e 0x10d412f41478a72 0x1a94089414b884a)) (q (w 0x1d744a0814b036f 0x52e2b387510ac6 0x2652107c5270e81 0x89a12fc45d0956) (w 0xadc12e426787f6 0xa5e35180f084e3 0x3ce092812101e5 0x4863ae80bb0e9d))))) (q (q (q (q (w 0x49636588250d99 0x197214fc38b09bd 0xcc15842bd8a3a 0x258407842b1806a) (w 0xc1e040864885b3 0x1bf219ac0010ea1 0xf2400943898aca 0xe7e20080968717)) (q (w 0x95a1e3c04b0ed1 0xb1a12bc4f1069a 0x16a407842c784fa 0xf262948752869b) (w 0x2be21080af01d5 0x1922075c30f1165 0x2dc07843d18002 0xf9e2098166816f))) (q (q (w 0x22210c85901e1 0x1d12220c437084e 0x5b2223c5230a42 0x439844679092) (w 0x33448644838e7e 0x1fc407844898cba 0x9dc060828e891b 0x242a48114891f)) (q (w 0x27416b890a822b 0x1256278855c85af 0x15ba24cc48501e1 0x277407844df8782) (w 0x1ec189818289fb 0xc4e07189648307 0xc8a109c0090425 0x9c4e345118f42)))) (q (q (q (w 0x197a013c91f01a6 0x83c3a9454985d2 0x84e00782128adf 0xff4241438b8716) (w 0x10a421d887c8907 0x163e2b281208af7 0x2fa160c2c101e1 0x66430340bf8866)) (q (w 0x16a629580f08b27 0xc7c20f45ad890a 0x3c218fc4010c16 0x240407844a98952) (w 0x28e20880a28b63 0x11522e9c50d07b5 0x32622c83b10192 0x3c222ac0d101e1))) (q (q (w 0x1b5c20684850a4a 0x11662b285630d9e 0x5fa242c5230d95 0x6d40b182a502f6) (w 0x24ac06488b50282 0xf8409284010d16 0x32636583bf1212 0x49645684d50b99)) (q (w 0xa941b0879b0d85 0x1c4c2e6853b01b2 0xc0c21c84350ca2 0x1a2c2fe890b0226) (w 0xe7c06484010c5e 0x121436c417f912a 0x3241e6817f036b 0x1b3400081b48193))))))) (q (q (q (q (q (q (w 0x1b4429086d882ff 0x40bf87c7096e 0x1164064417f8d9a 0x16b406441b582fe) (w 0x237a1b0c17f0802 0xd8409386cb077e 0x1b644c1839f024a 0x5fc20080c9036a)) (q (w 0x4961db87fc8193 0x1b6404b89410b9a 0x49e06486d70ac6 0x49c1fd851d0d95) (w 0x436680c90dae 0x32436b85630db2 0x1562093c9910193 0x16a20bfc4ed06ba))) (q (q (w 0x14e41c0817f1022 0x25dc36589c90d16 0x1b2a0dac4d30f62 0x182c4a089af0a56) (w 0x49c36b80010d9a 0x242c12a881101e2 0x8c21aec68b0bfa 0x2adc4a1845f05ae)) (q (w 0x17f44d7825506ba 0x182c34585cd1216 0x1b3409386d71282 0x1b3c43681b50002) (w 0x30c07840c98192 0x49e42980f08187 0x3c20dac3730541 0x344233425584ee)))) (q (q (q (w 0x9de188812281a3 0x3c216bc2f301e1 0x74407841d983b2 0xb0e16180f083a3) (w 0x3c2146c28d01e1 0x1e2407842f38f0e 0xa2e14580f086bb 0x3c215cc2b901e1)) (q (w 0xa3c07840cb8196 0xa4614880f0851f 0x3c21b0c7b301e1 0x9f406a439f8f16) (w 0x33606680f081ab 0x3c205ec0bd01e1 0x30407840b98172 0x31e06380f08183))) (q (q (w 0x3c2142c28501e1 0xafc07840d381a6 0x7560ea80f0857f 0x3c215ac2b501e1) (w 0x9cc07842b7856e 0x9d613a80f084e7 0x3c2176c2ed01e1 0x75c07842ef85de)) (q (w 0x76e0ed80f083af 0xb320eec1dd01e1 0x9f40ef42cd84fa 0x78e13e81e283bf) (w 0x3c217ec27d05f9 0xa1c07842838506 0xbde17b80f0850f 0x3c221cc84101e1))))) (q (q (q (q (w 0x2124078445990a2 0x121640980f088cf 0x3c226ac87301e1 0x168c078453b9172) (w 0x168e40880f08ab3 0x3c22d4c8d101e1 0x22f407845ad91aa 0x176634880f08b9b)) (q (w 0x3c22f0c6c701e1 0xbd407845e79296 0x17ae4a780f085eb 0x3c22fac6b301e1) (w 0x132407846018eb2 0x181e34480f08993 0x3c2307c90301e1 0x26b4078461f92da))) (q (q (w 0x18be4dc80f08c57 0x1ae2318c6c501e1 0x206c078463584fa 0x19463a580f08c8b) (w 0x3c2329c83701e1 0x9e407846578fc6 0x19664c780f084f3 0x3c2337c95901e1)) (q (w 0x27ac078444b8896 0x1a263f680f08ce3 0x3c2345ca2101e1 0x1e9c078468d939e) (w 0x1a4652480f08d1f 0x3c205ac27d0169 0x4f4078427d94c6 0x1a5e52d80f0827b)))) (q (q (q (w 0x3c234dc7db01e1 0x2a04078469f9472 0x1a8e4a680f08d43 0x3c2353ca9301e1) (w 0x227c07846ab8e22 0xa0614080f08d5b 0x3c2178c2f101e1 0xcbc07841b18362)) (q (w 0x137626e80f0865f 0x3c226dc4db01e1 0x85c07844cb8996 0x131e26380f0842f) (w 0x3c2358c7d901e1 0x2654078425d84ba 0xbee17d80f08d67 0x3c2014c02901e1))) (q (q (w 0x204078413b8276 0xc1e18380f08103 0x3c2138c27101e1 0x3cc078448f891e) (w 0x122624480f081e7 0x3c212fc25f01e1 0x24640784027804e 0x34606880f08d6b)) (q (w 0x3c63a6860b0e8d 0x133c284837f08ed 0x3c004871686ff 0x3c40c087548d6f) (w 0x150413a85168d73 0xbc634d82f08d7b 0xbb613a82ed051d 0x1e0a35fc4271445)))))) (q (q (q (q (q (w 0x1b0e00086c18aca 0xa42362c1a910e9 0x245a363c0c7057e 0x236a364c0e7089a) (w 0x17a64d585e913c2 0x199a05dc1810175 0xf9c0b64181857a 0xf9e16188dc857b)) (q (w 0x1d6c2c8875b0792 0x1b361e189568d97 0x14022e8c5d10eb5 0x24b2280c867046a) (w 0x44425b85310a56 0xb62367c3c90eb6 0x2664356853912a2 0xb0c2e886a50eba))) (q (q (w 0x1d442b2875b0d9e 0x40a542d98d96 0x1f5426683368ba3 0x159c3944445888a) (w 0x1fac18986fa8d5b 0x10fc21484448627 0xf0c1e08212888b 0xf0619a87808427)) (q (w 0x1b3e26881db08ed 0xcba368c0010eb5 0xb3422a432f8572 0x143428780a30f96) (w 0xb360ec828e8147 0x5b2369c1db051d 0xa820b6c065019a 0xa8630583730802)))) (q (q (q (w 0x1af441d84350715 0x13943d7811308be 0x17f42f385eb0d1a 0x10d43f443739282) (w 0x16002832a8717 0x290a195c1730e5d 0x18ea35ec6f50c16 0x1eaa05ac953016a)) (q (w 0x4107439d873a 0x224c24b82c11126 0x52c3ad420f8582 0x83e1078001092f) (w 0x51600081450eb5 0x436ac52b0e81 0x5160a5820f028a 0x512107c2950fc1))) (q (q (w 0x154c02241458002 0xbe218802f0aa2 0xb1c1428a070f59 0x224c2038531005e) (w 0xbe21880010eb6 0x15bc30581730d71 0xa4c01783530546 0x1b2a017c1450192)) (q (w 0x1744017c02f0002 0x9cc34d82aa808b 0xebc2dd8018828b 0x1a5c06440198b96) (w 0x14141208166852b 0x17c0438151003a 0x169c04a80310a7a 0x189c35f83bd00d2))))) (q (q (q (q (w 0x6242a7818d0c7e 0x76316814d02de 0x51c296802f0e61 0x10843e386d4805f) (w 0x15ba018c02f0df6 0x1bec01884b7037a 0x2da017c6a5005e 0xbc3a884b70792)) (q (w 0xc629682d90c7a 0x256170852f0791 0x11e05880470355 0x1d0421f86350791) (w 0x81c31e80b30b92 0x1cc2058c52d05b2 0x1d440d181ab00a2 0x14b416c863d005e))) (q (q (w 0x103a04ac0b1012a 0x7b423b80b187a6 0x2540e48931099a 0xb64103802f0a62) (w 0x14c204ac0310a5a 0x7b426684770162 0x14b416c863d016e 0x254103802f0ea2)) (q (w 0xa0c4cc40b18062 0x250422240b3956e 0x7b405880b30876 0x81c0188095016e) (w 0x1d4429682d90c7a 0x12f42464031805e 0x322058c0c9012b 0x15ec0db41478f26)))) (q (q (q (w 0x14b416c885c82a3 0xc406484bd005e 0xc624b802f82a2 0x3220a8c2210191) (w 0x95414641b783ae 0x255448a41bd8172 0x7b6329862283af 0x3be07780f90e51)) (q (w 0x4f207cc27505bd 0x88644b86511326 0x2ea141c50f0515 0xd6c35e42a38a46) (w 0xd6e29485de85bf 0x3221d7c4d10a09 0x182c3aa421d843a 0xaac0f784668793))) (q (q (w 0xf4e15a82731456 0x19dc03280570119 0xaac07b80ed04a2 0x119c3f783d3115e) (w 0x1a1427e855904ba 0x1a2406183070ac2 0x135415b869f0c12 0x94611582730526)) (q (w 0x4f4032801f1339 0x3f424285590c6e 0x181c09382ab04fa 0x103e18882730572) (w 0x61411280770405 0x34203bc31106d2 0x28e21e80a3130a 0x96427a84110229))))))))) (q (q (q (q (q (q (q (q (w 0x159c32340d18596 0x153c3028289081e 0x67c0cb81a504a2 0x191a128c22b0312) (w 0x28bc09642598ac6 0x147432382b90aba 0x224a096c31104e6 0x18ec12c83698572)) (q (w 0xc1c083863d025a 0x4b6128863f1252 0x4b4338856d0565 0x4b60c482730622) (w 0x966149881d04b1 0x80c32382b9055d 0x9cc12c830f0ac6 0xae411988fe84b3))) (q (q (w 0xb5c034864708b2 0x8ce13987ef0ac6 0x103e034826d11b1 0x279c1de8815001d) (w 0x20b411880f90286 0xe40fd8467081e 0x96411982b3006a 0xe6313822b04e6)) (q (w 0x720a1c4331445 0x191c30387ef0612 0x8ac0a1863b0a3a 0x6340ca86050c4e) (w 0x94431f812d0c52 0x1a42a582bc803b 0x269a119c22905ae 0x23a12cc2730572)))) (q (q (q (w 0x13d41d2408f877a 0x119c2d983490766 0x10cc05f816b07da 0x964323851d0c76) (w 0x19431b809f0142 0x23e115808f00d6 0x7c147809108cd 0x9cc047805f00ca)) (q (w 0x7e11582330c7e 0x14fc416807f0b65 0x1c6038807f933e 0x18dc04f816900fd) (w 0x8cc00f808700e2 0x62401c801d04fa 0x9444fc863f0456 0x654302818d0c4e))) (q (q (w 0x3e200ec12d0c52 0xa0c1188637013e 0xf4c0f78233073e 0x9f434d814506ba) (w 0x85a00fc2b50c4e 0xaac3f7826903a2 0xad400f81f500a6 0x6340ca8605003a)) (q (w 0x624139812d0c52 0x3ec097401d8456 0x1984010865f003f 0x19f201cc2b70cba) (w 0x19fc33d8021003e 0x18c43508039031a 0x624139822503a2 0x19ea00fc05b056e))))) (q (q (q (q (w 0x112c13c86810a4e 0x3b4265818d0cee 0x94426a801f0b5a 0x8600e822b056e) (w 0x6c40ea84850301 0x9bc44589be8073 0x14e02d869906e2 0x14c06382790071)) (q (w 0x16b415580ed0042 0x8ac139801f0fde 0x132c15b84d504a2 0xf4c0c0401f803a) (w 0x4a42428a710552 0x75413c80590d8e 0xadc0c48273018e 0x18340ca86768043))) (q (q (w 0x3b405c82708073 0x132c26a80210072 0x6740c686088043 0x1354115801f0042) (w 0x1474342401f803a 0x86204840d0cf6 0x19bc34582031152 0x194a01cc2b709aa)) (q (w 0x3dc07686770042 0x63433f86090072 0x13541288189033a 0x8600f801d056e) (w 0x19dc22585210d01 0x1a2407b80ed060e 0x135433f864b0072 0x14e0f687288073)))) (q (q (q (w 0x5438680c50b89 0x186202dc0ed01ee 0x4c402d865301e6 0x14c28e82b70fa2) (w 0x3b407b82b709ba 0x1d343558a8680a7 0x60434483070a32 0x14c204811f081a)) (q (w 0x8401c81950456 0x740c48251003e 0xaac44282ac80b7 0x8cc02b87ef115e) (w 0x187434c80c300ca 0x3dc076805b0cc2 0xadc26a822b04e6 0x7c0108039032a))) (q (q (w 0xe60c48251003a 0x32c330840d0301 0xd445481290186 0xe4337868b0406) (w 0x7415b801f0042 0x28a200ec18904a2 0xc440c2867100f6 0xa4c2c9864b141a)) (q (w 0x6640c8818904e6 0x94c2ae401f803a 0x19ea010c203061e 0x288c21980398a3a) (w 0xabc15c80578d0a 0x7c504815b0042 0x8600e819104e6 0x3c1d9807910f1)))))) (q (q (q (q (q (w 0x288c0348427086e 0x9cc504866d0fde 0x103c416855a80b7 0x8402d82b303f6) (w 0x9cc504815b0cda 0x7c00e81910312 0xbcc05e86768043 0xabc2d6869b03ea)) (q (w 0xad433887cb1182 0x644139801f0042 0x28c3a1401f803a 0x1d9c3b2806b0a3a) (w 0x49c461867100ee 0x19fc188871b027e 0x7c33086a90c3a 0x684088818904e6))) (q (q (w 0x740cc81910346 0x1ec2f0808c803f 0xa9c4d482030c56 0x194066810304e6) (w 0x934068402194ce 0x9cc15582b9019a 0x119c166405b8622 0x14743a1805b027a)) (q (w 0x8415582b90ece 0x33418886a904e6 0xe7a010c10714ce 0xc4401082b507a6) (w 0x198430e867f14ce 0x4f40e886588043 0xf4c51582ab03de 0x16e1888273056a)))) (q (q (q (w 0xef4231805f0441 0xc4430689e71422 0x48c004405b80b6 0x3f402d89e70d8a) (w 0x66400f80210206 0x4440d081a30322 0x16e1888189003a 0xfb435b83b308ad)) (q (w 0x105c04f80a102d2 0x15a02fc89b0cee 0x1a1202bc05f0c0e 0x23428e87e508b2) (w 0x50c16b80690cf6 0xdc01987ef0612 0xce336805f00ae 0x289c21985230cf5))) (q (q (w 0x279c22040338066 0x33411987ef1446 0xcc08081090cee 0x8402d815b0cda) (w 0x68c0c88199003e 0x62400e81110342 0xde32788f28067 0x108c530814f04f5)) (q (w 0x7642428181085e 0x229c0c140578452 0x148c244405b845a 0x16c01b80570992) (w 0x5449486690622 0x192c08180fd1422 0x7c01080330b26 0x6840d181910332))))) (q (q (q (q (w 0x760c4801d0222 0x8a44cf401f9426 0x8c0b382831302 0x30c07586a108ce) (w 0x11e413982b70796 0xf42d040218052 0x11c4010810d0076 0x7c00e818909ca)) (q (w 0x228431785d88043 0xe5c52584b3038e 0x840fb82b504e6 0x1e341484021803a) (w 0xa9418787ef08ce 0x119c279855c8067 0xbc4019861f006f 0x840088099013e))) (q (q (w 0x74014818904e6 0x6640c686288043 0xcc05286268067 0x6042048052807b) (w 0x182c0c4818d032a 0x7c010803d003a 0x19ec204865280a7 0x19dc0ce851d0c12)) (q (w 0xf40c4869f0d0a 0x15c1e5805280af 0xf415b81fd01da 0x182c13982930042) (w 0x8600f801d08f2 0x104c27885410abd 0x1940b681670882 0x158c4fc4037806e)))) (q (q (q (w 0x182c0c8864700a7 0x3ec019844f003a 0xda019c01f0042 0x56c06682330fde) (w 0xcc314866d0cee 0x3ec0808109007a 0x740c4801f0042 0x19fc0c8863e803f)) (q (w 0x3ec08380218a9e 0xde1e087668067 0x7c019860b0346 0x159c50b4033803a) (w 0x840b780330c8e 0x7c00e860b0526 0x24f418484128067 0xa0c307802302ce))) (q (q (w 0x3ac17884670d42 0xadc1e580ed0186 0x624139803309aa 0x8e00e802908f2) (w 0xce0cf81970c95 0xcc50b818d0cc1 0x7c149811109aa 0x266c31f40338046)) (q (w 0x8c01980578512 0x284c01e401f803e 0x274c33d4023803a 0x56c34283bd0a3a) (w 0x74509860b0322 0x54c02940338312 0xcc3058647089e 0x18da019c023003a))))))) (q (q (q (q (q (q (w 0x18140348361059a 0x54c31f827d034a 0x119c010813d0312 0x1a6406682cc807b) (w 0x68c30e806906c2 0x4f4233803d0342 0xb9c186871b0386 0x8c01980210622)) (q (w 0x7400f818904e6 0xadc061825c8047 0x540c686768067 0xcc12e80c70172) (w 0x8c26a82b703fa 0x56139801d003e 0x7634281910c8d 0x7e33381990c8d))) (q (q (w 0x16a43e6823f0871 0x19fa011c90b090e 0x405b867d112a 0xae447689990192) (w 0x1a1433680228067 0x822011c6870066 0x19fc01c85e9050a 0x433e80230ace)) (q (w 0x8e34380330d0a 0xcf41df836b0ad1 0xce305892b067e 0xc8201cc5630bf1) (w 0x24ac01ec7290592 0xcc25a872880a7 0xce029833f0642 0x17ec00085210bf1)))) (q (q (q (w 0xcf419985df0066 0x1ca4000803880a7 0xcc2fd805302ea 0x12dc245833a8067) (w 0xcc2f9851d0d76 0xce019833f0642 0xcc34c87b112e1 0xe61a08387070a)) (q (w 0xcc029c5650d31 0xe4190835f00b7 0x8ac190405f8bf6 0x14a415c81c480cb) (w 0x182c34a81730d26 0x17c01c85df0642 0x1584394403980ca 0x178c00085f90072))) (q (q (w 0xe602f80330d32 0x1a6400085610bf1 0x1a72034c05f0066 0x86c137860d009a) (w 0x1940e189390082 0x1aec01c80c9097a 0xfba038c32100d2 0x23b42f185ff01c6)) (q (w 0xe4064806500be 0x1a435d860b0d2a 0x1a640d180710642 0x17e2019c0650066) (w 0xcc25b89ff00b6 0xce01e83271272 0x52401cc0010bf5 0x131429385de807b))))) (q (q (q (q (w 0x17e401e85f30066 0x260c08e83f4807b 0xffc34c88810d5a 0xc94191803311b6) (w 0x17e401c85f9007a 0x16e00085f88073 0xf6c1eb843f01a9 0x17c05b80c880bf)) (q (w 0x20941fe84b7097a 0xc9401c86370d5a 0xcc46d8699007a 0xe602d85fb0bf2) (w 0x16e01c852b0be5 0x17e44a80b70d31 0x32405b84ad0d31 0xc8c1a68637012a))) (q (q (w 0x17e41bb8317064a 0x2ec01e837106da 0x19602d80390be6 0xf2034c001005d) (w 0x182c4d7403d8022 0x1de067811480e3 0x1a9a03cc36b0475 0xb14064407b865e)) (q (w 0x21e25e80c880ff 0x322046c26b0191 0x12e4064408f83a2 0x25625980c88123) (w 0x32204cc2bb0191 0x994064409f84de 0x16602c80c88143 0x322051c2b50191)))) (q (q (q (w 0x7cc06440a583e2 0x2f60e980c88173 0x32205fc1f50191 0xb0406440c5857e) (w 0x32610c80c8818f 0x80a068c2070401 0x81c0f040d5840e 0x3b610381de81d7)) (q (w 0xb1a079c20703c5 0xdcc18b40f7840e 0xf41b6837106ee 0x16e2fc805b0072) (w 0xddc02d85670ec9 0x1ca401e836d06e2 0x14742f9405b80ca 0x11bc25b87290072))) (q (q (w 0x17e41938033099a 0x16e2b2803980b6 0x158c01c40658eca 0x3ee0db847281f3) (w 0xdc41bb892b00c9 0x3b2032c72906da 0x3f62378473047e 0x342032c0f900c9)) (q (w 0xadc26d40d1849e 0x24407d410384e6 0x1fc043861281f7 0x3e4394803900a6) (w 0x12dc07e82c280a7 0x17cc29385df1332 0x1ca419380330816 0xd6a03fc05301f2)))))) (q (q (q (q (q (w 0xc9c01982c301fa 0x14dc02980f90e52 0x14e03f80f90e52 0x3e4394807f0931) (w 0x1ca402984b706b6 0x20ac34c405381f2 0x3f60e0847280ff 0x1fa01cc5250071)) (q (w 0x1a6203fc08700b6 0xe4058405b80b6 0x4340b985e2821b 0x182c34a80530c6e) (w 0xae4449805a821b 0x4342ff82a30be6 0x17ea02dc7290072 0x1fe394805b00fe))) (q (q (w 0xcc03284b701f9 0x16c2fd8729064e 0x18dc15c805e8067 0x17ec01c872900a6) (w 0x17e019807f00b6 0x58c18f817b0215 0x20ac20083bf07e6 0x1fc02f80b70d32)) (q (w 0x17ec02986370066 0x19601c872900b6 0x6240d087b90c19 0x1fc05b86990802) (w 0x17ec02986370066 0x3f601c872900b6 0xd0c20080d907ed 0x1942f9832d02ba)))) (q (q (q (w 0x17ec05b86990bc6 0xcc2ef803900b6 0x1a5402f85ff03d6 0x14c31b87290c16) (w 0x14407e807500fe 0x17c2ff81eb0bc6 0x1fc01985df093e 0x18dc394860b0d2a)) (q (w 0xe607c803380a6 0x29140be82d700dd 0x8c2029c0cd02f6 0xca02dc08d0142) (w 0xa84009800f0012 0x100429680f5115a 0x17e20085ae8067 0x196267833308ed))) (q (q (w 0x28ea037c3bf095d 0xccc03787310002 0x8dc2484075885e 0xccc037836f00f2) (w 0x1d603a84a1085e 0x142203fc36f00f1 0x16244018623013e 0x191c172827f0b4a)) (q (w 0x15343c180a7076e 0xcdc2858907019b 0x19426781c9036e 0x1cf403f87770946) (w 0xdbc1b5849b00ea 0x101c204842f0666 0x10741c9801880eb 0x170c174815906ca))))) (q (q (q (q (w 0x161c3c1858d0ff2 0x4641c585850b06 0x113c1bd80a7050e 0x1441a387270ef6) (w 0x10741ca801880ff 0x170c0ac83e506ca 0x160c2c3858d0baa 0x661a381190b0a)) (q (w 0x1a1406c81e70fad 0x167412281170416 0x16fc19885c70b16 0x6405580a90ae2) (w 0xc943c1802d05d2 0x6fc1ee854d0786 0x724076827300fe 0x11841e6844f06f6))) (q (q (w 0x1c9c35d877b00ea 0x5cc3838051068e 0x1ddc39e84090c8e 0x10bc199806f0eb6) (w 0xba400c402d880e 0x241c2a680a70f06 0x199c016847511e2 0x184035806d003e)) (q (w 0x113c1bd8067071e 0x1dec03a8461079a 0x1bc3ad87770e4e 0x1cf4028842f0666) (w 0x22420384090c8e 0x249a00cc4cf0772 0x1cc11e81b911e2 0x133c1c7845710be)))) (q (q (q (w 0x5cc3838019076e 0x1ddc20486470d76 0x10bc199806f0eb6 0x6da00cc4070e7a) (w 0x142c48381c9019a 0x133c048833708ee 0xccc204836f06d6 0x64203873d085e)) (q (w 0x18e200cc36f00f2 0x11ec0bb402d90ee 0x19e067856a80c3 0x255c00285790a69) (w 0x246c3af406b88c2 0x1c41d0806b00db 0x552035c41f077e 0x1ac07f83d50672))) (q (q (w 0x1aa40a080671102 0x279a033c31b077e 0x11844ab800500a6 0x1d9422a831b0d52) (w 0xefc03386b5087a 0xa4c036860b036a 0x24e432240538ece 0x14c37e406b8202)) (q (w 0x1d941f8834f00d6 0x1ad422a843d1102 0xefc30581b500ce 0xf7a029c7670636) (w 0x1d9a033c43d0666 0xce4440406b896e 0x1be19c853a80db 0x14a429384a90e85)))))))) (q (q (q (q (q (q (q (w 0x14b4035830080e7 0x1d0a035c0730ebe 0xf8401b806b0546 0x1ae1cd8178806f) (w 0x15342d1838102fd 0x1ce29c84d31392 0x145c16782dd08bd 0x242c2f3868d0f5e)) (q (w 0x17ac0398765078a 0x14e44a085cf0a3e 0x1aa42b18769066a 0x1c006803c80eb) (w 0x8c40478150807b 0xfca01ac0a5006a 0x13a203cc3ff0256 0x1d203fc0950172))) (q (q (w 0x4c01c40758ace 0x1094004c009001e 0x4e4a08113086a 0x2262a2803d00ea) (w 0x11bc4ff866b0421 0x262416a850b00b6 0x13342a2803d0fa6 0x193442f405b8122)) (q (w 0xae01580ec811f 0x16bc52989770531 0x25c46d8431077e 0x23428440a587f6) (w 0x852054c09109a2 0x50427740ab8a3a 0xce414f806a8173 0x5c18a88810496)))) (q (q (q (w 0xefc20a80790236 0xe842ab854102f6 0x11ac2a3828e802f 0x147c283806b0cae) (w 0x50400b81b9029a 0x279c0bd82c90736 0x23dc21988ad116a 0xe842ab85410a1e)) (q (w 0xfec1df80b90732 0x158c04480750156 0x158c28f8080802f 0x2844312406b8112) (w 0x162c38a84d90d0e 0x38c1f485dd0aee 0x5c0a5834700ea 0x1e604485630ef2))) (q (q (w 0x249c47889e714a5 0x1892066c2770622 0x14402680a9077a 0x1344066868702ca) (w 0x2ac03a885f03b6 0x5c0a58347007a 0x147c04485630ef2 0x1774181871881eb)) (q (w 0x10bc44183e913ce 0x1d407180790846 0x5c0a583470156 0x1e604485630ef2) (w 0x1e438480f511dd 0x1cfc1e885630112 0x52c03580890ac6 0x13fc4414017802e))))) (q (q (q (q (w 0x29ea035c4ab0616 0x1ac1aa839b049e 0x12ac01f8a2505d6 0x15744ef803d08e2) (w 0xfec12b403d89ca 0x158c01e88ee80d7 0x5e0448075002e 0x139449782390491)) (q (w 0x1de40b98708807b 0x141c1d783ce80eb 0x32203cc3b109d6 0x108c22b4035806a) (w 0x2ae1d880088113 0x3d61db84d70a09 0x22b4133845b0011 0xdc3a840f987f6))) (q (q (w 0x14340af838281fb 0xe207fc55b0aba 0x28401a815100b2 0x24406186a105da) (w 0xd60db80c5037a 0x2202cc2fd0485 0x48c00440a1824a 0x1f400440c393ce)) (q (w 0x241d884be80fb 0x43604881b706fe 0x44003800d0071 0x24216808e800f) (w 0x364a0878f14ca 0x22008c0fd0c7d 0x142c01e8359076e 0x22047c47113be)))) (q (q (q (w 0x4564a08073109e 0x143429f82db0011 0x47616b86d28237 0x1c2208fc2751075) (w 0xfc0684123926a 0x25c05040d185d6 0x13b42d140a19282 0x2208ac52f022a)) (q (w 0xec1fc41258852 0x2c0a7403b8bee 0x254047400b830e 0x14fc438408f800e) (w 0xeec03e8092824f 0xed4004407d834e 0x69c04f83bb00fa 0x24e04c853280fb))) (q (q (w 0x106c089c0070225 0x21a2095c6c10253 0x156c1bc850d0076 0x182c188810713ce) (w 0x414089874e8077 0x11ba083c41b000e 0x262428589ff0056 0x1594083812a8057)) (q (w 0x12dc266802a820f 0x41e29581068057 0x22082c0070209 0x100402f82a108ca) (w 0x4ae293875e80bf 0x4a4096c525078d 0x246c0aa4129820e 0xedc08d89de825f)))))) (q (q (q (q (q (w 0x106c47b84530172 0x1d9c3a683fb077e 0x22083c1070252 0x46e0d48a690d8a) (w 0x1d32083c52b020d 0x11c40da41298a56 0x114c47b83b70012 0x4fe29487448263)) (q (w 0x2206ec0dd0f39 0x11420a1c43d0856 0x44a045c08b02e2 0x1e0c0a2c9411276) (w 0x5263b381290aca 0x18a0a5c43f0225 0x55c0ac81cd0272 0x1f9c0e5858d0356))) (q (q (w 0x18e05681190b0a 0x4e63c181450251 0x205a0a6c0070461 0x1c3f7414f800e) (w 0x54e00388f282a3 0x130a0abc0070b51 0x1c2f54159800e 0x576003860082b7)) (q (w 0x1a420afc0070cad 0x1c09e4163800e 0x1ee003807a827b 0xcba0b2c00714c9) (w 0x1c0c94167800e 0x5ae0038a4482d3 0x217a0b6c0070469 0x1c124416f800e)))) (q (q (q (w 0x5de003896682e3 0x10a0bcc0070a01 0x1c01a4043800e 0x1ce0038072806b) (w 0x4a006c0070019 0x1c01e4013800e 0x1e0038114807b 0x4561fd84330261)) (q (w 0x1e0a052c0a50291 0x29609480a50a4a 0xc62094c3a90689 0x9841d6804f0116) (w 0x1d9c2e786c08117 0x5f61f586f88293 0x1bfa0bfc5290ed5 0x25dc00441818a52))) (q (q (w 0xa9418d41839282 0x1d0a0c2c90913ce 0x2e20c6c92b0a56 0x242404380f7030a) (w 0x182c1df83fd104a 0x203c0018356830b 0x1e74221833b01b2 0x2f4181837f08ee)) (q (w 0x25040bb890b011a 0xc1406e408d899a 0x14ac37c808d0cf6 0x5e4276814f016a) (w 0x182c0898ab7099a 0x21c0c281a3089e 0x1de2046c9990132 0x14ac40540998aca))))) (q (q (q (q (w 0x2360c2808d017b 0x4ca06ec52b027d 0x23406e41338aca 0xeac031408d830a) (w 0x22c19483670252 0x170c2db85e508ee 0x16242c581c90afe 0x128c08c81ab0b0e)) (q (w 0x1c3c33d865d00a2 0x14ac0d1872f0e8e 0x133400682e1016a 0x12dc0c2860b156e) (w 0x3dc14982630076 0x2f41f0808d1332 0x61406e400d830a 0x360528107001a))) (q (q (w 0x1d0a01dc1850319 0x614043882b0256 0xe3402c40638076 0xc00780f3086e) (w 0x262c27b84eb09f6 0xfcc1fb850d0f46 0x28407b816f054a 0x17c41580ff0a6a)) (q (w 0x18c0aa84010542 0x294305800d0076 0x614295863a801b 0x18fa006c0a5001a) (w 0x60c099400f9042 0x182c20281b51236 0xec48d80dc8077 0x4c097403b880a)))) (q (q (q (w 0x3401d812d080a 0x6437a400d814a 0x642c0403b85be 0x1660d181348033) (w 0x4e202fc1650f81 0xb2c08d40638a4a 0x1b14061408b8866 0x10fc02f408d8622)) (q (w 0x116c1138a3480bf 0x2860d684090b3e 0x1fda052c1b301ad 0x3403440b58812) (w 0x73402340bd80c6 0x35e16c863c808f 0x42017c02f0eb9 0x5f431d40dd8aca))) (q (q (w 0x294c483851a81e7 0x9dc18889e70012 0x34292802e820f 0x8dc3bc411b80c6) (w 0x4a6031860b001a 0x4be4c4850b13fd 0x104026807d0c49 0x2a0c107829a8083)) (q (w 0x45c2c187970baa 0x10607182cb0082 0x104343844d104d 0x2f41e386690346) (w 0x18c0948419068e 0x3442e811b01c6 0x10603180870222 0x18c04384830a61))))))) (q (q (q (q (w 0x134034874e809b 0x1494031800d0082 0x44c27581248083 0x1c22026c9770bfa) (w 0x104031800d00d2 0x10602086fd0aca 0x8dc02d8419147d 0x182c00680450f8e)) (q (w 0x46c0718063010e 0x18c04387c680b7 0x18c02d812c80fb 0x1cba02dc041089e) (w 0x16e020805b00fa 0x10402d807d0df1 0x14ac03180870126 0x89c45680088083))) (q (q (w 0x1f6203805b88b6 0x159403a40878312 0x5cc4cc81808127 0x182c4cc817e8227) (w 0x18c07b811300c6 0x44e020811b0222 0x3dc29489990e69 0x44402080630226)) (q (w 0x23f417c802a81ef 0xae2668063087e 0x1cd4089c4b71001 0xcc41a585be8253) (w 0x161c2ea85c30e42 0x14a402381190b06 0x128c02880ad0336 0x25dc04c4047868e)))) (q (q (q (w 0xc444f382770012 0x2b6031860b01ee 0x164332802b0131 0x2b434180df089a) (w 0x182c020811b0ed6 0x17c04c40ad80c6 0x1d1c05681cf0cca 0x14407b80630c16)) (q (w 0xb8c02340998082 0x11e08d80410132 0x19a43df89411415 0x3b41d384b0815b) (w 0x19405380cf031e 0x294c0a18009020e 0x1a1c091827713ce 0xa4c25b80ad0056))) (q (q (w 0x18c020805101ee 0x1dcc02f86628057 0x68c02380f70056 0x128c1a385651366) (w 0xae08d80410132 0x3401588cd048d 0x113c07b811100c6 0x364030402b8a52)) (q (w 0x1fe4490847d0902 0xc442e385c10b16 0xac18e867501d2 0x26425183471366) (w 0x3dc020811b0346 0x57 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2072663),(2,819742003801809029),(3,16980418612),(4,14631420108),(5,539799287967762448274496274567),(6,14429388853),(7,138553498730520),(8,123159664394264),(9,2072801),(10,12281348129),(11,121),(12,8449622212786879889528),(14,1116979579208007713),(15,1116978479696379937),(16,123155906756641),(17,6752219967892031258649),(18,14228693133),(19,8117540287062052216884),(20,127008962437172),(21,4427655473038535073817),(22,711652309847310359),(23,136903559970902),(24,16980295766),(25,136904298913952),(26,1031410636598706216),(27,123155570753623),(28,9798992004),(29,5030604626253728062426033735794790),(30,138004280434896),(31,15504023687),(32,65974254764057),(33,13892944031),(34,9335079445721493610551),(37,138555177050236),(38,2072789),(41,554662427527168857867843207264),(42,10921215642754074615825),(43,123155772538913),(44,29319919505382921468059670),(45,123709555384480),(46,2287666511357417881622),(47,139102516600989),(49,16643981365),(50,1044961021927202980),(51,8449581680390233628820),(52,16980582614),(53,1040455223410860239),(54,8449581681490282053765),(55,8449577176787116400692),(56,136903627808974),(57,16980222004),(58,623991299749632836744430034969),(59,8043753310768690602117),(60,74961887331804642649940009),(61,1139547610291847220),(62,136904298897568),(63,127008761045032),(64,138548733771828),(66,113260906021007),(67,136904298897441),(68,1013430326977495200),(69,123709353615517),(70,123707340349597),(71,127008694263848),(72,15638241320),(73,623991299749511239554491031577),(74,15638257704),(75,139103322202328),(77,1491011),(78,1139534965237276850),(79,11879456808),(80,9150598487584755884152),(81,101717106917416),(82,1013428677709635737),(84,125908041441320),(85,123709689569484),(87,4612068861781056102408),(88,16710533160),(89,9335174023512558182452),(90,123709353566353),(91,8412152194057900466201),(92,1035946675981140174),(93,8322211925),(94,16979525685),(95,100616522227752),(96,117107988783156),(97,1671358),(98,101715093651496),(99,136901613223976),(100,8560118009300832780328),(101,117108257234996),(102,8707894644215846830239),(104,1040457420823248937),(105,117107988668468),(106,1035923583015108649),(107,117655797940248),(110,123159664631832),(112,8052809885368284702762095335383058),(114,14647106643980540108804),(116,99135717629532080812924953),(117,1026915284114505769),(119,9150553418602596302968),(120,116556286443604),(121,1121512861085384728),(122,1071980420131061933),(123,100063611625497),(124,123709488275616),(125,1031448572635545640),(126,123159664861280),(127,126458334470334),(129,959370087005102132),(130,136903963369685),(134,8449622215533712015400),(137,1121522215591608392),(138,123709488275613),(141,8053768245),(142,8449410521610939695156),(143,1017933926738911284),(144,138552828133500),(146,1139532216055480524),(147,75868507869010223863283860),(148,1121513411915284552),(149,125359358738517),(150,138555175993397),(151,1139538264443289764),(152,123709823844567),(155,11474370266437979136041),(157,1013430326977044532),(158,783720903834050612),(160,118761685926023),(162,139104865656952),(163,16711614504),(164,136354945826936),(165,16980287645),(166,12483674284),(168,12819292332),(169,11678351519),(171,1139514621923090484),(172,1139534415280119956),(173,16979845172),(174,7859141735599918260276),(175,959376132037197876),(177,139102986166324),(179,139104932519988),(180,127557309030589),(181,12819202207),(182,12819341489),(183,1499308),(184,9261337509272361509036),(185,3800421132487614603289),(186,136904567431381),(187,1409183),(191,126459138850869),(197,108202661339699891323461673),(219,125905154768936),(221,977398225181523992),(235,11474343244838134538281),(237,125905692565556),(238,125905155432500),(242,909375),(252,29319587400947447055491097),(255,1040455772629557383),(258,1013428127954034847),(262,257510268735388608101024530440),(265,117112150016204),(270,8560118003803140194344),(271,3800421132487614603286),(273,10330568534579856269337),(279,1261030437329993745),(284,130857454665901),(291,9187505487084369928276),(298,12013690932),(303,127008962355252),(313,12282388532),(314,12550823988),(315,14698340511),(320,1139534415078547508),(325,846777896961998900),(326,828760198978109492),(327,846774597487591476),(328,846777896022474804),(330,1031427681042202664),(331,1130504672009945140),(337,712789),(344,855785096552194183),(347,101717107744820),(348,136901614297140),(360,8486511133003174191143),(363,103915459944500),(365,1040450275608510671),(366,139103590383803),(375,139100906020916),(377,828757449729155124),(378,16979959860),(379,139100905775156),(381,8449568153646620778548),(387,138546787024920),(389,127008962699471),(393,963870386418819095),(405,64076868860713881187983385),(422,136903627317300),(424,9150598491986426708088),(425,1139547059529613432),(436,1121520016569065524),(442,1135034664748851407),(446,136904567357624),(452,123157517148214),(460,123709488275654),(462,1044962122311278799),(465,127008962691278),(483,138555176222816),(484,136903559790678),(487,1117020816129425449),(498,1540287703718486089),(499,136904298405940),(502,120960977617050),(503,31133049917325893372657672),(513,126457864577158),(528,136904768413748),(547,15302557821),(548,119687567288493311217205314),(554,117108525670452),(557,1013428677710028960),(559,15436906723),(564,89464311009554755215458329),(568,1892571),(583,959370085729984564),(585,138551150108828),(586,15503843518),(588,136903694426164),(594,1116994424628510761),(596,136903493099572),(605,31133566412661803815411720),(608,201218077605934),(611,972894630654926900),(620,1261048029516054545),(623,986407079945412756),(625,13208332683068834390054),(648,8560329691126360490116),(673,1121520016568869021),(676,963856090553565245),(682,1121520012541624372),(684,828760199582089268),(697,120411020517511),(698,136904567349461),(699,3547447),(702,1135030266232430748),(708,3514649),(711,138552828133473),(712,136904567431321),(715,2029313002488157380616),(716,3481897),(717,89770712068139015456874534),(718,3547433),(728,846777896961876020),(732,3547457),(734,1949923),(742,1022418281489924148),(745,1130522268021588116),(747,1126017567943016582),(749,3514711),(762,1026939476591665204),(769,31133566412661804285370376),(771,1121500773101920308),(773,2040039),(778,139102919524565),(779,83572547723273),(792,7859141735599247138868),(838,139100234694708),(839,104465618534452),(849,1139547057448484916),(853,74961850249135622187843636),(855,13208364209366676987945),(856,959370087072161844),(857,1044961022799355956),(865,136347495702615),(866,123708816744605),(868,255046177048793809618980880415),(870,8412688192238989238404),(871,1044961020786090036),(872,139104865665144),(879,13208364209366677250121),(890,1117012568181407864),(909,824256599485046934),(916,1116972980930379896),(977,1949907),(980,154487222747158),(989,977347095474798616),(1019,123709554892945),(1020,3383655),(1027,9187433413538822389784),(1040,138548666441752),(1044,99135754586083817758990406),(1049,3514697),(1050,1950076232515354632),(1073,1261089811427696662),(1074,1396163716931960863),(1079,8560320698775009263749),(1085,16912228424),(1094,89464347903039054343880729),(1096,6715317487940734992405),(1098,136904298913976),(1102,120411020517574),(1110,123709555335328),(1114,123709488275606),(1138,1135007172124975158),(1140,1135033560404377661),(1154,27808430103891370167140360),(1156,136903627808952),(1160,1261055726500126728),(1165,16711983320),(1170,9150553421901131186296),(1172,16980041887),(1173,136904567431383),(1174,1121515609998917656),(1183,1396146123605008409),(1184,2072783),(1188,66796287786463161051414536),(1195,8412688192243149996164),(1199,138553766740065),(1201,65289927304997658451706002),(1211,16980287693),(1228,16711983288),(1233,116561924366485),(1241,31133418915280303409061913),(1256,1556655),(1261,123709823385745),(1263,2048231),(1266,1265568125979009046),(1267,1695934),(1288,123709823377553),(1289,15503646879),(1290,227061969379350),(1297,123709823361169),(1298,15504023750),(1305,9298190405637694103591),(1319,1433759),(1321,1031444175731146949),(1337,8264843990133075779605),(1345,227053312335894),(1347,136354743648341),(1348,126458870603878),(1350,123155503882264),(1371,1139547610292060348)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2752704 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x1d1c3b0817502fd 0x11e01580630c16 0x18c015804d0259 0x24a429281208057) (w 0x13601580f7001a 0x18606f87a90445 0x104015804d0cf6 0xae08d8047068e)) (q (w 0x279c275823902a1 0xae295802a8083 0x279c004897710f5 0xac07b831104ee) (w 0x196c02f887a808f 0x19e4016844d00b2 0x3dc0158111008e 0x2f42c7402d8236))) (q (q (w 0x4a2016c00d005a 0xb4031802b0a52 0xae295802b0e5e 0x22016c6cd0071) (w 0x2f441040479282 0x1854023404d8056 0x102c48d895f12ee 0x11e2948063009a)) (q (w 0x18c02380690b1d 0x25c0044047801a 0x4b4026c9771282 0xac0238011080e) (w 0x1d1202cc063001a 0x18ec20685291236 0x4402c80630056 0xa8c006802b008e)))) (q (q (q (w 0x36006802b01ae 0x32008c565006d 0xc43ae400d802e 0xc61db80aa8057) (w 0x34201bc43b0249 0x12ac1d884950082 0xf44ef40418746 0x11241f18828807b)) (q (w 0x10240d6805a808f 0x116c044800880b3 0x7a4271405b915a 0x18e006834c80bf) (w 0x34040800d000d 0x22600684a88103 0x294c0a6800d023d 0x97c185807f01f6))) (q (q (w 0x1e0a03fc00d08ba 0x1b204bc0170aea 0x1c04b406d81a6 0x1e0c3688097801a) (w 0x31c4cc4099802e 0x2b604c80ab801a 0x12dc39f842100e9 0x25c04c802f0c16)) (q (w 0x3405680810c92 0x3417782dc80eb 0x26403480748103 0x1acc17f4075812e) (w 0xd60068091006a 0x29204bc0170c8d 0x9d401a40998812 0xa4403a85450c62))))) (q (q (q (q (w 0x31406581b70b9a 0x3bc1f94035801a 0x35c0dd83bf00de 0x128c106406f801a) (w 0xba4027826103d6 0x199c31181890eee 0x2643fb88ad0082 0x102409d80190dea)) (q (w 0x32c03a83050022 0x4600683e10e7a 0x6600681dd10dd 0x3f4027c56500e9) (w 0x4434280a107c2 0x25c01a801700de 0x954060828c8023 0x1b6006806c806b))) (q (q (w 0x5c037c04f0ecd 0x100c0b4848e8133 0x30c0a083990e52 0x6dc048806500fe) (w 0x2641fd806d077e 0x1fe00680170eb6 0x30a01ac00d0069 0x218c14740a18606)) (q (w 0xfb413a82d30312 0x5341a8821313b6 0x141c27684eb021a 0x188c04f83bd0152) (w 0x1cf4541858309b2 0x284008807f01c6 0x26404881b700ca 0xd2032c00d002e)))) (q (q (q (w 0x166423481c9094a 0x279c181829d0b56 0x42c0f581110526 0x50405c80d9124a) (w 0x4441498479116a 0xefc39e80650022 0x13c3b383fb00da 0x227203fc0170eb6)) (q (w 0xec1ec857302be 0x1fc3bb82db06a2 0xefc027876707f6 0xee00680170eb6) (w 0x131c0b8846d0a05 0xe7428885d7006a 0xfc51280d1094a 0x97c25584e70032))) (q (q (w 0x5cc3bb845d0526 0x137c004873d00ca 0xf84227841100ce 0x5c00881110076) (w 0x10200cc00d08aa 0x1ddc00c876707c2 0x194008803b02e6 0x175a00cc0170e7a)) (q (w 0x344252815f052e 0x444149803f144a 0xec0b9877707c2 0x5c39e80650022) (w 0xac2008c00d0032 0x28c064821d02da 0xe200cc00d017e 0x22d403681010212)))))) (q (q (q (q (q (w 0x32c355403b87f6 0x5c00887070c8e 0x24400c403f801a 0xa5401a82fb0e52) (w 0x1c1c13981b70146 0x6600680170022 0x1c1c3ad803b00dd 0x18201ac0170022)) (q (w 0x334342403b868e 0x5bc0ed84d10076 0x1cf401a803f0032 0x4438380290eee) (w 0x15d4008c00d002e 0xa648d80108033 0xa4203804f0ea1 0x4200cc0190022))) (q (q (w 0x37201ac00d0162 0xf8403a8029080e 0x44a014c0110032 0xa403a81730aca) (w 0x2a240088019006a 0x44305807502ea 0x1d40ba83888033 0xd8a00cc0110032)) (q (w 0x1654024820b0036 0xae44cc401b8b82 0x4600680190022 0x3435985130239) (w 0xa600387828033 0xd600b800d0aca 0xc1a014c00d0051 0x159401dc00d000e)))) (q (q (q (w 0x1d3c040807a807f 0x2412020c00d0022 0x1c39f40498652 0x20d42f7404f801a) (w 0x138400c847f014e 0x142c0fc85570cd2 0x5dc36786b30652 0x28cc25185970d0e)) (q (w 0x13c02880070ef2 0x12dc30581a30156 0x122003c00d0082 0x106c44881a300a2) (w 0x4bc17b80c708ee 0x2adc4cc84cd0166 0x1c37c86f70e12 0x12dc01f81110022))) (q (q (w 0x1e2b2800d006a 0xdf2017c0bb005d 0x4431d8807081a 0x5c3a64035801a) (w 0x443a18035007f 0x3416b4035800e 0x126006828c8083 0xa2a027c00d05e5)) (q (w 0x341474061801a 0x19e006845480cb 0x34a036c00d0181 0x34139406f801a) (w 0x1ee00681da80eb 0x156203fc00d05ed 0x340ab4081801a 0x26600682f48123))))) (q (q (q (q (w 0x17d204fc00d02b5 0x3405b40a1801a 0x296006815c8147 0x16c2054c00d0c0d) (w 0x3434640ad801a 0x2de006868e8163 0x4f205cc00d02c5 0x3435140bb801a)) (q (w 0x2fe0068280817b 0x1ac2060c00d02cd 0x3435940c5801a 0x33600685548193) (w 0x4ea067c00d060d 0x3415b40d1801a 0x37600682b881a7 0x32a076c00d07cd))) (q (q (w 0x3401340cb801a 0x3be0068498804f 0x2ca07bc00d0d9d 0x3406340b3801a) (w 0x8e0068022818f 0xda200ac00d0029 0x3403940fb801a 0x36006810280e7)) (q (w 0xea07ec0170ecd 0x252201ac0350a46 0x4bc53980570652 0x2cc028807f08ee) (w 0x13340558733156e 0x12dc00887430222 0x5dc2de80c88077 0x19fc010859680af)))) (q (q (q (w 0x96c44640218222 0x17bc020859d0486 0x94057847f0cc2 0x134407b84e10652) (w 0x840bb805700f6 0x7ac39980510946 0xd401d87690156 0x1d8425b80110e86)) (q (w 0x1c00b87670c16 0xee0638146804b 0x5c02bc5230e99 0xa600b802880f7) (w 0x44495807b1256 0x1a41a94025804a 0x1d02034c0110242 0x293c05d407b8656))) (q (q (w 0x44055805680ff 0x268c00c405780d2 0x44362807f01ee 0x3dc19480ae8033) (w 0x44291807a80ff 0x2bc29180f0815f 0x9400b806900ae 0x88a012c0350022)) (q (w 0x1bec339831313ca 0x54c03f8654806b 0x14401a8a4f0032 0x2ac38086330dee) (w 0x12dc4958591005e 0x1bf400b87070c16 0x1c00880250df2 0x18e4066873c800f))))))) (q (q (q (q (q (q (w 0x961e387828033 0xfa01ac3c90eb5 0x3744cc40118022 0x46003801100af) (w 0x4600885230051 0x1e0088057000d 0xe2008c49301a9 0xe2014c0c5015a)) (q (w 0x1c201cc06d00de 0xa7202bc1050afa 0xfc406c834303ae 0x3aa034c1eb07e6) (w 0x22431c406d8102 0x1c628a895680df 0x180a03fc0170ee1 0x2844b140ab8b36))) (q (q (w 0x2232056c007077e 0x6bc30c82610156 0x100401981eb00a2 0xce3a680f10e5e) (w 0x126003806d0091 0xa2026c4070099 0x182c05482ab0022 0x1fa008c0dd00ea)) (q (w 0x5c0a24029800e 0x2c404e406d819e 0x1ce4a080730012 0x2e203fc47908be) (w 0xde04c8043006e 0x1c3ad807f0f05 0x10e00b8783013e 0x10a039c09f00e5)))) (q (q (q (w 0x10e00b87830002 0x10a03fc56501f9 0x522014c0290a42 0x1d6c0148777011e) (w 0x10e00b86c3002e 0x25423880310079 0xa402187670eee 0x1b2014c03b002e)) (q (w 0x3f4397856500de 0x1eec07786388077 0x6201dc03b0a5a 0x28a00cc03b002e) (w 0x600380290002 0x66399801910f6 0x1d4052830f13a1 0x148439a403b81ba))) (q (q (w 0x1cf4026804b000e 0x663978019002e 0x33a01ec07f019d 0x3f40a280438aca) (w 0x1cc021406d8112 0x190c0f586c901ae 0x18a4323860b08be 0x1b4320863f0c66)) (q (w 0x1fa036c0070052 0x2a3401b80cf0112 0x5c0368037019e 0x24401e406d8032) (w 0x36069800d0112 0x18fc32380c10085 0x360368017001a 0xa400380710091))))) (q (q (q (q (w 0x20c0b08186807b 0x5ac05b80bb00c2 0x9c03b804f021e 0x19c26f803d0006) (w 0x28a001c0070142 0x9e00380290d86 0x9c01ec60b0125 0x1c00c80438146)) (q (w 0x182c16840498052 0x8637e87670042 0xa400c80510092 0x104425280028093) (w 0x28c1f0803d0052 0x1c014814b0222 0x1d441fe80528007 0x1d9c305876102e6))) (q (q (w 0x52c02480030dfa 0x6400680170222 0x401040038052 0x6400b80510092) (w 0x10a000c029001a 0x1d42010c029000e 0x182c02b876102e6 0xdc01086fd0ece)) (q (w 0x6400b80030002 0x1de2000c029001a 0x182c2b280231366 0x1c01480a3004e) (w 0x8606080bc8007 0x24243a880df07dd 0x19fc30580dd0ec2 0x5402880030ece)))) (q (q (q (w 0x42001c0290042 0x8401380118076 0x8e01480030622 0xc4401180110ecd) (w 0x400b80210006 0x60148019001a 0x6c072804707c9 0x17b43fc88330bb6)) (q (w 0x24b410f818b068e 0x1d2401f863b01de 0x7ac3a2849d0e1e 0x1c014801701e2) (w 0xa40b980a28007 0x5c0788003000e 0x91c1f080a28007 0x1d0c00186f901e6))) (q (q (w 0x1c00c8001007e 0x3bc1e740018052 0x5ec0358375000a 0xe401680c30012) (w 0x3e40a0842f0846 0xefc45a80130262 0xa400b80d70376 0x3b431d4003800e)) (q (w 0xba402e4005807e 0x98407383050cce 0x188c34281890366 0xc402d87070f06) (w 0x3b405a805902b2 0xa406580d10812 0x181430b84ba801b 0x2194314807d035e)))))) (q (q (q (q (q (w 0x62c1a385ef0aee 0x191c305864303d6 0x5c00686410c66 0x400c80050006) (w 0x5ba001c0070052 0x1d406580d30102 0xc00280fb012e 0x28542ae40038002)) (q (w 0x5ec061400589ca 0x4c407c80ad085e 0x165a006c8b507f6 0xa40f580510322) (w 0x4e0f283188023 0x16643fc85b50d5e 0x186c130888d0b2a 0x1f42a48189035e))) (q (q (w 0x7ac008867d0a86 0xd43a9802b093a 0x444006875b0df6 0x160a008c0070052) (w 0x74002c117000a 0x38c02881110eee 0x1daa00dc02902e6 0x5cc00d860b0a42)) (q (w 0x1200dc0070052 0x38c0888777003e 0x13e42178452800b 0xc64181855d0186) (w 0x18842c482610b6e 0x23a40c481af022e 0x182c203853100fa 0x9400d808b000a)))) (q (q (q (w 0x113c0718173008a 0x16003802900a2 0x155c3d18391024d 0x1b7c02f84e10982) (w 0x156a00dc029000e 0x3a418183290ba6 0x17b42dc88330632 0x29c2f8801b0bde)) (q (w 0xa4130822f01c2 0x16dc00986de8037 0x6c2c185890ff2 0x19540d7861104c2) (w 0x36c045807d11ca 0x21c38083ef0626 0x1c1c305804d080e 0x3400880050dfe))) (q (q (w 0x26c0288111002e 0x4da002c0070052 0x19ec3d1893f09c2 0x3fc181803300d2) (w 0x182c24e81eb0802 0x3c43a286f900f6 0x64002803f002e 0x1c01480010006)) (q (w 0x9b40358078800b 0x4c407c81b906a2 0x4540b783fb040a 0x352006c02901f6) (w 0x9dc38d80850016 0x894114808d0622 0xd440b786851422 0xfbc1ba80d901be))))) (q (q (q (w 0x1d40288777079e 0x1c01480fb017e 0x46272855c8017 0x288c03280550c45) (w 0x129c03384330082 0x4e00380290ee2 0x9040ff803900c9 0x3d42828009047e)) (q (w 0x199c174831904b6 0x1d44ef850b0026 0x2fc01280fb002a 0x11c401884e5089e) (w 0x16dc008830302a2 0x24442c385890b32 0x1d6c0058a130d0a 0x44407d8017001a))) (q (q (w 0x400c800300a2 0xe0148005002a 0xfc12380dd1129 0x1c00080050006) (w 0x2a1a001c3cd0003 0x160038001002e 0x18c00780a30255 0x1c014800107c2)) (q (w 0x14305845f00e6 0x111c0254009800e 0x24305845f00e6 0x260018007000a) (w 0x140048447005d 0x380030002 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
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
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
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
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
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
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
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
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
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
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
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
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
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
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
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
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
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
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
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
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h32 h44 h58 h64 h100 h111 h120 h122 h123 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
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
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2752704 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z983,Z2255,Z3875⟩,⟨Z344,Z1319,(R (R Z2618 u49 49) u59 59),Z3973⟩,⟨Z554,(R Z1552 u96 96),(R (R u120 Z2907 120) u128 128),Z4058⟩,⟨(R Z773 u111 111),(R u101 Z1933 101),Z3417,Z4159⟩⟩,⟨⟨(R u65 Z65 65),Z1041,Z2348,Z3911⟩,⟨(R u65 Z447 65),Z1368,Z2655,Z3996⟩,⟨Z596,(R u101 (R u65 Z1692 65) 101),(R u58 (R u57 Z2951 57) 58),Z4090⟩,⟨(R u32 Z794 32),(R u101 Z1996 101),Z3525,(R u32 Z794 32)⟩⟩,⟨⟨Z141,(R u85 Z1111 85),Z2375,Z3932⟩,⟨Z495,Z1435,(R u37 (R u21 Z2716 21) 37),Z4017⟩,⟨Z651,Z1763,(R u127 (R u121 Z3144 121) 127),Z4114⟩,⟨(R u85 (R u65 Z862 65) 85),(R u121 Z2096 121),Z3652,(R u85 (R u65 Z862 65) 85)⟩⟩,⟨⟨Z247,(R u32 Z1199 32),Z2541,Z3952⟩,⟨Z521,Z1500,Z2806,(R Z4038 u100 100)⟩,⟨Z707,(R Z1840 u44 44),(R u64 Z3276 64),Z4134⟩,⟨Z932,Z2170,Z3758,Z932⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z1011 u28 28),Z2262,Z3897⟩,⟨Z353,(R Z1336 u122 122),Z2626,Z3981⟩,⟨Z558,(R u127 Z1592 127),(R (R u120 Z2911 120) u128 128),Z4063⟩,⟨Z777,(R u101 Z1938 101),Z3437,Z777⟩⟩,⟨⟨(R u65 Z70 65),(R u85 Z1062 85),Z2361,Z3919⟩,⟨Z460,Z1384,Z2667,Z4000⟩,⟨Z612,Z1712,(R u58 (R u57 Z2955 57) 58),Z4098⟩,⟨Z807,Z2016,Z3574,Z807⟩⟩,⟨⟨Z157,(R u85 Z1156 85),Z2383,Z3938⟩,⟨Z500,(R Z1443 u96 96),(R u101 (R u85 Z2746 85) 101),(R Z4022 u100 100)⟩,⟨(R Z665 u69 69),Z1774,Z3194,Z4118⟩,⟨Z883,(R u121 Z2109 121),Z3661,Z883⟩⟩,⟨⟨Z287,Z1220,Z2580,Z3959⟩,⟨Z532,(R u32 Z1516 32),(R u120 Z2839 120),Z4042⟩,⟨Z719,(R u37 (R Z1888 u5 5) 37),Z3321,Z4139⟩,⟨Z943,(R (R (R Z2194 u41 41) u44 44) u59 59),Z3784,Z943⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1017,(R Z2274 u100 100),Z3902⟩,⟨Z403,(R Z1340 u122 122),(R Z2641 u123 123),Z3985⟩,⟨Z565,(R u127 Z1598 127),(R u121 Z2942 121),Z4082⟩,⟨(R u32 Z783 32),Z1958,Z3465,(R u32 Z783 32)⟩⟩,⟨⟨(R u65 Z115 65),(R u85 (R Z1075 u69 69) 85),Z2367,Z3923⟩,⟨Z473,(R Z1392 u123 123),(R u120 Z2678 120),Z4004⟩,⟨Z617,Z1737,(R (R (R Z3099 u122 122) u123 123) u128 128),(R Z4104 u100 100)⟩,⟨Z814,(R u120 Z2045 120),Z3614,Z814⟩⟩,⟨⟨Z161,(R u85 Z1167 85),(R Z2457 u44 44),Z3943⟩,⟨Z504,(R u85 Z1478 85),(R u120 Z2792 120),Z4026⟩,⟨(R Z670 u69 69),Z1810,(R (R Z3207 u122 122) u128 128),Z4124⟩,⟨Z920,Z2144,Z3708,Z920⟩⟩,⟨⟨Z291,(R Z1229 u96 96),(R Z2589 u122 122),Z3964⟩,⟨Z543,Z1536,(R u127 Z2849 127),Z4048⟩,⟨Z744,(R u101 Z1894 101),Z3327,Z4145⟩,⟨Z968,(R (R Z2217 u111 111) u123 123),Z3821,Z968⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1037,(R Z2325 u111 111),Z3907⟩,⟨(R u65 Z434 65),(R (R (R Z1364 u25 25) u28 28) u59 59),(R Z2646 u123 123),Z3992⟩,⟨(R (R Z591 u28 28) u44 44),(R u32 (R Z1627 u28 28) 32),(R u58 (R u57 Z2947 57) 58),Z4086⟩,⟨(R u32 Z789 32),(R u37 Z1971 37),Z3512,(R u32 Z789 32)⟩⟩,⟨⟨(R u65 Z126 65),(R u85 Z1106 85),Z2371,(R Z3928 u100 100)⟩,⟨Z488,Z1424,(R u120 Z2686 120),Z4011⟩,⟨Z622,Z1758,(R u127 (R u121 Z3132 121) 127),(R Z4108 u100 100)⟩,⟨(R Z824 u96 96),Z2052,Z3619,(R Z824 u96 96)⟩⟩,⟨⟨Z181,Z1180,(R (R Z2486 u111 111) u128 128),Z3948⟩,⟨Z512,(R u85 Z1487 85),Z2796,Z4032⟩,⟨Z697,(R Z1815 u100 100),(R (R u127 (R Z3259 u123 123) 127) u128 128),Z4128⟩,⟨Z926,(R Z2166 u122 122),Z3721,Z926⟩⟩,⟨⟨Z333,(R u121 Z1274 121),Z2594,(R Z3969 u100 100)⟩,⟨Z547,Z1546,(R u120 Z2891 120),Z4054⟩,⟨Z753,(R u101 (R Z1904 u69 69) 101),Z3341,Z4152⟩,⟨Z972,(R (R Z2222 u111 111) u123 123),Z3830,Z972⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z985,Z2256,Z3881⟩,⟨Z346,Z1325,(R Z2619 u59 59),Z3974⟩,⟨Z555,Z1553,(R u120 Z2908 120),Z4059⟩,⟨(R Z774 u111 111),(R u101 Z1934 101),Z3432,Z4165⟩⟩,⟨⟨(R u65 Z67 65),(R u21 (R Z1059 u5 5) 21),Z2356,Z3915⟩,⟨(R u65 Z449 65),Z1372,Z2657,Z3997⟩,⟨Z597,(R u101 (R u65 Z1698 65) 101),(R u58 (R u57 Z2952 57) 58),Z4092⟩,⟨(R u32 Z796 32),(R u101 Z2000 101),Z3564,(R u32 Z796 32)⟩⟩,⟨⟨Z149,Z1128,Z2377,Z3933⟩,⟨Z497,Z1436,(R u101 (R u85 Z2736 85) 101),Z4018⟩,⟨Z654,Z1765,(R u121 Z3150 121),Z4115⟩,⟨(R u85 (R u65 Z868 65) 85),(R u121 Z2100 121),Z3656,(R u85 (R u65 Z868 65) 85)⟩⟩,⟨⟨(R Z270 u5 5),Z1214,(R Z2564 u49 49),Z3953⟩,⟨Z522,(R u32 Z1512 32),(R (R Z2830 u56 56) u63 63),Z4039⟩,⟨Z710,(R Z1842 u44 44),(R u64 (R u32 Z3277 32) 64),Z4135⟩,⟨Z933,Z2188,Z3763,Z933⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z1013 u28 28),Z2265,Z3898⟩,⟨Z378,(R Z1337 u122 122),Z2630,Z3982⟩,⟨Z559,(R u127 Z1595 127),(R u121 Z2939 121),(R Z4079 u100 100)⟩,⟨Z778,(R u101 Z1939 101),Z3439,Z778⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1065 85),Z2362,Z3920⟩,⟨Z470,(R Z1389 u123 123),(R u120 Z2674 120),Z4001⟩,⟨Z613,Z1724,(R u58 (R u57 Z2956 57) 58),Z4099⟩,⟨Z808,Z2022,Z3577,Z808⟩⟩,⟨⟨Z158,(R u85 Z1157 85),Z2387,Z3940⟩,⟨Z501,(R Z1445 u96 96),Z2753,Z4023⟩,⟨(R Z666 u69 69),Z1785,Z3204,Z4119⟩,⟨Z894,Z2112,Z3665,Z894⟩⟩,⟨⟨Z288,(R u120 Z1221 120),Z2583,Z3961⟩,⟨Z539,Z1517,(R u127 (R u120 Z2840 120) 127),Z4043⟩,⟨Z720,(R u101 Z1889 101),Z3322,Z4141⟩,⟨Z945,(R (R Z2195 u44 44) u59 59),Z3789,Z945⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1020,(R u101 Z2311 101),Z3904⟩,⟨Z404,Z1341,(R Z2642 u123 123),Z3986⟩,⟨(R (R Z588 u28 28) u44 44),(R u127 Z1599 127),(R u121 Z2943 121),Z4083⟩,⟨Z784,(R u37 Z1959 37),Z3467,Z784⟩⟩,⟨⟨(R u65 Z116 65),(R u85 Z1103 85),Z2368,Z3924⟩,⟨Z475,(R Z1393 u123 123),(R u120 Z2680 120),Z4006⟩,⟨Z618,Z1755,(R (R (R Z3100 u122 122) u123 123) u128 128),(R Z4105 u100 100)⟩,⟨Z816,Z2046,Z3616,Z816⟩⟩,⟨⟨Z173,(R u85 Z1168 85),(R (R Z2482 u111 111) u128 128),Z3944⟩,⟨Z505,(R u85 Z1481 85),(R u120 Z2793 120),Z4027⟩,⟨Z671,Z1811,(R (R Z3210 u122 122) u128 128),Z4125⟩,⟨Z922,Z2154,Z3715,Z922⟩⟩,⟨⟨Z293,(R u121 Z1265 121),(R Z2591 u122 122),Z3965⟩,⟨Z544,Z1543,(R u127 Z2850 127),Z4051⟩,⟨Z747,(R u101 Z1895 101),Z3328,Z4146⟩,⟨Z969,(R (R Z2219 u111 111) u123 123),Z3823,Z969⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1038,Z2329,Z3908⟩,⟨(R u65 Z437 65),(R (R (R Z1365 u25 25) u28 28) u59 59),Z2647,(R Z3993 u100 100)⟩,⟨Z592,Z1659,(R u58 (R u57 Z2948 57) 58),Z4087⟩,⟨Z790,(R u101 Z1985 101),Z3514,Z790⟩⟩,⟨⟨(R u65 Z128 65),(R u85 Z1107 85),Z2372,Z3929⟩,⟨Z489,Z1429,Z2688,Z4012⟩,⟨Z645,(R Z1760 u100 100),(R u121 Z3137 121),(R Z4109 u100 100)⟩,⟨Z830,(R u120 Z2053 120),Z3620,Z830⟩⟩,⟨⟨Z184,Z1182,(R Z2487 u128 128),(R Z3949 u100 100)⟩,⟨Z516,(R u85 Z1490 85),Z2797,Z4034⟩,⟨Z698,Z1828,(R (R u127 (R (R Z3260 u111 111) u123 123) 127) u128 128),Z4130⟩,⟨Z927,(R Z2167 u122 122),Z3722,Z927⟩⟩,⟨⟨Z334,Z1282,Z2613,Z3970⟩,⟨Z548,(R Z1547 u96 96),(R u120 Z2892 120),Z4055⟩,⟨Z756,Z1905,Z3372,Z4156⟩,⟨Z979,Z2250,Z3854,Z979⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z988,Z2259,Z3895⟩,⟨(R Z349 u69 69),Z1326,(R (R Z2620 u49 49) u59 59),Z3978⟩,⟨Z556,(R u32 Z1559 32),(R (R u120 Z2909 120) u128 128),Z4060⟩,⟨(R Z775 u111 111),(R u101 Z1936 101),Z3433,(R Z775 u111 111)⟩⟩,⟨⟨(R u65 Z68 65),(R u85 Z1060 85),Z2358,Z3916⟩,⟨(R u65 Z450 65),Z1373,Z2661,Z3998⟩,⟨Z600,(R u101 (R u65 Z1703 65) 101),(R u58 (R u57 Z2953 57) 58),Z4093⟩,⟨(R u32 Z797 32),(R Z2009 u111 111),Z3569,(R u32 Z797 32)⟩⟩,⟨⟨Z150,Z1129,Z2379,Z3935⟩,⟨Z498,Z1440,(R u101 (R u85 Z2742 85) 101),Z4020⟩,⟨Z656,Z1771,Z3158,Z4116⟩,⟨(R u85 (R u65 Z873 65) 85),(R u121 Z2102 121),Z3658,(R u85 (R u65 Z873 65) 85)⟩⟩,⟨⟨Z284,(R u120 Z1215 120),Z2570,Z3954⟩,⟨Z528,(R u32 Z1513 32),(R u127 (R u120 Z2837 120) 127),Z4040⟩,⟨Z713,(R Z1843 u44 44),(R u64 (R u32 Z3280 32) 64),Z4136⟩,⟨Z934,(R (R (R Z2191 u41 41) u44 44) u59 59),Z3764,Z934⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z1014 u28 28),Z2268,Z3899⟩,⟨Z400,(R Z1338 u122 122),Z2636,Z3983⟩,⟨Z560,Z1596,(R u121 Z2940 121),(R Z4080 u100 100)⟩,⟨(R u32 Z780 32),(R u101 Z1940 101),Z3452,(R u32 Z780 32)⟩⟩,⟨⟨Z88,(R u85 Z1066 85),Z2365,Z3921⟩,⟨Z471,(R Z1390 u123 123),Z2675,Z4002⟩,⟨Z614,Z1726,Z3052,Z4100⟩,⟨Z810,Z2029,Z3578,Z810⟩⟩,⟨⟨Z159,(R u85 Z1159 85),Z2389,Z3941⟩,⟨Z502,(R Z1446 u96 96),(R u120 Z2790 120),Z4024⟩,⟨(R Z668 u69 69),Z1808,(R (R Z3205 u122 122) u128 128),Z4121⟩,⟨Z897,Z2117,Z3670,Z897⟩⟩,⟨⟨Z289,(R u120 Z1224 120),Z2586,Z3962⟩,⟨Z541,Z1532,(R u127 (R u120 Z2841 120) 127),Z4044⟩,⟨Z723,(R u101 Z1890 101),Z3323,Z4142⟩,⟨Z954,(R (R Z2196 u41 41) u59 59),Z3791,Z954⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1026,(R u101 Z2320 101),Z3905⟩,⟨Z405,Z1358,(R Z2644 u123 123),Z3990⟩,⟨(R (R Z589 u28 28) u44 44),(R Z1600 u96 96),(R u121 Z2944 121),Z4084⟩,⟨(R u32 Z785 32),(R u37 Z1960 37),Z3508,(R u32 Z785 32)⟩⟩,⟨⟨(R u65 Z117 65),(R u85 Z1104 85),Z2369,Z3926⟩,⟨Z478,Z1422,Z2682,Z4007⟩,⟨Z619,Z1756,(R (R (R Z3101 u122 122) u123 123) u128 128),(R Z4106 u100 100)⟩,⟨Z818,(R u120 Z2047 120),Z3617,Z818⟩⟩,⟨⟨Z175,(R u85 Z1170 85),(R (R Z2484 u111 111) u128 128),Z3945⟩,⟨Z506,(R u85 Z1482 85),(R u120 Z2794 120),Z4028⟩,⟨Z677,(R Z1813 u100 100),(R u127 Z3252 127),Z4126⟩,⟨Z923,Z2156,Z3716,Z923⟩⟩,⟨⟨(R Z323 u5 5),(R u121 Z1268 121),(R Z2592 u122 122),Z3967⟩,⟨Z545,Z1544,(R u127 Z2852 127),Z4052⟩,⟨Z749,(R u101 Z1896 101),Z3335,Z4148⟩,⟨Z970,(R Z2220 u123 123),Z3824,Z970⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1039,Z2339,Z3909⟩,⟨(R u65 Z441 65),(R (R Z1366 u28 28) u59 59),Z2650,(R Z3994 u100 100)⟩,⟨Z594,(R u37 (R u1 Z1666 1) 37),(R u58 (R u57 Z2949 57) 58),Z4088⟩,⟨(R u32 Z791 32),(R u101 Z1987 101),Z3515,(R u32 Z791 32)⟩⟩,⟨⟨(R u65 Z129 65),(R u85 Z1108 85),Z2373,Z3930⟩,⟨Z491,Z1430,(R u120 Z2691 120),Z4013⟩,⟨Z647,(R Z1761 u100 100),(R u121 Z3138 121),(R Z4111 u100 100)⟩,⟨(R u21 (R u1 Z836 1) 21),(R u120 Z2057 120),Z3635,(R u21 (R u1 Z836 1) 21)⟩⟩,⟨⟨(R Z190 u100 100),(R u32 Z1187 32),(R u121 Z2516 121),Z3950⟩,⟨Z518,(R u85 Z1493 85),Z2798,Z4036⟩,⟨Z700,Z1837,(R (R u127 (R (R Z3262 u111 111) u123 123) 127) u128 128),Z4131⟩,⟨Z929,(R Z2168 u122 122),Z3724,Z929⟩⟩,⟨⟨Z335,Z1288,(R (R Z2615 u49 49) u59 59),Z3971⟩,⟨Z550,(R Z1549 u96 96),(R u120 Z2897 120),Z4056⟩,⟨Z762,(R u37 Z1906 37),Z3388,Z4157⟩,⟨Z980,Z2252,Z3861,Z980⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z989,Z2261,Z3896⟩,⟨(R Z352 u69 69),Z1331,Z2623,Z3979⟩,⟨Z557,Z1591,(R (R u120 Z2910 120) u128 128),Z4062⟩,⟨(R Z776 u111 111),(R u101 Z1937 101),Z3436,(R Z776 u111 111)⟩⟩,⟨⟨(R u65 Z69 65),(R u85 Z1061 85),Z2359,Z3918⟩,⟨Z459,Z1375,Z2663,Z3999⟩,⟨Z603,(R u101 (R u65 Z1704 65) 101),(R u58 (R u57 Z2954 57) 58),Z4097⟩,⟨Z805,Z2011,Z3572,Z805⟩⟩,⟨⟨Z155,(R u21 Z1145 21),Z2380,Z3937⟩,⟨Z499,(R Z1441 u96 96),(R u101 (R u85 Z2745 85) 101),Z4021⟩,⟨Z657,Z1773,Z3193,Z4117⟩,⟨(R u85 (R u65 Z875 65) 85),(R u121 Z2106 121),Z3660,(R u85 (R u65 Z875 65) 85)⟩⟩,⟨⟨Z286,(R u120 Z1218 120),Z2579,Z3958⟩,⟨Z531,(R u32 Z1514 32),(R u120 Z2838 120),Z4041⟩,⟨Z718,(R Z1844 u44 44),(R u64 (R u32 Z3283 32) 64),Z4138⟩,⟨Z936,(R (R (R Z2193 u41 41) u44 44) u59 59),Z3776,Z936⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z1015 u28 28),(R Z2271 u100 100),Z3901⟩,⟨Z401,(R Z1339 u122 122),Z2639,Z3984⟩,⟨Z562,(R u127 Z1597 127),(R u121 Z2941 121),Z4081⟩,⟨Z781,Z1957,Z3458,Z781⟩⟩,⟨⟨(R u1 Z101 1),(R u85 Z1069 85),Z2366,Z3922⟩,⟨Z472,(R Z1391 u123 123),Z2677,Z4003⟩,⟨Z616,Z1728,Z3098,(R Z4103 u100 100)⟩,⟨Z812,(R Z2035 u56 56),Z3579,Z812⟩⟩,⟨⟨Z160,(R u85 Z1166 85),Z2435,Z3942⟩,⟨Z503,(R u85 Z1475 85),(R u120 Z2791 120),Z4025⟩,⟨(R Z669 u69 69),Z1809,(R (R Z3206 u122 122) u128 128),Z4122⟩,⟨Z898,(R (R Z2139 u41 41) u44 44),Z3689,Z898⟩⟩,⟨⟨Z290,(R u120 Z1227 120),(R Z2588 u122 122),Z3963⟩,⟨Z542,Z1533,(R u120 Z2842 120),Z4047⟩,⟨Z724,(R u101 Z1891 101),Z3325,Z4143⟩,⟨Z967,Z2205,Z3792,Z967⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1036,(R u101 Z2322 101),(R Z3906 u100 100)⟩,⟨(R u1 Z411 1),(R (R (R Z1363 u25 25) u28 28) u59 59),(R Z2645 u123 123),Z3991⟩,⟨(R (R Z590 u28 28) u44 44),(R u64 (R u32 Z1615 32) 64),(R (R (R u121 Z2945 121) u122 122) u123 123),Z4085⟩,⟨(R u32 Z787 32),(R u37 Z1961 37),Z3510,(R u32 Z787 32)⟩⟩,⟨⟨(R u65 Z125 65),(R u85 Z1105 85),Z2370,Z3927⟩,⟨Z484,Z1423,(R u120 Z2684 120),Z4008⟩,⟨Z621,Z1757,(R (R Z3104 u122 122) u128 128),(R Z4107 u100 100)⟩,⟨Z821,(R u120 Z2051 120),Z3618,Z821⟩⟩,⟨⟨Z178,(R u85 Z1171 85),(R (R Z2485 u111 111) u128 128),Z3947⟩,⟨Z507,(R u85 Z1484 85),(R u120 Z2795 120),Z4031⟩,⟨Z694,(R Z1814 u100 100),(R (R u127 (R (R Z3258 u111 111) u123 123) 127) u128 128),Z4127⟩,⟨Z924,(R Z2164 u122 122),Z3718,Z924⟩⟩,⟨⟨Z331,(R u121 Z1271 121),(R Z2593 u122 122),Z3968⟩,⟨Z546,Z1545,(R u120 Z2886 120),(R Z4053 u100 100)⟩,⟨Z751,(R u101 Z1898 101),Z3339,Z4151⟩,⟨Z971,(R (R Z2221 u111 111) u123 123),Z3825,Z971⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1040,Z2342,Z3910⟩,⟨(R u65 Z443 65),(R (R Z1367 u25 25) u59 59),Z2651,Z3995⟩,⟨Z595,(R u37 (R u1 Z1672 1) 37),(R u58 (R u57 Z2950 57) 58),Z4089⟩,⟨(R u32 Z793 32),(R u101 Z1988 101),Z3524,(R u32 Z793 32)⟩⟩,⟨⟨(R u65 Z130 65),(R u85 Z1109 85),Z2374,Z3931⟩,⟨Z492,Z1434,(R Z2697 u100 100),Z4014⟩,⟨Z648,(R Z1762 u100 100),(R u127 (R u121 Z3143 121) 127),(R Z4112 u100 100)⟩,⟨(R u21 (R u1 Z842 1) 21),(R u121 Z2093 121),Z3641,(R u21 (R u1 Z842 1) 21)⟩⟩,⟨⟨(R Z191 u100 100),(R u32 Z1193 32),Z2537,Z3951⟩,⟨Z519,Z1496,Z2804,Z4037⟩,⟨Z703,(R Z1839 u44 44),(R u127 (R (R Z3263 u111 111) u123 123) 127),Z4133⟩,⟨Z930,(R Z2169 u122 122),Z3756,Z930⟩⟩,⟨⟨Z336,(R (R Z1309 u25 25) u28 28),(R (R Z2616 u49 49) u59 59),Z3972⟩,⟨Z551,(R Z1550 u96 96),(R (R u120 Z2906 120) u128 128),Z4057⟩,⟨(R Z772 u111 111),(R u101 Z1932 101),Z3395,Z4158⟩,⟨Z982,Z2253,Z3866,Z982⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
