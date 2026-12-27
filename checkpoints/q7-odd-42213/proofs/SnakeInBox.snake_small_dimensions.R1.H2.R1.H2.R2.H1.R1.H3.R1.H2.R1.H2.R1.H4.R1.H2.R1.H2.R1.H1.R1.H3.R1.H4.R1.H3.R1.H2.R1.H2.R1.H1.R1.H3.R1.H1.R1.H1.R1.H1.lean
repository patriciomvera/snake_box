import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s2751072 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 125353990062096) (lf 57349) (lf 57349)) (lf 725166411895472272) (lf 55531042054213) (lf 16980484325)) (node (node (lf 110511187370117) (lf 13422362659) (lf 110511187370117) (lf 110511187370117)) (lf 101716705222793) (lf 1053962173398220994) (lf 16980353213)) (node (node (lf 17044108140563) (lf 15436636262) (lf 17044108140563) (lf 17044108140563)) (lf 11879702673) (lf 118761685827734) (lf 3506473)) (node (lf 10404369013426501156891) (lf 1548349) (lf 6913040483) (lf 3244381))) (node (node (node (lf 4630814725) (lf 116558433779736) (lf 4630814725) (lf 4630814725)) (lf 55528894275589) (lf 1630279) (lf 17114718383)) (node (node (lf 112710479126669) (lf 16912769148) (lf 112710479126669) (lf 112710479126669)) (lf 1532079) (lf 6376005711) (lf 3195139)) (node (node (lf 87421443301523) (lf 117661971955796) (lf 87421443301523) (lf 87421443301523)) (lf 169328347856932) (lf 14564270233) (lf 3522869)) (node (lf 10478020867438799962124) (lf 103916399665309) (lf 13208364209916567142438) (lf 3359079))) (node (node (node (lf 79187223900077411688054791) (lf 109961632350236) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 56628003282983) (lf 8486430125394151096454) (lf 1007715)) (node (node (lf 26939175837705) (lf 100067638165556) (lf 26939175837705) (lf 26939175837705)) (lf 12684992677) (lf 14027448521) (lf 3178765)) (node (node (lf 6715326495144419672198) (lf 15772450916) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 101717107859607) (lf 68725718556701) (lf 3227973)) (node (lf 86441664369572614550798350) (lf 4228243487) (lf 57731273269289) (lf 3539315))) (node (node (node (lf 40133852209157) (lf 116558836432926) (lf 40133852209157) (lf 40133852209157)) (lf 8486285992611741450374) (lf 8560226109437932765320) (lf 16712016057)) (node (node (lf 10403111059) (lf 117659958689846) (lf 10403111059) (lf 10403111059)) (lf 12819226791) (lf 22817767509) (lf 3490077)) (node (node (lf 101715631349911) (lf 139654889193596) (lf 101715631349911) (lf 101715631349911)) (lf 136901614182553) (lf 52232909938719) (lf 3293515)) (node (lf 18144022437905) (lf 4228358177) (lf 128108474212521) (lf 3441021)))) (node (node (node (node (lf 1204357) (lf 138548129792016) (lf 1204357) (lf 1204357)) (lf 417827) (lf 97926090784102505085681668) (lf 16980484269)) (node (node (lf 110512261177481) (lf 14362001443) (lf 110512261177481) (lf 110512261177481)) (lf 8560118005452542083208) (lf 7315496973) (lf 2089198)) (node (node (lf 30238650343447) (lf 16912449603) (lf 30238650343447) (lf 30238650343447)) (lf 11879653521) (lf 136903762043093) (lf 3309867)) (node (lf 120407194837147) (lf 33539064504349) (lf 57731139018789) (lf 3162463))) (node (node (node (lf 13221568645) (lf 10201423896) (lf 13221568645) (lf 13221568645)) (lf 99517413531813) (lf 47833655336967) (lf 16040960209)) (node (node (lf 918828892453732493) (lf 100066832859176) (lf 918828892453732493) (lf 918828892453732493)) (lf 3288703013) (lf 5302181903) (lf 3293443)) (node (node (lf 100615985504407) (lf 15772319828) (lf 100615985504407) (lf 100615985504407)) (lf 12148056213) (lf 1794139) (lf 3506487)) (node (lf 121506840682651) (lf 851282596235411612) (lf 131407143297191) (lf 3506535))) (node (node (node (lf 13355786375) (lf 126454307012636) (lf 13355786375) (lf 13355786375)) (lf 56628540203047) (lf 40136939708425) (lf 2072825)) (node (node (lf 97317584773257) (lf 116560312827956) (lf 97317584773257) (lf 97317584773257)) (lf 15906218125) (lf 14027448465) (lf 3358995)) (node (node (lf 7896026205551489900678) (lf 15435915366) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 104465954168982) (lf 14832853149) (lf 3227975)) (node (lf 87421577519247) (lf 69823216705591) (lf 66527500509225) (lf 3424633))) (node (node (node (lf 40134926082057) (lf 10604077086) (lf 40134926082057) (lf 40134926082057)) (lf 22542605918217) (lf 647245) (lf 8389615707)) (node (node (lf 117108257235091) (lf 136351656640566) (lf 117108257235091) (lf 117108257235091)) (lf 16040583343) (lf 121510330671253) (lf 3178789)) (node (lf 119307817394325) (lf 1116994424628641944) (lf 69825364353055) (lf 3391829)) (node (lf 2214830105) (lf 499761) (lf 136904835670185) (lf 83572547584016)))) (node (node (node (node (lf 1335431) (lf 10200834072) (lf 1335431) (lf 1335431)) (lf 1351717) (lf 125908377215173) (lf 69826438291535)) (node (node (lf 15944059559941) (lf 15435874339) (lf 15944059559941) (lf 15944059559941)) (lf 483373) (lf 14832738501) (lf 17114710206)) (node (node (lf 47832447000599) (lf 116561655005256) (lf 47832447000599) (lf 47832447000599)) (lf 3557187603) (lf 136903762043081) (lf 3522863)) (node (lf 120409073901723) (lf 8389107765) (lf 13134550210374361710628) (lf 3162467))) (node (node (node (lf 7231862348606289805445) (lf 86871887822876) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 125906229469349) (lf 118211393167559) (lf 15906709713)) (node (node (lf 87420906365063) (lf 116559507521576) (lf 87420906365063) (lf 87420906365063)) (lf 3020201997) (lf 16040730831) (lf 3514795)) (node (node (lf 118209782161559) (lf 125358687682646) (lf 118209782161559) (lf 118209782161559)) (lf 30239992635415) (lf 12765696389844770185242) (lf 3375425)) (node (lf 6936696433977169445004) (lf 1135011022027194524) (lf 127558852591782) (lf 3342701))) (node (node (node (lf 11208417415) (lf 139648446742556) (lf 11208417415) (lf 11208417415)) (lf 88859811120682653817520134) (lf 12101532526851584983048) (lf 2072805)) (node (node (lf 7674638256168252850316) (lf 12080472116) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 7449485359) (lf 14027432081) (lf 3408153)) (node (node (lf 1261025489527685128) (lf 16643981419) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 101717107974297) (lf 16980353237) (lf 3424585)) (node (lf 720663361889681550) (lf 140200551866551) (lf 15638257865) (lf 3539321))) (node (node (node (lf 84122371432583) (lf 11274616867) (lf 84122371432583) (lf 84122371432583)) (lf 10920940888539839889416) (lf 12175328519692063703106) (lf 114248139091603012690067514)) (node (node (lf 117108525703317) (lf 13423370312) (lf 117108525703317) (lf 117108525703317)) (lf 26941189333009) (lf 188022797295686) (lf 3211559)) (node (lf 7969822190145161576596) (lf 8254890043) (lf 14832771233) (lf 3539285)) (node (lf 88521357631633) (lf 1597507) (lf 876643) (lf 92368640737296)))) (node (node (node (node (lf 873787397950718084) (lf 100065759117336) (lf 873787397950718084) (lf 873787397950718084)) (lf 55528894308389) (lf 7822338331541218279556) (lf 17114718439)) (node (node (lf 9887797121271134789636) (lf 1925283) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 1433773) (lf 15906480269) (lf 1024121)) (node (node (lf 47832447049751) (lf 13422649416) (lf 47832447049751) (lf 47832447049751)) (lf 92484965266054652776169490) (lf 16711885013) (lf 3391797)) (node (lf 981886983818403986) (lf 33538661785629) (lf 57731273252903) (lf 3391845))) (node (node (node (lf 4764852231) (lf 98966515908636) (lf 4764852231) (lf 4764852231)) (lf 125906229436549) (lf 127007083520135) (lf 1071986469257216176)) (node (node (lf 113810124955783) (lf 11275165736) (lf 113810124955783) (lf 113810124955783)) (lf 90673421238059478307602444) (lf 1071971074416623758) (lf 3178761)) (node (node (lf 100615985488007) (lf 138552827412566) (lf 100615985488007) (lf 100615985488007)) (lf 1396149973036613654) (lf 68725718605909) (lf 3506497)) (node (lf 8117414157133615890572) (lf 8523341883) (lf 57731273498697) (lf 3482023))) (node (node (node (lf 22541666164743) (lf 100066161770526) (lf 22541666164743) (lf 22541666164743)) (lf 127005875314855) (lf 114912455598217) (lf 1876149)) (node (node (lf 3422740499) (lf 12214362166) (lf 3422740499) (lf 3422740499)) (lf 91277957943850287122137102) (lf 14027399313) (lf 3244315)) (node (node (lf 153933775577096) (lf 17046683755) (lf 153933775577096) (lf 153933775577096)) (lf 136901614297241) (lf 16980353181) (lf 3162443)) (node (lf 1318945) (lf 140200551833759) (lf 128108608430249) (lf 3309947))) (node (node (node (lf 110512261111943) (lf 12214255651) (lf 110512261111943) (lf 110512261111943)) (lf 101716705222823) (lf 1695939) (lf 8389501021)) (node (node (lf 99516339626117) (lf 14362894422) (lf 99516339626117) (lf 99516339626117)) (lf 3288702993) (lf 119311441649815) (lf 3375401)) (node (lf 1269787) (lf 12819341499) (lf 14765719712) (lf 3490135)) (node (lf 88521223381137) (lf 1614019) (lf 1941613) (lf 13087408144))))) (node (node (node (node (node (lf 155655) (lf 126453501706256) (lf 155655) (lf 155655)) (lf 1335331) (lf 46734143692805) (lf 15906676941)) (node (node (lf 110512261111941) (lf 13423108168) (lf 110512261111941) (lf 110512261111941)) (lf 6789194545579406164104) (lf 6241755205) (lf 139104060407996)) (node (node (lf 30238247673875) (lf 1925187) (lf 30238247673875) (lf 30238247673875)) (lf 97318390276241) (lf 118761685827734) (lf 3522857)) (node (lf 10404369013426501148690) (lf 4094124085) (lf 106993846205060452603936802) (lf 3277149))) (node (node (node (lf 9463472261) (lf 117657945423896) (lf 9463472261) (lf 9463472261)) (lf 88253503491431971867082756) (lf 47834058006599) (lf 140203773452495)) (node (node (lf 112710479093893) (lf 17046683683) (lf 112710479093893) (lf 112710479093893)) (lf 1532067) (lf 7449747535) (lf 3227907)) (node (node (lf 100615582834835) (lf 125358553464916) (lf 100615582834835) (lf 100615582834835)) (lf 1387141674136125476) (lf 16711884953) (lf 3359031)) (node (lf 10478164998020239958042) (lf 139100906021021) (lf 13208364209366475784230) (lf 3408231))) (node (node (node (lf 9597689991) (lf 116558702215196) (lf 9597689991) (lf 9597689991)) (lf 30239321546759) (lf 8486466154191170060422) (lf 1007667)) (node (node (lf 82209907356971112272592904) (lf 12080144436) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 15906218149) (lf 114912858284177) (lf 3244301)) (node (node (lf 7895918115861830975622) (lf 136354743648356) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 105015642742935) (lf 12839492372788972978204) (lf 3260741)) (node (lf 88521357615255) (lf 8523341871) (lf 66527500738633) (lf 3252619))) (node (node (node (lf 22541666230281) (lf 117658348077086) (lf 22541666230281) (lf 22541666230281)) (lf 8486322024707295297670) (lf 8560262138234951729288) (lf 16711884985)) (node (node (lf 84672462880915) (lf 125356540198966) (lf 84672462880915) (lf 84672462880915)) (lf 11745419407) (lf 22817710148) (lf 3522845)) (node (lf 119307280507017) (lf 833265998702641304) (lf 69825364418639) (lf 3342667)) (node (lf 2214846489) (lf 516157) (lf 16712016073) (lf 3359103)))) (node (node (node (node (lf 1335429) (lf 139647641436176) (lf 1335429) (lf 1335429)) (lf 811043) (lf 97926681079912863791333380) (lf 15906480301)) (node (node (lf 110512261243017) (lf 14362632278) (lf 110512261243017) (lf 110512261243017)) (lf 8560118009301034123400) (lf 14027432133) (lf 17114710206)) (node (node (lf 47830836387863) (lf 16913031292) (lf 47830836387863) (lf 47830836387863)) (lf 797232803100295312) (lf 14564384969) (lf 3326251)) (node (lf 120407060603027) (lf 68723570860085) (lf 59930162274341) (lf 3211615))) (node (node (node (lf 13221601413) (lf 136349643374616) (lf 13221601413) (lf 13221601413)) (lf 95119098552453) (lf 56630687948871) (lf 16040960177)) (node (node (lf 918828892453707908) (lf 11274838056) (lf 918828892453707908) (lf 918828892453707908)) (lf 3288702989) (lf 7449862223) (lf 3326211)) (node (node (lf 118208171548823) (lf 136353669906516) (lf 118208171548823) (lf 118208171548823)) (lf 846777897163456660) (lf 6376104027) (lf 3522871)) (node (lf 121506572230805) (lf 1135011022429913260) (lf 130857454854342) (lf 3539303))) (node (node (node (lf 10134610055) (lf 10469859356) (lf 10134610055) (lf 10134610055)) (lf 56628540137479) (lf 57729259986953) (lf 2040037)) (node (node (lf 6493974569610265067656) (lf 117659824472116) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 8707709976289488437388) (lf 14027432137) (lf 3490067)) (node (node (lf 1253401) (lf 136354877866086) (lf 1253401) (lf 1253401)) (lf 101167352037526) (lf 121510733455517) (lf 3342663)) (node (lf 105014032031895) (lf 69823216672815) (lf 15638257893) (lf 3449251))) (node (node (node (lf 79791760533807327459983364) (lf 136350046027806) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 26940786647049) (lf 745551) (lf 8389615675)) (node (node (lf 99516339626131) (lf 138550679928886) (lf 99516339626131) (lf 99516339626131)) (lf 16040452239) (lf 990910679573102740) (lf 3227941)) (node (lf 119307280490633) (lf 1116994424494424216) (lf 12913288357382577569822) (lf 3424597)) (node (lf 2214830097) (lf 499745) (lf 9150634525732254580904) (lf 85771570872336)))) (node (node (node (node (lf 1597575) (lf 10939990040) (lf 1597575) (lf 1597575)) (lf 29140078370853) (lf 117111478853765) (lf 69826438291503)) (node (node (lf 24740957921293) (lf 15436374118) (lf 24740957921293) (lf 24740957921293)) (lf 483375) (lf 15906480325) (lf 8523849849)) (node (node (lf 47830836371475) (lf 117661166649416) (lf 47830836371475) (lf 47830836371475)) (lf 3959873587) (lf 119311441666201) (lf 3277107)) (node (lf 837756402579759250) (lf 4094009373) (lf 13134568226422339960868) (lf 3309923))) (node (node (node (lf 1543577607) (lf 10469269532) (lf 1543577607) (lf 1543577607)) (lf 125905424130181) (lf 127007486189767) (lf 15906513073)) (node (node (lf 113809185431687) (lf 117659019165736) (lf 113809185431687) (lf 113809185431687)) (lf 7315234853) (lf 16040714439) (lf 3547567)) (node (node (lf 100615985488019) (lf 126458199326806) (lf 100615985488019) (lf 100615985488019)) (lf 1396149973036711974) (lf 14832853147) (lf 3408193)) (node (lf 8117288054694580748428) (lf 1564735) (lf 1071984270166769830) (lf 3211631))) (node (node (node (lf 13355901063) (lf 10940039198) (lf 13355901063) (lf 13355901063)) (lf 88859811120685952352403462) (lf 12101532530700077023240) (lf 2072789)) (node (node (lf 7674638256168252850312) (lf 136351522422836) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 4228243495) (lf 14027432081) (lf 3473689)) (node (node (lf 153933775577110) (lf 16644923512) (lf 153933775577110) (lf 153933775577110)) (lf 136901614297269) (lf 14832803997) (lf 3457353)) (node (lf 855771900802187414) (lf 140200551866527) (lf 15638257833) (lf 3187075))) (node (node (node (lf 110510650499207) (lf 11275624488) (lf 110510650499207) (lf 110510650499207)) (lf 10920940892388331929608) (lf 1695949) (lf 2072701)) (node (node (lf 99516071190661) (lf 14227767363) (lf 99516071190661) (lf 99516071190661)) (lf 3288719377) (lf 188022797295638) (lf 3227943)) (node (lf 7969822186296669536392) (lf 4228341811) (lf 14564335777) (lf 3359063)) (node (lf 10805829789) (lf 565315) (lf 1007723) (lf 98965710602256)))) (node (node (node (node (lf 1089541) (lf 10201096216) (lf 1089541) (lf 1089541)) (lf 55528088969221) (lf 8412634141899923931268) (lf 16040911055)) (node (node (lf 86321394720901) (lf 16643981347) (lf 86321394720901) (lf 86321394720901)) (lf 1417379) (lf 8707854109071898083468) (lf 211114689265784)) (node (node (lf 47832446984199) (lf 136352864600136) (lf 47832446984199) (lf 47832446984199)) (lf 1482805) (lf 14564368537) (lf 3424565)) (node (lf 981886983952621714) (lf 68723570810925) (lf 13208364209916567371846) (lf 3457381))) (node (node (node (lf 2617434119) (lf 100066027552796) (lf 2617434119) (lf 2617434119)) (lf 8412526040113556504708) (lf 127008023109831) (lf 130857723101360)) (node (node (lf 927837190414786694) (lf 136350717116456) (lf 927837190414786694) (lf 927837190414786694)) (lf 11879686309) (lf 1712209) (lf 3211529)) (node (node (lf 118208171532423) (lf 139652339056726) (lf 118208171532423) (lf 118208171532423)) (lf 11437260579116744491030) (lf 51133398294557) (lf 3522881)) (node (lf 1302559) (lf 4228309039) (lf 57731273498665) (lf 3359091))) (node (node (node (lf 40133852209159) (lf 10603749406) (lf 40133852209159) (lf 40133852209159)) (lf 127004935774343) (lf 128107668906121) (lf 1745077)) (node (node (lf 1234013787435221011) (lf 13087719478) (lf 1234013787435221011) (lf 1234013787435221011)) (lf 11879702695) (lf 1712273) (lf 3326235)) (node (node (lf 88520954929301) (lf 17047576702) (lf 88520954929301) (lf 88520954929301)) (lf 101716973658265) (lf 139103053652125) (lf 3195211)) (node (lf 18144022470681) (lf 140200551768223) (lf 16712016101) (lf 3342715))) (node (node (node (lf 84122371432581) (lf 12215148598) (lf 84122371432581) (lf 84122371432581)) (lf 101716168335497) (lf 1794255) (lf 8389369917)) (node (node (lf 7822122132367603810436) (lf 15301640259) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 3288670225) (lf 14497276102) (lf 3408169)) (node (lf 17044376608787) (lf 12685107355) (lf 14765654176) (lf 3539287)) (node (lf 10805813401) (lf 1630403) (lf 68726792429645) (lf 109960827043856))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 9664552976) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 303139) (lf 55531042086981) (lf 15906676909)) (node (node (lf 92919001391241) (lf 14227767331) (lf 92919001391241) (lf 92919001391241)) (lf 8560118009301034123428) (lf 7315497029) (lf 2089087)) (node (node (lf 47830433718291) (lf 16643981379) (lf 47830433718291) (lf 47830433718291)) (lf 11879686313) (lf 14430027926) (lf 3162411)) (node (lf 87421711769747) (lf 4094124061) (lf 1876069) (lf 3293533))) (node (node (node (lf 10000343173) (lf 125354526933016) (lf 10000343173) (lf 10000343173)) (lf 88255274378863047984037892) (lf 56630151028807) (lf 140203773452463)) (node (node (lf 112711552966797) (lf 17046986878) (lf 112711552966797) (lf 112711552966797)) (lf 1053944579064430754) (lf 6375989319) (lf 3252619)) (node (node (lf 118207768879251) (lf 126458065109076) (lf 118207768879251) (lf 118207768879251)) (lf 169328817643556) (lf 136903761928345) (lf 3408183)) (node (lf 10478164998020239958028) (lf 103915996946589) (lf 131407277777095) (lf 3424615))) (node (node (node (lf 10134560903) (lf 117658213859356) (lf 10134560903) (lf 10134560903)) (lf 56628540153895) (lf 8486466157489704943750) (lf 811059)) (node (node (lf 82209907429036952849072136) (lf 13087703092) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 12684992653) (lf 1712335) (lf 3457297)) (node (node (lf 7896026205551489900690) (lf 138553766936676) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 855785096552431766) (lf 14832853205) (lf 3162439)) (node (lf 105014166282395) (lf 8523341855) (lf 66527500738601) (lf 3375481))) (node (node (node (lf 40133852274697) (lf 125354929586206) (lf 40133852274697) (lf 40133852274697)) (lf 1384489) (lf 8560262142083443769480) (lf 136904768684216)) (node (node (lf 86321931657363) (lf 126456051843126) (lf 86321931657363) (lf 86321931657363)) (lf 16040452263) (lf 186923151433796) (lf 3408159)) (node (lf 119309428007063) (lf 1116994424628740264) (lf 52232641437727) (lf 3178833)) (node (lf 2214846481) (lf 516129) (lf 16712016041) (lf 3383707)))) (node (node (node (node (lf 1597573) (lf 85772107743256) (lf 1597573) (lf 1597573)) (lf 1351843) (lf 117111747322053) (lf 9298226494919463764140)) (node (node (lf 7379454317793297612932) (lf 15301640227) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 8560118009301034107016) (lf 14832771277) (lf 2089150)) (node (node (lf 30238247673863) (lf 17046683715) (lf 30238247673863) (lf 30238247673863)) (lf 3691421747) (lf 16711885015) (lf 3457325)) (node (lf 120409073885339) (lf 4094074925) (lf 13134568226422340206660) (lf 3318163))) (node (node (node (lf 13221666949) (lf 138548666662936) (lf 13221666949) (lf 13221666949)) (lf 125905692598437) (lf 56630687883271) (lf 16040927441)) (node (node (lf 1171471) (lf 13087604776) (lf 1171471) (lf 1171471)) (lf 7315267629) (lf 6375989263) (lf 3350935)) (node (node (lf 100615582834823) (lf 138552693194836) (lf 100615582834823) (lf 100615582834823)) (lf 1499191) (lf 8255152219) (lf 3309885)) (node (lf 103914386186381) (lf 1135011022429913244) (lf 130857454854310) (lf 3178861))) (node (node (node (lf 11208351879) (lf 136349911810076) (lf 11208351879) (lf 11208351879)) (lf 88858040197222780681601030) (lf 12101532530700077023300) (lf 2040021)) (node (node (lf 7674566190327676371080) (lf 125356405981236) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 3288719399) (lf 14027432137) (lf 3277079)) (node (node (lf 18143619768329) (lf 138553901154406) (lf 18143619768329) (lf 18143619768329)) (lf 104465886920854) (lf 139103053766813) (lf 3375433)) (node (lf 105014032031887) (lf 69823216672799) (lf 128108608659625) (lf 3473785))) (node (node (node (lf 79791760605864921497911300) (lf 138549069316126) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 10920688686960707141640) (lf 876623) (lf 8523833435)) (node (node (lf 86321931657349) (lf 139650191573046) (lf 86321931657349) (lf 86321931657349)) (lf 1450033) (lf 1761367) (lf 3309861)) (node (lf 119309428007061) (lf 1531963) (lf 14832836817) (lf 3473749)) (node (lf 2214797329) (lf 401441) (lf 893035) (lf 86871082516496)))) (node (node (node (node (lf 1335443) (lf 92369177608216) (lf 1335443) (lf 1335443)) (lf 55528357437477) (lf 125907571875973) (lf 61029808201775)) (node (node (lf 42333143965709) (lf 1925155) (lf 42333143965709) (lf 42333143965709)) (lf 876603) (lf 13758931085) (lf 1040509)) (node (node (lf 47832446984211) (lf 125357748158536) (lf 47832446984211) (lf 47832446984211)) (lf 3691405331) (lf 136903762043033) (lf 3309875)) (node (lf 981871590655615122) (lf 8389107757) (lf 1062977070777794724) (lf 3342691))) (node (node (node (lf 2617319431) (lf 10940022812) (lf 2617319431) (lf 2617319431)) (lf 99517413499013) (lf 127008023060679) (lf 130857723298000)) (node (node (lf 96217938927759) (lf 125355600674856) (lf 96217938927759) (lf 96217938927759)) (lf 7315365933) (lf 13893165199) (lf 3358983)) (node (node (lf 118208171532435) (lf 15772336214) (lf 118208171532435) (lf 118208171532435)) (lf 1396149973036711958) (lf 14765744282) (lf 3440961)) (node (lf 8117414157133615939732) (lf 4228341815) (lf 1908841) (lf 3285391))) (node (node (node (lf 13356032135) (lf 92369580261406) (lf 13356032135) (lf 13356032135)) (lf 100617059377319) (lf 12101532530700077006856) (lf 2072757)) (node (node (lf 7674638256168252833928) (lf 138550545711156) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 7449468967) (lf 1712329) (lf 3490073)) (node (node (lf 153933305790472) (lf 16912449643) (lf 153933305790472) (lf 153933305790472)) (lf 101717107875993) (lf 16980353229) (lf 3490121)) (node (lf 855771900802187406) (lf 105015642808479) (lf 136904835915977) (lf 3219847))) (node (node (node (lf 92919001325703) (lf 12080021539) (lf 92919001325703) (lf 92919001325703)) (lf 10920940892388331913224) (lf 1679555) (lf 8389615709)) (node (node (lf 117108257235077) (lf 14228676692) (lf 117108257235077) (lf 117108257235077)) (lf 3288703017) (lf 188022327394326) (lf 3309863)) (node (lf 7969822190145161576584) (lf 4228341787) (lf 14765719760) (lf 3408215)) (node (lf 10805829785) (lf 581699) (lf 1941739) (lf 100065222246416)))) (node (node (node (node (lf 2483101701) (lf 13087473688) (lf 2483101701) (lf 2483101701)) (lf 55528894341157) (lf 8412670170696942895236) (lf 16040911023)) (node (node (lf 95117487743109) (lf 16644333688) (lf 95117487743109) (lf 95117487743109)) (lf 1532077) (lf 1695823) (lf 3162371)) (node (node (lf 84022336846697872777953286) (lf 138551887888456) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 1387141674136125476) (lf 136903762026697) (lf 3473717)) (node (lf 1286173) (lf 68723570810909) (lf 13208364209916567371814) (lf 3506533))) (node (node (node (lf 4764917767) (lf 10469531676) (lf 4764917767) (lf 4764917767)) (lf 1368103) (lf 118211393151111) (lf 130857454665904)) (node (node (lf 927837191354310790) (lf 138549740404776) (lf 927837191354310790) (lf 927837191354310790)) (lf 12685025453) (lf 1513254010252525640) (lf 3227913)) (node (node (lf 118209782210711) (lf 126459138850916) (lf 118209782210711) (lf 118209782210711)) (lf 105015777091751) (lf 68725718556749) (lf 3547567)) (node (lf 52228882915351) (lf 4228309023) (lf 66527500755017) (lf 3391859))) (node (node (node (lf 13745036271621) (lf 13087522846) (lf 13745036271621) (lf 13745036271621)) (lf 127005875364007) (lf 8560262142083443769540) (lf 2039929)) (node (node (lf 10134659219) (lf 109963377180726) (lf 10134659219) (lf 10134659219)) (lf 12819243183) (lf 1744981) (lf 3375389)) (node (node (lf 119307280507029) (lf 138555109113976) (lf 119307280507029) (lf 119307280507029)) (lf 136901614280873) (lf 9298154428528259072156) (lf 3244363)) (node (lf 18144022470673) (lf 860289795624386718) (lf 15638241481) (lf 3391869))) (node (node (node (lf 110510650499205) (lf 1335363) (lf 110510650499205) (lf 110510650499205)) (lf 128105521160359) (lf 1925327) (lf 68726792364093)) (node (node (lf 7822230220957683957892) (lf 15302418532) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 97318524493969) (lf 118761685827734) (lf 3424553)) (node (lf 32437673631771) (lf 12819325083) (lf 14497218720) (lf 3359067)) (node (lf 10805813393) (lf 1613893) (lf 68726792429613) (lf 116557896908816))))) (node (node (node (node (node (lf 1106053) (lf 136349106503696) (lf 1106053) (lf 1106053)) (lf 319523) (lf 55531042021381) (lf 16980484301)) (node (node (lf 110511187435657) (lf 14228414548) (lf 110511187435657) (lf 110511187435657)) (lf 8560081976655523119240) (lf 7315628109) (lf 14093884496544365527102)) (node (node (lf 17044108140551) (lf 16644595832) (lf 17044108140551) (lf 17044108140551)) (lf 11879686289) (lf 14564384981) (lf 3244331)) (node (lf 102815008792731) (lf 8389107771) (lf 55531981545509) (lf 3342685))) (node (node (node (lf 11074084997) (lf 126454038577176) (lf 11074084997) (lf 11074084997)) (lf 88255274414894044026257412) (lf 56630687899719) (lf 9372022478413690945710)) (node (node (lf 918828891648401540) (lf 98967321215016) (lf 918828891648401540) (lf 918828891648401540)) (lf 1417261) (lf 7449731143) (lf 3260675)) (node (node (lf 87421443301511) (lf 14227955796) (lf 87421443301511) (lf 87421443301511)) (lf 12685058197) (lf 9150562459341049888920) (lf 3473719)) (node (lf 103914654638235) (lf 139100905906333) (lf 128108608413863) (lf 3457383))) (node (node (node (lf 11208302727) (lf 125354795368476) (lf 11208302727) (lf 11208302727)) (lf 56627600613383) (lf 1646665) (lf 203417839222834)) (node (node (lf 114908697059465) (lf 109963242962996) (lf 114908697059465) (lf 114908697059465)) (lf 15906349229) (lf 14027448465) (lf 3522833)) (node (node (lf 7896026202252887867526) (lf 139653278580836) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 104465954168998) (lf 16980353243) (lf 3211591)) (node (lf 105014166282391) (lf 34638576148511) (lf 57731139051561) (lf 3408249))) (node (node (node (lf 40134926016521) (lf 126454441230366) (lf 40134926016521) (lf 40134926016521)) (lf 26940786663461) (lf 8560262142083443753096) (lf 8523849851)) (node (node (lf 99516071190675) (lf 12214689846) (lf 99516071190675) (lf 99516071190675)) (lf 12819226767) (lf 186923151433796) (lf 3522847)) (node (lf 88520954912905) (lf 1116994424628740248) (lf 69825364418591) (lf 3375445)) (node (lf 18143888220177) (lf 4094042145) (lf 15638012073) (lf 3244417)))) (node (node (node (node (lf 1204359) (lf 86871619387416) (lf 1204359) (lf 1204359)) (lf 1368227) (lf 112713432342661) (lf 1957999)) (node (node (lf 1155085) (lf 15302156388) (lf 1155085) (lf 1155085)) (lf 385069) (lf 15906513101) (lf 17114710206)) (node (node (lf 47830433718279) (lf 17047249022) (lf 47830433718279) (lf 47830433718279)) (lf 3959857203) (lf 14564384921) (lf 3440943)) (node (lf 120407194820755) (lf 4094074909) (lf 13134568226422340206628) (lf 3514795))) (node (node (node (lf 13221798021) (lf 139648178307096) (lf 13221798021) (lf 13221798021)) (lf 99517145063557) (lf 98531217785703672605851654) (lf 16040927409)) (node (node (lf 43433863667727) (lf 109962437656616) (lf 43433863667727) (lf 43433863667727)) (lf 4094009381) (lf 14027448519) (lf 3416479)) (node (node (lf 118207768879239) (lf 139652204838996) (lf 118207768879239) (lf 118207768879239)) (lf 34638307680279) (lf 6376087579) (lf 3350935)) (node (lf 103914654638221) (lf 1135011022429847708) (lf 1071984270166769830) (lf 3309933))) (node (node (node (lf 13355835527) (lf 138548935098396) (lf 13355835527) (lf 13355835527)) (lf 88859811084653856798556166) (lf 12101424440460528091144) (lf 2039989)) (node (node (lf 7674638247921714299016) (lf 126455917625396) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 3288719375) (lf 1712333) (lf 3375385)) (node (node (lf 1261025489527685128) (lf 139653412798566) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 101717107974313) (lf 14832804045) (lf 3408201)) (node (lf 105014031999119) (lf 105015911309471) (lf 16712016103) (lf 3506553))) (node (node (node (lf 79791760605869319544422404) (lf 139648580960286) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (lf 10920940892388331929636) (lf 876635) (lf 8255135803)) (node (node (lf 99516339658901) (lf 13422362691) (lf 99516339658901) (lf 99516339658901)) (lf 3288719401) (lf 52232641372183) (lf 3162407)) (node (lf 6789122479188201341064) (lf 4094124083) (lf 14832836769) (lf 3490133)) (node (lf 88521357631641) (lf 1441185969645944864) (lf 909419) (lf 10939924496)))) (node (node (node (node (lf 1597587) (lf 98966247473176) (lf 1597587) (lf 1597587)) (lf 29139809902597) (lf 8412670172896167502018) (lf 13503584176538449985582)) (node (node (lf 9887797121270329483268) (lf 1335403) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 10994736881380318609442) (lf 15906611405) (lf 1040505)) (node (node (lf 47830836371463) (lf 126457259802696) (lf 47830836371463) (lf 47830836371463)) (lf 3959840787) (lf 14564368585) (lf 3375413)) (node (lf 981886983952629915) (lf 8389107741) (lf 1892455) (lf 3375461))) (node (node (node (lf 4764803079) (lf 92369446043676) (lf 4764803079) (lf 4764803079)) (lf 125905692565637) (lf 118210990497927) (lf 130857723297968)) (node (node (lf 113810124972175) (lf 126455112319016) (lf 113810124972175) (lf 113810124972175)) (lf 7315234829) (lf 16040714383) (lf 3383707)) (node (node (lf 118209782145171) (lf 136353804124246) (lf 118209782145171) (lf 118209782145171)) (lf 1396146124410372118) (lf 1810525) (lf 3473729)) (node (lf 8117414157133615939724) (lf 4228341791) (lf 66527500755045) (lf 3342703))) (node (node (node (lf 1122313) (lf 98966650126366) (lf 1122313) (lf 1122313)) (lf 100616656707719) (lf 128107132035271) (lf 1876181)) (node (node (lf 1204243) (lf 139650057355316) (lf 1204243) (lf 1204243)) (lf 7449600047) (lf 14027399313) (lf 3522841)) (node (node (lf 1261025489527685128) (lf 16913358972) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 136901614297257) (lf 14832738461) (lf 3539273)) (node (lf 855771900802154638) (lf 140200551833775) (lf 136904835915945) (lf 3277179))) (node (node (node (lf 110511187370119) (lf 12080930868) (lf 110511187370119) (lf 110511187370119)) (lf 92919941079177) (lf 1794253) (lf 68727732019293)) (node (node (lf 117110136316053) (lf 14362001475) (lf 117110136316053) (lf 117110136316053)) (lf 26941055115281) (lf 1540282755446259734) (lf 3326247)) (node (lf 7969822190145161560200) (lf 8254906427) (lf 120960776274080) (lf 3473751)) (node (lf 10805829777) (lf 811075) (lf 1958123) (lf 9664225296)))) (node (node (node (node (lf 4630585349) (lf 109961363914776) (lf 4630585349) (lf 4630585349)) (lf 55528357404677) (lf 8412670172895966150788) (lf 17114718415)) (node (node (lf 95118293082253) (lf 16912449571) (lf 95118293082253) (lf 95118293082253)) (lf 1433763) (lf 5436465223) (lf 3187075)) (node (node (lf 84023517546408279781031942) (lf 139651399532616) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 169328817643570) (lf 16711885001) (lf 3506485)) (node (lf 51131384569883) (lf 95509714816837451367415836) (lf 13208337187768711561254) (lf 3539301))) (node (node (node (lf 4765048839) (lf 13087506460) (lf 4765048839) (lf 4765048839)) (lf 30239724216359) (lf 7896134315035445444742) (lf 129757943038128)) (node (node (lf 1187857) (lf 139649252048936) (lf 1187857) (lf 1187857)) (lf 15906250925) (lf 14027448521) (lf 3326217)) (node (node (lf 118209782145159) (lf 15301697636) (lf 118209782145159) (lf 118209782145159)) (lf 105015777091735) (lf 51132995575837) (lf 3178821)) (node (lf 52231030431767) (lf 8523341879) (lf 66527500754985) (lf 3506547))) (node (node (node (lf 22541666164741) (lf 109961766567966) (lf 22541666164741) (lf 22541666164741)) (lf 6715398561535624495238) (lf 7969930299079227113608) (lf 25233924200)) (node (node (lf 10403094675) (lf 116560447045686) (lf 10403094675) (lf 10403094675)) (lf 16040468655) (lf 186923151433796) (lf 3440925)) (node (node (lf 88520954929289) (lf 139654620758136) (lf 88520954929289) (lf 88520954929289)) (lf 136901614280857) (lf 69825364451415) (lf 3260747)) (node (lf 2214846493) (lf 1144019321196232862) (lf 15638241449) (lf 3416479))) (node (node (node (lf 92919001325701) (lf 1597603) (lf 92919001325701) (lf 92919001325701)) (lf 128104447402121) (lf 1794243) (lf 14020088513050138345532)) (node (node (lf 1237015) (lf 15435874371) (lf 1237015) (lf 1237015)) (lf 11879702697) (lf 14497276054) (lf 3457321)) (node (lf 50029859676187) (lf 104466222637210) (lf 120960776274080) (lf 3178845)) (node (lf 10805780625) (lf 46734412161093) (lf 13429788191944845393964) (lf 117657408552976))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcaa338c5f30ce1 0x8d607c8235074a 0x258e07c822f0655 0xc7a3ccc7df0f31) (w 0x1f943b94965861a 0x25a63f2872292cf 0x54c19a896b8d9e 0xb941a6496d861a)) (q (w 0xe9c15283d70d16 0xcca4b7c6830746 0x89414b83cb047e 0x1a7c35286e90e0e) (w 0x25c6002869d0d46 0x54a4b9c2eb0175 0xdec0cd49758222 0x1b3a4bbc1b30372))) (q (q (w 0x25ee279897992ce 0xc3419a497d82ae 0x13fa4c0c11912ff 0x1f943f149838256) (w 0x261608c84f48fc7 0x98a4c3c43109f9 0x23524c4c2e1067a 0x19544ae498b8c92)) (q (w 0x7d40ba498d8c9e 0x26462c0859a931f 0x264e29185211235 0x264c415851f103d) (w 0x1dcc3f28766932b 0x1c6c3e586de932f 0x266e3ef87329333 0x138a4cec4d50ae9)))) (q (q (q (w 0x1eec323499f932e 0x17a433247bb8d6e 0xd6c1af88ba9343 0x26961ed82a49347) (w 0x269e290851b1221 0x1dda38dc7cb0e35 0x1c5a4d4c7a70f72 0x26b619989ab92d2)) (q (w 0x1da24d7c3d90691 0x266419149b18fbe 0x266c38c4999834a 0x10d428049b387de) (w 0x26de3e5876a936b 0x26e60d284e50dbe 0x217a4ddc521123d 0xd8446949bd8a42))) (q (q (w 0x140a4d1c9a3114e 0x13542324503886e 0x27064b48730937f 0xfbc39a871b0649) (w 0x270e2f186648e37 0xcca4e2c1ef03a1 0x148442049c78e46 0x272e18683209393)) (q (w 0x24aa4c5c64f1315 0x1a0a4e6c8d301ee 0x1ac437049cf8c02 0x1924329892a8d63) (w 0x195432988c88dc3 0x1c243c6876093a3 0x234a4e9c29708e2 0x624eac6550c92))))) (q (q (q (q (w 0x8a419549d7886e 0xa5c356870a93b3 0x26b64d689ca8e17 0x276e38c87df0f8d) (w 0xa224d6c30d1359 0x19142c849dd80aa 0x229c1aa88c093bf 0xd6c1a888a893c3)) (q (w 0x122c23249e193c2 0xaec15249e388c6 0x279e3ef871893cb 0x241e44e89070031) (w 0x27a61aa836111d1 0x156e2ad86070d05 0x1dbc4f5c78f0e3d 0x138c4f7c32113db))) (q (q (w 0x1db24f9c30d13e3 0x138c4fac79b0f72 0xf4415249f78b22 0x27ee3c7876e93f3) (w 0x1a0a4ebc3fb13ad 0x1f2c3e449fd8bf2 0x27fe4d887c68f93 0x1f943d04a0189c6)) (q (w 0x682502c7971407 0x15d2503c71f0d62 0x1c2414b4a098aaa 0x282e29b857e8e13) (w 0x15e2506c1f50af9 0x12cc3134a0f8a66 0x284e24986349423 0xa3250ac18b0a69)))) (q (q (q (w 0xc1431f4a17860a 0x1abc3924a198c12 0x6250dc719066a 0x21ea42ec85310ba) (w 0x6250ec20f0696 0x243c476812d0246 0x288602b8466943f 0x288e40b83531031)) (q (w 0x288c1ac835f1181 0x1f764cd87dc9447 0x1cd24cdc0ed02ed 0x1d42512c6fd0f96) (w 0x19c3f447518f96 0x289e3e186a28fd3 0x1bf2514c0050e0e 0x289c3ae46fd8f96))) (q (q (w 0xc72513c471000a 0x1f0c3ae4a2b861a 0x1da43ef874e945b 0x6242a68534945f) (w 0x28ce18683329463 0x28d61d183a70549 0x1aaa51bc2190b21 0x1da426f46ab8d5a)) (q (w 0x1e3c3bc46ad8d5e 0x259251dc7291473 0xafc31a4a3d8722 0x18d43068a3f8c7a) (w 0xb6c13c825e9483 0x291651d83369487 0x1c043aac78f0ea9 0x291e13984530e03)))))) (q (q (q (q (q (w 0x56436bc6b30dad 0x292e20084de9493 0x123f0c9b70fc1 0x271a351c6a50d46) (w 0x1b440ac46a58d6e 0x211c20088408d6f 0x271e25d8634936f 0x18dc31e848f0c19)) (q (w 0x29362e38450891f 0x2932527c18703a5 0x10044664a4d80d2 0x100446e4a51918e) (w 0x1acc3814a5391c6 0x1caa52ac2730e07 0x1acc390472b8d66 0x1c8651482968d67))) (q (q (w 0xa5a0a6c14d08a1 0x191419947078e0e 0x295e03484509453 0xa923aec75d08e1) (w 0x14d21d0c3a50742 0x1f7c3684a598312 0x1e643a74a5b8e32 0x297e013808c94bb)) (q (w 0x298608483cd12d9 0x138a3a9c7b90ea5 0x1943f84a63945e 0x26c43684a6580d2) (w 0x1a7c34e800494cf 0x262c10c89448d3b 0x1da4270469f8c96 0x259c38b46af8d5e)))) (q (q (q (w 0x1bfe3dc86fe94d3 0x25e427a4a6b8da6 0x29be088897514db 0xc34522ca4509e9) (w 0x1acc1904a718222 0x29d6533815294e7 0x299c2704a7789c2 0x814104832094f3)) (q (w 0x29f61de833894f7 0x2162521c20f1485 0x296c1904a7f8216 0x2a0e03081589503) (w 0x1a42542c30d066d 0x171c1384a8787b2 0x27c0684a898432 0x1b544f5831e9517))) (q (q (w 0x2a36085885e93d7 0x2a22547c30701a1 0x1c045444a9180d2 0x38a380c069149a) (w 0xf4c3484a4d830a 0x1d363f2874c8d23 0x2a263c7879d0b25 0x1be2549c5250cc9)) (q (w 0x1c8e3918a958fca 0x123e12f8299091d 0x32a54bc3bd1465 0xdec1d54a9985c6) (w 0x2a7604581769537 0x13d254fc0ff09e9 0xcee19d8aa19476 0xeb61d6829d0761))))) (q (q (q (q (w 0x290c324864b091d 0x148c332835906c2 0x154344820f12b6 0x123e4d5831e8763) (w 0x235a521c5a90d11 0x10d449d864f14e2 0x1dbc2714a718842 0xe444b2871f0f1e)) (q (w 0x251c4978aa38802 0x1924325864d12c2 0x235a538ca71123e 0x20bc4768a710c9e) (w 0x16a41d88a43047a 0x10043804a718b4e 0x147c4a3892f123e 0x1c06332864b0c9a))) (q (q (w 0xbb42498a2104d9 0x135431e86351482 0x9b4548891e84db 0xc9438c87df0df6) (w 0x25844a383910432 0x256c324864b0cc6 0x22fc32788d70e02 0x290c4178a7104b2)) (q (w 0x169c210823d0762 0x12bc2bb426d8b52 0x169e381826e8763 0x163a380c7e50f2d) (w 0x2f238cc3210c8a 0x1a41394a2185c6 0x29c62a084e09487 0x2a460be817f13a5)))) (q (q (q (w 0x542552c4d508bd 0xa741ef4aa794ce 0x1c0a14aa98532 0x1d3c22a4aab8012) (w 0x11565178454955b 0x241a517c1370a01 0x265c2704aaf826e 0x18c3fd4ab189e6)) (q (w 0x29e40a84ab380d2 0x2ad63ef87a282a3 0x2ade02980550695 0x274a52eca5d08a1) (w 0x15d2308c6110c26 0x11c0ba46138a6e 0x2aee4cb84f49573 0x167a55ec42709c2))) (q (q (w 0x1de4322878f0f52 0x15fa19dc4f50676 0x14c23bcc5550996 0x1f8433f453182fe) (w 0x163255fc4e50fc3 0x5fc0d149f593ea 0x1df43f286dc9583 0x14c60bf85310346)) (q (w 0x1da236ec7b90f4d 0x2944271477d956a 0x15f255ac4470f4f 0x4c450e4ac3898a) (w 0x2b1e2ab857e958b 0x1e82564c5490af1 0x178c4884a95952a 0x2b36040899a9597))))))) (q (q (q (q (q (q (w 0x24e44b0856710d9 0x1dbe544876e959f 0x1e6a544c9ed09c9 0x940b8479b8f72) (w 0x173c3324ad182ea 0x2b5621085b095a7 0x259c3e24ad7847a 0x2b6e0c3837e95b3)) (q (w 0xcaa56ec50709fd 0x138256fc025004e 0x16fc48b49ff93fe 0x143c0ba4ae18b92) (w 0x1644380877295c7 0x1604213840109ea 0x1dce16e89e48e03 0x124f2c0490b61))) (q (q (w 0x24c54846ab8d56 0x2a460ee81a3034a 0x75a572c4270675 0x18641304ae7816a) (w 0x2ba634583470c42 0x1b7c27881bd0345 0x1dac3ef87cb0eea 0xf5c4fc41bd8ed2)) (q (w 0xebe15083ae8dbf 0x257a3b4c60f0d15 0xb841a5476b8d2a 0x16042ce49f98692) (w 0x1cee39e873a95d7 0xf541a282e303ad 0x2bbe36f834895db 0x167a578c4db01a9)))) (q (q (q (w 0x2bd62138af38b02 0x119257bc0b70971 0x139a57cc4d50ba2 0x3c0a24aa7954e) (w 0x1d3422841458292 0x1f2c3d241498f42 0x1e861968ac48e9b 0x11723d2c64f1139)) (q (w 0x109c27847cb87fa 0x1b9e39e86e6958b 0x270a3b7c76f09bd 0x10e457c49c38a3e) (w 0x1a642e4891c95f3 0x1a644364afb8cbe 0x2bfe1d9868c95fb 0x28b43a04b01866a))) (q (q (w 0x26ba3a0c40b08e2 0x26943464a2d8252 0x23aa4d2c6190d22 0x1a32581c86d0232) (w 0x2512582c2a507a6 0x25ca583c91d0802 0x1345104973896e 0x189e2fb86269443)) (q (w 0x1102222c3fb0889 0xfec21f444187f6 0x105e1fc8416887f 0x106220fc3f9083d) (w 0xfe420d441987f2 0x10761fc841c8837 0x97a4c3c50b130d 0x83c131425f841e))))) (q (q (q (q (w 0x986107826084c7 0x1832221c3fb0885 0x83411d45f58bea 0x183610789888477) (w 0x1a7a4c4c5f71421 0xd44516469f8c92 0x1dce10687729423 0x9422ffc5ed0bfd)) (q (w 0x81c1264251840e 0x94e1038252849b 0xc62127c207049d 0xfcc20543198412) (w 0x10be1fa842e8817 0x185a111c2050445 0xfcc20446178bde 0x160e2f885828813))) (q (q (w 0x89a112c2050449 0x4ec2814227840a 0x287e4528a1e9613 0x29f257ac5b915e9) (w 0x15842984a7d8232 0x18462f786108a63 0x124b8c20512e1 0x1a8400246a98d52)) (q (w 0x1635380048d43 0x36a020c6b50081 0x1b2c06d46a78d92 0xa5e382829681b7) (w 0xb6215cc70d0571 0x1c4416c46b58e1e 0x1b26389831885b3 0x11c218cc7150631)))) (q (q (q (w 0x1d6c23846cb8eb2 0x1c363af84708e0b 0x11c2387c76108e1 0x1e542c144718ec6) (w 0x1c4e3c985828e23 0x191a2c1c7910b05 0x1f0432347158f7a 0x191e3df86468eb3)) (q (w 0x19c23adc7d70ce1 0x1f64338475f8fb6 0x1063f280408ce3 0x1c52353c7e50d4d) (w 0x1ee436247158fbe 0xae63dc82b88d8b 0x36a36ac78f0da9 0x1cf437140db8f1e))) (q (q (w 0x1b1e39e86c68dc7 0x1bba16cc73d05b1 0x1f4c3a246ef8fa6 0x1d163e987888e7b) (w 0x1b2a14bc7d3052d 0x1f4c2c146cb8fa6 0x1a863ea86a08b07 0x1af2382c7d50e09)) (q (w 0x1f0c37546bd8f86 0x1bce3e186f28dd7 0x1d0a3a4c7c30e91 0x1ed400247438f6a) (w 0x1c363da870c800b 0x1aa23b0c78d0f09 0x1e3438746a98f1a 0x1b6e39786da8e1f)))))) (q (q (q (q (q (w 0x1afa37bc72f0ded 0x11e400c46bf8e5e 0xfe61fc801888f3 0x621f8c3f10031) (w 0x11d400c43fb87f6 0x11fe23f801888eb 0x62397c8ad0031 0x23c400c476391fa)) (q (w 0x1e2647a80188f0b 0x623c6c90b0031 0x23e400c478f921e 0x1e4e46d80188f23) (w 0x623cac9010031 0x231400c47b5903a 0x1ef63fc80188f73 0x120200cc83f0031))) (q (q (w 0x21fc2404017802e 0x3600684808f7f 0x1efa009c0130901 0x21f41f844819132) (w 0x1c46105871087e3 0x160a389c20b0e25 0x21cc39745838416 0x1d8e44787628e5f)) (q (w 0x1e223c2c8830f09 0x22843c64789910e 0x1e3e452878e8f1b 0x1e4a3c8c88b0f21) (w 0x224c3ca479390f6 0x1ed640987b48f2b 0x1ef23dcc8770f71 0x20d400c47bd8fde)))) (q (q (q (w 0x1c062dc87008033 0xfba38cc2190e31 0x1efe1de89811382 0x1f0610c89df0639) (w 0x213a3e1c07715f1 0x24523e9c38f0722 0x1c823eac5c90b8a 0x85c3ebc311061e)) (q (w 0x1f023ecc325063e 0x241a3e0c9e70f32 0x254c0068013002e 0x135420a84668fb7) (w 0x48c1fc47df8bba 0x48c48347e5825a 0x46419a47ef825a 0x9642d847f9877a))) (q (q (w 0x20d63958334903b 0xe7453881bd1579 0xc7a0dec541084e 0x280432f483f93b6) (w 0x13542f3846490ff 0xab424289d29133 0x22b62c785910bda 0x23164638427119d)) (q (w 0x236e2e986190c6d 0x23c64a38401123d 0x23d648f85c3128d 0x23e649185c31221) (w 0x1a6447ec69712c1 0xe441cb88389203 0x243e26285749217 0x24620380911371))))) (q (q (q (q (w 0x1a9e188817b0d4d 0xa241a383d10ee5 0x270612c85d30516 0x26023dfc38f0f7d) (w 0xef44edc30d091e 0x4b409187b893bf 0x186412c85ac95f3 0x139a586c5df1617)) (q (w 0x2c460ac8b0f94ce 0x1c82589c9b109c5 0x9ba390c241048e 0x9145754b15847a) (w 0x2c663078688962f 0x2c6e103820504dd 0x3ac0c2813501c5 0x47c00286cc963b))) (q (q (w 0x2c7e18a8334823f 0x1bfc3e64b218206 0x2c9629b89fc9647 0x29da593c10102a5) (w 0x12540554b298212 0x2cae122859e8157 0xcda596c43109f5 0x4c3c74b2f8486)) (q (w 0x55a598c95b001a 0x1e3a599c059020e 0x4fc5574b35827e 0x2cde1f984de955f) (w 0x17b436587ad0bfd 0x17fa59dc2ad1673 0x18643444b3d855a 0x2d061ec868c967f)))) (q (q (q (w 0x1ab25a1c5f10b1d 0xf42cf4b45880a 0xb441668aea968f 0x2d2602f815885a3) (w 0x197c2c7879b0f99 0x12ac2cd47cd8b02 0x2d1e01d8b469697 0x18f25a6c6d70fa1)) (q (w 0x16042c64b4f8c32 0x120c243859296a3 0x121e243858c8b27 0x18642e884350b55) (w 0x2d562c08b4696a7 0x2d0a5abc06908a5 0xbc1fc4b438bda 0x2d6e034815896b3))) (q (q (w 0x3400b80130ec5 0x564535827496bb 0x16ce30c85b296bf 0x1a22106c20d16b1) (w 0x13240684b598c3e 0x8f41a64b61816e 0x2d9600b83fa96c7 0x16b25b3c7490eb9)) (q (w 0xbd43844b698c32 0x9742d64b6b85de 0x4c3c8425d8c3a 0x187649a8017001a) (w 0x140249ac6190b55 0x1a325b6c437027e 0x8f41384b6f8dbe 0x2dce54a827296e3)))))))) (q (q (q (q (q (q (q (w 0x167a5b8c21116e1 0x16042dd8b17094e 0x10d42324b75848a 0x1a8a5bcc5d116ef) (w 0x2cce5998b271692 0xce25bdc72b0f55 0x1be25bec15712d6 0x28941f746a58d4a)) (q (w 0x256c00b8b30944b 0xef40848b7c9663 0x9145b9859e96ff 0x53a5b9c5bb0b02) (w 0x4f44d74b818daa 0x9cc53581569707 0x17dc344895a94d7 0x3fc2108504970b))) (q (q (w 0x2e263cc858c970f 0x2d96218843716c9 0x118a5c5c30101a1 0x97a4f1c9e3083e) (w 0x2e362d885ab05ca 0x2e3e232802908b9 0xa925c8c41f08b9 0x2e4e18383010d22)) (q (w 0x3425cac61f1481 0x1a2a5cbc301016a 0x18f25ccc62107b6 0x4244314b939726) (w 0x2e762128b4a9737 0xa925cfcb3711e5 0x18e4348830505fe 0x4241de83348c73)))) (q (q (q (w 0x18e630c86388d23 0xcca5d0c263050d 0x166a5d1c3bb0492 0x18e2251c4a3093e) (w 0x1ecc30b46398ba6 0xfcc22688ee974b 0x8c0684ba787ea 0x1b440a94ba981a6)) (q (w 0x2eb615982229757 0x16b2585c5d31615 0x9b634285ab04da 0x16962d284b30881) (w 0x47600286cd0239 0x2ea366c4bf0af9 0x2ebe0e981d105ce 0x192445e4bb188f6))) (q (q (w 0x20407981769767 0x195434c88bc976b 0x2ee62fa863a976f 0x22ea5ddc697117d) (w 0x14dc2bc4bbd8d2e 0x2afe3208abe977f 0x16343ce89fb09c9 0x143c4c14abf957e)) (q (w 0x279602389e49783 0x5ca5e1c6030c7d 0x5da5e2c34b008e 0x4c42804bc780f6) (w 0x2f2e08c84f29793 0x2f3645785bd116d 0x2f3e0b8804502ed 0x2f4634e873f0815))))) (q (q (q (q (w 0x13ca5e9ca030b41 0x10043b74bd592ce 0x2f5e11e8af48edf 0x8f41a24bd9868e) (w 0xace1598b3897b7 0x13cc082810f0d55 0x26a42cf4bdd88e2 0x2f8620089f697bf)) (q (w 0x13d25f1c1790345 0x135431f4be592ce 0x27d64fa84e297cf 0x142c5f4c4d50af9) (w 0x2fb629584e097d7 0xcce10382090665 0x1fda5f7c11109e9 0x136c22787f780ca))) (q (q (w 0x113e1f983f50976 0x24123fbc7f702ad 0x1a344864bf18c9a 0x2fd6587815297e7) (w 0x52c0a081c30af1 0x2fde29984ff01c2 0x1a345fcc6951219 0x6745fdc19306fa)) (q (w 0x2ffe0fd857897fb 0x19244848bfd107a 0x2fdc40d812b0a66 0x2fde28684ff01c2) (w 0x23ca4cdc07f1335 0x7642bc851909c6 0x1dd436b89b102a6 0xfcc1fa8bef0ef6)))) (q (q (q (w 0x300647b81110a66 0x206a601c6491211 0x23645fb8c010a46 0x63c4ef885a980b) (w 0x301e0fa8578831f 0x2ffc299883d17fa 0x230c4848391031e 0x206c602864f0c92)) (q (w 0x23dc29988d91802 0xfd45f7418f97ee 0x2ff62a08b3697ef 0x75a600c9ed063d) (w 0x15d2602c68f05d6 0x23bc604c4d50a16 0x23dc32888fb0b86 0x259c3e38bf70cbe))) (q (q (w 0xfcc27187671362 0x23ec2e1858c9817 0xfdc1f985f90c02 0x303e26d857a981b) (w 0x3fc608c50f09fd 0xef43fc833511ee 0x304c58987249827 0x206c18683f310b6)) (q (w 0x304e46c85331816 0x21fc29085c311dd 0xfcc60981f50af2 0x23642998c0b1036) (w 0x305626a88ee9827 0x23cc47d8c131185 0x242432986510caa 0x2412609c18f120a)))))) (q (q (q (q (q (w 0x261447b4c178d32 0x261260cc3f50a1e 0x1a646094c1b87ea 0x16aa0c7c18f120a) (w 0x17142c84c138866 0x307e34c8908983b 0x28c4bb4c218ca6 0xfc40ca800d0147)) (q (w 0x13ec07083b11206 0x170c47d43b189fe 0x143c1d849778ca2 0x38427f43b19782) (w 0x2f041d881fb032a 0x7d40ca43b18a1e 0x37c2bc8c2383f6 0x242206fc50f0762))) (q (q (w 0x260434c88c30caa 0x13d21d8c3bd0e56 0x216c08c83b10ef6 0x37c47b83f503ea) (w 0xec6290857881bf 0x15ec26784c50019 0x236406f8c259206 0x131400b4c27831e)) (q (w 0xfc4481857b099e 0x23640c780df184e 0x309e329890881bf 0x18e2614c97711dd) (w 0x242445588ff181a 0x1a642e485bd121a 0x306432f885b0d2e 0x26c44b3879b0f8e)))) (q (q (q (w 0x23bc59b87670eda 0x146c290856d11e6 0x18e629b890310fa 0x30363e389770cbd) (w 0x1a3a59bcb371362 0x5c1be8c198c3e 0x13545068195032e 0x15544798b3711de)) (q (w 0x243448485510ab2 0x14dc48186970d32 0x5c00683f09857 0xc7a617c4c5185b) (w 0x18e46154c319512 0x63c46c80df1857 0xfcc10c8c1c81bf 0xfd45954c1d87ee))) (q (q (w 0x133c6174c3387ee 0x2e465c78b90985f 0x1dea227c44f1829 0x195460f4835906a) (w 0x30d632988f2982b 0xef40f1810912d9 0x30e60c2885b186f 0x1c7c4fd84e31869)) (q (w 0x30e441e838f063e 0x3054461830d07e6 0x307c46c80df1036 0x6640f98c249873) (w 0x2cdc1be85370336 0x243428588ef0d1a 0x267c5f74b378d2e 0xfd459b88f7184b))))) (q (q (q (q (w 0xdf43464b3787e6 0x15fa61ec1991877 0x34267855b034e 0x243461e8559121e) (w 0x194c4798b370d2e 0x37c40d818f1206 0x30e41f88c1f11b2 0xfdc1f98a3681bf)) (q (w 0x169e2d3879e966f 0x30e606f86491209 0x54a61ec6b30f3d 0xfd427a4c3f92f2) (w 0x310e61f84f49883 0x31163dd8717063d 0x30c2623c50d09fd 0x10ec27d4c3187e6))) (q (q (w 0x30ce2e08c329893 0x72e0a081cb0d19 0x30ba625c6951211 0x30ec0cb4c2f9206) (w 0x30bc2be8a0d03f6 0x63c06f89050a46 0x63e61c890917f2 0x191a5fccc391895)) (q (w 0x191e33383f7061a 0x72e27f80e10395 0x23dc333c99f17ed 0xfcc32688f30396) (w 0x24340c7881b11b2 0x72e06f890517f2 0x146447b866711e5 0x72c333c3f30a1a)))) (q (q (q (w 0x24140c7881b11b2 0x1d5422840df81be 0x72e0fb857c831f 0x2fe627d805309fd) (w 0x13f261cc5e51155 0x654009813b087a 0x312e00785590aaa 0x2fe2626c6b31479)) (q (w 0x1402627c0df0a1a 0x4a280c0510a22 0x15e42be8557098a 0x3c481819903e6) (w 0x7142bc4c519876 0x314662885330d1a 0x1a24346862507b9 0x30ee06f8c3b18a2))) (q (q (w 0x193432589e513c5 0x10e600385d50872 0x216c628c1f30af1 0x137c4c2883d0a6e) (w 0x191c4fd8a3917fa 0x192446188f31212 0x30ec486864f0c9a 0x23dc46c83f307ea)) (q (w 0x199c40d4647989e 0xefc19a46678a46 0x30ee1f984e297fb 0x9b62e7861904d9) (w 0x191a629c6190d15 0x30ea323c8d90cce 0x2fdc333c7751362 0x148c479881b18ab))))))) (q (q (q (q (q (q (w 0x1d44c74c578a32 0x216c07f88ab06c2 0x26146208c331036 0x1d9c4b38a0317ee) (w 0x315c1fa84dd173e 0x308c09381d6973f 0x1940ab4c23801e 0x7640fb87f69867)) (q (w 0x1dec36b8ac30fef 0x206c08883f517de 0x66405c837d1846 0x153c2a98013032a) (w 0x14dc2998b9f11e6 0x2e7e62b800f1206 0x1dec36b87f70af1 0x1fde1fa811117de))) (q (q (w 0x1fde3fb8c071035 0x15d25fdc1fb17f5 0x2fbc3bb8753089e 0x1fdc2bc8bfb1036) (w 0xfd43248909173e 0x23dc47f8c57001e 0x23bc62b899c889f 0x4a3fbc8f7089e)) (q (w 0x6542ab81a90d9a 0x3c48187f70a66 0x23dc22788ef18ae 0x1fde34a8c028353) (w 0x243434681c517d1 0x113c47781a90fee 0x313c47b80df18ae 0x14120d4c64711b2)))) (q (q (q (w 0x14cc61541c5887a 0x15ec26a8c28887b 0x306c32f885b03ea 0x1d9c4d889670f8e) (w 0x315440d843d09c6 0x24141f9865311e6 0x30d221ec8d90352 0x2fbc3ba89b11876)) (q (w 0x2e40eb444f87ea 0x664009813b06fa 0x312c2b78555032a 0x2fca0cac00f0a66) (w 0x13fa0ccc37d0d2e 0x3c0cc81930276 0x141c60588f28333 0x206c48181950332))) (q (q (w 0x15646058c34832b 0x10f447b81951036 0x236406f81a9120a 0x143c09784fe832b) (w 0x37c21e88f7032a 0x37e0d48905183e 0x23dc34c844f1211 0x24220cac8d90a16)) (q (w 0x138c34c89b1181a 0x23bc1f98c2111e6 0x7d42bd4195832a 0x26145d3885b0976) (w 0x1f143e789670eaa 0x143c47b83f50cbe 0x65440d86390a42 0x194460f419991b2))))) (q (q (q (q (w 0x6642e188fb0353 0x65440d852111de 0x6660098c2e832b 0x306c40d81f510b5) (w 0x197a1bec3f517de 0x154460f443d8b8a 0x15be0098c2c889f 0x66626289030331)) (q (w 0x1f7a2b7c9030add 0x4bc28146398102 0x191e0f481528a07 0x2de447b837d0af9) (w 0x16dc45588ff0116 0x194426a88fb183a 0x1de21bec97711de 0x11740ac841f03b2))) (q (q (w 0x2de421a80570106 0xdf440d8bef11ee 0x1dc43b686d70f36 0x23cc1f983f509c6) (w 0x22ac2db88ff0b6a 0x135432888fb0b8a 0x1f1c32f897711de 0x138c3b389b112ce)) (q (w 0x305447988c307e6 0x138a1bec8d9032a 0xdf460f47df9802 0x1fde534831e86fb) (w 0x15d242dc0df0a69 0x243c2b788ff899e 0xdf4227819510b6 0xdf638a8724832b)))) (q (q (q (w 0x113e41e839d1861 0x15d22b7c4bf0ae9 0x1524227483d8996 0xe44484444f8a6e) (w 0x1dc4359831f0c92 0xfcc32688f309ca 0xc3429b8195120a 0x15d432788d91186)) (q (w 0x113a42dc195120a 0x14d446188f3061a 0x23640cc864f0c9a 0x216c0ca890501be) (w 0x37e0ca89051806 0x1cd20ccc5e50cc9 0x133c06f444f8ea2 0x199c5f740df90b6))) (q (q (w 0x148c47b88f31036 0x241406f850d0a32 0x37e46c83f5032a 0x16c20cac3910639) (w 0x175421a8b8d0a02 0x134c05080d48a03 0x1d4653381548ccf 0x17aa42dc4c10c79)) (q (w 0x110427d45eb84ca 0x240e12c834a91b3 0xa224bbc4d508cd 0x192c4824b7984b2) (w 0x4b45e24b9f8352 0x2f163e3865e974f 0xfd432f8ad909e9 0x2fee29289a097e7)))))) (q (q (q (q (q (w 0x13fa600c5230cc9 0x30e2601c1310a46 0x2cde2da88fb166e 0x2cdc3ce89fb1875) (w 0x23cc32788c3173e 0x2cde29186650c9a 0x119a605c0df06b2 0x23bc45584d50116)) (q (w 0x2e7c47d85c30b8a 0x9d2606cc0b120a 0x302c60b4c1585f6 0x30460988c10982f) (w 0x23ca606c5b51819 0x24141f9865310fe 0x305e60b89091816 0xfcc5004c0d981a))) (q (q (w 0x197c606851b11e6 0x303429088ef0b86 0x2e7c47d8c0b120a 0xa401681729403) (w 0x302e0248bc8973f 0x2fc6613869917e1 0x2cdc0d4c1a91209 0x306e17d83ee981b)) (q (w 0x3076290808b02e9 0x4c447b899f09e9 0x37c1f983f501fe 0x15d247bcbf111e6) (w 0x2e7c20f84910916 0x2fc4500852111ee 0x7ec0b748f7981a 0x23cc1f9887e9403)))) (q (q (q (w 0x2cdc48288ef0b86 0x2fc460688f711f6 0x23dc1ac81a891ef 0x38a0d4c8fb01be) (w 0x17140d4418b8316 0xd5448288ab182e 0x6a606f88f706b2 0x107a47bc3d90699)) (q (w 0x2cde22e8b8f0926 0x2e5623984c51729 0x4c00680170f11 0xf4c56d49299252) (w 0xc0415283a115b7 0x1b7c3454bf1860e 0x1e2260bc305181b 0x1e2260fc0e701e6))) (q (q (w 0x1112610c0e501da 0x117423384b30092 0xb4274841e9847 0x109c134845089d3) (w 0xf2c4e94c2795ea 0xb5412643cb8792 0x2682126c59b0b3e 0x130c57b4c2986ae)) (q (w 0x2bde2a385348987 0x30ae25f84cb0025 0x30b64b3811109e5 0x54a617c3790549) (w 0x1f5c18f4c3183b6 0xc44010811c8faf 0x47618f8325061a 0x30d6098850f09f9))))) (q (q (q (q (w 0x8922e6c5cd1039 0x1aa4375811b165e 0xeaa61cc7090e0e 0x13d21d5c2990542) (w 0x1cac4b38337007e 0x310608d87d10f8a 0x65610282090329 0x197a625c70f0ce1)) (q (w 0xa0a627c153169a 0x77c6274c55857a 0x3166200859098af 0x228a62dc20b040a) (w 0x1a5c44d4c5d8d2e 0x2d365a6815898bf 0x318626d81ff01a5 0x108421a8af31121))) (q (q (w 0x18c0ac4c63840e 0x1a6432a889e98cb 0xda2633c64f1136 0x2bfc199436984ca) (w 0x31a634a88a28667 0x8241038111066d 0x16b4259843e98d7 0x4b403a816e98db)) (q (w 0x216e30f885a98df 0x31c6633819510e9 0x221434c864d1135 0x31d626a8a0c98e7) (w 0x10fa63bc33710f1 0x148463a425b84b6 0x27ec33a84e098f3 0x29ec38b871f0f76)))) (q (q (q (w 0x319c43a820b0412 0x305c31e4c7398e6 0x317444a82030c32 0x16dc440889109aa) (w 0x25a463588790b86 0x279c3e3865f0b6a 0x305e633887514f6 0x227c635c6511119)) (q (w 0x305c2e2887098f7 0x279c3e3865f18f6 0x319c43a8c7314f6 0x31ae2e28c6a982f) (w 0x1acc58d83e90639 0x31ac32f87d10e06 0x824639889f040a 0x1f4258dcc6710ea))) (q (q (w 0x814104865f14e6 0x25da635cc6710ea 0x170c440808b0a42 0x16d427183fd18f6) (w 0x31cc58d887118d6 0x2a72438cc171022 0x21c444d4a9d8a42 0x21c438b832090e3)) (q (w 0x319c43a82050412 0x319c53d887490e3 0x21c43b886b314f7 0x21c6639889f0c92) (w 0x227c43886531109 0x1acc3d5487198e6 0x305e28b857e9637 0x21e263dc9ed09c1))))))))) (q (q (q (q (q (q (q (q (w 0x3fc19f83b30672 0x143427f86650d1a 0x25a44388889040e 0x319c43a81950e2e) (w 0x31c20cac649113e 0x178c4408c5b187a 0x223432688850b6a 0x654324889f0c96)) (q (w 0x656324889f18d2 0x31a637f871d0639 0x65444d85c318b5 0x3fc0988c7698b7) (w 0x22241048207136a 0x318c3e54c7190e2 0x31c444885b70b22 0x2224105820509aa))) (q (q (w 0x22040ca889b10e2 0x25a4501879b18b6 0x223453d87170e3a 0x1f2e32988850ca2) (w 0x1f2a442c1251369 0x1f2e43888890a1e 0x21c630486191819 0x28d4444c6090d05)) (q (w 0x156434683d70dbe 0x226c62e88950406 0x65462f488d832a 0xccc4d58a7a98b7) (w 0x223443c8c5b1146 0x181c267863e8667 0x16742258880911b 0x18244488be70b46)))) (q (q (q (w 0x56438d82ed0c32 0x21e436f838f03d2 0x1a241d9860f135a 0x225410182070d1a) (w 0x1b5438b8a030416 0xccc41983210e3e 0x21d410487cb1022 0x316c451820518ce)) (q (w 0x654635889a8407 0x15f20cac2030b6a 0x2f12101c1ff09b6 0x65444f420593ce) (w 0x6a440d419598e6 0x81e1fb87128353 0x160a104c3f70e21 0x1244274420b87ee))) (q (q (w 0xfde5fb81a88667 0x2212225c0f7183d 0x14843e144e98a26 0x168e2db8af28b07) (w 0x18e2388c5b716a9 0xd5463746398a42 0x1efe0ef87be8e27 0x140a3e1c5b70f99)) (q (w 0x11f45ca45038a26 0x1f2e2dd8b1688fb 0x278a3e6c53d1689 0x24f2016c463005a) (w 0x201a408c5bf0b8a 0x241a40dc8bb0112 0x28da419c8bb00f2 0x2b845e648758b02))))) (q (q (q (q (w 0x2acc3f4881e90f3 0x109c58c859a8fd3 0x188c34448818f46 0x20fe41f865e8c47) (w 0x9ba442c30d14e5 0x16ec16882d70d4a 0xc82352c7cb048a 0x86418686fb13ce)) (q (w 0x2cf433487589123 0x16442c788ad090a 0x224413788850f3e 0xcb406f82970f5a) (w 0x160412285bb16ea 0x17bc10c830d0d4a 0x1d62334c1950f96 0x19ac3ac466f8cde))) (q (q (w 0x19a433784851672 0x1e7c2c8858f055a 0x2dd419680df110a 0x160412285bb04de) (w 0x19be1108320855b 0x1156200845509bd 0x18fa352c19517a1 0xc923acc609060e)) (q (w 0x309c2c8489193da 0x1db450187530f36 0x22562c08a4b0ece 0x226e213810509e9) (w 0x15e42bd84d50a4d 0x228e4bd8152913f 0x166a4bdca290b39 0x28a62c089ad884e)))) (q (q (q (w 0x2d7251bc11102a9 0x145c2ba49419282 0x143c1014a7389aa 0x2584508886c94f7) (w 0x2ace46a882d11d6 0x1e3a570c6450641 0x22fa579c12f024a 0x1c07e4b178b8a)) (q (w 0x10ac51340fd801e 0x65427984f1020a 0x1c143c5856a944f 0x2d1648689590f17) (w 0xcda5aac42709e9 0x114a5aec115062a 0x2e5621184f10942 0x2f1a154c2a9044d))) (q (q (w 0x39c0b84bc581e6 0x2b6432f4bc7824a 0x15ea5e6c4f315b3 0x1c625e8c4cf0aae) (w 0x1f443e386b30f32 0xb146174bf78cbe 0x27140d981b505ce 0x15427e41b583a6)) (q (w 0x4d427f44fd80a2 0x307e21a84fa938b 0x13ca613c1f703a1 0x10ba617c10b0ac2) (w 0xc3c18f4c5b8e96 0x1344263800c98bb 0x42c0f1815698bf 0x2a460ca8a9098c7)))))) (q (q (q (q (q (w 0x1f62308c1950c21 0x65439047d9832a 0x22b60ca88ac8e43 0x1234ec1950d39) (w 0x6543504005832a 0x1aae0ca86aa8d43 0x1aa2351c1950d45 0x65438446a9832a)) (q (w 0x1c2e0ca870a8e13 0xa5a383c1950e0d 0x65408f4297832a 0x274e0ca89d2823f) (w 0x2cca5b5c19516d5 0x6545ee4b33832a 0xf2e0ca83ca97bb 0x1f5a08ec1950239))) (q (q (w 0x65461c47d7832a 0x1d412b828a832b 0x39407689069873 0x1fc3f7834a98cf) (w 0x23aa635c25916f2 0x22ca637c82d06aa 0x17fa638c9310432 0x160443a858f090a)) (q (w 0x1a7435c4c738432 0x1bb263bc06d0d73 0x251263ec2250d52 0x14b46254c7f8c96) (w 0x1c564d8871509c2 0x228a625c58117c1 0x133431a4c818222 0x1aac2384c838c0e)))) (q (q (q (w 0x321e09b84fe990b 0xa12644c2190641 0x1632013c28b004e 0xd444fc428594ba) (w 0x8de11b859493f3 0x78c52ec10b1145 0xa6415083a89917 0x2a616480a88543)) (q (w 0x32121d4c38f063d 0x44419a4c8d87fe 0x172c2d64c8f861a 0x324e10c82749923) (w 0x32563ae8749085d 0x2c8e32f8b2304e5 0x325e0ba80dd02ed 0x28ca391c72304e5))) (q (q (w 0x42419c4c99848a 0x7840ab4c9b848a 0xf2415a8668993b 0x279c1868c99063a) (w 0x163c37c8a0312d2 0x160410c86fb0f32 0x169c2c743c98b76 0x327e1e4826e8b4f)) (q (w 0x274a650c0f502ed 0x31a413a4ca38a56 0x316a634c219061a 0x3b40b74c5b8d56) (w 0x1460288ab8994b 0x15ea55cc6971709 0x19244ab4b858aa6 0x4a44c749578d2a))))) (q (q (q (q (w 0x32a60458521194f 0xa222fbc5f70d11 0x254a655c07f045e 0x17dc4ad8ab912ae) (w 0x91410c8c9e8bef 0xc4439049538b76 0x2fe446c4957861e 0x2ae61c8832492b7)) (q (w 0x1aa64fc40110e9 0x170444a406b8d72 0x22564b38b548d73 0x1bd612686a90de9) (w 0xc72656c9ab0639 0x13c2204caf8432 0x32b610c8cac809f 0x2eb62c88bad0b19))) (q (q (w 0x47a658c4011625 0x1c842cf411f8622 0x32d608281549967 0x86e10d84070b21) (w 0x32de123842d0b45 0x32e638382430d45 0x32ee082810f0d55 0x2fba65ec34f0691)) (q (w 0x135c2934cbf806e 0x1aaa660c57b0af2 0xdd40c04cc3807e 0xf0c1dc87088303) (w 0xee6045889886eb 0x32921e1c06708a5 0xb5c2ce4ca580fe 0x86444242d785a6)))) (q (q (q (w 0x331611d8286910b 0x331e02c810f02a9 0x10bc01b803f04e5 0x78c0858c4e9993) (w 0x1aac21684f49997 0xb8c1304ccd9976 0x23dc1ec81d7009a 0x19544a642e383e6)) (q (w 0x101424384de999f 0x214447b8830890f 0x1b243dd4cd19076 0x2512364c5f3052a) (w 0x129c30b4cd38caa 0x1f0c1338aeb0b46 0xb443d887b7167a 0x168e6668697094f))) (q (q (w 0xfbc0ec84d50af5 0x1eec18c837306de 0x1aa43c385430a5a 0x14dc18d8967199a) (w 0x1d143bf47b78b02 0x2fb425285430ad6 0x1edc08284f309ea 0x259c3e8873b0d2e)) (q (w 0x120c1f98ccb0f8a 0x26c4271840709c2 0x1eea3dbc65f0f8e 0x32dc3db4cd58a5a) (w 0x1ede32f87c51406 0x2d2e513842b1695 0x8543084cd788e2 0x335a308caeb04de))))))) (q (q (q (q (q (q (w 0x41465d80050d92 0x1edc0f4853b189e 0x259c2c08cb70d32 0xfcc18d87c51406) (w 0x138c20384e10906 0x1ede32f87c71362 0x335e32a86991299 0x1f0a66cc1ed00d9)) (q (w 0x9ac5f684a51676 0x41465a84f309ea 0x259c3e886d70b46 0x120c1f987c51406) (w 0x26c4271840709c2 0x1d722d1c65f0f8e 0x1435186c91696 0x1eea59dca0312ce))) (q (q (w 0x1f0c4568677062e 0x13cc27a826b094a 0x14e459d8105196a 0x1b5c2c08cb70b46) (w 0x280c4b387990fa2 0x138424183f30f8a 0x1f1c4d884e3080e 0x150a177c2ef0cbe)) (q (w 0x335a18bc70d0f06 0x7dc44f45a38f6e 0xbec177880310ce 0x13b426e865d0b46) (w 0x14dc665831b0296 0x197c3e389b109c2 0x2fb43c385428b47 0x259c27a84f11976)))) (q (q (q (w 0x138c24183f30f8a 0x1ede3e389b109c2 0x202a456c4d508c1 0x2cfc4374b4b967e) (w 0x1a5c44f8b4b03ee 0x13b426e8b4b8cba 0x1edc0f4815900c6 0x1b5c0a588ad0842)) (q (w 0x138429b8ccb0fa2 0x1f1c4d884e307fa 0x150a65ac5d10cbe 0x1edc6648cd788d6) (w 0x32ec0f4874b0f0e 0x32d402b815502b2 0xfcc3e887030dae 0x26c427084e30906))) (q (q (w 0x1a642cb865f0f8e 0x26c427184070802 0x2d2a65ac65f0f8e 0x10ba5a5c14b09da) (w 0x1d2c3c3854308d6 0x5640878cbb03d2 0x1084456805702aa 0x332c26e8b4a8e97)) (q (w 0x1f1c4d884e10a6e 0x168c65a82fb0cbe 0x1a6432a8b068b47 0x1f1c4d884e30b0a) (w 0x18422d1c5a30cbe 0x15ac14a8b4304d2 0x1cf43a286cb085e 0x1a642a14295894a))))) (q (q (q (q (w 0x1f4438182950efe 0x332c3e28a030f32 0x1004270848307e6 0x1f1c4d88bed09c6) (w 0x2d9a14ac0590cbe 0xbbc135842f1686 0x120c1f98799052a 0x2fb4271840109c2)) (q (w 0x129432f87c71362 0x43c59d426b80b2 0x7a429d8c4f020a 0x138c24183f30f8a) (w 0x197c3e389b109c2 0xbbe2d18bb6852b 0x21b22b5c6551179 0x186454345a38caa))) (q (q (w 0x23ac43689610c23 0x17c4364473d8caa 0x2d742f78c848e8b 0x1c12543c2450f96) (w 0x2d743a382691686 0x32fc5438c5b085e 0x2fb42418401080e 0x1cac27084e3146e)) (q (w 0x1e644d887d10dae 0x12941fb8a030f8e 0x259c08884f317de 0x2edc134c65f0f8a) (w 0xdcc18c42ef85de 0x9d4166825286e7 0x129436543f784e2 0x2fb42a187b70efe)))) (q (q (q (w 0x26c427084e30906 0x1640aa4b3b8f8e 0x10ba5a1ccbb0d56 0x2d0c3a384f50006) (w 0xe23887051976 0x36a3a3c03f04e1 0xc540f381e10302 0x1afc355806d1642)) (q (w 0x101c65f84710db6 0x28dc5f684830802 0x129427084e312ea 0x79e08884f317de) (w 0x1eec11382910631 0x1bc4376852d07ee 0x824034842317ba 0x32ec35286a10d52))) (q (q (w 0xfd408781050222 0x2d2e241896709e2 0x2d245b3c3ed04e9 0x1a945dbc01f0042) (w 0x2d2a5eec3f5084e 0x41408880050e8a 0x259c27883f5021e 0x2f762418bdc9697)) (q (w 0x138c5ee8bb71695 0x1c0c36b831b09c2 0x13c43e389b10fa2 0x41432f87c512ce) (w 0x94a5eecbcd021e 0xaa41138273051e 0xbbc5ee422787ee 0x2d2c21386a484a7)))))) (q (q (q (q (q (w 0x13c41fa810f020a 0x11c2147c48312ce 0x1a943a28b570942 0x4441f98cbb000a) (w 0x2d9a3a2c4ef020a 0x2d2400f87030042 0x2fb466384830e8a 0x1f143e7875509c6)) (q (w 0x1f4436b831b05de 0x197c3e389b109c2 0xfb45a44b4b84a6 0x201426b857a87db) (w 0x18c0ec87411232 0x313c252806900be 0x120c5a584f502aa 0x138c5f6853707e6))) (q (q (w 0x1f4436b82ef09c2 0x1f144b387c71362 0x1eea129c2530cbe 0x1bb411346718ce2) (w 0x201635086a90de2 0x24725a4c659160d 0xaa41394b4b8caa 0x196445a42a984e2)) (q (w 0x1a92129c25305de 0x1d02177c01f0892 0x554252801f0892 0x13cc5f68b6789ea) (w 0x2f7627084e30906 0x864192838d18e5 0x215c4d788d6996b 0x1a5c65a88c1197f)))) (q (q (q (w 0xfd42a1846b18b6 0x19f633e8324996b 0x32d2664cbf70432 0x1e6435984010d32) (w 0x42c087811101fe 0x26c427084e30906 0x2d0c3d887870f8e 0x1f144b384f107ea)) (q (w 0x1f4436b8bcd020a 0x23aa66dc19d0cbe 0xd2c66ec8e30ca2 0xc3c5b58a43047a) (w 0x150c237852d0f76 0x6745a1878701fe 0x109c35482070dae 0xfd408781050d4a))) (q (q (w 0x444241896709e2 0x26c427184e1051e 0x1f143e887030f8e 0x336c34c8bcd0cbe) (w 0x215c5a088d6851f 0xe3c1924a439182 0x290c66fc21919b7 0x1e643598cb50d2e)) (q (w 0x120c085811101fe 0x1ec43c3810f09c2 0x259c27883f51686 0x1b5c5e681050f8a) (w 0x26c427184010fa2 0x20e25a1c65f0f8e 0x1acc5a18a711992 0x1f1c4d884e10fa2))))) (q (q (q (q (w 0x21425a1c28f0cbe 0x20c45a08cb58d2e 0xbbc0ac81e91076 0x1f4436b828f1686) (w 0x42c08781050222 0x259c27883f5179a 0x138427184830f8a 0x2edc32f87c71362)) (q (w 0x1f4438186d709c6 0xdac32f87c71362 0xa3e32e814b04a6 0x158c00185810529) (w 0x1b5c4688a431676 0x2fb43e289670fa2 0x1004270848307e6 0x197c3e389b109c6))) (q (q (w 0xe3c59d400384d2 0x2fdc10c83250bda 0x138c1f987d10d66 0xa5632f87c71362) (w 0xe14a8ccb0005 0x259c468874516cd 0x56214ac3f3198e 0x1a943db806903d2)) (q (w 0x1b5c663810509de 0x138c24183f30fa2 0x1d163e389b109c2 0x17cc2f883110f75) (w 0x13d40aa8bdd05de 0xc14a87450f6f 0x1f3c3aa87c512ce 0x2fb43e886d7198e)))) (q (q (q (w 0x1384271848307e6 0xe32f87c71362 0x32ec2388563197d 0x5523a2c8d101fe) (w 0x332c3a284f504d6 0x1b5c66482691182 0x1f144b387d10d66 0x138c24183f317da)) (q (w 0xdac0018a7109c2 0x197c3e389b1051e 0xe32e814b04a6 0x56425d81d90aed) (w 0x111c0348b570a4e 0x13b408284ef0d4a 0x1edc1f98cc70296 0x331c4b384dd052a))) (q (q (w 0x120c1f9853717da 0x1b5c00184e109c6 0x1f143e389b10fa2 0x94c32f87cf0eaa) (w 0x2352001c28f0cba 0xfb2134c8cd0ca2 0x138c01082750dae 0x1f4438187c71362)) (q (w 0xe001805f0cbe 0x9ae1c6821d0649 0x3fc1b589af1775 0x42c42a81111152) (w 0x19740a58253179a 0x1744456428f8006 0xfb601b8cd8852b 0x32ec27a8155189e)))))))) (q (q (q (q (q (q (q (w 0x3fc4d745778d7e 0x158c27a88bf0d7f 0x22a42bb8471094a 0x1f3c20381e70802) (w 0x259c3e886d70e56 0x120c45c88ab0f8a 0xa3c5f684e109c6 0xdac32f87c71362)) (q (w 0x19740a58ccb10aa 0x150a2bbc00304a6 0x56419281e90722 0x32ec3bf801f0042) (w 0x22fc2b184710d96 0x3fc08888a9135e 0x332c42a857717ba 0x1f4435986d706d6))) (q (q (w 0x22e445587c512ce 0x2fb427084e30906 0x26c400188a7051e 0x52c129865f0f8e) (w 0x195441642538cba 0xec45a5428f902e 0xdbc2bbc3ef03b2 0x1aac1b98319094e)) (q (w 0x16043dd80d90d52 0x44c39e43199406 0x6a418c8c5b199e 0x13c401e84830a6e) (w 0x15da18cc28f12ce 0x2dac1378215073e 0x9143dd832f0626 0x1aa462d872d0b02)))) (q (q (q (w 0x14dc0d48319022a 0xa3c4b384f1007a 0xcbe2908bfe8633 0xa3c18c8a511072) (w 0x11ac296853b0a72 0x1cec3e28bcd04a6 0x14dc32f87d10e06 0xc6620084070b0a)) (q (w 0xdbe40c8b41101d 0x20b21b9c1150226 0xe7e40b86550d32 0x2d0448f446b84a6) (w 0x15de46e84a790be 0x1f0c0ec826707dd 0x185c2ff83b115d6 0xa4c1c283770aee))) (q (q (w 0x16043dd87150522 0x364089842f0a86 0x1dfc3d687b3022a 0x1b2c38286ab0e92) (w 0x1cec0d484710eba 0x14dc3e28a030fa2 0x101c01e84e10906 0x1f1c4d884e30802)) (q (w 0x135422e42678cbe 0xfba149c5d10523 0x7040be819f16d6 0xecc3bf854303be) (w 0x44c1a486a90d3a 0x19544758ab306a2 0x1cec07f82530352 0xf424187d10dce))))) (q (q (q (q (w 0x197c3e2896709e2 0xdde18c8407179a 0x7d422e85d110cd 0xe1629083b109aa) (w 0x2c0c217c521180d 0xddc1968655160e 0x99c25485850a6e 0x1384271831908d6)) (q (w 0x2f3434b87c71362 0x1f144b384f104a6 0xa4c46742678cbe 0x290a1bbc4210856) (w 0x11c435581150226 0x99c528852106ee 0x120c1fe82530352 0x1f144b384f1007a))) (q (q (w 0xc642038585179a 0x26c427084e30d2e 0x1a64235865f0f8e 0x1b245438c5a84cf) (w 0x17c43dd80d9000a 0x99c2f9846d08de 0x94c0d484070802 0x120c50187d10e56)) (q (w 0x1f1c4d884e109c6 0x1f144b384f1007a 0x89a133cbcd0cbe 0x1b2c3ae86e90de6) (w 0x1eec19882a88633 0x1ba437b82268553 0x290a105c20b0412 0x4540898ab30caa)))) (q (q (q (w 0x120c0d4803d0d4a 0x1eec2968318844f 0x36640280d90416 0x824376852d0551) (w 0x45435586a908e2 0x108c224842701b2 0xf424181a9044e 0x8261a8834a81b3)) (q (w 0x1944466420b99ba 0x8f407f820a844f 0xe1448e420b84e2 0x82c5e582450caa) (w 0x7c010827104d2 0x1c0c5e680d90806 0x10841fe85370fa2 0x197c3e2896709e2))) (q (q (w 0x108c64240d98d2e 0x1a6406c420b8806 0x1f1c4d884e109c6 0x94c133839f0cbe) (w 0x194434c895481b3 0x99c06c82a9927e 0x99e1b887ba81b3 0x23aa18cc16708bd)) (q (w 0x303a198c82d06a2 0x824475437783fa 0x11ae60787fa870b 0x11b62f985f10f75) (w 0x2472235c3b108d5 0xbc4383446f8a42 0x84c1c6832485e3 0x13542ee845c8be7)))))) (q (q (q (q (q (w 0xad42ff46178a42 0xad610c8719064a 0xfde224842707ed 0x864186821312e1) (w 0x1b9e3288a528d93 0x211c49e887112dd 0x19442fb8947111e 0x172c49a46ed8dce)) (q (w 0x25844a2894d0de7 0x82c29d85390dda 0x8643528447084e 0x1bb621084830a6e) (w 0xfdc33d82b50d49 0x1ec437886ed064a 0x3fc0d486ab0d42 0x1e643e886b30e06))) (q (q (w 0x26c427084e30906 0x259c278803d0f8e 0xfde5e6865f0f8a 0x238c4a38b4110c9) (w 0x21b237bc9cf0ddb 0x1bdc4b088eb1682 0xc7c10c83810cf6 0x14dc18881130642)) (q (w 0xc941f482748def 0x1bdc1fb8217003e 0x1f1c4d884e109c6 0x197c3e887030d66) (w 0x1c6415443f7979a 0x1f4435983f70bda 0xaa632f87c70f32 0x1b2c3a184230815)))) (q (q (q (w 0x120c2a1877f0f06 0x109c387820687ef 0x1c3c338440b8846 0x3622f6c4230816) (w 0xaa634b82530552 0x19c629e85390eb9 0x9c2178c2f705e1 0x1c1c17882cd00d6)) (q (w 0x1c1a035c1a90d46 0x335a166c3b70782 0x1ac13742f188d2 0x3352035c1a90e42) (w 0x864241820b040e 0x11b44e584e109c6 0x1c1a17bc427061a 0xe341c1826f047e))) (q (q (w 0xc76186831d07d2 0x1f143e389b105ed 0x197c3e886b30d52 0x138c24186a487d3) (w 0x8641f486a589c2 0x1f443598703063a 0xc3423687c71362 0xc76351865f0f8a)) (q (w 0xdc629683710ebd 0xfa643685591061 0x45412981a90639 0x85c4e5431d8236) (w 0x1f44359831d0a5b 0x19444b0431d8cbe 0x13c418e80d88def 0x197c5e687c512ce))))) (q (q (q (q (w 0x99c18f40d98552 0x102c10583110bda 0x85c66d854284cf 0x11c438686ab0f06) (w 0x1bb42b28113022e 0xf0a154c651127e 0x15ec404891d0976 0x306a18ecc0f0762)) (q (w 0x2bf43e98809037e 0x7640fd81ff03ea 0x13bc154882d063a 0x2daa0dfc5370352) (w 0xea40ef83ef061e 0x1a342a183b3071e 0x1bb4387870d0f06 0x99a154c651127e))) (q (q (w 0x251430b891d0852 0x12941548955105a 0x6a40df84f50842 0x259c3e886b30e76) (w 0x2fb43e787550f8a 0x138c1fe84e10906 0x6fe32f87c71362 0x251a026c04d04c1)) (q (w 0x6fe0df89610ca2 0x99e1ff84290415 0x362154c52117d1 0xbc20dfc253037e) (w 0x2ce41c787af0ec2 0x17cc19285930bfe 0x864270871917da 0xcbe2ac832e8787)))) (q (q (q (w 0x1d1a205c1f51061 0x2cfc4334593806e 0xec01982708bdb 0x6fa138c59309ea) (w 0x36412981a90786 0x1e644d887d10d66 0x227a0dfc65f0f8e 0x1a5c0df43c383e6)) (q (w 0x164e1078346837f 0x1a722ffc3110d55 0xfdc3bf84f5022a 0x36a30bc4830a86) (w 0x168410340db822a 0x11c411f87bb0956 0x1b240ca875b05ee 0x1435486a50d56))) (q (q (w 0x1f3c1c4819f01b6 0x11b42968a030e56 0xc7c5f68c410f8a 0x13842718483061a) (w 0x272c10987c71362 0x185c32f87d10d66 0x26c427084e317da 0x1acc29689670f8e)) (q (w 0x31043e2846d0fa2 0x3640d4865f061a 0x272a002c253037e 0x6fc00281958432) (w 0x1632f87d10d66 0x120dfc6191921 0x19544aa40058d32 0xbde32c8944840f))))))) (q (q (q (q (q (q (w 0x1944669452d91aa 0x247c4dd899c8c2f 0x9a430b852c8d93 0x18943444617800a) (w 0x1c3608a8b1e8c4b 0x1d543c584a50639 0x21b40fa89550f9e 0xa962fb82a4863b)) (q (w 0x28d2396c5f712dd 0x17dc1d0473d8bee 0x1d0e2fb8a408743 0x1dca3a2c5f71349) (w 0x17dc36f47478bee 0x1d262fb8b048dbf 0x27023adc5f715dd 0x17dc00647618bee))) (q (q (w 0x4e2fb8012801b 0x2e4a00bc5f7002d 0x17dc5b247738bee 0x1eb62fb8b6e8f07) (w 0x2fc23d7c5f71819 0x17dc61547b38bee 0x20162fb8c5e8f6f 0x1eea0dac5f70369)) (q (w 0x6fc44945f78626 0x21c6107888f114a 0x1ee22fbc66b0bed 0x1a6430b466b801a) (w 0xf1c3c5461784ca 0x2a1a1e3c3cb13a6 0x2dd465b84870436 0x99400181a90b02)))) (q (q (q (w 0x1e644d887d10e56 0x10f43e28a030f8e 0x108414943cb8c2e 0x45c4a684f512df) (w 0xdbc4174971996e 0x26964ff865e86df 0x13d404084211549 0x1a8c06b81130f1a)) (q (w 0x2a9206bc5210eba 0x25c406b8077156e 0x101c2028b070a42 0xcc42b284e307fa) (w 0x16140d48ab311d6 0x259c3e389b10c2e 0x14ac32f87c51406 0x36434c89a5051e))) (q (q (w 0x19541328003000a 0xcc6290899c81af 0x1414780d70f4e 0x1a6430b85850006) (w 0x14dc32f87c71362 0x35e34b8265134a 0x1e2c64a824314f9 0x1cac00181a90796)) (q (w 0x101452580d70fa2 0x197c3e389b109be 0x99406c84a50c2e 0x25c600b878c8f4f) (w 0x132c25f87b7001a 0x15844368a0d0f6f 0x148406c87a70a52 0x1f1c4d88a4b123a))))) (q (q (q (q (w 0xc41686170cbe 0x2c0a3d3c69904ca 0x24743d384f518f2 0x1f1c4d886171496) (w 0xcb432f87c512ce 0x994001882d01ae 0x101427147a78d32 0x185c00181a9062e)) (q (w 0x197c3e389b10d32 0x270613280d90a56 0x11a623485650639 0x90c322821b0d45) (w 0xef453e87f90e1a 0x270429f831d0eba 0x1e9c29b852b08d2 0xc0d480d9105a))) (q (q (w 0x1f4439586990c2e 0x99432f87c70f32 0x12fc598400381ae 0x195400142438996) (w 0x5c00987948007 0x155459f831d801a 0x31e448f44698a8e 0xf6c3a4461790de)) (q (w 0x233a4e0c68d0f4f 0xf2c00188d7167e 0x36400289a50a56 0xe34b80d704ca) (w 0x994002865511a1 0xe34c800312aa 0x1600182531029 0x310206bc01110b9)))) (q (q (q (w 0x128422640d9861a 0x265c5aa4253894a 0x22c2f389768797 0x5cc2108a9e932f) (w 0x273e290808b1132 0x13544bb83330ae9 0x4c3354a358bce 0x1652520c0170cd7)) (q (w 0x177c1168a878c0a 0x3400b872e953f 0x2bbe11487ac954b 0x1a2257ec5810b1d) (w 0x2c162bd86830c52 0xc2126cb470499 0xd3c0024b1f8136 0x330c27a4b3986a2))) (q (q (w 0xef408c8a7d0e1a 0x24725a1c78b08e2 0x5bc54e8057172a 0x13d443680ff03ea) (w 0xc45e84a50aca 0x3400989709697 0xe0c1c6870892e3 0x2d9e0fd8a9c96cb)) (q (w 0x9543c683a112c5 0x164c1a381390266 0xee25b7c3d9135e 0x7b43f543b98a42) (w 0x1806300859496eb 0x2d0a214c42909e9 0x265a5c9c5650ac2 0x16042c849978a42)))))) (q (q (q (q (q (w 0x28d62908a348b23 0x1d743c5817b0d45 0x135c2be452f8a5e 0xf6e1ed8c04972b) (w 0x2ede2bc85210dcd 0x1a0a205c1fb0815 0x1cf44444bbb8e7a 0x179c5f34bcb8dbe)) (q (w 0x54005885c97e3 0xfa43898b050e7a 0x19cc20588551062 0xfa634683d71682) (w 0x2dbe4368b6f109d 0x21b256ccad917dd 0x14dc32e84ed0786 0x121c17b4bf7909e))) (q (q (w 0x1f4439587f90c8a 0x197c3e387991362 0x2b64252831717ee 0x137434c88eb105a) (w 0xbde06f89a50a56 0x313c25281db0f15 0x23ac4168ad90222 0x14ac17b85410a7e)) (q (w 0xbde32a80df134a 0x2aca243c40709c5 0xbdc0a586550d32 0x2b6632a88ea9567) (w 0x22f448e835b1539 0x2fde241887e953b 0x37c4d2852b0f16 0xa343198594980b)))) (q (q (q (w 0x2d2a319c5df0af6 0x2d2e2b5835b0caa 0x1132603c00301de 0x301c2bc89c90806) (w 0x13d408d81150d3a 0x1f143e789670eaa 0x1a64178877f0cbe 0x102c60284a50942)) (q (w 0xbdc06f89a50a6e 0x7d42d144a19566 0x2ace0018b4a8b47 0x148458382310c65) (w 0x21b43c68075131e 0x13d407f856b06b6 0x3cc0738003094a 0x1d5455984e307fa))) (q (q (w 0x26c43e289670f9e 0x168c32a865f0f8e 0x12842a0853f0f16 0x37c4d2852b0a6e) (w 0x1a6456c44a185ee 0x18ce001856a8b47 0x2002559c655109d 0xfbc17c88090ca2)) (q (w 0x325412489d30726 0xc4c2718267080e 0x1c345c984f5007e 0x26c44b38a7d0ff2) (w 0x1f1c3e2873b0e56 0x14fc1de865f0fa2 0x7640fd81ff1566 0x4642b289a50a56))))) (q (q (q (q (w 0x2fdc18b4b4b81be 0xbe42354b9381be 0x9244e9839307de 0xc4c2718267192a) (w 0x1fe438684f5007e 0x1cac4d8896714fa 0x1f443e387c50e76 0x14fc1de81df0cbe)) (q (w 0x168c08c8b4b1726 0xbdc25085650d32 0x2694295853701be 0x1b7c1d089d8807f) (w 0x315419542f787ae 0x57c36f82290727 0x822235c209068e 0x1fc1c944a184ae))) (q (q (w 0x4b425043938452 0x19546658b6e93b3 0x1afc6274b4b833a 0x19540f48ccb10da) (w 0x2ce41478b4b1566 0xd0c34646bf8c66 0x2d2e29081729567 0x2c4c3d14b6f8116)) (q (w 0x24745838b9395ea 0x9644a68ab316de 0x2ce432c846b047a 0x1e32235c8a10a5a) (w 0x39c079815b0942 0x1afc32a863308d6 0x1e32235c03f0d32 0xd1c09186df0726)))) (q (q (w 0x63a1c9c8a10412 0x109c0b787a900ae 0x9644a68ab315ea 0x2a742008393047a) (w 0x2ce4001852d0e26 0x3cc4ec878c831f 0x1954235818f01ce 0xfc34c86330d7e)) (q (w 0x1b5c0ec8974807f 0x227c40b865f0fa2 0x14dc32e84ed09ba 0xee20c7c03f134a) (w 0x13d446283938842 0x197c3e28967167e 0x229c0fa88570232 0x46b8006)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,544992735355641897),(2,6198790622437203173461),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(19,8560118009301034123397),(22,574473094970082794893888102536),(31,42372813793779918218292926526345879604),(32,124824173590529663033212935),(38,1035923583082487951),(39,1035941177416278159),(40,7969822193993922060423),(53,27038962371691806019827908198121344988148683292676),(72,250091696365714678103039680517),(81,4462669916623847844076646281920645),(84,1067465272343003277),(85,887303695062114436),(107,734173610478960670),(108,1697904891965906951),(109,15827698258650301939731),(111,1491011),(126,954862087519248519),(142,6247153013599625744691190539935750),(143,1744450650321683476025132579864580),(162,963870386419859607),(164,13245230659421577183240),(166,812120100536059364813488463895),(168,3394583733124747935752),(192,10404369016175280226331),(197,986374640124461203),(199,347113272147160369724216377803231929491508),(202,1387164214258737193),(204,136903694680233),(212,548888),(218,4462531253738995512827883386224788),(222,2535556242401824443232662807896093),(223,140203236565158),(226,118211392749703),(229,118761215746193),(243,39190326541199315507543640824677730869109844148249),(257,14496768145),(258,20737630312),(259,12147720299),(260,824258248752439446),(261,144294679154210597108698960016868626284550),(262,108312969494662),(269,107598235323386772274356229),(273,10773132750418941878276),(274,10773348923201055662084),(275,139100301328436),(282,828761848849604741),(283,8707908163811694452869),(285,1026919682631049348),(289,1144034166146932862),(294,7261830578286269596025549368918039),(295,10847144907794660253702),(296,10847144912192706764806),(297,12101532538946816909380),(301,69823362217059870284521639),(302,127558852468911),(303,819750800968704134),(304,1035923583082487942),(305,1035927981531652230),(307,2150158273491421285300415744196626),(308,98964368818228),(309,169331569106989),(310,17114800359),(312,103374078517964623246032903),(322,267426484283635815526437519368),(327,83571205636120),(328,1044953874296258756),(329,1040450274668888260),(330,1040442028130336904),(331,1751958533056086060),(336,103915929854108),(338,102266259734690),(340,13490192537),(342,7261835529744121302002566739337252),(345,37480722203628425615786021),(346,7383678602129042596359145750175785),(348,128452353101016640017170444),(358,1783483730783207455),(360,13208337187768912715823),(363,13208337187768711503919),(364,130870278536229392593764366),(369,77077507326957617738391702),(375,247610980067397176060280905734),(376,1567320846287626268),(379,5172487397643522999219932435292308),(395,307041169708493860410606764060),(396,534852968530387177593910796437),(398,1035947774888738918),(407,139101711081625),(408,14765596825),(409,125359158239381),(413,257522661221262928768196198422),(436,1116994424628510761),(439,684616416216989720),(440,15053110685878018875453),(441,9408524072565598248979),(442,1819524075560099884),(443,14765236369),(446,170982246203442),(450,76169005104757981714546742),(457,110512261242951),(463,83571004309528),(464,851279847053607069),(468,169328347856925),(469,138551150149807),(470,138551150149788),(471,1135011021691650204),(472,120959769247897),(476,110514207531161),(481,74961518347386320195920024),(483,17614197995915266153719024705901805612),(484,89767428043307229095829545),(485,1535784103621238806),(493,1148514122985627798),(500,631425891345832028581082152988),(502,653654104027051669067353104388),(504,80273342496835),(507,168797668292200872429664898447055129903108),(508,887298196832829572),(509,896305396087570564),(516,11953868503918762827780),(517,88520953937948),(523,1026937276964864197),(524,954875284611965060),(525,1026932878649892996),(526,1026937276696404100),(527,1026937276964839556),(532,1540278906215645191),(535,120959769239705),(540,1121523315305422983),(542,206716307021865),(543,963883583378350214),(544,1035941177416278150),(545,1035945575462789254),(546,1035945575865442438),(549,815235655193903188),(551,2695489),(554,31435797966661148203360264),(564,1148557008033136742),(565,42372793598035789276558356668536512564),(566,27716837426),(567,1135026413377650760),(568,15053020595190753755202),(570,923326993851793540),(572,932334193106534532),(574,1148556459015700687),(575,986377388634980484),(576,119860593524899),(579,186923755413509),(583,170978085085234),(593,13208337187768711651407),(595,900820539244347422),(609,8781582534722819711121),(628,1040449724912705683),(638,118761685573767),(640,9187518998432269648040),(641,118210990121095),(662,138546787418164),(663,20937491104262596397206989831781007364),(664,302085178237183191116620750877),(685,139101979771037),(693,99517077618728),(695,120960776265929),(699,900789199538929694),(705,127007083143303),(712,13134550211474074664996),(713,104465954168995),(721,100067705823286),(722,1076488417469587590),(723,267426484283635801780595769380),(729,1148545463832068262),(742,1040457421293019305),(757,9150634525732254580777),(758,140198336577566),(761,169328347815977),(762,1135037413527748780),(763,1860055372157902903),(767,15089733919010300411908),(768,1139538264443093156),(774,1035932930072174726),(776,140203236188319),(777,14497218653),(779,1143998426447937566),(782,981902380337037398),(785,17114652879),(786,17114652847),(787,1144045712428351662),(793,54710092002083617792254037),(796,125907571515525),(803,153933574250518),(819,7563957791726800871560),(820,886396201694690895436865437737),(821,8043708269822869651508),(823,1387164214124494853),(824,119688268305299409180672066),(830,11363757359288130379812),(840,1396146124410314777),(846,1751936540138848260),(847,136897519493157),(848,1769950938648330244),(849,1787965337157812228),(850,841829452995819740649658302468),(851,15237249312708716838931),(852,1823994134176776196),(853,1842008532686258180),(854,229254349103172),(855,27985150037),(856,3514653),(857,3547445),(858,126941269622481847775969294),(859,228700566265864),(860,255046176864326375480163336233),(862,3252489),(866,3481873),(867,3547409),(868,1144035261899849800),(869,14352044320389790793794),(870,118761148981408),(874,3514649),(875,3547417),(877,3350811),(878,3481959),(879,1148522920622260386),(880,16979525716),(881,3547421),(883,9334953321283770163254),(885,3252517),(886,1026889990984351774),(887,3186983),(889,140203236565190),(890,487301631484059930168359232224634370834436),(891,139653345689724),(894,3449129),(895,3481897),(896,31133566489239492302766102),(897,3547433),(898,14499618272979467206722),(899,1783483730447679532),(900,1819512527466643500),(901,1842030525603495980),(902,1396163717401862163),(903,14942340130748496445506),(904,13208413748962577801223),(905,6752269527285920596103),(906,567611925880340233244861591718628776427570),(908,107605761626497342771732521),(909,2287666510257906286624),(912,2150190453584585897409895756611588),(913,11474343214599618478088),(917,3547447),(918,631425893301488660818970255510),(919,756685010740740136),(925,3547457),(926,1139514621251829917),(928,2150183033198643116711202311913476),(929,9298230997419579539660),(930,1148544910116536479),(931,105015844151461),(932,1148513574035144863),(933,209542068742991234879090823256888440174045121889902596),(934,3449191),(936,187468410437640),(937,3481929),(938,3514697),(940,1139538263033618577),(941,9408668240540165488790),(942,14610298737421724516418),(943,15053110685878018850874),(944,9408879910273145970824),(945,1026900988382969956),(948,17114316911),(949,139654620749944),(951,32644834507276464907952164),(953,77077802695561169266270353),(956,1139529466739499168),(958,2941269),(961,65894390187793823386845316),(962,900800198816596040),(964,954843394345042004),(965,311992929939422357805041467422),(966,1134987379439861884),(967,1143994578694602878),(968,963850593599782998),(969,819735405523927094),(970,1035908187637710950),(972,3416421),(973,3481957),(976,968375087236669593),(978,12148039800),(979,1148522919883980959),(982,140200014872738),(983,1148548759145513122),(985,77075699519013497903227025),(986,684627416702812184),(987,1135026966892191868),(988,810728206269186100),(989,227057339220018),(990,657604719426961424),(991,3209981195945246973981),(992,126034354072493372836585513),(993,544994935452770340),(996,3449209),(997,13208364209366676987945),(998,1878069770868924493),(1001,138548934582325),(1002,1026930674324283433),(1003,6247244621162532862840330510188548),(1004,6247244621162532862840330510475270),(1005,1117012568181407864),(1006,3121473),(1007,382843355748802610),(1008,12581242475300793319484),(1009,3383679),(1010,7268841412844082880644),(1012,900803498021822473),(1015,9150409303414520447096),(1019,188570271129650),(1020,1396163716932059167),(1026,119860794368133),(1032,1035953266741813289),(1037,9150490359409638965264),(1038,1044962120432017577),(1049,74960817064825511073480744),(1050,1544768760739938326),(1054,120960776249545),(1055,544992733543440434),(1069,1148545462221480112),(1070,711649014467035166),(1080,89618654216292),(1082,107598235332395619655786537),(1084,1035937876733272169),(1087,66527433498692),(1088,125737693547830018713509961),(1090,1950114167680049193),(1092,139102986404013),(1094,139103791849648),(1096,187470759501860),(1098,1860043276791914518),(1100,972888033719558280),(1101,12618036865012607426579),(1103,9150575970139931672728),(1105,423386195876323350),(1110,1044945627757707400),(1122,8486403092793753395252),(1132,8486475169637231820934),(1133,1148547662855143593),(1144,9371972920119111884869),(1146,9371972920119112179817),(1147,1148518521434792086),(1148,8412670170691841892436),(1150,139654889177209),(1151,14765719757),(1152,17047715961),(1153,1040432681274646678),(1155,1116972980930379896),(1157,98966516506685),(1159,14765719759),(1172,981901280825409620),(1178,140203303690438),(1184,1026940575633997924),(1193,38387195256937462955900969),(1195,2150190453584401461496005454520324),(1197,1035946675981107400),(1201,6936804533563372576901),(1202,169328817659957),(1203,3383639),(1204,3383607),(1205,2547993),(1206,2287643992258695602198),(1207,1040450274668871751),(1208,1135026966690889852),(1209,131401304367238),(1210,1261055728110796825),(1211,1044953874296242312),(1212,2810137),(1213,886458763938104537795170590758),(1214,3468379716618840883208),(1215,1396149973036736534),(1216,11437373172956055117855),(1217,118761685508249),(1218,1540278906014588959),(1219,118211393167510),(1220,1144045712428294318),(1221,16711122996),(1222,12147720312),(1223,7969822189595405762696),(1224,13208364209916567396422),(1225,119307280253000),(1226,119305065267224),(1227,110514073313433),(1228,227799103071384261606997467148),(1229,65288783422205409042309253),(1230,14765719753),(1231,23019036740),(1232,1121515067961442473),(1233,833250051756556328),(1234,66527433556053),(1235,119307279958088),(1236,2941271),(1237,2548021),(1238,108202919607636519910301769),(1239,1148519072331456662),(1240,3416405),(1241,1391646373744869408),(1242,1040450275608436886),(1243,8412616103304641421340),(1244,27808430103906763799765004),(1245,1144033612632408136),(1246,977367990826237982),(1247,1044953874296258696),(1248,140199276593311),(1249,16711753912),(1250,118761685508243),(1251,130857723297873),(1252,977366891314610204),(1253,169328482099236),(1254,9150274193224595308596),(1255,103370573996923676114714711),(1256,16979230772),(1257,262470492037476332793191841836),(1258,16979525684),(1259,7933005284632488460420),(1260,824258248953766023),(1261,3210012724991399206943),(1262,70125040170545079710187655),(1263,391846156621488159),(1264,833250047327371304),(1265,574473094970082794893887996036),(1266,127558852092039),(1267,3416373),(1268,833258850064728118),(1269,154485410668594),(1270,2793781),(1271,187470289715236),(1272,382843355279015972),(1273,382843355413258276),(1274,3984965149814424248388),(1275,3837377684775725727780),(1276,824258249356419222),(1277,3514709),(1278,139102986403949),(1279,25300795477),(1280,6789108968389319229576),(1281,3383655),(1282,2941285),(1283,11400358071124277542924),(1284,139102718132429),(1285,118761215754333),(1286,118761215746201),(1287,120411020066971),(1288,1148518522441425049),(1289,1071984268623323333),(1290,120960977182867),(1291,8560118007651766665352),(1292,1139538263033618601),(1293,1391646373409341462),(1294,101166009729078),(1295,9371635123209427206198),(1296,113260906135695),(1297,1121498015665127448),(1298,1337603178216423456),(1299,465523892308108917260761160676294680166404),(1300,108202919607636520111628361),(1301,1387141674270367780),(1302,1148519072331456665),(1303,972895730301067411),(1304,139102919057565),(1305,1396149973036736550),(1306,8412620614055658430600),(1307,1261055728110739464),(1308,3514711),(1309,2810167),(1310,169333179736117),(1311,130857454665901),(1312,981897982156111924),(1313,810717205783543838),(1314,3210048751039303434262),(1315,257515709381291302889053274120),(1316,238046415101960),(1317,1531279404817883209),(1318,716158662482231443),(1319,7010605009111549714582),(1320,8412616116498780954676),(1321,8412616117598292582454),(1322,15975348768584749072392),(1323,99135754459968184181399577),(1324,120960977199261),(1325,2531609),(1326,423386195876372505),(1327,7379454324941129851014),(1328,4685720721840937361433),(1329,22079512644),(1330,756683907134595081),(1331,2793753),(1332,2810165),(1333,257506036793998641153001570312),(1334,154487222747158),(1335,391851654179455001),(1336,186925366026269),(1337,14765695177),(1338,187468880224278),(1339,414377897109954582),(1340,18858344533),(1341,14429659281),(1342,1396163716931960863),(1343,6715326459403781218327),(1344,154484940881956),(1345,1261048029985841157),(1346,1396146124611698710),(1347,1044961020786090148),(1348,169880721203268),(1349,62870636653085369849487502),(1350,7379409246058533036055),(1351,7674624745369370738828),(1352,386578382959305069783817540949021254983697),(1353,1121523864054464665),(1354,2941225),(1355,1396146124611698719),(1356,53199193175658590463164552),(1357,1135011022027194523),(1359,125907236135081),(1360,170979897163798),(1361,4612140928723895902261),(1362,8043708269822064246824),(1363,27808430103891370167156744),(1364,139650795937950),(1365,963857191877664901),(1366,15348159487672958091272),(1367,9150553435095270719608),(1368,423388948346871830),(1369,140200014831767),(1370,12544812889799286923316),(1371,109413756493959),(1372,169333179719716),(1373,187472571580438),(1374,3800443658184346378262),(1375,309517654655852345189688967228),(1376,85837127803408787548921885),(1377,14497210528),(1378,1540287703718486089),(1379,972891882479943837),(1380,120411020066973),(1381,1121524414547656776),(1382,65289410679057909577621637),(1383,9372081014208897974367),(1384,7969822190145161576581),(1385,136904701575352),(1386,127558852329543),(1387,127558851551271),(1388,100067705847862),(1389,1148521271623147677),(1390,14430150806),(1391,846777897163235461),(1392,169331434889252),(1393,7932928701997742473352),(1394,257522661221276439567078309910),(1395,7010550965916021211281),(1396,77076031591943567542861958),(1397,13208364209916567396390),(1398,6789226074074929946774),(1399,9408663735840825188514),(1400,792721505079361672),(1401,9371914347487110922366),(1402,13208332683068834390054),(1403,16980336794),(1404,6752319063033396625460),(1405,1693492011779170345),(1406,13134568226422474448932),(1407,2089023),(1408,1396256075908792342),(1409,9297978755151536250903),(1410,1148557007965880480),(1411,9298185943824139460677),(1412,972895730502197383),(1413,140203236188329),(1414,1148544913941913769),(1415,154487558414404),(1416,3394583752916427022344),(1417,27985092676),(1418,10921224649951651635236),(1419,9371702663459204046949),(1420,2089071),(1421,2941237),(1422,968373436358566035),(1423,59243416400319521383055493),(1424,1396149973036507155),(1425,4464580466589988864008),(1426,139100838273117),(1427,1261025489930362899),(1428,3394583745769601490969),(1429,108202698242201285109932073),(1430,118761685901513),(1431,11437229051169969717255),(1432,1144034165945630846),(1433,119996218070693340481052697),(1434,76774722469722402436710526),(1435,586853704731496090487578239174),(1436,55919571480725637013626965),(1437,62642384582627016844557253975935754244),(1438,1639378441399271473),(1439,2089191),(1440,17114259615),(1441,3813849400021209625163525989684357587689463812),(1442,76771438552926975259410462),(1443,13208337187768711176199),(1444,9298059832589212622917),(1445,7416419864085382987912),(1446,207260089524232),(1447,1148545463832150192),(1448,13134568226422474448964),(1449,140203236450505),(1450,1540287703248609302),(1451,99135754491495030974652441),(1452,2089167),(1453,1261048030589878297),(1454,1396163716931960851),(1455,31433842382078812738494472),(1456,7637744768021773295756),(1457,104465886789671),(1458,1819512527668027438),(1459,7416419872881945813140),(1460,140203303690406),(1461,1819512527466668073),(1462,972895730502393991),(1463,7416419872881677353108),(1464,10921224683490514378760),(1465,31133566412661804285370376),(1466,702640708921819161),(1467,70126220906306276918108296),(1468,70126220762173494038659208),(1469,2941239),(1470,18740379517029239962648584),(1471,2029313002488157380616),(1472,1932061834005889032),(1473,1148536114828992671),(1474,117111948312733),(1475,14428987415),(1476,15385071003414905503812),(1477,7674633752568625479820),(1478,8560329690579020873862),(1479,8560262142083443769477),(1480,574473094970082798742581878982),(1481,31133566489239492303028262),(1482,118760745992337),(1483,7674633752569565028492),(1484,17114194079),(1485,7895918079571503816727),(1486,108202698242201286787850313),(1487,7969880750134456926341),(1488,4706088535477877643381044008779910),(1489,1396172513025081391),(1490,1765480330611507246),(1491,7969822202789545279623),(1492,7674638256168252850309),(1493,228700566265878),(1494,7221260807318735326679160785797124),(1495,62265583384414002768642182),(1496,66194592298161547586437254),(1497,136900472963112),(1498,65289410679069454651039877),(1499,626464157513816726592566108214),(1500,76171108312835801694470316),(1501,9335115471767049879709),(1502,136350717173800),(1503,14496825437),(1504,14429708441),(1505,1044961021591658672),(1506,65288783476248604302254213),(1507,65289927187903518518485139),(1508,972895730301067417),(1509,631425892711062246071876206749),(1510,544992735825420310),(1511,7969822190145161560199),(1512,13758627997),(1513,15237506058024617820198),(1514,227055460081686),(1515,13208620914545437368393),(1516,886422498893990006202122821705),(1517,855785096552300583),(1518,56831393532348857358355310152226381846),(1519,12654934865557425012774),(1520,3837377684775725768740),(1521,10478448742390829416477),(1522,227054990180374),(1523,129757942980784),(1524,14497161376),(1525,14430052512),(1526,186923352809557),(1527,1540278906014588953),(1528,129755862401193),(1529,544992735355494422),(1530,3394583752916427022358),(1532,14497276039),(1533,1121506820483260569),(1534,1396185707164614678),(1535,120960775856281),(1536,136904768422041),(1537,136903627563161),(1540,14765711561),(1541,7969961814377993674887),(1543,14765260945),(1544,14429905049),(1545,1071984270166843593),(1546,10920940888539705516040),(1547,990909029970157728),(1548,17114456254),(1550,7416419872882147139734),(1551,127008090284233),(1552,7822126636516986896468),(1553,591805464962424588981524570308),(1554,3210116313281259298841),(1555,716157013214765198),(1556,1121515067961434281),(1558,1860038328989442073),(1559,1540281106178498585),(1560,1261024940040331286),(1561,10330505461644010897425),(1562,118210789040281),(1563,30240126787609),(1564,70124486763723117422649479),(1565,22817710147),(1566,2924853),(1567,188568391852054),(1569,391851652635893782),(1570,549493034635927602),(1571,16711868566),(1572,127008090284239),(1573,3837386693624247951396),(1574,238052656472117),(1575,544992731664162838),(1576,120960775872669),(1577,17114652862),(1579,4464580457243334615062),(1580,107598235323386772274618404),(1582,169328817692725),(1584,792717656788680840),(1585,1261055726500126728),(1586,1261030437799796753),(1587,9150292209824074612856),(1588,257522055762161382530610438152),(1589,5030612055706097990402083015303288),(1590,70126220897290830721892486),(1591,9297992271997732044824),(1592,8412679160296561352741),(1593,7383678546517717019819654160678953),(1594,118760745984153),(1595,178283314408939000453610389508),(1596,13490184345),(1597,20737392725),(1598,247607956756593339174915981316),(1599,138555176222820),(1600,423386197419884569),(1601,1139541563179376841),(1602,262470492037476332790507159556),(1603,118761685704851),(1604,1387164214124494889),(1605,51682885230617),(1606,17614096571487847391846150224063021060),(1607,11437373172956055117849),(1609,89464348029142593159110664),(1610,2150187984958800258232302042628102),(1611,7969822190145161552008),(1612,11437445230550093045801),(1613,93695551328666361425813529),(1614,10330316306611169271816),(1615,881444743842984925567394422825),(1616,65289853400915678338285701),(1617,2150170654704944627616125928456236),(1618,55616823422432118175875205),(1619,7969822202789947973768),(1620,7416419880579332563097),(1621,70124486754712069675884677),(1622,11474329710398611537961),(1623,11363649245956354228265),(1624,229254953082953),(1625,3991977687542609296293890848450006720660520964),(1626,139648446701596),(1628,17613609726801645310645872814238875652),(1629,15089828501747556081668),(1630,855784546662424726),(1632,74961518347386320262987921),(1634,4706083583113257583045430704406660),(1635,1261055727171215367),(1637,544992735355199513),(1638,1012738319093439244299231444996),(1640,50176177573767325092659228),(1647,1387164214124421149)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2751072,get4 s2751072 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2751072 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x261407f83db10ad 0x189446788c516aa 0x1cf458244a1918e 0x2d0c20184e28d7f) (w 0x89a54ec53f0a56 0x20e454e82530802 0x26c43e8872b1186 0x259c3e787550f8e)) (q (w 0x1484463865f0f8a 0x1a6446a846b0af2 0xfc0c789a50a6e 0x1f144b384a10d7e) (w 0x11ac2bc85210cbe 0x14dc0c7869911aa 0x63e01f8877134a 0x26942958ccb0f15))) (q (q (w 0x11ae4d88880844f 0x12864668581156a 0x233c2508bf1118d 0x229c3048305167e) (w 0x128646a86510006 0x230e34683d70d7d 0x1a6434684a10dbd 0xfc43b818f1182)) (q (w 0x101c01b806c807f 0x13d40aa81e10802 0x1af4085815317ba 0x14f429586710f16) (w 0xc14152418f89c6 0x179c14384a185fe 0x1c340c080da953b 0xc8427180210d46)))) (q (q (q (w 0x1cac3e780d9061a 0x1f1c4d887d10d66 0x4445ee41818db6 0xfac19241e783ce) (w 0x2cec00f802102b2 0xc7c1c187148db7 0x101c2c086a30622 0x28b2386c9b109c6)) (q (w 0x52c45e886d18de 0x2ad624184e28e2b 0x1e02582c52b0f16 0x2c1417887870302) (w 0x6063e389b10a56 0x1bbc14b825105b1 0x166c1f383e1071a 0x12b4255877f061e))) (q (q (w 0xc845708325094a 0x418b854302b2 0x2cec241801f0042 0x26c45018c3b09c6) (w 0x1f1c3e286d70d66 0x1a641b7865f0fa2 0xfc4d2852b0006 0x63c2438b3a8003)) (q (w 0x1b5c4d8896717ba 0x1f443e387c517e6 0x2694001865f0216 0xf5c5e542518aca) (w 0x206434c882d0d1a 0x41288813101a 0x2392000c9a50a6e 0x1a3c10086191682))))) (q (q (q (q (w 0x2fc1f783b3113e 0xac43eb809705e6 0x1b0c36c81830342 0x1914010859b0d46) (w 0xea40f48c5d064a 0x13d40878105071e 0x138c3c584a50956 0x26c44b38a031876)) (q (w 0x1f1439d86b30dc6 0xdbc32f87d10f8e 0x14dc32e84ed09ba 0x14fc01f819d0a56) (w 0x315a05fc9a50002 0x10b44c842518216 0x2cfc41288270e1a 0x1f1432886b31406))) (q (q (w 0x183c32f87d10f8e 0x6a4416875d0d12 0x14fc05f856504a2 0x269429580010a82) (w 0x2ad418b4001807e 0x102c2b28699017f 0x26c40a581a90a56 0x2c12128c65f0f8e)) (q (w 0x1d543e389b104a6 0x1b9c47542538f9e 0x1afc31288e485b3 0x237416c844d084e) (w 0x15e42bd85210976 0x14dc43d869911d6 0x94432f87cf0eaa 0x10a216cc9a50002)))) (q (q (q (w 0x100c2ff42f1822e 0x11c417884e3063e 0x230a1f3c1a90aca 0xfa407280ed01ae) (w 0x2fa06bc7151682 0x1a6406b83e98aca 0x14ac29b800305b2 0x1f1c4d8814b0352)) (q (w 0x269400082510cbe 0x28a459f884881af 0x183c4e48651108e 0x1a6442786890af2) (w 0x1f14501825101ae 0x44d285370cbe 0xf9c19888ae81af 0xe3c0a5800310aa))) (q (q (w 0x1f1c4d887d10d66 0x94632f87c512ce 0x1294255859b0bd9 0x7d40a581a90f16) (w 0x22c51a89ce85b3 0xbcc3fa87fb06aa 0x9ac4e983c107de 0x15941f387410b0a)) (q (w 0xc3c010825105b2 0x280c1d483250c8a 0x1cec35989b112ce 0x197c3e887c70f8a) (w 0x7d40ff838f10fe 0x6a4295853703b2 0x14fc01f80010296 0x215216cc9a501ae)))))) (q (q (q (q (q (w 0x10a645483319682 0xc4548b4104a1 0x121e5db88ea84a3 0x166c07f890310cd) (w 0x1e2c25284ab09ea 0x1a2430c8916895b 0x45c29084f5085a 0xf9c3ae86a30af2)) (q (w 0xd5451684ad0aca 0xc440108251090e 0x280c1d483250c8a 0x1f1435989b112ce) (w 0x21fc32f87d10f8e 0x150429f82d9071e 0x40a581a901ae 0xfc4d2852b0a6e))) (q (q (w 0x1a641f481808003 0xcb406f89a50a56 0x432f87c71362 0x161c11240d7807e) (w 0x1a743af86e90f76 0x67c1cc80db0d56 0xc7c27180210712 0x26c406b85411396)) (q (w 0x1f1c3e287cf0d66 0x36418680df0fa2 0xfc000832d0cbe 0x64d2852b0006) (w 0xfe1ea83cf0549 0x266c0458a1f02e9 0x253a06bc9bb123e 0x19544b040d98b9a)))) (q (q (q (w 0x67e00080db8d32 0x1acc36b86990db5 0x138c000890d0fa2 0x94632f87c71362) (w 0xfbc15880c1012d 0xd340c183b30342 0x1a8c12c86c30db2 0xc942cd801f129e)) (q (w 0xe3c322830f02b2 0x41412883a903d2 0x12ac27a80ff021e 0x138c2418227094a) (w 0x280c0cf88d71996 0x1acc37189b112ce 0x1f1c3e2873b0dae 0x14ac417865f0fa2))) (q (q (w 0x243400188bf134a 0x2dba0c1c00111da 0x23c20d0c08b146a 0xf9c36442278ca2) (w 0x21bc428853f071e 0x14ac29b81f503f6 0x26c43e886b30296 0x197c3e289670f8e)) (q (w 0x40c1819f11ae 0x26ec2bc4251934a 0xac629f838f07ce 0x120c428825301ad) (w 0x24342958b450a7e 0x2fa16cc8ed06aa 0x14dc16c82b1121a 0x1f44359814b0a56))))) (q (q (q (q (w 0x1f144b387c71362 0x60c0cf88d70cbe 0x400188bf0d32 0x94a05fc251134a) (w 0x214406b8447044e 0x9444768355121a 0x60c32f80bf0aca 0xc45f869912c2)) (q (w 0x253a06bc9a50002 0x4743228b471206 0x35c1c7887f0752 0x12942b284f501fe) (w 0x1acc4b38a03017e 0x235c32f87d10f8a 0x60c0a58355033e 0x243400188bf11da))) (q (q (w 0xc343fc40bf8002 0x35c1d4818081af 0xc343e8872b0d66 0x2fc0cf88d70cbe) (w 0x2694000890d0d32 0x2fe0108a268003 0x1a220c0c1111799 0x67e22281838966)) (q (w 0x2eea113c6090e59 0x16a422242518c42 0xdc43dd425380aa 0x216a158c6ab0b0e) (w 0x19bc15842d98942 0xac62718321063e 0x183c45b8b6315d5 0x22d436f87af18a6)))) (q (q (q (w 0xdc64398651044e 0x182414682c10d05 0x6d2160c5e7060a 0x42c4164389830a) (w 0x2b644d7865510da 0x434c8bcd01fe 0x42c1e188588733 0xf3e27688191076)) (q (w 0x2f341f3c10b1485 0xe660008399102e 0x205a1f4cb390b45 0xe645e683e907ce) (w 0x6041cf43998002 0x224a1ccc0010732 0x14844c7439f967e 0xfa61fe899687cf))) (q (q (w 0x121e26a85e70c79 0x13c2255c2570f19 0x109c256c7a91472 0x8f412c894d15ea) (w 0x23ac2968385123a 0x3fc3198b6f0caa 0x27840008699179a 0xe12295c0030732)) (q (w 0x3cc32a88eb0956 0x2f3407f852b01ce 0x41cc86990c66 0x2dbc5a484e2870b) (w 0xc07f856b06b6 0x82c237898e8957 0x1e34241853b00ea 0x39c07984e3109e))))))) (q (q (q (q (q (q (w 0x6a458184ab01de 0x3fc2b5835b0296 0x259c27886550006 0x1f1408a811b1362) (w 0xcb432f8bcd0f8e 0x41cc8699070a 0x22c160420b934a 0x14ec13384e28583)) (q (w 0x23142568af4870b 0x8f416088cf118e 0xc1413488db0696 0x2784460875b0c12) (w 0x235443b8003114e 0x14dc1058bcd01fe 0x41cc8699134a 0xe1435f88388583))) (q (q (w 0xf6c2788521118e 0x7d44d889670af2 0x197c42b87c70f8a 0x3fc1608119022a) (w 0x82c43b88d5179a 0x6a434c89a50a6e 0x82e00083990296 0xac4160c0210d49)) (q (w 0xe6627184e10642 0x8f412c859d104d 0x1b7c3d7834d0c1e 0x204c11386451026) (w 0xac43288824844f 0x11be41684e11876 0x209c12c85d90b65 0x84351875d0856)))) (q (q (q (w 0x14ec1c28325103e 0x11bc113880d071e 0x1440c882d06e6 0x280c3e886b301fe) (w 0x1a6401e84211876 0x2f343e2896709e2 0x138424185370002 0x197c3e389b109c6)) (q (w 0x19741e742278416 0x289c14a88e486e7 0x23740ac802100ae 0x14ec1c281e9064a) (w 0x1b5c26e8373071e 0x108461d87d10d66 0x1f144b384f1007a 0xff427084830a6e))) (q (q (w 0x197c3e389b109c6 0x118214acbcd020a 0x26bc47b827d04f6 0x138c1fe891d0f6e) (w 0x2c1c2e6894c84f7 0x9ec223842706e7 0x7cc1ec81d30312 0x138c210884f10da)) (q (w 0x9642ce886684f7 0x1ebc1a6860f047a 0xe6430486450dbe 0xe664298c3b1406) (w 0x100443385cd0dd9 0x214c3968399084e 0x1413d8b411062 0x10843e886b301fe))))) (q (q (q (q (w 0x259c2788699007a 0x138429b84e30f8a 0x42c32f87c71362 0x89c14a8bcd020a) (w 0x245a13dc0010416 0xd3413e8259115a 0xbcc1f783b30692 0x9ac35d870900da)) (q (w 0xbbc35086a9144e 0xc940ac802100ae 0x14ec1c281e9061e 0xa5413d83a9071e) (w 0x120c1fe8227020a 0x1400184e109c6 0x1acc36b873b01fe 0x1f1c4d88c3b0fa2))) (q (q (w 0x259c278803d0842 0x82c5e6865f0f8a 0xf6c35f40058002 0x3fc34c882d0ab2) (w 0xea440681f31026 0x197c3e886b3061a 0x82c5e68119101e 0x1600080050302)) (q (w 0x174c30c83050c6d 0x89e59f894c80db 0x12a438482f30189 0x1d74135806f093e) (w 0x1aa435186a50d76 0xc3c19280210d42 0xea41c7853b070a 0x10a441b87f10226)))) (q (q (q (w 0x1384241803d0352 0x265c4db406f89c6 0x138c1fe884f0ca2 0x7ec32f87c71362) (w 0xbcc4cb87fa818b 0x9ac38482cd07de 0x8435486a30d4a 0xc3c192811d04ce)) (q (w 0xea41c7853b0622 0x7ec0ff806f018a 0x52c0d4800303b2 0x1f4436386b30e76) (w 0xff42708699007a 0x197c3e389b109c6 0x4760098aa4818b 0x280c07f8371106d))) (q (q (w 0x1f1c4d884e10a6e 0x1f1434c8003117a 0x9ee0008bcd0cbe 0x21c26b852108bd) (w 0x77c1c2806f115e 0x10a4089827b033a 0x52c0d480031152 0x10843e886c70d66)) (q (w 0x26c427183fd09c2 0x1f144b384f10f8e 0x140008bcd0cbe 0x307448e406f8416) (w 0x230a13dc14b18de 0xec446e8355143a 0x3fc270853704f6 0x138429b83b11082)))))) (q (q (q (q (q (w 0x9f61b988ea84f7 0xd5448186511279 0x109c200827d0dce 0x108407f827b088e) (w 0x240c48b427b89c6 0x1d7446e842b06aa 0x99c01086a30762 0xe3c29d8311064a)) (q (w 0x314037827b0752 0x1acc07f814b0352 0x13c434c803d0fa2 0x45e687c512ce) (w 0x13842418537000a 0x197c3e389b109c6 0xe3463e406f8416 0xc7c15880c58042))) (q (q (w 0x1bc18681151396 0xf434c84e109c6 0x1acc4d8896709e2 0x2f343e887c70f8a) (w 0x140a581a90cbe 0x1600080030416 0x120c29d801f144d 0x214427184e102b2)) (q (w 0x7e48681d903e6 0xf600280db11ad 0x111c21380d911e1 0x90c2bd406f8842) (w 0x120c29b83170a52 0x23b4271806f123e 0x10ac00188bf0302 0x243434c801f09e2)))) (q (q (q (w 0x259c085886f134a 0x1b5c3e389b10f8a 0x2f34087865f0fa2 0x7e0008005105e) (w 0xe3c29d80bf0649 0x2f34087890d003e 0x259c3e886b30002 0x138c4d284830f8a)) (q (w 0x197c3e389b1007a 0x1d2a00fc005105e 0x17342ec8947080e 0x1bc48f801f129e) (w 0x1a64271848307fa 0x259c2788421134a 0x1f1c3e286d71362 0x604476865f0fa2))) (q (q (w 0xc45f8001105e 0x22fa00fc005121a 0x108400f80030772 0x197c3e2896709e2) (w 0x6002891f0002 0x111c47886990ded 0x1f1c4d884e30002 0x2072000c0050cbe)) (q (w 0x9641a340058bb2 0xf60908388803f 0x3232037c2d5049d 0x10045ee40bf8806) (w 0x5401e40d989c6 0x36e04583e6807b 0xa920c0c4c50af5 0x892105c03f149e))))) (q (q (q (q (w 0x1bc3434225855e 0x1a5c000406f9466 0x234434c82068003 0x3bc5b342078002) (w 0x93e07f88f68487 0x99e2ac81fb1185 0xc3432f846d0f89 0xff44cb891884f7)) (q (w 0x332c27189ad1052 0x21a44d88a031292 0x2d043e387c5167e 0x17bc34b89590cbe) (w 0x239c00188b90be2 0x6000820704f6 0x29c42a0839d0fc1 0x4a40fa81708007))) (q (q (w 0x9ee3d28876840f 0x9f609c8133120d 0xa565aa89a915e9 0xabe2eb8c6d0b61) (w 0xdfa158c74f08a1 0x8a448382a501c2 0x95c1d0832b12c6 0xbdc65e834704aa)) (q (w 0x432782cd92be 0xdc628f89a085df 0xdce0fd852302e1 0x1b7a1c2c3fd08c1) (w 0xe261a38283057a 0x1d6a1ccc46b1495 0x120c18b43cf8fde 0x101404a89b887cf)))) (q (q (q (w 0x8bc1e744298a7e 0x3ea1e7c89d0452 0x3ee06e8007025a 0x241a142c5810509) (w 0x1f6a235c121024e 0x2f44262846f8a92 0x20ca241c57d0af2 0x994195828901d6)) (q (w 0x11f4237449f92c6 0x179c254c89f17a2 0x12b656d82a48957 0x318c295cb130da1) (w 0x120a296c40100ca 0x299c4ba454383fa 0x2fba2d1c4e30ad7 0x3ac52645a997be))) (q (q (w 0x7d45da846a8b9b 0x176648d882b132a 0x17b60f48a7514e1 0x15ae53881e90ad5) (w 0x15fa2f8c84d1056 0x176406d45ff89b6 0x101418b40db9236 0x36e0a580da862f)) (q (w 0x20ac42681e914ed 0xf2e1e58a4a8bb3 0x26c436a8a3917b9 0x2772312c7250e52) (w 0x18ce04583b90bce 0x265c4ce8555083d 0x48609087928cdf 0x1a1e03f80750f19)))))))) (q (q (q (q (q (q (q (w 0x1aee07783a10655 0x28a4226860f138d 0x1c9419a46c7884e 0x5541f68bee8d93) (w 0x44436a8a3902a6 0x10b4125833a87db 0xfb43948b208497 0x1c11d433b8d56)) (q (w 0xa2414582bb055e 0x15242ab80168577 0x138c00e875087db 0x1af419d840713ee) (w 0x160429e867108e2 0x120a125c1110496 0x201c296886b03e6 0x137448d85270a86))) (q (q (w 0x441585f109da 0x121c13c85ac8677 0x309213cc5e70c32 0x121e29c824b0856) (w 0x29ba255c1f30955 0xef4125852d8856 0x252c255886b03c6 0x14e419d844704f2)) (q (w 0x13b426e86730be2 0x257c4a1882b04ca 0x44c6800106ba 0x2c8401a8c7684f3) (w 0x7b439581550672 0x30b4640877b0d9e 0x1f6a01ac11109e6 0x2f4434785490c3e)))) (q (q (q (w 0x156462846bd913e 0x3bc34a82cc8db3 0xd3c44e8541109a 0xe62166c001131a) (w 0x18cc0cf43998b02 0x252c1cc891b0772 0xf3c32c89431616 0x4276869512be)) (q (w 0x20ac166898d069e 0x662166c00111d2 0x193c16643cf8a46 0xf4454e891a859b) (w 0xd2c1a38401008a 0xca44a5858113ea 0x227432c89431616 0x3e44838257069e))) (q (q (w 0x1a544af82ef01d6 0x22742a08679109a 0x241a022c34f0002 0x3ac07c849f04ae) (w 0x22741778329064e 0x1eb2177c34f0002 0xc9e0a88057142e 0x3fc08589af10d5)) (q (w 0x7a457783268653 0x246c2f382ef109a 0x2c2c4a1894b0796 0x257c194889d0cb2) (w 0x11434a8001069e 0x193c00088e9131a 0x19e45c44045859a 0x10042c083991102))))) (q (q (q (q (w 0x16ac12d85ac859b 0x252c30c85d30c46 0x257c276891b059a 0x137a12dc0010d2a) (w 0x150408c82ef9576 0x21341fe842110d6 0x90c4cb83b901b6 0x159401a40db888e)) (q (w 0x14e4243824b080e 0x2ca41de832d01be 0x78c223894304ca 0x19cc255886b1056) (w 0x36c2f884dd09da 0x2cfc4a540358002 0x250c12d803501b7 0x434a895f0cb2))) (q (q (w 0x44c64035808a 0x16cc4a54035806a 0x2fbc5aa823d0842 0x1b3c1de896716fa) (w 0x1940f9815710d6 0x177c403848303da 0xcec29389430a86 0x44427684dd1236)) (q (w 0x44af882b0be2 0x92e2ab846e8487 0x12ac43581e314ed 0x37c27684dd04f2) (w 0x17c43398111065a 0x96e000882b12be 0x1af412583d305b1 0x179c44e81f3113e)))) (q (q (q (w 0x90c32c825a84f3 0xd44d1898d0d2a 0xd6000804504ca 0x1632022c3d30941) (w 0x193c01a425b8cf2 0xb66325893c806b 0x233413682cd119d 0x235c1b888c70c96)) (q (w 0x235400088d30d2a 0xfb43354327806a 0xca62ba85570a92 0xca219dc5ed1071) (w 0x233c16688c709aa 0xcec469866304da 0x44d188170222 0xb3646a88cd08fa))) (q (q (w 0x7f40ab80650fe5 0x192c166432983b2 0x179413283571182 0x2354193869511ae) (w 0x192401a800111a6 0xd601a800111a6 0xb362a385551481 0x1004193c99f16a9)) (q (w 0xa241088c4a8677 0x114457a8057047a 0x109c589874f0f46 0x4a448143998802) (w 0x21ac4ef88e888df 0x266c0ba846b0fde 0x246c4c9808b03f6 0x119c2578444890f)))))) (q (q (q (q (q (w 0x2b3c645446388c6 0x6f224fc4ed10da 0x61448344ab83be 0x1b544fd8bdc8b67) (w 0x17c638b871f12ce 0x964157462392ca 0x188e0888622855f 0x8cc20a8b7908c5)) (q (w 0x17841aa87ef025a 0x49c09044638116 0x96457a894a8243 0x296c0a945e1847a) (w 0x63e252818e8c67 0xea2331cab707f5 0xb6c131466b93da 0x1b6e14682890d7b))) (q (q (w 0x274a373c23d066d 0x138a376c53d0a72 0x1a544ae45878b0e 0x168237bc0010ddf) (w 0xa2411e83430ed2 0xcec4a185df0466 0x109c5aa87770dba 0x3fc00087611296)) (q (w 0xee423e84448b43 0x265448d84630bce 0x1fbc03f87610b42 0x1bdc4af84ed025a) (w 0x118e000882b06aa 0x177c1088c4b1285 0x241c12b8c390506 0x7ec652816f01ca)))) (q (q (q (w 0x1d844a584ab109a 0x444e875b060a 0x5242f044ab86aa 0x10620a4c0010802) (w 0x181454f863f099e 0x9fc21381491286 0x1fc481834b1296 0x137418284ab00ae)) (q (w 0x28b4435889d0eb6 0xd4223800106aa 0x437b895f12ba 0x12ae42d84448293) (w 0xc142f383b90ec2 0x2dbc07e808b06aa 0x1d6c0a4891b090e 0x13b426e835508c6))) (q (q (w 0x25741c8889d0636 0x20ac37b895f006a 0xcec06d41498002 0xc143a244638002) (w 0x177c11986db051a 0x49c03f84631286 0x3fc000889d08d6 0x121e1c889de88c7)) (q (w 0xd4243846310d5 0x23a437b895f12ba 0x19ac53844638002 0x120a335c30d0b43) (w 0x21340fd846302ca 0xd44ae88e90cd6 0x2fa448d44638002 0x7ec23186db932a))))) (q (q (q (q (w 0x524474866b109a 0x4415803512ba 0xf4e1e98a4e88c7 0x250c386c4010fbd) (w 0x13746528419153e 0x40fd8bd1088e 0x1cb626287da8e2b 0x22740da857b0312)) (q (w 0x252a0dac1fb17a2 0x1db42e9879b16a2 0x16142008a4b08fa 0x1d4430289428ea3) (w 0x15b430f863b0bf2 0x5b40da85370496 0xa9424184a10e2a 0x21ac0fd83db07a6))) (q (q (w 0xe442438001113a 0x213418686f712be 0x25740a488e90cd6 0x118c000882b006a) (w 0x19ac42681fb0db6 0xd44ae814911d2 0x1daa0a4c0011056 0x2c344a544638002)) (q (w 0x32c44b3894316aa 0x7b40a986d10d9e 0x17b44268543100e 0x52c27684470a4e) (w 0x2d04435448389ba 0x23a4241810b0a87 0x1a140a584470486 0x30a121c00108c6)))) (q (q (q (w 0xe401b8099097a 0x1b043b2826b100e 0x1b2c3a081fd0d46 0x159427a889f0ce2) (w 0xc7c01084f30622 0x2c4c4b386c5064a 0x14dc29e853913ce 0x29dc36886cf0da6)) (q (w 0x9e443581e302a6 0x13b426e85ed109a 0x246c0a58391120a 0xe62fc8be6806f) (w 0x444085854311d1 0x118c01a8243006e 0x40a4895d0002 0x266267857e806f))) (q (q (w 0x30e2a081db14ed 0x18fa0a4c9fb14e1 0x4e415741db899a 0x1b1c4a782439206) (w 0x1e8c32289f50bf2 0xe4458987df0e9e 0x13b44a388f1123e 0x1a5432583570bca)) (q (w 0xdc01a835706e2 0xf3e1b083ce84f3 0x13cc2528bed1689 0x10144b389fb17de) (w 0x1f7c38b871f0be2 0xe44186811112ca 0x37c34a882f11da 0xf3c01a81bb04f2))))))) (q (q (q (q (q (q (w 0x2c4c5d54279806e 0x21bc478810b03c6 0x192c1b88695105e 0x118e01b83cf06ae) (w 0x1a54476848710dd 0x9e601a827908c6 0x24d2231c70d1049 0x13d441384838842)) (q (w 0xa45d044bd96aa 0x181420c806d000e 0x1d242508a9f045a 0x12f2250c3db07a6) (w 0x118c25080ff0fee 0x204c2f284dd088e 0x20345e88391061a 0xd45a088190cd6))) (q (q (w 0x2fa2231c037079e 0x4231881f132a 0x118e13c8037079e 0x1b1c472806d0e89) (w 0x1e8c32289f50bf2 0x294c65887df0e9e 0x1b643d844711c6 0x2d5427a848311c9)) (q (w 0x1794325806c8907 0x10042f8406d9682 0xc3408889650fbe 0x2d0406f806d0943) (w 0x2fa2036c035006e 0x63c27044bd8a3e 0x1b544fd8bef09e6 0x259438b871f12ce)))) (q (q (q (w 0xe4403688dd0222 0x2d0406f868504ca 0x118c01b84bd006a 0xe64413406d84f2) (w 0xdc41368825103e 0xf3c2f283570c96 0x121c40c418f806e 0xf3c01a880f031e)) (q (w 0xe660368279006e 0x219c231c1e302a5 0x1336658833b0da2 0x17b60f18c3f16a9) (w 0x1336266886505b2 0x8f465887a315e9 0xd2c43288670be3 0xd5c26680ff0216))) (q (q (w 0x101c1888ccc899b 0x2c4c4b38471063e 0x14f429c856513ce 0x29dc45186d10d9e) (w 0x245c08581e302a6 0x1334477885f122a 0xdc413680350722 0x9e4266c3570c96)) (q (w 0x19c61cc806d006e 0x54c36789670905 0x128442c810b03c6 0x12f446e448381be) (w 0x277c25e885e8d83 0x19c41c884830d82 0xd413c806d0732 0x203a036c0370bca))))) (q (q (q (q (w 0x19ac40681f3090e 0xf3c01a818f1032 0x63e13c806d006e 0xfba1ccca490ee1) (w 0x1a3406084878766 0x1b5c3718159034a 0x29c42a087710e76 0x19c61c8883b0fea)) (q (w 0x25d4360ca5b12c9 0x7dc1c886710d8b 0x19c60ec8b4103e6 0x29da266c4cd006d) (w 0x147c26a86db8c26 0x1b1442c88dd0216 0xd41c884cd0906 0x63c33880370bca))) (q (q (w 0xd403681d904f2 0x63e1ab824280db 0x160436385f913e9 0x280c3a9818f129a) (w 0x2c1c27187670eda 0x31fc3258371123a 0x63e2f284ed06ae 0x2c1c02b842108c1)) (q (w 0x5545f784db07fa 0x28e42c2880909c6 0x18940f689b10daa 0x323c4b687250e52) (w 0x63c4758111077e 0x24242f28961093e 0xd401b83cf105a 0x1c9429b86ae831f)))) (q (q (q (w 0xf844048c8f181e 0x108c651424383da 0x320453b83bb07fe 0x90c4b685a314de) (w 0x2474250838d0706 0x90e0888909097a 0x1b4413cc9e70751 0x7640f98153109e)) (q (w 0x23ac18681110486 0x90e1e7882d1682 0xd5c3258371160d 0xeec06b88ea8777) (w 0x1b3c4d8896909c6 0x42c0f181530da2 0x20b40c7824310da 0xdc01a83cf00da))) (q (q (w 0x261451d87f8806f 0xabc4f282ba80db 0x63e2eb835704b2 0x259c19b8ad717dd) (w 0x63e325818e8487 0xaee0f183bd12d9 0x2fea1ddc3d10e8d 0x192c41243ff86c2)) (q (w 0x11862a0880c8847 0x2394241c26d11d9 0x10b42158c84893f 0x1a54136882e8943) (w 0x19c60f984bc899b 0x34a13cc2790e49 0xc5c27046c7816e 0x279c4d883a909c6)))))) (q (q (q (q (q (w 0x13d401083f6862f 0xea419084e309c2 0x1ca44f389b11472 0x8618683350e4a) (w 0xc821fbc83509e5 0x257a062c31f018a 0x1fbc2b3807f0ec2 0x252c237890310d6)) (q (w 0x138c3b3896716aa 0x1bde1aa891b0802 0x159c1448ab312bd 0x265c3f7886b005e) (w 0x22c2f381a11952 0x6861aa85850dee 0xc8e4fb86450645 0x157c1df83170d91))) (q (q (w 0x2c0218bc30d0ac6 0x100427187710e56 0x15640fd8579132a 0x2efc27046c9861a) (w 0x1c364fd89950def 0x21ac38f840103ea 0x15543ed47158fbe 0x68441547418a8e)) (q (w 0x277c38a41a18002 0x1b24426838f0752 0x23a4186831712be 0xdc33980350342) (w 0x686000882b120a 0x88427189ed0645 0x44c23886ab080e 0x10a42b08565022e)))) (q (q (q (w 0x2134403886b071e 0x7640fd81ff03ea 0xd2a08bc001120a 0x138c3b38a030bc2) (w 0xd5460e891b0802 0x4415831781fe 0x265425d844c8bc3 0x21342ac86d90af6)) (q (w 0x1f7c3b6838f0ea6 0x151c3ed46ab89c6 0x26543bc85790d9a 0x1aac20087159236) (w 0x23a4186811910d6 0x68427781170bc2 0x44158037006a 0x6861f18334822f))) (q (q (w 0x246a2f0c30d17f9 0x1aae1fe8401132e 0x13cc3ba89b109c6 0x441581170002) (w 0x1b26364884c8e8b 0x13c421389031295 0x1004271876712ce 0x259c1c984f08e8f)) (q (w 0xe4e1f484e30ece 0xd543a383e99236 0x1ba3a8c00101fe 0x17e45d189f50c82) (w 0x1aa434187090de2 0xe0c39587e30d42 0x1d9c10e82210702 0x138c4f987df0ee2))))) (q (q (q (q (w 0x1b62037c3bf061a 0x15640378401132a 0x1aac3ef406f920a 0x21ac037884d071e) (w 0xc3408c811b022a 0x9944af875111d2 0x45c4158037006a 0x99a037c7450002)) (q (w 0xc5c3a24115913a 0x68a10ec0011056 0x13c4250817f0a76 0x8841a582591296) (w 0x1acc37189670646 0xd427187710ece 0x10a43558001120a 0x77c10e81ff100e))) (q (q (w 0x44c08a884d071e 0xd41aa8b4110d6 0x3fc00081171056 0x45601b806f0e8a) (w 0xf4c34186090549 0xf6c44e85590e7a 0x1c3208bc1f501fe 0xea43ef871f0802)) (q (w 0x7d408b884d071e 0x23a4186811910d6 0xdc01a806f022a 0x1be3a280011056) (w 0x862b083bd0041 0x45641581f50e29 0x15644268c7b0751 0x19444a141178a6e)))) (q (q (q (w 0x401b806f02ff 0x7cc2ac889e80df 0xdc27684dd043b 0x322a133c06f0296) (w 0x15941f343178ace 0x26c42718c8b0ac2 0x78c0a98a770da2 0x674133886b0216)) (q (w 0x1bc48280370ce6 0xbcc1f742678002 0x9ac62e83750e16 0x1b4436a89e70e72) (w 0x32ea179c1e9071e 0xbcc0a9815900ba 0xe3c21484710e1e 0xc8e2af856303d2))) (q (q (w 0x2dc3718be3184d 0x13843ed80ff0ee2 0x14dc2a385550bb2 0xc8c40381f71982) (w 0x52c48284ed09ba 0xc8e42681e9071e 0xfa2afc2590699 0x5e42f381d31432)) (q (w 0x1b8c2be81a30a4e 0x13843ed8771098a 0x227c29b85470aaa 0x213444e84ed09ba) (w 0x2c4c03286b68ac7 0x562320c1e90802 0x1c3c65d82f300ba 0x7a41c7842908e2))))))))) (q (q (q (q (q (q (q (q (w 0x9540c882a485e7 0x64601f834d0a6a 0x223417f855f0c4d 0x1f6a214c5e71906) (w 0xfc5a084290322 0x227426a85e71432 0x3041ba83ee8323 0x1b8c0ac826b034a)) (q (w 0x1aa439d86d70d66 0xe3c27080910ee2 0x127417940c183d2 0x30429b853b0322) (w 0x7dc40386411236 0x3fc082810f0ac6 0x2d044af83231146 0xe3c0a58905006e))) (q (q (w 0x99c42681e9006a 0x252a0c8c06f0002 0x13d421084a1000a 0x259c353891b080e) (w 0x14fc29d8cb11626 0x30c42ec86d10d9e 0x21340c8886b0216 0x52c000890504ce)) (q (w 0xd32002c03500de 0x144744191807e 0xb0419240058002 0x99e4f389b11626) (w 0xdc000800502fd 0x14a425283e6800b 0x1f6c2d18a6f14ee 0x201c26584bf03da)))) (q (q (q (w 0x1b64660857b0a4e 0x241433984ed09ba 0x7cc0ce81110296 0x1dec35989648583) (w 0x320427983f707c2 0x25d21bac111061a 0xc340f483a914b6 0xc3408b82c08853)) (q (w 0xdd408882bb10d6 0x1415dc429109a 0xd40378001006e 0x1b441f38b12800b) (w 0x240a037c15314ee 0x192401b42c186ae 0x148c2be4037800a 0xf9e085846286eb))) (q (q (w 0xab2231c0070831 0xc8438b84719406 0xf2618682190792 0x132e10c840113e1) (w 0x24f2294c9ef09c1 0x11c22afc5cf0bb6 0x163c3cf87970e06 0x11c618685810432)) (q (w 0x132c2d1c64513ed 0x18944f381948bb3 0x44464781958e4a 0x86420085d88c83) (w 0x2fe1f980be8bb3 0x1a9e2b383cd07ed 0x4441868195066d 0x1e642fc8718832b))))) (q (q (q (q (w 0x1dec3ba86830d66 0x1aae55884f30a6e 0x1dec35bc6b30649 0x86435584f30702) (w 0x16be30d85ae8d57 0x231a384c51f11b9 0x186c31e470b9386 0xc3408c86a68e1b)) (q (w 0x1de03b89068d4f 0xab2387cb17128d 0x86439386ff0dba 0x2545484715861a) (w 0x2c9438c4095834a 0x279c4d8879909c2 0x65612281948e33 0x1a9661d83110d49))) (q (q (w 0x5c00680130f09 0x272c11289648e8b 0x16dc1cf42258dd2 0x1ade35b87d0873f) (w 0x37c49f86231199 0x296c1924623865a 0x1b544fd81e68ea3 0x1c7c4b4896708da)) (q (w 0x79e18689650e2e 0x79a2ecc5c70bb1 0x16ba0f3c32d01be 0x162419245af8866) (w 0x1acc3b2cb130ebf 0x1c323bbc77b0eea 0x174448d44c18982 0xf0c191470d8b9e)))) (q (q (q (w 0x2cfc4af874b09e2 0xff420384050a6e 0xf9c27184e110d6 0x1c7c4b386d513f6) (w 0x13740a583250e2e 0x1c342cb867309da 0x1d2e10c890512a2 0x201c05e808718c1)) (q (w 0x1c6c17682fb0982 0x213415083c503be 0x454197858310d6 0x20ac46983810e1a) (w 0x1de0408076810f 0x304a150c18d0a69 0xa8415244c18c36 0x156c34187db0c12))) (q (q (w 0x1dfe324889d0ab2 0x159c1fe896f09e1 0x259c4fd886b09c6 0x1c5c38f8995022a) (w 0x21341c783250e96 0x275410c825d0efe 0x192448d84c112be 0x45443544c18e1a)) (q (w 0xefc35386410e1b 0x24144a884c111d2 0x1306324895f13aa 0x13041c0874b010d) (w 0x257c4ea82191236 0x19244a18b3f0c92 0x33343d882b4810f 0x1db418886b30f36)))))) (q (q (q (q (q (w 0x101c27085290ee2 0x8642c089f7080a 0x1c5464c42b58b76 0xe9c31087ae8983) (w 0x16ec57e43a78e7a 0x1ac08985428a53 0x1ae4a8838d0706 0x27ec2948b2509c1)) (q (w 0xc9438e871f0f36 0x101c13884f300d6 0x1c644fb86fb0eea 0x1ae2c085bb0432) (w 0x19061f387190da1 0x1ac429785370345 0x159438f82710aea 0x1bec3ba8407080a))) (q (q (w 0x1c644fb806b064a 0xcbc426838f03be 0x2544320882b132a 0x16042dd8219120a) (w 0x2d04435891b09aa 0x26542ba406b92be 0x1a0438f86d507ce 0x21ac0358381064a)) (q (w 0x246c4af84d51682 0x21c4a588d30432 0x169a035c6491286 0xc44354872116d6) (w 0xc942f983210706 0x17e4294879f0d66 0x19cc15a85370d06 0x9c42c089f7080e)))) (q (q (q (w 0x1c6437d82190eea 0x19b429842718b76 0x13c408984a10a76 0x159c1c781df0d56) (w 0x454197886b109a 0x101c20282711056 0x254438c89f70eea 0x16ec10c891b120a)) (q (w 0xfc5ed42718b02 0x31cc59e82a704de 0x86407f8cbb0f62 0x76444f42b58b76) (w 0x21ac15a81530a5f 0x13740a5831706d6 0x2274482867309da 0x16044fb8405080e))) (q (q (w 0x234c10c85290b76 0x201c17d871a856b 0x21ac0ec81ff078a 0xad441581150762) (w 0x1b544fd84e10a6e 0x1c7438f86ff0f36 0xe0410c891b064a 0x21c4a5806b04e2)) (q (w 0x1ae32488d31286 0xc3438a87f90e19 0x252c03588e9032a 0x254448288d31286) (w 0x1ae32880870c92 0x1ae03586491175 0x21e188830f1965 0x11420cac2190edd))))) (q (q (q (q (w 0x17640bf42718fd2 0x192446988bb056b 0xfc1a4406b80d6 0xd640948174861f) (w 0x18c0f68b5e86d7 0x14c618683a88763 0x23a22d3c0a10935 0x254408a8b410576)) (q (w 0x121e39d8486822b 0x2a2055c02b0155 0x3c461040a98932 0x19b62858c1e8c83) (w 0x16ba090c1290241 0x16ec43a45af8ba2 0x1aae1ad8caa8d03 0x32a2386c1f7181d))) (q (q (w 0x171c64f471986aa 0x12b61d084ac8e43 0xbda3a5c3f51929 0xfd425042f7869e) (w 0x12861aa8c6a87eb 0x11c235fc5590d7d 0x86415644718b76 0x19be290866e855b)) (q (w 0xdc23b7c5b91451 0x100435c477f86ba 0xf6072803c8d73 0x138a3c0c069146d) (w 0x10642ca47878802 0x1e9603281588f2f 0xd8460047a983da 0x1f862a38b308f63)))) (q (q (q (w 0xab23f1c9ab1931 0x167a156ca030dfe 0x14ec17947f787ea 0x158c0fb88070182) (w 0x3fc082810f0856 0xc8c3bb88a309e2 0xaec4748005120a 0xe3c0f4894b12a2)) (q (w 0xc5c435821d109a 0x20ac26e84ed00d6 0x19240bf864911a6 0x3fc0f488a28183) (w 0x8740c88323109a 0x2c2c4af831710d6 0x227427684dd04b2 0x20ac4a882bb11d2))) (q (q (w 0x1eb44af42f38c92 0x19444a182f30182 0x135450c82bb11d2 0x254400285b5113a) (w 0x1924469882b00d6 0xbce2038b128183 0x7a445180ff0321 0x213419184db0eb2)) (q (w 0x9643d4821d100e 0x16e43b8894b0dae 0x227427684dd0f0e 0x254441580050b6a) (w 0x8763248b4112be 0xaee32489510575 0x1b5c1f3821d10d5 0x19444a187870ee2))))))) (q (q (q (q (q (q (w 0x30448d82bb11d2 0x1924469882b00d6 0x16e4237894a8183 0x1c6448d817f06aa) (w 0x254403580050182 0x114347421d8c92 0x302022c61f10b6 0x234c1868117085e)) (q (w 0xaee324821d11d2 0x62407680a7036d 0x1f6c30481b5181e 0x17842ad868301fe) (w 0xe3c3958181109a 0x1e1c3ef87710702 0x7d415d891b0802 0x23a418681170182))) (q (q (w 0x29e32488d3043a 0x257c08a85b901b5 0x1ac00288d3014e 0x19240bf864912a2) (w 0x1d9c07f8bd4814f 0x27a41f487870e8e 0x159c03580c111d2 0x1924053886b12be)) (q (w 0x21ac4af86a702fe 0x45632488d3014e 0xc341de811907ed 0x1114029875a822f) (w 0x13541dc87611432 0x12820dacb590116 0x314c3f780270776 0x16e44a5890304b2)))) (q (q (q (w 0x19444a181b51236 0x27a447485b5113a 0xe3c3648020804f 0x9c4ef8119022e) (w 0x140a5886b022a 0x234c03580c1014e 0x24144a8867309da 0x2b9c10540058c92)) (q (w 0x19540024027807e 0x1ae1018806800b 0x4442d486451489 0x3060f9857a814f) (w 0x45612285c115c9 0x22da0dac7d5115d 0x82e40888b50b6e 0x1f540da85c31169))) (q (q (w 0x87634b870e836b 0x140008b3f0415 0x19440028001043a 0x1b5c1f581528417) (w 0x13d210ec77b0eee 0x3fc1b7821d15aa 0xcb412c81910e32 0x82c26a8a19114a)) (q (w 0x6ec00280010b6a 0xf8c1f5896c8323 0x185c417811103ce 0x9940dd819111da) (w 0x1400085c30416 0xe4c645882e8323 0xe3c3af84e283cf 0x1b4403789e71362))))) (q (q (q (q (w 0x1be08583e703c6 0x15d4219840f0fc1 0x14841dc89970cde 0x15942b0806f105e) (w 0x13540c8886f03ce 0x256448688f511ae 0x426e8673128e 0x1be59f80050416)) (q (w 0x6464a385b7129d 0x79e46685b7119d 0x87626a8a190f59 0x170c2db8893122e) (w 0x82c00280010b6a 0x16f410e89148577 0x16d415d893d111e 0x1400081910416))) (q (q (w 0x209c2148848843b 0x11a42bd81f503e6 0x239448b84d5008a 0x16d42e185b7073e) (w 0x2d0410580050002 0x188c31281a08417 0x686186893f0222 0x24540d08c791049)) (q (w 0x82c49e88e30b7a 0x79c0c88b4101be 0x686002800100de 0x2122105c06f0439) (w 0x1c9419789e70752 0xc3461b8981104e 0x239448b8867077a 0x1400085c30b6e)))) (q (q (q (w 0x4640108116843b 0x87449f886511c6 0x79c0d0820b01be 0x14000867300de) (w 0x1be00286970043 0x1ba08bc69711ad 0x4e43c7406f8ca2 0x1be32a806e8343)) (q (w 0x79e44785b71125 0x82e2e185b7122d 0x82c48a85bd1279 0x87600b885c8417) (w 0xaee1078b691149 0x3f218bc6df068d 0x19343c4432383f6 0x2c008889d06df))) (q (q (w 0x171c4664393802a 0x18cc190439f914e 0x1f5a082c311020a 0x88613583250442) (w 0x332135c20f0695 0x7260c481c9100a 0x24a21ddc0b703ad 0x20721f4c5470aaa)) (q (w 0xabe2eb82af00a6 0x210a16ec2dd0549 0x20721fbc5510ab2 0x8ac5bc440f87f6) (w 0x4cc207833f007e 0x7cc0e4440f8272 0x2d9411041c98136 0x10ce26b8466885f)))))) (q (q (q (q (q (w 0x1a42234c1ed1865 0xe9c2ad446f861a 0x13c60888a7e8943 0x158e01580290199) (w 0x32ba08dc11b165d 0x32b44c04567861a 0x185e32881e68b53 0x188e40380651235)) (q (w 0x18ce14c829d07b9 0x32ba337c6b3195d 0x1cac3598c9907c6 0x1d440ac43e3861a) (w 0x16c2364c38f0d4f 0x9b444946e78dce 0xce45bd87ca8e1f 0x1d1e61e83248e33))) (q (q (w 0x246c3acc06918c5 0x1d861228af48ebf 0x313a055c0ab019d 0x91405347778222) (w 0x91421380a68fab 0x1f7e28b883c814f 0x1d82247c48f191d 0x1e021f1c3e30f56)) (q (w 0x86436447e19502 0x19bc3d546c983d2 0x1fee59f89248f57 0x280c3fd8b190edd) (w 0x194c037865f0f8a 0x1a5c49747fb8b86 0x1bc32987fb100b 0x194c49189111256)))) (q (q (q (w 0xc342d447fb80de 0x1fee32487fa8b53 0x1fea053c5c1014d 0x121420447fb8ca2) (w 0x1e6c39f86810a52 0xc94082871d0d3a 0x210c364805900be 0x221c4798381074e)) (q (w 0x1fec223806f0ca6 0xef42d440598432 0x210c430838f020b 0x111c4d3832f141a) (w 0x194c03784d51162 0x19bc3e8432f8ff6 0x20843bb843d07d6 0x22c42e2830d065e))) (q (q (w 0x2322197c65300de 0x194c491832f0caa 0xcbe03786e100de 0x135422389a70ae9) (w 0x10265ac83e907d7 0x78c3e1805913f9 0x21843fd84091042 0x8645ac83e91682)) (q (w 0x237c34b892f13a2 0x194c49188b1065e 0x28fc36f405980de 0x24942e88c530c32) (w 0x1a5c49784d500b2 0xcbc46f87fb110e 0x1bc370865300de 0x14bc3bb40598ca2))))) (q (q (q (q (w 0x197427683eb1042 0xfae3df8860865f 0x194c037832f0ff5 0x11417683ea865f) (w 0xcbc1f483f710b6 0x1fec02c85e7110e 0x237a022c65300de 0x221c022832f8f5a)) (q (w 0x135450c865300de 0x274402c87fb0bce 0x248c59f89250b6e 0x194c402865300de) (w 0x194403786e100de 0x166324892a808b 0xa921f5c0671829 0x1dbc4a443018602))) (q (q (w 0xb545d243f78bde 0xfdc3b78af50e0a 0x108427786e685ab 0x17602e83f487ef) (w 0x231a0d0c1330341 0x295a204c8cf0b7a 0x12422e443d884e 0x226c37a448588ce)) (q (w 0x2a0c35044ef884e 0x170c441452f8de2 0x280c27745a9911e 0x1efc47444ef92ce) (w 0xbf454c82828bdf 0x2c04d822f0d76 0x7e61ad808503f2 0x1a3217ec50b09f5)))) (q (q (q (w 0xcfe2868665067e 0x19be10c85c717c1 0x13ec5fc89c30b49 0x1a8628686650d12) (w 0x197a373c50709f5 0x186c2d546f1969a 0x8fe11f8cb88b57 0x197a04bc489012d)) (q (w 0x10fa244c38f0d6e 0xd2c30d84f9156e 0x96a21fc5ad0b62 0x96e2008a4b0b8e) (w 0x1b544fd8a3901b1 0xdec0d3819281b3 0x13fa1bdc1c301c2 0x1bc49b8af70386))) (q (q (w 0x19242a385790dc2 0x1942e186f08d6f 0x1bd641189131262 0x70c27f87ff09aa) (w 0x1adc02286510a6a 0x7642ba81f503ee 0x26720e1c5470af2 0x23d424446b78a8e)) (q (w 0x84434b885111ae 0x1954054847f0062 0x57c0c986830546 0x2fe4070837b02b6) (w 0x2bdc4ad8b3f09fe 0x194420b81fb0386 0x151c23d857903fe 0xc635b84dd08ee)))))))) (q (q (q (q (q (w 0x232a054c6971275 0x100443f415b8caa 0x244c49885c306f7 0x1adc03786510062) (w 0x1bd637a87fe8063 0x16b412e820f0549 0x13ec5fc81410882 0x1824318862909fe)) (q (w 0x2bdc0c681a70d06 0x70c2ba857908f6 0x1bd20c6c547142a 0x764100818d00de) (w 0xc435b81c30af2 0x151c2ba84db0ca2 0x15e426d82008063 0x6340e185470aea))) (q (q (w 0x70e3248936831b 0x1354018806f031a 0x17820c6c5470aea 0x976474830d04f2) (w 0x2b4c4ea884d12be 0x13fc07f813102c2 0x1adc0e1895b167e 0x1bc018818d03f6)) (q (w 0xc62a3857908f6 0x2cfc49786970dc1 0xc423d895b0ca6 0x70e0228920831b) (w 0x63401885ad8ca6 0xc62a3857509aa 0x1d540ab8b8708a5 0x197c3e887cf0dae)))) (q (q (q (w 0x135444f891100ca 0x197401884bb0ae6 0x20843fe81e10a8e 0x7843d28910831b) (w 0x18a63e886d71042 0x1a5c3bb832f125d 0x197c314850b1242 0x182441081e1110e)) (q (w 0x6342bd81a70d06 0x2bdc3fe85470062 0x28c42a3886106ee 0x16dc3288922831b) (w 0x78632888f8834f 0x63402289210a16 0x47a0c6c6530062 0x20fc0198061061a))) (q (q (w 0x24ba08fcc4f0de2 0xcbe1d983c50d1a 0x13b4197811f13a1 0x47e0f088f31222) (w 0xcc1f782d10441 0x1b5c3598a0302b2 0x1f443e28c4f0e76 0x248c492865f13a2)) (q (w 0x1a5c4978651167e 0x7844798927023e 0xcc1c789d08067 0x141c410884303d2) (w 0xc40c685ad0a16 0x146c28781c28067 0x99a019c0310066 0x78c3f6411f8622))))) (q (q (q (q (w 0x14370418d83da 0x1944884005926e 0x11444541c38ffa 0x99e2008b5083c3) (w 0x2cb2197c4b30c75 0x1fa445745ad8a16 0x142c366462994ca 0x1ade0318c9c8c63)) (q (w 0x1bd630e806f1251 0x1e5457983c90ec5 0x4bc39787930f72 0x152c52c43c9824a) (w 0x110e27c84428a97 0x35210fc21f0b1d 0x163e26c84f9860e 0x1c163798055037d))) (q (q (w 0x1e3a39fc3fb09f5 0x148c56947558d2e 0x28923d2c3590eef 0x86457482750766) (w 0x1a54497864b1246 0x17043fe81e505f6 0x22c402b807b1222 0x221c4cd8177159a)) (q (w 0x4a443087a5124a 0x210c32081230f12 0x19244968391025a 0x193c46483590a46) (w 0x9d2320c84303f6 0x1f0e17d8067144a 0x7fc03d809d09f1 0x1b7c3e187fd09b6)))) (q (q (q (w 0x2b2c10c8ae90766 0x66433288b10b6a 0x48c0968789110e 0x77c32788c9071e) (w 0x248c09488610c82 0x13e629183590c96 0x24b2320c6491259 0x24bc32487cf8d2a)) (q (w 0xc8c02844f989f2 0xd2c1708261174e 0xd6429183cf0692 0x193c3d284f90647) (w 0x1e965a0886089f3 0xa2a3f4c64f1191 0xd5c069847d1442 0xc2426d81fd0bca))) (q (q (w 0x1a40e188431162 0x21846318c3100ae 0x111c5f286cf1682 0x13e44108649084e) (w 0x1fee44a86ce8387 0x42c3d2415782ae 0x70e27c88210386 0x186426d83070c79)) (q (w 0x78c3e187fd0b9e 0x221c1d986df0722 0x8642e384f91042 0x24b4629861110c2) (w 0x308c7e9008a 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,66527433515093),(1,4612235516961259692061),(2,139104865665144),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(15,1040435979876753577),(16,9335079420976576520277),(19,453138044166158352911577563281),(22,574473094970082794893888102536),(24,16980336856),(25,139102918746196),(26,6235476935654773530676),(27,761166618121920597),(28,127556839145581),(30,8117288055794293743763),(31,860288145685758111),(32,124824173590529663033212935),(34,2072663),(38,1035923583082487951),(39,1035941177416278159),(40,7969822193993922060423),(44,139102448975956),(46,17614360255194815450199046304487841801),(53,1117011465112322064),(54,391851654179602463),(55,16979255381),(59,9150490368207477612664),(67,3991977687542609296293890848427492571015880708),(72,250091696365714678103039680517),(74,386578382959305066761281567925472439017489),(75,9887945740058032709636),(76,120960776249504),(81,4462669916623847844076646281920645),(83,3800421132487614603289),(84,139652339015766),(85,515042602433362833698198765704),(95,262470492295739760873408970758),(96,120960239001757),(97,4612068841440090988566),(98,6247229766788977163919086871265286),(107,1396163716932083743),(108,1062184593451192378466970574870),(109,140204376522854),(111,1491011),(125,7822243731756700311687),(126,954862087519248519),(130,30528586948984429892411423),(138,31133049917342388060495894),(139,139650057314356),(141,11437373169107428777991),(142,981897982156013608),(143,8458012418422933938069032061526022),(144,716156463525953590),(162,963870386419859607),(164,235853633462301),(166,812120100536059364813488463895),(168,3394583733124747935752),(171,31133049917325893372657672),(173,139102582915124),(191,139104864895076),(192,14765645984),(193,17114456263),(197,986374640124461203),(198,86871082541081),(199,75264155630653003640766633),(200,9371981942711529709673),(202,267426484283608800525944266793),(204,136903694680233),(207,1148544363179597958),(208,9371770235597569949822),(211,9335007330945536417876),(212,548888),(218,1026930677478531177),(222,2535556242401824443232662807896093),(223,140203236565158),(225,5172631011987334039219927146725449),(226,118211392749703),(228,48060594305461619596001413),(229,118761215746193),(237,1062977069167222960),(240,16980295843),(243,1035953269560516713),(252,6678482549341814923397),(257,14496768145),(258,20737630312),(259,7969822202789947973780),(260,824258248752439446),(261,1035953272043544681),(262,108312969494662),(269,107598235323386772274356229),(270,65894058146376852752597022),(271,107598382910851810972770309),(272,762603104460553610464632094726),(273,10773132750418941878276),(274,117277168147358637894205444),(275,140204644991078),(282,828761848849604741),(283,8707908163811694452869),(285,1026919682631049348),(287,2150098843603716459575852614696964),(289,8377402759258717146114605690593302),(293,1117014217448464504),(294,7261830578286269596025549368918039),(295,1148518521434791959),(296,77078356129423974999539869),(297,1076477972511776935),(301,881516071277998935079553409065),(302,74960116002972966039298070),(303,819750800968704134),(304,1035923583082487942),(305,1035927981531652230),(307,107598382910852910686052425),(308,98964368818228),(309,101167352012950),(310,17114800359),(312,6653125571957956327228293180325929),(316,170977615298589),(317,10939727924),(318,9150409306713055330424),(322,267426484357436302620157837320),(327,83571205636120),(328,1044953874296258756),(329,1040450274668888260),(330,3800484190580187119638),(331,1751958533056086060),(336,120960977428637),(338,102266259734690),(340,13490192537),(342,1052373858783932617113202999337),(343,75264155630653003640676503),(344,15348159483824466067464),(345,37480722203628425615786021),(346,76473708216164544665788457),(348,128452353101016640017170444),(349,127558852305022),(352,1121523313090568342),(358,1139532215585505332),(360,13208337187768912715823),(362,487322567291501352247799435107966036549698),(363,13208337187768711503919),(364,136904633532516),(366,860289795288826018),(369,77077507326957617738391702),(375,3394592769464081088534),(376,1540278906215718919),(377,229254953082885),(379,631407152995754114171500994708),(382,14430052550),(384,837766849014022289),(391,6789226072425796722838),(395,9408668240540165521570),(396,534852968530387177593910796437),(398,1035947774888738918),(401,75264118728148310916538518),(403,3800421139085892550678),(404,693300829602254309268008411158),(407,1062963875161890992),(408,1148518521568034846),(409,125359158239381),(413,3800484190580992712726),(415,9408961001456865304727),(436,1116994424628510761),(437,75263602088697212062343304),(439,1121476580557750356),(440,136902688047273),(441,9187307297360724541588),(442,136903157612697),(443,14765236369),(445,544992736295166025),(446,170982246203442),(450,8560226109437932273733),(452,5172482445883365803653988177166472),(457,10939727956),(460,187468880224264),(463,8412526037910505988148),(464,851279847053607069),(467,9408978992213727133853),(468,169328347856925),(469,138551150149807),(470,138551150149788),(471,1135011021691650204),(472,3837138962656105013265),(476,110514207531161),(477,7637807818416556523665),(481,74961518347386320195920024),(483,17614197995915266153719024705901805612),(484,42207654384945563241256656836286931076),(485,31133566511758590756855830),(487,16711491737),(489,9408681738693791424662),(493,1148514122985627798),(497,31133566489232894025179177),(499,153937466613785),(500,1139532215988371540),(501,10920940906132227260433),(502,121509860581523),(504,80273342496835),(506,262474421489161483201370275844),(507,767592950577297070781524009010),(508,887298196832829572),(509,896305396087570564),(511,136902687924377),(516,8486403092796035375156),(517,88520953937948),(519,4706091014078297540169694620868744),(523,1026937276964864197),(524,954875284611965060),(525,1026932878649892996),(526,1026937276696404100),(527,1026937276964839556),(529,136899399024664),(532,391843407708004377),(535,1000348642941862232041174974470),(537,8560262138234817093768),(540,1121523315305422983),(542,812120101642940573180854870041),(543,70126220910801628597510310),(544,1035941177416278150),(545,8486479664990051819654),(546,1035945575865442438),(549,815235655193903188),(551,2695489),(554,31435797966661148203360264),(560,5756068766866458976280),(561,954875284611965063),(564,1261048029516054545),(565,9150301217023463555192),(566,27716837426),(567,1396146124611641369),(568,3984960646211910934569),(570,923326993851793540),(572,932334193106534532),(574,1148556459015700687),(575,986377388634980484),(576,119860593524899),(577,1121523313023107126),(578,8560262142083443753095),(579,1950163646038802464),(580,544992733073539101),(583,26296424243129542303432729),(591,1121496371229933622),(592,9408979001009820156061),(593,13208337187768711651407),(595,900820539244347422),(596,347129889971836512383149130437777035559032),(597,631419546219547743431612039302),(598,77075699505508196780597405),(606,16711753888),(608,3800484176835083935785),(609,8781582534722819711121),(613,3726625148993387511849),(614,1121523311009832984),(628,1040449724912705683),(631,4605245458077011126423508481554209914631536644),(632,819741999438700567),(636,1121512867729973332),(638,118761685573767),(640,9187518998432269648040),(641,118210990121095),(660,13134568225872583925796),(661,18858287172),(662,3800421135786149412889),(663,730469250679269276163577626630),(664,169328482099229),(673,1148554256703225886),(677,120410818732189),(685,139101979771037),(687,136904834859108),(689,7674732831760427630725),(691,11363649245956488470569),(693,4612077878327904542745),(695,120960776265929),(699,900789199538929694),(705,127007083143303),(707,1531279405287645221),(711,7416370328337436999816),(712,13134550211474074664996),(713,104465954168995),(720,562996686222671901),(721,3837377677627759157284),(722,1076488417469587590),(723,71334740861516989099909265),(724,1026930677142986857),(725,127558852665542),(726,14430101705),(727,127007486189734),(729,74959267587872811111186552),(742,815238954265788563),(748,454910296507981865),(752,1396185707164639254),(757,9150634525732254580777),(758,3800421132486003859478),(759,614073270037951501975567982621),(760,6161676446911785771081),(761,169328347815977),(762,1135037413527748780),(763,1860055372157902903),(767,120960775880849),(768,1139538264443093156),(774,1035932930072174726),(776,42374193257627880684992917636114882601),(777,14497218653),(779,1139537160501665897),(782,981902380337037398),(785,9150485859658302169097),(786,770030744659466993303550107670),(787,1144045712428351662),(788,7379454317793766481929),(792,118211393167520),(793,105015575683230),(796,125907571515525),(800,136903425753172),(803,153933574250518),(817,7342632904284024488068),(819,7563957791726800871560),(820,886396201694690895436865437737),(821,562996686356914205),(822,15503909065),(823,3726683702386955296809),(824,136902687842461),(830,11363757359288130379812),(832,13134545706772720951337),(835,9297920205609078169724),(840,1396146124410314777),(846,1751936540138848260),(847,136897519493157),(848,140204444410040),(849,1787965337157812228),(850,841829452995819733505047314436),(851,2213847999418753818632),(852,1823994134176776196),(853,8560104494653659881605),(854,229254349103172),(855,27985150037),(856,3514653),(857,3547445),(858,126941269622481847775969294),(859,10330361345906179227665),(860,31133566511758590756855849),(861,55617266207344130883035289),(862,1035927981732978822),(863,9408978983965980623005),(864,154485410684981),(866,3210003715043231006745),(867,62871780364728738858016904),(868,3726481016211514793992),(869,14352044320389790793794),(870,118761148981408),(874,3514649),(875,3547417),(876,139102717730973),(877,7969930235296411230230),(878,3481959),(879,1148522920622260386),(880,16979525716),(881,3547421),(883,14430150854),(885,3252517),(886,2535563671855448907461402672087084),(887,138555109138552),(888,544992731664162824),(889,140203236565190),(890,9335034403677772824780),(891,186931473547349),(894,3449129),(895,3481897),(896,31133566489239492302766102),(897,3547433),(898,140203236565127),(899,1783483730447679532),(900,1121515616441270326),(901,1121497474365194292),(902,14765252753),(903,140204443983974),(904,13208413748962577801223),(905,6752269527285920596103),(906,11474338740137988890665),(908,272377942209160293484603949078),(909,2287666510257906286624),(912,107598198429891477224464425),(913,11474343214599618478088),(917,3547447),(918,1117012568382734456),(919,756685010740740136),(925,3547457),(926,1139514621251829917),(927,7969961802832651796612),(928,1139547059999326328),(929,9298230997419579539660),(930,981897982156275784),(931,196266852524068),(932,1148513574035144863),(933,262474119257666047147497807878),(934,3449191),(936,154485410668580),(937,3481929),(938,1143994578694602873),(940,10330568534579856269337),(941,9408668240540165488790),(942,14610298737421724516418),(943,693321382779867170222953979929),(944,108202661339699891323461673),(945,1026900988382969956),(946,126041880362107988462764085),(948,17114316911),(949,139654620749944),(951,13208364209366677250121),(953,77077802695561169266270353),(955,136904701313177),(956,1139529466739499168),(958,2941269),(959,136902688022697),(960,10330568534580795875353),(961,65894390187793823386845316),(962,900800198816596040),(963,186923755413577),(964,954843394345042004),(965,311992929939422357805041467422),(966,1134987379439861884),(967,1143994578694602878),(968,963850593599782998),(969,819735405523927094),(970,1035908187637710950),(971,584377824689800799288105926788),(972,3416421),(973,3481957),(976,968375087236669593),(979,1148522919883980959),(980,153936527040529),(981,13245217141474728493097),(982,140200014872738),(983,1148548759145513122),(984,136904768299161),(985,77075699519013497903227025),(986,684627416702812184),(987,1135026966892191868),(988,810728206269186100),(989,227057339220018),(990,657604719426961424),(991,3209981195945246973981),(992,126034354072493372836585513),(993,257513593355233567821487407121),(996,3449209),(997,13208364209366676987945),(998,1878069770868924493),(999,138552693219412),(1001,138548934582325),(1002,31435871731111196889522201),(1003,6247244621162532862840330510188548),(1004,6247244621162532862840330510475270),(1005,1117012568181407864),(1006,3121473),(1007,120960574922953),(1008,215423631761244701193729769497),(1009,11400551742402673942569),(1010,7268841412844082880644),(1015,9150409303414520447096),(1019,487301963811353673864738312059618219671556),(1020,1396163716932059167),(1021,1265568125979009046),(1037,9150490359409638965264),(1049,74960817064825511073480744),(1070,711649014467035166),(1080,89618654216292),(1084,1035937876733272169),(1087,66527433498692),(1090,1950114167680049193),(1092,139102986404013),(1096,187470759501860),(1100,972888033719558280),(1122,8486403092793753395252),(1132,8486475169637231820934),(1144,9371972920119111884869),(1146,9371972920119112179817),(1147,1148518521434792086),(1150,139654889177209),(1151,14765719757),(1152,17047715961),(1155,1116972980930379896),(1157,98966516506685),(1159,14765719759),(1172,981901280825409620),(1184,1026940575633997924),(1193,38387195256937462955900969),(1195,2150190453584401461496005454520324),(1197,1035946675981107400),(1202,169328817659957),(1203,3383639),(1204,3383607),(1205,2547993),(1206,2287643992258695602198),(1208,1135026966690889852),(1209,131401304367238),(1210,1261055728110796825),(1211,1044953874296242312),(1212,2810137),(1213,886458763938104537795170590758),(1214,3468379716618840883208),(1215,1396149973036736534),(1216,11437373172956055117855),(1217,118761685508249),(1219,118211393167510),(1220,1144045712428294318),(1221,16711122996),(1222,12147720312),(1224,13208364209916567396422),(1225,119307280253000),(1226,119305065267224),(1227,110514073313433),(1228,227799103071384261606997467148),(1233,833250051756556328),(1234,66527433556053),(1235,119307279958088),(1237,2548021),(1239,1148519072331456662),(1240,3416405),(1241,1391646373744869408),(1242,1040450275608436886),(1246,977367990826237982),(1247,1044953874296258696),(1248,140199276593311),(1249,16711753912),(1250,118761685508243),(1253,169328482099236),(1254,9150274193224595308596),(1256,16979230772),(1257,262470492037476332793191841836),(1259,7933005284632488460420),(1260,824258248953766023),(1261,3210012724991399206943),(1263,391846156621488159),(1265,574473094970082794893887996036),(1267,3416373),(1269,154485410668594),(1272,382843355279015972),(1273,382843355413258276),(1275,3837377684775725727780),(1276,824258249356419222),(1277,3514709),(1279,25300795477),(1280,6789108968389319229576),(1281,3383655),(1282,2941285),(1283,11400358071124277542924),(1284,139102718132429),(1285,118761215754333),(1286,118761215746201),(1287,120411020066971),(1288,1148518522441425049),(1289,1071984268623323333),(1290,120960977182867),(1293,1391646373409341462),(1294,101166009729078),(1295,9371635123209427206198),(1296,113260906135695),(1297,1121498015665127448),(1301,1387141674270367780),(1302,1148519072331456665),(1303,972895730301067411),(1305,1396149973036736550),(1308,3514711),(1310,169333179736117),(1311,130857454665901),(1312,981897982156111924),(1314,3210048751039303434262),(1315,257515709381291302889053274120),(1317,1531279404817883209),(1318,716158662482231443),(1320,8412616116498780954676),(1321,8412616117598292582454),(1322,15975348768584749072392),(1326,423386195876372505),(1327,7379454324941129851014),(1328,4685720721840937361433),(1329,22079512644),(1331,2793753),(1332,2810165),(1333,257506036793998641153001570312),(1334,154487222747158),(1335,391851654179455001),(1336,186925366026269),(1337,14765695177),(1339,414377897109954582),(1340,18858344533),(1341,14429659281),(1342,1396163716931960863),(1346,1396146124611698710),(1347,1044961020786090148),(1348,169880721203268),(1349,62870636653085369849487502),(1350,7379409246058533036055),(1351,7674624745369370738828),(1353,1121523864054464665),(1354,2941225),(1355,1396146124611698719),(1357,1135011022027194523),(1359,125907236135081),(1360,170979897163798),(1361,4612140928723895902261),(1363,27808430103891370167156744),(1364,139650795937950),(1365,963857191877664901),(1366,15348159487672958091272),(1367,9150553435095270719608),(1369,140200014831767),(1372,169333179719716),(1374,3800443658184346378262),(1375,309517654655852345189688967228),(1376,85837127803408787548921885),(1377,14497210528),(1378,1540287703718486089),(1379,972891882479943837),(1380,120411020066973),(1383,9372081014208897974367),(1384,7969822190145161576581),(1385,136904701575352),(1390,14430150806),(1391,846777897163235461),(1393,7932928701997742473352),(1396,77076031591943567542861958),(1398,6789226074074929946774),(1400,792721505079361672),(1402,13208332683068834390054),(1403,16980336794),(1404,6752319063033396625460),(1405,1693492011779170345),(1407,2089023),(1409,9297978755151536250903),(1411,9298185943824139460677),(1412,972895730502197383),(1415,154487558414404),(1416,3394583752916427022344),(1417,27985092676),(1418,10921224649951651635236),(1421,2941237),(1422,968373436358566035),(1423,59243416400319521383055493),(1424,1396149973036507155),(1425,4464580466589988864008),(1427,1261025489930362899),(1428,3394583745769601490969),(1429,108202698242201285109932073),(1430,118761685901513),(1432,1144034165945630846),(1433,119996218070693340481052697),(1434,76774722469722402436710526),(1435,586853704731496090487578239174),(1439,2089191),(1440,17114259615),(1445,7416419864085382987912),(1447,1148545463832150192),(1448,13134568226422474448964),(1449,140203236450505),(1450,1540287703248609302),(1451,99135754491495030974652441),(1452,2089167),(1453,1261048030589878297),(1454,1396163716931960851),(1456,7637744768021773295756),(1461,1819512527466668073),(1462,972895730502393991),(1464,10921224683490514378760),(1465,31133566412661804285370376),(1466,702640708921819161),(1467,70126220906306276918108296),(1469,2941239),(1471,2029313002488157380616),(1472,1932061834005889032),(1473,1148536114828992671),(1474,117111948312733),(1477,7674633752568625479820),(1478,8560329690579020873862),(1479,8560262142083443769477),(1480,574473094970082798742581878982),(1481,31133566489239492303028262),(1482,118760745992337),(1483,7674633752569565028492),(1484,17114194079),(1485,7895918079571503816727),(1486,108202698242201286787850313),(1487,7969880750134456926341),(1489,1396172513025081391),(1491,7969822202789545279623),(1492,7674638256168252850309),(1494,7221260807318735326679160785797124),(1495,62265583384414002768642182),(1496,66194592298161547586437254),(1497,136900472963112),(1500,76171108312835801694470316),(1502,136350717173800),(1504,14429708441),(1505,1044961021591658672),(1506,65288783476248604302254213),(1507,65289927187903518518485139),(1508,972895730301067417),(1511,7969822190145161560199),(1512,13758627997),(1513,15237506058024617820198),(1515,13208620914545437368393),(1516,886422498893990006202122821705),(1519,12654934865557425012774),(1522,227054990180374),(1523,129757942980784),(1524,14497161376),(1525,14430052512),(1526,186923352809557),(1527,1540278906014588953),(1528,129755862401193),(1530,3394583752916427022358),(1532,14497276039),(1535,120960775856281),(1536,136904768422041),(1537,136903627563161),(1540,14765711561),(1541,7969961814377993674887),(1543,14765260945),(1544,14429905049),(1547,990909029970157728),(1548,17114456254),(1553,591805464962424588981524570308),(1556,1121515067961434281),(1558,1860038328989442073),(1559,1540281106178498585),(1562,118210789040281),(1563,30240126787609),(1566,2924853),(1569,391851652635893782),(1570,549493034635927602),(1571,16711868566),(1572,127008090284239),(1574,238052656472117),(1575,544992731664162838),(1576,120960775872669),(1577,17114652862),(1580,107598235323386772274618404),(1582,169328817692725),(1584,792717656788680840),(1585,1261055726500126728),(1586,1261030437799796753),(1587,9150292209824074612856),(1588,257522055762161382530610438152),(1592,8412679160296561352741),(1594,118760745984153),(1596,13490184345),(1597,20737392725),(1599,138555176222820),(1603,118761685704851),(1604,1387164214124494889),(1607,11437373172956055117849),(1609,89464348029142593159110664),(1611,7969822190145161552008),(1612,11437445230550093045801),(1613,93695551328666361425813529),(1616,65289853400915678338285701),(1618,55616823422432118175875205),(1619,7969822202789947973768),(1623,11363649245956354228265),(1624,229254953082953),(1626,139648446701596),(1630,855784546662424726),(1634,4706083583113257583045430704406660),(1635,1261055727171215367),(1640,50176177573767325092659228),(1647,1387164214124421149)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2751072 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22c20c7c64f031d 0x70c492818f0c22 0x70e2768923088e 0x1f3a308c3570331) (w 0x70e0e1892f008a 0x123a3d2c50d0331 0x1fec323448f861a 0x10d410785b08f9f)) (q (w 0x114465420f9116 0x1fa62a484808b63 0x1fee5e88ac30af2 0x2282402c5e31525) (w 0x207632488118d2a 0xa7c345898307b9 0xd6441ac5150546 0x20f43d08834907b))) (q (q (w 0x20d440e88a4906b 0x1924450481d8c1e 0x1d8c3d587ca906b 0xc341c887950c96) (w 0x1cbc3dc87930a02 0x541b0835f06b2 0x192445080110016 0x3162280c81d100a)) (q (w 0x8646578887187a 0x1d8c32685810b76 0x664325870f0e5e 0xe44008800b002a) (w 0x1e843c9830d1142 0x1e14324864f0f72 0x2c00a85150a02 0x14544c145018022)))) (q (q (q (w 0x2076325888e8f57 0x2a5c39289e7195e 0x22841c887ab10ba 0xc3438782450c92) (w 0xd6439787b90f26 0x54280836106be 0x2292280c0110016 0x28aa280c5010d2a)) (q (w 0x20d23f1c3bf0fc6 0x2dec3b045018a02 0xf3c43948359932 0xf7a41ac3bf106a) (w 0xd642c9826b0242 0x4400580150f26 0x220a090c2a3053e 0x1b7433443df900a))) (q (q (w 0x1f8c39382f50706 0x1cbc10c8c9912a6 0x5441a83df06c2 0x4841df80110016) (w 0x1ee4280888b114a 0x5400580110c9e 0xb545ce8ac48243 0x14f429c87750f46)) (q (w 0xdc39786b90f82 0x1e1444385b90802 0x22841c888050c9a 0x1ee444b887d008a) (w 0x165c00a800b0022 0x19a216ac6850b02 0xe442fe8a2b1636 0x8426088a1076a))))) (q (q (q (q (w 0x1ee423882190b0a 0xdbc00a800b0022 0xd841ac872f0f26 0x222c090868505aa) (w 0x2c008864f0a02 0x1bc4084021802a 0x8438788a50726 0x207444e85011116)) (q (w 0x1e82010c813113a 0x1a5c452412186aa 0x1fa217ac61905ab 0x1a6445043838aae) (w 0x1e3a1efc0450727 0x4400586970d12 0xbd644982f5002a 0x11321efc3df0041))) (q (q (w 0x2282226c4a3084a 0x1e24251c6990ca6 0x1306008800b002a 0x8443b86550725) (w 0x4c428984fe8a03 0x5400587910e1f 0x194445047a18022 0x1e64390888f0d32)) (q (w 0x1e843c2865f0f8e 0xbd4090872f0b7e 0x4400580150f22 0x1a343c741218982) (w 0x4400580150d2e 0x7d42aa857885eb 0xf7434c88a10a1e 0x543c882a3053e)))) (q (q (q (w 0x140409080110016 0xbd4409802107be 0x2d6424041218042 0x1e3c450850f0062) (w 0x2c00a86970d32 0xf7c3c881210022 0x4400580150042 0x16fc32f40219026)) (q (w 0xa8e22085048243 0x1c7217ac4af0881 0xab61868717055a 0x13aa1efca6917dd) (w 0x12342bc44c18aa6 0x1cbe2a285788a03 0x31923d0c13d11ed 0x151424047c183da))) (q (q (w 0x4f401347e38a9e 0x204628684fa8fd3 0x2e32409c06902a9 0x299c3c345d58baa) (w 0x130628d84c0903b 0x24e241ac04512b9 0x232c32a883d8d32 0x39c0798790907f)) (q (w 0x48c09687909083 0x21d60778a0090b7 0x1c603d80710f21 0x21f603a807f0f21) (w 0x160416b82d107dd 0x1f1450187d10e76 0x1524366892885a3 0xb5e28f85570aa6)))))) (q (q (q (q (q (w 0x24ba1efc3df12c9 0x16c277473b8c9a 0x10ec2d544ef80c2 0x22061228a848b57) (w 0x29123f0c30d0fc1 0x1e3a446c245084e 0x2cd209ac1350276 0x1a43784893826e)) (q (w 0x2662a78098912b 0x37606e80e10361 0x1d2a0cdc5330335 0x7bc01e474b894a) (w 0x6cc54d81b8807b 0x7be2ed86648367 0x32ba149c4350525 0x130244bc30d055a))) (q (q (w 0x154c60b40f181e2 0x168432180028983 0x190e324817e8007 0x13fa44dc6610d41) (w 0x226e44d889f867e 0x182c0ed48a38a1a 0x180c2ef863e914b 0x230e34c88d4915b)) (q (w 0x1e0e3c184310019 0x15e426285451481 0x7d4291809906ea 0x23341cf845491b7) (w 0x14dc46d88c903de 0x12ec29181f50af2 0x231c26d87f300ce 0x7be1e788a709aa)))) (q (q (q (w 0x17041228bd30e61 0x233c1f7860f084e 0x2cfc57f86891196 0x242c34a88d71306) (w 0x7bc51181eb05f6 0x231c46a85491072 0x13541668a410fe6 0x52c26784c509b6)) (q (w 0x7d42bc83cf114e 0x1a5446b41ef8a46 0x148c0f78a0c873f 0x236e02288d483df) (w 0x28e23b85570145 0x11de4c5826d073d 0x1d8402b89bf118d 0x1c9c37f86dd04e6))) (q (q (w 0x914465819f14fa 0x2faa3b0c8cf0b76 0x204427f844102c2 0xbac05e48ef8a46) (w 0x1ec630863d05d7 0xbb417d87f309b6 0x11f442b88ef0ec2 0x19944d18a2303de)) (q (w 0x2334291865d0296 0x19cc23b80070c96 0x19843b0c98b073e 0x169427d88ca91df) (w 0x193446486890d72 0x1c32588cd0a46 0xf3c45388c70ec2 0x262a47bc777119e))))) (q (q (q (q (w 0x23dc46b48f98d2a 0x178c477853711f2 0x18b434448ef8ec2 0x23e446b88f78aea) (w 0x1d86291876111de 0x178c46786b9118d 0x7fc2ff48ef8b9e 0x242e0b084fe9207)) (q (w 0x13fc47b8af90791 0x23242a088ef1196 0x290401888d50c9a 0x243c0fd84cf1072) (w 0x192c46685790aea 0x1ddc1e788a70ec2 0x1ee21e4c5230cca 0x148c27f8bf9024a))) (q (q (w 0x193446447618ec2 0x14dc3b088cb0d72 0x1c2c3bb88cf0792 0xf3c453864b119a) (w 0x183c12287188793 0x233459f8689119e 0xef41e788a70c96 0x288c0f788570232)) (q (w 0x236a0f7c14b0792 0x7be0f788d70d2a 0x1c66291890b0979 0x2cfc5fc847d0881) (w 0x1c64330c66109f6 0x262c339869511ae 0x148c1e481ef1196 0xdf45ae41ef8c96)))) (q (q (q (w 0xba415243c9862a 0x1d865b086268e33 0x236e26284cf1481 0x2fe440882f50af9) (w 0x7f42bf48ef8a1a 0x24d6325866091ef 0x262c1cf898b0ce6 0x1c624a4c447127f)) (q (w 0xde431f863d058e 0x1c66189823e858f 0x254e40b8a771191 0xbaa3c0ca790f01) (w 0x16c35142eb896e 0x195c20d44b780c2 0x106e275848b08b2 0xb342588689022d))) (q (q (w 0x23e446941179186 0xf9c42b4459822e 0x205c5f788c107b2 0x259c3b886d703de) (w 0x12f2258c4e10ece 0x13ae08b88d30ae2 0x12c4275826d1189 0x14dc2a2868d1192)) (q (w 0x45c469845911ae 0x215c1ec88c08963 0x236a461c10b0222 0x12bc27d44b18962) (w 0x111c13682f491b7 0x258c27588c692c7 0x12c44658bf909f6 0x234c2b6845911ae))))))) (q (q (q (q (q (q (w 0x1a5c4694117822e 0xe161c284de88b3 0x15d2258c4d70395 0x16c426a850b059a) (w 0x19cc4c58458859b 0x235c5ac82cc89d7 0x172c2d542cd89d6 0x16ae0f887e889d7)) (q (w 0x45e2be81170af1 0x11622d8c54f1481 0x27c5b0445991f2 0xb9e17380bc8fd3) (w 0x234a2d8c5450b61 0x1c4411049638c9a 0xb4462786b31406 0x197c41087d10f8a))) (q (q (w 0x1a0c28781d90702 0x133c30385750af6 0x69c494892313a2 0x2d641f480330ca2) (w 0x24b449780451242 0x23cc49386990d2e 0xac24a84188067 0x22f41b0882c8057)) (q (w 0x4b40918788834f 0xde415e82dc8443 0xb76314815485a3 0x40608081070d45) (w 0x1e3a1bcc695123d 0x22ca1f4c9070d26 0x24da24ac8b100de 0x472314c92b00de)))) (q (q (q (w 0xaea351c5450a9e 0x2cb41c147118ba2 0xe0e26a850b0aea 0x138426a850b0c25) (w 0x185c32f87c71362 0x1a64450806f0f22 0x1a1438884a3110e 0x184e008800b002a)) (q (w 0x220c3288787111d 0x16d415d86168e23 0x1c444d887c70cbe 0xaee3428653110e) (w 0x185e2e185bd10e1 0xe4e30982bb0725 0x184e0fa852306d5 0x1f6a388c89109c5))) (q (q (w 0xce2438c5450a9e 0x752443c1111542 0xadc04b4187830e 0x14e0298442812f) (w 0xeea15bc13110b5 0x153c3ef43bb83ee 0x1f7e2ac83768887 0xa4a2b7c50b0add)) (q (w 0x2405142938a16 0x10f62e0843c8147 0x9a163c2d1058d 0x1004356402783e2) (w 0xec617d83b090b7 0x13ba16ec14b05b9 0xfcc06244ef80d2 0x2560ee8094818b))))) (q (q (q (q (w 0x223e48e85bd1299 0x22464a685b71289 0x2392479c4d5169d 0x2402493c8dd0b7a) (w 0x2402494c06f167e 0x1a5c417496f80de 0x3062a480c09307 0x261645e85bf1299)) (q (w 0xff4581853705dd 0x265c63c85750842 0x135403785210772 0xce41f281528773) (w 0x1b5c4b38bef0b32 0x4443b887670e56 0x265e57f8338931f 0x7644cb859914dd))) (q (q (w 0x189427085370af6 0xee44168111131e 0x25544a685bf117a 0x1354000806f0d32) (w 0x25bc06f89290b0a 0x1bc34c88ea8773 0x1a644c243b98772 0x1b7c3028be7060a)) (q (w 0xee44b7868d0726 0x24a400085b500de 0x434c88908773 0x22f21dcc3b900de) (w 0x1d0a2e2c9450b8a 0x24a41dc46259426 0xa34306868c8773 0x10640038029050e)))) (q (q (q (w 0x2a7c116863f099e 0x21e410583050c0a 0x220a014c5b5167e 0x1a143d684198c2e) (w 0x137400083b90052 0x12e626284b88c2f 0x1d12441cc7b1395 0x21b22dec31d0b7a)) (q (w 0x1bc3e9869913be 0xa862a482a09253 0xa8449486590811 0x16f430b89270416) (w 0xa943d38b3f0c3e 0x137401486890c42 0x41dc86850832 0x24a420440298d1a))) (q (q (w 0x149c32c81fb03ea 0x13b432e857b0aea 0x82c2678617124e 0x426e8b3f0052) (w 0x220c20442a18772 0x12442ca82110462 0xa430182a10a6e 0x2cfc43c820b124e)) (q (w 0xee400085b50c2e 0x24742e488bc8053 0xa6014896e8463 0x1e4a150c299075d) (w 0x25021d7c3fb1792 0x126a1dcc4cf098a 0x4dc15144198c16 0x2fb43c5400f801e)))))) (q (q (q (q (q (w 0x17262a48bfe8b7b 0xc8e1ac87770645 0x13cc25282d3078d 0x259c5f78c8f066e) (w 0xb4e088830d12d2 0x14f429c82450e95 0x46c19b8bef09e6 0x26c44b4896709c2)) (q (w 0xc3408886d10d9e 0x2ccc617875c8237 0x1ca43e686d51472 0x14042be43378e4a) (w 0x182e26d8b8a878f 0x23fa30bc0451265 0x243c18e474b8ab2 0xc762ac80310e96))) (q (q (w 0x24f43a5c81d0f51 0x143c41389170ca2 0x185c2858507124a 0xc763ef8803063a) (w 0x143c49680291271 0x283c5d846178a36 0x24b226bc7b709ae 0xea438f89fb0dee)) (q (w 0x1bde427830d03ea 0x5023bbc64d1259 0x13540f9857507da 0x13fc5fc85ad097a) (w 0x279c4b287d30a1a 0x13fc07f85e10e4a 0x1e2e286814b065a 0xfb44f387d312c9)))) (q (q (q (w 0x15d419a81410e4a 0x3fc25e84d5038e 0x13fc5fc85ad0766 0xcb43c589610d1a) (w 0x1e2e286830d0296 0x1a3c0ec83b312d9 0x1e9e25784b30afa 0x1102401c55712e1)) (q (w 0x3fc5fc87a704da 0x1106408850d09fe 0xce40bd82ab047d 0x1ac40d189990e36) (w 0x1f4c0ef836d12d2 0x8641ee87170e3e 0x24244aa81a70752 0x213c436830d065a))) (q (q (w 0x115c2d2423f8766 0x251400d823f0cca 0x1a34325847f05d2 0x2fe407f81250d12) (w 0x1eac2e484ff09f6 0x14dc24688db12e2 0x1434450857906ea 0xf3c45e423f905a)) (q (w 0x279c39983ef05f6 0x1f4c1de82ab8752 0x7fc427886d1012 0x8fc0ec81fb03ea) (w 0x110211fc30d105a 0x2e0438f42e98f16 0xf761ac86a086db 0x20b44c5823f11d6))))) (q (q (q (q (w 0x23ac174898a847f 0x8fe286889b047e 0x2022174c50d113d 0x1b5443687a903ee) (w 0x24741d4871f14c2 0x25844c5878b061a 0x14342be81d9047e 0xaac404444191d6)) (q (w 0x262c0ff830d0fa6 0x25841df8441105a 0x15f40ec884f047e 0x2532155c8eb0a1a) (w 0x165c4774441886a 0x192c58383271272 0x115e326892d123a 0x14342d2c3271271))) (q (q (w 0x24b43258b07123a 0x169449646a18c9a 0xefc4b645a5923a 0x1994416835711d6) (w 0x169411f89610f62 0x2c1c22b81d90d42 0x1934496864b1316 0x1e2c47543bf8bca)) (q (w 0x199445e81a706ae 0x22f428f85e51316 0x10a4338884e88af 0x52c61488eb028a) (w 0x51649c851f1316 0x5142d2c7b11059 0x22f42f283bf08ae 0x103c1ab801e828b)))) (q (q (q (w 0x7e0048aab028e 0x25fa0a3c51f1851 0xf7c3bd83e10e56 0x51c4758bef14de) (w 0x179432589e30842 0xefe326898b0a3e 0x22841df8007003d 0x7e49c814b0bca)) (q (w 0x16244e58c2911d5 0x1b444f389b109c6 0xdc00f805702aa 0x192c4a289551272) (w 0x262c28f864d125a 0x1e2c0a388ea803f 0x1c9200fc98b003e 0x192c4a285e11962))) (q (q (w 0x25844c5864d125a 0x18444754147847e 0x7c48e850d028e 0x30b41fb8bee828f) (w 0x1dc43b3872b12ce 0xabc4758787061a 0x7c48e81471272 0x24b432589451316)) (q (w 0x25342d285e50c9a 0x7e45e85e5028a 0x19c448e4145988e 0x10a42dc886d109e) (w 0xd5c4758037186e 0x262c45e8955034e 0x1934496864b128a 0x16e41b8891c828f)))))))) (q (q (q (q (q (q (q (w 0x25540a382af806e 0x1934496864b128a 0x51e0a28939117a 0x1e1c39482430ecd) (w 0x24743d8882d01b2 0x192c4a2890912aa 0xc34326892d0bca 0x200a121c9391316)) (q (w 0x1b3426b857f0182 0x213c61b886d03e6 0xdc40d384290872 0xb0447582430a3e) (w 0x51449c8147129a 0x7e4c588bd003e 0x23ac0888c471271 0x3fc45e81a706ae))) (q (q (w 0x14343324145803e 0xb04157894c828f 0xf3c416811111d6 0x3fc0a281471272) (w 0x251449685e5003e 0x22f44aa864b0c9a 0x5162e38c92803f 0x31fa0a3c65d1319)) (q (w 0x51c46a830d0996 0x1ddc0d3c01f028f 0x17243db891c8487 0x193449686f7034e) (w 0x69e2918a0d1316 0xecc37f8b15068d 0x1efc38d871d11d6 0x202417d87d319be)))) (q (q (q (w 0x7640fd81ff109e 0x19bc32289f0855f 0x19943168374877f 0x21b21f0c5230d12) (w 0x16d41f081f5055e 0x192c332869f128a 0x24e4291898b003e 0x9b44a642af847e)) (q (w 0x35c32589450e2a 0x7c157835911d6 0xf8611f89391316 0xabc1ac81a711d5) (w 0x23aa0d3c3e110da 0x31fa157c3590486 0x202429b806708aa 0x16d44b884c70af2))) (q (q (w 0x1934332892d099e 0x7c3db891d055e 0xf8625d81f50a46 0x90e26a82431239) (w 0x74407e80c70175 0x193c103836b15da 0x90c475812906b2 0x11ec2e48a0f0e5e)) (q (w 0xdd40fa852307c2 0x2c1c1df40bb83ea 0x7c325869f128a 0x270c48e864d125a) (w 0x10e42ea40c79316 0x192c4a28715129a 0x13dc21088eb04ca 0x24745818acf0a46))))) (q (q (q (q (w 0x26043948a39055e 0x7c1af88d51272 0x21b40d38961079a 0x31c1ac88eb0176) (w 0xd640fd82aa8487 0xaae1ba8243018e 0x15e2157c4cf12e1 0x90c06385231216)) (q (w 0x213c13c833486d7 0xc3427f8ac901fe 0x9e4262897084f3 0xaac1b5848d0ae2) (w 0x23ac46a83cd0486 0x21b4063835906be 0x148c0d389610176 0x24e04982b88177))) (q (q (w 0x31e22e84911721 0x69e03181ed14d5 0x13d420284a50b79 0x30dc4f985e109e6) (w 0x4444b4896713f6 0x272c49c87170e3e 0x262c34f89450f16 0x7c48489550c96)) (q (w 0x193449680bb105a 0x90c0a3891c8487 0x51e00f864d125a 0x90e5aa89791025) (w 0x262a13cca630879 0x251400f891d0bb2 0x1382155c64b0eee 0x213c4d881f31416)))) (q (q (q (w 0x18c3e086c90da2 0x193c46a84d5003e 0x24b428f864b128a 0x2ec41682ab0c9a) (w 0xdae0fb84bc8573 0xae615582b91012 0x11021dfc4bd0555 0x2f9c2fc8b370a52)) (q (w 0x25841e283ef05da 0x1ccc1f38939047e 0x1c7c4f3879b0daa 0x213c3e98cdf0e3a) (w 0x193432788d509aa 0x7c34f864b128a 0x147c15c886d03c6 0x2ec41682ab0bc6))) (q (q (w 0xf340fe83be879b 0x322410d8086877f 0x1be44f387991406 0x16042dd82750df6) (w 0x25542108435129a 0x2e3c3c640879212 0x1c6c1c68087145e 0x8fc5b68961078a)) (q (w 0x24b432788d509aa 0x1a7c32589450c9a 0x18c15c886d03c6 0x202417d80bb105a) (w 0x23ac28f801f077e 0x21e15585e3028e 0x21c49c810b0db5 0x24b415c886d03c6)))))) (q (q (q (q (q (w 0x2ec416864d09aa 0x27c2043c2ab0a3e 0x152429a40bb8b46 0x1a2c47e41478312) (w 0x1aac14182d10c5e 0x3cc117832b1142 0xbb42e9828c8437 0x98c4b4873107de)) (q (w 0x8f41c082a10672 0x1c117821b0656 0x86e47583bd01e6 0x1f2432c85c50cbd) (w 0xcac1c083ef0e6a 0x2a54137423f877a 0x253430782450f96 0x1a5c4b08b3f0d12))) (q (q (w 0x84411c89450b8a 0x86c45e82fb047e 0xa449c813111d6 0x7fc40481d901fe) (w 0x5dc0fd81f510da 0x163a10dc61701e6 0xa44ae4239813e 0x19b449c423f810e)) (q (w 0x8fc32b892c84df 0x16fc4a6826f0b8a 0x1e32118c8bd0462 0x198a137c12f024a) (w 0x24e2150c0f301ce 0x196c496823f09fe 0x9bc0af821a8557 0x24b411f89390556)))) (q (q (q (w 0x1a1a10dc35b0cb6 0x24e410d8177178e 0xd6c32d892d047e 0x24b411f89390a1e) (w 0x193c4ae421b8cb6 0x24e210dc21b0557 0x39c3c6823f17f2 0x24b410d816901e6)) (q (w 0x9bc3438ae30cb6 0xd6c10d80f301ce 0x196c496823f1272 0x86e09284fe82d3) (w 0x914113426f8a1e 0x1cac45e83bd0672 0x21b4475865f0fa2 0x8c407f812b0262))) (q (q (w 0x8fc49c88fd02d2 0x143c27f865b125a 0x196c496823f1272 0x7a4588412b8556) (w 0x89e40e815882d3 0x24da118c06903d2 0x1764465864f0d32 0x24e42ec815a8557)) (q (w 0x12642fa415b8556 0x76408b42ab8592 0xb2628f88c68573 0xb46286894915a5) (w 0x2cdc140c28117e1 0x147c32584d51132 0x165c21388c50e16 0xe36210864d0bca))))) (q (q (q (q (w 0xe361c6826d119d 0x187c52085490af5 0xc2426d863d115a 0x20e419484690fe6) (w 0x262c2dc8a71119a 0x44446880350bca 0x233c3ba89b10dae 0xe345f7877b08ee)) (q (w 0x193446488f911ae 0xca646081ef102e 0x231c28f82b914dd 0x23e446b838d0652) (w 0xca60f788171182 0x23340c785b9119d 0xd5c32583710e16 0x193446480350652))) (q (q (w 0xc020c7c4ed11a2 0x1b5c3e04301860e 0x136c5ab87f30eae 0x111c46288170976) (w 0x562194c8cf0b82 0x15ec29b838d94f2 0xefe42b806903e6 0x205c41c839914e1)) (q (w 0xe6419483be8733 0x229c40b806903da 0xefe4c581ef031e 0xf360858a6d18c5) (w 0x2f4452083070fd1 0x7dc43b80c1004e 0x20e40f4839887c3 0x235a1ccc8171316)))) (q (q (q (w 0x297c2ca43f791f2 0x158c25c80cd0c56 0x2dc466809b1752 0x4cc52086b90f72) (w 0x2f4429b80530272 0x30408b857b07c2 0xefc3f981f70732 0x232419483cd10ae)) (q (w 0x7bc40b80690c9a 0x111c462818f114e 0x9e2029c477119e 0x229c0f7881714a2) (w 0x11dc4678447031e 0x3062194c0530bb6 0xe6646b81571186 0x1a3c2d8862d0ae9))) (q (q (w 0x235c0ab83991186 0x146408b81d911f2 0x233c02983291192 0x7bc40b806908ee) (w 0x235a029c18f114e 0x29c34a88cf04da 0x205c4c580531182 0x14e0c788a703de)) (q (w 0x42c2ba853712a5 0x135415c8b4110ae 0xd8c4b188170592 0x19740f7818f0e16) (w 0x2b1a029c053118e 0x14c1cf418f83e6 0x12cc3a140539316 0x23e45ac88d68573))))))) (q (q (q (q (q (q (w 0x14342ba85491482 0x1572164c0531196 0x19cc32e847b12c6 0x232c28685751316) (w 0x2362194c2c900a6 0x14345fc88c705a2 0xe7a168c0531196 0x270c2f18363067e)) (q (w 0x232c0f7898b05a2 0xc245f8433f80a6 0x71c31982010bea 0x1a5446b868d0cc2) (w 0xcfc3d2864b06ae 0x45c1648c470652 0x14340f7898b0ce6 0x25da08bc0531196))) (q (q (w 0xa0624884970502 0x179408b850d0aea 0x24fc02988cb0f4a 0x14c465850d0f4a) (w 0x45c23982d08593 0xd8c45183f6822f 0x7bc16481171386 0xb42029c0531196)) (q (w 0x14e02984d5098a 0x45e23d826d11b1 0x235a0f7c09f151d 0x2322164cb3f08b2) (w 0x1024134865306f6 0x1a6446a82cd118e 0x14e02988d30592 0x166a015c02b0595)))) (q (q (q (w 0x12d402742698ed2 0x16dc3288930809f 0x248429b84e08593 0x1f1c4d8857b0ca6) (w 0xb2e16484d50cbe 0x244c3298cb11241 0x197c3e382cb1262 0x2cfc49942cb8592)) (q (w 0x2a441e86510596 0xe3c4d9831e8153 0x155430e42cb861a 0x195402942cd8a8e) (w 0x2c4c200891285a3 0xb1c3e38c710bce 0x222c2b9865f0912 0x24cc16486511262))) (q (q (w 0x1a6449c80a9167e 0xca641f86971276 0xc42ba84cf0c39 0x1a0c39e88450652) (w 0x222c3d6868d0c12 0x194c4908b59059a 0x1a6449c86971276 0xb2410283a8859b)) (q (w 0x1a6449c8b3f1266 0x20fc18686971276 0x208c61b8862840b 0x81442281fb03e6) (w 0x2a6470883f0152 0x1ebc0544205859a 0x24ec10282990c42 0x2482054c88b0d2e))))) (q (q (q (q (w 0x141c397415b82b6 0x7540d68b96840b 0x1c620d6c0b503e2 0x8fc49641d5862a) (w 0xab464442c99272 0x11b408d42cd861a 0x25d4367830d12ea 0xcfe24b85f48653)) (q (w 0xe662e88435171d 0x10c42b786e70ab9 0x24ba1cfc47308f6 0x210a1dfc93b0052) (w 0x2f9a1e6c8450052 0x174410743e18bba 0x24cc014892487ef 0x103e095882c8813))) (q (q (w 0x2442214c695125d 0x13442bf41c38386 0x10f62ac86828873 0x14a220c31b06c5) (w 0x176448944558c9e 0x115e24a89311242 0xc9222cc649010d 0x5a2236c21913ce)) (q (w 0x66c0d841698a82 0x11de34a80868337 0x320e1c1c31241 0xe640a18147031e) (w 0x2426a851f0b5e 0x15240064143800e 0x2a24192418f8aae 0x12262a08219073a)))) (q (q (q (w 0x120c246c69508b1 0x2b4c4e1843e8907 0x9b445f835704b2 0x120c246843f8b9e) (w 0x12962ec891e8933 0x52442844b9928e 0x247c19281430e3e 0xd641a085d90722)) (q (w 0x864326826d125e 0x12920a1c64f00a6 0x251c49781431386 0x1264324826d010e) (w 0x1234241864f00a6 0xf9a0a1c64d0c96 0x21bc1c881498ea2 0x68410c893b105e))) (q (q (w 0x21c4a38893143e 0x192c324843f04da 0x50e32780530286 0x127a0d0c4b9117d) (w 0x50e24685970286 0x115e029804508ad 0x9b4160848d0341 0x50c569850d0386)) (q (w 0x193c02989c30c9a 0x1a540d042c18c96 0x192c13681a08933 0x21c34a864f00a6) (w 0x193432581c308ae 0x68616083570c9e 0x202c29b81d90bfd 0x15c3e084e102b2)))))) (q (q (q (q (q (w 0x1c7c23386d513f6 0xe44388832507fa 0x10fc4a3892f0432 0x147c043826d091a) (w 0x192c0d084d50c92 0x173c32780530c9a 0x26d424c84288343 0x14341748649010e)) (q (w 0x19340a1864b0342 0xd5c2e7864f00a6 0x133404341a18582 0x50c19181a10c92) (w 0x50e241864f0c9a 0x25d20d0c2190175 0x259438f83e50daa 0xe443d8882f091e))) (q (q (w 0x175c037823f0286 0xb06327893b00a6 0x84c29e853905a5 0x204c3f087810d9e) (w 0x1bc11f832d01be 0x2e5440542d38222 0x147c0aa81d900c6 0xb4c48f811b0652)) (q (w 0x8fc4ac882f0222 0x193c029893b00de 0x46e0a182c1117e 0x2fa20aaca3d0285) (w 0x35c43781f50a4a 0x8fc0aa871712d2 0x193c029893b00de 0x251a08dc11b0286)))) (q (q (q (w 0x247c2ec81558c96 0xb0445f811b05a7 0x214208dc64f00a6 0x14dc2a085ff03fa) (w 0x27ec3d484e71016 0x2594658871f0da2 0x20bc324801f0722 0xf3c286894711e2)) (q (w 0x50c16988bf0c96 0x23da00fc91f0236 0x7c22a41438ab2 0x1a5439d811b0cda) (w 0xce200fc45904da 0xcb406f833503aa 0x148c28083748237 0x22bc20088b083ab))) (q (q (w 0x63c1f683fa84db 0xb4e0888b9a8583 0x10e20adc15b1261 0x192c0ad432983fa) (w 0xb24288891c82b7 0x1474284891286eb 0x2444288892087db 0x147448e43ed87da)) (q (w 0xf7c459437586ea 0x10e636081528853 0xe4434683b3091d 0x193c0298649010e) (w 0x123c1f28438887f 0x1bc11f81110722 0x13fc1fe8c228873 0xcfc31981c709ca))))) (q (q (q (q (w 0xecc1f782ed17ce 0x1a3434481d90a6e 0xd5c00f84bd0aea 0x193c02983910ce6) (w 0xcfe28f84d50c96 0xcfc489850d1269 0x1c7c4f389fb0e66 0x10fc339839112ca)) (q (w 0x259219fc64f00a6 0x13fc1d980ff1436 0xe4449083ed0d1a 0x10fc3248087067e) (w 0x193c029864d061a 0x2241848cc4867f 0x183410086330012 0x1a3416081c70282))) (q (q (w 0x2fac21b84ff1812 0x1c0cf414189f6 0x308c0638281083e 0x50426a86890aea) (w 0x506325864908fa 0xcfc46e870910f6 0x193c32687b1003e 0x50440f41c786ae)) (q (w 0xd5c0e389950042 0x19343d8801f0cba 0x279c3b241418c9e 0x2d0442f83e70da2) (w 0xdc1c8843f11ba 0x24644888913122a 0xdc43258375132a 0x5043d281990c92)))) (q (q (q (w 0x193c029864d0cba 0x5063298086806f 0x71e27d818312b5 0x23b201bc5e5006d) (w 0x17d45f342c19852 0x1d0c4c482df0532 0x11da16fc4d51722 0x2444286891300de)) (q (w 0xcfe01b891f0a32 0x10e402943718332 0xdc41ab835d11ba 0x131415c435d9222) (w 0x192427d895b08e6 0x7c1ae89130bca 0x157219fc585067e 0x11cc2ba857d03f6))) (q (q (w 0xf3c40f435d88f6 0x192c48a433f867e 0xde219fc33f06e3 0x50619f8141006e) (w 0xdc24683ff105d 0x1dfc029433f8282 0xdd60a0833f0872 0x50428f85e912ed)) (q (w 0x302414082de86f3 0x7c0cc86490c96 0x24ea0ccc51f0bd2 0x24bc0cc828186ea) (w 0x2cc20ccc0370282 0x29cc2a285510572 0x147c2f484d51132 0xde40cc840d0822))))))))) (q (q (q (q (q (q (q (q (w 0x1a420ccc0370282 0xc34437814f12d6 0x13fc02980ff026a 0x15c28f82810c9e) (w 0x22440581ed0106 0xdc0a0833f0332 0xdc16080370e76 0x192423b81410a3e)) (q (w 0x4d60f48b74806f 0x5060378a71047d 0x28340ea84c50239 0x66629185c903f6) (w 0x109c0cc806d10a9 0x1b6186801f116e 0xc8c13680ff064d 0x1b4454864b116a))) (q (q (w 0x7c45b844709ba 0xc8a036c4550636 0xc3455e88a901fe 0x20dc02985410b42) (w 0x7c45b806d0c9e 0x1b6037808709ba 0x2af40ccc10b0661 0x22dc03780870a82)) (q (w 0x7f42ff4281803e 0x1dec29b86d705ba 0x20dc0cc84f5157a 0x22dc21384470502) (w 0xf9c1984281803e 0x66427a877b0dae 0x205400f88b7084e 0xae62ab83288333)))) (q (q (q (w 0x2ea211bc2bf046d 0x14340e342c18602 0xa5c11242dd803e 0x92413684030e3e) (w 0xe6c522832701b2 0x1254214823f0716 0x111c45c88ab1162 0x22cc2138111061a)) (q (w 0x1314351857881b3 0xa445842258afa 0x19142c383208603 0x1f1c4d887d10d66) (w 0x34c5d4808c8643 0x32c02482f4811b 0x126027809f1516 0x147c28b83011175))) (q (q (w 0x32e2e888f2809f 0x22ca17ac65b00a5 0x22bc0e388b100da 0x148c00f88050c9a) (w 0x45c0ea811c8603 0x1b4459812f1586 0x58411288b1115e 0x5845f485230602)) (q (w 0x1b6a08bc5230602 0x22cc42a810b03c6 0x22c41b182e91682 0x19342f184d50c9e) (w 0xd8a097c8151386 0xb7432788b30502 0x22fc09788af102a 0x22c20eac6951162))))) (q (q (q (q (w 0x270c0e342258c9a 0x22f434a81d5117e 0x143411284dd0c92 0x36445441d5803e) (w 0x22c432780530502 0x4bc457801f116e 0x11445e8695117e 0x4be32688151166)) (q (w 0x2152112c1fb0551 0x1b44578c7513be 0x22a41c8864d1162 0x4bc18083591346) (w 0x22f434a88bf0cba 0xf9a036c8b3008a 0x109c5f7877b0dae 0x27c5b0811c825f))) (q (q (w 0x12b43d980c117a2 0x7f409788551732 0x29c43f8883709b6 0x1dd436b89b108d2) (w 0x4445f780530ef6 0x22dc213887301b2 0x36645988b1003e 0x205406c81991151)) (q (w 0x13c28c8523115e 0x22f434a88bf00da 0x13fa027c8b3008a 0x75434a88bf022e) (w 0x13e5d9804f0a1a 0x474036c4cf1411 0x22f445f803116b2 0x13c45d86990d2e)))) (q (q (q (w 0x45e0278bbc81b3 0x194445a826d1625 0x21e432f87c71162 0x45c45f86890c32) (w 0x22ec06c85070a16 0x22f402288b3009e 0x13e02788bb0d32 0x256a06cc0ef00a5)) (q (w 0x46444640ef88f6 0x4761d28052822f 0x14a0ccc22900a5 0x8d402941d586be) (w 0x8d61a980528453 0x14a07bc0f700a5 0x3e4029426d8656 0x3ae075805281f3))) (q (q (w 0x14a073c0e700a5 0x196402940f381e6 0xc061ad80528503 0x14a117c22f00a5) (w 0xd440294327869e 0xcae18d83668653 0x8ea198c31b06c9 0xc6c1d6423b8636)) (q (w 0xd3e4c68052867f 0x14a1a8c3a100a5 0x2844029435395be 0xd7e58e805286b7) (w 0xeaa1b1c44b00a5 0x2f1402943658636 0x3f618d80fc86cf 0x14a1bac9f900a5)))))) (q (q (q (q (q (w 0x8240294379997a 0xe6e25680528413 0x14a1d0c5cd00a5 0x1aec02942f785ee) (w 0x7e60fc8052874b 0x6ca1d5c87500a5 0x276402941b38636 0xc6e18d8322875b)) (q (w 0x14a095c12b00a5 0x103c02942a18542 0x14e42080528647 0xb9a1f6c50f01dd) (w 0x3f45e741cf839e 0xb9e0768b1e81fb 0x180c31f848b0b29 0x4c006821c87ff))) (q (q (w 0x10362858b76843b 0x103e374817b0d39 0x276a0cbc533032d 0x2d6c48d4411873a) (w 0x10fe2a483768853 0xebe01083af0f69 0x5a225c6530f19 0x29cc2a785450b5a)) (q (w 0xb5616a889c88af 0x3422cc3fb05f9 0x115c2d680130fc6 0x115e53985450a9e) (w 0x1e0a23bc50b09fd 0x2f42241c5470aaa 0xc04136448b83e6 0x1a64496449581e6)))) (q (q (q (w 0x1bc11f4499808a 0x127e25f835c847f 0x6e21e6c3cd1099 0x27ac0a9419b8336) (w 0x23626d808c894b 0x12b656187410afd 0x24e41c881d506a5 0x941c081b90ab2)) (q (w 0x24e2011c1fb0046 0x100424444b98c92 0x244c32689210913 0x192449c89c308aa) (w 0x148c0bb81fb108a 0x24e225ec3cf1166 0xe3c1c88845087a 0xab42fc85670702))) (q (q (w 0x754470843d88e2 0x7c49984bd06b2 0x24c225ec3cf1166 0x244a25ec4bd0c96) (w 0x1e6c1ac87211386 0x337c166871d11c2 0x2114490864b1262 0x12f407680f500a6)) (q (w 0x7c49983cf1166 0x2ba449d40ed800e 0x7943e183b3078a 0x24e44318c710722) (w 0x222c324820708aa 0x1ffc01280070a46 0x1704325800900e2 0x1fc45980811226))))) (q (q (q (q (w 0x9600f893301da 0x279c22a8c711395 0x15c17d82730df6 0x192c00480710ffe) (w 0x91404089130b82 0x1fc459802511c2 0x2600f893301da 0x28ac011838f1089)) (q (w 0x7544708c71055a 0x22cc498800906b2 0x24cc076807f0c96 0x193418d4009803e) (w 0x22cc21e88e1056e 0x24c4004801f1266 0x24dc22a8937079e 0x2a4004c9370c96))) (q (q (w 0x9606c81768047 0x1c62be80c90c79 0x20627882d311c1 0x3b604d80f90371) (w 0x1f44359867d13fd 0xb4e286895a855b 0xb4a18dc695047d 0x25fa169c01f08f6)) (q (w 0x13ea01dca330076 0x94434443cf8f06 0x15ac11f42518ab2 0x18c43bc8b30887b) (w 0x24da23dc50b0062 0x27ec3c344bd8152 0x2441144bf8f3a 0x99e2dc82668013)))) (q (q (q (w 0x40e081810d0d39 0x13a02fc05f0d4d 0x144c27d410d851a 0x13365bd8b2a8997) (w 0x1dc2268c367100d 0x135e0a0806714aa 0x291a03ac075009d 0x145410d44f3848a)) (q (w 0x20ec44b88468437 0x1406302863a89ef 0x1d6a144c289009d 0x16ca284c1310652) (w 0x74e0eb81d30162 0x14660f18b4110c5 0xd4228ec647109d 0xc9c2c9834704aa))) (q (q (w 0x209c1ad88668a4b 0x14d622a886a8a67 0x1a642a7c4551055 0x3740cd428f851e) (w 0x37614e811d013e 0x21140cdc13115c5 0xca4421884b006a 0xd40cd88628ab3)) (q (w 0x15640ef886910c2 0xa3417a83a50b6a 0x76414c83030332 0xf2a01ac0850652) (w 0x21944de88610a82 0xa041b382f50646 0x14cc431885d05a2 0x14241d681d903be))))))) (q (q (q (q (q (q (w 0xd43ad812301fe 0xa3c010832906b6 0x7e422a83cc8337 0xc245108c6083f3) (w 0x7e2146c08508f2 0x48c0cd828d05ea 0x1b7c284875b068e 0xca41ad8021006a)) (q (w 0xf3201ac28f075a 0xe2409883430a4a 0x1fc24a816f08aa 0x764079822f05ea) (w 0x79442e419b8652 0xbd41e641f98f7a 0x143c1bc82f708aa 0x7e409180e702e2))) (q (q (w 0xca41ad81d90336 0x77c3f6419b875a 0x8401a819b03d6 0x21aa01ac28f06b6) (w 0x66e43188610052 0x14461a851b0a46 0xdd4104826100aa 0x21aa0fcc32906b6)) (q (w 0x148c2dd88610002 0xa041b388650a36 0x4b4091886310ba 0x14cc3f681f90262) (w 0xd6c0ec81eb03be 0xd4027828f0652 0xa3614a89bc8003 0x21ac02b82fb1645)))) (q (q (q (w 0xd9c22a81770fda 0x16ec1a3823d051a 0xa0411488650dbe 0x4b4091886310ba) (w 0x7e406c80ff0262 0xd6c01085331062 0x241a0fcc04f0652 0x3c4110428d89a2)) (q (w 0x48c09680190fca 0xd9c17a87fc81e3 0x1e42110c32901e2 0x88401487ff06ce) (w 0x4c41948455051a 0x8a110c123025a 0x2f6214ac28f0262 0x8a450189230dbe))) (q (q (w 0x269c07887c50502 0xca420480290242 0x4c4291851b079a 0x105c10882e68647) (w 0x264c4a180a30e02 0x201c495894b0502 0xf3414a8323120e 0x5740b185230a42)) (q (w 0xd6c01082210a36 0x40fc81e5009e 0x4c407f81d9006a 0x28e1478123025a) (w 0x3dc61a85230799 0x154028816f01b2 0xdd41048261008e 0xca401a80010146))))) (q (q (q (q (w 0x132000c1d9051e 0xf640eb8379016a 0xcb409a883119a2 0x7a40f1868503b2) (w 0xb9434740358002 0x1412026c26107ae 0xa443181ef096a 0x154c10e8861098e)) (q (w 0x21ac1bb85490aae 0xd2c1a682350dbe 0x214c0c681d9009a 0x40f1803505c6) (w 0x131c0598a8e809b 0x27c2a485570026 0xb8c42986df06ee 0xb8c0c6804d0d1a))) (q (q (w 0xd400081e303b2 0x8a4075885c809b 0xd2c3ad82f704ae 0xc9c1bc89af04d6) (w 0x40f18035009a 0xa417a8860806b 0x136431845510d6 0x1b7c1bb8c19031d)) (q (w 0x4fc42e80f901ba 0x634429804d026e 0x40f180351682 0x2d04418403583b2) (w 0x40f181e9006a 0x29426784188003 0x659f8000806b 0x39c00c81df10b9)))) (q (q (q (w 0xa4431404d81e6 0x77c0cd40a390c2 0x146c291850f079a 0x7ac03d87ec814b) (w 0x1faa059c83110ba 0x77c0f2801900f6 0x2f3c0bb81230166 0xd2a059c1d902e2)) (q (w 0x3dc02680fb00a2 0xca40ec80a50166 0x201c01487fc809b 0x11c1a540518ffe) (w 0xca40268129008f 0x8e0148022814b 0x2ce4af86290ddd 0x12644e640238046))) (q (q (w 0x184c07b80231242 0x7645e080a502de 0x13409483290002 0x241c01480528047) (w 0x3cc07383630a1e 0xca40b781750c26 0xa43ed40a58252 0xebc23f845500a6)) (q (w 0x5ac1b1847508f2 0x8419680f301ce 0x1a5c1df40538296 0x146c059850f0a36) (w 0x14c10385230a1e 0x7640268023014a 0xe92011c3290002 0x6d41ba834b16e2)))))) (q (q (q (q (q (w 0xa0402780570652 0x13c57d87d10e06 0x81c290814b0042 0xca409483ab01b2) (w 0x1c4c3c4404d85a2 0x13443e8ca50052 0x143c28d83ab03b2 0x3645268329040e)) (q (w 0xc3a026c0230252 0x13402389070452 0x4a41b983ab149a 0x3640a580210652) (w 0x1a4c1df40478046 0x5c4287851b0ed6 0xca400081d906e6 0x8c168812b01b2))) (q (q (w 0x21ac0f2828c809b 0xa4078405383b2 0x79405140a5856e 0x29403d82f500a2) (w 0x48c0b1845500a6 0xca40268131025a 0x8c0ce814b0042 0x44804047808e)) (q (w 0x148c3b5804d85a2 0x364095804702ee 0x40ec802305a2 0x44c140238652) (w 0x14e34b886e808f 0x26c1a981c90361 0x2d404d860a80f7 0x9f44e1808c8137)))) (q (q (q (w 0x4e412a82db0136 0x2361ea8347016a 0x9f203dc0f900f5 0x9ec1a8807b08aa) (w 0x78c29a407b811a 0x13403d854f009a 0x20aa03dc02303b2 0x153a046c86b03c6)) (q (w 0x201a04dc04d0046 0x28e04d81ed08aa 0x28a03dc04d00f6 0x7bc01340a3809a) (w 0x29626d889d0162 0xfc11483a1120d 0x21ac44e80a50692 0x28c04d81e308aa))) (q (q (w 0x1360ec804d00f6 0x1ee42681e91055 0x28e00081e91969 0x8c0008983009a) (w 0x29422a807a814b 0x1ea026c023009a 0x8c02682350146 0x13411a807b008e)) (q (w 0x47407640478046 0xeec12581d3004e 0x73412581b6804f 0x27c18381ef16c2) (w 0x136c1ea803f06a2 0x3b413e80268147 0x6b41a840278146 0x61c16040a589b6))))) (q (q (q (q (w 0x92c1dd80b704fa 0x28c052802709b6 0x40ec8901100e 0x7b4023804d046a) (w 0x416a82d10136 0x14a013c04d046a 0x9c046809b03c6 0x4011804d046a)) (q (w 0x1de40ec86f08003 0x1072011c649120e 0x1e3a013c64b0c9a 0x14dc5fa40478d2a) (w 0x11dc2ba81d901fe 0x135428583fd17d6 0xfe422b87890042 0x14e32583e8809b))) (q (q (w 0x192c483839307f1 0x1944029878c8137 0x128c48340538136 0x14c20e83f9004e) (w 0x193444e4027809a 0x1e44022878d0d32 0x1192026c3f9004e 0x11142bf830b0192)) (q (w 0x124424980370c7e 0x135428f85e308e6 0x14c20e841f088e 0x1e24014889d003e) (w 0xa6c0138791009a 0x79a013c3f9053e 0xde2da85a9041e 0x2272026c2bb0ea9)))) (q (q (q (w 0x26e02680538c92 0x50c00c8cdf05a1 0x136432887630a16 0x1acc01087c10f7a) (w 0x16ec32f87d10dae 0xfdc3248795120e 0x1e2411f87910136 0x19443b1804f0ca6)) (q (w 0x8c240409b8f1a 0xc422e80570862 0xdc28584d512ee 0x19442f38649120e) (w 0x26c02684ed004e 0x1e3402980210f1a 0x13a010c78d03c2 0x11643a240238bce))) (q (q (w 0x11e423a847f0dea 0x136225878d0042 0x14e2e186510ec5 0x7640f486bf0031) (w 0x188428787b5189e 0x1414344873f01fe 0x11d423f86f507f6 0x14c225802108f2)) (q (w 0x1363aa878d009a 0x11fc02686490fb5 0x8423c84750f1a 0x12e02581ce809b) (w 0xa82010c0150041 0x6f411f40538652 0x28e208823e8137 0x1d6a038c4db00e1)))))))) (q (q (q (q (q (q (w 0x13a052c32d143a 0x2ce33280b186c2 0x13a05ac5e5009d 0xc1402740c98606) (w 0x376115804e81b3 0x13a076c199009d 0x174c02740f18bbe 0x3ee1ab804e81ef)) (q (w 0x13a08ec309009d 0x214027412985fe 0x226044804e810b 0x13a045c08b009d) (w 0x1e4027407f80fe 0x4d6117804e80f3 0x13a09bc355009d 0x9fc0274143864e))) (q (q (w 0x5de12a804e82bb 0x13a0c3c259009d 0x8cc027418d845a 0x20e041804e831f) (w 0x13a0ccc277009d 0xc04027419b84ae 0x6c6141804e835b 0x13a0dac28b009d)) (q (w 0x99412f404f850e 0x6f61328260836f 0xcc20e4c2650881 0x1a6402641cd84ca) (w 0xa420e9c907039f 0x192c48341d78a16 0x8c0eb41e1839e 0x75e01383fb0f0a)))) (q (q (q (w 0x160457a8a0518b1 0x6de17081b683cf 0x2c605880b51801 0x241a0f7c1cf120e) (w 0x32620fcc1cf0a46 0x25a45018669076a 0x159c23887170bfa 0x1e4c32583910ec6)) (q (w 0x1e54026835903aa 0x7bc0e78907003e 0x7e40e789070cca 0x73c22a890683ab) (w 0x1e2420080ba83f3 0x178c3c285b50c9a 0x1d8c0f781f90432 0x73c48381d50bb6))) (q (q (w 0x178c17480468177 0x241a023c785009a 0x279c3e380470cbe 0x176416687931572) (w 0x11e02685bb0432 0x11c0eac1e10ec5 0x17641498784808f 0x7540238795004e)) (q (w 0x170c01b81d6808f 0x197c01bc76309da 0x21fa0eac04703c2 0x75a0f7c2ad0b16) (w 0x6420087850706 0x1e640f780030b1a 0xdc0ea87c70642 0x7843b18047009a))))) (q (q (q (q (w 0x7643fd8018806f 0x3fc39f84a50c8e 0x28f438f8c470daa 0x3ec3c98391061a) (w 0x1ed4026850d0cca 0x241c02380b50176 0x19344834019806e 0x6600c836e806f)) (q (w 0x1a6401b404783a6 0xdac3c24037809a 0x21740f684270f7a 0x1e5461b86c507be) (w 0xe440238791003e 0x13602680bb0f6a 0x109c3b384ef0561 0x1e1c2c084011962))) (q (q (w 0x270c3b187850b72 0x1343c980fb0c96 0x1e241f8801f0f2a 0x1ed40238791006e) (w 0xa43c8404d8176 0xa601b8789008e 0x147c2338c2300e1 0x178c1d887bd09aa)) (q (w 0x176410c85bb0f0a 0x1343ca864b0ec6 0x1e240148907003e 0x1ed40138047006e) (w 0x241c22a80278176 0x7f45784029839e 0x22544ae4037823a 0x3dc0274047810e)))) (q (q (q (w 0x634027404d830e 0x22c144407181b2 0x135420641cf826e 0x1bc42248b1283a7) (w 0x75632f87c703b2 0xc4402d852f0499 0x7a41d486f10c8a 0x1acc36b89090a3a)) (q (w 0x197c3e28a030fa2 0x14dc1bb41d7833a 0x1f1c4d884e103c3 0x1bc403288090cbe) (w 0x324024850483df 0x78c436813d0b56 0x75c42781ef03b2 0x137416488a111d6))) (q (q (w 0x1ea440484470b2e 0x12632f87d10dae 0xa92064cac11099 0x11920ebc0d90252) (w 0xd2a0f7c08b0046 0x2afa0aec13702ba 0x1f6a0fcc5410802 0x18fc4ae860715ee)) (q (w 0x1434487420f8d2a 0x35402180d0843b 0x5d409680288087 0x2a3440f40d1992e) (w 0x302c072802881ab 0x2b44098817502e2 0x1c5c4b4846e81cb 0x2ce05a80b282eb)))))) (q (q (q (q (q (w 0x342110c4fd04c5 0x4d413640d19942 0x1af4144422b81e6 0x77c04d422d821a) (w 0x91c5ef82f08137 0xa22117c4270b82 0x3dc0da4233831e 0xe2c62e41b5830e)) (q (w 0x91e0cd834a846b 0x311418889570fed 0x13842fe85390cee 0x280c3cd89fb0a52) (w 0x101c38b871d0e3e 0x8644fb8325080a 0x93611f85810b76 0x43c2168a6d198d))) (q (q (w 0x956257832e821f 0x8600580110041 0xaca12bc0dd009d 0x16041338591089a) (w 0x1c3c09882a284b3 0x76e01181da84bf 0x1f44395824512f5 0xa2130c7c51406)) (q (w 0x360068013002e 0x2c4a009c5550a8e 0x2c84062401794a6 0x10844c8882509c6) (w 0x25fc01d80ff0a0a 0x26c45018017061a 0x1f1c3e2872b0d66 0x24f201dc65f0fa2)))) (q (q (q (w 0x114054803b06f6 0xcc492403b8416 0x25041dc849a8067 0x2bdc43f83fd0802) (w 0x9443418193058a 0x2d041e8800f0c12 0x1a341d9803b0f5a 0xb44328820b0c1e)) (q (w 0x844ad850f0d12 0x4c6048b3f0ce6 0xee02280a916b2 0x313c4bf81e30aed) (w 0x2644210850501fe 0x1f443e2872b1406 0x245448b881f0cbe 0x1a24307868d0766))) (q (q (w 0x98400b40c58416 0x212200bc1210f8e 0xc7449e88270462 0xee200bc20b002e) (w 0x64c16385d915ee 0x3c30482510d06 0x5c3d68b4107a2 0xcc062803b0bd6)) (q (w 0x1944168895b0a1e 0x2cfc30780131812 0x1a343448b590766 0x2a433980210cba) (w 0x251a00bc697008a 0x1a5c48f88f506f6 0x10ec28784fa8077 0x18d40948626818b))))) (q (q (q (w 0xea090c02303b6 0x114054892f1812 0x4a600b86970ca2 0x3fc2658c4f105d) (w 0x4a40098483130e 0x76433980210322 0x24bc328803b08f6 0x5c02280a90d2e)) (q (w 0x10d40368b908253 0x142c26a81290ba2 0x5c49786510076 0x5e02280a90d2e) (w 0x75a01dc8890f59 0x4a631a863b0bd6 0xaba00bc653002d 0x143c1f68575121e))) (w 0x323 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,12281348129),(1,563009332753899549),(2,139104865665144),(4,117655797940248),(6,14631420108),(7,8486470661089399333011),(9,16980353230),(11,2072697),(12,9187446902900583858229),(15,2040039),(16,1335420),(17,15638011944),(18,65288783381671362859958324),(19,80273342496821),(20,9798992004),(21,584371778990724007074964283556),(22,574473094970082794893888102536),(24,16980336856),(25,126458065264724),(26,990904631118110877),(27,707144865486536744),(28,127556839145581),(29,9408979009256493080738),(30,990879339733262483),(31,860288145685758111),(32,124824173590529663033212935),(33,7674638256168252833927),(34,2072663),(35,76166901896666414147960857),(36,2810062695175534363198351147548215932723986457),(37,113262516691087),(38,8523220017553651859496),(39,8560081975006121230376),(40,1117010369560313872),(41,7342628389138921070644),(44,139102448975956),(46,17614360255194815450199046304487841801),(47,18135842833758628912242693),(53,1117011465112322064),(54,16980312269),(55,16979255381),(56,8560320669634796781608),(58,84121834545192),(59,9150490368207477612664),(60,110510113611816),(61,1116978479696379937),(63,84121834528808),(64,963870386418819095),(65,110510113595432),(66,84122371432488),(67,16913473660),(68,110510650499112),(69,110511187370024),(70,1116979579208007713),(72,250091696365714678103039680517),(73,1052281676603528315020660416529),(74,47189744013587044282383003897085272081),(75,1207024624592855044),(76,118761551667360),(77,31133049971391630768594973),(81,26297272802364132197392413),(82,1148519072331563158),(83,3800421132487614603289),(84,14362288214),(85,515042602433362833698198765704),(88,16711360552),(89,136903694426152),(90,16712015912),(93,84122438516868),(95,262470492295739760873408970758),(96,120410483187869),(97,4612068841440090988566),(98,127008023109785),(99,574473095154568256077478568134),(100,5760818392849094546946794960715807),(101,140203236335792),(104,65289853400928323191906440),(106,7379409281793667956759),(107,1396163716932083743),(108,11879686184),(109,140204376522854),(110,95118829854760),(111,1491011),(114,534855083523314630902953484438),(115,84122639949876),(117,86321663205428),(118,95118829191208),(119,1035948325315731656),(120,15638241320),(121,84122639835188),(123,15638257704),(124,86321663090740),(125,136901614297128),(126,534854176828846334940351094837),(128,14647012049144898576388),(129,14351864157159685283844),(130,30528586948984429892411423),(134,8560118009300698333224),(135,463918593126637575),(138,31133049917342388060495894),(139,31133049917338539434254367),(141,767554863178799545422083964932),(142,11879456808),(143,8458012418422933938069032061526022),(144,628944875066769578662406201384),(148,5030626912499423992621875676528802),(149,138548733771828),(151,3800421132487614521369),(154,90718635196456),(155,101717107744808),(160,186922815889437),(161,101717106917416),(162,89464237222577361335427080),(163,14698143901),(164,3210003713942578520089),(166,812120100536059364813488463895),(168,3394583733124747935752),(170,139654687866980),(171,31133049917325893372657672),(173,9187442435581618495529),(174,8597006981203166830632),(180,4612068861781056102408),(186,1391642524984270873),(187,100617059360808),(191,139104864895076),(192,14765645984),(193,17114456263),(195,127005875298344),(197,986374640124461203),(198,125905692565544),(199,125905155432488),(200,76170813128905673344753788),(202,267426484283608800525944266793),(203,995397782834741403),(204,91820295004200),(205,100616522227752),(207,1148544363179597958),(208,3837377677627759173673),(211,31433842382079911780335633),(212,548888),(214,101715093651496),(216,6789194543930004275240),(217,623988277066311086771828523061),(218,8523224525002375233576),(219,860287595594170409),(222,1035923583015108649),(223,140203236565158),(225,75264044950195159594098772),(226,118211392749703),(227,1148544363313946824),(228,833265996822650921),(229,118761215746193),(230,1116994424627699753),(231,70125113953016125653721128),(233,1044962121573015688),(234,48663728819975757383655449),(235,102266460979240),(237,1062962225491607592),(240,10537279581),(243,257522661737848336671320621092),(247,7969930299079226761256),(252,309517654655852341340592898077),(257,14496768145),(258,120410953392288),(259,7969822202789947973780),(260,824250001542791220),(262,108312969494662),(263,614088384857859637795869417592),(269,136903627317395),(270,136903963369679),(271,107598382910851810972770309),(272,8486475169635620995239),(273,10773132750418941878276),(274,13490167961),(275,3726625148991978020872),(276,828757449729155124),(277,6936804518167793008680),(278,574473698252265853157117050920),(279,31133455808768450828165127),(281,70126146975187851136770088),(282,169333179768885),(283,8560320682279919001733),(284,7416370328338242347144),(285,1026915284114505781),(287,8322211925),(289,3800421132486674948118),(291,828762946817548328),(293,1117014217448464504),(294,2150190464163756914855506216394793),(295,1148518521434791959),(297,1076477972511776935),(298,129756265242800),(299,70124191570776442023223336),(300,32705069114395361789558216706421112410616195743810),(301,881516071277998935079553409065),(302,74960116002972966039298070),(303,8486470661088258236550),(305,1035927981531652230),(307,13134568225872584286281),(308,108208269550728013725581382),(310,846777896022474804),(311,14429659283),(312,6653125571957956327228293180325929),(316,31133049971391631775309849),(320,1876020),(322,267426484357436302620157837320),(324,8560118003803140194344),(331,1751958533056086060),(338,102266259734690),(340,13490192537),(341,138554371768461),(346,76473708216164544665788457),(348,118761014403217),(356,138552828133500),(357,2287643992259769401373),(358,463926290647785513),(360,2072628),(361,136903896260808),(363,9187473954736662880340),(364,136904633532516),(366,140204444410056),(367,5152356031233508186203026036981961),(372,1148554809748152503),(373,131402243891334),(375,3394592769464081088534),(376,1540278906215718919),(377,229254953082885),(378,1744948),(382,14430052550),(395,9408668240540165521570),(396,534852968530387177593910796437),(397,8523538517),(404,101717107744820),(405,1116994424628510773),(409,125359158239381),(411,3467936037169292050687899400701112638022869017),(413,3800484190580992712726),(415,138551149953077),(423,8322482228),(424,851275997957562420),(430,9298131907231318925465),(431,968361341596360756),(434,138551150108725),(436,1116994424628510761),(438,1391629878721429512),(440,136902620250184),(443,14765236369),(445,544992736295166025),(446,170982246203442),(450,841869352086347102472591081557),(454,414377897109954568),(460,8523368657784785150085),(461,77075441242078467832651828),(463,1135025317490532508),(466,55617007907890002828402740),(467,9408978992213727133853),(468,169328347856925),(472,468396903651024913),(476,125358957011044),(477,932349587141869713),(481,74961518347386320195920024),(483,14497194144),(484,4501446954581060010003),(486,1117010369560412188),(487,8043753311868068372642),(489,9408681738693791424662),(493,1148514122985627798),(494,1148554808607039641),(496,129757741654192),(497,31133566489232894025179177),(499,153937466613785),(501,10920940906132227260433),(502,1035948325248499865),(506,262474421489161483201370275844),(511,1044961021390094500),(517,88520953937948),(519,88556251396616849887117316),(525,66498890031626076663390340),(526,1026937276696404100),(527,1026937276964839556),(529,136899399024664),(532,84633957858870501090525209),(535,1000348642941862232041174974470),(537,8560262138234817093768),(540,391859900516835353),(542,391859900516638745),(543,14698127505),(545,14295867593),(546,1035945575865442438),(551,2695489),(554,2039860),(555,14430150857),(560,5756068766866458976280),(561,954875284611965063),(564,1261048029516054545),(565,9150301217023463555192),(566,1878056573977665577),(567,1396146124611641369),(571,14430052502),(574,1148556459015700687),(577,9335047915025672495266),(578,8560262142083443753095),(579,1950163646038802464),(580,37782658488106155097006109),(581,13758619805),(582,2039935),(583,3210012724991399206937),(591,9298131907231251767449),(592,9408979001009820156061),(594,2213848007115335213078),(595,900820539244347422),(596,347129889971836512383149130437777035559032),(597,631419546219547743431612039302),(598,9335169512765836755064),(600,118760745984145),(603,14647043593583743614985),(604,136903559970902),(606,16644751446),(607,196269604249673),(608,959381083329396893),(609,8781582534722819711121),(614,93997819861729392307134505),(619,2109586026038976487899302790930449),(628,1040449724912705683),(629,127008962699471),(631,68623504908040331697814292930874253321),(632,819741999438700567),(633,2109625638609076444636702149255176),(635,564555669794773925729354981404),(636,1121512867729973332),(640,1071982619355644077),(641,118210990121095),(652,9408803348523214184473),(660,13134568225872583925796),(661,18858287172),(662,3800421135786149412889),(664,169328482099229),(673,1148554256703225886),(677,120410818732189),(685,139101979771037),(687,136904834859108),(691,11363649245956488470569),(705,127007083143303),(720,562996686222671901),(723,71334740861516989099909265),(726,14430101705),(740,120411020042393),(748,454910296507981865),(757,9150634525732254580777),(758,3800421132486003859478),(759,614073270037951501975567982621),(760,6161676446911785771081),(761,169328347815977),(763,1860055372157902903),(768,1139538264443093156),(785,9150485859658302169097),(786,9298230997419579539653),(787,1144045712428351662),(788,1139547059529613432),(793,105015575683230),(796,125907571515525),(800,136903425753172),(801,16979525732),(803,153933574250518),(819,7563957791726800871560),(821,562996686356914205),(822,15503909065),(824,136902687842461),(832,13134545706772720951337),(846,1751936540138848260),(850,841829452995819733505047314436),(851,2213847999418753818632),(852,1823994134176776196),(854,229254349103172),(855,27985150037),(856,3514653),(857,3547445),(858,126941269622481847775969294),(859,10330361345906179227665),(860,31133566511758590756855849),(866,3210003715043231006745),(867,62871780364728738858016904),(868,3726481016211514793992),(869,14352044320389790793794),(874,3514649),(875,3547417),(876,139102717730973),(877,7969930235296411230230),(878,3481959),(879,1148522920622260386),(880,16979525716),(881,3547421),(883,14430150854),(885,3252517),(886,2535563671855448907461402672087084),(887,138555109138552),(889,140203236565190),(894,3449129),(895,3481897),(897,3547433),(898,140203236565127),(899,1783483730447679532),(900,1121515616441270326),(902,14765252753),(903,118210990366873),(906,11474338740137988890665),(909,2287666510257906286624),(912,107598198429891477224464425),(913,11474343214599618478088),(918,1117012568382734456),(919,120411020501152),(925,139654687866964),(928,1139547059999326328),(931,196266852524068),(932,1148513574035144863),(933,454910296507752465),(934,3449191),(937,3481929),(940,10330568534579856269337),(942,14610298737421724516418),(943,693321382779867170222953979929),(944,5152323844186031364923433679986828),(949,139654620749944),(951,13208364209366677250121),(953,77077802695561169266270353),(958,2941269),(963,186923755413577),(971,584377824689800799288105926788),(972,3416421),(973,3481957),(976,1148536114761744543),(980,153936527040529),(982,140200014872738),(989,227057339220018),(991,3209981195945246973981),(998,1878069770868924493),(999,3800421132485869641750),(1002,31435871731111196889522201),(1003,6247244621162532862840330510188548),(1004,6247244621162532862840330510475270),(1005,1117012568181407864),(1006,3121473),(1007,16979828881),(1015,9150409303414520447096),(1020,1396163716932059167),(1026,136902688047257),(1037,9150490359409638965264),(1038,154488162394185),(1049,74960817064825511073480744),(1050,136347764326487),(1069,1878056576125411401),(1080,1117014217918627960),(1088,11437445226701668032534),(1090,1950114167680049193),(1091,3210048754887929675801),(1094,31133049917338539434254358),(1095,9298194951023394496617),(1096,9298194966416557285481),(1099,3800484175735572308009),(1103,9408961001456932675767),(1106,1044947826982125741),(1144,9371972920119111884869),(1151,14765719757),(1152,17047715961),(1153,120960775823505),(1155,1116972980930379896),(1157,972895729428471961),(1159,14765719759),(1195,2150190453584401461496005454520324),(1197,1035946675981107400),(1202,169328817659957),(1203,3383639),(1204,3383607),(1208,1135026966690889852),(1209,131401304367238),(1211,1044953874296242312),(1214,3468379716618840883208),(1219,118211393167510),(1224,13208364209916567396422),(1225,119307280253000),(1234,66527433556053),(1237,2548021),(1239,1148519072331456662),(1240,3416405),(1248,140199276593311),(1249,16711753912),(1250,118761685508243),(1257,262470492037476332793191841836),(1259,7933005284632488460420),(1263,391846156621488159),(1267,3416373),(1281,3383655),(1283,11400358071124277542924),(1286,118761215746201),(1290,120960977182867),(1296,113260906135695),(1301,1387141674270367780),(1302,1148519072331456665),(1310,169333179736117),(1311,130857454665901),(1317,1531279404817883209),(1326,423386195876372505),(1334,154487222747158),(1337,14765695177),(1339,414377897109954582),(1340,18858344533),(1341,14429659281),(1342,1396163716931960863),(1347,1044961020786090148),(1349,62870636653085369849487502),(1355,1396146124611698719),(1361,4612140928723895902261),(1363,27808430103891370167156744),(1364,139650795937950),(1366,15348159487672958091272),(1367,9150553435095270719608),(1369,140200014831767),(1374,3800443658184346378262),(1375,309517654655852345189688967228),(1377,14497210528),(1378,1540287703718486089),(1384,7969822190145161576581),(1390,14430150806),(1402,13208332683068834390054),(1407,2089023),(1412,972895730502197383),(1415,154487558414404),(1416,3394583752916427022344),(1417,27985092676),(1427,1261025489930362899),(1428,3394583745769601490969),(1430,118761685901513),(1439,2089191),(1440,17114259615),(1445,7416419864085382987912),(1448,13134568226422474448964),(1449,140203236450505),(1450,1540287703248609302),(1452,2089167),(1461,1819512527466668073),(1462,972895730502393991),(1465,31133566412661804285370376),(1471,2029313002488157380616),(1473,1148536114828992671),(1474,117111948312733),(1481,31133566489239492303028262),(1483,7674633752569565028492),(1484,17114194079),(1487,7969880750134456926341),(1489,1396172513025081391),(1491,7969822202789545279623),(1494,7221260807318735326679160785797124),(1495,62265583384414002768642182),(1500,76171108312835801694470316),(1504,14429708441),(1505,1044961021591658672),(1512,13758627997),(1515,13208620914545437368393),(1522,227054990180374),(1523,129757942980784),(1524,14497161376),(1525,14430052512),(1530,3394583752916427022358),(1535,120960775856281),(1537,136903627563161),(1540,14765711561),(1543,14765260945),(1544,14429905049),(1548,17114456254),(1553,591805464962424588981524570308),(1563,30240126787609),(1569,391851652635893782),(1572,127008090284239),(1574,238052656472117),(1575,544992731664162838),(1576,120960775872669),(1577,17114652862),(1580,107598235323386772274618404),(1587,9150292209824074612856),(1588,257522055762161382530610438152),(1596,13490184345),(1597,20737392725),(1603,118761685704851),(1612,11437445230550093045801),(1613,93695551328666361425813529),(1619,7969822202789947973768),(1624,229254953082953),(1647,1387164214124421149)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2751072 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x75429880470091 0xddc607884f03b2 0x1b5c35987a91012 0x5c416865f0fa2) (w 0x36431f40478d32 0x2512024c0f10c0a 0x1a6448e828106f6 0x223c0c88047002e)) (q (w 0x1a64019894d123a 0x223c4d24047802e 0x14dc00b86990066 0x13141ae4047808e) (w 0x18e428180288323 0x13fc0b0822c8327 0x10dc4bb820d04be 0x142c01181ef0116))) (q (q (w 0x23aa0b0c26f09aa 0x4ac4a282cd0e1e 0x9bc0c98699129a 0x2fac285849f02c2) (w 0x11da095c017008e 0x76462781d581fe 0x82e00b882d17d6 0x27044758b2910d9)) (q (w 0x16fc44880490f5a 0x844a6882d0416 0x76426a86990066 0x11c604853717d6) (w 0x8609580171202 0x5c01086990591 0x256c0c186e68043 0x240401084570a0e)))) (q (q (q (w 0x195c0104033802e 0x183c3448900808f 0x280c02389450ede 0x2a4447865f0f8a) (w 0x1a644a6891d0066 0x2d644b84033802e 0x240453984430a8a 0x8400b80330d32)) (q (w 0x5e00b8901167e 0x99a010c5071891 0x14042f540338cf2 0x11e262861f0c7a) (w 0x32054c4c50019 0x141c56182050132 0x1d403f80268257 0xafc161810c804f))) (q (q (w 0x66c09f834a8307 0x3b41d2413f8286 0x82e036800c840b 0x32118c5570019) (w 0xfb40c881fb078e 0x2dc00642518a1e 0x97e30f863a816f 0x5400580110051)) (q (w 0x6b4102839a8017 0x5630287968023 0xe9c006854d0075 0x4a01dcb590942) (w 0xd740b0401396b2 0x4c28584d50afa 0x15241e740139812 0x3024285800b0aae))))) (q (q (q (q (w 0x6b40fd802482c3 0x8b2012c5210116 0x6d202ac28900aa 0x48c1e8802703ae) (w 0x61c09b834b068e 0x81618a87ba836b 0x6da116c3c10fad 0x82a0dbc1bf0e0a)) (q (w 0x64a0dfcb590062 0x1524118419384de 0x8c630283e08417 0x10fc5e880470019) (w 0x986183816103fa 0x71a09dc13b0389 0x7162838457167e 0x2f0a05dc0f50175))) (q (q (w 0x2dc06940f581e2 0x3205bc1f10cce 0x47433380b70992 0x253c3908946816f) (w 0x7c405b40d3923e 0x1ea40ac87f500ae 0x8440788600816f 0x2c4c192894307fa)) (q (w 0x1652132c9e71962 0x364302818d0056 0x8643a386808057 0x9be325892284d7) (w 0x9de48d85d90c85 0x39628a835901c9 0xb4a0d0c5bb0341 0x23fc006427b9812)))) (q (q (q (w 0x14dc286821d04f6 0x2e5c3138634843b 0x7c426980a10c06 0x9ee28a80b283e3) (w 0x87449586530ddd 0x243c59f895a84fb 0x14dc13e827f92be 0x874495850708ae)) (q (w 0xff4589873284fb 0x6bc17d849b07de 0xae41c084ad100e 0xf142ad8607099e) (w 0x243c435808d0fb6 0x320d7c6d90062 0xa0e0f9848b0302 0x6be0d7850b04ed))) (q (q (w 0x76c4a1874b1235 0xe8c40381d701ea 0x156c30384cf0572 0x2c018890f0fb6) (w 0x1ea43ef880681eb 0x100429581db9056 0x142c48d86511286 0x14dc41581af01ea)) (q (w 0x874377821d04fa 0x6be0a3828281eb 0x2bfc1f742778a6e 0x250c328895d0722) (w 0x1b5439c85d905f6 0x246c1bb88070f52 0x3c4543428782c2 0x2c4c4a1821107fa)))))) (q (q (q (q (q (w 0x25741c88cb10d4e 0x30dc474803b0f5a 0x188c3d486d1050e 0x5841bb891b100e) (w 0x21ac046800b1056 0x9f407a895f04ee 0x2ffa01dc21d0a6e 0x14dc01d80f58a1e)) (q (w 0x17640bf895c8077 0x142c495891b0a82 0x87401d884d0a0e 0xc4487800c82ff) (w 0x1a5413f403180da 0x25742a0892b08ae 0x21340bf806d8062 0x5fe29b821d0076))) (q (q (w 0x1b601d806d1099 0x281a13bc537043a 0xb3c067842f011e 0x2b61c781c1015a) (w 0x3dc4a584bf04b1 0x2b40bc820f0b6a 0x1ccc1e2856907de 0x10043d1874f0dca)) (q (w 0x201c08e84db00ae 0x16c59386a90f52 0x184080875d093a 0x994368864702b2) (w 0x2544482838f12ba 0x21ac08087e70d36 0x56440380610e1a 0x1b444a186470f52)))) (q (q (q (w 0x15044ae82650ca2 0x24ac48d853b0a7e 0x5fc13b85070a16 0x20ac03d838f120a) (w 0x14dc10e803b109a 0x3fc098825c8077 0xc62878030815b 0x133c0068b3f01dd)) (q (w 0x3be2ba890f09aa 0x87401d850f00d9 0x32c4556403b8a6e 0x2082036c4010b72) (w 0x20c12b410188c2 0x194c15a892a82f3 0xe741b6896482ff 0x83e00582a48383))) (q (q (w 0x1b7a10ec00b06a1 0x2c3a442578016 0x976005877284b3 0xfa132c00b1381) (w 0x2c1d2403f8016 0x9f600587ac84ef 0x120a029c00b00a5 0x2c4eb427f8016)) (q (w 0x6d600581b4850f 0x75a008c00b0021 0x2c09441d78016 0x2e00583168253) (w 0x25da145c95704e5 0xa4041810d041a 0x7144af420d8046 0x30dc43541c58d2a))))) (q (q (q (q (w 0x257c13e826511d2 0xcfc0e2802b0d2a 0x20ac078865112ba 0x25c2dc8b50851b) (w 0x12dc02686c31296 0x47447483110422 0x14c41d48325034a 0x15c311806100ca)) (q (w 0x2c4435986e30f36 0x292c20087710eda 0xe3c415891b120a 0x25e0e2895c809b) (w 0x250c026892b0dc2 0xec426807b051a 0x154c077876a809b 0x187c12541c58a0e))) (q (q (w 0x136c1bb811d0c7a 0x1b444af87a9100e 0x71449586af0d2a 0xec078865112ba) (w 0xa36026891b1056 0x24ac2008b0f03b5 0x97a0edc03b0ca6 0x16e455f824b0bf2)) (q (w 0x252c26d8377023a 0x257c3d48b3f100e 0x100465886950da2 0x25741c881c51256) (w 0x134146894303b6 0x13648d882b0076 0x76e4958a790851 0x95c1008307008d)))) (q (q (q (w 0x1a3401088e907b2 0x4ac07f88710382 0x1a544af8add01de 0x76c283865312ba) (w 0x1a401d884d00f6 0x86415891b009a 0x4ae026817f1235 0x201c00684eb04c1)) (q (w 0x2f440a38b9904b2 0x257c0ec808d03da 0x176434a81db1286 0x4ac4ae81c51256) (w 0xec48d804d0042 0x9fc06340219056 0x135401186511812 0x136010850b08ae))) (q (q (w 0x23a443581751479 0x257c024827d04ca 0x13426a895d0d2a 0x1bba095c0211056) (w 0x3641064175809a 0x21ac5cc8259138a 0x28f438b896908de 0x10dc4ae88e90656)) (q (w 0x5d44af80ef018e 0x1354011850b0256 0x844158457009a 0x11dc1a08178809b) (w 0x321c06c8029041a 0x31c21b804d04fa 0x4ac0ba895f01de 0x115c28584d50046))))))) (q (q (q (q (q (q (w 0x1d04604404d8042 0x1bbc095c0210b5a 0x25a40ea888082eb 0x25740268a3d0e2e) (w 0x84336894b0256 0xa420a823682ff 0x9f45b68c870462 0x142c2ee817f11d2)) (q (w 0x5fe0ba895f0042 0x15c0e0c307019d 0x4f40a78201017a 0xa6404784ff01fe) (w 0x1ac413e8b6d034a 0xb3438f88e90daa 0x2d4c4a1894b19be 0x257c5f5839f02fe))) (q (q (w 0xe3c26a812b02ea 0x142c01d884d00f6 0x584026882b0042 0x3a401340218042) (w 0x842a88030809b 0x254435408f812e 0x2b0c10181f5100e 0xec0188741093a)) (q (w 0x21341c7890512a2 0x256a04bc0210a1e 0x1ac45d180970322 0x14c438b871f12d2) (w 0x143c186884d011e 0x23a2047c0211296 0x23e010808f1822 0x1d0204bc7410061)))) (q (q (q (w 0x23c0108031018a 0x2cfc4af40318dde 0x25a018c08f0062 0x213401080ad130e) (w 0x23e4af86ef0062 0x250c166870f11d1 0x252c04780130326 0x4e01884570042)) (q (w 0x13a42c18399120d 0xc428984d50026 0x2b0c12540138042 0x4c0fd850f01ea) (w 0x8632680138042 0x237a018c1e90719 0x224219408f89f2 0x2b61ee88e2812f))) (q (q (w 0x31649e85d91249 0x3d646f85d911c5 0x23b205bc6d1016d 0x139c07d8771189a) (w 0x24bc28688f10cca 0x193432480870d2a 0x251a095c0b50c96 0x4f648f892f0bb2)) (q (w 0x4ac3258021091a 0x4c16e803b0026 0x125c2d681208043 0x1354325857505be) (w 0x178c324801f0c9a 0xbb45f3403b8a22 0x14a402b85f904ea 0xff437f879b12ee))))) (q (q (q (q (w 0x16ec192826b0e3a 0x1a544a789470432 0xec04383910c96 0x14442f18649003e) (w 0x5e201dc0130042 0x8840e4801901b2 0x2c245cc889f138a 0x178c332801f04ca)) (q (w 0x2ac04b41218a22 0x12c3198089023a 0x13fc34682010392 0x58426a8beb05d2) (w 0x144459685e30cca 0x4c010803b0242 0x3f456880188043 0x7fc098835901ca))) (q (q (w 0xfac442880b11da 0x251c3cf82190e06 0x24bc2e0864b01a6 0x1934246894f123e) (w 0x86c28a801f04f6 0x21c24488488033 0x249449e81bf04a2 0x7c325864d122e)) (q (w 0xb2a01dc5150166 0x211c0f582fb0766 0x29ec12888010d1a 0x192c059864d015a) (w 0x12e324801f0a2a 0x237424482511075 0xe440258897011e 0x193401d8649010e)))) (q (q (q (w 0x7c00c80b31806 0x242c5f540198a2a 0x91438a8a968077 0x6401d88048097) (w 0x4e00980210a2a 0x4c00cc835126d 0x24dc08585ec8043 0x4c002403b8026)) (q (w 0x1a545a0895e8157 0x1ec49b86c511d2 0x841c8882b0026 0xec06d895e815b) (w 0x246c056886b0d2a 0xa0a01dc0211056 0x23a2056c5530a96 0x20ac00989370d8a))) (q (q (w 0x82059c0210722 0x2d04069c95f0d2a 0x2e1429340b38166 0x136c0f981cb01cb) (w 0x4c05981ed100e 0x36a059c03b1056 0x257c085891b02ae 0x4c49b882b0d2a)) (q (w 0x3942be40218042 0x8431184db03fa 0xec059886b011a 0x29ca010c82b0026) (w 0x1bbc01dc6290aa2 0xea059c0210026 0x11f201dc0210026 0x250c43886c90046)))))) (q (q (q (q (q (w 0x504495865714e6 0x24dc0ac86d11362 0x39641580210026 0x60c027833d0d19) (w 0x8c06c8be70586 0xf9c43540fd84fa 0x1c7c28b86d50962 0x250c1268cdf1256)) (q (w 0xc1c06582311296 0x15c07e8063100e 0x1b14474827d01ca 0x4c49b8951120a) (w 0xec415838f0042 0x213403d80b312be 0x1f6c50a88328077 0x11f445280830496))) (q (q (w 0x8c07e804901b2 0x1a92065c27d09aa 0x1bcc495894b021e 0x86410b89430cae) (w 0x42c27a84210196 0x26c44b3886b063e 0x1b443678b4113ce 0x1b140ac86a711d2)) (q (w 0x19cc223882b126e 0x8401d80190722 0x396059895f0026 0x29da090c55314e5) (w 0x18c085880703c2 0x23a45a080cb10d6 0xe4433986c501ca 0x484495882b0032)))) (q (q (q (w 0x8401d80b312be 0x123a010c013126e 0x2345a088e907ca 0x4c00c8391126e) (w 0x8441580b312be 0x8601180968033 0xee09b81870695 0x1cb204bc0e90175)) (q (w 0x146c50680990e5e 0x28f204cc01903ea 0x114392895d13ce 0x24dc04c886b01ae) (w 0x165204cc8e90026 0x634302826308c6 0x8fa038c0f100e2 0x1c44a180b39546))) (q (q (w 0x2cfc20583d3041e 0xc6c4af848b1732 0xe444ef886b0032 0xc3448d85a1109a) (w 0x264495823f11d2 0x8ca038c013126e 0xcec131894301e2 0x3fc235812702ca)) (q (w 0x2e6459f894b00e2 0x21ac00c831b12be 0x24dc11f839113be 0x24ac474891b0026) (w 0x100414240718132 0x18f44a185f90b6a 0x83c4b980490252 0xf4c0e8856d03ae))))) (q (q (q (q (w 0x2140b18185007a 0x1c402b802700ea 0xc342d0884d0816 0x2cfc4a584271732) (w 0x21ac00c831b12be 0x23a411f839113be 0x4c49b80991256 0x644125403d9236)) (q (w 0x213401e8c510093 0xe444ef85a110d6 0x2644958629047e 0xc340098019126e) (w 0x6463c803d91d2 0x13c259825280e3 0x11417682110c4a 0x279c1c787bf1456))) (q (q (w 0x1302027c0d70e4a 0x195c027884d03f6 0x22c26a846703de 0x6401e85210046) (w 0x24dc474807110d6 0x7ec5f4404f8026 0x13c49580a3109a 0x1484038886b077a)) (q (w 0x4c49b88e9007a 0x134068403d8032 0x146c09b81f5040e 0x5cc1238096809b) (w 0x6401e851b026e 0x37455981b0809f 0x1a544af827d01b2 0x2ac4ae804f0fde)))) (q (q (q (w 0x13e00c803d026e 0xa740cb841b0ae9 0x7ec34a895f014a 0x194c071817112ba) (w 0x9c03f80e90246 0x4dc28d804d009e 0x24aa026c019007a 0x4c49b804d0636)) (q (w 0x5bc1238c66809f 0x21ac04d884d03f6 0x252c027895f145a 0x6401e81370076) (w 0x24dc48d804d1256 0x36413e40718026 0x250c078818f021a 0x257c0da894b0676))) (q (q (w 0x1c407f87ef0d2a 0x8fc00c803d026e 0x24dc48d804d1256 0xffc00a40718026) (w 0x92c01a87da802b 0x62c00a841d08fa 0x66404d884d18ce 0x5741a5886b01b2)) (q (w 0x13c4af8a2d014a 0x1fc091803b1296 0x18a4038802700ea 0x24dc48d804d1256) (w 0x6401e81370026 0xd14554823a804f 0x195c04b819b039e 0x24dc4af831b1256)))))))) (q (q (q (q (q (q (q (w 0x2e7c0b98ca70026 0x14844bb803d026e 0x9c01180190116 0x91c06c84aa806b) (w 0x4c01d8035014a 0x7bc011803d026e 0x64013852109aa 0x257c60c8444806b)) (q (w 0xa2418d81870686 0x4b4209802f1256 0x25dc0f780350fde 0x148426a808b0046) (w 0x24dc01e8137004e 0x742013c0190026 0x13ca017c1ab0172 0x6544a14035884e))) (q (q (w 0x18f42fc85b50b96 0xee013861b0c76 0xf60fd80490af1 0x264495831b12bd) (w 0xd2024c013126e 0x19c17d894b0b82 0x15ec4038b3f0976 0xbc63340358e1a)) (q (w 0x6dc42d8942805f 0x223419a894b0e4a 0x24dc474830d004e 0x3262026c3b30026) (w 0x6dc4a582450e46 0x23a40138c691286 0xec023404f8766 0x5bc02b804f05da)))) (q (q (q (w 0x83c51f85b5005e 0x14dc5cc81cd07a6 0x3064314803d0ada 0x21ac01a824b0c3e) (w 0x640fd839113be 0x9c48d85a1109a 0x24ac11f88e9061a 0x12400989370132)) (q (w 0xbc07f804c805f 0xd429b824b1832 0x1241c889df10d6 0x8fc2d0884d03f6) (w 0x23a418680991256 0x9c00c8013126e 0x10c05e402f9236 0xd9415e809f1516))) (q (q (w 0x93a01dc1b90366 0x135c55e886b047a 0xf649585410136 0x11e0a2846d0df5) (w 0xe3c02386571285 0xbec48d8067109a 0x1144ae803d004e 0x21340178013126e)) (q (w 0x9c17d891b0b82 0x80a01ec94b01a6 0xf6413440458a36 0x1abc322886b0f46) (w 0x24ac2a085a10136 0x170401e8807008a 0x6449b894b084e 0x2574426891b004e))))) (q (q (q (q (w 0x4c01780d3000a 0xf459f80d2807b 0x114c22783ee807b 0x1a3421385c10766) (w 0x15ec25d8b3f1296 0x24dc03382fb03ca 0x25741c8891b004e 0x2d044358013000a)) (q (w 0xf40fd80d3005e 0x288400540458032 0x5ac02180cd060e 0x28401d8c6702da) (w 0x136c21f89030fb6 0x140c08045100e 0x2d04009801903f6 0x16017803d01a6))) (q (q (w 0x141258b5901a5 0x17bc49b4005807a 0x121c3b8400b8026 0x25dc1fe84e50d1a) (w 0xe3c32b85dd1256 0x34c2ba8537109a 0x64002852109aa 0x10ac2dd8990805f)) (q (w 0x1a3c04a894b0c1e 0xf0450186b118a6 0x1c6c38b871f0766 0xbc4a1821919be) (w 0x77449b8951120a 0x21ac01382fb071e 0x14dc009884d18f2 0x148426a80d30aea)))) (q (q (q (w 0x38a017c019000a 0xbc03b815f02ce 0x9f42ba829d032e 0xbec00584d50a42) (w 0x1463c886b004e 0xaa4069884d0032 0x14840358019000a 0x141128019000a)) (q (w 0x2e32480058032 0x1200cc21700bd 0xc3408b40278c9a 0x26bc0998028805f) (w 0x208201dc9af0272 0x192c432403d811e 0x11627784508087 0x4c00286950971))) (q (q (w 0x143268920808f 0x14dc63d40498026 0x1b543d487ff0e1a 0x28f461b871f10c6) (w 0x1400980490972 0x2940c1863e809b 0x1ffc07f84db023a 0x1b4402b806502a6)) (q (w 0x24c428c8cb1044e 0x13447080fb0c96 0x12405a80471276 0x1112023c0050026) (w 0x308c063841f000e 0x1a242ba80d9114a 0x218c23e8b9904b2 0x25a449d846f0c96)))))) (q (q (q (q (q (w 0x238451e87170d2a 0x147c26a89c301f6 0x7c05a80471226 0x4c00284b90c92) (w 0x32023c04909ba 0xa2c18f404d83e2 0x1b4c10989e70dfe 0x1ea41d880190da2)) (q (w 0x1a42e081ed05f6 0x13740ad80468033 0x12600980050092 0x1174242819f1275) (w 0x24c413583fd0d2a 0x178c28f84d50c96 0x11c1c880491226 0x7c00989330972))) (q (q (w 0x9c3204047800a 0xe443624049800a 0x17e30f800c809f 0x136c08e843f0c7a) (w 0x7b443087fd0916 0x210c497804f03c6 0x9c49287cf0d2a 0x7c05a800b010e)) (q (w 0x2e0238111000a 0x1241c886c5008d 0x15fc16b88428093 0x135402481d903d2) (w 0x2c01389110a3e 0x9c46f400b800a 0x147c0e1400b8016 0x3ec332864b0c9a)))) (q (q (q (w 0x1405a80130016 0x2c18d80468017 0x13bc2dc88e28093 0xc432287670056) (w 0x15042d08141067e 0x8fc03784dd033a 0x52015c44701be 0x1a9c00388e30422)) (q (w 0x12ec0328baf00da 0x6042bd87f50312 0x111c26e870d0506 0x1abc05b401583e6) (w 0x20ec00a85370a92 0x2e6412c80d90056 0x3fc040823f0722 0x2d400984271886))) (q (q (w 0x7c21c88ed11ca 0x1402480470016 0x36401c8002802b 0x2d433882651076) (w 0x13c436d4003800a 0x237438484d50006 0x10e4476823f002a 0x124023800b000a)) (q (w 0x9745e8805e8007 0x21643fa84db087e 0x7a40f181ed1076 0x10e4476800303b2) (w 0x1405a80470092 0xbcc1fa40038016 0x1b442b083110a7a 0x29742528a771886))))) (q (q (q (q (w 0x13bc3b3401587ce 0x16043c385b9044e 0xae486894f128e 0x219c49e881d07cd) (w 0xd2c2f888648073 0x310c027c0ff0216 0xac5a08039084e 0x52015c32d003e)) (q (w 0x247c5a0885f01aa 0xac48b8919122a 0x52c00f80491386 0x11c005823f0722) (w 0x1400180fb0c96 0x16e43a7814c802b 0x23c42138cb10676 0x2192015c94f128e))) (q (q (w 0x2d0401c804f0676 0x129c0f1801f0056 0x540f180491386 0x2c00180fb0c96) (w 0x12001c005008e 0x1934062400b891a 0xc002801f0c96 0x192c32680f4802b)) (q (w 0x11c0028015014e 0x10e4488402b8006 0x72401389c311ba 0x11c0a580050056) (w 0x1d8431b402b8006 0xa641838605013e 0x12632580048073 0x1400f864d1249)))) (q (q (q (w 0x2c5a0873a809f 0x1d6202fc0050056 0x17c430810b14da 0x13c2138003004e) (w 0x1504018404f808e 0xfc1dd804c8063 0x202c26d80390182 0x21bc00c85db03e6)) (q (w 0x7c4ac813d10a2 0x111c005802b000a 0x3fc11f839109ba 0x9e41f982430216) (w 0xaa01cc003008e 0x28fc12b403f9682 0x17e60c861f009b 0x342ab86030b4d))) (q (q (w 0x1fb426d843f00be 0x21a443280190bb6 0xfcc01c803f1062 0x90c13c810b07fa) (w 0x17641c88031002a 0x14034804f047e 0x560158003008e 0x218200cc1fd0af9)) (q (w 0xb245a083910292 0x24bc13786490432 0xc0238013004e 0xae00580050056) (w 0x2564486824d02a9 0x14001801f129e 0x11c11f83910016 0x1b42018c03f0056))))))) (q (q (q (q (q (q (w 0x78c1f384a5023e 0x52410c893c8073 0xfe00f88670c96 0x23ec432810b0071) (w 0xe611f83910c96 0x5241f988690499 0x43c01c82190342 0x8fc1c88031007e)) (q (w 0xc02380150056 0xf8c2114003800a 0x4c0018009000a 0x365ac800c802b) (w 0x219a015c9ab01ad 0x1400f893d020a 0xc600980030012 0x249401e83e304dd))) (q (q (w 0x2c40098009003e 0xe600280031042 0x31e42b3802b10c1 0xe4401c891104de) (w 0xf40588059010e 0x2400280271042 0x2092013c0130006 0x2c400480490166)) (q (w 0x9c00180050026 0xd2c11e8b928057 0x3fc015881901f6 0x12441284010676) (w 0x9c00f80b1104e 0x1400980030012 0x7c00a88268057 0xb6200ac003000a)))) (q (q (q (w 0xee201cc005003e 0x219427b8a0d0b92 0xe4401c802f0092 0x2411f866b065a) (w 0x9c01580150a46 0x17640098003000a 0x1ad200ac0270056 0x1d3430a8b6b015e)) (q (w 0x2fc35487d9045a 0xc444ab822f0b3e 0x17cc11a84030c8a 0x6a44f38b13063e) (w 0x20a4013823f0722 0x17040098009084e 0xc002801f104e 0x2fc138402f8056))) (q (q (w 0xbc42b2811306ee 0x1d3c3ba8ac516aa 0xbc2e08427088e 0x14e40808b41101e) (w 0x9c11f84dd0a6e 0x2400a88191052 0x1400f88270026 0x12017c02b0006)) (q (w 0x20ba01cc0030846 0xe435c8695005e 0x8fc002801f104e 0x4c0018009004e) (w 0x17642af402f8056 0x7c47283590cca 0x148c00a80270056 0x55201ec005005e))))) (q (q (q (q (w 0x15e2005c0050016 0x2b0c10581fb0a46 0x26c423803f83f6 0x238c1ac8a2d0086) (w 0x9c004800b0c96 0x140178523002a 0x176401e80130006 0x203a005c0270056)) (q (w 0x19ac406867113be 0x207c4e180fb1032 0x8fc002800b0722 0x4c0018009004e) (w 0x20a41c88039049a 0x8fc0d4801f104e 0x4c0018009004e 0x20141b84015800a))) (q (q (w 0xd6432588e28057 0xc4472402b8056 0x245c4028c7906b2 0xe44058800b003e) (w 0xc0048027047e 0x54002864b0026 0xbe291803e803f 0x6a448c824d1229)) (q (w 0x8fc1c880b10016 0x4c0018009004e 0x1400a801f0c96 0x20c402588468063) (w 0x239c12640398cd6 0x31e41ac80390056 0x7c0178031100a 0x5405883910c96)))) (q (q (q (w 0x14013823f0016 0x4c00180090352 0x5dc1a34003802e 0x2626780a8800b) (w 0x2e07b808b03a5 0xa02009c00308a9 0xc17a40158006 0x9e11f84b8803f)) (q (w 0xae039807d0051 0x8a2017c0171255 0xc13640318006 0xf600180e68073) (w 0x88a01fc00301e5 0xc16840438006 0x126001834e808f 0xd7a025c0030439))) (q (q (w 0xc104404f8006 0x17e001827680b3 0x14a035c0031759 0xc07540538006) (w 0x1be001832880db 0x6b2038c00301f1 0xc09a40738006 0x6001800080eb)) (q (w 0x3b203bc0030285 0xc115407d8006 0x9600180248103 0x4fa008c0030021) (w 0x5c4af40038006 0x1c60388028810b 0x52c435808d16fd 0x9243768a76810f)))))) (q (q (q (q (q (w 0x25633a8b28811f 0x3064435824b0785 0x18a204bc3b3077a 0x23a013c2c9004e) (w 0x23e088823f0a5a 0x26601380c30799 0xf401f82870059 0x144c011808b02e6)) (q (w 0x1d4014402d802a 0x1b60368070807f 0x3fc21084cd0671 0x1c612284ff09f6) (w 0xfa04dc0171285 0xb421b8055024a 0x13540f780230116 0x2c039850f08ae))) (q (q (w 0x5c34a80488017 0x15042008b10805b 0x2a9a01fc84d1256 0x213449585410802) (w 0xa5c374804280ab 0x1ce00a809a8087 0x71a024c0170091 0x20ac49b850f0016)) (q (w 0xb42cb801712be 0x26e22b89368017 0x27e00b8161126d 0x18fc17582ab019d) (w 0x224010811d0c4a 0x5426a80230402 0x36413181788043 0x27141328b99050e)))) (q (q (q (w 0x31c5f584370042 0x142c01184d501de 0x165c04d809f002a 0x2c0a580490ce6) (w 0xb400b893712be 0x1e6401986ac8043 0x42420084690da2 0x187c3198bb88067)) (q (w 0xddc5e8824b0d1a 0x201c0fe84db023a 0x19cc03981bb0066 0x246c005804911d2) (w 0x257c00f802f0042 0xce0168015002e 0x21ac0a3848b0019 0xb400b895f0066))) (q (q (w 0x1ac08186e8801b 0x12fc2a0806117ea 0x34426807b007e 0x16e400f802f0802) (w 0x5c47480211236 0x160406f800b0296 0xbba005c0730092 0x119c08c842107fa)) (q (w 0x1354011886b03de 0x1484426854118f2 0x22c00f802f004a 0x20ac474800b0092) (w 0xf6c008400d802e 0xcec07f811910d6 0x1cc00f81fb005e 0x20ac474895f0016))))) (q (q (q (q (w 0xb400b800d1236 0x742fe80428023 0x114462c82670492 0x17dc3a9879b15ea) (w 0x137c3b3876d1406 0x7c01784010a82 0x16e42138011109a 0x1242c0800d1236)) (q (w 0x23a44a8800b00e6 0xf2402e400d802e 0x6ec4a88087110e 0x87c1fa4011877a) (w 0x2f9410287990b32 0xbe41f787310e66 0xdf43fc401d8b02 0x74010c08f0626))) (q (q (w 0x19d429e86790022 0x4442c0867b0a72 0x464a883bd03c6 0x15c21089b10709) (w 0x29f404388870e4a 0x23a00ec3bd0376 0xfba012c387072a 0x17f417c867f0fba)) (q (w 0x7404a80250042 0xef40f185810022 0x7c017802309aa 0x1244a888e9001a) (w 0x2c00b80df00e6 0xdc1558be68023 0x44403881b023a 0x10f442686730046)))) (q (q (q (w 0x23a4005801f005e 0x5400b800d0092 0x257c01184a88023 0x21ac0f9802d002a) (w 0xbc21e884d0022 0x13b40248673003e 0x5c474800d0296 0x4bc00640118016)) (q (w 0x23a4008891b0016 0x1940ab401d802e 0x2b403d402183da 0x15c36340238296) (w 0x1c340ab81f710e2 0x201c01184db023a 0xbc00e886b0042 0x444008891b0676))) (q (q (w 0x2c00b88e9001a 0xf5c002400b80e6 0x3044415400580ee 0x292006c0170016) (w 0x1dc03e8075155e 0xe2008c02d12be 0x3a00ec06d0096 0x17e428280d904aa)) (q (w 0x11dc48d85b903f2 0x250c5578029014a 0x4400e884d072e 0x11c4ae80770006) (w 0x7c0178005097a 0x165c005801712be 0x3f2007c015005a 0x257c00780218106))))))))) (q (q (q (q (q (q (w 0x8e016800b002e 0x1094083805b0081 0x1c1c365869d015e 0x5ec0be86e90dd6) (w 0x1e6c06481a300d6 0x1d9c3b685fb0dc6 0x100452581f90ee2 0xa9c011891b0b72)) (q (w 0x41a580a5047a 0x250c2c0890512a2 0xe5c0068b8310d6 0x4400e884d0a82) (w 0x11c4ae80770006 0x7c0178005097a 0x6c005801712be 0x9600a802d001e))) (q (q (w 0x1e6c0d1840f00d5 0x1dc43b6805b0dc6 0x16e42008a4b00aa 0x9407f80231236) (w 0xe5c2a0800f0036 0x34008801d109a 0xc435804712ba 0x403b84bd1706)) (q (w 0xbc0028581120a 0x250c005895f003e 0xe00a802d002e 0x292a006c08b1695) (w 0x3448d8af50efa 0x17c01e884d0a82 0x8f40cd807d0052 0x1dc3f78059014a)))) (q (q (q (w 0xbc11f80051286 0x54016895f003e 0x1fc07e895e801b 0xc415800d005a) (w 0x2f5a007c00b002e 0x3fc3b380591406 0x3c48d833b1496 0x204025884d0a82)) (q (w 0x250c03b882b001a 0xbc001823f000a 0x2c00b895f003e 0x72006c015005a) (w 0x2941a5807d0336 0x6c2007c00500ee 0xf4412b807d03ae 0x1dc0cd8079068e))) (q (q (w 0x250c001833b1236 0x2c4af801f005e 0x4600a802d002e 0x1f412b837f041d) (w 0x44014801d01c2 0x42c002804b001e 0x1dc4af803b10d6 0xc00680170016)) (q (w 0x15c07e400f805a 0x3c426854102a2 0x21ac085833b1236 0x250c00080770076) (w 0x7c017800d047e 0xc005801712be 0x84007c015005a 0xb4005801712be))))) (q (q (q (q (w 0x109c20080448023 0x1d4c008891b0b72 0x21340a087670eda 0x3c0038075003a) (w 0x7c0178003001a 0x250c4af8581000a 0xcb403b8017120a 0x36c00a802d0016)) (q (w 0x4c016801712be 0xc17d81a68007 0x7c009802e800b 0x2e0168084800f) (w 0x2f404e802b0381 0x2fac0de87a10402 0x58413e839f0532 0x304426a80470cda))) (q (q (w 0x2c5b68c870052 0x11f2006c0030a16 0x9f4125823908b6 0x640fe801706ee) (w 0x132007c01509aa 0x135462986190ba2 0x12f408580988023 0x15f200cc01f000e)) (q (w 0x143c0fd85c90012 0x252c11e81e68013 0x1fbc59f821100b2 0x9f414c803100be) (w 0x1bc00b89430b8e 0x6e0018015000e 0x21ac00ec3bd00e1 0x250c2c085bb18f2)))) (q (q (q (w 0x5c2858b531296 0x72010c0150006 0x7600185810b76 0xbec5b9842105f9) (w 0x21ac0e5880700c6 0x252c010882b003a 0x13540068b5311d2 0x2c00b850b1286)) (q (w 0x36a006c0150006 0x1bf4139801d848a 0x171c1de83ef0e6a 0x246c03388e91286) (w 0x201c0f582fb001a 0x24426839714f6 0xc0058049002e 0x2f044354009802a))) (q (q (w 0x2dfa004c0170012 0x1a400b81e3003a 0x4ec014401d8006 0x13c0d780310496) (w 0x213400e886b04ca 0x20ac1b4806902d2 0x246c20088e90012 0x12400b8943001a)) (q (w 0x5400180070016 0x100433d8b108013 0x76003800300d2 0x1ccc4d8879904b5) (w 0x201c17d801d07de 0xfc4a582610b02 0x12400b894300d2 0x5400f8003000e)))))) (q (q (q (q (q (w 0x20ac34683b3167e 0x240008c1104fa 0x2c00b800d1236 0x17f410a80928013) (w 0x1cc439b89690236 0xe5c17d809107de 0x3600380030a82 0x77c006820300a1)) (q (w 0x21ac1e683bd0232 0x25444c98c79044a 0x23a425e80271286 0x1c00f80171236) (w 0x10ac19b400d802a 0x1c2dd87d51936 0x130c435808d0006 0xddc2ce824b0c1e))) (q (q (w 0x1439380510dba 0x1f5412284210672 0x2cfc4a585bb0b02 0x246c013890512a2) (w 0x10f41e680970222 0x23a44a184bd1056 0xc00f800d002e 0x36a006c015000e)) (q (w 0x5c1de8119022a 0x1ae406d401d8006 0x21ac01a85370043 0x7ec00b8943003a) (w 0x7600a8003000e 0x250c01385410041 0x1c00f84bd002e 0x36a010c0150006)))) (q (q (q (w 0xf3400e882b014e 0x12f4474800d0042 0xc00580170012 0xccc18c400d803e) (w 0x137a00ec01500a6 0x1ccc22f89b107fa 0xecc02c83ef02be 0x2e9c346819f037a)) (q (w 0xa6402882fb003a 0xaa413e82030aea 0x1bc00884d50002 0xf342a08397001a) (w 0x5c0048027044a 0x7c00180070016 0x7600b891b1326 0x274c1c383b707dd))) (q (q (w 0x15942b087cd0e72 0x25f412086d10daa 0x18c17d80050d6e 0x9f400782a700a2) (w 0x18a4013890512a2 0x444a585bb0002 0x2d04435810b1286 0xc00384bd002e)) (q (w 0x150a000c015003e 0x7441580010032 0x5c00680091236 0x841e640018016) (w 0x1600f84bd0036 0x2d04435881d0ebd 0x422380051056 0x250c00484bd001a))))) (w 0xc00a800b002e 0x13000e 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2825 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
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
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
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
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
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
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h10 h28 h32 h41 h44 h59 h64 h111 h112 h120 h122
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u41 := negOk (f:=f) (i:=41) (fun eq => h41 ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u48 := (R u112 Z2435 112)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2751072 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3910,(R u1 Z3 1),(R u1 Z3 1)⟩,(R Z824 u96 96),Z1726,(R u120 Z2790 120)⟩,⟨⟨Z182,Z3993,Z182,Z182⟩,Z1032,(R u101 (R Z1904 u69 69) 101),(R u122 Z3203 122)⟩,⟨⟨Z513,Z4090,Z513,Z513⟩,(R u120 Z1218 120),(R (R Z2220 u105 105) u123 123),Z3514⟩,⟨(R Z642 u5 5),Z1500,(R u57 Z2490 57),Z3745⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3929,(R u1 Z45 1),(R u1 Z45 1)⟩,Z903,Z1765,(R u120 Z2841 120)⟩,⟨⟨Z288,Z4014,Z288,Z288⟩,(R u85 Z1066 85),(R u37 Z1960 37),Z3319⟩,⟨⟨Z539,Z4114,Z539,Z539⟩,(R (R (R Z1312 u10 10) u28 28) u58 58),(R u112 Z2267 112),Z3570⟩,⟨(R Z692 u10 10),Z1532,(R Z2619 u59 59),Z3784⟩⟩,⟨⟨⟨Z113,Z3949,Z113,Z113⟩,Z943,Z1814,(R u57 Z2923 57)⟩,⟨⟨Z365,Z4034,Z365,Z365⟩,(R u85 Z1107 85),(R u120 Z2043 120),Z3372⟩,⟨⟨Z559,Z4143,Z559,Z559⟩,Z1375,Z2348,Z3635⟩,⟨Z748,(R u32 Z1561 32),Z2657,Z3841⟩⟩,⟨⟨⟨Z156,Z3970,Z156,Z156⟩,Z985,Z1867,(R u122 Z3093 122)⟩,⟨⟨(R u65 Z443 65),Z4055,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u85 Z1166 85),(R (R (R (R Z2140 u10 10) u41 41) u44 44) u58 58),Z3456⟩,⟨⟨Z597,Z4167,Z597,Z597⟩,Z1440,Z2395,Z3668⟩,⟨Z782,(R u32 Z1609 32),Z2689,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3916,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 (R u1 Z847 1) 21),Z1734,(R u120 Z2794 120)⟩,⟨⟨Z186,Z3997,Z186,Z186⟩,Z1039,(R u37 Z1915 37),(R (R (R (R Z3258 u111 111) u123 123) u125 125) u128 128)⟩,⟨⟨Z518,Z4099,Z518,Z518⟩,(R u120 Z1227 120),Z2252,Z3524⟩,⟨Z648,Z1506,Z2557,Z3750⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3934,(R u65 Z65 65),(R u65 Z65 65)⟩,Z920,Z1774,(R u120 Z2888 120)⟩,⟨⟨(R Z297 u69 69),Z4018,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u21 Z1077 21),(R u37 Z1971 37),Z3325⟩,⟨⟨Z544,Z4119,Z544,Z544⟩,(R u122 Z1334 122),Z2276,Z3578⟩,⟨Z701,(R Z1547 u96 96),Z2639,Z3791⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3954,(R u65 Z118 65),(R u65 Z118 65)⟩,Z954,Z1822,(R u122 (R u121 Z2973 121) 122)⟩,⟨⟨Z396,Z4039,Z396,Z396⟩,(R u85 Z1112 85),(R u120 Z2047 120),Z3401⟩,⟨⟨Z563,Z4148,Z563,Z563⟩,(R (R Z1390 u89 89) u123 123),(R u112 Z2359 112),Z3645⟩,⟨Z761,Z1566,Z2667,Z3860⟩⟩,⟨⟨⟨Z161,Z3975,Z161,Z161⟩,Z992,(R u37 Z1873 37),(R u57 Z3111 57)⟩,⟨⟨Z489,Z4062,Z489,Z489⟩,(R u85 Z1170 85),Z2161,Z3488⟩,⟨Z604,(R Z1445 u96 96),Z2402,Z3708⟩,⟨(R u32 Z789 32),(R u64 (R u32 Z1621 32) 64),Z2693,Z3895⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3920,(R u65 Z26 65),(R u65 Z26 65)⟩,Z883,Z1752,Z2823⟩,⟨⟨Z258,Z4003,Z258,Z258⟩,(R u21 Z1046 21),(R u101 Z1936 101),(R (R (R Z3263 u111 111) u123 123) u125 125)⟩,⟨⟨Z522,Z4103,Z522,Z522⟩,(R u57 Z1245 57),Z2257,Z3543⟩,⟨Z660,(R u32 Z1513 32),(R Z2565 u58 58),Z3765⟩⟩,⟨⟨⟨Z87,Z3940,Z87,Z87⟩,Z924,Z1796,(R u120 Z2897 120)⟩,⟨⟨Z331,Z4023,Z331,Z331⟩,(R u21 Z1082 21),(R u101 Z1987 101),Z3337⟩,⟨⟨Z548,Z4125,Z548,Z548⟩,Z1355,(R Z2299 u41 41),Z3614⟩,⟨Z718,(R Z1552 u96 96),(R (R Z2644 u113 113) u123 123),Z3817⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3960,(R u65 Z128 65),(R u65 Z128 65)⟩,Z960,(R Z1842 u44 44),(R u122 (R u121 Z2977 121) 122)⟩,⟨⟨Z403,Z4044,Z403,Z403⟩,(R u21 Z1133 21),(R u112 Z2052 112),Z3433⟩,⟨⟨(R (R Z587 u10 10) u44 44),Z4156,(R (R Z587 u10 10) u44 44),(R (R Z587 u10 10) u44 44)⟩,Z1423,(R u112 Z2367 112),Z3654⟩,⟨(R Z772 u111 111),Z1592,(R u120 Z2679 120),Z3864⟩⟩,⟨⟨⟨Z172,Z3981,Z172,Z172⟩,(R Z1013 u28 28),(R u37 (R Z1888 u5 5) 37),Z3129⟩,⟨⟨Z498,Z4080,Z498,Z498⟩,Z1188,(R (R (R Z2191 u41 41) u44 44) u59 59),Z3500⟩,⟨Z614,(R u21 Z1456 21),(R u112 Z2476 112),Z3715⟩,⟨Z805,Z1659,(R u37 (R u21 Z2719 21) 37),Z3900⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3924,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z898,Z1760,(R u120 Z2837 120)⟩,⟨⟨(R Z272 u5 5),Z4008,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u85 Z1060 85),(R u101 Z1941 101),(R u64 (R u32 Z3277 32) 64)⟩,⟨⟨Z531,Z4108,Z531,Z531⟩,Z1256,(R u112 Z2261 112),Z3564⟩,⟨(R Z669 u69 69),Z1517,Z2604,Z3776⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3944,(R u1 Z101 1),(R u1 Z101 1)⟩,Z929,Z1801,(R u120 Z2908 120)⟩,⟨⟨Z344,Z4028,Z344,Z344⟩,Z1102,(R Z2009 u111 111),Z3351⟩,⟨⟨Z555,Z4131,Z555,Z555⟩,(R (R Z1366 u28 28) u59 59),Z2335,Z3618⟩,⟨Z723,(R u32 Z1557 32),Z2650,Z3830⟩⟩,⟨⟨⟨Z149,Z3965,Z149,Z149⟩,Z971,Z1857,(R u122 (R u121 Z2981 121) 122)⟩,⟨⟨(R u1 Z420 1),Z4051,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1154,(R u120 Z2056 120),Z3445⟩,⟨⟨(R (R (R Z591 u10 10) u28 28) u44 44),Z4160,(R (R (R Z591 u10 10) u28 28) u44 44),(R (R (R Z591 u10 10) u28 28) u44 44)⟩,Z1430,(R u112 Z2371 112),Z3661⟩,⟨Z777,Z1598,Z2683,Z3871⟩⟩,⟨⟨⟨Z177,Z3985,Z177,Z177⟩,Z1020,(R u101 Z1894 101),(R u64 Z3172 64)⟩,⟨⟨Z502,Z4084,Z502,Z502⟩,(R u32 Z1196 32),Z2205,Z3508⟩,⟨Z618,(R u85 Z1475 85),(R (R u112 (R Z2484 u111 111) 112) u128 128),Z3722⟩,⟨Z814,(R u101 (R u65 Z1692 65) 101),Z2753,Z3905⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3911,(R u1 Z9 1),(R u1 Z9 1)⟩,Z830,Z1727,(R u120 Z2791 120)⟩,⟨⟨Z183,Z3994,Z183,Z183⟩,Z1036,(R u37 Z1910 37),(R (R Z3208 u125 125) u128 128)⟩,⟨⟨Z515,Z4092,Z515,Z515⟩,Z1220,(R (R Z2221 u111 111) u123 123),Z3515⟩,⟨(R Z644 u5 5),(R u32 Z1501 32),Z2511,Z3746⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3930,(R u65 Z62 65),(R u65 Z62 65)⟩,Z904,Z1770,Z2849⟩,⟨⟨Z291,Z4015,Z291,Z291⟩,(R u85 Z1069 85),(R u37 Z1961 37),Z3321⟩,⟨⟨Z541,Z4116,Z541,Z541⟩,(R (R Z1313 u10 10) u58 58),(R u112 Z2268 112),Z3572⟩,⟨(R Z694 u10 10),Z1536,(R Z2620 u59 59),Z3786⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3950,(R u65 Z115 65),(R u65 Z115 65)⟩,Z944,Z1815,(R u57 Z2925 57)⟩,⟨⟨Z375,Z4036,Z375,Z375⟩,(R u85 Z1109 85),Z2044,Z3375⟩,⟨⟨Z560,Z4145,Z560,Z560⟩,Z1384,(R Z2353 u48 48),Z3637⟩,⟨Z751,(R u32 Z1562 32),Z2661,Z3854⟩⟩,⟨⟨⟨Z158,Z3971,Z158,Z158⟩,Z988,Z1868,(R u122 Z3094 122)⟩,⟨⟨(R (R Z455 u89 89) u105 105),Z4057,(R (R Z455 u89 89) u105 105),(R (R Z455 u89 89) u105 105)⟩,(R u85 Z1167 85),(R (R (R (R Z2141 u10 10) u41 41) u44 44) u58 58),Z3458⟩,⟨Z600,(R Z1441 u96 96),Z2399,Z3670⟩,⟨(R u32 Z783 32),(R u64 (R u32 Z1610 32) 64),(R u120 Z2690 120),Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3917,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 (R u1 Z849 1) 21),Z1735,(R u120 Z2795 120)⟩,⟨⟨Z187,Z3998,Z187,Z187⟩,Z1040,(R u101 Z1932 101),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨Z519,Z4100,Z519,Z519⟩,(R Z1229 u96 96),(R u112 Z2254 112),Z3525⟩,⟨Z651,Z1507,Z2560,Z3752⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3937,(R u65 Z68 65),(R u65 Z68 65)⟩,Z921,Z1782,(R u120 Z2889 120)⟩,⟨⟨(R Z298 u69 69),Z4020,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u21 Z1079 21),(R u37 Z1972 37),Z3327⟩,⟨⟨Z545,Z4121,Z545,Z545⟩,(R Z1335 u89 89),(R u37 Z2278 37),Z3579⟩,⟨Z704,(R Z1548 u96 96),(R (R Z2641 u113 113) u123 123),Z3792⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3955,(R u65 Z125 65),(R u65 Z125 65)⟩,Z956,Z1828,(R u122 (R u121 Z2974 121) 122)⟩,⟨⟨Z400,Z4040,Z400,Z400⟩,Z1128,(R u112 Z2048 112),Z3408⟩,⟨⟨Z565,Z4151,Z565,Z565⟩,(R (R Z1391 u89 89) u123 123),Z2362,Z3651⟩,⟨Z762,Z1571,(R u120 Z2674 120),Z3861⟩⟩,⟨⟨⟨Z163,Z3978,Z163,Z163⟩,Z1001,(R u37 Z1879 37),(R u57 Z3112 57)⟩,⟨⟨Z491,Z4063,Z491,Z491⟩,(R u85 Z1171 85),(R Z2165 u105 105),Z3491⟩,⟨Z606,(R Z1446 u96 96),(R Z2406 u48 48),Z3710⟩,⟨(R u32 Z791 32),(R u64 (R u32 Z1622 32) 64),Z2697,Z3896⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3921,(R u65 Z27 65),(R u65 Z27 65)⟩,Z894,Z1753,Z2824⟩,⟨⟨Z261,Z4004,Z261,Z261⟩,(R u21 Z1050 21),(R u101 Z1937 101),(R u64 Z3265 64)⟩,⟨⟨Z525,Z4104,Z525,Z525⟩,(R u57 Z1248 57),Z2258,Z3559⟩,⟨(R Z665 u69 69),(R u32 Z1514 32),(R Z2567 u58 58),Z3773⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3941,(R u1 Z90 1),(R u1 Z90 1)⟩,Z925,Z1797,(R u120 Z2901 120)⟩,⟨⟨Z333,Z4024,Z333,Z333⟩,(R u21 Z1083 21),(R u101 Z1996 101),Z3339⟩,⟨⟨Z550,Z4126,Z550,Z550⟩,(R (R Z1363 u28 28) u59 59),(R u101 Z2311 101),Z3615⟩,⟨Z719,Z1553,(R Z2645 u123 123),Z3820⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3962,(R u65 Z129 65),(R u65 Z129 65)⟩,Z962,(R Z1843 u44 44),(R u122 (R u121 Z2978 121) 122)⟩,⟨⟨Z404,Z4047,Z404,Z404⟩,(R u21 Z1140 21),(R u120 Z2053 120),Z3436⟩,⟨⟨(R (R (R Z588 u10 10) u28 28) u44 44),Z4157,(R (R (R Z588 u10 10) u28 28) u44 44),(R (R (R Z588 u10 10) u28 28) u44 44)⟩,Z1424,(R u112 Z2368 112),Z3656⟩,⟨(R Z773 u111 111),Z1595,(R u120 Z2680 120),Z3866⟩⟩,⟨⟨⟨Z174,Z3982,Z174,Z174⟩,(R Z1014 u28 28),(R u101 Z1889 101),Z3158⟩,⟨⟨Z499,Z4081,Z499,Z499⟩,(R u32 Z1190 32),(R (R (R Z2193 u41 41) u44 44) u59 59),Z3501⟩,⟨Z615,(R u21 Z1458 21),(R u112 Z2479 112),Z3716⟩,⟨(R u112 Z807 112),(R u37 (R u1 Z1666 1) 37),(R u37 (R u21 Z2720 21) 37),Z3901⟩⟩⟩,⟨⟨⟨⟨Z35,Z3926,Z35,Z35⟩,Z899,Z1761,(R u120 Z2838 120)⟩,⟨⟨Z284,Z4011,Z284,Z284⟩,(R u85 Z1061 85),Z1957,(R u64 (R (R Z3285 u48 48) u56 56) 64)⟩,⟨⟨Z532,Z4111,Z532,Z532⟩,Z1288,(R u112 Z2262 112),Z3566⟩,⟨(R Z670 u69 69),Z1518,(R Z2615 u59 59),Z3780⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3945,(R u1 Z102 1),(R u1 Z102 1)⟩,Z934,Z1808,(R (R u120 Z2909 120) u128 128)⟩,⟨⟨(R Z349 u69 69),Z4031,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1103 85),Z2011,Z3352⟩,⟨⟨Z556,Z4132,Z556,Z556⟩,(R Z1367 u59 59),Z2336,Z3619⟩,⟨Z724,(R u32 Z1558 32),Z2651,Z3833⟩⟩,⟨⟨⟨Z150,Z3967,Z150,Z150⟩,Z972,Z1864,(R u122 (R u121 Z2982 121) 122)⟩,⟨⟨(R (R Z429 u10 10) u41 41),Z4052,(R (R Z429 u10 10) u41 41),(R (R Z429 u10 10) u41 41)⟩,(R u85 Z1156 85),(R u120 (R u112 Z2057 112) 120),Z3449⟩,⟨⟨Z592,Z4161,Z592,Z592⟩,Z1434,Z2375,Z3663⟩,⟨Z778,Z1599,(R u120 Z2684 120),Z3872⟩⟩,⟨⟨⟨Z178,Z3986,Z178,Z178⟩,Z1023,(R u101 Z1895 101),(R u64 Z3174 64)⟩,⟨⟨Z507,Z4087,Z507,Z507⟩,(R u32 Z1199 32),(R (R (R Z2217 u105 105) u111 111) u123 123),Z3509⟩,⟨Z619,(R u85 Z1481 85),(R (R u112 (R Z2485 u111 111) 112) u128 128),Z3724⟩,⟨(R u112 Z816 112),(R u101 (R u65 Z1698 65) 101),Z2770,Z3906⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3912,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 (R u1 Z836 1) 21),Z1729,(R u120 Z2792 120)⟩,⟨⟨Z184,Z3995,Z184,Z184⟩,Z1037,(R u37 Z1911 37),Z3211⟩,⟨⟨Z516,Z4097,Z516,Z516⟩,(R u120 Z1221 120),(R (R (R Z2222 u105 105) u111 111) u123 123),Z3517⟩,⟨Z645,(R u32 Z1503 32),Z2541,Z3747⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3932,(R u65 Z63 65),(R u65 Z63 65)⟩,Z906,Z1771,Z2850⟩,⟨⟨Z293,Z4016,Z293,Z293⟩,(R u85 (R Z1075 u69 69) 85),(R u37 Z1969 37),Z3322⟩,⟨⟨Z542,Z4117,Z542,Z542⟩,(R (R (R Z1314 u10 10) u28 28) u58 58),Z2269,Z3574⟩,⟨(R Z697 u10 10),Z1543,Z2626,Z3787⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3951,(R u65 Z116 65),(R u65 Z116 65)⟩,Z945,Z1817,(R u57 Z2927 57)⟩,⟨⟨Z378,Z4037,Z378,Z378⟩,(R u85 Z1110 85),(R u120 (R u112 Z2045 112) 120),Z3395⟩,⟨⟨Z561,Z4146,Z561,Z561⟩,(R Z1388 u89 89),(R u112 Z2356 112),Z3642⟩,⟨Z753,(R u32 Z1563 32),Z2662,Z3858⟩⟩,⟨⟨⟨Z159,Z3973,Z159,Z159⟩,Z989,Z1869,(R (R Z3103 u123 123) u128 128)⟩,⟨⟨Z486,Z4058,Z486,Z486⟩,(R u85 Z1168 85),(R (R (R Z2142 u10 10) u41 41) u58 58),Z3462⟩,⟨Z601,(R Z1442 u96 96),Z2400,Z3689⟩,⟨(R u32 Z785 32),(R u64 (R u32 Z1616 32) 64),(R u120 Z2691 120),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3918,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 (R u65 Z862 65) 85),Z1749,Z2804⟩,⟨⟨Z191,Z4001,Z191,Z191⟩,Z1041,(R u101 Z1933 101),(R (R (R (R Z3260 u111 111) u123 123) u125 125) u128 128)⟩,⟨⟨Z520,Z4101,Z520,Z520⟩,(R u57 Z1239 57),(R u112 Z2255 112),Z3531⟩,⟨Z654,(R u32 Z1511 32),(R Z2562 u58 58),Z3756⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3938,(R u65 Z70 65),(R u65 Z70 65)⟩,Z922,Z1785,(R u120 Z2891 120)⟩,⟨⟨Z300,Z4021,Z300,Z300⟩,(R u21 Z1080 21),(R u37 Z1973 37),Z3328⟩,⟨⟨Z546,Z4122,Z546,Z546⟩,Z1341,(R u37 Z2284 37),Z3603⟩,⟨Z705,(R Z1549 u96 96),(R (R Z2642 u113 113) u123 123),Z3810⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3958,(R u65 Z126 65),(R u65 Z126 65)⟩,Z957,(R Z1839 u44 44),(R u122 (R u121 Z2975 121) 122)⟩,⟨⟨Z401,Z4042,Z401,Z401⟩,(R u21 Z1130 21),(R u120 Z2049 120),Z3427⟩,⟨⟨Z570,Z4152,Z570,Z570⟩,(R (R Z1393 u89 89) u123 123),Z2365,Z3652⟩,⟨Z764,Z1572,Z2677,Z3862⟩⟩,⟨⟨⟨Z164,Z3979,Z164,Z164⟩,(R Z1010 u28 28),(R u37 Z1880 37),(R u57 Z3117 57)⟩,⟨⟨Z496,Z4064,Z496,Z496⟩,Z1182,Z2170,Z3495⟩,⟨Z607,Z1447,(R u112 Z2472 112),Z3712⟩,⟨(R u32 Z794 32),(R u64 (R u32 Z1626 32) 64),(R u37 (R u21 Z2710 21) 37),Z3897⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3922,(R u65 Z31 65),(R u65 Z31 65)⟩,Z896,Z1754,Z2825⟩,⟨⟨Z262,Z4006,Z262,Z262⟩,(R u21 Z1057 21),(R u101 Z1938 101),(R u64 (R u32 Z3268 32) 64)⟩,⟨⟨Z528,Z4106,Z528,Z528⟩,(R u57 Z1251 57),Z2259,Z3560⟩,⟨(R Z666 u69 69),(R u32 Z1515 32),(R Z2590 u113 113),Z3774⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3942,(R u1 Z91 1),(R u1 Z91 1)⟩,Z926,Z1799,(R (R u120 Z2906 120) u128 128)⟩,⟨⟨Z334,Z4026,Z334,Z334⟩,(R u21 Z1085 21),(R u101 Z1997 101),Z3340⟩,⟨⟨Z551,Z4128,Z551,Z551⟩,(R (R Z1364 u28 28) u59 59),(R (R (R Z2325 u105 105) u111 111) u125 125),Z3616⟩,⟨Z720,(R u32 Z1554 32),Z2647,Z3823⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3963,(R u65 Z130 65),(R u65 Z130 65)⟩,Z967,(R Z1844 u44 44),(R u122 (R u121 Z2979 121) 122)⟩,⟨⟨Z405,Z4048,Z405,Z405⟩,(R u21 Z1142 21),(R u120 (R u112 Z2054 112) 120),Z3437⟩,⟨⟨(R (R (R Z589 u10 10) u28 28) u44 44),Z4158,(R (R (R Z589 u10 10) u28 28) u44 44),(R (R (R Z589 u10 10) u28 28) u44 44)⟩,Z1428,(R u112 Z2369 112),Z3658⟩,⟨(R Z774 u111 111),Z1596,Z2681,Z3868⟩⟩,⟨⟨⟨Z175,Z3983,Z175,Z175⟩,(R Z1015 u28 28),(R u101 Z1890 101),(R u64 Z3161 64)⟩,⟨⟨Z500,Z4082,Z500,Z500⟩,(R u32 Z1193 32),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3505⟩,⟨Z616,(R u21 Z1461 21),(R (R u112 (R Z2482 u111 111) 112) u128 128),Z3718⟩,⟨(R u112 Z810 112),(R u37 (R u1 Z1672 1) 37),(R u101 (R u85 Z2736 85) 101),Z3902⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3927,(R u1 Z38 1),(R u1 Z38 1)⟩,Z901,Z1762,(R u120 Z2839 120)⟩,⟨⟨Z285,Z4012,Z285,Z285⟩,(R u85 Z1062 85),Z1958,Z3317⟩,⟨⟨Z533,Z4112,Z533,Z533⟩,(R (R Z1310 u28 28) u58 58),Z2263,Z3568⟩,⟨Z671,Z1519,(R Z2616 u59 59),Z3782⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3947,(R u1 Z103 1),(R u1 Z103 1)⟩,Z936,Z1809,(R (R u120 Z2910 120) u128 128)⟩,⟨⟨(R Z352 u69 69),Z4032,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 Z1104 85),(R (R Z2032 u48 48) u56 56),Z3353⟩,⟨⟨Z557,Z4141,Z557,Z557⟩,Z1372,Z2346,Z3620⟩,⟨Z737,(R u32 Z1559 32),Z2655,Z3835⟩⟩,⟨⟨⟨Z152,Z3968,Z152,Z152⟩,Z980,Z1865,Z3052⟩,⟨⟨(R u65 Z434 65),Z4053,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u85 Z1157 85),Z2117,Z3451⟩,⟨⟨Z595,Z4165,Z595,Z595⟩,Z1435,Z2380,Z3665⟩,⟨Z779,(R Z1600 u96 96),(R u120 Z2685 120),Z3874⟩⟩,⟨⟨⟨Z180,Z3991,Z180,Z180⟩,Z1024,(R u101 Z1896 101),Z3178⟩,⟨⟨Z510,Z4088,Z510,Z510⟩,Z1214,(R (R Z2218 u105 105) u111 111),Z3510⟩,⟨Z621,(R u85 Z1487 85),(R (R u112 (R Z2486 u111 111) 112) u128 128),Z3733⟩,⟨(R u112 Z818 112),Z1712,Z2771,Z3907⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3915,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 (R u1 Z842 1) 21),Z1732,(R u120 Z2793 120)⟩,⟨⟨Z185,Z3996,Z185,Z185⟩,Z1038,(R u37 Z1913 37),(R Z3237 u59 59)⟩,⟨⟨Z517,Z4098,Z517,Z517⟩,(R u120 Z1224 120),(R u112 Z2250 112),Z3521⟩,⟨Z647,(R u32 Z1504 32),Z2551,Z3749⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3933,(R u65 Z64 65),(R u65 Z64 65)⟩,Z908,Z1773,Z2858⟩,⟨⟨(R Z296 u69 69),Z4017,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1076,(R u37 Z1970 37),Z3323⟩,⟨⟨Z543,Z4118,Z543,Z543⟩,(R u122 Z1333 122),Z2273,Z3577⟩,⟨Z700,Z1546,Z2630,Z3789⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3953,(R u65 Z117 65),(R u65 Z117 65)⟩,Z946,Z1818,(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59)⟩,⟨⟨Z386,Z4038,Z386,Z386⟩,(R u85 Z1111 85),(R u112 Z2046 112),Z3399⟩,⟨⟨Z562,Z4147,Z562,Z562⟩,(R (R Z1389 u89 89) u123 123),(R u112 Z2358 112),Z3644⟩,⟨Z756,Z1565,Z2663,Z3859⟩⟩,⟨⟨⟨Z160,Z3974,Z160,Z160⟩,Z990,Z1870,(R u57 Z3106 57)⟩,⟨⟨Z488,Z4059,Z488,Z488⟩,(R u85 Z1169 85),(R (R (R Z2143 u10 10) u44 44) u58 58),Z3467⟩,⟨Z602,(R Z1443 u96 96),Z2401,Z3707⟩,⟨Z788,(R u32 Z1620 32),(R u120 Z2692 120),Z3889⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3919,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 (R u65 Z868 65) 85),Z1751,Z2806⟩,⟨⟨Z247,Z4002,Z247,Z247⟩,(R u21 Z1044 21),(R u101 Z1934 101),(R (R (R Z3261 u111 111) u125 125) u128 128)⟩,⟨⟨Z521,Z4102,Z521,Z521⟩,(R u57 Z1242 57),(R u112 Z2256 112),Z3539⟩,⟨Z657,(R u32 Z1512 32),(R Z2563 u58 58),Z3763⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3939,(R u65 Z71 65),(R u65 Z71 65)⟩,Z923,Z1788,(R u120 Z2892 120)⟩,⟨⟨Z320,Z4022,Z320,Z320⟩,(R u21 Z1081 21),(R u101 Z1985 101),Z3331⟩,⟨⟨Z547,Z4123,Z547,Z547⟩,Z1353,(R u37 Z2291 37),Z3613⟩,⟨Z711,(R Z1550 u96 96),(R Z2643 u113 113),Z3816⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3959,(R u65 Z127 65),(R u65 Z127 65)⟩,Z959,(R Z1840 u44 44),(R u122 (R u121 Z2976 121) 122)⟩,⟨⟨Z402,Z4043,Z402,Z402⟩,(R u21 Z1132 21),(R u120 (R u112 Z2051 112) 120),Z3432⟩,⟨⟨(R (R Z586 u10 10) u28 28),Z4153,(R (R Z586 u10 10) u28 28),(R (R Z586 u10 10) u28 28)⟩,Z1422,(R u112 Z2366 112),Z3653⟩,⟨Z767,Z1591,(R u120 Z2678 120),Z3863⟩⟩,⟨⟨⟨Z165,Z3980,Z165,Z165⟩,(R Z1011 u28 28),(R u37 Z1885 37),(R u57 Z3124 57)⟩,⟨⟨Z497,Z4079,Z497,Z497⟩,(R u32 Z1187 32),Z2188,Z3498⟩,⟨Z612,(R u21 Z1452 21),(R u112 Z2474 112),Z3713⟩,⟨Z804,(R u32 (R Z1627 u28 28) 32),(R u37 (R u21 Z2716 21) 37),Z3899⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3923,(R u65 Z32 65),(R u65 Z32 65)⟩,Z897,Z1759,(R Z2830 u56 56)⟩,⟨⟨(R Z270 u5 5),Z4007,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1939 101),(R u64 (R u32 Z3271 32) 64)⟩,⟨⟨Z530,Z4107,Z530,Z530⟩,(R u57 Z1254 57),(R u112 Z2260 112),Z3563⟩,⟨(R Z668 u69 69),(R u32 Z1516 32),Z2594,Z3775⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3943,(R u1 Z92 1),(R u1 Z92 1)⟩,Z928,Z1800,(R (R u120 Z2907 120) u128 128)⟩,⟨⟨Z335,Z4027,Z335,Z335⟩,(R u21 Z1086 21),(R u101 Z2000 101),Z3341⟩,⟨⟨Z554,Z4130,Z554,Z554⟩,(R (R Z1365 u28 28) u59 59),Z2329,Z3617⟩,⟨Z721,(R u32 Z1556 32),Z2649,Z3825⟩⟩,⟨⟨⟨Z141,Z3964,Z141,Z141⟩,Z970,Z1850,(R u122 (R u121 Z2980 121) 122)⟩,⟨⟨Z406,Z4049,Z406,Z406⟩,(R u21 Z1144 21),(R u112 Z2055 112),Z3439⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z4159,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,Z1429,(R u112 Z2370 112),Z3660⟩,⟨(R Z775 u111 111),Z1597,Z2682,Z3870⟩⟩,⟨⟨⟨Z176,Z3984,Z176,Z176⟩,Z1018,(R u101 Z1891 101),Z3166⟩,⟨⟨Z501,Z4083,Z501,Z501⟩,Z1194,(R (R Z2196 u41 41) u59 59),Z3506⟩,⟨Z617,(R u21 Z1462 21),(R u112 (R Z2483 u111 111) 112),Z3721⟩,⟨(R u112 Z812 112),(R u37 (R u1 Z1678 1) 37),(R u101 (R u85 Z2742 85) 101),Z3904⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3928,(R u1 Z39 1),(R u1 Z39 1)⟩,Z902,Z1763,(R u120 Z2840 120)⟩,⟨⟨Z287,Z4013,Z287,Z287⟩,(R u85 Z1065 85),(R u37 Z1959 37),Z3318⟩,⟨⟨Z538,Z4113,Z538,Z538⟩,(R (R (R Z1311 u10 10) u28 28) u58 58),(R u112 Z2266 112),Z3569⟩,⟨Z681,Z1525,(R Z2618 u59 59),Z3783⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3948,(R u1 Z104 1),(R u1 Z104 1)⟩,Z941,Z1813,(R (R u120 Z2911 120) u128 128)⟩,⟨⟨Z353,Z4033,Z353,Z353⟩,(R u85 Z1106 85),(R u112 Z2042 112),Z3359⟩,⟨⟨Z558,Z4142,Z558,Z558⟩,Z1373,Z2347,Z3632⟩,⟨Z743,(R u32 Z1560 32),Z2656,Z3840⟩⟩,⟨⟨⟨Z155,Z3969,Z155,Z155⟩,Z983,Z1866,(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59)⟩,⟨⟨(R u65 Z437 65),Z4054,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u85 Z1159 85),(R (R (R Z2138 u41 41) u44 44) u58 58),Z3454⟩,⟨⟨Z596,Z4166,Z596,Z596⟩,Z1436,Z2394,Z3666⟩,⟨(R u32 Z780 32),(R Z1603 u96 96),(R u120 Z2686 120),Z3875⟩⟩,⟨⟨⟨Z181,Z3992,Z181,Z181⟩,Z1025,(R u101 Z1898 101),(R Z3183 u58 58)⟩,⟨⟨Z512,Z4089,Z512,Z512⟩,(R u120 Z1215 120),(R (R (R Z2219 u105 105) u111 111) u123 123),Z3512⟩,⟨Z622,(R (R Z1496 u89 89) u125 125),(R (R u112 Z2487 112) u128 128),Z3742⟩,⟨(R u112 Z821 112),Z1723,(R Z2777 u56 56),Z3908⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
