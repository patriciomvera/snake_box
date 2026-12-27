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
private def s2751072 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 10469531676) (lf 57349) (lf 57349)) (lf 55528357437477) (lf 118210990497927) (lf 15906513073)) (node (node (lf 110512261111941) (lf 100067638165556) (lf 110512261111941) (lf 110512261111941)) (lf 1532067) (lf 7449731143) (lf 3457287)) (node (node (lf 17044108140563) (lf 15772450916) (lf 17044108140563) (lf 17044108140563)) (lf 12685058213) (lf 8255135771) (lf 3408193)) (node (lf 981886983952621714) (lf 4228341815) (lf 127558852591782) (lf 3285391))) (node (node (node (lf 303109) (lf 109961766567966) (lf 303109) (lf 303109)) (lf 8412526040113556504708) (lf 114912455598217) (lf 2072789)) (node (node (lf 918828892453707908) (lf 117659958689846) (lf 918828892453707908) (lf 918828892453707908)) (lf 15906218149) (lf 114912858284177) (lf 3244315)) (node (node (lf 100615582834835) (lf 139654889193596) (lf 100615582834835) (lf 100615582834835)) (lf 101167352037526) (lf 14832853149) (lf 3162443)) (node (lf 990895282853224588) (lf 105015642808479) (lf 128108608659625) (lf 3219847))) (node (node (node (lf 10134560903) (lf 1597603) (lf 10134560903) (lf 10134560903)) (lf 127005875364007) (lf 876635) (lf 8389615709)) (node (node (lf 82209907429036952849072136) (lf 15436636262) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 12819226791) (lf 52232641372183) (lf 3375401)) (node (lf 7895918115861830975622) (lf 4094124083) (lf 12913288357382577569822) (lf 3473751)) (node (lf 855771900802187414) (lf 581699) (lf 909419) (lf 13087408144))) (node (node (node (lf 22541666230281) (lf 16912449571) (lf 22541666230281) (lf 22541666230281)) (lf 6789194545579406164104) (lf 7315628109) (lf 8523849849)) (node (node (lf 3557007379) (lf 125358553464916) (lf 3557007379) (lf 3557007379)) (lf 11879702697) (lf 136903762043081) (lf 3309875)) (node (lf 7969822190145161576584) (lf 68723570860061) (lf 13134550210374361710628) (lf 3375461)) (node (lf 10805829785) (lf 7822338331541218279556) (lf 1957999) (lf 109961363914776)))) (node (node (node (node (lf 1204357) (lf 117658213859356) (lf 1204357) (lf 1204357)) (lf 55528357404677) (lf 7896134315035445444742) (lf 130857723101360)) (node (node (lf 110512261243017) (lf 116560312827956) (lf 110512261243017) (lf 110512261243017)) (lf 4094042157) (lf 16040730831) (lf 3244303)) (node (node (lf 30238650343447) (lf 15435915366) (lf 30238650343447) (lf 30238650343447)) (lf 30239992635415) (lf 1810525) (lf 3522881)) (node (lf 4093911069) (lf 8523341879) (lf 66527500755045) (lf 3391859))) (node (node (node (lf 13221568645) (lf 126454441230366) (lf 13221568645) (lf 13221568645)) (lf 30239321546759) (lf 7969930299079227113608) (lf 1745077)) (node (node (lf 25840603750407) (lf 136351656640566) (lf 25840603750407) (lf 25840603750407)) (lf 1433647) (lf 14027432137) (lf 3490079)) (node (lf 118208171548823) (lf 136901614297269) (lf 16980353237) (lf 3293515)) (node (lf 34636696838159) (lf 860289795624386718) (lf 136904835915977) (lf 3342715))) (node (node (node (lf 11208351879) (lf 14228414548) (lf 11208351879) (lf 11208351879)) (lf 8486322024707295297670) (lf 1794253) (lf 8389500989)) (node (node (lf 7674638247921714299016) (lf 16912449603) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 16040583343) (lf 1540282755446259734) (lf 3506473)) (node (lf 2214797335) (lf 3959840795) (lf 14765719760) (lf 3391835)) (node (lf 18144022470673) (lf 1613893) (lf 1958123) (lf 136349106503696))) (node (node (node (lf 79790579942186610048679940) (lf 98967321215016) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 8560118009301034123400) (lf 15906513101) (lf 3162371)) (node (node (lf 3557007385) (lf 136353669906516) (lf 3557007385) (lf 3557007385)) (lf 11879686289) (lf 16711885013) (lf 3506485)) (node (lf 50029859676187) (lf 4094009373) (lf 57731273252903) (lf 3506533)) (node (lf 10805813393) (lf 1630279) (lf 17114718439) (lf 126454038577176)))) (node (node (node (node (lf 1335431) (lf 136349911810076) (lf 1335431) (lf 1335431)) (lf 99517413531813) (lf 1646665) (lf 1007667)) (node (node (lf 9887797121270329483268) (lf 12080472116) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 7315234853) (lf 16040714383) (lf 3227925)) (node (node (lf 47832447000599) (lf 16643981419) (lf 47832447000599) (lf 47832447000599)) (lf 1396146124410372118) (lf 68725718556749) (lf 3227975)) (node (lf 85837127663781805736280076) (lf 69823216705591) (lf 66527500754985) (lf 3375481))) (node (node (node (lf 2617319431) (lf 139648580960286) (lf 2617319431) (lf 2617319431)) (lf 56628540137479) (lf 8560262142083443753096) (lf 16711884985)) (node (node (lf 96217938927759) (lf 13423370312) (lf 96217938927759) (lf 96217938927759)) (lf 4228243495) (lf 14027399313) (lf 3227941)) (node (lf 100615985488019) (lf 101716973658265) (lf 16980353181) (lf 3211601)) (node (lf 86441664369572614550765582) (lf 4228259873) (lf 15638241449) (lf 3383707))) (node (node (node (lf 13356032135) (lf 15302156388) (lf 13356032135) (lf 13356032135)) (lf 10920940892388331929636) (lf 1794243) (lf 2089087)) (node (node (lf 1204243) (lf 116561655005256) (lf 1204243) (lf 1204243)) (lf 26941189333009) (lf 14497276054) (lf 3260715)) (node (lf 88520954929289) (lf 12685107355) (lf 14497218720) (lf 3211615)) (node (lf 2214846481) (lf 46734143692805) (lf 13429788191944845393964) (lf 86871619387416))) (node (node (node (lf 110510650499207) (lf 109962437656616) (lf 110510650499207) (lf 110510650499207)) (lf 876589) (lf 15906611405) (lf 3252619)) (node (node (lf 5704687641) (lf 126458199326806) (lf 5704687641) (lf 5704687641)) (lf 3959873587) (lf 16711884953) (lf 3473719)) (node (lf 102815008792731) (lf 103916399665309) (lf 13208337187768711561254) (lf 3457383)) (node (lf 303139) (lf 47833655336967) (lf 17114718383) (lf 138548666662936)))) (node (node (node (node (lf 873787397950718084) (lf 92369580261406) (lf 873787397950718084) (lf 873787397950718084)) (lf 125906229469349) (lf 12101532526851584983048) (lf 2040037)) (node (node (lf 95118293082253) (lf 12214362166) (lf 95118293082253) (lf 95118293082253)) (lf 12685025453) (lf 44535388905489) (lf 3408153)) (node (node (lf 47832447049751) (lf 17046683755) (lf 47832447049751) (lf 47832447049751)) (lf 105015777091735) (lf 12839492372788972978204) (lf 3424585)) (node (lf 846764701413228684) (lf 96114251522628260181950494) (lf 57731139051561) (lf 3473785))) (node (node (node (lf 4764917767) (lf 12080930868) (lf 4764917767) (lf 4764917767)) (lf 127005338443943) (lf 647235) (lf 8389615675)) (node (node (lf 927837191354310790) (lf 14362894422) (lf 927837191354310790) (lf 927837191354310790)) (lf 7449600047) (lf 6241820741) (lf 3211559)) (node (lf 118208171532423) (lf 833265998702641304) (lf 52232909938719) (lf 3473749)) (node (lf 87421577519247) (lf 401441) (lf 15638012073) (lf 86871082516496))) (node (node (node (lf 40133852209159) (lf 1335403) (lf 40133852209159) (lf 40133852209159)) (lf 92919941079177) (lf 6241787981) (lf 17114710206)) (node (node (lf 10335994003) (lf 136352864600136) (lf 10335994003) (lf 10335994003)) (lf 3288702993) (lf 14564384981) (lf 3522863)) (node (lf 828750302635278472) (lf 4094124085) (lf 1876069) (lf 3342687)) (node (lf 88521357631641) (lf 97926681079912863791333380) (lf 16980484301) (lf 98966247473176))) (node (node (node (lf 84122371432581) (lf 126455112319016) (lf 84122371432581) (lf 84122371432581)) (lf 1433773) (lf 5436465223) (lf 3350935)) (node (node (lf 5704687621) (lf 138552827412566) (lf 5704687621) (lf 5704687621)) (lf 4094074931) (lf 6376104027) (lf 3244349)) (node (lf 837756402579759250) (lf 139100905906333) (lf 131407143297191) (lf 3309933)) (node (lf 1351843) (lf 98531217785703672605851654) (lf 16040960177) (lf 10940022812))))) (node (node (node (node (node (lf 155655) (lf 13087506460) (lf 155655) (lf 155655)) (lf 55528894308389) (lf 127007083520135) (lf 130857723298000)) (node (node (lf 92919001391241) (lf 12080144436) (lf 92919001391241) (lf 92919001391241)) (lf 1053944579064430754) (lf 5302181903) (lf 3178761)) (node (node (lf 30238247673875) (lf 136354743648356) (lf 30238247673875) (lf 30238247673875)) (lf 103366442524836) (lf 12765696389844770185242) (lf 3440961)) (node (lf 1286173) (lf 4228341791) (lf 1071984270166769830) (lf 3342703))) (node (node (node (lf 565253) (lf 116558836432926) (lf 565253) (lf 565253)) (lf 1368103) (lf 128107132035209) (lf 2072757)) (node (node (lf 1171471) (lf 125356540198966) (lf 1171471) (lf 1171471)) (lf 12684992653) (lf 1712335) (lf 3277083)) (node (lf 118207768879251) (lf 104465886920854) (lf 121510733455517) (lf 3195211)) (node (lf 1302559) (lf 140200551833775) (lf 16712016103) (lf 3244411))) (node (node (node (lf 11208302727) (lf 13422362659) (lf 11208302727) (lf 11208302727)) (lf 127005338427527) (lf 12175328519692063703106) (lf 8389615677)) (node (node (lf 114908697059465) (lf 1925187) (lf 114908697059465) (lf 114908697059465)) (lf 11745419407) (lf 188022797295686) (lf 3408169)) (node (lf 7896026205551489900690) (lf 8254890043) (lf 14832836817) (lf 3490135)) (node (lf 855771900802187406) (lf 811075) (lf 876643) (lf 109960827043856))) (node (node (node (lf 40133852274697) (lf 16912769148) (lf 40133852274697) (lf 40133852274697)) (lf 8560118009301034123428) (lf 100344827939109294114897932) (lf 1040509)) (node (node (lf 5704491027) (lf 126458065109076) (lf 5704491027) (lf 5704491027)) (lf 11879702673) (lf 119311441666201) (lf 3375413)) (node (lf 972878685320454280) (lf 4094074925) (lf 13134568226422339960868) (lf 3391845)) (node (lf 10805829777) (lf 8412634141899923931268) (lf 13503584176538450182222) (lf 116558433779736)))) (node (node (node (node (lf 1335429) (lf 125354795368476) (lf 1335429) (lf 1335429)) (lf 88253503491431971867082756) (lf 8486430125394151096454) (lf 130857454665904)) (node (node (lf 7379454317793297612932) (lf 117659824472116) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 7315267629) (lf 14027448463) (lf 3522833)) (node (node (lf 47830836387863) (lf 136354877866086) (lf 47830836387863) (lf 47830836387863)) (lf 34638307581975) (lf 68725718605909) (lf 3547567)) (node (lf 6241394717) (lf 4228243487) (lf 57731273498697) (lf 3506547))) (node (node (node (lf 13221601413) (lf 10604077086) (lf 13221601413) (lf 13221601413)) (lf 56628540153895) (lf 8560226109437932765320) (lf 2039929)) (node (node (lf 9961593105864873598982) (lf 138550679928886) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 3288719399) (lf 1712333) (lf 3522847)) (node (lf 100615582834823) (lf 101717107875993) (lf 14832803997) (lf 3342667)) (node (lf 86440483642843358226989070) (lf 1144019321196298414) (lf 136904835915945) (lf 3375485))) (node (node (node (lf 13355835527) (lf 14362001443) (lf 13355835527) (lf 13355835527)) (lf 1384489) (lf 1695939) (lf 8389369917)) (node (node (lf 7674638256168252850316) (lf 16913031292) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 16040452239) (lf 119311441649815) (lf 3522857)) (node (lf 1677910025) (lf 8254873627) (lf 120960776274080) (lf 3178845)) (node (lf 2214846493) (lf 46734412161093) (lf 1941613) (lf 138548129792016))) (node (node (node (lf 79791760533807327459983364) (lf 100066832859176) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 8560118009301034107016) (lf 14832738501) (lf 3187075)) (node (node (lf 5704491033) (lf 138552693194836) (lf 5704491033) (lf 5704491033)) (lf 11879653521) (lf 14564368537) (lf 3522869)) (node (lf 10404369013426366930962) (lf 8389107757) (lf 56631493189671) (lf 3539301)) (node (lf 10805780625) (lf 47834058006599) (lf 16040911055) (lf 10201423896)))) (node (node (node (node (lf 1597575) (lf 138548935098396) (lf 1597575) (lf 1597575)) (lf 95119098552453) (lf 40136939708425) (lf 811059)) (node (node (lf 9887797121271134789636) (lf 136351522422836) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 7315365933) (lf 1071971074416623758) (lf 3211543)) (node (node (lf 47830836371475) (lf 16644923512) (lf 47830836371475) (lf 47830836371475)) (lf 1396149973036613654) (lf 51132995575837) (lf 3342663)) (node (lf 103914654638235) (lf 34638307647519) (lf 57731273269289) (lf 3408249))) (node (node (node (lf 4764803079) (lf 11274616867) (lf 4764803079) (lf 4764803079)) (lf 88859811084653856798556166) (lf 647245) (lf 136904768684216)) (node (node (lf 113810124972175) (lf 14227767363) (lf 113810124972175) (lf 113810124972175)) (lf 3154436111) (lf 14027399313) (lf 3260709)) (node (lf 118208171532435) (lf 136901614280873) (lf 139103053652125) (lf 3342673)) (node (lf 88521357615255) (lf 516145) (lf 128108474212521) (lf 3408255))) (node (node (node (lf 1122313) (lf 15435874339) (lf 1122313) (lf 1122313)) (lf 10920940888539839889416) (lf 1053962173398220994) (lf 8523833439)) (node (node (lf 188435) (lf 117661166649416) (lf 188435) (lf 188435)) (lf 3288719377) (lf 118761685827734) (lf 3309867)) (node (lf 101715631349911) (lf 12819325083) (lf 120960776274080) (lf 3277151)) (node (lf 2214830105) (lf 55531042086981) (lf 16980484325) (lf 10200834072))) (node (node (node (lf 92919001325703) (lf 116559507521576) (lf 92919001325703) (lf 92919001325703)) (lf 483375) (lf 15906480269) (lf 3260675)) (node (node (lf 3557007365) (lf 14362173526) (lf 3557007365) (lf 3557007365)) (lf 3691405331) (lf 136903761928345) (lf 3506487)) (node (lf 120407194837147) (lf 139100906021021) (lf 13208364209916567142438) (lf 3506535)) (node (lf 319523) (lf 56629748359175) (lf 140203773452495) (lf 139648178307096)))) (node (node (node (node (lf 1089541) (lf 98966650126366) (lf 1089541) (lf 1089541)) (lf 125905424130181) (lf 12101532530700077023240) (lf 2040021)) (node (node (lf 112710479126669) (lf 13087719478) (lf 112710479126669) (lf 112710479126669)) (lf 15906250925) (lf 1513254010252525584) (lf 3473689)) (node (node (lf 47832446984199) (lf 17047576702) (lf 47832446984199) (lf 47832446984199)) (lf 105015642742935) (lf 105181121517887267174711324) (lf 3457353)) (node (lf 990879889489084556) (lf 105015911309471) (lf 66527500509225) (lf 3506553))) (node (node (node (lf 4765048839) (lf 12214255651) (lf 4765048839) (lf 4765048839)) (lf 100616656707719) (lf 745551) (lf 8255135803)) (node (node (lf 26939175854089) (lf 15301640259) (lf 26939175854089) (lf 26939175854089)) (lf 91277957943850287122137102) (lf 186923151433796) (lf 3227943)) (node (lf 118209782210711) (lf 1116994424628740264) (lf 69825364418639) (lf 3490133)) (node (lf 105014032031887) (lf 1441185969645944864) (lf 136904835670185) (lf 10939924496))) (node (node (node (lf 40134925950983) (lf 1925283) (lf 40134925950983) (lf 40134925950983)) (lf 101716705222823) (lf 6241755205) (lf 2089150)) (node (node (lf 1946361875) (lf 138551887888456) (lf 1946361875) (lf 1946361875)) (lf 3288670225) (lf 14564384969) (lf 3211569)) (node (lf 972865490711134344) (lf 4094124061) (lf 55531981545509) (lf 3514795)) (node (lf 88521357631633) (lf 117111478853765) (lf 16980484269) (lf 100065759117336))) (node (node (node (lf 110510650499205) (lf 136350717116456) (lf 110510650499205) (lf 110510650499205)) (lf 1532077) (lf 6376005711) (lf 3416479)) (node (node (lf 10182836931263069306884) (lf 139652339056726) (lf 10182836931263069306884) (lf 10182836931263069306884)) (lf 3557187621) (lf 8255152219) (lf 3211583)) (node (lf 981871590655615122) (lf 1135011022429913260) (lf 130857454854342) (lf 3342701)) (node (lf 1368227) (lf 118211393167559) (lf 16040927441) (lf 92369446043676))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 109961632350236) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 55528088969221) (lf 127008023109831) (lf 130857723297968)) (node (node (lf 110511187435657) (lf 13087703092) (lf 110511187435657) (lf 110511187435657)) (lf 1417261) (lf 7449862223) (lf 3211529)) (node (node (lf 47830433718291) (lf 138553766936676) (lf 47830433718291) (lf 47830433718291)) (lf 1499191) (lf 14832853147) (lf 3473729)) (node (lf 4093878299) (lf 4228309039) (lf 130857387475110) (lf 3482023))) (node (node (node (lf 9463472261) (lf 117658348077086) (lf 9463472261) (lf 9463472261)) (lf 30239724216359) (lf 128107668906121) (lf 1876181)) (node (node (lf 17043571204103) (lf 126456051843126) (lf 17043571204103) (lf 17043571204103)) (lf 15906349229) (lf 14027448465) (lf 3522845)) (node (lf 87421443301511) (lf 101717107974313) (lf 139103053766813) (lf 3244363)) (node (lf 52231030448159) (lf 140200551833759) (lf 15638257865) (lf 3277179))) (node (node (node (lf 13355786375) (lf 13423108168) (lf 13355786375) (lf 13355786375)) (lf 6715398561535624495238) (lf 1695949) (lf 68727732019293)) (node (node (lf 6493974569610265067656) (lf 16643981379) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 16040452263) (lf 188022797295638) (lf 3424553)) (node (lf 7896026205551489900678) (lf 4228341811) (lf 14832771233) (lf 3539287)) (node (lf 855771900802154638) (lf 1614019) (lf 1007723) (lf 116557896908816))) (node (node (node (lf 40134926016521) (lf 17046683683) (lf 40134926016521) (lf 40134926016521)) (lf 8560081976655523119240) (lf 14027432133) (lf 1040505)) (node (node (lf 5704687635) (lf 14227955796) (lf 5704687635) (lf 5704687635)) (lf 97318390276241) (lf 136903762043033) (lf 3391797)) (node (lf 17044376608787) (lf 4094074909) (lf 1062977070777794724) (lf 3424613)) (node (lf 88521223381137) (lf 8412670170696942895236) (lf 13503516619794991923246) (lf 117657945423896)))) (node (node (node (node (lf 1597573) (lf 126454307012636) (lf 1597573) (lf 1597573)) (lf 88255274378863047984037892) (lf 8486466154191170060422) (lf 129757943038128)) (node (node (lf 24740957921293) (lf 125356405981236) (lf 24740957921293) (lf 24740957921293)) (lf 4094009381) (lf 16040714439) (lf 3178773)) (node (node (lf 30238247673863) (lf 138553901154406) (lf 30238247673863) (lf 30238247673863)) (lf 1396149973036711974) (lf 51133398294557) (lf 3178821)) (node (lf 6241361933) (lf 8523341855) (lf 57731273498665) (lf 3539315))) (node (node (node (lf 13221798021) (lf 136350046027806) (lf 13221798021) (lf 13221798021)) (lf 56627600613383) (lf 8560262138234951729288) (lf 25233924200)) (node (node (lf 87420906365063) (lf 139650191573046) (lf 87420906365063) (lf 87420906365063)) (lf 4228259887) (lf 14027432081) (lf 3178789)) (node (lf 118207768879239) (lf 136901614297257) (lf 16980353229) (lf 3391821)) (node (lf 86441664369572614550798358) (lf 1144019321196232862) (lf 16712016101) (lf 3391869))) (node (node (node (lf 11208417415) (lf 14362632278) (lf 11208417415) (lf 11208417415)) (lf 26940786663461) (lf 1794255) (lf 14020088513050138345532)) (node (node (lf 7674638256168252850312) (lf 17046683715) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1450033) (lf 14497276102) (lf 3162411)) (node (lf 2214797321) (lf 94905178124558541550665754) (lf 14765719712) (lf 3277149)) (node (lf 18144022437905) (lf 55530505183301) (lf 68726792429645) (lf 139647641436176))) (node (node (node (lf 79791760605864921497911300) (lf 11274838056) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 385069) (lf 15906480325) (lf 3195139)) (node (node (lf 3556974597) (lf 139652204838996) (lf 3556974597) (lf 3556974597)) (lf 3691421747) (lf 16711885001) (lf 3359031)) (node (lf 10404369013426501148690) (lf 8389107741) (lf 13208364209916567371846) (lf 3359079)) (node (lf 725166411895472272) (lf 56630151028807) (lf 16040911023) (lf 15771828248)))) (node (node (node (node (lf 1335443) (lf 139648446742556) (lf 1335443) (lf 1335443)) (lf 125905692598437) (lf 12101532530700077023300) (lf 203417839222834)) (node (node (lf 86321394720901) (lf 138550545711156) (lf 86321394720901) (lf 86321394720901)) (lf 90673421238059478307602444) (lf 1712209) (lf 3277079)) (node (node (lf 47832446984211) (lf 16912449643) (lf 47832446984211) (lf 47832446984211)) (lf 11437260579116744491030) (lf 68725718556701) (lf 3375433)) (node (lf 121506840682651) (lf 69823216672815) (lf 66527500738633) (lf 3424633))) (node (node (node (lf 4764852231) (lf 11275624488) (lf 4764852231) (lf 4764852231)) (lf 88859811120685952352403462) (lf 745549) (lf 8523849851)) (node (node (lf 113810124955783) (lf 14228676692) (lf 113810124955783) (lf 113810124955783)) (lf 7449468967) (lf 1712273) (lf 3309861)) (node (lf 118209782145171) (lf 136901614280857) (lf 9298154428528259072156) (lf 3375445)) (node (lf 105014166282395) (lf 499761) (lf 16712016073) (lf 83572547584016))) (node (node (node (lf 40133315338247) (lf 15436374118) (lf 40133315338247) (lf 40133315338247)) (lf 10920940892388331929608) (lf 1679437) (lf 14093884496544365527102)) (node (node (lf 417811) (lf 125357748158536) (lf 417811) (lf 417811)) (lf 3288703017) (lf 118761685827734) (lf 3391789)) (node (lf 119307280507017) (lf 104466222637210) (lf 6913040483) (lf 3293535)) (node (lf 2214830097) (lf 55531042021381) (lf 15906676941) (lf 10939990040))) (node (node (node (lf 110511187370119) (lf 117659019165736) (lf 110511187370119) (lf 110511187370119)) (lf 876603) (lf 8707854109071898083468) (lf 3293443)) (node (node (lf 5704491013) (lf 15772336214) (lf 5704491013) (lf 5704491013)) (lf 92484965266054652776169490) (lf 9150562459341049888920) (lf 3522871)) (node (lf 120407060603027) (lf 103915996946589) (lf 131407277777095) (lf 3539303)) (node (lf 417827) (lf 56630687948871) (lf 140203773452463) (lf 86871887822876)))) (node (node (node (node (lf 73733) (lf 10603749406) (lf 73733) (lf 73733)) (lf 99517413499013) (lf 12101532530700077006856) (lf 2039989)) (node (node (lf 112710479093893) (lf 109963377180726) (lf 112710479093893) (lf 112710479093893)) (lf 12684992677) (lf 14027448521) (lf 3490073)) (node (node (lf 84022336846697872777953286) (lf 138555109113976) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 104465954168998) (lf 14832853205) (lf 3490121)) (node (lf 990895282853224602) (lf 140200551866551) (lf 15638257893) (lf 3539321))) (node (node (node (lf 79187223900077411688054791) (lf 12215148598) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 127005875314855) (lf 876623) (lf 114248139091603012690067514)) (node (node (lf 82208726765350394861289480) (lf 15302418532) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 11879702695) (lf 120960776315076) (lf 3260711)) (node (lf 118209782145159) (lf 1116994424628641944) (lf 52232641437727) (lf 3359063)) (node (lf 105014031999119) (lf 1597507) (lf 9150634525732254580904) (lf 98965710602256))) (node (node (node (lf 13745036271621) (lf 16643981347) (lf 13745036271621) (lf 13745036271621)) (lf 128104447402121) (lf 7315497029) (lf 17114710206)) (node (node (lf 3556974611) (lf 139651399532616) (lf 3556974611) (lf 3556974611)) (lf 11215841098488869093392) (lf 16711885015) (lf 3309873)) (node (lf 972878685320454294) (lf 8389107771) (lf 13134568226422340206660) (lf 3309923)) (node (lf 10805829789) (lf 125907571875973) (lf 15906480301) (lf 10201096216))) (node (node (node (lf 92919001325701) (lf 138549740404776) (lf 92919001325701) (lf 92919001325701)) (lf 1433763) (lf 7449747535) (lf 3547567)) (node (node (lf 10182981046451145162756) (lf 126459138850916) (lf 10182981046451145162756) (lf 10182981046451145162756)) (lf 4094074917) (lf 6241869851) (lf 3350935)) (node (lf 981886983952629915) (lf 1135011022429847708) (lf 130857454854310) (lf 3211631)) (node (lf 1351717) (lf 127007486189767) (lf 16040927409) (lf 98966515908636))))) (node (node (node (node (node (lf 1106053) (lf 116558702215196) (lf 1106053) (lf 1106053)) (lf 55528894341157) (lf 118211393151111) (lf 1071986469257216176)) (node (node (lf 110512261177481) (lf 109963242962996) (lf 110512261177481) (lf 110512261177481)) (lf 3288703013) (lf 14027448519) (lf 3244301)) (node (node (lf 17044108140551) (lf 139653278580836) (lf 17044108140551) (lf 17044108140551)) (lf 34638307680279) (lf 14765744282) (lf 3506497)) (node (lf 6241361947) (lf 4228309023) (lf 1908841) (lf 3359091))) (node (node (node (lf 11074084997) (lf 125354929586206) (lf 11074084997) (lf 11074084997)) (lf 56628003282983) (lf 8560262142083443769540) (lf 1876149)) (node (node (lf 25840603766799) (lf 12214689846) (lf 25840603766799) (lf 25840603766799)) (lf 15906218125) (lf 14027448465) (lf 3440927)) (node (lf 100615985504407) (lf 101717107974297) (lf 14832804045) (lf 3260747)) (node (lf 34636696870935) (lf 140200551768223) (lf 15638257833) (lf 3309947))) (node (node (node (lf 10134610055) (lf 14227767331) (lf 10134610055) (lf 10134610055)) (lf 8486285992611741450374) (lf 1679555) (lf 8389501021)) (node (node (lf 7674566190327676371080) (lf 16644595832) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12819226767) (lf 188022327394326) (lf 3457321)) (node (lf 1253401) (lf 8254906427) (lf 14564335777) (lf 3359067)) (node (lf 1318945) (lf 1630403) (lf 1941739) (lf 117657408552976))) (node (node (node (lf 40134926082057) (lf 17046986878) (lf 40134926082057) (lf 40134926082057)) (lf 8560118005452542083208) (lf 14832771277) (lf 1024121)) (node (node (lf 1946361861) (lf 15772319828) (lf 1946361861) (lf 1946361861)) (lf 11879686313) (lf 14564368585) (lf 3473717)) (node (lf 32437673631771) (lf 8389107765) (lf 1892455) (lf 3457381)) (node (lf 10805813401) (lf 8412670172895966150788) (lf 13503584176538449985582) (lf 125354526933016)))) (node (node (node (node (lf 1204359) (lf 10469859356) (lf 1204359) (lf 1204359)) (lf 88255274414894044026257412) (lf 8486466157489704943750) (lf 1007715)) (node (node (lf 42333143965709) (lf 126455917625396) (lf 42333143965709) (lf 42333143965709)) (lf 3020201997) (lf 13893165199) (lf 3195157)) (node (node (lf 47830433718279) (lf 139653412798566) (lf 47830433718279) (lf 47830433718279)) (lf 1396149973036711958) (lf 68725718605853) (lf 3342661)) (node (lf 6241624093) (lf 34638576148511) (lf 66527500755017) (lf 3252619))) (node (node (node (lf 882795696314450053) (lf 138549069316126) (lf 882795696314450053) (lf 882795696314450053)) (lf 56628540203047) (lf 8560262142083443769480) (lf 16712016057)) (node (node (lf 113809185431687) (lf 13422362691) (lf 113809185431687) (lf 113809185431687)) (lf 7449485359) (lf 1712329) (lf 3195173)) (node (lf 118209782161559) (lf 136901614297241) (lf 14832738461) (lf 3178833)) (node (lf 86441664369572614550798350) (lf 516157) (lf 15638241481) (lf 3416479))) (node (node (node (lf 13355901063) (lf 15301640227) (lf 13355901063) (lf 13355901063)) (lf 22542605918217) (lf 1925327) (lf 139104060407996)) (node (node (lf 7674638256168252833928) (lf 17047249022) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3288719401) (lf 118761685827734) (lf 3244331)) (node (lf 1261025489527685128) (lf 12819341499) (lf 14765654176) (lf 3342685)) (node (lf 2214846489) (lf 55531042054213) (lf 68726792429613) (lf 85772107743256))) (node (node (node (lf 84122371432583) (lf 13087604776) (lf 84122371432583) (lf 84122371432583)) (lf 483373) (lf 13758931085) (lf 3227907)) (node (node (lf 5704458245) (lf 125358687682646) (lf 5704458245) (lf 5704458245)) (lf 3959857203) (lf 14564270233) (lf 3408183)) (node (lf 87421711769747) (lf 95509714816837451367415836) (lf 13208364209916567371814) (lf 3408231)) (node (lf 1335331) (lf 56630687899719) (lf 17114718415) (lf 136349643374616)))) (node (node (node (node (lf 1597587) (lf 10940039198) (lf 1597587) (lf 1597587)) (lf 99517145063557) (lf 12101424440460528091144) (lf 2072825)) (node (node (lf 95117487743109) (lf 139650057355316) (lf 95117487743109) (lf 95117487743109)) (lf 11879686309) (lf 44535523123217) (lf 3375385)) (node (node (lf 47830836371463) (lf 16913358972) (lf 47830836371463) (lf 47830836371463)) (lf 105015777091751) (lf 68725718491165) (lf 3408201)) (node (lf 103914386186381) (lf 69823216672799) (lf 66527500738601) (lf 3449251))) (node (node (node (lf 2617434119) (lf 12080021539) (lf 2617434119) (lf 2617434119)) (lf 100617059377319) (lf 876621) (lf 8389615707)) (node (node (lf 927837190414786694) (lf 14362001475) (lf 927837190414786694) (lf 927837190414786694)) (lf 4228243471) (lf 1744981) (lf 3326245)) (node (lf 100615985488007) (lf 136901614182553) (lf 69825364451415) (lf 3391829)) (node (lf 105014166282391) (lf 499745) (lf 16712016041) (lf 85771570872336))) (node (node (node (lf 22541666164743) (lf 1925155) (lf 22541666164743) (lf 22541666164743)) (lf 10920940892388331913224) (lf 5436448837) (lf 2089198)) (node (node (lf 10403111059) (lf 126457259802696) (lf 10403111059) (lf 10403111059)) (lf 26941055115281) (lf 14430027926) (lf 3457325)) (node (lf 119309428007063) (lf 1548349) (lf 106993846205060452603936802) (lf 3318163)) (node (lf 2214797329) (lf 97926090784102505085681668) (lf 15906676909) (lf 92369177608216))) (node (node (node (lf 110512261111943) (lf 125355600674856) (lf 110512261111943) (lf 110512261111943)) (lf 10994736881380318609442) (lf 1695823) (lf 3326211)) (node (node (lf 5704687645) (lf 136353804124246) (lf 5704687645) (lf 5704687645)) (lf 1482805) (lf 1794139) (lf 3391803)) (node (lf 120409073885339) (lf 139100905971869) (lf 128108608413863) (lf 3178861)) (node (lf 811043) (lf 56630687883271) (lf 16040960209) (lf 10469269532)))) (node (node (node (node (lf 2483101701) (lf 13087522846) (lf 2483101701) (lf 2483101701)) (lf 125906229436549) (lf 114912455614601) (lf 2072805)) (node (node (lf 112711552966797) (lf 116560447045686) (lf 112711552966797) (lf 112711552966797)) (lf 11611185293) (lf 14027448521) (lf 3522841)) (node (node (lf 87421443301523) (lf 139654620758136) (lf 87421443301523) (lf 87421443301523)) (lf 104465954168982) (lf 16980353243) (lf 3539273)) (node (lf 8117414157133615939724) (lf 140200551866527) (lf 136904835916005) (lf 3187075))) (node (node (node (lf 9597689991) (lf 1335363) (lf 9597689991) (lf 9597689991)) (lf 127004935774343) (lf 745539) (lf 2072701)) (node (node (lf 82209907429036952849072140) (lf 15435874371) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 12819243183) (lf 1761367) (lf 3309863)) (node (lf 6715326495144419672198) (lf 4228358203) (lf 69825364418591) (lf 3408215)) (node (lf 720663361889681550) (lf 565315) (lf 893035) (lf 9664225296))) (node (node (node (lf 22541666164741) (lf 16644333688) (lf 22541666164741) (lf 22541666164741)) (lf 101716705222793) (lf 5167947789) (lf 17114710206)) (node (node (lf 5704458259) (lf 117661971955796) (lf 5704458259) (lf 5704458259)) (lf 97318524493969) (lf 14564384921) (lf 3277107)) (node (lf 972878684850667656) (lf 68723570860085) (lf 13134568226422340206628) (lf 3342691)) (node (lf 88521357598865) (lf 8412670172896167502018) (lf 9298226494919463764140) (lf 13087473688))) (node (node (node (lf 110511187370117) (lf 139649252048936) (lf 110511187370117) (lf 110511187370117)) (lf 1532079) (lf 6375989319) (lf 3383707)) (node (node (lf 1237015) (lf 15301697636) (lf 1237015) (lf 1237015)) (lf 1387141674136125476) (lf 8255168603) (lf 3375425)) (node (lf 981886983818403986) (lf 1564735) (lf 1071984270166769830) (lf 3244399)) (node (lf 29140078370853) (lf 127008023060679) (lf 15906709713) (lf 100066027552796))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc0a31ec5c50c79 0xc0a10ec21d06ea 0xa7c0cc4923842e 0x1ebc3b1429f853a) (w 0x24963d8873c8ec7 0x1ec437649278e2a 0x1eb2495c6971253 0xb14191492d8f5e)) (q (w 0xde414183a30cb2 0x2da497c64f06e6 0xd440c049318596 0x1a5a499c19b0342) (w 0x53c2628935924a 0xc3a49cc063126f 0x24f608c893b85da 0x131a49fc12909a1))) (q (q (w 0xc5c12449418232 0x1e0435e49438582 0x251630b88948d7b 0x251e30e86231239) (w 0x15b24a4c1e102c1 0x13bc46c494b8aaa 0x13b43f0494d89e2 0x1cd24a7c94d0fde)) (q (w 0x1c024a8c73d0f62 0x12bc2a449538f5e 0x19fc3c3861492ab 0x16ee2dd86328f0f) (w 0x255e198833510f5 0x23424acc3a70505 0x1d024adc4ef09d6 0x1b8a4aec7710f0a)))) (q (q (q (w 0xe9418f495f9252 0x258e3d7873692c3 0xd2e280834b02d9 0x2082280c4ef11b9) (w 0xcdc449496589de 0x13524abc95710d2 0x12bc21744d58802 0x1a4e349811c92cf)) (q (w 0x18ca4b4c9290dfd 0xacc186496b8b6a 0x7640df42b7856e 0x25be376830c92db) (w 0x25124b8c4ef1009 0x188447449458c3a 0x188444449738c2e 0x1d5c39449758c46))) (q (q (w 0x25de13b84430da6 0x25e631186171125 0xc0a4bdc4010031 0x144133497d8422) (w 0x2606309856092ff 0x260e434832b1101 0x260c198832710d5 0x1fec19587fe9307)) (q (w 0x10b4232842e930b 0x262614b8282930f 0x62372c7af0dc9 0x22a2463c85f118e) (w 0x193a4c5c32b066e 0x1ce2299c5330bb2 0xa0a4c6c7670f0a 0x1d6c39d498f873a))))) (q (q (q (q (w 0x25ee1e3897a9323 0x1e524c9c5cb0c9d 0x1ec43b647958f2e 0x15224cbc761132b) (w 0x1b4c13b49998a5a 0x266e0f085508da7 0x6fa4cec5050a99 0x11b4301499f82e6)) (q (w 0x268e0ba85069343 0x26962ed82e70c19 0x207e40b881f0031 0x269e0fd83211079) (w 0x22b409581210031 0x2140ad49a9919e 0x1f6419487da9357 0xcbc19a8880935b))) (q (q (w 0x254c3d649ad935a 0x1b143cb87028f5b 0x1c663cb871892a7 0x19ba4d7c0650f69) (w 0x1436789b18f1e 0x1b163cb86c49367 0x110c00289b10e49 0x26d617682fe9363)) (q (w 0x26de39b87af0e2d 0x26e60b985250a0d 0xa0a4ddc2ed0619 0x15821b9c37306f2) (w 0xd4c1d549bd8406 0x19da1d5c1c5037e 0x1cdc25d46778cf2 0x1d6c3a146798cf6)))) (q (q (q (w 0x26ea4dfc6f30cf7 0x16642b049c18712 0xa6c30149c38406 0x180c2ef89c58c16) (w 0xaf412d8244938f 0x272e4df83109393 0x1b2438ec75b0e39 0x1a7a364c2550836)) (q (w 0xf3c25d469f8cfa 0x273e07587fc939b 0x19be338866f0009 0x180a338c67f12dd) (w 0x11a42ef496f892a 0x1062234c6050c16 0x5c40e049d18b32 0x274603389d093a7))) (q (q (w 0x275644383cf1119 0x275e45183cf1139 0x1bd2365c67d0d95 0x8e414146f58cfa) (w 0x19f633e86ea93b3 0x9da375c9b304ed 0x19c20c46cf8d9e 0x1c9639284429367)) (q (w 0x276e1ba83710505 0x1c5a4eec1730a0d 0x1d8c36149df8ec6 0x278e013808a93c3) (w 0x1a6c38dc7850e35 0x273e07889ce93cb 0x19a633586690009 0x18644a282031209)))))) (q (q (q (q (q (w 0x1b1e3c286c68cd7 0x24d426349e78d36 0x272e4e584c6926b 0xc4a4f4c10d029d) (w 0x7ec4e449eb870e 0x27b61d2865e9393 0x19fe33f86ed0621 0x53a4f7c0990195)) (q (w 0xba406549e593ca 0x27ce0b780d893e3 0x1c524fac39f0cbd 0x1da42b147158f62) (w 0x13cc31949f78eb6 0x27e63d886c089e7 0x9e423446ed8dda 0xe1c4dd49fb848a))) (q (q (w 0x27fe029815893fb 0xdea062c2c30189 0xb0c05b435186a2 0x280e04481629403) (w 0x131a502c0ff098d 0xc5618a8a07937e 0x272430b861913f5 0x13c4319832f066e)) (q (w 0x14432b81fb1236 0x27ee2bc86569393 0x186c504c0f111d9 0x282c30e88969417) (w 0x15e44e489fb0fe6 0xf2425e45778aee 0x152e243854a9393 0x1d824fdc6cb04a1)))) (q (q (q (w 0xb0c05c4a0b8f62 0x283e0338254941b 0x284600a80110281 0x5a60b3816912ed) (w 0x1072509c59f0b01 0x4d446349b7936e 0x19c03087c2942b 0x28663d7876e942f)) (q (w 0x10624efc9df0831 0x10c0b04a1b924e 0x287e4a884c6943b 0x184c3ad87730ae1) (w 0xc5626383150e86 0x1d0e29684a90aa5 0x15723b2c7970ec9 0x1e143b84797931a))) (q (q (w 0x1cde50c87368ee3 0x269a4c6c4a30aa1 0x14842a64a19825e 0x27e64fc876c9443) (w 0x58a511c5b511a1 0x29c3754a2580fe 0x6c40b38165014a 0x20ba0b2c1c9035a)) (q (w 0x72647c89210a7e 0x1d9a39dc9f70e75 0x168c31947678f0a 0x289e492879093ef) (w 0xc0a514c17106a9 0x5c40ce4a2b804e 0x166c2c888d6945b 0x28c626f8160945f))))) (q (q (q (q (w 0x131c2b08a0b0e79 0x1cf62aa83ef079e 0x16024c4c2bf1311 0x19dc0024a0b808a) (w 0x28ce032841c8cef 0x15ca51ac3ef0629 0x2c40e24a3787de 0x17c42f482469473)) (q (w 0x263a51dc659063a 0x9fc1be498f8746 0x28f62f0865886fb 0xc7251fc663123d) (w 0xb041904a41858a 0x15542b74a43863e 0x1c263858708948b 0x33a523c98f063d))) (q (q (w 0x15542b84a49896a 0x124a526c3ef1497 0x3c0a14a4f8166 0x1c5420c4143828a) (w 0xc1450c41458eda 0x1db630e885e8e2b 0x1aaa50cc3ef0985 0x1cec25d46ab8e16)) (q (w 0x25ae276896a8e77 0x18b4333859b11b5 0x294e1bf865a94a3 0x258252ac611061e) (w 0x256432d4a57824e 0x29662f489f512b3 0x296e41781191155 0x2976141839f0cb5)))) (q (q (q (w 0x297e46d83cf1209 0x2832498c4911261 0x1245004a0d8092 0x103e1e3840e9403) (w 0x1022205c3c70815 0xf141ef4409878e 0xf9e1e283e687bf 0xf8a1f0c3c507c1)) (q (w 0xf141f243e3878a 0x9160fd824487cb 0x91a124c1fb0491 0xf1c206424783f6) (w 0x171e2e385de881b 0x250a110c1f90441 0x185c33545df83f6 0x250e1938a568cd7))) (q (q (w 0x17420fcc1f91311 0x7cc11a45d18b7e 0x8ce0f98232846b 0xf6217ac1f505e9) (w 0xf041fc43d9877e 0x82e0f8820a87f3 0xf5a2f3c5c10bcd 0x17042f143d7877e)) (q (w 0x17962e085e48bc7 0x8322abc5c30aad 0x7c4107420d83e2 0x135609c84d4841f) (w 0x29324c4c8671351 0x4644f549a98b16 0x19d633a800493d7 0x12336c66d0009))))))) (q (q (q (q (q (q (w 0x1a0401e40058ce6 0x19ce3668276807b 0xa5213bc6d104ed 0x1b5c14a46818daa) (w 0xaee36c82ba852b 0xbd2366c6df05e9 0x1bdc1a642f58dc2 0x1b463908442869b)) (q (w 0x110a36ac7230885 0x1ca422146d78e4e 0x110e39584428db3 0x140a231c72d08c5) (w 0x1d2428146df8e8e 0x1b863af85568a07 0x18522abc75d0aad 0x1e3430a46f78f12))) (q (q (w 0x18563c586148e43 0x18f2391c7a50c79 0x1e9c31e47278f52 0x18f63d1863c8e53) (w 0x1a0236fc7b10dbd 0x1ebc1a646818f5e 0x118e3d78462869b 0x1bda281c7af0a05)) (q (w 0x1e1401e46f78f5e 0xa563c28294807b 0x1aa234ec75b0d39 0x1c2c35246a98eb6) (w 0x1a2e385868a8d4b 0x19ca15dc70b0575 0x1e7c36846738f3e 0x1a3e3d0868e8da3)))) (q (q (q (w 0x19b2357c7a10d5d 0x1e8436a466d8f42 0x1a463c786908dab 0x1aea358c78f0d61) (w 0x1e3c38846bb8f1e 0x1ace3c086b28e17 0x9da002c7810009 0x1e0436b42778f02)) (q (w 0x1c463ab87548daf 0x1b6233ac7570ce9 0x1bf435b46d98eae 0x112e22580188d6f) (w 0x621e2c3c50031 0xf1c00c43bd877a 0x111e2238018878f 0x62228c4510031))) (q (q (w 0x22f400c46fd90de 0x1cb645880188e57 0x623a3c8b50031 0x233c00c47499196) (w 0x1d5e45c80188eab 0x623adc89b0031 0x1f7c00c475d9182 0x1e0644280188ebf)) (q (w 0x623c2c7c10031 0x5c22940199006 0x1e264208452802f 0x114a006c00d08a5) (w 0x216c3c440138026 0xef641f83bc88a7 0x155a370c1f70dc1 0x20d437e455783ee))))) (q (q (q (q (w 0x1cae428872a8dfb 0x1d1a396c8450e59 0x218c3a447479092 0x1d5643387548e93) (w 0x1d6a3abc84d0ead 0x21543ae475b907a 0x1d7e3ea875e8ebb 0x1e123c0c8390f01)) (q (w 0x1fe400c47858f76 0x1cf62c5873c8033 0xe1c49e89690775 0x1e2e10185628f13) (w 0x1e36101898105fd 0x1e3e1b283671025 0x1e7e2cd859711a9 0x1e3637287630f19))) (q (q (w 0x340098017118d 0x1d8c2af47a19226 0x4ac09083c48f47 0x4ac09088c6878b) (w 0xe1c08c830e8f4b 0x1ea611e85808f4f 0x10ba3d7c6f5061d 0x25da3d8c4af0b72)) (q (w 0x15842df828b08ba 0xfbc44747bb8abe 0x17a430247c1910e 0xb241d447df8b4e) (w 0x118a3fcc6570cb6 0x145c1e6808f0932 0x14e436c408f8b9a 0xf3c46e43cd8a7a)))) (q (q (q (w 0x16544834463920e 0x1654468451791ba 0x199449046d991c2 0x1ff2420c6671007) (w 0x152242dc36706da 0xe740fc486f8946 0x169c1348267063a 0xd943c441f9847a)) (q (w 0x17a411e857c8f13 0x89c11686ea910b 0x22c61158a449137 0x1baa45ac5e10cad) (w 0x7c412848b985e2 0x4cc06c48bd83e6 0xbcc18748c182de 0x1e62081c1031197))) (q (q (w 0x14244c948cf8d8e 0x28623780a092d3 0x1332237c22b0ae1 0x36c33a498187f6) (w 0x19c1e7841c949b 0x298e114831094c3 0x246c00680130ea9 0x15c083814e94cb)) (q (w 0x7dc2af884e94cf 0x19d435a4a6983e2 0x4f450a4a6b841e 0x29b61df84ba942b) (w 0x16fc36887770ba1 0x1b46368872e94df 0x1c3a397c28b0ba1 0xefc01183d70cee)))))) (q (q (q (q (q (w 0x29c62f4865687af 0x2742539c3a50cb5 0x157a53ac3c1077e 0xf4c33c4a778b86) (w 0x29ee01c857094f3 0xabe15782ab1489 0x18b42af87670f31 0x12142b647998aaa)) (q (w 0xde01b8a7a94fb 0x158a53dc5550ab9 0x146a53fc45b08c2 0x19bc3a680df01b6) (w 0xf5a06dc7250dae 0x11842ae43d78972 0x16941ff857a88c3 0x155401b451b8bd2))) (q (q (w 0x2a0e033841a9503 0x27a253bc5bf14ed 0x4c39549e980ae 0x95a542c00d002e) (w 0x1e6a02fc20500be 0x17a42c14a878e3a 0x2a2604881908b07 0x2f2545c4570cf1)) (q (w 0x170c2ae40ab8156 0x17bc32b40bd8b7e 0x2cc25380ca8b7f 0x2a361118322894f) (w 0x1b4a547c017078d 0x15f2548c2cf05aa 0x1d5a549c5ed0482 0x23d400b800d0026)))) (q (q (q (w 0x2a562f4857a91eb 0x2a5e200813d09a5 0x94a54cc98f0cb5 0x27e412a4a9b8446) (w 0x1a6c38d841c953b 0x15844f08252953f 0x2a6a4f0c5550456 0x12042b84a9b83fa)) (q (w 0x8ac2aa858d1162 0x2a8e1ff842e9543 0x299c06f80ef0cdd 0x2a9637a877494cf) (w 0x24ae0a7892b0625 0xeea338c6710d81 0x5c532495392a6 0x4244954a659236))) (q (q (w 0x2a742b84aa7870e 0x2a762c685550456 0x9544f3c9e7029d 0x172432b891a9553) (w 0x3fc1f484d69557 0x2abe3b1855c955b 0x2a3e1fd8401151d 0x10b2558c2e30195)) (q (w 0x9124c3c98707ce 0x2ace2c0857b058a 0x2ad62178029084d 0x271a55bc3e7084d) (w 0x2c40654ab98bde 0xe9c32c4abb85c6 0xfb453e4abd8be2 0x2b0653688b2957f))))) (q (q (q (q (w 0x27d417382e10505 0xe1c18746078c0e 0x17a430349f58212 0x1da44c884ba8c0f) (w 0x2b1612482649587 0x2b1e1c2822f0619 0x2b2623e84790ad9 0x1052303c5a70c0d)) (q (w 0x1df42f34acb87d2 0xefc20a88ae8efb 0x940654acd8782 0x8dc18e4acf819a) (w 0x22162d3888495a3 0x19442bd85770af9 0x15d4246840a8aef 0x2b4e24e85508aeb))) (q (q (w 0x7040df82c7016d 0x21f256ac44d016f 0x199c43e4ad78c2e 0x171c3044ad98c46) (w 0xfbc1e7841895b7 0x2b7e26f893e95bb 0x57a505c0431415 0x1342570c3210086)) (q (w 0x1e40b14ae3825e 0x2b9e09784d295cb 0x1312565cacb0999 0x163c43c4ae98232) (w 0x1040b14aeb90e2 0x1c341ec404182ba 0x26542b9470d8cd2 0x2bbe49284c495db)))) (q (q (q (w 0x1cea4ffc9ff0839 0xb24520473b879e 0x2bc611189a89483 0xa445374af3863a) (w 0x2bde4ae857095eb 0x183257cc925098d 0x8bc45c4afb895e 0x40e189830f0206)) (q (w 0x136c45cc4af0aa1 0x2bfe08884c695fb 0x105c580c0630f7d 0xefc1e08495096a) (w 0x2c06580814e882f 0x22ca581c61b1189 0x198c4664b058c36 0x5e41a9865b160f))) (q (q (w 0x1532584c18302f3 0x1f40b14b0b83ce 0x2c3e24a854e961b 0x220c582c0f11609) (w 0x185c4644b118c3a 0x2c4427887dc9627 0x2c5e07b8800962b 0x153258cc5051346)) (q (w 0x20045848b1b83c2 0x232458c8b0b0a0a 0x2c5430e86171106 0x2c443ee861b1166) (w 0xf0457f4b098a0a 0x2c6628a8a6c9623 0x2c7632e82cb0389 0x2c7e25784db0a91)))))))) (q (q (q (q (q (q (q (w 0x174c45d85950ab9 0x2c861e183bf0b96 0x1342591c4b50a9d 0x5dc3fc4b2589be) (w 0x3dc3328801119a 0x1fe40b98b168ff3 0x2c9e25788ae8ff3 0x188c45987f91105)) (q (w 0x2c2446288c90c42 0x2cae33388c49653 0xf0426f8941116d 0x23143338b28965b) (w 0x165c2b04b099612 0x2cbe33388c89653 0x3404ec09d1265 0x152c46183bd02f6))) (q (q (w 0x152e26884cd01ae 0x24ce30f85951175 0x152e56f84df0a95 0x79c0bd80d709a1) (w 0x152e26f8adf0a96 0x2cc60f381e102f5 0x220c599c6231191 0x1bd449e8667166b)) (q (w 0x1d142634b37870e 0x78440e8119166e 0x152e2a588b70782 0x3259bc4ef0a99) (w 0x230c2a784ab0946 0x2ce658488990a96 0x153c25584a3002d 0x152c59c83bd1186)))) (q (q (q (w 0x23222a5c8991612 0x2c843034b398c42 0x2334464886d117e 0x1994333859b0b1e) (w 0x1e4c596862d103a 0x1ce44b189250ece 0x22cc4578a6d0e6a 0x20fc27584ef0a86)) (q (w 0x18b2303c5091186 0x29b44b187931266 0x2c862f7865c9267 0x5ec0be801706a6) (w 0x24cc45784af1336 0x14a4298852d1166 0x199433388cd1192 0xef2499c5091186))) (q (q (w 0x128c596c017001a 0x152c30389329677 0x18b22a5cb091132 0x80c5944933950e) (w 0x11ba543c3c3077e 0x2cea594c3c30782 0x2ad455b4b3b8956 0x105e20b8b26956f)) (q (w 0x2cba3d7c7af0e89 0x18844594b278c46 0x2c9c44180f1167b 0x152e597854b0fba) (w 0x220a59fc5ef0019 0x2d0e0788b418c46 0x22ca5a2c3530cb5 0x1f745a1c6211686))))) (q (q (q (q (w 0xf0c1df89bc968f 0x152c30b88c49693 0x2d3633e876a9697 0x26aa5a7c3c1098d) (w 0x137426841df83be 0x2d4620284cc9357 0x2562594c5931651 0x2cea4acc8c3107e)) (q (w 0x2d140be4b3b9186 0x2cec2a8899b03ce 0x2c242a588c509e2 0x2c1e5a588c9160e) (w 0x18d41e182ed0c29 0x18d658287dc8c2b 0x220c2a588c5160e 0x2c1e38e8418960b))) (q (q (w 0x152c462861d1609 0x2c160f185508a97 0x2c26266804f09a1 0x2c225a5c5b710d9) (w 0x134a5a9c54b09ba 0x4a269c04d09c2 0x15342a8852f0946 0x3c461817f03ba)) (q (w 0x6d42a64b55968a 0x2d565aa85050cb6 0x195c32d85f50751 0x2d562a58b4516aa) (w 0x186c30c8a0b130d 0x100e00385a90806 0x20744c3c1dd0a99 0x12ec4a088010a12)))) (q (q (q (w 0x18544c8867b1632 0x185c44188b31192 0x2d54466861d0c36 0x22dc44c83bf0782) (w 0xe24187461596a6 0x168c2f4857696ab 0x2d5e2f486588aef 0x2c5430a4b5986fe)) (q (w 0xcdc03989488c2b 0x1f7440e80ff10da 0x2c444a08b4f1652 0x2b0439a8925132a) (w 0x2ca658a83c1096e 0x3c59881250389 0x2d3e031814e9663 0x2c060e381e31601))) (q (q (w 0x2bfc3a2869f131a 0x2cc43ee81110782 0x5ec0bf80b506a6 0x22cc293852b0026) (w 0x230c28485051652 0x15320bfcb15001e 0x2bfc3a2869f1602 0x1f72580c3c10222)) (q (w 0x5e2580cb011636 0x105c2a4417983ce 0x1f7457f87410e36 0x5fc580854d02f2) (w 0x3c1e086171192 0x5e645b88bf162a 0x5e44578b1512a9 0x654569801282ff)))))) (q (q (q (q (q (w 0x5fc282817b0a5e 0x22bc58a800f1186 0x198c589417b82f2 0x196c0da88b882ff) (w 0x22bc0bd817f119a 0x2d4c2a58b1502f2 0x135a0bcc6151132 0x3dc5a0417b880e)) (q (w 0x5fe31088b31002 0x25642fb83790c9d 0x2d1432b854f0302 0x1fe42988665119a) (w 0x152c00786231106 0x5e4462817f03ce 0x23145978b47167a 0x2d0c464400f82f2))) (q (q (w 0x7842a741798cce 0x2504566881d092a 0x1e443cd89250e3a 0x137c45b83c10c5a) (w 0x5e43ee860709de 0x187c597417f9132 0x5fc2ca88bb032b 0x5e43ee84ef115e)) (q (w 0x5fe0098b3a82f3 0x2cba0dac5970c59 0x4c59644078a52 0x128c461817e8a97) (w 0x152e461854a82ff 0x181e0f385310a99 0x3c407b87dd1002 0x22cc593888302f2)))) (q (q (q (w 0x3c2834615965e 0x152c25585488ff3 0x101c0bc87f910de 0x122432e41798c2a) (w 0x122c06180b6880f 0x2de0df815b007e 0x1522061c6f70ddd 0x12a42a4448b893a)) (q (w 0x18562908b168a97 0x220c0bc86351189 0x1fe607b88b28c6b 0x18d40f388010c36) (w 0x18744418179118a 0x18d60bc88c50aa2 0x141c44186151165 0x3c0bf861d0c36))) (q (q (w 0x3e31a8179118a 0x1c0a0bfc5b70c65 0x12ac00746158e32 0x5e44628b150c6a) (w 0x5e61b382fe801f 0xffc55984d30b01 0x127c30544d38b52 0x16f612585bc893f)) (q (w 0x157231ac40b0999 0x1c661e183bf0b12 0x3a44cc23d0641 0x12bc21848c395c6) (w 0x2b8e11e826692b3 0x2c060ca86191189 0x18b2570c12b15c1 0x289c2634b138f26))))) (q (q (q (q (w 0x1bda58ac3c10c5a 0x13c43194b1785f6 0x4bc27884d09637 0x22ec5a48b4a964f) (w 0x79c4004b298b0e 0x3c19780f702ba 0x10644574b2d89e2 0x79c0b18a2500a6)) (q (w 0x3dc40083bf0782 0x2cb40958121077a 0x161c59487690e3a 0x2c04007832f09e2) (w 0x186c459861d1106 0xcbc1dec4f10c66 0x2242184b29801e 0x165c457886d095e))) (q (q (w 0x231458088bb0b2a 0xb6c12b4b2d9652 0x80c3b586cb165f 0x21443687bf150e) (w 0x2ca446280530112 0x2caa042cb011176 0x4bc59247bf9652 0x2cb62c38b2c964b)) (q (w 0x21445789330831 0x23141df83c100a6 0x2c4a042cb2d1652 0x21b4499ca870ec6) (w 0x22ec00781610656 0x2cb459488c51602 0x18843fc4085810a 0x232404281e71002)))) (q (q (q (w 0x3fc58a40858f7e 0x2cb446188b7010a 0x153a042cb29118a 0x3dc24a880103ce) (w 0x1c745608acd0a12 0x22cc3c9879b12c6 0x13bc457859509d6 0x22ec59488c5010a)) (q (w 0x22bc2ca862d1602 0x2ca4462808509de 0x2cca042cb011176 0x21604288830f7e) (w 0x2c0a3dfc02902bd 0x23123fccb390cce 0x2a1e1de8195832a 0x200407b8b191669))) (q (q (w 0x58c39f81e712c6 0xf1445b8029098e 0x20fc1e080ff025e 0x1fe44598085001e) (w 0xef45954ac189de 0x1522566c6231192 0x1efc1f3846b08ca 0x1fe404284ef1582)) (q (w 0x2c5445b4ac1950e 0x16543df88c301fe 0x22ec1de88c5115e 0x1fe45438ac107ca) (w 0x79c0ac47bf810a 0x3dc07f88011187 0x22dc5668883162a 0x165445987bf09be))))))) (q (q (q (q (q (q (w 0x22ec1de88c5115e 0x2a1c56083e50052 0x2312042c0850ff2 0xcac436832f1266) (w 0x3c04283271106 0x2141978194877b 0xef40cac8bb001e 0x5d60ba80d8877b)) (q (w 0x21b41de85970329 0x214197832b118a 0xe941914085801e 0x2ad423683e6832b) (w 0x128c55c43bd884e 0x5c3a343e7888a 0x11b64738013001a 0x19623dfc39f1451))) (q (q (w 0x34c37547f9931e 0xc3456383110702 0x17b4170860490db 0x9a245dc64f06e6) (w 0x103a11cc23905c2 0x109c218848d008a 0xfbc1278418808b 0x128452748e79352)) (q (w 0x39407c86768943 0x4c00b875e9267 0x141a3f6c7ed001a 0x12a40094a298a3e) (w 0x4442624a4f893a 0xd3c1414a87924a 0x4bc26f84ce956b 0x16862d087a89573)))) (q (q (q (w 0x1ac408d8a630419 0x1ac636986cf0cea 0x1ea613c827f06f5 0x2494188803b098d) (w 0x46c3ce87910dea 0x2b0623c83f894c7 0x5e60f881f502f1 0x464379867b0989)) (q (w 0xa641304ac7927a 0x2c06333885c959b 0x7c4581c3cf0ac1 0x35c0a041f783ee) (w 0x7ac0664b138476 0x188c4304b19896a 0x2ca630e885d0cce 0x219219ec24b0679))) (q (q (w 0x1e8c3614b2b8cc6 0x15f424684088f47 0x4ac0398158965b 0x127e2f7849e9663) (w 0x2cce5948179106d 0x211c333861b10b9 0x2ce6257899a966b 0x219211fc23f0811)) (q (w 0x7cc4e089bb14a6 0x7da432cb29106e 0x213c42989a9132e 0x16d42d685a31086) (w 0x2ce259dc58703e6 0x1b945994b3989de 0x18ca432c8650dde 0xcbc59a84f11676))))) (q (q (q (q (w 0x219441d866710ba 0x2ca4078883690cb 0x2cd443287d31677 0x165c30f884e90cb) (w 0x22f41da82fe966b 0x18b43ce86cb0cfa 0x219443081f1166a 0x22f6594883703ea)) (q (w 0x187c298899314d1 0xbfc1ab80f70fee 0x1e743c9867d0ec6 0x21840f881f50c5a) (w 0x7c6594883710ca 0x214c42785d31175 0x2cdc421858f0b2a 0x3dc3fb81e70a62))) (q (q (w 0x22f441981f10b0e 0x2194430885703de 0x2cec3e98b29106e 0x7c62778a0283df) (w 0x218430b81ef10b9 0x188442341ef90ca 0x219443081ef03eb 0x20ce33e877483df)) (q (w 0x154a429c08902b5 0xc4c41d485789ce 0x196c07f831906fe 0x7cc26e84d10c66) (w 0x1b8c49481ef1096 0x2184594883702f2 0x2d3459941798c2e 0x161c2da884303ee)))) (q (q (q (w 0x1864427861b108e 0x2cac0bc861710c2 0xbfa0bcc61710c2 0x1fda0f9c6c70dce) (w 0x188442380f70c0e 0x25a20fbcb29106e 0x137c0fb460786ae 0x7d20f7c1ef1096)) (q (w 0x7d6594883701e2 0x7de2ed85e90ff1 0x1f4a3fbc5db0c9d 0x15420f7c1ef03ea) (w 0x21820fac1eb096a 0x5e458041ef83de 0x2143ee417983de 0x7be1e18556810b))) (q (q (w 0x2121e1c3c30dc1 0x162452545579622 0x1f4e2c48a808dc3 0x2123eeca750109) (w 0x169c11c4417882e 0x20de1958b308473 0x1e623c4c1cb0f11 0x113c1f347998b12)) (q (w 0x113e2cc8a6087cf 0x22ea41dc58d13c1 0x163445848438b4e 0x212e2888a78908f) (w 0x1f22427c4591515 0x231a42ec87b010e 0x26f2430c87b00ee 0x39c52648658aaa)))))) (q (q (q (q (q (w 0x28bc57540e782f2 0x285c4d787e09163 0xfbc45a856c9177 0x17cc32b48bd8ede) (w 0x34c01b86ea8be7 0x94417f82ad067e 0x1b2c33e89bb0622 0x5e411582ed0dea)) (q (w 0x94414482fe867f 0xbb4365867d067e 0x19c412842898456 0x8ac2c682af0572) (w 0x34c33a42b9908e 0x15841888023006e 0x1b0c36087631252 0x1554182800f05da))) (q (q (w 0x5e4115858d0406 0x3c00e8288867f 0x18dc3904289860a 0x157c3dd845d0e5e) (w 0x944144876b0ac2 0x19cc3bb833f04a6 0x2a84182800f0da6 0xae42aa822b0b1a)) (q (w 0x211c2e0820305da 0x18ec39042b982f2 0x29bc31c8720867f 0xa2c15c833f08ba) (w 0xa243b585610abe 0x17045508305001e 0x16341298251108e 0x179a19fc5550456)))) (q (q (q (w 0x26dc25d46718efe 0x5e438646eb879e 0x1d9c47385608e1b 0x1cd439c89950e36) (w 0x13d2390c555139a 0x1dde2a6854f095e 0x15b62aa83ef0ad9 0x15223bfc9011509)) (q (w 0x7d2473c4af09ce 0x250c417490189be 0x22543f888ab1242 0x4141fa89b092d3) (w 0x26be0bc84c50986 0x26c636a87510a81 0x131a4dbc8cd1232 0x2a9418849bd87de))) (q (q (w 0xbcc18849e19352 0x1a3407d4a03822a 0x106a50bc1790cd2 0x28be1f584c308f6) (w 0x29aa525c287041d 0xa1c07780f101be 0x5e4033825504a6 0x2986091815c949b)) (q (w 0x4440da8aef0f21 0x289e513862c94d3 0x17d432f4a6b898a 0x45408d8a168cbf) (w 0x14bc2a74a758222 0xa8c55a4a798956 0x25b40cd819d058e 0x144267496d8382))))) (q (q (q (q (w 0x4cc26844cf809a 0xffe1ff84cc8267 0x2a0608585390989 0x32542c71307f1) (w 0x53a256c4ad094a 0x592545c10b039e 0x5e40b4416582f2 0x226e0bc889a82d3)) (q (w 0x19a23ddc1790f75 0x5e4002466982f2 0x19b60bc866c800b 0x19ba33bc1790ced) (w 0x5e433a466f82f2 0x1b4e0bc86d28ceb 0x19ca367c1790d9d 0x5e413b467382f2))) (q (q (w 0x25de0bc897684ef 0x299a548c1791521 0x5e41eb4a6782f2 0x36e0bc80da87af) (w 0x21b2081c1790205 0x5e4499486d82f2 0x5e60bc86b09267 0x1ac63f8832b1155)) (q (w 0x2ad6477820310e9 0x1742575c9330885 0x1554432855f08ba 0x19a43414aef8406) (w 0x1ad2036c06d1603 0x2412106c20d0cea 0x19dc2214b118c32 0x2cae1f584149653)))) (q (q (q (w 0x98a598c13509a1 0x201a013c269004e 0x2cd60788b3381d2 0xa9615382a50341) (w 0x15fc4ecc1fb13b1 0x277e4ef855c9677 0x832521c3271485 0xf0a106c2ff0042)) (q (w 0x2cf61f783f11266 0x285a349c66d0d25 0xf2c5944b4181a6 0x12ec07a80e31687) (w 0xc3a5a3c3f107d6 0x15f25a4c2ed0222 0x80c12b4b4b8b3a 0x1c9438583f896a7))) (q (q (w 0x6d44fd879c96b7 0x18b4467825493f7 0x1bb63768254919f 0xc4a5aec22b1375) (w 0x53a5afc22b0212 0x8ac12a4b61839a 0xe4414982b896c7 0x1b941768b5d05fe)) (q (w 0x157c36089951252 0x155410186c30ec6 0x95a1c8c2510b1a 0x7ce10182ed03e6) (w 0x2872542c6771509 0x12c1d54a1d809a 0x1994555404b809e 0x2d96295854e9557))))))))) (q (q (q (q (q (q (q (q (w 0x245e3318617122d 0x2d9e37084c10625 0x99a2e4c5c90cad 0x244a5b4c07d042e) (w 0x172448d8aab122e 0x8ac10183908b93 0x2c2431a43918b1a 0x21961e788649227)) (q (w 0x196248bcb0100d5 0x2d9c534491b86fe 0x26543ce86f50456 0x226c1284a698f22) (w 0x1c862c987209557 0xbfa580c9251379 0x80c17f4b6b92be 0x2dae1018b6a96db))) (q (q (w 0x82a5b7c2ef05fd 0x142c25d4b718d6a 0xb5412b4b73879e 0x1b4424d4b758402) (w 0x8141ea85608da3 0x8b41fb86e096ef 0x1b3c114866e96f3 0x414087867696f7)) (q (w 0x2dfe192831e96fb 0x19da5c0c03315fd 0x2243d84b838076 0x2e1e307856e970b) (w 0x5625c4c0650835 0xe043674b8b80fa 0x1b2c5468250971b 0x15541448252971f)))) (q (q (q (w 0x3e433742898406 0x2e4e01d82549723 0x2d025cac3f90066 0x249453584c30072) (w 0x2e5e042862d0f22 0x131a5ccc70d0975 0x2e6e5be867707ee 0x110c1ec84f90975)) (q (w 0xb0c1234b9d8e1e 0x6541d281c50092 0x188c48642c383ba 0xf5c1a486de973f) (w 0x174431d855d0f0e 0x2e6c3bd8555135e 0xd2649280df01de 0xf5e1e984610975))) (q (q (w 0x2dd412a83491135 0x3bc49284c50296 0xb0c417434981be 0x199c40988ab1082) (w 0x20540ca87f488c3 0x11842988ba18ffe 0x5342a782550446 0xd041dd81c7039e)) (q (w 0x1b2c38482f5068a 0x52457c414d8cca 0xd0c39283bb07ea 0x118627f863d068e) (w 0x11843c384af0299 0x1b2c38484110692 0x15541eb82f70f3a 0x19d43c989630ec6))))) (q (q (q (q (w 0x26545bc80ef0cde 0x19945cf862d0f22 0x53606f80eb0cce 0x171413a86cd0f0d) (w 0xbdc002814d04eb 0x2de42aa80df01de 0x2e7c3168791132a 0x188c482414d8cce)) (q (w 0x1b8424085e688c3 0x1cbc3cc824d148a 0xabe157877b0f06 0x14242e583770c9d) (w 0x29b438c88011192 0x2e6c33282ae8c7b 0x1e444ca89250c7a 0xf5c06f80ef01d6))) (q (q (w 0x1e4c4b187630aaa 0x93c52246cd8c5a 0x29f238cc5c114ee 0x9d439289af07ea) (w 0x265449280050cde 0x1b5c3a68518935f 0x29f6257842a8e9b 0x17a441881e30f99)) (q (w 0x18ac332860b0eee 0x2e8e21d85189737 0x2e96389874f172a 0x14625d3c62314bd) (w 0x188c43e4ba98cce 0x15640a68ba69757 0x2cfc3a4414d8cce 0x4c409b83a50cba)))) (q (q (q (w 0x29e431188ab1082 0x205259fc5c90cce 0x199459f87ff14e6 0x2cfc311882e967f) (w 0xeec0e3814d0cce 0x1e1c17a83450682 0xd2427c84ff0976 0x159c3ce86cb0e12)) (q (w 0x2a0427b84410cea 0x3ac333863d135e 0x3bc4ca8b7901be 0x1e4c4b1876307ae) (w 0x1e4449282f70aaa 0x19c56e414d8c5a 0x53433386cc85eb 0x18b43cd871d05ea))) (q (q (w 0x131c02b8b92829b 0xeea17acb7d0cee 0x8d413982b106de 0x5240a58b7504aa) (w 0x131c23f83f88563 0x1ae415884c50683 0x3ac337866d0df2 0x3bc06f82f50e26)) (q (w 0x131c23f8b94868b 0x199c1a24349898a 0xbd43898349021e 0x24943ce86cb0e12) (w 0x37c077862d0f22 0x88c0ca8840868b 0x42c12a881d0c46 0x3c58a80ff0296)))))) (q (q (q (q (q (w 0xd26316879d0d96 0x142c27c82b10989 0x19b422186f90d72 0x27441f883eb0cde) (w 0xf3c4e6884f017a 0xd2417a8345089e 0x1e74365870905ee 0x24943c9876312c6)) (q (w 0x18b43cd871d0f22 0xac606f80ef01d6 0x24841a4c5e913d9 0x2e7c31188ab105e) (w 0x29ac085866506df 0x9d62e182748c7b 0x19941a0810b06dd 0x249433b87130c7a))) (q (q (w 0x37c077862d0f22 0x15c1dc814e8683 0x1e7434f8341021e 0xd0633382b10c5a) (w 0xfac33b87330935 0xf3c42789d107e2 0x1c743c98341089e 0x37c077862d0f36)) (q (w 0x2e6a1a0c2b105b6 0x142408584170b4a 0x2c543ee88bf115e 0xb3416d834114da) (w 0x51c25f84b70562 0x1e6c38e879312c6 0x13e406d42b18c5a 0x27341f8884f017a)))) (q (q (q (w 0x1d8c4b1844f079e 0x3bc3cd871d0f26 0x53415840db88fe 0x110c5b983f8829b) (w 0x2b62158c6770e26 0xf4c25d414d829a 0x280c2e08b288683 0x19c21b7c22b108e)) (q (w 0x211c33783850712 0x1e444ca8b7914d2 0x213c05e82b087f3 0x2a1422783cf01b6) (w 0x1c743c9876312c6 0x37c077847f0f36 0xc4c1d882548563 0xac44f4822900ae))) (q (q (w 0x1bd407780df07f2 0x155c3ce86cb0d3e 0x4442628aff08fe 0xec63168791124a) (w 0x8d20a6c14d15b2 0xaae12982570556 0x131c1fcc03b04a5 0x248220bc10f00ae)) (q (w 0x155e455882f032a 0x83c12a826d0469 0xeea31ec2ab1496 0x9bc136828d0732) (w 0x155a1ccca4b041e 0x94c11186230cce 0x1bec35a86650732 0x5240a5866d0cea))))) (q (q (q (q (w 0x1c240a682f701de 0x44407f879d0d96 0x29ac085810f020a 0x1e4449284c30782) (w 0x11ec22145578c5a 0x1438682751506 0x41408883bf16fa 0x3ac5d441058982)) (q (w 0x3bc06f86690e96 0x1502338c4f9021e 0x19c421986cd8cca 0x1d44085855709f2) (w 0x43c07780df0cda 0x95c16d849a8ce3 0x10ec29b8a830732 0x130408581050e1a))) (q (q (w 0x19d435a87310df6 0xbdc088810f0cda 0x1d4408586cc820b 0x10cc21a810f0cda) (w 0x53433884bb020a 0x1e7436587090f22 0x1e6c38e879312c6 0x37c07785570c5a)) (q (w 0x18f2082c14b0292 0x1d4c2b386af0d7a 0x23342a082c30ea2 0x10fc21c82f70cca) (w 0x414400800f103a 0x444087810b0296 0x1e74365814d01fe 0x3bc07585570c5a)))) (q (q (q (w 0x19dc5258416820b 0x105a0a4c6b705ea 0x9d43598005041e 0x1b320a5c92504e2) (w 0x37c58a81490eb2 0x5343ce86cb01de 0x414263847f05ee 0x155c27c8791124a)) (q (w 0x7a43bb42f58c5a 0x118430f88130f96 0x144454580610c56 0x12fc25b814b0886) (w 0x524075869f028e 0x249407780df162a 0x18b43ce86cb0f22 0x2a121ccc50905ee))) (q (q (w 0xe1c4f4806716be 0xbd41cc81cf1516 0x11fc34f86f509f2 0x41458a8557098e) (w 0x1e4449280ef01be 0xbd60a6862d0f3a 0x19d435c86b50c79 0x19c1f783f10cda)) (q (w 0x19942a08435173a 0x11fc3c989630296 0x2c540a48759098e 0x1e4449280ef01be) (w 0x52e316879d0d96 0x188c1ccc62714bd 0xa44146864d082f 0xbc43698a9104ae))))))) (q (q (q (q (q (q (w 0x19d45268787044a 0x19c1f783f10786 0x10d427f8b9d0822 0x52c33285410882) (w 0x155c263847f125a 0x41458a81490eb2 0x1e4449280ef01be 0xbdc0a6879d0d96)) (q (w 0x1e4c4b182f50976 0x292c12941498c5a 0x2a1435a822b16c6 0x16bc53e414b8cea) (w 0x10fe31188da8873 0xfa433384610872 0x258c25d80530792 0x1e4449284c70f26))) (q (q (w 0x1e7434f8a8b00ce 0x53417a81490c5a 0x292c12a4105820a 0x189c43b414984a6) (w 0x110a082c105029a 0x1e4c3b18a850e32 0x5361e08791132a 0x220440d8a73112d)) (q (w 0x10e6332881485eb 0x3c424dc66505e9 0x414535810b0222 0x110622085188aaf) (w 0xec4078810b0935 0x2a0429b82f48c7b 0x15c545849a8ce3 0x224444184430cee)))) (q (q (q (w 0x71c591449b8ce2 0x15c16d814f0f7a 0xf5c2aa82b1068a 0x131c23f80db0936) (w 0x1a7c44a85310c7a 0x1e4c3b189630f3a 0x273c3168791124a 0xec4078888301be)) (q (w 0x187c44a40db8cce 0x3c406d82b1911a 0x3bc08285570cce 0xd161f5844281b7) (w 0x41406d80f110d1 0x1f6431187f0820b 0x126e2778b0a8763 0x155e3ed8a730fa1))) (q (q (w 0x1f6431186670fe1 0x169425784268c7b 0xc82357c4ef0ce3 0x187c44646b3864e) (w 0xf441f58b288d6f 0x77e27781de8d9b 0x3d428685131651 0x7401082568df3)) (q (w 0x1fc419388aa8df7 0x1cc60f48b228e33 0x22aa399c7cf0f6a 0x1f76333874b8d66) (w 0x1b461f586d10839 0x88c31187dd0e65 0x8437d825305b6 0x3fc2848b97003a))))) (q (q (q (q (w 0x18b43ce86cb14d6 0x95405f806a9003 0xe2c1c182351522 0x120c1f583f5035e) (w 0x1ae413a86f908f2 0x19b433a80050d0a 0x62c0c681870d26 0x34c042880101ea)) (q (w 0x1e7434586ab0d96 0x1e4449284c30072 0x2c8a035ca6b0c5a 0x1fd43db818d83c2) (w 0x20bc0c687ca88f3 0x1f0e59187c28d0b 0x170e2e285c30f0d 0x79c2e2cb370f85))) (q (q (w 0x144428585c30da2 0x188c39984790d0a 0x1bec12982db0612 0x2145cb801d0042) (w 0x1b2c53584b90a12 0x130c3cd871d0f3a 0x1e44492806b15d2 0x7ac3dc44798c5a)) (q (w 0xfd41e146d183c2 0x1e1c37c86cf0402 0xc2c39485c304a2 0xeec1c08385060e) (w 0x1454286818f0316 0x3d433a866f0cee 0x1fc20c7c03901a6 0x63c16d86230d0a)))) (q (q (q (w 0x1ac57484790a2a 0x142408280850cca 0x1e74365870914d6 0x18b43c889250986) (w 0x1a1635c82aa80d7 0x109a168c2d10d9d 0x1f0e27784af0b5e 0x1e32149c2930ba1)) (q (w 0x181e25d878b0c0e 0x200620983ef0555 0x24ba40ec61f13ad 0x214440588fd03ee) (w 0x187c0fbc5c9120e 0x167454a48af903a 0x2484482890d117f 0x275e5398826935f))) (q (q (w 0xe2c48b81d10775 0x19bc54886cf04aa 0x228a4f4c0850cea 0x26bc0fbc61f03ee) (w 0x199c1f480f707de 0x21444d89e8935f 0x1f9c59b88d493d3 0x187c3f3880b03ce)) (q (w 0x204c24d88da93db 0x80c4d789ed0fe2 0x199c28480ff01ee 0x24342ce8582935f) (w 0x7dc4908905149b 0xbbc54882510446 0x13ec39341f78cce 0x7dc17f878706b2)))))) (q (q (q (q (q (w 0x1e4407b83ef167a 0x18b43ce867d0d96 0x3e433a893307d2 0x7de333850901ca) (w 0xdfc4f68b8f1155 0x95c48b81d10776 0x1c2417782f91522 0x199c04286750d96)) (q (w 0x2a142198ba494d3 0xd8c1ac82511136 0x7dc53482ff076a 0x1b2c07280f901ee) (w 0x24cc316879d0cfa 0x7de3338509010a 0x29fc2b182930f19 0x1d8c07f89af03ee))) (q (q (w 0x3e4349862d0f26 0xe4499877b01ca 0x7de33384b9010a 0x199c0fb84370881) (w 0xe4499874f01ee 0x142c39241f7810a 0xb5c16842938a22 0x24342ce858085a3)) (q (w 0x202a16bc667120a 0x22bc30f84418a62 0x2a4412a822305ae 0xf2c39287870c76) (w 0xfac1f78413167a 0x1b2c3c880f70822 0xbec1f4862d0f3a 0x22be298880485af)))) (q (q (q (w 0x22bc2e985af0ac9 0x16be0fe89ed0882 0x1fc448287c311b5 0x3fc07b82d70b5e) (w 0x39433a866f07d2 0xf24042803901f2 0x1e4c4b181f70976 0x27a216bc6670c5a)) (q (w 0xbbc17c8a910d02 0x2aaa2d7c0850cea 0xbfc1da836306b2 0x117422f8a850b5e) (w 0xb5c400870d0866 0x1e7433e86cb0e12 0xe433686b90d26 0x12ec04280e501f2))) (q (q (w 0x18b43c9896303ee 0x23fc30f891485af 0x140a16bc66705ae 0xfd41dd814d034e) (w 0x9b448b823503a2 0x2a442e8825704a2 0x184c17782f90abe 0x1e7436587090c22)) (q (w 0x1ae43bd86750d26 0x29dc04280390cda 0x5363c987630406 0x245c56082b3017d) (w 0x94457780930d9e 0xedc1b1835904ae 0x29dc0a682ff076a 0xb5c10183cf07a6))))) (q (q (q (q (w 0x19f436580f70cce 0x1c4c3b1879d0d16 0x19bc34389330ef6 0x21407c80e50072) (w 0x249426181f70976 0x1e4c4b18a6b0f22 0xd7c5b740938c5a 0x7de48b82aa829b)) (q (w 0x24e33281050125 0x64211ac06b0561 0xa3c0d3c3bb034e 0x72c1078a4b06d2) (w 0xda41ad889a85af 0x245c05f81a90776 0x72c042825704a2 0x2a440b38190817f))) (q (q (w 0x117c54280bf076a 0x2004386843308ae 0x1ae435a827505ae 0x19b433a80050396) (w 0x12ec0118b410d26 0x24c0828085046a 0x1b2c38480d30cce 0x258c3ce868b0d4a)) (q (w 0x249426180390f26 0x2fe535862d0f22 0xfd40d78b59111d 0x61c37c88970906) (w 0x1994082808500d6 0xe43ce86ab01a6 0x18b43c889250986 0xe2c36741a994d6)))) (q (q (q (w 0x245c12a42d78706 0x1b3c0d780a70566 0x72c1dd835b030a 0x29e042866f05ae) (w 0x2a4416d81671511 0x27341e980a7076a 0x1a1c13a81a90976 0x19bc33a80050396)) (q (w 0x841008b410d26 0x34c0498105010a 0x1a9435586cb0e12 0xe43c989630f3a) (w 0x18b43c889250986 0x1ef20b3c0bf14d6 0x14c16682db1632 0x88c506825304a2))) (q (q (w 0x16fc44785e90b0a 0x22042b08a730aaa 0x1ac25c88970fb2 0x1b2c0498665020a) (w 0xfa43c987630f3a 0x18b43c889250986 0x69a035c167017e 0x29c48b8369011a)) (q (w 0x72c069808504ae 0xb6c15781f6814f 0x19dc33686b9014e 0x8c1e98b410d26) (w 0x29dc03584bb139a 0x130c01c80bf02ce 0x258c3b18925132a 0x1c2436586ab0d4a)))))))) (q (q (q (q (q (q (q (w 0x1e743c9879101a6 0x214333862d14d6 0x1ae0498665020a 0x24e31c83610c99) (w 0xf244ea86af111d 0x2fe2198ba2814f 0x11644dd824f0839 0x13ec39385190702)) (q (w 0xbb41018b3d0f0e 0x1b3a069c4b90e9e 0xd640b3c251044a 0xbb417f83b506c6) (w 0x89415b82ba834f 0x18ec0bc8a91070a 0x12ec3c383cb0d9a 0xfbc2f180d3167a))) (q (q (w 0x1e4c4b186f507d6 0x1e442e1879b0e3a 0x3dc33b87830cea 0x80c176862d0f3a) (w 0x8ac43640d383fe 0x10cc05f8b988353 0x34c0d48a85035f 0x3dc0d3820303fe)) (q (w 0x19f436586f50cce 0x170c3c989630f3a 0x19bc316879105da 0x1fd2069c6770e9e) (w 0x34a0d3c82f0a62 0x46c08a8105010a 0xd64548816681a7 0x59e17682ff06c6)))) (q (q (q (w 0x6ba0fbc24f1375 0x34a0d7c6770e9e 0x187c49040d381f2 0x23f452c882684eb) (w 0xabe2e4890710a2 0x9d41f4861f1499 0x104c12a8223055e 0xa1413886f90976)) (q (w 0x1b2c08c820f1496 0x18b43c989630f3a 0x45433a83eb0d6a 0x1be2138c3ef0236) (w 0x104c18484bb0b86 0x1e1a13ac25704a2 0x24418481910696 0x12ec20983cb04a6))) (q (q (w 0xed416d83b9046a 0x1a8434386a50232 0xfbc33a81ef0cde 0x2e5c1f5827104ea) (w 0x2494261866501a6 0x1e74365879312c6 0x18b43c881150236 0x414042806b14d6)) (q (w 0x1b2c138827505aa 0x2e5c3c989630f3a 0x21408d866501a6 0xfac5358115020a) (w 0x18b43c889250986 0x18dc5a3409180d6 0x52418485c30f0e 0x24428a84bb0826))))) (q (q (q (q (w 0x258c3ce86cb03de 0x19940698b970f26 0x21408a86750d6a 0xfbc535811b020a) (w 0x18b43c889250986 0x2f437c409180d6 0xfac04883cf139a 0x258c08d8115010a)) (q (w 0x4145cb87930ec6 0x1e4449284c301a6 0x1ac3328a6b0c5a 0x1c340c784ba8123) (w 0x9441158a850866 0x45433a86b5041e 0x7540c840bd8236 0x10d40a5816d122e))) (q (q (w 0x63c25d870d0866 0x1b2c38481190f22 0x1e4c4b1879d0d4a 0x45433786a10c5a) (w 0xa3414780850236 0x130c5cb80bd04de 0x1b2c3c98963124a 0x18b43c8879d0e12)) (q (w 0x1e1a0a4c08514d6 0x2a140f7843b0e4e 0x524128822b0612 0x1b2c38480bd04de) (w 0x130c3c989630f3a 0x2e5c3168791124a 0x21408a86750cee 0x8d205eca6b0236)))) (q (q (q (w 0x1e4449284c301a6 0x19940358a6b0c5a 0x52c219870d0976 0x1b2c05e82db122e) (w 0x34c3c989630f3a 0x18b43c889250986 0x41404281150cca 0x2440358a6b0236)) (q (w 0x19342f38b86817b 0x944107828d04da 0x24c115891705a2 0x10dc22e8a850296) (w 0x145425d870d0866 0x258c3ce86cb017a 0x2e5c4ca8793125a 0x1e4449284c301a6))) (q (q (w 0x1e0c33786650c5a 0x45433a86b50cee 0x29ac08d8105010a 0xeea049c09100d6) (w 0x184418386df030a 0x1be422181a903aa 0x17041eb89170402 0x211c2aa8b6313f6)) (q (w 0x19dc4ca8a850456 0xaec36740bd810a 0x52617883070612 0x29a0a5c5c50761) (w 0x147c29687ed0c46 0x1fc40ef87ca814f 0x5b607f8a5b11b6 0x11dc1f480a70295)))))) (q (q (q (q (q (w 0x15640b684c307ea 0xd0c1dd81c703aa 0x19dc1828727068e 0x10ec08a80850236) (w 0x1b3c1ad83ba8323 0x245c112830b03aa 0x1e1c2ad825704a2 0x10f433781490322)) (q (w 0x24c05e84830902 0x46c37a87630122 0x1b2c0c784bb022a 0x34c5cb879d0e12) (w 0x29ac3c889250986 0x258c08280850cca 0x2f6035862d0f26 0x245c18581d50775))) (q (q (w 0x8041b48b7504a2 0x46c08a8085017a 0x2e5c3ce86cb0e12 0x249426180d3020a) (w 0x1994535862d0f22 0x2f6049809100d6 0x1e0c54285e7108d 0x188c3ec41498cee)) (q (w 0x29c0a586d1031f 0x11dc2ac83e902da 0x9342b184c307ea 0x1cbc54882f1061a) (w 0xb3c0a48433087a 0x1bd408c83050766 0x26543c987630f3a 0x1e4449284c301a6)))) (q (q (q (w 0x2443bd86750c5a 0x19dc05e82db0126 0x45408280850236 0x246332806b14d6) (w 0x24e18683470f0d 0x206a048c6670121 0xb6c23c87bd031a 0x142416d87330a12)) (q (w 0x8c37d80f50976 0x249426180d30122 0x1e4408c86cb12c6 0x18b4535879d0f26) (w 0x1ae332810500d6 0x1f2c46d84951711 0x2465918b370a9e 0x29e30f89d71145))) (q (q (w 0x241a024c049048d 0x34e49080bd8c3e 0x17c42fb83730c9d 0x11040f386570a9e) (w 0x17243f388511016 0xf2c1f886cc8293 0x52630f81488297 0x29cc44e416d81ee)) (q (w 0x45c499418d9042 0xf2c0a58443098e 0x13bc45c414b81ca 0x14f429c814a8323) (w 0x1f2c24a8a3283bf 0x12ec2848b230a9e 0x236c539882f03be 0x204c48a81e70322))))) (q (q (q (q (w 0x7be3f888ab01ee 0x1e4c4b1808502da 0x1e6c38e8791124a 0x34c082806b0c5a) (w 0x5b6298849a81a7 0x5b411ac1e10fe9 0xfe20c6c18d0322 0x24cc08b84c70066)) (q (w 0x93629e85390886 0xf4c126818d0aad 0x3dc1018085079e 0x1d8c4b18606849b) (w 0x80c53b824d04db 0x1e7436587930ec6 0x7bc3168791124a 0x1e6c38e8791124a))) (q (q (w 0x1ac316879312c6 0x118a0f7c105010a 0x20542ac826d02da 0x3dc0f787f31242) (w 0x18b43c9810501a6 0x7be0ee877681a7 0xc72069c66501a5 0x7dc20d424d83f6)) (q (w 0x11fc23d81af0702 0x13fc3ac85410e4e 0x6a41e187870cca 0x1bd43d3816703fe) (w 0x1c743c989630d96 0x3dc3c885c30f36 0x39433786751266 0x3e404282ed14c6)))) (q (q (q (w 0x1ac316879d0cfa 0x14620d4c10501a6 0x59a0d7ca7f09f2 0x80c07286750cde) (w 0x3e42e18a630352 0x41404280d305da 0x1e7433e86cb0f22 0x17a45a540d38c5a)) (q (w 0x34e33380d282cf 0x11fc29e811d098d 0x24cc00284430d2a 0x47607280f9010a) (w 0x6a61f8805b0831 0x24120fbc6231229 0x9b644a81ff8c4e 0x2552137c61f08c1))) (q (q (w 0x9b2138c8dd0a02 0x2012137c2b104de 0x1be213ac7f51672 0x34c137428d81c6) (w 0xabe2fa865684df 0x24208ac1151195 0x1e6c38e89b108fe 0x24641781e1122a)) (q (w 0x24ba141c5c90505 0x172423442b38b92 0xaee2e48372856f 0x271a168c5c913b5) (w 0x172452c42ef8b92 0xc1e2e4898e85f3 0x291a184c5c914b9 0x17240fc430b8b92))))))) (q (q (q (q (q (q (w 0x362e4800c83f3 0x5a009c5c90025 0x172454740178b92 0xd0e2e48a98861b) (w 0x210a1a3c5c90ff1 0x1724527434b8b92 0xd862e484ac86bf 0x2cea1b9c5c912d9)) (q (w 0x17244ec438b8b92 0xed617887868767 0x6aa049c2f10125 0x21520c2c1850312) (w 0x7ec428886702ce 0xee659187bc8313 0x1e021dac6390769 0xe1436943c3801a))) (q (q (w 0x92c333826e87f3 0x131c1568b9484df 0x2a45bc8117030a 0x26c44bb870b0cde) (w 0x155415540a98e4a 0x400e802116ee 0x29041a3400181f6 0x1a4435d80008043)) (q (w 0xf5c5bb836e8003 0x2142aa8aa116f2 0x1e7437a824b01b6 0x26543c9876312c6) (w 0x61613781b50f22 0x3440f38a250e91 0x225438c80011026 0x19c2000c7f109de)))) (q (q (q (w 0x45c48684c707d2 0x4071867716f2 0x13bc392844315c2 0x1c6446d853d0a72) (w 0x22543f889691156 0x36c04280d300d6 0x1d8c3ce86cb0cce 0x27343c88995124a)) (q (w 0x12ec1e983d50792 0x92c316879312c6 0x2a2000c62304de 0x38c1dd836906b6) (w 0x79c3de87fd05b6 0x12bc2a881c703d6 0x14e4277865b06fe 0x225c17a88870a7a))) (q (q (w 0x21406980010fb2 0x1b2c384806b01b6 0x2654492879d0d56 0xf4c1ea89cd0f22) (w 0x18b43c989630976 0x6332826f0496 0x28940ae81210e91 0x2a42054c4ef03ce)) (q (w 0xd45ca81ab0706 0x2de408b870b098e 0x61c0c583cd0e4a 0x2a44098513051a) (w 0x21446d84ef15c2 0x1aac365826f01b6 0x1e444ca89250f3a 0x14f433384f90c5a))))) (q (q (q (q (w 0x1f2a01ac24b00d6 0x213c0f38a331646 0x6a4146874d1026 0x36c04284b9006a) (w 0x18b43cd871d0f26 0x14f433384f90a12 0x22ac38c824b00d6 0x199c00083b112d2)) (q (w 0x188c12580db01a6 0x15542f4888e806b 0x2a63b1896307ae 0xa32068c4ef12a9) (w 0x34444389d50352 0x14f432b80a90e9a 0xec401a889705ea 0x156406d808501a6))) (q (q (w 0x1c743c9866704de 0x13e4284862d0f36 0x1994125806b0002 0x2d6c11489ea8003) (w 0x36c04281851362 0x2734000879d0dea 0x1e4c4b184bb07a6 0x1ac23f826f0c5a)) (q (w 0x5c3a440358496 0x12741af800d0153 0x20bc4cd80d18952 0x1ac01a84f70a72) (w 0x258c4e688db09de 0x1fc4137862d0f26 0x38e333824b01b6 0x38c2638b3914b5)))) (q (q (q (w 0x258c13789cd11b6 0x18b43c889250f26 0x36c3f88001060a 0x1d4a071c6670496) (w 0x15041c2838104ee 0x184c53a87a7061e 0x29fc1eb82050402 0x36c04280d30e9a)) (q (w 0x1e7437a866704de 0x18b43c9876312c6 0x92c03584f90002 0x10cc29e80908317) (w 0x184c5bb866e84ef 0x27ac3d381150452 0x144c0488725070e 0x142427c82770316))) (q (q (w 0x21403587f101c6 0x1bd4333826f01b6 0x18b43c987630f3a 0x63a048c0010496) (w 0x92c04880d301b6 0x12a424e8a6481b7 0x62e311809081c7 0x3400b80130eb9)) (q (w 0x20c459c88dc831f 0x178448d8b6684ef 0x2aca156c8470456 0x58c0208423083e) (w 0x223c0f084ef0aa2 0xab419d881b110e 0x34c31582770c46 0x26543ce86f500d6)))))) (q (q (w 0x24400083050f22 0x258c06d826f139a 0x246125862d0f26 0x46429c8035098d) (w 0x1e44492806b0122 0xd6000824b0c5a 0x24632d83a70611 0x62c44b8a71111d)) (q (w 0x34c01a84f9030a 0x1994000824b00d6 0x34c31188908003 0x199c00089150496) (w 0x3 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,544992735355641897),(2,1805979735667294212),(6,119860593524869),(7,1491011),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(16,9408668240540366897314),(19,8560118009301034123397),(27,13208337187768711176199),(30,128450951049373550557331463),(32,972878685320454279),(34,591805464962424588981524570308),(36,1035923583082487951),(37,76774132169421089427153031),(47,89464348029139843910148101),(54,178283314408939000453610389508),(66,548888),(71,126035128835749417312296977),(72,140199276593311),(73,15238406774648604123174),(78,544759511306622051278887469189),(80,887303695062114436),(83,1148556999911718942),(84,76170370343991457789018236),(85,370272078236985594391291418254612587675654),(91,65289705718876147916415126),(94,139654956302436),(95,1567320846287626268),(97,170982246203442),(98,53199193175658590463164552),(104,1135026966892191868),(113,1144034166146932862),(115,1823994134915129350),(129,421967749342159460831587756568784098344964),(130,6198651001501764984857),(138,1396163717401862163),(142,465523892145839736004465362548655567077382),(153,118761685508243),(161,963870386419859607),(162,13245230659421577183240),(164,1148556999911505944),(165,465523892044420259741250120420371722575903),(166,1387177408666705956),(178,389300641935207681905832873525591345864708),(179,140203236565158),(180,2150128559605231334346751075393563),(182,139101711081625),(186,120407060562067),(188,28317776298909169624835092882556359134184931999748),(189,118211392749703),(191,136903694680233),(196,89618654216292),(198,77078355742024235951046684),(199,1035947774888738918),(200,13490192537),(202,1148518521434792086),(211,995382387389218844),(212,99135754523020228232028167),(215,7221399462647875081333182659067932),(218,206716307021865),(228,9372081014208897974367),(239,56826646990458045380776853892007108639),(247,74961518347386320195920024),(248,905324691513933977),(249,257522055762161382530610438152),(250,14496768145),(251,12147720299),(252,9408879910273145970824),(255,138550612820068),(261,10773132750418941878276),(262,51177306242105847302383458256748167174),(263,10773348927599370608644),(270,828761848849604741),(272,1026919682631049348),(281,10847144907794660253702),(282,725165312181518364),(284,1040432680737775752),(287,69823362217059870284521639),(290,819750800968704134),(291,1035923583082487942),(292,1035927981531652230),(294,104465954168995),(310,138546787418164),(312,1144035261899849800),(314,702645659341406236),(315,1143998426447937566),(321,102266259734690),(324,589428548463732511108972005697780283940902),(326,32039965697034236815712262),(329,119688268305299409180672066),(330,128452353101016640017170444),(335,779213455983091866),(338,1067474069577007261),(341,6004321182859828938078344638955526),(343,17114652847),(344,98964368818228),(345,631425893301488660818970255510),(347,9298230997419579277484),(348,886396201694690895436865437737),(349,1139514621251829917),(353,77077507326957617738391702),(360,851279847053607069),(363,1783483730783207455),(375,9298230997419579539660),(378,810717205783543838),(380,1148544910116536479),(387,1148522920622260386),(388,1148513574035144863),(389,9408668240540165488790),(390,65894390187793823386845316),(394,257522661221262928768196198422),(414,1116994424628510761),(415,7261835529744121302002566739337252),(416,1531279404817883213),(417,140200014872738),(418,1010191111911895880212456988738),(419,1148548759145513122),(420,140203236188319),(421,76473265994280557752893597),(422,126035017979635242799349786),(424,1135011022027194523),(432,119860794368133),(441,544742584684935975686997483670),(446,1135011021691650204),(453,71939646596761015184359593),(456,38387195256937462955900969),(460,9298059832589212622917),(469,76773504944086089634857102),(472,83571205636120),(473,1040433780048076967),(474,1860055372157902903),(476,990890884805853200),(478,586853704731496090487578239174),(481,65894058146388948185825332),(482,7268841412844082880644),(483,896305396087570564),(486,122407650373614628820762655),(491,107606942200102012205047885),(492,11953940561512800755716),(495,1026937276964864197),(496,954875284611965060),(497,1026932878649892996),(498,1026937276696404100),(499,1148556459015700687),(508,14905446627756328017964),(511,127008090284233),(513,1121523315305422983),(515,140201759989950),(516,963883583378350214),(517,1035941177416278150),(518,1035945575462789254),(519,1035945575865442438),(523,900819439598608453),(540,139648446701596),(543,109963310497864),(544,1139536064882180124),(545,15053020595190753755202),(547,923326993851793540),(549,932334193106534532),(551,99135643833552435346219033),(552,986377388634980484),(553,119860593524899),(561,9371972920119111884869),(566,981901280825409620),(567,108202698242201285109932073),(581,120960776265929),(591,1148545462221480112),(592,8781582534722819711121),(595,7637744768021773295756),(615,118761685573767),(617,9187518998432269648040),(618,972895730502197383),(633,1121523864054464665),(640,1144033612632408136),(651,9371972920119112179817),(653,140203236450505),(665,139101979771037),(677,120960776249545),(694,108202919607636520111628361),(698,1076488417469587590),(699,17114800359),(705,1148545463832068262),(720,1040457421293019305),(733,1121515067961442473),(734,9150634525732254580777),(735,2089167),(737,27716837426),(739,1135037413527748780),(744,1639378441399271468),(751,1035932930072174726),(754,1648378493358686254),(761,17114652879),(778,2695489),(794,8486475169637231820934),(798,83571004309528),(815,140203236245679),(820,1751936540138848260),(821,136897519493157),(822,1769950938648330244),(823,1787965337157812228),(825,1751958533056086060),(826,1823994134176776196),(827,1842008532686258180),(828,229254349103172),(829,3514711),(830,3547445),(831,1860016886029533206),(834,7951437456570546440298380358909958),(837,3547409),(839,3219733),(846,3514649),(847,3547417),(852,3514655),(853,3547423),(856,9297992271997732044824),(857,824258248752439446),(859,139100301328436),(862,3285287),(866,3449129),(867,3481897),(868,257515709381291302889053274120),(869,3547433),(870,144294679154210597108698960016868626284550),(873,1819512527466643500),(874,14499618272979467206722),(875,14794766178158820032578),(876,8412670170691841892436),(880,13208413748962578186278),(882,3416373),(885,31435797966661148203360264),(886,11474343214599618478088),(890,3547447),(891,229256362475570),(894,756685010740740136),(900,3547457),(904,3318111),(906,968375087236669593),(909,3481929),(910,3514697),(912,255046176864326375480163336233),(913,14757962780698666025018),(914,14610298737421724516418),(915,15053110685878018850874),(916,14905536733288342437946),(917,1026900988382969956),(918,900800198816596040),(920,14765236369),(923,2941269),(925,32644834507276464907952164),(926,31133566489239492302766102),(929,1139529466739499168),(931,954843394345042004),(932,1134987379439861884),(933,76169005104757981714546742),(934,307041169708493860410606764060),(938,1143994578694602878),(939,963850593599782998),(941,819735405523927094),(942,1035908187637710950),(943,684627416702812184),(945,3416421),(946,3449189),(947,3481957),(950,12148039800),(952,3481959),(955,9150575970139931672728),(958,1765480330611507246),(959,1026940575633997924),(960,810728206269186100),(962,657604719426961424),(963,227057339220018),(964,3209981195945246973981),(965,107598382910851808959569961),(966,126034354072493372836585513),(967,138548934582325),(970,3449209),(971,12581165904211053658180),(972,544994935452770340),(975,1026930674324283433),(976,1117012568181407864),(977,10957852425724613115940),(978,9150409303414520447096),(979,1396163716932059167),(980,138551150149807),(982,3121473),(983,1544768760739938326),(984,972888033719558280),(989,484579372508127609298420768501293839138852),(991,1148521271623147677),(992,8486403092793753395252),(1001,13208413748962577801223),(1006,76169005104757981714522166),(1007,1148547662855143593),(1014,981897982155882520),(1019,139102986404013),(1025,139654889177209),(1038,9334953321283770163254),(1039,711649014467035166),(1049,2941237),(1051,824251651280019591),(1053,31133566403654604560826376),(1056,17047715961),(1059,13208364209366676987945),(1061,1878069770868924493),(1063,229253879308365),(1065,7969898756287098986646),(1067,990909029970157728),(1069,98966516506685),(1070,9150490359409638965264),(1072,74960817064825511073480744),(1074,881444743842984925567394422825),(1078,51509735027119074550266492286327111684),(1079,14765719759),(1090,140203236188329),(1100,1040432681274646678),(1101,2150190453584585897409895756611588),(1111,1139532215181967388),(1112,1035937876733272169),(1114,2089071),(1116,14497161376),(1117,900803498021822473),(1118,125737693547830018713509961),(1119,140203236565190),(1120,118208171581587),(1121,828748653367836808),(1123,1116972980930379896),(1127,4464580466589988864008),(1139,14765695177),(1146,981902380337037398),(1152,14429659281),(1161,1035946675981107400),(1169,846777897163497605),(1170,3383639),(1171,2810185),(1172,3383607),(1173,18740379517029239962648584),(1174,3416445),(1176,131401304367238),(1177,1842018981268332550),(1178,154487222747158),(1179,3468379716618840883208),(1180,28412966823192977729568785),(1181,1396149973036736534),(1182,11437373172956055117855),(1183,118761685508249),(1184,1540278906014588959),(1185,1148518522441425049),(1186,16711122996),(1187,12147720312),(1188,7969822189595405762696),(1189,13208364209916567396422),(1190,119307280253000),(1191,119305065267224),(1192,2810197),(1193,1337603178216423456),(1194,14765719753),(1195,833250051756556328),(1196,1044953874296242312),(1197,119307279958088),(1198,2941271),(1199,2548021),(1200,1148519072331456662),(1201,3416405),(1202,977367990826237982),(1203,1044953874296258696),(1204,76166975773704256911294488),(1205,16711753912),(1207,130857723297873),(1208,977366891314610204),(1209,16979525716),(1210,16979230772),(1211,262470492037476332793191841836),(1212,16979525684),(1213,7933005284632488460420),(1214,846777897163530409),(1215,70125040170545079710187655),(1216,118761685901513),(1217,833250047327371304),(1218,6825997952930667626524),(1219,120960775872669),(1220,9371635123209427206198),(1221,833258850064728118),(1222,14497210528),(1224,3514709),(1225,139102986403949),(1226,3383655),(1227,2941285),(1228,139102718132429),(1229,118761215746201),(1230,120411020066971),(1231,8080394567646874615950),(1232,1071984268623323333),(1233,120960977182867),(1234,1139538263033618601),(1235,101166009729078),(1236,13208332683068834390054),(1237,16711868566),(1238,1121498015665127448),(1240,311992929939422357805041467422),(1241,99135754459968184181399577),(1242,1387141674270367780),(1243,76771438552926975259410462),(1244,139102919057565),(1245,1396149973036736550),(1246,1540287703248609302),(1247,2810167),(1248,1396185707164639270),(1249,107598124629397786098835497),(1250,130857454665901),(1252,120960776314949),(1253,3210048751039303434262),(1254,1531279404817883209),(1255,98966516178969),(1256,99135643779503741924089881),(1257,7010605009111549714582),(1258,8412616116498780954676),(1262,120960977199261),(1263,267426484283635815526437519368),(1264,255046176679795867854066466838),(1265,7379454324941129851014),(1266,1481701871268839432),(1267,1337586683192983560),(1269,1396163716931960863),(1271,62870636653085369849487502),(1272,7674624745369370738828),(1273,87421711728787),(1274,1396146124410314777),(1275,136904701575352),(1276,2941225),(1278,1396146124611698719),(1279,6653085960294883082864707490095172),(1280,113260906021007),(1281,1396163716931960851),(1282,188026622500934),(1283,170979897163798),(1284,1144030862040801305),(1285,127558852092039),(1286,113260906135695),(1287,89464347903039054343880729),(1288,963859941059395735),(1289,1121523316177813670),(1290,9150553435095270719608),(1291,19949194611139032089935876),(1292,1540287703718486089),(1293,12654934849062871531528),(1294,7969822193993922060423),(1295,187472571580438),(1296,120411020066973),(1297,1121524414547656776),(1298,7969898764533436194949),(1299,23019331688),(1300,16980336794),(1301,846777897163235461),(1302,8117414171977224282269),(1303,103375259109585343207776264),(1304,7932928701997742473352),(1306,257522661221276439567078309910),(1307,108202919607636519171989542),(1308,7010550965916021211281),(1309,77076031591943567542861958),(1310,17114316911),(1311,139654620749944),(1313,824258249356419222),(1314,13208364209916567396390),(1316,792721505079361672),(1320,1693492011779170345),(1321,2089023),(1322,1396256080472236054),(1323,1148519072331456665),(1325,9297978755151536250903),(1327,9298185943824139460677),(1328,7969961814928219381907),(1329,1697904891965882375),(1330,1144034165945630846),(1331,983009019136208714960300400665),(1333,544992735825420310),(1335,37480722203628425615786028),(1336,2089191),(1337,17114259615),(1338,26296571794562482897608708),(1339,1603340298196131876),(1340,13758627997),(1341,13134568226422474448964),(1342,1044945627757707400),(1343,13134550210374026240036),(1344,1540281106178498585),(1345,99135754491495030974652441),(1347,1860038328989442073),(1349,1261055726500126728),(1350,104465886789671),(1353,127558852468911),(1354,140203303690438),(1355,972895730502393991),(1357,10921224683490514378760),(1358,31133566412661804285370376),(1359,10367538587771379154952),(1361,70126220906306276918108296),(1362,2941239),(1363,2029313002488157380616),(1364,257506036793998641153001570312),(1366,14428987415),(1367,15385071003414905503812),(1368,7674633752568625479820),(1369,8560329690579020873862),(1370,8412679160296561352741),(1371,574473094970082798742581878982),(1372,118210789040281),(1373,7674633752569565028492),(1374,17114194079),(1375,108202698242201286787850313),(1377,196269000269892),(1378,4706088535477877643381044008779910),(1379,3468379733113528819743),(1380,13208337187768711651407),(1381,99139887170170534710812740),(1382,57128534157826009028919432),(1383,7674638256168252850309),(1384,855785096552505513),(1385,118761148981408),(1386,66194592298161547586437254),(1387,136900472963112),(1389,76171108312835801694470316),(1391,14429708441),(1392,972878686863958151),(1393,70126220762173494038659208),(1394,7969822190145161535621),(1395,972895730301067417),(1397,262470492295739762522475372550),(1398,15237506058024617820198),(1400,13208620914545437368393),(1401,886422498893990006202122821705),(1402,37480722203628425615786021),(1403,12654934865557425012774),(1404,227054990180374),(1405,129757942980784),(1406,14430052512),(1407,1540278906014588953),(1408,1860043276791914518),(1409,107598235323386772274618404),(1410,118761215746193),(1411,15827774829740914409480),(1412,14497276039),(1413,120960775856281),(1414,7969822195093433688197),(1415,14765260881),(1416,138555176222820),(1417,529893651406141811864989008023),(1419,1878068121399894053),(1420,792717656788680840),(1421,136904768422041),(1422,9408695257739077869718),(1423,14765711561),(1424,17114456254),(1425,14765260945),(1426,14429905049),(1427,136903627563161),(1428,262470492037476332790507159556),(1429,99135754523024077261185092),(1430,70126220897290830721892486),(1431,10920940888539705516040),(1432,118761685704851),(1433,954848888547090457),(1434,116558701961241),(1436,13490184345),(1441,17614096571487847391846150224063021060),(1442,17114292379),(1444,11437373172956055117849),(1446,2924853),(1447,10330505461644010897425),(1448,127008090284239),(1449,89464348029142593159110664),(1450,1396185707164614678),(1451,17114652862),(1454,11437445230550093045801),(1455,93695551328666361425813529),(1456,10330316306611169271816),(1458,117111948312733),(1460,70124486754712069675884677),(1461,11474329710398611537961),(1462,11363649245956354228265),(1464,14905203422929881440260),(1465,12544348975607361216585),(1466,10920940921525658525704),(1469,17613609726801645310645872814238875652),(1471,855784546662424726),(1472,12617964789823162097671),(1473,15089756444154457636868),(1474,972888033719558297),(1477,6789163015433339715717),(1478,14610298722576773791788),(1480,14647097636781151109126),(1488,50176177573767325092659228),(1493,99517077618728)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2751072,get4 s2751072 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2751072 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd600081050fad 0x1ae11e85a70b05 0x225c069c0f10fe5 0x4161768a6281b7) (w 0x61623f847b0829 0x26f20c5c1051265 0x16e44ac426f92a2 0xfa450242ad8112)) (q (w 0x13bc04487b102be 0xd7e00983c286b7 0x175c2b24369802e 0x15021b7c5b1042a) (w 0x1bf21eac433086a 0x157a209c00d002e 0x17dc32b441f8aaa 0x1f6a211c54f0c9e))) (q (q (w 0x10d6440843381e2 0xd5418e81b31625 0x206a21bc30b0506 0xba21dc7d101e2) (w 0xcc263443d812a 0xc9401a44578cee 0x115c5454035864e 0x131a22bc0df0216)) (q (w 0x4644f581151706 0x11764d88443070e 0x7c40298a2f11b5 0x20bc07f81e102b2) (w 0x21f423f853d098e 0x4c054445f8002 0x20453e40a9801a 0x13d406c85b90e92)))) (q (q (q (w 0x154405a81bd0376 0x17bc25184930cba 0x20bc0ee8a790152 0x11fc22e84f70a72) (w 0x3ac57f881307d2 0x18ac25f84b70fe2 0x189c1ad8a5e816b 0xf4c0ff44618662)) (q (w 0xf240118461016a 0x1bd44b189250976 0x18b43ce87930f22 0x199c420887d1156) (w 0x214a05ac00f0002 0x15ac119446189de 0xc3c188838508d3 0xd8c36944798982))) (q (q (w 0xe7c1bd448186b2 0x14840b9819d0382 0x11dc26380a901fe 0x1e9c417845d0d9a) (w 0xa0a1bdc89505da 0x19741d3839f10c6 0xdec27b80a90bde 0x64452f88db06de)) (q (w 0x79c41783d514f2 0x1fc440987590f4e 0x3940c5810505da 0x22ac44a80f101ee) (w 0x8c333884110fa 0x258c49284bb0792 0x1e743c987910dea 0x400780b50c5a))))) (q (q (q (q (w 0x26c422b8442816b 0x115e0f381f086f7 0x8dc3a482d11245 0x93418e81370262) (w 0xdea241c3a512c2 0x120c417853d0a72 0x3bc07583d31026 0x1a7c4b189250976)) (q (w 0x18b43ce87930f22 0x2484464800110fa 0xdee05a80350cce 0xbc18182a30685) (w 0x4843a4800b042e 0x2242778ae102be 0x443e83c914be 0x1ac486402f806a))) (q (q (w 0x243224dc3e907de 0x1f7444c82230dc2 0x127618284c701fe 0x236c254c4ef1709) (w 0x265424e83e90936 0xbc25d8735124a 0x21f42ac837b0fe2 0xd433389210002)) (q (w 0xbe33381ff016a 0x7c441781df11b5 0x1ac440981e714ae 0x12ec07880f70fe2) (w 0x1e4c3c88963124a 0x2484017862d112a 0xc14333887d1192 0x1eda017c001016a)))) (q (q (q (w 0x1ca437b40b583ae 0x45426384790702 0x3ec53a800301aa 0xfc42634003810a) (w 0x14f429c845c81ab 0x20140f081f081f7 0x13bc156437b8fea 0x11762aa8560855b)) (q (w 0x23f224ec3a71639 0x188c01744ad937a 0x1f3c07b87d88983 0x3c43f34503939e) (w 0x3ea2abc88d0a33 0x7742ab843b07a6 0x140c29887770c3e 0x18ac25f84b7086a))) (q (q (w 0x1e7437a800f005e 0x12ec0118791124a 0x1304316879312c6 0xe9e1d3865e8aaf) (w 0x14c42a684ef1039 0x220407b87ff03ce 0x18b43c989630976 0x158e01785570982)) (q (w 0x21c22b5c16d13a9 0x3fc230458582da 0x171623f85af898e 0x13fc37b84790b5d) (w 0x11e63d385c51362 0x11fc242894b0465 0x1ca44d882730126 0x1afc4ca878709fe)))))) (q (q (q (q (q (w 0x11e445784228127 0x24c2ad82ff06ae 0x18fc00089cd0b0a 0x1e44492867d005e) (w 0x62c3ac83d50306 0x8c08286750d7e 0x258c072800f0976 0xbb43d381e70f26)) (q (w 0x18b43ce86f50ac6 0x3fc25640938aae 0x108c15d849d074e 0x2144220882707b2) (w 0x1e9c1ea81e70126 0x62c176870f0eb2 0x1bd400781830ad6 0x8c3c889250f3a))) (q (q (w 0x18b43c989630976 0x158c01785570982 0x47c09283c28127 0x153423087430a3e) (w 0x3ec40d81e115a6 0x275444684ef07a6 0x273413a427390d2 0xbb407b87a71016)) (q (w 0xbc000809304e6 0x24943ce86f5001e 0x258c25d80230f22 0x155c260862d0f26) (w 0x46c06a40238ac6 0x8c30f802e8127 0x8d60f382348047 0x2f44b189cd04ed)))) (q (q (q (w 0x22b444b82ed0f4e 0x1e4c37a85570046 0x1304017862d0f3a 0x2f615d864e8047) (w 0xc1c2ed85030a62 0x1fda139c3a31072 0x1f5413ac3070576 0x9cc28180f10a62)) (q (w 0x15b213bc65b0746 0x275444384bb0e6e 0x16e457d43c38ab2 0xb9c44783c307ab) (w 0xac418385e90bb6 0x18fc00088691072 0xd6c40243c38bc2 0xd6e0f389850ff6))) (q (q (w 0x214182823503be 0x29a1ecc0f7028e 0x472053c18d139a 0x5241e9894b07ee) (w 0x77c2f4819111ae 0x3dc1ec80a70a72 0x258c49289950976 0xf0c31687930f22)) (q (w 0x432b865b0bc2 0x9dc0a38085060a 0x29e01784c10046 0xaec00a800b103d) (w 0x1fd40d388370846 0x29cc31f82351032 0x1cb20c6c65b0746 0x1d520d3c0150016))))) (q (q (q (q (w 0x5641b9807d02de 0x23740ef8831024e 0x79c298883703e2 0x249425d80f7102a) (w 0x18b43c9879112c6 0x219c06d88970656 0x8c053887f119a 0x8e000802f0982)) (q (w 0x19da017ca2715fd 0x53c06f80ef1702 0x3bc33740a78232 0x69408a83130076) (w 0x1bd434f8925014e 0xbc316879d0f22 0x7bc41740a78232 0x204c284862b097e))) (q (q (w 0x184c1eb81fe834b 0x258c3ce86f50f4e 0x69431687930ec6 0x1fc4017847f0e9a) (w 0x13e425b86671156 0x1fc20d2c00f0046 0x8c0d2851501d6 0x199c4b441a58c46)) (q (w 0x77e0d281470c46 0x7c20ffc6231155 0x9de43e88db0662 0xc00e841d0c46) (w 0x1e6c37a89250e3a 0x18b43ce87930f22 0x1d4c388868f0d7a 0x144422c845b0ea2)))) (q (q (q (w 0x13e400089b10a82 0x77c0a3800f0046 0x117a001c1a5046a 0x45d583310c46) (w 0x1e443cd89250e3a 0xc33381df8c5a 0x77c4d84003834a 0x13e400185150a26)) (q (w 0xe0d2800f0046 0x2eaa0efc66703fd 0x188c40943c38002 0x249407a80fa87b3) (w 0x18b43ce87910dea 0x79c1ec84418a26 0x10fa22fc00f0046 0x285c00e81f1083a))) (q (q (w 0x27ac08a84c70076 0x1e6c37a89250e3a 0xe1c316879d0f22 0x3c3a6845908b6) (w 0x11041988119028e 0x199c0ef83c308be 0x3c0d280030a7a 0x10da001c02309f2)) (q (w 0xc0c10883070042 0xb441838ad08043 0xc82010c02106ea 0x25f208ac1fb1422) (w 0x6961d1830705a2 0x50416880d70339 0x2dfc18e823b046e 0xc0a0a0c115034a))))))) (q (q (q (q (q (q (w 0xc1c1088437959a 0x10fe359831d02a2 0x10da220c23b0d65 0x110221bc21100fa) (w 0x840a044418256 0x12fc3118483022a 0x8407583d88043 0x861e180350762)) (q (w 0x57a08ac31b0cb5 0x117e044814189de 0x1d8c2b080f50415 0x236c52f89a90ede) (w 0x454185828508be 0x88c11e890d0aaa 0xd43138001087e 0xf3435a886304da))) (q (q (w 0xf0c0f383d90a26 0x51c3118969010a 0x8c28486670042 0x1d221ecc003060a) (w 0xc740908307086e 0x2c1a21bc8630d66 0xfbc0ac877300a6 0x8f448681151352)) (q (w 0x9dc1e784370446 0xd4000826d106e 0xf0c010862307b2 0x8c28480030cce) (w 0x110c05389b08007 0x8c27c85110526 0xac2010c02f08fe 0x206c4fa861307ae)))) (q (q (q (w 0x3ac281874d03ba 0x1bd4017847f09f2 0x1e4c3b189630f3a 0x220c3ec80210c5a) (w 0x12fc25b87770046 0xc01185090c56 0x1f041f484a88043 0x1e444928a71098e)) (q (w 0x78440d81190c5a 0x206a017c00110d2 0x26f44a080ff093a 0x221c157888f0f82) (w 0xf6615d8422814f 0x1ada211c0930519 0x1ff42118185079e 0x24943cd871d1106))) (q (q (w 0x13bc443862d0f22 0x199c44a802f0a9a 0xc01080230a12 0x1e4449280a707b2) (w 0xbc2a684ef0c5a 0x14240108667112a 0x8600188390046 0x6aa017c2730cb5)) (q (w 0xa340c38117014a 0x15743b286a6814f 0x22f2053c4b9014e 0x1554053418792c6) (w 0x220c2e88a71111e 0x225430f888d050a 0xf343bc80a78a26 0x7ac3fe87bd0a26))))) (q (q (q (q (w 0x14f444181c703ce 0x196c1d183d88357 0x1de405383b884e7 0x1ff428981cb079a) (w 0xc1c01781ab04e6 0xbd429e865b06fe 0x844408667112a 0x142400188831072)) (q (w 0xb9c14140038046 0x1ac452b402185c2 0xbe0a3887d105e 0x13e42a089330eb1) (w 0x2fc0c5874e814f 0xa0d5c105014e 0xe8c13a43b981e2 0x1f6c33387f10cb6))) (q (q (w 0x14241dc87d50f9e 0x9d600180f70046 0xd6c442856d1019 0x204c32b85e10292) (w 0x79c3ff87fb0cce 0x265449281470002 0x29a0a4c62d0f22 0x61420e84150066)) (q (w 0x22aa1adc79b0e3a 0xabc45243b9903a 0xee420a83ef07b2 0x153c2778495113a) (w 0x20f433388ab0a9a 0x18b43cd871d0a12 0xee601182750292 0x47406ac11701a9)))) (q (q (q (w 0xbe0c6802e822f 0x47641a827310f9 0x63646d81a704e5 0x126c139888510a9) (w 0x7c40c6841507de 0x116c08e832b106e 0xbc29e874d08b2 0x142400083b90cce)) (q (w 0x1c740a3808509f2 0x9d40a4862d0f36 0x29c4406402f8046 0x187c405856d023b) (w 0x195c2a685e112e2 0x52401786671026 0x14243168791132a 0xc07b82750046))) (q (q (w 0x1ae42348786805f 0x3940c5866d0e4e 0x131c1c9838f01f2 0x6ac08c893d0622) (w 0x8c27c80010cce 0xc1400782ed020a 0x1e44492879d0dea 0x3dc001802f0c5a)) (q (w 0xe6c14140038006 0x26240b0402f8742 0x140446e8b0d0112 0x199c3118920820b) (w 0x225a0b0c0030293 0xc3f9816101e2 0x63630f84628317 0x2054289811704e1)))))) (q (q (q (q (q (w 0x14240f081e71062 0x1e44492814709f2 0x62c0b088970c5a 0xeea0d3c0230006) (w 0xb5c0e88261059a 0x81c03481fd05fa 0x19a4483868314fe 0x39411e85a10cde)) (q (w 0x26f406a841d121e 0x1d34082845908b6 0xcac0a388cd09f2 0x1e4c3b1879d0e12) (w 0x6c0d3879b0e3a 0x49c418898900fa 0x3fc26383e9115a 0x225c3168791124a))) (q (q (w 0x21fc333818b02c2 0x9c601180030002 0x144c08b85010a99 0x49c4188271022f) (w 0x51c45684f90a12 0x225c3168791124a 0x8c001818b02c2 0xd6c0824271834e)) (q (w 0x13e44db845908b6 0x9d6456832b119a 0x41422c845b13fd 0x22b419588cd0e9a) (w 0x14241388275022e 0x1e44492814709f2 0x225c316879b0e3a 0x21fc333818b02c2)))) (q (q (q (w 0x69c01180030002 0x10440c6835a822f 0x22b419588cd020a 0x45c29e847b034e) (w 0x62c0b088970c5a 0x443f86671242 0x243a082c0230006 0xbb43d341179132)) (q (w 0x62c07b81aa8317 0x225c316879d0dea 0x2334333810502c2 0x29aa001c0230006) (w 0xaec0ce40238222 0x5862468656820b 0x176c159418d881e 0x2f62f880bc834f))) (q (q (w 0x15e420741ab8bee 0x2a34522427180a2 0xd1c5ab85e110f2 0x187c0d38877060e) (w 0xa743274275906a 0x16e417385db04d6 0xb5e0b78372853b 0x188c417810b0fe1)) (q (w 0x29ac07f81ff12c2 0xbd20ffc0030cce 0x1f6453582f58216 0x77a0ffc00303fe) (w 0xbd43ec4035806a 0xc0ff8a6b006a 0xd4011863c806b 0xb5c41040358006))))) (q (q (q (q (w 0x169c54a41df8e5a 0xbd6587841c83ff 0x1f4029845f03be 0x77e07f815900e6) (w 0x215217ac2f506f5 0x1cb41f782fd94e2 0x117c17a81df002a 0x564039807d00a6)) (q (w 0x13bc4a441df81fe 0xc4624d88da85eb 0x2eac198845f082d 0x18b43c989630976) (w 0x199c0008a6b01fe 0xab21adc003006a 0x156425d89d50792 0x131439f82b112c6))) (q (q (w 0xac21bdc00110d2 0x1f021c7c887139a 0x1cd449284c31132 0x117c0008869071e) (w 0x260c440837b01fe 0xe3a1bdc00110d2 0x258c40d81e108c2 0x29ac3c980ff0232)) (q (w 0xd6c434837b0c5a 0xc01a86670002 0x12bc2dc860a86b7 0x1dcc33d84c286f7) (w 0x24344d483ef071f 0x1d2c46d8223047a 0x117c31188ab04da 0x199c53580ff0786)))) (q (q (q (w 0x401a89830006 0xfac14681de84db 0x21422f839904ee 0x3fc5d58331028e) (w 0x296c0f080010a12 0x249438e84c30c46 0x1e443cd81190236 0x9b4182862d14d6)) (q (w 0xd6c00180350cce 0x9b6044829c83bf 0x26a213bc3eb0519 0x223c44387c1071e) (w 0x1f7c190822304da 0xc2c2ed82e70562 0x443489831102 0x29ac07f88951072))) (q (q (w 0x199c1ad850903be 0x1ff2136c003006a 0x13bc443827707b2 0x24942a6849d0986) (w 0x18b440d879103c2 0x3fc13681190236 0x77c41c889514d6 0x214333835b0a12)) (q (w 0xd60018035028e 0x77e1b1820705fd 0x69a136c4fb0ded 0x1fc41a187d50a62) (w 0x3c421a85030faa 0x29ac33380ff05ee 0xf620d3c0350006 0x1fc413bc531093a)))))))) (q (q (q (q (q (q (q (w 0x7743ea80ff0cce 0x4643e880f70f9e 0x69c011803514d6 0xabc1ec40238006) (w 0x1fec2988274834f 0x203213ac86b10fa 0x117c40283ef00d6 0xfa40f389850ffe)) (q (w 0xfbc0ff88a480d7 0xaca0ffc3e9113a 0x2032146c531054a 0xa3440283ef1132) (w 0xcac4d3830b0622 0x9d4035846103fe 0x1e444ca80ff0002 0x1ae07b86670c5a))) (q (q (w 0x21f440c82770ff5 0xb9c30241ff906a 0x243213ac5a70bd2 0x236c1f7828d94e2) (w 0xf6214ec0ff08c2 0x14c4410849d108a 0x69e29881a6854b 0xa0c0ce835316ad)) (q (w 0xe044dd42af8576 0xaba119c2330da6 0x8cc15482bb0fee 0x20a430f882703be) (w 0xbf429882ed04ee 0x1bd414e82a507de 0x1ae433a879d0cfa 0x21401c80f90cda)))) (q (q (q (w 0x7fc23080e5028e 0x8d407f80010cce 0x2494261806b0232 0xc535862d0f22) (w 0x9de011803501ee 0x9dc40283ef0239 0x46411a81ff08c2 0x3fc00080f700d6)) (q (w 0x1e4449284c30cce 0x8c0018a6b0c5a 0x4c2094023806a 0x8c0a48896806b) (w 0x1ae01187f301e2 0x21fa08ec0230291 0x76407f800108c2 0xc53581191062))) (q (q (w 0x225c07b881500d6 0xa0a0a4c023023a 0xaa40ffc2bb145a 0x174c48381df0466) (w 0x219c43f834b0bb6 0x2484298890f05da 0x52446e83ef0cce 0x408c883103b2)) (q (w 0x1e7433e86f500d6 0x1ae433a80f7102a 0x130c01c80f90cda 0x29ac3168791124a) (w 0x225c07288cd0006 0x45a01cc023023a 0xcac22f88dd07de 0x443f8039115a))))) (q (q (q (q (w 0x130c53580ff00d6 0x8c3168791124a 0x4940ac40018006 0x47c16b400380e6) (w 0xe61e88b428047 0x1ae06f80ef0ced 0xbd208bc0150045 0x15541eb411d8112)) (q (w 0x5620a4c76312c6 0x153a119c0f7046a 0x274c14142778946 0x19bc149429d805e) (w 0xa9625d80e501f2 0xabe1f78a1b0985 0x2158c1e708c1 0x199c0fb40018cca))) (q (q (w 0x9ca0fbc0011122 0x2454159c53103ce 0x216433286671232 0x18b42e1879085af) (w 0xb5c40742f585da 0x229c07880f70fd6 0x600081f705ea 0x7de09381e102b9)) (q (w 0x231a16bc76d1071 0x26a217ac1370262 0x160217ec9bd12ba 0x1fba188c5ab165a) (w 0xd521a9c81101d6 0x844463828301ae 0x8ec16883031246 0x6945bf831d046e)))) (q (q (q (w 0x430e835b923e 0xe3e27685ba86c7 0xe4e0f384f102b9 0xc1a1ccc3c90855) (w 0xe6e18e82610532 0x20541dcc0eb0fe5 0x61e0c389cc8787 0x84410b87a50615)) (q (w 0x15544ef43cd90be 0x47c09288c687a3 0x104e2f6857c87af 0x128c20bc5210f41) (w 0x108e2a8854d14f2 0x16e42f882e1056d 0x29e41f38416856f 0x10d62dc842b8eee))) (q (q (w 0x3ea21bc7bf0505 0x212c494892501de 0x24e454586990d2e 0x3ee0e7811100c6) (w 0x2bfa21fc1e90845 0x28941eb445b95ee 0x23643f7894f03c2 0x4760a388d9023a)) (q (w 0x2362230c26f1399 0xc540eb83ef10ba 0x247a234c0531256 0x242c23483890cba) (w 0x88c1d982c50582 0xdd4170826b04c6 0x217c12582d106e2 0x56403e88c684c7)))))) (q (q (q (q (q (w 0x16e44bf43718006 0x1d6a1d9c0890952 0x1cc3a44469823e 0xb44181447980fa) (w 0x11fe561856088f7 0x15b420a85e112dd 0x1bbc187448387de 0xfdc1188314890b)) (q (w 0xc440038220862b 0x8861338269052e 0xa5e290852f002d 0x110a24dc7970975) (w 0x44418a851100d6 0x20b40ee8422895b 0x13d421f87c901f6 0xd4c25f84b711b2))) (q (q (w 0x15f207dc0010fde 0x16e42f4837b04b6 0x3bc2e7810284b7 0x1cfc37a87630aba) (w 0x12b41fa8aff0e8a 0x15542858111062a 0x10d60ee843486f7 0xe1c1bdc4b906f5)) (q (w 0x96c4858435105a 0x12dc31f835301f6 0x247c48187ef097e 0x44a380010666) (w 0x24c1f88a1a8667 0x130650d8afe895b 0xd6a27dca9f029d 0x217c28a88110cc6)))) (q (q (q (w 0xd6e0008947064a 0x6320c3c555030d 0x61c46c84a90766 0x189c48188851216) (w 0x12fc331891f079a 0xd6c4a383250002 0xd6e00088a90fde 0xd6a1d9c4f102fd)) (q (w 0x217c1b1435b8c3a 0x51c1a983250002 0x22a44a386630002 0xd6e1ad861d0002) (w 0x22f41b1c647155d 0x61e1e78555030e 0x17cc2bd823f0af9 0x61c48585e90b4e))) (q (q (w 0x198c48f84bf11b2 0x287c25d423f8002 0x20b428a8119079b 0x47440883c907d2) (w 0x104422b82ad0952 0xc14007837a823b 0xc04131437b870e 0x25744a542638222)) (q (w 0x218453e83e915fe 0x195c5a285e101b2 0xadc1e482830fde 0xc0c0fe821108fe) (w 0x217c125855506f6 0xc140a185b91206 0x18fc21a882d0fde 0xd4c49184b7097e))))) (q (q (q (q (w 0x242a0a1c001023a 0x98c0a182b794e2 0x16e408e87ef06a6 0x247c3138903047e) (w 0x126a08ec0010cc6 0xf3c2aa84830b96 0x1ce438d8735132a 0x4741ad4143939a)) (q (w 0x4740008946823b 0xfa42c1890a823b 0x24ac57f89bd0446 0x20b434b8387124a) (w 0x75c03181dd029e 0x10fc2d887c90846 0x236407d84f51206 0xc1400784bf096e))) (q (q (w 0x247c3f783530222 0x173c32640fb8002 0x27d4081861106d6 0x2a1c3a287ab0dea) (w 0xe1c182800f098a 0x105a081c11101de 0x173424d423f8a5e 0x14f429c844307a6)) (q (w 0xe1c18a806b0206 0xccc21a8555105a 0x3c25f84b71206 0x242c31f8111060a) (w 0x1fbc48f835304b6 0x198c07d86270002 0x92c08e8957128e 0x8207dc00106b6)))) (q (q (q (w 0x191c2ae4103873e 0x96e1b1873e823b 0x23f207dc61d01f5 0xf3c24d42638c32) (w 0x15dc0c3888e8603 0xe3c4438619111a 0x44498663112e 0xd7a199c0fb112a)) (q (w 0x15242978521052e 0x223c0c38887095e 0x273c44986310aee 0x61e00089570fb2) (w 0x1554230825b1379 0x22341f3818684b7 0x18c3de4187912a 0xa5e0e381e9029e))) (q (q (w 0x16dc1258619030d 0x22541998663112e 0x185c07d80011126 0x3ee07d80011126) (w 0x61e28f852d06d1 0x26f439e8b170e7d 0xbec2b043338aaa 0x2baa1adc7630dee)) (q (w 0x1dbc20a80371592 0xccc1f7835b0e2e 0xde1e780fb0aaa 0x130a1adc1e702c5) (w 0x121c207435f87d2 0xdc21b1c42d0862 0x231a011c85f0046 0xfac4d8437182de))))))) (q (q (q (q (q (q (w 0xc421bdc4c7098a 0x2b8c1b14311847a 0x1e94095821b07ba 0xd8e04485b30656) (w 0xac607b82b11021 0x1d521e9c12508d1 0x242a08fc125023e 0xf76111823d1352)) (q (w 0xfc425680311395 0x10b615e8248882f 0x247221ac26b04ce 0x115e000843f8cc6) (w 0x1184234c6450ab9 0x1d8c2aa83cf0666 0x15ca23fc9bd0e7e 0x99c111831b147a))) (q (q (w 0x11fc48185b10436 0xfbc4de87410ee2 0x3fc00081f91216 0x12a41f3840e8907) (w 0x253c46c83630b72 0x1e9403e81f90906 0x247407d84bf0256 0x1fbc1958457123e)) (q (w 0x230c40841f98002 0xcac000836381ee 0xf3c0a283dc8907 0x12ac1f041458002) (w 0x240c2eb836f0c1a 0x242c12e83ef028a 0x14c03e88990642 0xc2c25b82e70906)))) (q (q (q (w 0x1044000832b10be 0x422b891f01f6 0x51422f88d8828b 0x43f7832b03f2) (w 0x247423f82b6828b 0xb9c17c41f98002 0x16c410d843504d6 0x49403e81f91206)) (q (w 0x3fc000885f07ae 0x52c06a82a483f3 0x14f429c89630cf6 0x24f456386ef0de6) (w 0x7e4416414b870e 0x247446280fb0296 0x44548457123e 0x7e40ab842283f3))) (q (q (w 0x3ec07b881103ce 0x22e446c41f98002 0x79c0fc82a5929e 0x3ec0a280f71022) (w 0x274a0fcc0010fde 0x128c3d042f9873e 0xf762a78173073f 0x79c53c885f06e6)) (q (w 0x1d9c53d890a886b 0x27341f387390b4e 0x240a22fc559079e 0x18242e5845f0bae) (w 0x142411f85430bde 0xa0c2118021086a 0x20b40f3849d05f2 0x23140a5800110be))))) (q (q (q (q (w 0x3dc4088457123e 0x3ec48e81451152 0xa940fc80010fde 0x3ec07b881103ce) (w 0x3ea0a2c0010fde 0x5160a281f981e2 0x1fca152c4ab0aa5 0x115e07884238cc6)) (q (w 0x3ea1d9c3370765 0x115e0a283b308ae 0x2440ce82a30335 0xf9c3f6852102e6) (w 0x110a151ca790faa 0x1d04499871b1656 0x153c1bd8417092a 0x1424288850b0972))) (q (q (w 0xfa454a437b85da 0x117e4de84c70fd2 0xe041c2829102f1 0xc3c52a82ff0c9a) (w 0x1cfc37a867d125a 0x19441bd845f0e8a 0x3942ac836705da 0xa4562417981f2)) (q (w 0x175c1f08275000e 0xc24010836f042a 0x5e2010c49d05f2 0x1044151802101fe) (w 0x3c0d185b7096e 0x3dc3e78a790faa 0xecc07d8a730fb6 0x253c45c4021828a)))) (q (q (q (w 0xecc00080210fc2 0x22e2010c457028a 0x7e4010417989da 0xdc3b184688043) (w 0x1554288850b117a 0x1f843f483cf0286 0x18641c785770fce 0x5141d985b7065a)) (q (w 0x5e43f04037810a 0x1f4401b87db0296 0x5141d980fb010a 0x860fc802108ae) (w 0xfa416683bd15f5 0x1bfc30c84c70776 0x1bcc49484af0cf6 0xe1c08c87e1129e))) (q (q (w 0x7743e8814b0f4e 0x1f6c17680f70f9e 0x12dc042803706ce 0xecc2db80fb0002) (w 0x115c01081c7028a 0x3c43f8402183f2 0x3ec1d98021006f 0x26fc3d34021828a)) (q (w 0x282c11041439282 0x16ac196823d0622 0x18643f341458c32 0x7e628a87ce8297) (w 0x2ca2110c5771159 0x5e213ac3f707ea 0xc420d42a383ba 0xe0418a89328623)))))) (q (q (q (q (q (w 0x1bdc22186d70e46 0xbb4010863f0292 0xbb4242855501f6 0x2cc066414981f6) (w 0x272c38d8310862b 0x24e04983f10e82 0x8a188c7af0989 0x247c29f882d024e)) (q (w 0x14c442f832b04e6 0xe1c0a4402383ce 0x273427c80bf014e 0x9bc010863f01f6) (w 0x8448f81a71216 0x4408885f118a 0x8e40b98104814f 0x242c3d0815702aa))) (q (q (w 0xccc22a8277086a 0x14dc3298443105a 0x1d3c053853b0a7e 0x253c17680931266) (w 0x153c2a688a9092a 0x204429881e70046 0x231401080fb01ee 0x24e00087ef10be)) (q (w 0x29e28f852d0f41 0x22a408c84351059 0x20442988023020b 0x24c07f800101ee) (w 0x43f7802101f6 0x8c41fb89ca8047 0xcac09382328127 0xbb45aa41498346)))) (q (q (q (w 0x5ac1ac83ba8467 0x6c40d680bb09fa 0x524416838d03a2 0x1a8c03482331152) (w 0x14c33480050d06 0x273420a841d07e2 0x1bd435589630e36 0x1d1439f87410e12)) (q (w 0x2314125891f098a 0x125407c80e50046 0x15344a783cf0a9e 0x20440f380210a62) (w 0x43f780fb01ee 0x19bc1038b8c800b 0xbb420b873d0622 0x69c45482a91216))) (q (q (w 0xf3c00282b307b2 0x217c462854d129e 0x14c407c80e50046 0x3dc40881e70042) (w 0x1600087ef01f6 0x14c44c82af1215 0x8c082832b02b2 0x20440f380210a62)) (q (w 0xac446c83cf01ee 0x3ec3f7800501fe 0xe041fc40058002 0x1a630f89028047) (w 0x3c40008021000a 0xbc191400581f6 0x1430b80208177 0x41627885508043))))) (q (q (q (q (w 0xf820a4c0f71029 0x265419f416b800e 0x24e08d8092835b 0x6c611483f11395) (w 0x8a62d185ad11f9 0x1dac3b086cb0359 0xbb42aa82030abe 0xe61df8038835b)) (q (w 0x8e629f83970621 0x20b2137c96b110d 0x46411c427387ba 0x1342c0423985da) (w 0x1b1c3b8833e809b 0xabe17682030de2 0x5c00680130e59 0xace07b88108563))) (q (q (w 0xcce3f7889302da 0x15fc05d81370811 0xaec0ee824104ee 0xdee0bb85068177) (w 0xcca1dfc5db0506 0x185c4bc88d901e2 0xf661578b5c8667 0xaec1bc85f1068d)) (q (w 0xf762c6841e868f 0x1cea1fcc1c70eed 0x22ec20c44178406 0xde42f680ba883b) (w 0x14fc1af40bb8576 0x247c416873f0afe 0x2ec3c682410bda 0x12fc1ab82bb068e)))) (q (q (q (w 0x1e8205dc53110be 0x2a4c141817704ee 0x14cc327819d0bb6 0x2ee298885f0176) (w 0xaac0328b230f91 0x1c5c0d486750d7e 0x23141ab878d0d86 0x3e41e782030b32)) (q (w 0x20440f3853101ca 0xc1407887ef01ee 0x193c2ff854e8483 0x166420880bb0482) (w 0x20440f38531079e 0x159c07887ef01ee 0x17941c486548177 0x183c48f81af017e))) (q (q (w 0x27341d3874f0f06 0x264441689331386 0x1ba43d381a90ece 0x1bbc38b87b30dce) (w 0xaec3c682ff0552 0x217c462863f06ae 0x20441e782030b32 0x2fe176856701ee)) (q (w 0x1dac37a87a704e5 0x193c0ce85cb0f16 0x22a417680bf0a66 0x14c41e785990176) (w 0x1fbc07b881103ce 0x2c3c20a40bb81e2 0xfbc43287690e3a 0x14c40f380bb1216))))))))) (q (q (q (q (q (q (q (q (w 0x3c407b87ef1022 0x21ec0348599079e 0x1a619986171126 0x1d5205dc02f063d) (w 0x56c03f807513e6 0x79c2a9407583b2 0x46c0d840bf89e2 0x28601580a08237)) (q (w 0xf4a0cec4db07fd 0xcc45b441af824e 0x9060f18b228363 0x10da139c59910c9) (w 0xc940d242a985a2 0x9d61e08274834b 0x6b2155c1d906e5 0x80c19f41ad8b1a))) (q (q (w 0xcfe2c5856c8667 0x1d321afc3cf0e41 0xf842b2437389f2 0xe9e19b8b1a86f3) (w 0xf242e580450c05 0x257c5ae43c187ba 0x2654363833287a7 0x127c081865c8667)) (q (w 0x46418841038bde 0xa72188c2ed070e 0x174214ec02f1472 0x162c48143dd8ef6) (w 0x1a5a1ffc61f1216 0x7d43e4441f8cfe 0x184c4e5443785b6 0x153a22bc11108b6)))) (q (q (q (w 0x164c51a445b83ba 0x3dc3ff445f8456 0x201407b888688d3 0x5260a4889688ff) (w 0x202a241c0f71019 0x126e446848581ee 0x29a034c62300d1 0x29e0f0854d131a)) (q (w 0x3dc408816d11b1 0x12b630b80f10fde 0x14c405381570869 0x3dc4088239105a) (w 0x3c43f780691316 0x69c48540a78c2e 0x217c30f89030b16 0x20440f38911000a))) (q (q (w 0x3c43f7806901ee 0x185c053891f095a 0x9c300854e814f 0xd2c44c823d0f4a) (w 0xffc29881e710be 0x79c0f888d90b0e 0x9fc2f6838a804f 0x242c1a585db03fe)) (q (w 0xc48184090b16 0x161c42f861f04ee 0x79c0f888d90a62 0x247c1f782b68007) (w 0xc41682390286 0x12fc01388a905da 0x7c446c8911000a 0x3dc40881e7014e))))) (q (q (q (q (w 0x185c07887ef00d2 0xe31186171126 0x21da002c79f10e1 0x163cf80050b2a) (w 0x524078816d0fe5 0xc0008517112e 0x1624447402794e2 0x5b42414069911a)) (q (w 0x162446b80f10fd2 0x29e00180010b2a 0x23543f3816d0935 0x29c47e858f01e2) (w 0xc000802700d2 0x1a60018665004f 0x1a2053c665112d 0x235a034c6230c3e))) (q (q (w 0x23f20d3c5950b12 0x69e0d388d50b1e 0x1d1a0f8c017103d 0x4442f81ff8c36) (w 0x223213fc0150016 0xc821a5c8690b32 0xd84063438b83f6 0x7120dcc1730372)) (q (w 0x14b423643618166 0xafc14143ff8a3e 0x14a42988806857f 0x2540ee81b8886b) (w 0x126e25884308373 0x2d3a256c66d0d09 0xa406344b183ae 0x1a3407e402b8056)))) (q (q (q (w 0x26ea07ec0850cd2 0x1e321cac395044a 0xbb45b644f99392 0x13fe5b5893c89fb) (w 0x14063e4806311b1 0x144e08c81110fa1 0x14ee13c827b0751 0x2db22a0c67d16d9)) (q (w 0x1bd433e8b5d075e 0x279420d43af85da 0x156e2bb88548aaf 0x15761898aa5108d) (w 0x23642b0c0671515 0x15ae11589a88ac7 0x19d2050c0a10191 0x1b4c06e80ed1702))) (q (q (w 0x77c0a783850702 0x1bd417681111692 0x24943ce867d0d3e 0x115a1c2c62d0f22) (w 0xfbc22b456d8456 0x139c2a545738456 0x2a1c34b8a8a89cf 0xebc3ba856a8a97)) (q (w 0x15e62a08774875f 0xcfa2bdca7111c5 0x1e444ca857b116a 0x165431080690c5a) (w 0x15fe33288ec8af7 0x23a403486210af6 0x1a431088e111a2 0x13fe17684fe8af7)))))) (q (q (q (q (q (w 0x15ea29fc53f0a95 0x164c2b9454b8c2e 0x152e30f854a8ae7 0xa26365822b0511) (w 0x188442483471665 0xe1c27f434780d2 0x201c411836509ff 0x10444ad816d1336)) (q (w 0x188403484af10e6 0x15043ce416d8a96 0x1f8c1c281b5076e 0x239445982ed02da) (w 0x188403488730b2e 0x5b4311888882db 0x25cc034862111c2 0x256c2a4416d80d2))) (q (q (w 0xffc0dac4af0822 0xd1c4c943b78b7e 0x152c1db87e30f32 0x25d410185bf07fe) (w 0x5b444f866511da 0x1a431088e110e6 0x17a44e28306868f 0xd1c47185a516ae)) (q (w 0x212433288ed095e 0x1a40b6889f0a96 0x187c03489730c42 0x1f8c1fc838482db) (w 0x239445984bf036a 0x208a0dac62b11c2 0x6d42a543478f12 0xd1a0dac62100d2)))) (q (q (q (w 0x10d424f8103059a 0x16e442481b507fe 0x1884034854b02da 0x6d61a1889e8207) (w 0x188403488490206 0x152c2dc84af134a 0x238c2c4897502da 0x188403488e114e2)) (q (w 0x25cc03486210afe 0x23a2081c61f00d2 0x194597416d8c2e 0xb8e1718282868f) (w 0xede2e0833f1211 0x26a436a82b50ef9 0x9d215ac3b7067e 0x163c443405d80ba))) (q (q (w 0xfbc4d943b7911e 0xb7c062826087f3 0x2c04a821708f6 0x316198808303ca) (w 0x196a0f2c4db0999 0xb7e26e86330632 0x1334584896b0ae9 0xc6626e86330cae)) (q (w 0x29da21ac4d90999 0x1634101894b132e 0x8945bd449f8b82 0xa4c28780fc844b) (w 0x3f6042866f0e4a 0xf3c4e685990239 0x28a40d984d0823b 0x1534081862111be))))) (q (q (q (q (w 0x3ac3f2450f8a3e 0x6cc26888090a83 0x784081850f0a0e 0x6ce28f854d03ba) (w 0x522287c51f12a9 0x244c53886230cca 0x147c226854d03ce 0x199447d454b8a1e)) (q (w 0x3dc311888a8af7 0x15340f3854b1012 0x222a2a5c0690a3e 0xa0a2bfc7e501e2) (w 0x102c2be8a9303f6 0x13442668b09027e 0x193c2ed85ff0bee 0x113451481770326))) (q (q (w 0x268c0d985490a9a 0x1a42bf413f8a3e 0x15340f68623027e 0x12d42a5850f0366) (w 0x7b20bbc51f0a92 0x147c2a4854d096a 0x23da09fc13f0366 0x1a409f81b38c2e)) (q (w 0x147c2a484af02ee 0x27dc1598978827f 0x6cc48984d102a6 0x5dc09f81e70a1e) (w 0x147c2a6844d00d2 0x23b43328972827f 0x1134489862114e2 0x40c46f4177827e)))) (q (q (q (w 0x4fc0fdc6210367 0x147c2a484af02ee 0x53c556841a827f 0x1e743cd869f0e3a) (w 0x2344031862d02ef 0x12542a384af0eee 0x73428f862b027e 0x19da159c7e30f8a)) (q (w 0x3b42218101020e 0x5dc24b8499029e 0x239427a88d100c6 0x1a7c3f181cd1166) (w 0x6d447641018f3a 0x136c46f8665070a 0x2394315862d0202 0x1f8c0e688b31092))) (q (q (w 0x153c0c9864f0bb6 0x4fc27b88e10566 0x1f1428f86231112 0x208c3988a290c3e) (w 0x1b62080c9b90a3e 0x40c46f84db0c3e 0x406310813f0202 0x25d2083c62111bd)) (q (w 0x13643f1880701d2 0x40609f810103f6 0x40427584df0365 0x73c3dc4101827e) (w 0x144191419383ae 0x23dc00189728367 0x1f1403188d08007 0x7361e78a7a836b))))))) (q (q (q (q (q (q (w 0x2d820fdc4db1301 0x1a423642b380c2 0x3dc00c438591ea 0x110e091812d0f02) (w 0x103224bc52313b9 0x740a7440d8996 0x8c41fb8456803b 0x826104855e87ef)) (q (w 0x12cc24cc2e9019d 0x22fc02881668967 0xc401985708997 0x1332018c7d3029e) (w 0x13c44fb4033878e 0x254a287c32f09ef 0x80c51d825706fe 0x198c476861911c2))) (q (q (w 0x164c3e281d105b6 0x21cc029807911a2 0x21245868163144a 0x49c411850f11c6) (w 0xd9c09581210e8e 0xcbc278861711d6 0x201c0f3861d1112 0x1944a982568a47)) (q (w 0x25c24c454785b6 0x1f1425a81eb00f2 0x28ec1bf83070a8e 0x21cc2c38a230406) (w 0x1d1c424817f0c66 0x22241b281210256 0x208c29181cb0c3a 0xcbc30c88e1024e)))) (q (q (q (w 0x185c475449989e2 0x152e33188ea8a47 0x126624c88ed0c2e 0xc841608ae1048d) (w 0xcbc27883b3063e 0x126628784990ae3 0x2222287ca731045 0x2834134457f8c3a)) (q (w 0x16dc19680cd07ce 0x21cc17584b503d2 0x14c03381b5100e 0x29cc4118a8b01d2) (w 0xfbc2088af90d2e 0x6d624c87e30c2e 0x160e0a78b010d2d 0x143a0dac1b50afd))) (q (q (w 0x12643f181b50216 0x12d4174860a836b 0x151c3e285a30bd2 0xdfc1838367039e) (w 0x166424c87e31092 0x2d5c1a488230406 0xd262bf810311d6 0x21ca0a2c61d0289)) (q (w 0x6d447181450692 0x6d625f88e10822 0x6d447681030a95 0xd2626e817e836b) (w 0x13ca287c1031115 0x198c43144f38b6a 0xea22bfc6170a97 0xa0413e8659127e))))) (q (q (q (q (w 0x1686197858589ca 0x16162d087150b09 0x17842c2857f10cd 0x161630b88628aff) (w 0x18643958579108d 0x134c17683670eba 0xcbc37e87810eb6 0x2c00a8337066a)) (q (w 0x13cc30b88630022 0x2d3458144d38afe 0x16341018b6d1092 0x1bf4395861b0aaa) (w 0x540bf86190ab6 0x218c1b380110016 0x1e0438a875b05da 0x134c39686170c3a))) (q (q (w 0x44005801509ca 0x134e272893e82ff 0x2db42bcc61910a1 0x207c4fe86ef0dca) (w 0x185c431836709a6 0x1d6c176855b0456 0xcd419786fd0f02 0x2c00a817f066e)) (q (w 0x198c433417f8022 0xf4c4da417f82fe 0x5fc2c243d38712 0x2d74552856a82ff) (w 0x15fc1d988348aff 0x6bc1d645858712 0x1d6c197824d0716 0x9f4008800b002a)))) (q (q (q (w 0x13cc42241af8502 0xd643b882b8875b 0xe441e986f105aa 0xcdc37e820316ba) (w 0x2c00a8585075a 0x219c0d783890022 0x18743c0817f109a 0x6be00a800b0022)) (q (w 0x1dbc15a8abf1431 0x1e34288850b0e7e 0xf3c01086fd06be 0x186c39688490b16) (w 0x40c431836709e6 0x443c08859107e 0x15542b380150016 0x20cc15c40218ca2))) (q (q (w 0xe041b385cf136a 0x156401383d910c6 0x443c081ad0406 0x1d6c0ff80150016) (w 0x8419b832f0dfa 0x5fc42681af0ca2 0x5400580110c3a 0x9fc034854a8043)) (q (w 0x2134010855b10ce 0x217c2bc885f02fe 0xcac38a40218faa 0x5fe3328866804f) (w 0x199c43141af8bd2 0x1d5216ac10304ff 0x4400586650cae 0x6be42a81af002a)))))) (q (q (q (q (q (w 0x105216ac2d50041 0x218a1accac907da 0x1d1c1c8c6670c42 0xeb6008800b002a) (w 0x8441c862304fd 0x4bc27184d084ff 0x4400a800b0eae 0x199c30f886287a7)) (q (w 0x1e4c3b1827310a2 0x16441e9872d0c5a 0x1d5c0d780270dfa 0xeb4008800b002a) (w 0x199432d8754804f 0x6be008800b002a 0x137c0f0852d0a99 0x9f41d4866710c6))) (q (q (w 0x2c00a87570502 0xb5413f80270022 0x840d787d50042 0x4fc2df8452804f) (w 0x199c3aa886309be 0x4400580150cca 0x9f60728b90835f 0xb543ab8027035d)) (q (w 0x4400580150042 0x164431640218faa 0x3c43118838804f 0x1b8c19986e6835f) (w 0x14ac25e427f85da 0xb56233854c8503 0x652199c51d0a99 0x1474229413b8276)))) (q (q (q (w 0x137426641958a4e 0x37c07786748753 0xf4e2d48ab2875b 0x6161f581850985) (w 0x2472140c4eb0501 0x183c18043d98206 0xfb633388f88603 0x1d5a229c88b0c46)) (q (w 0x1d5a261c1210256 0x1d5a037c07900de 0x19b22a5c07300fa 0x2b4c236455b81ba) (w 0x13b4297852b0a42 0x16a41fe8ab68af3 0x161630d88ec87fb 0x272a2d0c9e704ad))) (q (q (w 0x53a2d4c22b07de 0x16602c8231083e 0xa92026c04d1565 0x35c0cc42a58a4e) (w 0x6062828180883f 0x68208bc1d9022d 0x18ca0cdc19b06a2 0x9fc5b641d98b5a)) (q (w 0x14ac42b435185da 0xc6631783188b5f 0xc642d9c2df09a1 0x16c4306431989ba) (w 0x199c44a45bb8baa 0xc341fd800c8b83 0x128c28e8368861b 0x13c415281050a9a))))) (q (q (q (q (w 0xd2c37545c383c2 0x170c44481d9111a 0x13c40f0854d0a12 0x12d43de8065092a) (w 0xecc43484af110e 0x8ac57686fe83b3 0xeec2f083ef0b26 0x294c32b888b111e)) (q (w 0x198c44b893f14e2 0x26b40ea82db10b6 0x225429087fd03b2 0x61c1b487bd110e) (w 0x12ac25184b5095e 0x15341d98869028e 0x225a0ecc4f103c2 0x7644cd434b8cc6))) (q (q (w 0x40c44a41d989e2 0x1124297809c8b87 0x25142bb834a813b 0x14c4b388868893) (w 0x1b1c3b882550ad6 0x222c0c689eb0de2 0x15ae447858d0456 0x1344205815315f9)) (q (w 0x2e21d4c4f10752 0x2c6430582cb8596 0xb6c3de84b500f2 0x206c1d4856b059a) (w 0x255c4d681d907ce 0x13c431581470c66 0x11240038619111a 0xea64a2834b0c7e)))) (q (q (q (w 0x1334445456b8c5e 0x222432b835f0aea 0x186444684f10c36 0x21a444383a9000e) (w 0x15d627b888f0766 0x225a2e2c6631289 0x15ac28485c50aea 0x195a2b5c3a90b6a)) (q (w 0x171444b85490bf6 0xea627883a90ad6 0x16d4447835f110d 0x54c268456b8b46) (w 0x222c22184d08aeb 0x186c44485150ad6 0x1ff41b4813f112a 0x152443781e70956))) (q (q (w 0xea430c888d0a9a 0x13c431983b310d2 0x2c2409187808887 0xea61d484f109a2) (w 0x222c1af861b1111 0x223c22185090752 0x1864446826f09ee 0x15721d4c3b310d2)) (q (w 0x195c44785e10456 0x21a430c888d14e2 0x206c08c83870766 0x51c1d489ad03b2) (w 0x225c33185c283b3 0x15d40bc41d983b2 0xf9c205417989e2 0x18bc2668a711612)))))))) (q (q (q (q (q (q (w 0x198c44b81790817 0x76444589450c7e 0x5e630c84f10752 0x76617980c31405) (w 0xea625184ab06d1 0x251431f86190815 0x1044221c9450696 0x170e17882248abb)) (q (w 0x17e10287a300bd 0xb2a102c5031111 0x444442cb8922 0x124626f84eb1116) (w 0x1194210862507c5 0x195c05343e3897a 0x29e2e081870912 0x5e428e85210409))) (q (q (w 0x2202053c0a71126 0x42c088881b074a 0x29e05383a88843 0x224a243c4870999) (w 0xe6425d44bd8cca 0x136c0c385488733 0x12f2287c50f095e 0x143a2e0c63f128a)) (q (w 0x143e2e088970b7e 0xda429283bf0c9d 0xefe41c82bb0a66 0x61c09f83a90a91) (w 0x18fc4a288930922 0x143c4438595030f 0x18fc4a28893111a 0x1544053854c8923)))) (q (q (q (w 0x14962938368814f 0x129a25ec5c50979 0xb1c05c45338132 0x149628e8524858f) (w 0x1f8a2e0c61b1125 0x193c26f82bb1666 0x25d425585d90a92 0xffc164810108da)) (q (w 0x237c32d85bf0cae 0x199447588ed0206 0x156a15dc8490cce 0x4843a342c981da) (w 0xa6415f43ff8256 0x159c15a42bf869e 0x23a403488f6856b 0x14742938034869f))) (q (q (w 0x199c0d7886288db 0xe4601083911092 0x6262ca858f0311 0x156e28e85270f41) (w 0x16560888a070625 0x10320b8c1710385 0x4bc261440d809e 0xd860f183608987)) (q (w 0x122a273c52709cd 0x2404e448b89b6 0xfe62c983f8813b 0xff214ec1db0539) (w 0xf3c33c43fd888a 0xa262c682888b93 0xc202cc10d00b1 0x163c48640318b12))))) (q (q (q (q (w 0x1624482410d91b6 0x3c444a45cd921a 0x29c442045d38fe2 0x1a442045d980d2) (w 0x179633287f28bc7 0x10ee28181dd0875 0x243222dc52108b5 0xf322f3c87d0b22)) (q (w 0xfa41e48a5b0a12 0x12a41568b390a92 0xab6257806909de 0x21f415686270ba5) (w 0x1a4333890d0b22 0x179a156c5d90002 0x175c57d82e70cce 0x178c32d8391060e))) (q (q (w 0x42c38069055a 0x199c2e642ad8bb2 0xab615680690002 0xe46482859710f9) (w 0xab2177c9a105dd 0x177c32d42ad8bb2 0x1c014826504d6 0x85430684ab07c2)) (q (w 0x69c17385d706de 0xa62c38a711162 0x124a0c4c1891089 0x163c158436f8946) (w 0x163c406418f831e 0x407b82b1900a 0xdee290837a87c3 0xdec1f08627076d)))) (q (q (q (w 0x29c42f7818f034e 0xa432b85f10506 0xab43288189096e 0xf841db40298002) (w 0x152427a862703ce 0x12ac25f862b0a9e 0x12dc5388029034e 0xeda0c4c2ad0002)) (q (w 0xac42b2821901ee 0x17540c4852f08d6 0x29c445881a70052 0xa615680010b0e) (w 0x62646d859b10f9 0xdf2014c0290bc5 0x2b9c3ad418f84f2 0x128c3bf4219878e))) (q (q (w 0x177423a42ad8956 0xdee143855e8563 0x15c21bec5211615 0x1c921f0c32f09ee) (w 0x1a7433d8a671502 0x11d637786f31096 0x2ac2249c2d50aa1 0xa447c44a9896a)) (q (w 0x157e27584df11d6 0x1224054899d016d 0x266c2a684670cae 0x23aa05bc1e109e2) (w 0x23aa244c81301ee 0x3c447545718c36 0x3dc409458f8c36 0x121c054837d0b2f)))))) (q (q (q (q (w 0x13742a6810508ce 0x166e3f8861b11d6 0x166c2e6c1e70b2d 0x166e3f8861b11d6) (w 0x2512243c4870aa1 0x163c4a2459b8b36 0x13742d9458f8b36 0x204c07b89448b37)) (q (w 0x251c1d385d28bb3 0x16dc30d88eb0c56 0x16645a945d390fa 0x273407583728bbb) (w 0xdce4648915120a 0x25122efc62b128d 0x29fc2e845e381e2 0x1d8c2e481df0f16))) (q (q (w 0x166417686ef0dca 0x10622e8c3cf0406 0x1c5c029858107d2 0x1e340ae815b0c5e) (w 0x270424080ff0446 0x1dec2e883950466 0x243407289330cea 0x2c442cc857f079e)) (q (w 0x46c41780f903c2 0x177c44a82ed0472 0x232448a85e30fe2 0x8ce2b883890ba6) (w 0x284c05682430755 0xfa43e58ab3009a 0x53c57f81c703ae 0x444182869d0cf6)))) (q (q (q (w 0x71c025404d8b3e 0x1d1434f814f0826 0xfa42468aff0812 0xc4c1118a130afa) (w 0x12fc2cf804d0de6 0x4441c48651060a 0x2c0a025c53f105e 0x2dd410086c30ec6)) (q (w 0xc4c30982f1044a 0xdca026c599061e 0x273422784c508b2 0x1bcc4b1871b0cf6) (w 0xfac02686ef0de2 0x166426080ef01be 0x2434025890514be 0x23ac088857300ce))) (w 0x8cc27884e90fe2 0x92c46489150712 0x25c4110ba6 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,66527433515093),(1,139104865665144),(2,1026930677478531177),(6,119860593524869),(7,1491011),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(14,1261025489527685125),(16,1335320),(17,1819512527802261548),(19,206716307038249),(20,8120885333),(21,7674732831760427630725),(23,860288145685758111),(24,7261795921103104352266216754323463),(25,7969961802832651796612),(26,981897982156013608),(27,1134990677303271477),(28,262470492295739760873408970758),(30,128450951049373550557331463),(32,972878685320454279),(34,591805464962424588981524570308),(36,1035923583082487951),(37,76171513686295673599238199),(38,28317776300269966927516576889436519900420191092740),(44,31132533327436932286980103),(46,17614360255194815450199046304487841801),(47,267426484283635801780595662853),(52,16979255381),(53,1842018981268103174),(54,178283314408939000453610389508),(55,7895895594564756512854),(58,628938829367539645918112563326),(66,548888),(71,126035128835749417312296977),(72,140199276593311),(73,463918594066366471),(78,923325895145660549),(80,515042602433362833698198765704),(83,118759336706100),(84,1135026966690889852),(85,370272078236985594391291418254612587675654),(90,702640708921819161),(91,77078319280929488160079996),(93,6789226072425796722838),(94,77078356129423974999539869),(95,1121517267454238873),(97,170982246203442),(98,6678482549341814923397),(104,1135026966892191868),(105,1143997876692230197),(106,1540278906215718919),(109,1144013271600185429),(113,1144034166146932862),(115,1823994134915129350),(125,6235476935654773530676),(126,2535563671855190644014079054757892),(128,139102918746196),(129,2072663),(130,136903157612697),(131,139102582915156),(134,9298194951023394496617),(138,140200014831767),(139,990879339733262483),(141,3210062261838185570311),(142,881516071277998935079553409065),(143,9371662145907978174590),(153,118761685508243),(157,1148536114761744543),(159,16980336856),(160,905324690440110216),(161,391851654179602463),(162,9187518997882446733481),(164,1144013271868620885),(165,136899399024664),(166,1387177408666705956),(176,17114456263),(178,389300641935207681905832873525591345864708),(179,140203236565158),(180,2150128559605231334346751075393563),(181,954875284611965063),(182,139102448975956),(184,7010605009111549714574),(186,120407060562067),(187,933471773221264109028178599944),(188,136901278507060),(189,118211392749703),(191,17046986873),(192,995397782834733202),(194,103375259109585343207776324),(195,9334980341786586447924),(196,9298059825442387337321),(197,1396163716932083743),(198,1148544363179597958),(199,138551150108828),(200,13490192537),(201,86871082541081),(202,121510330744995),(205,76170444013856571874582668),(206,15503909065),(210,77076068480927015890075805),(211,1035953272043544681),(212,99135754523020228232028167),(213,77078356129415178168320157),(214,3984960646211910934569),(215,139099160354841),(216,8560104494653659881605),(217,896320791733518471),(218,75264044941172009836642377),(220,48060594305461619596001413),(228,9372081014208897974367),(230,107598382910852910686052425),(236,4501446954581060010003),(239,1387164214124494893),(242,14430052550),(247,74961518347386320195920024),(248,65894058146376852752597022),(249,257522055762161382530610438152),(250,14496768145),(251,972878686864007321),(252,5756068766866458976280),(253,14430101705),(255,1121476580557750356),(258,954862087519273012),(260,107598382910851810972770309),(261,10773132750418941878276),(262,51177306242105847302383458256748167174),(263,10773348927599370608644),(268,534855082711522775972787028022),(270,828761848849604741),(272,1121523313023107126),(276,136904834859108),(282,88520953937948),(287,1117014217448464504),(288,14765252753),(290,819750800968704134),(291,1035923583082487942),(292,1035927981531652230),(294,104465954168995),(301,2535558723118196651330077731618838),(305,136904633532516),(310,1878054926925127730),(311,1121497474365194292),(312,1076477972511776935),(313,107598198429891477224464425),(314,262474421489161483201370275844),(315,14765645984),(318,1787975785739886598),(319,11400551763843150684201),(320,117111142981785),(321,102266259734690),(324,1072164276793168497290850508841),(326,140204644991078),(329,119688268305299409180672066),(330,128452353101016640017170444),(331,693300829602254309268008411158),(334,55314702657001202174312593),(335,779213455983091866),(337,136902687842461),(338,118761551667360),(340,77075699505508196780597405),(341,66496897540043149254271126),(342,125358957011044),(343,11474338740137988890665),(344,8117504253867792375948),(345,10330361345906179227665),(346,59485508650031222213458178638443257922),(347,140204376522854),(348,886396201694690895436865437737),(349,14228070484),(351,105016045478050),(353,77077507326957617738391702),(355,927846537203146886),(356,1769950940997296134),(357,131402243891334),(360,851279847053607069),(362,118761283231904),(363,10939727924),(367,9408961001456865304727),(369,837766849014022289),(375,9298230997419579539653),(378,9150409306713055330424),(380,9408681738693791424662),(382,3800484190580187119638),(384,37178453918299661143810121),(387,1148522920622260386),(388,1148513574035144863),(389,9408668240540165488790),(390,8043748802220925706402),(392,423386197420056607),(394,62871780364728738858016904),(396,140204444410039),(409,120411020501152),(414,1116994424628510761),(415,13208364209366677250121),(416,1531279404817883213),(417,140200014872738),(418,1010191111911895880212456988738),(419,10920940906132227260433),(420,136903627571369),(421,139650057347124),(422,126035017979635242799349786),(423,1139547059529613432),(424,3800484175735572308009),(425,1116978479696379989),(428,886464203882927368394676707396),(429,972878685119127688),(431,31133566511758590756855849),(432,932349587141869713),(433,614073875718630190566074916917),(436,981897982156111924),(439,130855776862350),(440,74959267587872811111186552),(441,56497301552617182939164316486850912281),(444,584377824689800799288105926788),(445,107598382910851810972803117),(446,120411020042393),(450,9335034403677772824780),(453,101167352012950),(455,136902688047273),(456,9298185926231953711209),(457,1121497472822354070),(460,841869352086347102472591081557),(461,5172482445883365803653988177166472),(463,1117012568382734456),(467,136904768299161),(468,119860794654772),(470,1824004582758621190),(471,31133566489232894025179177),(472,83571205636120),(473,16711491737),(474,1860055372157902903),(475,8486403092796035375156),(476,1143997876692230173),(478,586853704731496090487578239174),(479,9334980341787996168244),(480,3969848465594639959279380343780892915039281188),(481,1144000077460652117),(482,7268841412844082880644),(483,896305396087570564),(486,3394592769464081088534),(488,267426484357436302620157837320),(489,75264155572105108906115206),(490,129755862401193),(491,9150301217023463555192),(492,136347764326487),(494,1837536825003573292),(495,1026937276964864197),(496,136901479833750),(497,8117540287063729971332),(498,1026937276696404100),(499,1148556459015700687),(502,138552827387990),(507,3837386685925652897799),(508,99135717629532080812924953),(510,616563963442890313427863593161),(511,7822243730107432730708),(513,1121523315305422983),(515,140201759989950),(517,631425591549685150020642865337),(518,1035947224730230935),(519,1035945575865442438),(523,267426484283608800525944266793),(526,6653125571957956327228293180325929),(527,6936696433976968110220),(528,77076068467364532108599319),(529,139648178298904),(533,347129889971836512383149130437777035559032),(534,1035927981732978822),(537,819738700769837109),(538,14430150854),(539,9150557922200142618665),(540,139648446701596),(541,810736453813968926),(542,7231862353554427674757),(543,138555109138552),(544,824258248953766023),(545,75263602232834392115806260),(547,923326993851793540),(548,136904701280308),(549,932334193106534532),(551,99135643833552435346219033),(552,986377388634980484),(553,117655865049140),(555,31435871731111196889497625),(557,120410483187869),(558,13134550211474074664996),(559,31133049917342388060495894),(560,31133566511758590756855830),(561,9371972920119111884869),(564,819740899793092661),(566,995412629463040040),(567,108202698242201285109932073),(570,3467936037169292050687899400701112638022869017),(572,9297920205609078169724),(573,6789217066326187851933),(575,900818891990278216),(577,1035913683047981109),(578,1026906483659022389),(579,118761685901472),(580,1135023664799907893),(581,120960709157065),(584,9335079435273852100660),(585,14497194144),(587,120410818732189),(588,1121512867729973332),(589,8560262138234817093768),(590,1148514122985627798),(591,3948067158065498464297),(592,8781582534722819711121),(595,7637744768021773295756),(596,788217905452007564),(598,402911604467305548626650698080924291088388),(600,1261048029516054545),(601,7416370328337436999816),(606,12080635956),(608,257517825001475639486164705288),(609,824242854582845526),(613,140203236565127),(615,118761685573767),(617,136903627366553),(618,972895730502197383),(627,14295867593),(633,136902688047257),(635,136904701313177),(636,8458309563629885174702225714749481),(637,257515709381282286892631638024),(638,11363649245956488470569),(639,30528586948984429892411423),(640,9150485859658302169097),(641,98966516727893),(647,139101711269940),(649,711652309847171095),(651,9371972920119112179817),(652,1026904284635766837),(653,140203236450505),(657,136903425753172),(658,995412629463138356),(665,62568405198181712690126993),(669,105015575683230),(672,963853888913055773),(675,257513593355233567821487407121),(677,7895967656007152246870),(683,257515709381291294091886379016),(685,1117014217918627960),(686,75263602232826145442177076),(687,1135026413377650809),(688,10330568534579856269337),(689,693321382779867170222953979929),(693,5050896925772961462111170931884073),(694,31435871731111196889522201),(696,138555176222804),(697,3800421132487614603289),(698,972895729428471961),(699,17114800359),(700,9187473954736662880340),(701,139652339015766),(705,31133049917325893372657672),(706,139654687866964),(711,138555176968316),(714,3210048754887929675801),(715,1134992876326527029),(717,1148554809748152503),(720,257506036793989633953746829320),(724,31133049917338539434254358),(727,959381083329396893),(729,9408961001456932675767),(733,1031438677635891369),(734,9150634525732254580777),(735,2089167),(736,117110068936756),(737,2150098842696874520912291057254404),(738,16711147572),(739,1135037413527748780),(740,1878056576125411401),(742,9297884176810582384693),(745,138555176222760),(748,1135044005765021781),(750,89464237222577361335427080),(753,136897519853593),(754,139648178266136),(778,2695489),(794,8486475169637231820934),(821,136897519493157),(823,1787965337157812228),(825,1751958533056086060),(826,1823994134176776196),(828,229254349103172),(829,3514711),(837,3547409),(846,3514649),(847,3547417),(852,3514655),(857,824258248752439446),(866,3449129),(868,257515709381291302889053274120),(869,3547433),(873,1819512527466643500),(882,3416373),(886,11474343214599618478088),(890,3547447),(891,229256362475570),(900,3547457),(909,3481929),(910,3514697),(914,14610298737421724516418),(917,1026900988382969956),(918,900800198816596040),(920,14765236369),(923,2941269),(926,31133566489239492302766102),(931,954843394345042004),(932,1134987379439861884),(939,963850593599782998),(941,819735405523927094),(942,1035908187637710950),(943,684627416702812184),(945,3416421),(947,3481957),(952,3481959),(960,810728206269186100),(962,657604719426961424),(963,227057339220018),(964,3209981195945246973981),(966,126034354072493372836585513),(967,138548934582325),(970,3449209),(976,1117012568181407864),(978,9150409303414520447096),(979,1396163716932059167),(980,138551150149807),(982,3121473),(984,972888033719558280),(989,484579372508127609298420768501293839138852),(992,8486403092793753395252),(1001,13208413748962577801223),(1025,139654889177209),(1039,711649014467035166),(1051,824251651280019591),(1053,31133566403654604560826376),(1056,17047715961),(1059,13208364209366676987945),(1061,1878069770868924493),(1063,229253879308365),(1070,9150490359409638965264),(1078,51509735027119074550266492286327111684),(1079,14765719759),(1101,2150190453584585897409895756611588),(1116,14497161376),(1120,118208171581587),(1121,828748653367836808),(1123,1116972980930379896),(1127,4464580466589988864008),(1139,14765695177),(1146,981902380337037398),(1152,14429659281),(1161,1035946675981107400),(1170,3383639),(1171,2810185),(1172,3383607),(1173,18740379517029239962648584),(1176,131401304367238),(1178,154487222747158),(1179,3468379716618840883208),(1181,1396149973036736534),(1182,11437373172956055117855),(1185,1148518522441425049),(1186,16711122996),(1187,12147720312),(1189,13208364209916567396422),(1190,119307280253000),(1191,119305065267224),(1195,833250051756556328),(1196,1044953874296242312),(1197,119307279958088),(1199,2548021),(1200,1148519072331456662),(1201,3416405),(1202,977367990826237982),(1205,16711753912),(1211,262470492037476332793191841836),(1213,7933005284632488460420),(1216,118761685901513),(1219,120960775872669),(1222,14497210528),(1224,3514709),(1226,3383655),(1227,2941285),(1228,139102718132429),(1229,118761215746201),(1231,8080394567646874615950),(1235,101166009729078),(1236,13208332683068834390054),(1237,16711868566),(1242,1387141674270367780),(1246,1540287703248609302),(1250,130857454665901),(1254,1531279404817883209),(1255,98966516178969),(1256,99135643779503741924089881),(1264,255046176679795867854066466838),(1265,7379454324941129851014),(1269,1396163716931960863),(1271,62870636653085369849487502),(1272,7674624745369370738828),(1273,87421711728787),(1274,1396146124410314777),(1275,136904701575352),(1276,2941225),(1278,1396146124611698719),(1280,113260906021007),(1284,1144030862040801305),(1286,113260906135695),(1287,89464347903039054343880729),(1290,9150553435095270719608),(1292,1540287703718486089),(1294,7969822193993922060423),(1296,120411020066973),(1301,846777897163235461),(1304,7932928701997742473352),(1307,108202919607636519171989542),(1309,77076031591943567542861958),(1311,139654620749944),(1313,824258249356419222),(1316,792721505079361672),(1320,1693492011779170345),(1321,2089023),(1325,9297978755151536250903),(1327,9298185943824139460677),(1328,7969961814928219381907),(1330,1144034165945630846),(1335,37480722203628425615786028),(1336,2089191),(1337,17114259615),(1340,13758627997),(1345,99135754491495030974652441),(1349,1261055726500126728),(1355,972895730502393991),(1357,10921224683490514378760),(1358,31133566412661804285370376),(1361,70126220906306276918108296),(1362,2941239),(1363,2029313002488157380616),(1364,257506036793998641153001570312),(1370,8412679160296561352741),(1371,574473094970082798742581878982),(1372,118210789040281),(1373,7674633752569565028492),(1374,17114194079),(1381,99139887170170534710812740),(1383,7674638256168252850309),(1385,118761148981408),(1386,66194592298161547586437254),(1387,136900472963112),(1389,76171108312835801694470316),(1391,14429708441),(1392,972878686863958151),(1394,7969822190145161535621),(1397,262470492295739762522475372550),(1400,13208620914545437368393),(1401,886422498893990006202122821705),(1402,37480722203628425615786021),(1404,227054990180374),(1405,129757942980784),(1406,14430052512),(1407,1540278906014588953),(1409,107598235323386772274618404),(1410,118761215746193),(1412,14497276039),(1413,120960775856281),(1416,138555176222820),(1419,1878068121399894053),(1420,792717656788680840),(1421,136904768422041),(1423,14765711561),(1424,17114456254),(1426,14429905049),(1427,136903627563161),(1432,118761685704851),(1434,116558701961241),(1436,13490184345),(1444,11437373172956055117849),(1448,127008090284239),(1451,17114652862),(1454,11437445230550093045801),(1455,93695551328666361425813529),(1458,117111948312733),(1462,11363649245956354228265),(1464,14905203422929881440260),(1465,12544348975607361216585),(1471,855784546662424726),(1477,6789163015433339715717),(1488,50176177573767325092659228)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2751072 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13141f5884f06e5 0x44403384c1089e 0x258c1e785990ab2 0x19ec378871b0dde) (w 0x79c3c742258de6 0x13c44a2854d0f1a 0x273428482250fe2 0x174c2cc86ef12c6)) (q (w 0xdfc2034225879e 0xdf4297830f0152 0x2dc409854d01fe 0x20bc07b899b03c2) (w 0x13c44a282ed0316 0x2de112804b1242 0x3bc06f8a530099 0x2dc3f8811100ce))) (q (q (w 0x174c4648915044a 0x136588804b1242 0x1341be80d111b5 0x251430d88eb0912) (w 0x412026c4f11336 0x13c432b86330bf6 0x23ac05bc9450b9a 0x15dc48640d18c36)) (q (w 0x62c30c8905055e 0x174c068832f1156 0x3462c788f9128a 0x2dc197804d1155) (w 0x186c47580d1105e 0x22aa026c58f11f2 0x236a05bc32f0096 0x23e402689210096)))) (q (q (q (w 0x7da025c4af09a6 0x13c402588ab065e 0x3462d1890c8097 0x12e0f0804b0209) (w 0x23ac4a285cd02b9 0x2432112c4f10c36 0x19ac482873d09ee 0x23ac2e988f90c32)) (q (w 0x3fc4b588db0c36 0x20ec0684233844a 0x19ac455890514be 0x894119812f0c32) (w 0x186c47585d300a6 0x3464b584f10c66 0x3444a285cd02c5 0x346278861b11d6))) (q (q (w 0xabc486840307a5 0x22ac1258619120a 0x72427884c907d2 0x19ec05b88db14b6) (w 0x225447c893d0de6 0x24841cb85d3066a 0x22ac025882f009a 0x1762025c0d1065e)) (q (w 0x41430d88eb03ce 0x2de25580a8809b 0x34427885750a99 0x28842cb404b8096) (w 0x72425180a88393 0x13402584670a8a 0xcd444a861b11d6 0xa52025c4f101a2))))) (q (q (q (q (w 0x11ac55b404d811a 0x75c554408d884e 0x178c3f840d180c2 0x141a025c5710096) (w 0x200a0e4c1730a42 0x98415f85fd0cb2 0x85c18188630362 0xb342d3826a8363)) (q (w 0x92449486ff0776 0x88c1ab818f0626 0x1c10b81b10606 0x18b20c7c8ab070e) (w 0x1c0c3ca86270722 0xe1c18183570776 0x211c4fc82508363 0x195c48685e10456))) (q (q (w 0xe44332892114e2 0x6c40fe821f120a 0x22ac0c7887d05b6 0x3fc01488f9025e) (w 0x20bc0f587cb038e 0x157c0b181e703c2 0x6c604c84b2831f 0x87e02580291239)) (q (w 0x8b408780571551 0x43e0ce88f880af 0xe4410f862511d5 0x6242c8890d021e) (w 0x48c3a4410f90fa 0x134447c4189825a 0x89631488eb043e 0x8940c48151031d)))) (q (q (q (w 0x18a4475821f11f2 0x298423c41898662 0x87c47c818902c6 0x137c198862911d6) (w 0x18a4475821f11f2 0x63e30e891c8313 0x8ac14641898312 0x1bd443e83870626)) (q (w 0x20bc455862d0f3a 0x43c07f8129025e 0x87c47c88030312 0x137c268862911d6) (w 0x18a4475821f11f2 0x14444e6410f831e 0xa9c23985c68253 0x63e0e380a68313))) (q (q (w 0x27da112c4ed110d 0x1972116c4dd0aba 0x294c2ca42338842 0x220420884490f82) (w 0x8e64a28663112e 0x24ac1f480530f61 0x13b40c78a530b2a 0x22040888239110e)) (q (w 0x8e64a28663112e 0x9bc2bb8573111d 0x225c11c88690672 0x22044a281470cc6) (w 0x90e12f83d48473 0x186425787b1077a 0xfbc3e0826f09da 0xfa430d85b70ace)))))) (q (q (q (q (q (w 0x9442bb888e84a3 0xda4290854e84a3 0x12d430585bb0bde 0xa5c25887bd05d6) (w 0x162c075888d0ffa 0x44444880fb0b6e 0x1d14224888f0d3e 0x171444b825115fe)) (q (w 0x5e43ec861b1112 0xb641dd425f9102 0xc3c17886d306d6 0x294c1d680df00da) (w 0x13b40c7814f003a 0x8c4117825f110e 0x1bd434f8449111e 0x2bfc3a282390e12))) (q (q (w 0x4442e2889704a2 0x251444188911102 0x222412581790fb2 0x162c447401d8c36) (w 0xe3c137888d028a 0x3ec00e832d0c32 0x12fc448861b1112 0x51617482e2803b)) (q (w 0x10ec40d80a3133d 0x2a2c06080ff139e 0xb6c34f868b0aae 0x2a0c3de871f03ae) (w 0x19c24a84b50752 0x164c20887c10fb2 0xa3c05540a3911e 0x95c12a820f044e)))) (q (q (q (w 0x26f2055c6cb0d16 0x14dc44b85ef0466 0x1d141fc8a190072 0x1ad434480ab0e3e) (w 0x3bc06f83ad0cde 0x15c03388831122 0x14241af84770b26 0x77422d854f06d2)) (q (w 0x206c0ee8a791036 0x140c16d80a3111e 0x7443487d903ae 0x24d4545405782f2) (w 0xba429940ab8216 0x116c14e8a7906d2 0x225a060c1e31072 0x278c2b2418f8b8a))) (q (q (w 0xac1b780c70bf2 0x2cc4468095159e 0x4c41b4835f0f02 0x29e4284840d026e) (w 0x116c053854f0182 0x15c3de81e30a06 0x222405180ab1036 0x5e43ec80670c36)) (q (w 0x10443e0801d10d2 0x153a015c449111e 0x15ac05585090876 0x5e43ec80670146) (w 0x10443e0801d10d2 0xac2d6888d0892 0x160c2108b2080af 0x17ec2a440a3912e))))) (q (q (q (q (w 0x28c210865d0a4a 0x71c2e288970b06 0x15c44484e9014e 0x19c224888f0056) (w 0x7443481790fb2 0x223c2bb88968057 0xac44085730cc6 0x21a40bc87d9128a)) (q (w 0x1484009401d803a 0x114102840f08d6 0xf9c2a48657011a 0x12bc25f863f0aee) (w 0x17044a282250c32 0x221c31585b502f2 0x764a2834b003a 0xda42e285bf112d))) (q (q (w 0x222c26e85490a42 0x170429a402b803a 0x251431f862b089a 0x7444584dd0a92) (w 0x8b431a40458056 0x222c26e8b09110e 0xb7c1a54057803a 0x15c4b585b50672)) (q (w 0x744458179128a 0x171c17583d48147 0x102c0db853b03da 0xcb433188970cb6) (w 0x11405183490c32 0x18fc053802b1356 0x222c26e8179128a 0x90c4ac402b803a)))) (q (q (q (w 0x13742a4846b08e2 0x222c1a485b70056 0x13741a48443003a 0x15a022c01d1116) (w 0x63a015c02b088a 0xac4b583390632 0x744458179008a 0x12bc2518056803b)) (q (w 0xeb4369401d803a 0x11342bb86348057 0x15e04c89f0808b 0x28e53884bd112d) (w 0x18843fe80eb1111 0x17c40c383bf0fb2 0x143c32b85bf076e 0x199c3328895112e))) (q (q (w 0x7600e88930146 0x28e09f8ad30709 0x29e2c4861f11dd 0x202405184ef0a81) (w 0x188446f85310a5a 0x12ea051c4af0a9e 0x81c17d8a6f04da 0x734581849106b2)) (q (w 0x237c27a8623079e 0x115425586210aa6 0x234c31f88b711ea 0x1d8c4b188ef0aaa) (w 0x6ac07b88088157 0x153c3118657003a 0x213413b80ab0202 0x26543c980a30c56))))))) (q (q (q (q (q (q (w 0x18b43cd871d0f22 0x16fc47a40a3814e 0x28e051851f0a5a 0x187c0518a7111e1) (w 0x72051c57b07da 0x3dc22940a78c46 0x79c07887e48157 0x114c05180ab1012)) (q (w 0x28e33388f9020e 0x76c0e181971575 0xbcc2e140ab8162 0x23e410f88ea8183) (w 0x122c21a8534818f 0x406222844d07f6 0x41e47d802911d9 0x5e64048029100d))) (q (q (w 0x61e478802911c5 0x23420c7c10f0fe1 0x14c43274197836a 0x6d617b83388357) (w 0x12a0dbc61d0039 0x1ac1a241c38c2e 0x6620edc1a913a2 0x29e400641818302)) (q (w 0x237a102c1c903ba 0x14840064197832e 0x198c0e142078a5e 0x34a110c221041f) (w 0x186c2bb88ed065e 0x34a112c61d003a 0x15dc476822509ee 0x83c110861d003a)))) (q (q (q (w 0x83c50442218c36 0x12ac29780be844b 0x16ac1d380d2817f 0x36a116c61d003a) (w 0x186448340db8c3a 0x884176887f16da 0x47c1fe82048467 0x18640e4807501c6)) (q (w 0x24a40c5883109e2 0x23ec1b382330dc6 0x2db203ac221003a 0x38e11082ed06ce) (w 0x4a45b981850e49 0x1ba4492871b1322 0x166407186e30dce 0x46c483846304fa))) (q (q (w 0x52403a88dd0c32 0x187400e82ed01b6 0x1a410f822d10fe 0x884182800f11f6) (w 0x299203ac4b71232 0x79c5a88a21017e 0x3dc40a807509ca 0x198c2c281b701a6)) (q (w 0xfc457540758aee 0xc440a185390a7a 0x2fe1768305001e 0xc4a03ac0750385) (w 0xc14007830f0182 0x13c416a81048183 0x14441e5867881a7 0x2fe0c580bf0dde))))) (q (q (q (q (w 0x234206dc0f10039 0x58448940e381e2 0x79c29a4105899a 0x113422285490aa2) (w 0x2d60e980b48237 0x266c06984a30069 0x47e278837d03ce 0xfbc08f81431031)) (q (w 0x47e176807510f2 0x1d8c37b86450399 0x118439e873f05f6 0x161c2aa80ff098e) (w 0x1864319887707c2 0x13c408f886b065e 0x21e41f780690096 0x7208fc1b700ea))) (q (q (w 0x47c30e87fb01ee 0x4a60a28ace823f 0x50e03a84dd0209 0x1544251846d0a99) (w 0x8bc118802a828b 0x334567808a8057 0x336314801c8117 0x414439811f10e9)) (q (w 0x1d4279861b10e2 0x34c01a414989e2 0x21d4096898d008a 0x5144398871023e) (w 0x22e4278814902a6 0x116278814902a6 0x186c30e80db10e5 0x79c0c840d38fae)))) (q (q (q (w 0x21c407b87fb025b 0x255c30d8873023e 0x21fc31580d30292 0x21d4081887d0cc6) (w 0x21fc02284d0823f 0x47c26e80d30cc6 0x12ac4cc404595ae 0x4fc2df803501a7)) (q (w 0x199c332887d10fe 0x36a01ac04510f6 0x137c3eb88730c46 0x40c43a803509b2) (w 0x11443d866710fa 0x1162268912806b 0x7206dc1190b51 0x84400e411f86ea))) (q (q (w 0x52619a801c828b 0x720c2c21d0039 0xc0c00e41c38652 0x846313801c840b) (w 0x7210ec3310039 0xc9400e4217842e 0x8b6193801c8443 0x72119c2f70675)) (q (w 0x251c00e423986ee 0x946168801c8487 0x7212fca2b0039 0xbdc3d4426d9286) (w 0xa36521801c84df 0x72147cb7f0039 0xbdc28142958d66 0xa9e154801c852f)))))) (q (q (q (q (q (w 0x720d2c1a50039 0xbdc23f42a988f6 0x316062801c857f 0x720cdc2f70335) (w 0xbdc21d42d18882 0x43e087801c85ab 0x11200ec18f0039 0x6f4163418f89be)) (q (w 0x18342328564837b 0x340f842c78baa 0x136c55141f18026 0x5f6282817c85bf) (w 0x1d22171c5210e61 0x7ec00b42f78c42 0xbee47385270a3a 0x7920bfc17f10bd))) (q (q (w 0x4c0ca800d078e 0x147429382fb03f6 0x14b4186419591ce 0x77453c41fb8a3e) (w 0xc0e10e820485f7 0x87a145c28b06f5 0x5e4408421f80d2 0x6060c081a082f3)) (q (w 0x1eea045c4b50115 0x52412f414d829a 0x68429888f906ce 0x960f3802506ae) (w 0x237a18cc61711f1 0x20240db861b01ee 0xc96278816303ce 0xd9c40481ab11f1)))) (q (q (q (w 0x172c27e835706ca 0x22840d5c1ad04fe 0x23c4192832f0292 0xc961d9887500ea) (w 0xc96192861911dd 0xdfc1c68a3b11f5 0x2ad41b381d10a8e 0x7dc0db88f9104a)) (q (w 0x1c278884d0c2e 0x1864004806f0f8e 0x21d403f88d30b26 0x1d4478832500fa) (w 0xbb40ef886c800f 0x8ac47788b711e6 0x1b9449481b710ea 0x2a7436186c107e6))) (q (q (w 0x14c00d82db04aa 0x23bc004806f0f8e 0x1fc46985930c32 0x21d400388a10456) (w 0x1d4478832500fa 0x941b28808800f 0x228455a827f136a 0x23bc003832f0292)) (q (w 0xc9403e861910ea 0xf82003c07511e2 0x21d40d588a10986 0x23bc003807511e2) (w 0x23dc0db88f70766 0x28c003c8f70c32 0x6e02781b28013 0x26d2012c0950341))))) (q (q (q (q (w 0xb64036404f850e 0x1be331821e80db 0x195a03fc30d0999 0x2dc205ec531017a) (w 0x12c43e980ef075a 0x6ce11c864e8357 0x1f920efc0a311ed 0x162c0e64239800e)) (q (w 0xee01d8418839b 0x133213fc26b0069 0x2a94237432589c6 0xca657287c8864f) (w 0x1b22039c0730069 0xd4440543318456 0xd4439543358ffe 0x175c30443398eb6))) (q (q (w 0x99e13380348677 0xd16097822d0615 0x7140e080ad06e1 0xc7411b82508383) (w 0x20a2126c221049a 0x20b21a4c7e904da 0x6dc3f7434b836e 0x1cc21b4c66706af)) (q (w 0xda41d8436f8a56 0x26420f818086d3 0x28c20c0c27b023e 0x3ec4048371825e) (w 0xdce1168807101e 0x208c07d83711049 0x161c1b981cb1056 0x51413580cd0552)))) (q (q (q (w 0x8b40e3827905ca 0x145423040fb8106 0x7441389651046 0x29c1088ae5019a) (w 0x72c1a48825103e 0x3fc1a282d1038e 0x9b407d830b0242 0x761b48021045a)) (q (w 0x31606281b702f1 0x112c1758a0d1631 0x334062426b8106 0xc74090801d04d6) (w 0x3ec18383450616 0xb44116826d0042 0x9340bc401d86d2 0x6dc1cd812f0636))) (q (q (w 0x33403e830302b2 0x31611681c7042e 0x3ee3c281d1103d 0x6940db80cd02f1) (w 0x4840ae84df051e 0x9b40e380c501f6 0x1ee2062c2d1045a 0x7406281d50396)) (q (w 0x761b4826d0042 0x209441180291059 0x2ae427584f1018b 0xa541238051143a) (w 0x3ee116826d051a 0x163441180011059 0x2b9441384eb09e2 0x484412881f0422)))))))) (q (q (q (q (q (q (q (w 0x1ee407d812f0256 0x71c0ea81cb0692 0xd41b4822d04da 0xbf44b24001803a) (w 0x14c16d88ce849b 0x6dc0b187b9105a 0xc74111824d15ca 0x61441383070b1a)) (q (w 0x484412881f0422 0x3ec07f812f0256 0x9b401083490fea 0x231a07dc035045a) (w 0xa041ff424d8652 0x4840958019078a 0x2b9406687c484d7 0x1d5a140c22d04d6))) (q (q (w 0xa0401487c715ca 0x4bc11681b7049a 0x22140c1210256 0x2bca004c369025e) (w 0x6144ca88e1060e 0x256c13587910422 0x8b40c38029004e 0x4bc27884eb02f2)) (q (w 0xf7c0fe843c804f 0x2534481809d0e7a 0x1f24474890b0422 0x5e40048027118e) (w 0x13ac0aa84f109de 0xd413680210502 0x7400080fb03a2 0x4ac09780ff038e)))) (q (q (q (w 0x562000c3690242 0xa3414a82470086 0xda4116801d0002 0x2c40244001838e) (w 0x2e841d281c5051e 0x71c18280b50fea 0x40e981cf0ca2 0xe8c162865c8013)) (q (w 0x123c26b401d848e 0x1294014882500ae 0x14bc29581f11046 0xc1c41687310a42) (w 0x7419083230386 0xb0c40b8193038e 0x7600081cf0012 0x4c25280af13e1))) (q (q (w 0x1cc404c85210a5e 0x196c1618817060e 0x71c1618193003a 0x760048001039e) (w 0x884147838b0349 0x208a004c009003a 0x6dc4168029019a 0x2c84103401d904a)) (q (w 0x207c0c083070e62 0x205c00e8135027a 0x73c0048a730326 0x1fd2004c1c70002) (w 0x73c0e9800914e6 0x12ac15840018002 0x29c40004009813e 0x208c01488248003))))) (q (q (q (q (w 0x5e40e580c4803b 0x9e27584f109be 0x207c0ea80790f71 0x1e43db40498fea) (w 0x1240e581d10032 0x57402081630242 0x9e1168027038e 0x1f1c3e480290f89)) (q (w 0x10e02183208083 0x12648f834f087d 0x137c2758665020d 0x13c426f84eb0092) (w 0x8b4000802703ee 0xc8454d82a8804f 0x14c1168005051a 0x1e743658211006a))) (q (q (w 0x51c010803514a2 0x49c46181f709de 0x1d1a002c0a7045a 0x152c5c58029106e) (w 0x13ac46181c7000a 0x27cc11681f709be 0x2ea002c027024e 0x1402188c7030a)) (q (w 0x49c1c988c313e6 0x9c0a38021045a 0x28fc3308106800b 0xe4c0ae84df09d6) (w 0x43c1168001038e 0x932021c027014e 0x1260e3882d03a2 0xa6261802904d5)))) (q (q (q (w 0x33402081d10039 0x6dc024802900f2 0x4bc095812102aa 0x51c010822d0086) (w 0x1600280270306 0x7605380011081 0x140b184f1147e 0x40e380a7021e)) (q (w 0x42f24005845a 0xa63328830804f 0x25412f81b90331 0x2c404a84a88087) (w 0xbd44b5808a8093 0x4dc11b82bd0092 0x1261d0831d0162 0x94402181b705e9))) (q (q (w 0xd2a021c04905ae 0x10c1ab801d039e 0x10e00281c7003a 0x12641681cf0fdd) (w 0x1e600e800506ad 0x1e40eb81b70f91 0x10e00e80430117 0xa72045c01d0115)) (q (w 0x12d442f80ad00ae 0x6144f988c6812b 0x217c04a831f005e 0x1e40e781b7105a) (w 0x71c00e80430116 0x20440e987ee803b 0x40e984388087 0x42f2801d0117)))))) (q (q (q (q (q (w 0x6dc0214095800a 0x76002801d012a 0x740e1808b0085 0x70c0218027000a) (w 0x92013c005003a 0x8fc0e0829d023e 0x8fc0cf408b86c2 0xba402b84a70376)) (q (w 0xe8401782510132 0xbd4045402f896a 0x942012c02f004a 0x4a202bc4b50156) (w 0xd8405982f502e2 0x15c01284b5047e 0x71c42087c9005e 0x9c00e81c30002))) (q (q (w 0x5fc053807903ae 0x9600e81c30002 0x12403c81cf0051 0x1400e81c3004a) (w 0x6bc3a340018002 0x1601087490c42 0x1d7a00ec5b90069 0xcc26f802581e2)) (q (w 0x112c2238451070a 0x1d2417b8747000a 0xa602381bc804f 0x6ca002c0150009) (w 0x2fc10f402f8a62 0xc62aa80308067 0x11e18289a70615 0x18cc02bc3370069)))) (q (q (q (w 0x7343228b1680f3 0x87c2c5825a8117 0x16dc01a4095879e 0x27e1738034813b) (w 0xd2055c2130069 0x16c401a40ad828a 0x2c62d38034815f 0xd2059c32d0069)) (q (w 0xb8401a40b585d6 0x20e04180348177 0xd2043c0870069 0x1f401a40898112) (w 0x1de03b803480fb 0xd205fc2170069 0x88401a40c58656 0x41e12e803481f7))) (q (q (w 0xd208fc2370069 0x85401a4127847a 0x4d610d80348253 0xd2040c0810069) (w 0x8ec01a413d84b2 0x5c610e8034828b 0xd20bfc2610069 0x99401a418184d2)) (q (w 0x60e1258244806b 0x6d20c3c24b048d 0x92c11941938496 0x1d2401380a68333) (w 0x231c0cfc667004f 0x26a44cb8b02834b 0xb040c141af8aaa 0x15c04e8b1a8307))))) (q (q (q (q (w 0x6ce0cf88c700af 0x6d60cf84f1118d 0x265415c838116b9 0x6b437185cf1252) (w 0x18641b3872b09fa 0x9c19781490eb6 0x67c46380750eba 0x67c46386330366)) (q (w 0x6dc4634149836a 0x3fc1c941ad833e 0x1d1c07b80950032 0x1d7419c832f0c36) (w 0xd9c2da872d00ea 0x1cac0d981ad004e 0x67c46381490b5a 0x1c1a882188033))) (q (q (w 0x1cac0d683670032 0x6cc0da81490b5a 0x231c03a80210eba 0x940138147033e) (w 0x660d2800783fe 0x860cf88c7036e 0x9605a81e91491 0x9e04f81290069)) (q (w 0xa0a0a4c4af05bd 0x94a05dc09f0176 0x1c5c361805b0076 0x22400e842e8077) (w 0x314083832080b7 0x33c01f80ca820f 0x33e097815c8197 0x92203cc09d00f1)))) (q (q (q (w 0x2fc102412f899e 0x9fc2168266833f 0x6b61ac80fc834b 0x6020d9c13504cd) (w 0x120c0c1270162 0xd2002c00b0022 0xd6457a41b58156 0x6e62aa81cd08ba)) (q (w 0x3400980170041 0x4e296851f001b 0x135c1f4894b0a31 0x2654219893b01fe) (w 0x18b43ce87910dea 0x5c07887e8802f 0x5e0d381030146 0xd0c2ed80bd052d))) (q (q (w 0x178432d837f002e 0x137c32b80a70c3e 0x29c431f80051226 0x28c2df8013163e) (w 0x12ea00bc2bb0206 0x265438e81b90a1a 0x1e443cd89630ec6 0x205431680bd8f26)) (q (w 0x1154255855303ce 0x18fc26f813f14ca 0x243c46681030146 0x172c01741a78cca) (w 0x3c407581cd102a 0x243c31687930ec6 0x21bc0d3402f8cca 0x28c01787f309be))))))) (q (q (q (q (q (q (w 0x2b2a017c6650206 0x1e6c05e871d109e 0x18fc26f862d0f26 0x14c440a890f119a) (w 0xee408180a30cca 0xbc3328531102a 0x237428b8463120e 0x34c532402f8cca)) (q (w 0x40c05184df027e 0x1fcc26f886f0cca 0x28c33280a701e2 0x137c26640bd8206) (w 0x14c400983c3080a 0x40c051802f017a 0x23b458f80138cca 0x199430f81030146))) (q (q (w 0xc941e1402f802e 0x14017853103f6 0x23b430f80130c7e 0x5c08180a30cca) (w 0x18242de80ba8027 0x188400940178c06 0x152443780b68027 0xda017c4df031e)) (q (w 0x183201bc6670026 0x2de05785d7013e 0x1f2c03181d702ed 0x1f2a05ec495096a) (w 0x3ac0d588130e62 0x1a7c00986671192 0xa443c889950f3a 0x1d8c2aa8b03039a)))) (q (q (q (w 0xf720bbc62d0f26 0x5dc227806b109e 0x73458180310522 0x71c10889050aaa) (w 0x199c46d88c90a9e 0x1d8c3ce869f0026 0x1c743c889950f26 0x18b405e862d0f36)) (q (w 0x43401787f1006e 0x199c15d890d11b6 0x121c054402f8026 0x63c2cb81e70a5e) (w 0x4c33384df021e 0x236c2e489048063 0x18b43c980370422 0x199c15d810d0062))) (q (q (w 0xbe01785090026 0x43a018c4a30235 0x79c33382bb0b2e 0xde009802f15fa) (w 0x14bc290830d03c9 0x204a002c005163e 0xaec3f8800501d6 0xdc009802f0cce)) (q (w 0x1433380c6800b 0x58421a40058026 0x140ca84d91226 0x12017c0131082) (w 0x195c42040378c4a 0xdc482833f0bc2 0x4343168791132a 0x243446d802f0146))))) (q (q (q (q (w 0x2a2017c0130cce 0x239c273851d0b7e 0x4c01786671082 0x4c4208a71000a) (w 0x4e32381cc800b 0x17bc305833b0b79 0x128c006402f8946 0x1cc03e8018806f)) (q (w 0xa6c150827e8033 0x28e05682a880d7 0x32054c0d30019 0x124c00640bd8a5e) (w 0x137c0c7803103ce 0x2c0088020821b 0x28c153400b802a 0x175c1bc401182e2))) (q (q (w 0x14bc290807e802b 0x1fe58f84db0016 0x13bc044817106b5 0x99c02881a48147) (w 0x6405d8180821f 0xc8418e8121073a 0x1e1a08dc127018a 0x132c0c1416185e6)) (q (w 0x4fc054416782ce 0x148405e40a98b7e 0x29e4017800c817b 0xba403f81e905c6) (w 0x4e609c817a82ef 0x13640ca8a710209 0x243c139890682f7 0x1864470418191ba)))) (q (q (q (w 0x33e19780ce8307 0x1fba0c7c4e500f1 0x9dc00641a581e2 0x7240d3c1dd05f6) (w 0x6e626f8b0a8357 0x34c09f886f0019 0x204407487ee81a7 0x34e26f80d2827f)) (q (w 0x12ac0068a710089 0x1162a4886f095e 0x6d20ddc1f90fc5 0x3c447440818102) (w 0xa0a0dec621036b 0x2c12841c18016 0x71600583068387 0xaaa0f8c00b0611))) (q (q (w 0x2c04841f98016 0x7ee00582a88123 0x25ea0ffc00b0685 0x2c08d42058016) (w 0x4600580108237 0x5a05dc00b0175 0x5ec48f400b8016 0x28fa00bc91d0cc6)) (q (w 0x6d426c852b008a 0x6f43f7417b923a 0x5ee3f7813f02f6 0x34a0dac2e90191) (w 0x5e00b817b0a52 0x5c069c0f711d1 0x263411f40179022 0x5c0f384df0372)))))) (q (q (q (q (q (w 0x126444f401782f6 0x6e6043849a82f7 0x227a0dec0f111c5 0x186c112420781e2) (w 0x84c10787f28427 0x5c0a18213802e 0x1c04f80808287 0x16cc099812f0326)) (q (w 0x1d404884d5157a 0x1e27085b50c66 0x21c05a80a10371 0x7b40c980290a76) (w 0x2bf42cd84d10cb6 0x16d4319807f095e 0x84c00384e11302 0x33a003c0170286))) (q (q (w 0xa243e688ad03d6 0x80c3658995068e 0x604483876b0ec2 0x237447685930c32) (w 0x186c107890f1232 0xa62728075031e 0x238c054810d0905 0x28627280750c36)) (q (w 0x186c470810d0909 0x2a630b80750c32 0x5ec07b810d0ffd 0x12c1b380a906a2) (w 0x2c9c30d80a10c2e 0x139403a802900f2 0x1e62ba8afc8053 0x28611582af13f9)))) (q (q (q (w 0x1394014807909e5 0x23da003c017000e 0xa00bc00707b2 0x125c0d34029800e) (w 0x3c447480798a56 0x198c00b40a98fde 0x2a409f40cf923e 0x4365b284f48153)) (q (w 0x42c46c8583056d 0x23dc3f78663123e 0x154200bc017000e 0x140425a81e9021a) (w 0x2a44168049002e 0x5e3f78007027e 0x1ac01a83170cb5 0x7404f8afb0542))) (q (q (w 0x14ac473406b83fe 0x2a40d288e88153 0x6e200bc017027e 0xccc1cf40a9803a) (w 0x13ac4cd810d854a 0x4fe00b812f83c2 0x29402a82230079 0x2bc106803507e2)) (q (w 0x18e41a6403d8ab2 0x240c047897702d2 0xb4c29c853d007a 0x56c0f587c902ca) (w 0xbb400b8911118a 0xb343788119070e 0x3cc07086f30d52 0x1b944da828703fa))))) (q (q (q (q (w 0x40c48e818b0dde 0x23dc454878906ca 0xad415b4055800e 0x23644628903011e) (w 0x14e429e8625123e 0x231404187c902ca 0x4641c380171222 0x1bcc35486f10ee2)) (q (w 0x26d414380f30cc6 0x24740c586ef0dca 0x20b43c483650206 0x1c47b88a9027e) (w 0x240c4f0890a811f 0x5fc01e80b10446 0x7ac0a987c904fe 0x4641768017118a))) (q (q (w 0x1b944da81fd0de2 0x1c47b818b0dde 0x4342a8403d9152 0xa1c0478055007a) (w 0xb3437289b501c2 0x20b40c587890dde 0x1c47b8365027e 0x5c27588d91152)) (q (w 0x79c295854c807b 0x13ac01e80559022 0x5ac2b2403d802e 0x9c09485d70492) (w 0x5cc0fc4027815e 0xc043c3408f834e 0x17bc00587350b96 0x142411f8543139a)))) (q (q (q (w 0x240c2aa858b011e 0x8d417c81c1004e 0xbec55e8a711216 0x20b400b806f123e) (w 0x3dc40889110066 0x23a445482ed11b2 0x9e00388f7007a 0x92448180af0365)) (q (w 0xf5c0928157012a 0x29c4485802701fe 0x5c037891f157a 0x23dc4888033105a) (w 0x23a445488d9000e 0xf3c1e84027807a 0x182c48185cb0b0e 0x70449880b70016))) (q (q (w 0xbe40df85430176 0x20c0aa816f022e 0x9c029801900e6 0x2af407b8811046a) (w 0x247c538890b07de 0xcc416801700de 0xf447488a91222 0x2e46c800711ee)) (q (w 0x261c013c031047d 0x3dc41688110016 0xf4474834f0066 0x5c47b891111b2) (w 0x2ce4005c8a9000e 0x12341384031802e 0xb340fe82ef006a 0xd943c489b50206))))))))) (q (q (q (q (q (q (q (q (w 0xf60c586ef0dca 0xf440881e70b5d 0x12bc218805b0c4a 0x2c277801d0112) (w 0x22a4018882d002e 0x22e2018c00711ee 0x23a407b881103ce 0x5c00584ef0062)) (q (w 0x13ac06281f68017 0xf6062815e8063 0x1ce00b800b09d6 0x27c055811502fd) (w 0x1e94331891f03fe 0x314014891d00e6 0x1522014c0170016 0x11c13d817d07c6))) (q (q (w 0x24740f38663123e 0x48431080d902ba 0xc4014801900fa 0x5c00580c509d6) (w 0xa403788e88053 0xd8a018c00711ee 0x23a400b800b018a 0x27c0ff40738052)) (q (w 0x240c057813504fe 0x247c08d890b012a 0x1cc07f87a50cc6 0x87c00b800b018a) (w 0x23dc46c802911d2 0xb1c00a4073800e 0x8fc00487a0802b 0x5d400a83e507ce)))) (q (q (q (w 0x27c09e80f71022 0x247c02381070642 0x6403e81210062 0xa4474834f00e6) (w 0x5c00580c5000e 0x13bc01e800a8013 0x5600480170112 0xc6c48f8b21081d)) (q (w 0x23a4133806f024e 0x1e9409583db005a 0x744ac805b002a 0x2427784af0112) (w 0x1c47b800b018a 0xfbc1984009802e 0x23dc21b87888017 0x20b42758009000e))) (q (q (w 0x13ac02a8017025e 0x240a00ac8a9002e 0x172c2c3859d082e 0x242f586090c16) (w 0x79c013854c8033 0x23a4037891e804f 0xa600388f7002a 0xb6c48585930015)) (q (w 0x1f24538849500ca 0x240a005c2410a9e 0x242c37781670b92 0xbb400485a9061e) (w 0xdfc00388f71152 0x8ac3768b5c805b 0x7cc48181671216 0xc61bf88a90012))))) (q (q (q (q (w 0xc41668019005d 0x27142c3815900a6 0x2af40cc82f90382 0xd3c01385430a12) (w 0x2c11f85ef1642 0x24441b38033105a 0x3dc408801703ce 0x87c454800911b2)) (q (w 0x1c47b801511d2 0x3fc01640198052 0x142411f8b210032 0xa4019882d0016) (w 0x23a407b881103ce 0x23dc48888a9002a 0x23640048017000e 0x27bc06580b8802b))) (q (q (w 0x66c13782990132 0x13ac06940198342 0x1b0a013c811002e 0x240a014c5dd09f2) (w 0x20441b280290c4a 0x2416d88d900ca 0x164c408802701a6 0x156a013c00911b2)) (q (w 0x9c06780298b7e 0x9e40880d31216 0x1f2406984eb03e9 0x9e4088017004e) (w 0x9e0138a71019d 0xdfc20d86150775 0x242c32d83ef0b26 0x7442a7849514e2)))) (q (q (q (w 0x2447b806505b6 0xc48e836711b2 0x54539882d000e 0x5c01381e7019e) (w 0x1e8404d80188013 0x243e484b505c6 0x5c0f3800304ee 0x9c0678a73000e)) (q (w 0x16fc0674003802a 0xe0138003047e 0x34c25780290a91 0xc27780cf1022) (w 0x5c001812d002e 0xa004c6170007 0xbb406d40158c36 0x25840988020802f))) (q (q (w 0x1f8a00cc961026e 0x186c46f402782f6 0xa607880070006 0xb600180150a45) (w 0x8344d4822f05b9 0x1b8c3b883bb0962 0x2be437886ff0d2e 0xfbc08880231692)) (q (w 0xeea011c2ed00b2 0x2be437f86e3009e 0x19d436d802314a6 0x16407680dd0592) (w 0x23941b3811105da 0x17bc006402387de 0x12d405a82e30c16 0x75c41187c505f6)))))) (q (q (q (q (q (w 0x201c4768023039e 0x5447180e90cc6 0x3c04e80090096 0x26014800300ea) (w 0x10bc01a80510319 0xeec0fe8053059a 0x1a7437f89b51516 0x1bbc37989290dca)) (q (w 0xa8c41189f5070e 0x1c33188ed166a 0xa41768075013a 0x12bc00184ed06ce) (w 0x24016801511a2 0x154c2bc88068047 0x12bc01181c703a6 0x2400a88d109da))) (q (q (w 0x5444f40098006 0x13b40cb40098012 0x2cc31986190c36 0xc04e80070012) (w 0x83c001400981e2 0x1d430d81bc8047 0x186c103402d8006 0xa4001802d0ae6)) (q (w 0x25ac071402d8012 0xc0168193002a 0xa016c009028e 0x186c471402f8c32) (w 0xf6001803180ea 0xb40118a730b09 0x24d42b0404f8006 0x5402788230216)))) (q (q (q (w 0xa401e83ef0012 0x13e4e281c4807b 0x53201ec0f10079 0x14e416786e50ec6) (w 0x24dc2d086990a7a 0x15542c682031516 0x1542028c1cf0216 0x1843e2805583d2)) (q (w 0x29cc4118b3500a2 0x12bc0c18617018e 0x23b445988d109da 0xa40038031002a) (w 0x8c001802d0012 0x1e32004c0f1007a 0x52a011c7630782 0x2411c8003075e))) (q (q (w 0x16fc0064029800e 0xc64af818a805b 0x1d447e84ff1051 0x1c00482390006) (w 0x1f840c9896a807b 0x60a028c0030012 0x1d44718027075e 0x1f8c02b80070472)) (q (w 0x208a02cc0030012 0x60c59c84fd0062 0x12c1b3805911a2 0x1f8c013805702da) (w 0x2411c8003002a 0xfc01a4015800e 0x6fc56a829f1402 0x7c405d817305c6))))) (q (q (q (q (w 0x29e455e82f9001a 0x1fcc16a829707ce 0x1a403780330a26 0x25407f87eb013a) (w 0x1fa411c802f0fce 0xc03a800700ae 0x2732013c0150012 0x1dbc4b187630116)) (q (w 0xc8411181af1352 0x3fc01387db0166 0x1f9c2aa80950b16 0x1d402b87e9005e) (w 0x2411c8015043e 0x1fa2013c003000e 0x2400180750052 0xc03a82628053))) (q (q (w 0x266c1be82ac8063 0x5c0178827066a 0x3dc18283670062 0xa42788239043e) (w 0x240018015004e 0xdf40064017800e 0x120c0f0898d05f6 0x5c2ac83af007a)) (q (w 0xc03a802909e2 0x5410f8367004e 0x3600380090472 0x44c39880390839) (w 0x28644de80d50a7a 0xfbc20887170e7e 0x249c0d440178b26 0xbfa014c59301aa)))) (q (q (q (w 0x11f43098a37049e 0x1dc420a841906b2 0x14f450c87410e36 0x3e425c802901fa) (w 0x1f4400b86e501ca 0x144428581bb14e6 0x87c1b384b70a12 0x343ed87eb002a)) (q (w 0x164c003823907de 0x2400180750fd2 0x52c0014017804e 0x5c3f940298012) (w 0x1fa4014835f0cc6 0x5410f800300ea 0x9c00380090472 0x58c02984ac802f))) (q (q (w 0x1e3401d81e70d86 0x80c07280f90906 0x18cc2c38229079e 0x21403a88a5065e) (w 0x5410f8367004e 0x5c278800d0472 0x3600380090006 0x2f40f384f10a99)) (q (w 0x202c017c1e7131a 0x13c400a861901ee 0x6b200bc003002e 0xec28887170ede) (w 0x127c07280f90f1a 0xf3c101855506be 0x341f78593002e 0x5410f802706ce))))))) (q (q (q (q (q (q (w 0x3600380090472 0x258c14983410e49 0x14e429e86ef04fa 0xa8c3e883110316) (w 0xbb407b80930f9e 0x2144b580b30fb6 0x1f843f580750fd2 0x5410f8003001a)) (q (w 0xa400380090472 0x1d40038022802f 0x163410180030b6a 0x10bc00d840e8047) (w 0xeec12b837f00a6 0xb6c01187010d86 0x15440e381e90f6a 0x144257842307ce))) (q (q (w 0x80c2c68297129e 0xd9c0148559002e 0x1d43f487e10b6a 0x8e400a821f00d2) (w 0xc00680070012 0xcbc01e88a4802f 0x1d446b84f31672 0x87c1b38057001a)) (q (w 0x1c0048239002a 0x1e00b80030c32 0xafa004c4f1005d 0x5c0048015001a) (w 0x284405400d8006 0xcbc23480f70fea 0x2400684f31672 0x5c02b8619000e)))) (q (q (q (w 0xe0028003002a 0xda003c11f0639 0x2240a440098956 0xc0db400d8162) (w 0x5e0018210802b 0xc6200dc0030199 0x1ec0104023843e 0x14474402780e2)) (q (w 0xbe00181848053 0x29a018c0030415 0xc12140338006 0xde00181c2806b) (w 0x7ea01cc0030529 0xc116403b8006 0xfe0018170807b 0x2025c003017d))) (q (q (w 0xc07d40018006 0x15e00180ac80a3 0x28a02cc003033d 0xc00840698006) (w 0x46002891e8007 0x51c4168049154d 0x53c03683ba80df 0x3bc06f869d0dfe)) (q (w 0xc3c01586f31252 0xe1c30886430c72 0x8fc0f7406d8462 0xdfc1c38b21105a) (w 0x31c011834e80e3 0x1ce0a383528047 0x1d6271808902bd 0xb7203dc04b0041))))) (q (q (q (q (w 0xc9c18940838516 0x134426680ff07d2 0x1448140858456 0x43c091807a8117) (w 0x7404480750802 0xfc26f84af00b6 0x198c01a400d801a 0xd4c474403f800a)) (q (w 0x1ab40184075828e 0x5c04540318ce6 0xd6002803480f7 0x23dc26f800d0209) (w 0x159c002891f0fde 0x65447b400d807e 0x1403f88f68117 0xb2c0c480c8811f))) (q (q (w 0x2a405a82ef0c1a 0x12bc00e81ed010e 0x9240404087802e 0x24455e8205013e) (w 0x2bf420080870266 0x742578045011a 0x22c047801709b6 0x51c01a863f0ace)) (q (w 0x1447b891f001a 0x4c33c4045807e 0xf3c25886990ec6 0x14ec56d40138212) (w 0x29e411f865b0bde 0x7a425a80b50e62 0x1ec0d180130f92 0x3401a88a90c7e)))) (q (q (q (w 0x6c014804511b2 0xfc00b8005123e 0x72417d802c8027 0x1448f8013105a) (w 0x1400d8075007e 0xf241e6400d801a 0x16c218811907d2 0x2ce4257801d105a)) (q (w 0x1a427788110a2a 0xd4044801b0052 0x143f788a9001a 0x20b424e80028027) (w 0xa404a80ff0232 0x3403d801b03ce 0x23643f788a9123e 0xe01f80050026))) (q (q (w 0x8bc00f85cf0061 0x26a420c8b03039a 0x26541da871b0ece 0x145425d87350e72) (w 0x204400d8029079e 0x23642c583ef0006 0x1ec01a85550026 0x144548911001a)) (q (w 0x16540ec805c8007 0xe1c0d1891100de 0x15a410482748027 0x1c0457c81610ec6) (w 0x155416c83bb0dfe 0xbc406187a6803f 0x4c00f802d8056 0x142c32085110c8e)))))) (q (q (q (q (q (w 0x73c08885550c96 0xe62009c911070e 0x1bbc02983e912c6 0x68c4f5806f0b2a) (w 0xdac015401f870e 0x1eb41dd402b86ba 0xb42e782d90c9a 0x4c00f806d0056)) (q (w 0x73c20881110aaa 0xa400e84af070e 0x244445480030036 0x14007807b006a) (w 0x62457d4013801a 0x1f2442e80b5004a 0x204431f801d0026 0xd400d802901d6))) (q (q (w 0x4e00b80050006 0x5c48f801d0855 0x4c41681dd007e 0x6c01480eb1022) (w 0x51c25f80350c7e 0x4e00680050006 0x39c1dd86dd0105 0x1f241b7881106da)) (q (w 0x1bfc34b87610962 0x3c0e7838715f2 0xa41fb80350aaa 0x115c1178111012a) (w 0x162c006800307de 0x22a403d801311b2 0x18c2c1400f800a 0x1e4021401d83ae)))) (q (q (q (w 0x14c18a401f828e 0x9042c181e30ab6 0x1f2400f84b5016a 0xa4007882d003a) (w 0x44400988d9012a 0x3400288a90006 0xe8c003400380f6 0x2c943f7400780a2)) (q (w 0x11a006c0050006 0x14402b804b142a 0xd4a007c03f123e 0x340a3800f0076) (w 0xa4003805103be 0x14001891f0036 0x2240a0400d807e 0x26a439b89cc801f))) (q (q (w 0x204428a800f11b2 0x11c11180570076 0x240c02887a50072 0x6c014821f000e) (w 0x3e00b803f123e 0xfc03e806b123d 0x1400687ef001e 0x265457840138006)) (q (w 0x273407f87350072 0x145400988d9012a 0x3c02c80371022 0x1c48180510fde) (w 0x6c014800d043e 0xfc0018005123e 0x15c01d400f802e 0x4e0038051008e))))) (q (q (q (q (w 0x71402b80bb02fd 0x51403b831d073a 0x3404a88d900a2 0x247c00d80291206) (w 0x5c01f80050006 0x7141aa81c0803b 0x8401d80d700ae 0x1c01b8013003a)) (q (w 0x247c00c882d0216 0x3c002800300a2 0x51c1a9803f001a 0x1400d8029001e) (w 0x12c01d8072801b 0x6c014800f001a 0x144002891f000e 0x247c15b803f0006))) (q (q (w 0xe00a803f000a 0x1e00182db01a1 0x3600d80150051 0x6d2007c03f0021) (w 0x7b405c8097004e 0x9e457e81870276 0x67403f81ff0202 0x8459284af0066)) (q (w 0x136c0078a971662 0x10941f340118006 0x1cc40ff823f0362 0x12bc02a81e9000a) (w 0x16940274013802e 0x662578b570bd2 0x154200ec0730019 0x137c0f3837d0012)))) (q (q (q (w 0x242c11181ae8013 0x1e9453881fd0072 0x7fc13c802f0076 0xf400289030b32) (w 0x7e0018017001a 0x20b4012c3870109 0x240c2aa858d1672 0x1426d851b1216)) (q (w 0x92013c0170006 0x9600185550b1a 0xb6c54e83e903c9 0x20b458287c900c2) (w 0x242c01387ef004a 0x12bc008851b1152 0x3c00284db1206 0xada008c0170006))) (q (q (w 0x1b1412a80258456 0x16641c383bb0e06 0x236403288a91206 0x1f240ea82db0022) (w 0x24408836d1202 0xc0078035000a 0x2b7c4164009802e 0x2a9a004c0050012)) (q (w 0x19c00281cf004a 0x4e401040258006 0x23040d5802f047e 0x2044012882d0122) (w 0x243f7833d01d6 0x1400888d91152 0x26001800d001e 0x37c361889b141d)))))))) (q (q (q (q (q (w 0xd74324867900be 0x15542cc83cf0c96 0x472010c00d0006 0xeec38089630ec6) (w 0x15543e482db0042 0x2314488890b02ee 0x144818075050a 0x6c001800d006a)) (q (w 0x196c1bf8a71002e 0x459281ff0fde 0x1400888d90012 0x8040264009801e) (w 0x1c1449480c10b9e 0xb6c07a83bb0dfe 0x46006800306da 0x72c00881f50081))) (q (q (w 0x20b40bc83870232 0x24444a68b39025a 0x22a40ef80231206 0x3400d800511b2) (w 0xfd423a4011802e 0x342c6856d16be 0x128441680490006 0x1cc42b7823f0bc2)) (q (w 0x1c37880410ee2 0x15b411583e90626 0x29c4485858d0aaa 0x236401188c51222) (w 0x3ac0bc80710222 0x22a448181df0fde 0xc00d8011000a 0xada008c017001a)))) (q (q (q (w 0x141c3811908be 0xd7c15b40218006 0x20b40058509004b 0x79c00289030042) (w 0x2e00b8003001a 0x240c01185150049 0x3400d81df000a 0xada010c0170006)) (q (w 0x5e400587ef0ae6 0x77c45480110042 0xc00780050012 0xf2425d400b8036) (w 0x544380842912c6 0x61c1bf80390776 0xb6c570865b031a 0x7fc0fa82790082))) (q (q (w 0x6425780010322 0x14541b6800b007a 0x24011812d02f2 0xc006800f000a) (w 0x1446c894d0036 0xd741c183ba8023 0x14e4425870712ee 0x89c34c869d0a7a)) (q (w 0xb6c00382b3126e 0x4c142804100c2 0x8c462891103fe 0x242c2c68001069e) (w 0x20b408589030032 0x340ef800514e6 0x7400b801b0006 0x2446c80110fde))))) (q (q (w 0x1e00780050016 0x77c00f802102f1 0x2dcc0ed40118036 0x1a6c42789630e36) (w 0x42c2b184fb0d32 0x1fbc0338a73105a 0x10441e785990022 0x8c0058001000e)) (q (w 0x240c462800903be 0x5c00780051222 0x5400680030036 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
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
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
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
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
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
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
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
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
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
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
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
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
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
  have u74 := (R u10 Z459 10)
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
  have good : Claims4 f s2751072 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3947,(R u1 Z3 1),(R u1 Z3 1)⟩,Z896,Z1800,(R u120 Z2901 120)⟩,⟨⟨Z183,Z4034,Z183,Z183⟩,(R u85 Z1069 85),(R u37 Z1970 37),Z3345⟩,⟨⟨Z513,Z4143,Z513,Z513⟩,(R u122 Z1332 122),(R u37 Z2296 37),Z3615⟩,⟨(R Z670 u69 69),(R u32 Z1554 32),(R (R Z2644 u113 113) u123 123),Z3823⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z3969,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,Z934,Z1857,(R u122 (R u121 Z2978 121) 122)⟩,⟨⟨(R Z298 u69 69),Z4055,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1109 85),Z2044,Z3445⟩,⟨⟨Z541,Z4167,Z541,Z541⟩,(R (R Z1391 u89 89) u123 123),(R u112 Z2359 112),Z3661⟩,⟨(R Z723 u74 74),Z1596,Z2677,Z3868⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3992,(R u65 Z116 65),(R u65 Z116 65)⟩,Z980,(R u37 Z1885 37),(R u64 Z3161 64)⟩,⟨⟨Z378,Z4090,Z378,Z378⟩,(R u85 Z1166 85),Z2188,Z3508⟩,⟨Z560,(R u21 Z1452 21),(R Z2406 u48 48),Z3721⟩,⟨(R Z773 u111 111),(R u37 (R u1 Z1672 1) 37),(R u37 (R u21 Z2716 21) 37),Z3905⟩⟩,⟨⟨⟨Z158,Z4013,Z158,Z158⟩,Z1036,(R u37 Z1913 37),(R u64 Z3265 64)⟩,⟨⟨(R u10 Z465 10),Z4116,(R u10 Z465 10),(R u10 Z465 10)⟩,(R u120 Z1215 120),Z2257,Z3560⟩,⟨Z616,Z1510,(R Z2565 u58 58),Z3775⟩,⟨(R u112 Z810 112),Z1760,Z2806,Z3928⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3951,(R u65 Z21 65),(R u65 Z21 65)⟩,Z902,Z1813,(R (R u120 Z2909 120) u128 128)⟩,⟨⟨Z187,Z4039,Z187,Z187⟩,(R u21 Z1078 21),(R u101 Z1987 101),Z3385⟩,⟨⟨Z518,Z4148,Z518,Z518⟩,Z1355,Z2329,Z3619⟩,⟨(R u10 Z683 10),(R u32 Z1560 32),Z2649,Z3835⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3974,(R u65 Z65 65),(R u65 Z65 65)⟩,Z944,Z1866,(R u122 (R u121 Z2982 121) 122)⟩,⟨⟨Z317,Z4062,Z317,Z317⟩,Z1129,(R u112 Z2048 112),Z3465⟩,⟨Z545,Z1424,(R u112 Z2367 112),Z3668⟩,⟨Z741,(R Z1600 u96 96),Z2681,Z3872⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3996,(R u65 Z126 65),(R u65 Z126 65)⟩,Z988,(R u101 Z1891 101),(R u64 Z3173 64)⟩,⟨⟨Z402,Z4099,Z402,Z402⟩,(R u85 Z1170 85),(R (R Z2196 u41 41) u59 59),Z3514⟩,⟨(R u10 Z566 10),(R u21 Z1464 21),(R (R u112 (R Z2482 u111 111) 112) u128 128),Z3735⟩,⟨Z779,Z1712,(R u101 (R u85 Z2742 85) 101),Z3915⟩⟩,⟨⟨⟨Z162,Z4017,Z162,Z162⟩,Z1040,(R u101 Z1934 101),Z3317⟩,⟨⟨(R u10 Z471 10),Z4121,(R u10 Z471 10),(R u10 Z471 10)⟩,(R u120 Z1224 120),(R u112 Z2261 112),Z3569⟩,⟨Z622,(R u32 Z1514 32),Z2604,Z3782⟩,⟨(R u112 Z818 112),Z1765,(R u120 Z2837 120),Z3933⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3958,(R u65 Z26 65),(R u65 Z26 65)⟩,Z920,Z1818,(R u57 Z2925 57)⟩,⟨⟨(R Z270 u5 5),Z4044,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u21 Z1083 21),(R u101 Z2000 101),Z3415⟩,⟨⟨Z522,Z4156,Z522,Z522⟩,(R (R Z1365 u28 28) u59 59),Z2346,Z3645⟩,⟨Z695,Z1566,Z2656,Z3858⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3980,(R u1 Z91 1),(R u1 Z91 1)⟩,Z956,Z1870,(R u122 Z3094 122)⟩,⟨⟨Z334,Z4080,Z334,Z334⟩,(R u21 Z1140 21),(R u112 Z2055 112),Z3491⟩,⟨Z550,Z1434,(R u112 Z2371 112),Z3690⟩,⟨Z749,(R u32 Z1614 32),(R u120 Z2686 120),Z3881⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4002,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1011 u28 28),(R u101 Z1898 101),Z3211⟩,⟨⟨Z406,Z4103,Z406,Z406⟩,Z1188,(R (R (R Z2219 u105 105) u111 111) u123 123),Z3522⟩,⟨Z596,(R u85 Z1481 85),(R (R u112 (R Z2486 u111 111) 112) u128 128),Z3752⟩,⟨(R u32 Z785 32),Z1727,(R Z2777 u56 56),Z3919⟩⟩,⟨⟨⟨Z174,Z4022,Z174,Z174⟩,(R u21 Z1048 21),(R u101 Z1939 101),Z3322⟩,⟨⟨(R u10 Z475 10),Z4126,(R u10 Z475 10),(R u10 Z475 10)⟩,(R u57 Z1248 57),(R u112 Z2268 112),Z3577⟩,⟨Z647,Z1532,(R Z2618 u59 59),Z3789⟩,⟨(R u21 (R u1 Z836 1) 21),Z1774,(R u120 Z2841 120),Z3938⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3963,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z924,(R Z1842 u44 44),(R u122 (R u121 Z2974 121) 122)⟩,⟨⟨Z287,Z4051,Z287,Z287⟩,(R u85 Z1104 85),Z2024,Z3433⟩,⟨⟨Z531,Z4160,Z531,Z531⟩,Z1373,(R Z2353 u48 48),Z3654⟩,⟨(R Z718 u74 74),Z1579,Z2663,Z3862⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3984,(R u1 Z103 1),(R u1 Z103 1)⟩,Z969,(R u37 Z1878 37),(R u57 Z3112 57)⟩,⟨⟨(R Z352 u69 69),Z4084,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u21 Z1144 21),(R u10 Z2135 10),Z3500⟩,⟨Z556,(R Z1441 u96 96),Z2395,Z3712⟩,⟨Z761,(R u64 (R u32 Z1626 32) 64),(R u120 Z2692 120),Z3897⟩⟩,⟨⟨⟨Z150,Z4007,Z150,Z150⟩,Z1018,(R u37 Z1907 37),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨(R (R (R Z455 u74 74) u89 89) u105 105),Z4111,(R (R (R Z455 u74 74) u89 89) u105 105),(R (R (R Z455 u74 74) u89 89) u105 105)⟩,(R u32 Z1196 32),(R u112 Z2250 112),Z3543⟩,⟨(R Z612 u74 74),(R u32 Z1501 32),Z2541,Z3757⟩,⟨Z804,Z1735,(R u120 Z2793 120),Z3923⟩⟩,⟨⟨⟨Z178,Z4027,Z178,Z178⟩,(R u85 Z1060 85),(R u37 Z1959 37),Z3328⟩,⟨⟨(R u10 Z479 10),Z4131,(R u10 Z479 10),(R u10 Z479 10)⟩,(R u10 Z1294 10),(R u37 Z2278 37),Z3601⟩,⟨(R Z665 u69 69),Z1546,Z2639,Z3816⟩,⟨(R u85 (R u65 Z862 65) 85),Z1788,(R u120 Z2889 120),Z3942⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3948,(R u1 Z9 1),(R u1 Z9 1)⟩,Z898,Z1801,(R (R u120 Z2906 120) u128 128)⟩,⟨⟨Z184,Z4036,Z184,Z184⟩,(R u85 (R Z1075 u69 69) 85),(R u37 Z1971 37),Z3351⟩,⟨⟨Z515,Z4145,Z515,Z515⟩,(R (R Z1335 u74 74) u89 89),(R Z2299 u41 41),Z3616⟩,⟨Z671,(R u32 Z1556 32),(R Z2645 u123 123),Z3825⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z3970,(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,Z936,Z1863,(R u122 (R u121 Z2979 121) 122)⟩,⟨⟨Z300,Z4057,Z300,Z300⟩,(R u85 Z1110 85),(R u120 (R u112 Z2045 112) 120),Z3446⟩,⟨Z542,(R (R Z1393 u89 89) u123 123),Z2362,Z3663⟩,⟨Z724,Z1597,(R u120 Z2678 120),Z3869⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3993,(R u65 Z117 65),(R u65 Z117 65)⟩,Z981,(R u37 (R Z1888 u5 5) 37),(R u64 Z3162 64)⟩,⟨⟨Z386,Z4092,Z386,Z386⟩,(R u85 Z1167 85),(R (R (R Z2191 u41 41) u44 44) u59 59),Z3509⟩,⟨Z561,(R u21 Z1456 21),(R u112 Z2472 112),Z3722⟩,⟨(R Z774 u111 111),(R u37 (R u1 Z1678 1) 37),(R u37 (R u21 Z2719 21) 37),Z3906⟩⟩,⟨⟨⟨Z159,Z4014,Z159,Z159⟩,Z1037,Z1931,(R u64 (R u32 Z3268 32) 64)⟩,⟨⟨(R u10 Z466 10),Z4117,(R u10 Z466 10),(R u10 Z466 10)⟩,(R u120 Z1218 120),Z2258,Z3563⟩,⟨(R Z617 u74 74),(R u32 Z1511 32),(R Z2567 u58 58),Z3776⟩,⟨(R u112 Z812 112),Z1761,(R Z2827 u56 56),Z3929⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3953,(R u65 Z22 65),(R u65 Z22 65)⟩,Z904,Z1814,(R (R u120 Z2910 120) u128 128)⟩,⟨⟨Z191,Z4040,Z191,Z191⟩,(R u21 Z1080 21),(R u101 Z1988 101),Z3399⟩,⟨⟨Z519,Z4151,Z519,Z519⟩,Z1358,Z2335,Z3620⟩,⟨(R u10 Z684 10),(R u32 Z1561 32),Z2650,Z3840⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3975,(R u65 Z68 65),(R u65 Z68 65)⟩,Z945,Z1867,Z3052⟩,⟨⟨(R Z326 u5 5),Z4063,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u21 Z1130 21),(R u120 (R u112 Z2051 112) 120),Z3467⟩,⟨Z546,Z1428,(R u112 Z2368 112),Z3670⟩,⟨Z745,(R Z1601 u96 96),Z2682,Z3873⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3997,(R u65 Z127 65),(R u65 Z127 65)⟩,Z989,(R u101 Z1894 101),(R u64 Z3174 64)⟩,⟨⟨Z403,Z4100,Z403,Z403⟩,(R u85 Z1171 85),Z2205,Z3515⟩,⟨(R u10 Z567 10),(R u21 Z1467 21),(R u112 (R Z2483 u111 111) 112),Z3742⟩,⟨(R u32 Z780 32),Z1723,Z2753,Z3916⟩⟩,⟨⟨⟨Z163,Z4018,Z163,Z163⟩,Z1041,(R u101 Z1936 101),Z3318⟩,⟨⟨(R u10 Z472 10),Z4122,(R u10 Z472 10),(R u10 Z472 10)⟩,(R u120 Z1227 120),(R u112 Z2262 112),Z3570⟩,⟨(R Z643 u5 5),(R u32 Z1515 32),Z2610,Z3783⟩,⟨(R u112 Z821 112),Z1770,(R u120 Z2838 120),Z3934⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3959,(R u65 Z27 65),(R u65 Z27 65)⟩,Z921,Z1822,(R u57 Z2927 57)⟩,⟨⟨(R Z272 u5 5),Z4047,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u21 Z1085 21),(R Z2009 u111 111),Z3424⟩,⟨⟨Z525,Z4157,Z525,Z525⟩,(R (R Z1366 u28 28) u59 59),Z2347,Z3651⟩,⟨Z700,Z1570,Z2657,Z3859⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3981,(R u1 Z92 1),(R u1 Z92 1)⟩,Z959,(R u37 Z1873 37),(R (R Z3103 u123 123) u128 128)⟩,⟨⟨Z335,Z4081,Z335,Z335⟩,(R u21 Z1141 21),(R u120 Z2056 120),Z3493⟩,⟨Z551,Z1435,Z2375,Z3696⟩,⟨Z751,(R u64 (R u32 Z1615 32) 64),Z2689,Z3882⟩⟩,⟨⟨⟨Z141,Z4003,Z141,Z141⟩,(R Z1013 u28 28),(R u101 (R Z1904 u69 69) 101),(R u64 Z3214 64)⟩,⟨⟨(R u10 (R u1 Z408 1) 10),Z4104,(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,(R u32 Z1190 32),(R (R Z2220 u105 105) u123 123),Z3524⟩,⟨Z597,(R u85 Z1487 85),(R (R u112 Z2487 112) u128 128),Z3754⟩,⟨(R u32 Z789 32),Z1729,(R u120 Z2790 120),Z3920⟩⟩,⟨⟨⟨Z175,Z4023,Z175,Z175⟩,(R u21 Z1050 21),(R u101 Z1941 101),Z3323⟩,⟨⟨(R u10 Z476 10),Z4127,(R u10 Z476 10),(R u10 Z476 10)⟩,(R u57 Z1251 57),Z2269,Z3578⟩,⟨Z648,Z1536,(R Z2619 u59 59),Z3791⟩,⟨(R u21 (R u1 Z842 1) 21),Z1775,Z2849,Z3939⟩⟩⟩,⟨⟨⟨⟨Z35,Z3964,Z35,Z35⟩,Z925,(R Z1843 u44 44),(R u122 (R u121 Z2975 121) 122)⟩,⟨⟨Z288,Z4052,Z288,Z288⟩,(R u85 Z1106 85),(R (R Z2035 u48 48) u56 56),Z3436⟩,⟨⟨Z532,Z4161,Z532,Z532⟩,Z1384,Z2354,Z3656⟩,⟨(R Z719 u74 74),Z1591,Z2667,Z3863⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3985,(R u1 Z104 1),(R u1 Z104 1)⟩,Z970,(R u37 Z1879 37),(R u57 Z3124 57)⟩,⟨⟨Z359,Z4087,Z359,Z359⟩,Z1154,(R (R (R Z2138 u41 41) u44 44) u58 58),Z3501⟩,⟨Z557,(R Z1442 u96 96),Z2399,Z3713⟩,⟨Z764,(R u32 (R Z1627 u28 28) 32),Z2693,Z3899⟩⟩,⟨⟨⟨Z151,Z4008,Z151,Z151⟩,Z1020,(R u37 Z1910 37),(R (R (R (R Z3260 u111 111) u123 123) u125 125) u128 128)⟩,⟨⟨(R u10 Z460 10),Z4112,(R u10 Z460 10),(R u10 Z460 10)⟩,(R u32 Z1199 32),(R u112 Z2254 112),Z3546⟩,⟨(R Z613 u74 74),(R u32 Z1503 32),Z2551,Z3763⟩,⟨Z805,Z1753,(R u120 Z2794 120),Z3924⟩⟩,⟨⟨⟨Z180,Z4031,Z180,Z180⟩,(R u85 Z1062 85),(R u37 Z1960 37),Z3331⟩,⟨⟨(R u10 Z480 10),Z4132,(R u10 Z480 10),(R u10 Z480 10)⟩,(R u10 Z1296 10),(R u37 Z2284 37),Z3608⟩,⟨(R Z666 u69 69),(R Z1548 u96 96),(R (R Z2641 u113 113) u123 123),Z3817⟩,⟨(R u85 (R u65 Z868 65) 85),Z1796,(R u120 Z2891 120),Z3943⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3949,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z899,Z1808,(R (R u120 Z2907 120) u128 128)⟩,⟨⟨Z185,Z4037,Z185,Z185⟩,Z1076,(R u37 Z1972 37),Z3352⟩,⟨⟨Z516,Z4146,Z516,Z516⟩,Z1341,(R u101 Z2311 101),Z3617⟩,⟨(R u10 Z677 10),(R u32 Z1558 32),(R (R Z2646 u113 113) u123 123),Z3830⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3971,(R u65 Z62 65),(R u65 Z62 65)⟩,Z941,Z1864,(R u122 (R u121 Z2980 121) 122)⟩,⟨⟨Z305,Z4058,Z305,Z305⟩,(R u85 Z1111 85),(R u112 Z2046 112),Z3458⟩,⟨Z543,Z1422,Z2365,Z3665⟩,⟨Z734,Z1598,(R u120 Z2679 120),Z3870⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3994,(R u65 Z118 65),(R u65 Z118 65)⟩,Z983,(R u101 Z1889 101),Z3166⟩,⟨⟨Z400,Z4097,Z400,Z400⟩,(R u85 Z1168 85),(R (R (R Z2193 u41 41) u44 44) u59 59),Z3510⟩,⟨Z563,(R u21 Z1458 21),(R u112 Z2476 112),Z3724⟩,⟨(R Z775 u111 111),(R u101 (R u65 Z1692 65) 101),(R u37 (R u21 Z2720 21) 37),Z3907⟩⟩,⟨⟨⟨Z160,Z4015,Z160,Z160⟩,Z1038,(R u101 Z1932 101),(R u64 (R u32 Z3271 32) 64)⟩,⟨⟨(R u10 Z469 10),Z4118,(R u10 Z469 10),(R u10 Z469 10)⟩,Z1220,Z2259,Z3564⟩,⟨Z619,(R u32 Z1512 32),(R Z2590 u113 113),Z3778⟩,⟨Z814,Z1762,(R Z2829 u56 56),Z3930⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3954,(R u65 Z23 65),(R u65 Z23 65)⟩,Z906,Z1815,(R (R u120 Z2911 120) u128 128)⟩,⟨⟨Z261,Z4042,Z261,Z261⟩,(R u21 Z1081 21),(R u101 Z1996 101),Z3412⟩,⟨⟨Z520,Z4152,Z520,Z520⟩,(R (R Z1363 u28 28) u59 59),Z2336,Z3632⟩,⟨(R u10 Z689 10),(R u32 Z1563 32),Z2651,Z3841⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3978,(R u65 Z71 65),(R u65 Z71 65)⟩,Z946,Z1868,(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59)⟩,⟨⟨Z331,Z4064,Z331,Z331⟩,(R u21 Z1131 21),(R u112 Z2052 112),Z3488⟩,⟨Z547,Z1429,(R u112 Z2369 112),Z3672⟩,⟨Z747,(R Z1603 u96 96),(R u120 Z2684 120),Z3874⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3998,(R u65 Z128 65),(R u65 Z128 65)⟩,Z990,(R u101 Z1895 101),(R Z3183 u58 58)⟩,⟨⟨Z404,Z4101,Z404,Z404⟩,Z1182,(R (R (R Z2217 u105 105) u111 111) u123 123),Z3517⟩,⟨(R u10 Z576 10),Z1470,(R (R u112 (R Z2484 u111 111) 112) u128 128),Z3746⟩,⟨Z782,Z1724,Z2770,Z3917⟩⟩,⟨⟨⟨Z164,Z4020,Z164,Z164⟩,(R u21 Z1044 21),(R u101 Z1937 101),Z3319⟩,⟨⟨(R u10 Z473 10),Z4123,(R u10 Z473 10),(R u10 Z473 10)⟩,(R u57 Z1239 57),(R u112 Z2266 112),Z3572⟩,⟨(R Z644 u5 5),(R u32 Z1516 32),(R Z2615 u59 59),Z3784⟩,⟨(R Z824 u96 96),Z1771,(R u120 Z2839 120),Z3935⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3960,(R u65 Z31 65),(R u65 Z31 65)⟩,Z922,(R Z1839 u44 44),(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59)⟩,⟨⟨Z284,Z4048,Z284,Z284⟩,Z1102,Z2011,Z3427⟩,⟨⟨Z528,Z4158,Z528,Z528⟩,(R Z1367 u59 59),Z2348,Z3652⟩,⟨Z701,Z1571,Z2661,Z3860⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3982,(R u1 Z101 1),(R u1 Z101 1)⟩,Z962,(R u37 Z1875 37),(R u57 Z3106 57)⟩,⟨⟨Z344,Z4082,Z344,Z344⟩,(R u21 Z1142 21),(R u120 (R u112 Z2057 112) 120),Z3495⟩,⟨Z554,Z1436,Z2380,Z3707⟩,⟨Z753,(R u64 (R u32 Z1621 32) 64),(R u120 Z2690 120),Z3895⟩⟩,⟨⟨⟨Z148,Z4004,Z148,Z148⟩,(R Z1014 u28 28),Z1905,(R Z3237 u59 59)⟩,⟨⟨(R u10 (R u1 Z414 1) 10),Z4106,(R u10 (R u1 Z414 1) 10),(R u10 (R u1 Z414 1) 10)⟩,(R u32 Z1193 32),(R (R Z2221 u111 111) u123 123),Z3528⟩,⟨Z600,(R (R Z1496 u89 89) u125 125),(R u57 Z2490 57),Z3755⟩,⟨(R u32 Z791 32),Z1732,(R u120 Z2791 120),Z3921⟩⟩,⟨⟨⟨Z176,Z4024,Z176,Z176⟩,(R u21 Z1057 21),Z1957,Z3325⟩,⟨⟨(R u10 Z477 10),Z4128,(R u10 Z477 10),(R u10 Z477 10)⟩,Z1256,Z2273,Z3579⟩,⟨Z651,Z1543,Z2626,Z3792⟩,⟨(R u21 (R u1 Z847 1) 21),Z1782,Z2850,Z3940⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z3967,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,Z926,(R Z1844 u44 44),(R u122 (R u121 Z2976 121) 122)⟩,⟨⟨Z291,Z4053,Z291,Z291⟩,(R u85 Z1107 85),(R u112 Z2042 112),Z3437⟩,⟨⟨Z533,Z4165,Z533,Z533⟩,(R (R Z1389 u89 89) u123 123),(R u112 Z2356 112),Z3658⟩,⟨(R Z720 u74 74),Z1592,(R u120 Z2674 120),Z3864⟩⟩,⟨⟨⟨Z113,Z3986,Z113,Z113⟩,Z971,(R u37 Z1880 37),Z3129⟩,⟨⟨Z374,Z4088,Z374,Z374⟩,(R u85 Z1156 85),(R (R Z2165 u74 74) u105 105),Z3503⟩,⟨Z558,(R Z1445 u96 96),Z2400,Z3716⟩,⟨Z767,Z1659,Z2697,Z3901⟩⟩,⟨⟨⟨Z152,Z4011,Z152,Z152⟩,Z1025,(R u37 Z1911 37),(R (R (R Z3261 u111 111) u125 125) u128 128)⟩,⟨⟨(R u10 Z462 10),Z4113,(R u10 Z462 10),(R u10 Z462 10)⟩,(R Z1205 u56 56),(R u112 Z2255 112),Z3550⟩,⟨(R Z614 u74 74),(R u32 Z1504 32),(R Z2562 u58 58),Z3773⟩,⟨(R u112 Z807 112),Z1754,(R u120 Z2795 120),Z3926⟩⟩,⟨⟨⟨Z181,Z4032,Z181,Z181⟩,(R u85 Z1065 85),(R u37 Z1961 37),Z3339⟩,⟨⟨(R u10 Z481 10),Z4141,(R u10 Z481 10),(R u10 Z481 10)⟩,(R u10 Z1305 10),(R u37 Z2285 37),Z3613⟩,⟨(R Z668 u69 69),(R Z1550 u96 96),(R (R Z2642 u113 113) u123 123),Z3820⟩,⟨Z883,Z1797,(R u120 Z2892 120),Z3944⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3950,(R u65 Z19 65),(R u65 Z19 65)⟩,Z901,Z1809,(R u120 Z2908 120)⟩,⟨⟨Z186,Z4038,Z186,Z186⟩,(R u21 Z1077 21),(R u101 Z1985 101),Z3375⟩,⟨⟨Z517,Z4147,Z517,Z517⟩,Z1353,(R (R (R Z2325 u105 105) u111 111) u125 125),Z3618⟩,⟨(R u10 Z678 10),(R u32 Z1559 32),Z2647,Z3833⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3973,(R u65 Z64 65),(R u65 Z64 65)⟩,Z943,Z1865,(R u122 (R u121 Z2981 121) 122)⟩,⟨⟨Z308,Z4059,Z308,Z308⟩,(R u85 Z1112 85),(R u120 Z2047 120),Z3463⟩,⟨Z544,Z1423,(R u112 Z2366 112),Z3666⟩,⟨Z736,Z1599,(R u120 Z2680 120),Z3871⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3995,(R u65 Z125 65),(R u65 Z125 65)⟩,Z985,(R u101 Z1890 101),(R u64 Z3172 64)⟩,⟨⟨Z401,Z4098,Z401,Z401⟩,(R u85 Z1169 85),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3512⟩,⟨Z565,(R u21 Z1462 21),(R u112 Z2479 112),Z3733⟩,⟨Z777,(R u101 (R u65 Z1698 65) 101),(R u101 (R u85 Z2736 85) 101),Z3908⟩⟩,⟨⟨⟨Z161,Z4016,Z161,Z161⟩,Z1039,(R u101 Z1933 101),(R u64 (R u32 Z3277 32) 64)⟩,⟨⟨(R u10 Z470 10),Z4119,(R u10 Z470 10),(R u10 Z470 10)⟩,(R u120 Z1221 120),(R u112 Z2260 112),Z3568⟩,⟨Z621,(R u32 Z1513 32),Z2594,Z3780⟩,⟨(R u112 Z816 112),Z1763,(R Z2830 u56 56),Z3932⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3955,(R u65 Z25 65),(R u65 Z25 65)⟩,Z908,Z1817,(R u57 Z2923 57)⟩,⟨⟨Z262,Z4043,Z262,Z262⟩,(R u21 Z1082 21),(R u101 Z1997 101),Z3413⟩,⟨⟨Z521,Z4153,Z521,Z521⟩,(R (R Z1364 u28 28) u59 59),Z2339,Z3641⟩,⟨(R u10 Z690 10),Z1565,Z2655,Z3854⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3979,(R Z87 u74 74),(R Z87 u74 74)⟩,Z954,Z1869,(R u122 Z3093 122)⟩,⟨⟨Z333,Z4079,Z333,Z333⟩,(R u21 Z1133 21),(R u120 (R u112 Z2054 112) 120),Z3489⟩,⟨Z548,Z1430,(R u112 Z2370 112),Z3689⟩,⟨Z748,(R u64 (R u32 Z1610 32) 64),(R u120 Z2685 120),Z3875⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4001,(R u65 Z129 65),(R u65 Z129 65)⟩,Z992,(R u101 Z1896 101),(R (R Z3208 u125 125) u128 128)⟩,⟨⟨Z405,Z4102,Z405,Z405⟩,(R u32 Z1187 32),(R (R Z2218 u105 105) u111 111),Z3521⟩,⟨(R (R Z590 u28 28) u44 44),(R u85 Z1475 85),(R (R u112 (R Z2485 u111 111) 112) u128 128),Z3749⟩,⟨(R u32 Z783 32),Z1726,Z2771,Z3918⟩⟩,⟨⟨⟨Z172,Z4021,Z172,Z172⟩,(R u21 Z1046 21),(R u101 Z1938 101),Z3321⟩,⟨⟨(R u10 Z474 10),Z4125,(R u10 Z474 10),(R u10 Z474 10)⟩,(R u57 Z1242 57),(R u112 Z2267 112),Z3574⟩,⟨Z645,Z1525,(R Z2616 u59 59),Z3786⟩,⟨Z830,Z1773,(R u120 Z2840 120),Z3937⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3962,(R u65 Z32 65),(R u65 Z32 65)⟩,Z923,(R Z1840 u44 44),(R u122 (R u121 Z2973 121) 122)⟩,⟨⟨Z285,Z4049,Z285,Z285⟩,(R u85 Z1103 85),Z2018,Z3432⟩,⟨⟨Z530,Z4159,Z530,Z530⟩,Z1372,Z2349,Z3653⟩,⟨Z705,Z1572,Z2662,Z3861⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3983,(R u1 Z102 1),(R u1 Z102 1)⟩,Z967,(R u37 Z1876 37),(R u57 Z3111 57)⟩,⟨⟨(R Z349 u69 69),Z4083,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u21 Z1143 21),Z2117,Z3496⟩,⟨Z555,Z1440,Z2394,Z3708⟩,⟨Z756,(R u64 (R u32 Z1622 32) 64),(R u120 Z2691 120),Z3896⟩⟩,⟨⟨⟨Z149,Z4006,Z149,Z149⟩,(R Z1015 u28 28),(R u37 Z1906 37),(R (R (R (R Z3258 u111 111) u123 123) u125 125) u128 128)⟩,⟨⟨(R u65 Z443 65),Z4107,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1194,(R (R (R Z2222 u105 105) u111 111) u123 123),Z3531⟩,⟨Z601,Z1500,Z2511,Z3756⟩,⟨(R u32 Z794 32),Z1734,(R u120 Z2792 120),Z3922⟩⟩,⟨⟨⟨Z177,Z4026,Z177,Z177⟩,(R u21 (R Z1059 u5 5) 21),Z1958,Z3327⟩,⟨⟨(R u10 Z478 10),Z4130,(R u10 Z478 10),(R u10 Z478 10)⟩,Z1288,Z2276,Z3591⟩,⟨Z654,Z1545,Z2630,Z3810⟩,⟨(R u21 (R u1 Z849 1) 21),Z1785,(R u120 Z2888 120),Z3941⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3968,(R u1 Z38 1),(R u1 Z38 1)⟩,Z929,Z1851,(R u122 (R u121 Z2977 121) 122)⟩,⟨⟨Z293,Z4054,Z293,Z293⟩,(R u85 Z1108 85),(R u120 Z2043 120),Z3439⟩,⟨⟨Z539,Z4166,Z539,Z539⟩,(R (R Z1390 u89 89) u123 123),(R u112 Z2358 112),Z3660⟩,⟨Z721,Z1595,Z2675,Z3866⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3991,(R u65 Z115 65),(R u65 Z115 65)⟩,Z972,(R u37 Z1882 37),Z3158⟩,⟨⟨Z377,Z4089,Z377,Z377⟩,(R u85 Z1157 85),Z2170,Z3505⟩,⟨Z559,(R u21 Z1449 21),Z2401,Z3718⟩,⟨(R Z772 u111 111),(R u37 (R u1 Z1666 1) 37),(R u37 (R u21 Z2710 21) 37),Z3904⟩⟩,⟨⟨⟨Z155,Z4012,Z155,Z155⟩,Z1032,(R u37 Z1912 37),(R (R (R Z3263 u111 111) u123 123) u125 125)⟩,⟨⟨(R u10 Z463 10),Z4114,(R u10 Z463 10),(R u10 Z463 10)⟩,Z1214,(R u112 Z2256 112),Z3559⟩,⟨(R Z615 u74 74),Z1507,(R Z2563 u58 58),Z3774⟩,⟨Z808,Z1759,Z2804,Z3927⟩⟩,⟨⟨⟨Z182,Z4033,Z182,Z182⟩,(R u85 Z1066 85),(R u37 Z1969 37),Z3341⟩,⟨⟨Z512,Z4142,Z512,Z512⟩,(R (R Z1310 u28 28) u58 58),(R u37 Z2290 37),Z3614⟩,⟨(R Z669 u69 69),Z1553,(R Z2643 u113 113),Z3821⟩,⟨Z894,Z1799,(R u120 Z2897 120),Z3945⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
