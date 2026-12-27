import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1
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
private def s2752634 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211615) (lf 57349) (lf 57349)) (lf 7315267629) (lf 5436465223) (lf 15638241449)) (node (node (lf 13892722831) (lf 98967321215016) (lf 13892722831) (lf 13892722831)) (lf 12282388627) (lf 9003002018649834406036) (lf 2007219)) (node (lf 14698127515) (lf 16845856923) (lf 105181121517887267174711324) (lf 141304224522429)) (node (lf 99517413499013) (lf 14295801989) (lf 15504023779) (lf 3244315))) (node (node (node (lf 9463472261) (lf 3244397) (lf 9463472261) (lf 9463472261)) (lf 3288719399) (lf 1712209) (lf 16980484301)) (node (node (lf 1812127763) (lf 123157516910646) (lf 1812127763) (lf 1812127763)) (lf 9002857885867424759972) (lf 9076798002144061472918) (lf 16980549861)) (node (lf 6936696433977169445004) (lf 68723570810925) (lf 139103053652125) (lf 140203773386943)) (node (lf 10847144907794660253702) (lf 15503777927) (lf 130307497435301) (lf 3227943))) (node (node (node (lf 4765048839) (lf 1179664) (lf 4765048839) (lf 4765048839)) (lf 16040583343) (lf 14027432081) (lf 17114718383)) (node (node (lf 46731190509573) (lf 138552827412566) (lf 46731190509573) (lf 46731190509573)) (lf 105015777091751) (lf 8255152219) (lf 2039929)) (node (lf 855771900466610318) (lf 4228309039) (lf 140202833862875) (lf 17249018081)) (node (lf 57727649128485) (lf 1044953874766020804) (lf 468430992672604198) (lf 3277117))) (node (node (node (lf 9731907717) (lf 1867876) (lf 9731907717) (lf 9731907717)) (lf 11879686313) (lf 14698569875) (lf 1153052362330144944)) (node (lf 47832446984199) (lf 136351858475176) (lf 53332555816989) (lf 17114833147)) (node (lf 29140078370853) (lf 4228259873) (lf 53332690051105) (lf 3293449)) (node (lf 6789194545579406164104) (lf 7315529805) (lf 66527500738601) (lf 3342663)))) (node (node (node (node (lf 1106053) (lf 3318163) (lf 1106053) (lf 1106053)) (lf 7315365933) (lf 7449731143) (lf 2040041)) (node (node (lf 1187857) (lf 125355600674856) (lf 1187857) (lf 1187857)) (lf 33538661834773) (lf 1761367) (lf 2023603)) (node (lf 51129505521691) (lf 4094124061) (lf 139103053766869) (lf 9445872513900345000124)) (node (lf 1026915284316102788) (lf 125908377182341) (lf 59930162520133) (lf 3244321))) (node (node (node (lf 10000375941) (lf 3244399) (lf 10000375941) (lf 10000375941)) (lf 3154436111) (lf 1513254010252525584) (lf 139104127590573)) (node (node (lf 10403094675) (lf 138550679928886) (lf 10403094675) (lf 10403094675)) (lf 9002857885867424645268) (lf 136903762043093) (lf 16443547829)) (node (lf 8117414155484147122316) (lf 103916399665309) (lf 1826911) (lf 9445881521099197104318)) (node (lf 127005338443943) (lf 1035945575865442438) (lf 9003056068993060733092) (lf 3162411))) (node (node (node (lf 11208351879) (lf 123154966773776) (lf 11208351879) (lf 11208351879)) (lf 3288719401) (lf 15101206673) (lf 140203773255855)) (node (node (lf 10182981046450943836164) (lf 136354475212896) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 7010591510958326464662) (lf 14967087323) (lf 9445854497302812360888)) (node (lf 999903581619536014) (lf 69823216672815) (lf 15101321431) (lf 3195139)) (node (lf 468400752277372936) (lf 1044953874766020744) (lf 127008828350631) (lf 3350935))) (node (node (node (lf 9887797121271134789636) (lf 2080894) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 1466419) (lf 50583239802948) (lf 1153051262549885104)) (node (lf 14429642899) (lf 8254890043) (lf 53332555767885) (lf 17114816699)) (node (lf 55528088969221) (lf 4161241120) (lf 53332622835744) (lf 3178773)) (node (lf 8560118009301034123400) (lf 7315628109) (lf 15638257893) (lf 3260747)))) (node (node (node (node (lf 1089541) (lf 3228003) (lf 1089541) (lf 1089541)) (lf 12684992677) (lf 14966989007) (lf 1941613)) (node (node (lf 6493974569610265067656) (lf 123157382692916) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 32988906012692) (lf 47834259308566) (lf 1859795)) (node (lf 51129505521685) (lf 68723570860061) (lf 139103322218709) (lf 2089087)) (node (lf 25841275035655) (lf 56630687883271) (lf 57731139018789) (lf 3178789))) (node (node (node (lf 13221798021) (lf 3342703) (lf 13221798021) (lf 13221798021)) (lf 7449468943) (lf 15101206735) (lf 69826438291503)) (node (node (lf 14161207443) (lf 125358553464916) (lf 14161207443) (lf 14161207443)) (lf 30239992635415) (lf 15101272277) (lf 16712130775)) (node (lf 12819112091) (lf 139100905971885) (lf 69825498701911) (lf 17249067261)) (node (lf 100617059360903) (lf 14564335815) (lf 61029942616163) (lf 3309867))) (node (node (node (lf 7305658333200028598407) (lf 139647641436176) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 26941055115281) (lf 5704933395) (lf 17248936169)) (node (node (lf 99516339626117) (lf 138553766936676) (lf 99516339626117) (lf 99516339626117)) (lf 9076653869361651826838) (lf 14967070931) (lf 9445854496202495295672)) (node (lf 6509830173) (lf 17114325179) (lf 140202699612375) (lf 3260675)) (node (lf 92919941079177) (lf 745551) (lf 8781695141208057757862) (lf 3260741))) (node (node (node (lf 112710479126669) (lf 116558702215196) (lf 112710479126669) (lf 112710479126669)) (lf 3959873587) (lf 121510599237843) (lf 811091)) (node (lf 14429905047) (lf 4501284810151336230938) (lf 53332555702301) (lf 68727731888189)) (node (lf 10773348923201055662084) (lf 1613893) (lf 8302034753247350751392) (lf 3326229)) (node (lf 483375) (lf 15906513101) (lf 16712016103) (lf 3211601)))) (node (node (node (node (lf 1409392645) (lf 3211625) (lf 1409392645) (lf 1409392645)) (lf 15906349229) (lf 13893165199) (lf 1639378441399271468)) (node (node (lf 7674638256168252833928) (lf 138550545711156) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 103916265447573) (lf 9076798002144061571270) (lf 16980582645)) (node (lf 121506572230805) (lf 4094009373) (lf 139103322218653) (lf 69827176546398)) (node (lf 56627600613383) (lf 15503843527) (lf 468429893160960036) (lf 3309861))) (node (node (node (lf 2617319431) (lf 3219847) (lf 2617319431) (lf 2617319431)) (lf 16040468655) (lf 1712333) (lf 17114718439)) (node (node (lf 29139004465171) (lf 139652204838996) (lf 29139004465171) (lf 29139004465171)) (lf 30239925518358) (lf 1117015867454570708) (lf 17114783927)) (node (lf 12819062935) (lf 1135011022429847708) (lf 12913153249393756520526) (lf 17249067233)) (node (lf 1035923583082487942) (lf 14027366537) (lf 56631493189671) (lf 3227955))) (node (node (node (lf 1188972292462395396) (lf 1490998) (lf 1188972292462395396) (lf 1188972292462395396)) (lf 97318524493969) (lf 14698586323) (lf 17248919761)) (node (node (lf 810733704834072708) (lf 139653412798566) (lf 810733704834072708) (lf 810733704834072708)) (lf 136901614297257) (lf 9224371956933029675162) (lf 8389615675)) (node (lf 15100813469) (lf 17114325167) (lf 14967038159) (lf 3350935)) (node (lf 101716705222821) (lf 14631420108) (lf 1908841) (lf 3211591))) (node (node (node (lf 918828892453707908) (lf 126454307012636) (lf 918828892453707908) (lf 918828892453707908)) (lf 12282405043) (lf 121510330671253) (lf 2023669)) (node (lf 1270064576834273307) (lf 12819325107) (lf 68725718556701) (lf 68727664771132)) (node (lf 125905692598437) (lf 1459221259950268420) (lf 9445746396616225063072) (lf 3293463)) (node (lf 12483674284) (lf 14832738445) (lf 136904835915945) (lf 3244381))))) (node (node (node (node (node (lf 155653) (lf 3244383) (lf 155653) (lf 155653)) (lf 4094009381) (lf 6376005711) (lf 16712016101)) (node (node (lf 11745222791) (lf 100066832859176) (lf 11745222791) (lf 11745222791)) (lf 12550824083) (lf 9002984002601856041108) (lf 2056439)) (node (lf 120407060603027) (lf 9224227824150620029082) (lf 123709890978005) (lf 139104127525053)) (node (lf 125906229502117) (lf 15369543813) (lf 15436906723) (lf 3326235))) (node (node (node (lf 10000343173) (lf 3309933) (lf 10000343173) (lf 10000343173)) (lf 4228259887) (lf 53331750412305) (lf 16980484269)) (node (node (lf 3422740499) (lf 125356540198966) (lf 3422740499) (lf 3422740499)) (lf 9002857885867424759956) (lf 9076798001593970114710) (lf 16980549845)) (node (lf 8117288054694580748428) (lf 68723570810909) (lf 8265136760400524181660) (lf 9445881521099734106334)) (node (lf 10847144912193109417990) (lf 127008023109831) (lf 9003074085041039229124) (lf 3260711))) (node (node (node (lf 10134560903) (lf 85771570872336) (lf 10134560903) (lf 10134560903)) (lf 16040452239) (lf 1843409) (lf 16040714415)) (node (node (lf 46732801187861) (lf 139652339056726) (lf 46732801187861) (lf 46732801187861)) (lf 105015777091735) (lf 6376087635) (lf 136905775325369)) (node (lf 999887088542466190) (lf 8523341879) (lf 15101321435) (lf 1157564759124410592)) (node (lf 216195324652584968) (lf 972891882010476680) (lf 495453140528185382) (lf 3309885))) (node (node (node (lf 11342520453) (lf 1884262) (lf 11342520453) (lf 11342520453)) (lf 11879686289) (lf 981902380739747986) (lf 1071986469257216176)) (node (lf 1252030384766599174) (lf 136351858458792) (lf 68725718605909) (lf 16980599003)) (node (lf 55528357437477) (lf 4094042145) (lf 53332689952801) (lf 3326217)) (node (lf 8560118009301034123428) (lf 6241755205) (lf 13282196222757368004648) (lf 3162443)))) (node (node (node (node (lf 1204357) (lf 3342687) (lf 1204357) (lf 1204357)) (lf 11879686309) (lf 7449862223) (lf 16712016041)) (node (node (lf 26940249612297) (lf 126455112319016) (lf 26940249612297) (lf 26940249612297)) (lf 29140480991253) (lf 52232641372183) (lf 2056419)) (node (lf 33537051025429) (lf 8389107771) (lf 121510733455517) (lf 9445872513899808129212)) (node (lf 1026919682631049348) (lf 1026937276964839556) (lf 59930162520101) (lf 3277089))) (node (node (node (lf 11074117765) (lf 3260783) (lf 11074117765) (lf 11074117765)) (lf 7449468967) (lf 15101206735) (lf 1135037413527748780)) (node (node (lf 12013707411) (lf 139650191573046) (lf 12013707411) (lf 12013707411)) (lf 1499191) (lf 15101272279) (lf 16443416757)) (node (lf 8117414157133615890572) (lf 139100906021045) (lf 53332690034775) (lf 9445881518900173848766)) (node (lf 100616656707719) (lf 14027382981) (lf 9003074083391570215076) (lf 3195179))) (node (node (node (lf 11208417415) (lf 125353990062096) (lf 11208417415) (lf 11208417415)) (lf 26941189333009) (lf 1728595) (lf 1144045712428351662)) (node (node (lf 99516339626131) (lf 138553498501216) (lf 99516339626131) (lf 99516339626131)) (lf 9076653869361651925158) (lf 14832853203) (lf 9445854497302812229816)) (node (lf 1318945) (lf 11732696719070832541742) (lf 140202833862863) (lf 3219847)) (node (lf 468400752277356552) (lf 1044953874766004360) (lf 131407143297191) (lf 3178821))) (node (node (node (lf 86321394720901) (lf 92369446043676) (lf 86321394720901) (lf 86321394720901)) (lf 3691421747) (lf 50583239802900) (lf 1007715)) (node (lf 118209782145171) (lf 4228341811) (lf 68725987057749) (lf 16846119099)) (node (lf 55528894341157) (lf 34088887386144) (lf 53332488618016) (lf 3227925)) (node (lf 8560118009301034107016) (lf 6241755149) (lf 136904835916005) (lf 3293515)))) (node (node (node (node (lf 1409359877) (lf 3309923) (lf 1409359877) (lf 1409359877)) (lf 11611185293) (lf 16040730831) (lf 68726792429645)) (node (node (lf 7674566190327676371080) (lf 125356405981236) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 29140413874196) (lf 51682885550102) (lf 1859763)) (node (lf 51131384602653) (lf 4094074925) (lf 123709890928797) (lf 69827243663455)) (node (lf 56628003282983) (lf 1468220762757849094) (lf 59930162274341) (lf 3195173))) (node (node (node (lf 7231862348606289805445) (lf 3252619) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 4058562945784431820814) (lf 123709085573265) (lf 1648386740300070990)) (node (node (lf 14161240211) (lf 126458065109076) (lf 14161240211) (lf 14161240211)) (lf 34638307581975) (lf 136904298930389) (lf 16712130743)) (node (lf 14966595739) (lf 139100905971869) (lf 69825498701903) (lf 141304359002337)) (node (lf 127005875364007) (lf 14027382921) (lf 61029942616135) (lf 3326251))) (node (node (node (lf 1122313) (lf 1277980) (lf 1122313) (lf 1122313)) (lf 3288702993) (lf 6107619411) (lf 17248936145)) (node (node (lf 117108525670533) (lf 139653278580836) (lf 117108525670533) (lf 117108525670533)) (lf 9076653868811560468630) (lf 16846151899) (lf 2056315)) (node (lf 6509830161) (lf 12819292335) (lf 14967070935) (lf 3293443)) (node (lf 128104447402149) (lf 181425459019852) (lf 9076843046387410583718) (lf 3293509))) (node (node (node (lf 95118293049477) (lf 117658213859356) (lf 95118293049477) (lf 95118293049477)) (lf 3691405331) (lf 119311307530389) (lf 811059)) (node (lf 118209782145159) (lf 12819341499) (lf 68725987057693) (lf 68726792364093)) (node (lf 10773348927599370608644) (lf 55531042086981) (lf 9445746397716005191840) (lf 3211543)) (node (lf 163831125229612) (lf 14832738501) (lf 1908967) (lf 3260753)))) (node (node (node (node (lf 2483200005) (lf 3342697) (lf 2483200005) (lf 2483200005)) (lf 15906218125) (lf 16040845519) (lf 16980484325)) (node (node (lf 1204243) (lf 139650057355316) (lf 1204243) (lf 1204243)) (lf 101716973625493) (lf 8191327264458147414166) (lf 16712114405)) (node (lf 103914386186381) (lf 8389107757) (lf 139103053717709) (lf 69827176546366)) (node (lf 56628540203047) (lf 13893165191) (lf 486444291670442020) (lf 3326245))) (node (node (node (lf 4764803079) (lf 3277179) (lf 4764803079) (lf 4764803079)) (lf 12819226791) (lf 14027432081) (lf 16040911055)) (node (node (lf 46731190509587) (lf 123159664394326) (lf 46731190509587) (lf 46731190509587)) (lf 34088551759894) (lf 1794139) (lf 16577781975)) (node (lf 14966546583) (lf 1564735) (lf 12913288357932669026382) (lf 17249050873)) (node (lf 1035927981531652230) (lf 15638143173) (lf 61029808136231) (lf 3277107))) (node (node (node (lf 92918464454791) (lf 1736788) (lf 92918464454791) (lf 92918464454791)) (lf 11879702697) (lf 14295916691) (lf 17248919729)) (node (node (lf 954848892909928580) (lf 138555109113976) (lf 954848892909928580) (lf 954848892909928580)) (lf 136901614280873) (lf 1810525) (lf 8523833435)) (node (lf 15100813457) (lf 1144019321196298414) (lf 17114587351) (lf 3178761)) (node (lf 101716168319113) (lf 1679437) (lf 66527500755045) (lf 3227975))) (node (node (node (lf 1216014783430647814) (lf 136349911810076) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 12550840499) (lf 134704470204565) (lf 2056437)) (node (lf 1270064576834265106) (lf 12819325083) (lf 68725718491165) (lf 563017030879117372)) (node (lf 99517145063557) (lf 14295867589) (lf 1859683) (lf 3326231)) (node (lf 1417261) (lf 15906480269) (lf 15638257833) (lf 3277149))))) (node (node (node (node (node (lf 155655) (lf 3277151) (lf 155655) (lf 155655)) (lf 3020201997) (lf 7449747535) (lf 136904835899561)) (node (node (lf 13892706439) (lf 117659019165736) (lf 13892706439) (lf 13892706439)) (lf 837769598330101906) (lf 9003002017000365523092) (lf 2023651)) (node (lf 1286173) (lf 1548349) (lf 139103322218715) (lf 9445872513900345131228)) (node (lf 125906229436549) (lf 125908377247941) (lf 1876069) (lf 3178785))) (node (node (node (lf 11074084997) (lf 3342701) (lf 11074084997) (lf 11074084997)) (lf 7449485359) (lf 53331750395921) (lf 15906480301)) (node (node (lf 3025491222364862709779) (lf 126456051843126) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 9002839869819446395028) (lf 123709622509781) (lf 16980549813)) (node (lf 8117414157133615939732) (lf 68723570745373) (lf 9298167940976811278492) (lf 9445881521099734106302)) (node (lf 100617059377319) (lf 118211393151111) (lf 9003074085041039229092) (lf 3309863))) (node (node (node (lf 11208302727) (lf 100065222246416) (lf 11208302727) (lf 11208302727)) (lf 8781505959783715618958) (lf 15101206673) (lf 140203773452495)) (node (node (lf 46732801122309) (lf 125359358771296) (lf 46732801122309) (lf 46732801122309)) (lf 101717107859607) (lf 8255168603) (lf 136905641107641)) (node (lf 999903581619568790) (lf 8523341871) (lf 123710025162959) (lf 3162371)) (node (lf 468400752277372964) (lf 1044949476048404616) (lf 495452590436827174) (lf 3211583))) (node (node (node (lf 11342585993) (lf 2031736) (lf 11342585993) (lf 11342585993)) (lf 11879653521) (lf 1744981) (lf 1153052362329948336)) (node (lf 1252047976952643590) (lf 4228358203) (lf 51133398294557) (lf 16980598971)) (node (lf 29139809902597) (lf 34088887386144) (lf 53332622934096) (lf 3326221)) (node (lf 8560081976655523119240) (lf 7315497029) (lf 1621353597059760168) (lf 3195211)))) (node (node (node (node (lf 1204359) (lf 3162467) (lf 1204359) (lf 1204359)) (lf 12685025453) (lf 6375989263) (lf 1908905)) (node (node (lf 2951695233922430500872) (lf 139649252048936) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 33538661720085) (lf 51682885648454) (lf 2056403)) (node (lf 51131384569883) (lf 33539064504349) (lf 139103053766813) (lf 9335178535360133824700)) (node (lf 1368103) (lf 1630279) (lf 55531981545509) (lf 3293473))) (node (node (node (lf 11074183301) (lf 3285391) (lf 11074183301) (lf 11074183301)) (lf 4228243471) (lf 1712335) (lf 1957999)) (node (node (lf 14161191059) (lf 117661971955796) (lf 14161191059) (lf 14161191059)) (lf 34638307680295) (lf 136904298930391) (lf 17114800375)) (node (lf 10805797015) (lf 139100906021021) (lf 69825498701915) (lf 9408965512754617893054)) (node (lf 127005875314855) (lf 14564253893) (lf 9003074085041038983332) (lf 3244331))) (node (node (node (lf 13355901063) (lf 126453501706256) (lf 13355901063) (lf 13355901063)) (lf 3288719377) (lf 5839167571) (lf 17248936173)) (node (node (lf 117108525670547) (lf 139653010145376) (lf 117108525670547) (lf 117108525670547)) (lf 9076653869361651925142) (lf 16846135515) (lf 9187586568371679461560)) (node (lf 2214830097) (lf 12819325111) (lf 15101321423) (lf 3227907)) (node (lf 97318121824421) (lf 647245) (lf 9076870068535266394310) (lf 3195205))) (node (node (node (lf 95117487743109) (lf 98966515908636) (lf 95117487743109) (lf 95117487743109)) (lf 3959857203) (lf 46734747664404) (lf 1007699)) (node (lf 12282159239) (lf 4228341787) (lf 53332555767837) (lf 2072701)) (node (lf 55528894275589) (lf 4161142816) (lf 123710025212065) (lf 3277077)) (node (lf 385069) (lf 14027432133) (lf 15638257893) (lf 3342667)))) (node (node (node (node (lf 2483101701) (lf 3342691) (lf 2483101701) (lf 2483101701)) (lf 15906218149) (lf 14966972615) (lf 68726792429613)) (node (node (lf 7674638256168252850316) (lf 126455917625396) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 32988905898004) (lf 122610110881991) (lf 1728691)) (node (lf 51131384569877) (lf 4094074909) (lf 139103322218701) (lf 69827243532351)) (node (lf 30239321546759) (lf 1468229558850871302) (lf 486445941139456068) (lf 3227941))) (node (node (node (lf 1105927) (lf 3187075) (lf 1105927) (lf 1105927)) (lf 11879702695) (lf 14027448465) (lf 1648378493358686254)) (node (node (lf 7748434236364146507923) (lf 136353669906516) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 34088551858214) (lf 16711885013) (lf 17114783975)) (node (lf 12819112087) (lf 139100905906333) (lf 69825364451415) (lf 17249067257)) (node (lf 127005875298439) (lf 14564253833) (lf 57731273252903) (lf 3211569))) (node (node (node (lf 22541129293831) (lf 1376296) (lf 22541129293831) (lf 22541129293831)) (lf 3288670225) (lf 5839151123) (lf 17248936113)) (node (node (lf 117110136348821) (lf 136354877866086) (lf 117110136348821) (lf 117110136348821)) (lf 101717107974313) (lf 14967070875) (lf 8523849851)) (node (lf 1297089471455658000) (lf 140200551833775) (lf 17114587355) (lf 3318163)) (node (lf 101716705222823) (lf 1695949) (lf 9076870068535266164902) (lf 3342661))) (node (node (node (lf 112711552966797) (lf 123155772080156) (lf 112711552966797) (lf 112711552966797)) (lf 3959840787) (lf 121510599237781) (lf 679987)) (node (lf 963870385950048390) (lf 12685107355) (lf 68725718556749) (lf 68727664902236)) (node (lf 99517413531813) (lf 55531042021381) (lf 9445746397716005126304) (lf 3227927)) (node (lf 1433773) (lf 15906480325) (lf 15638257833) (lf 3293521)))) (node (node (node (node (lf 4630683653) (lf 3178861) (lf 4630683653) (lf 4630683653)) (lf 8707709976289488437388) (lf 16040714383) (lf 15906676941)) (node (node (lf 1543675923) (lf 116560447045686) (lf 1543675923) (lf 1543675923)) (lf 103915996881045) (lf 9076798002144061571222) (lf 16712114389)) (node (lf 103914654638229) (lf 8389107741) (lf 121510330736797) (lf 69827176415294)) (node (lf 56628540137479) (lf 15503909063) (lf 486445941139210276) (lf 3162407))) (node (node (node (lf 2617434119) (lf 3309947) (lf 2617434119) (lf 2617434119)) (lf 11745419407) (lf 15101206733) (lf 16040911023)) (node (node (lf 46732801122323) (lf 125358687682646) (lf 46732801122323) (lf 46732801122323)) (lf 105015777091763) (lf 6376104027) (lf 16577781943)) (node (lf 12819030159) (lf 4228341815) (lf 12913288357382577635406) (lf 141304224751841)) (node (lf 1384489) (lf 14564237449) (lf 495453140528414790) (lf 3309875))) (node (node (node (lf 9731907719) (lf 1753174) (lf 9731907719) (lf 9731907719)) (lf 11879702673) (lf 14698602707) (lf 17248690353)) (node (node (lf 1237015) (lf 139654620758136) (lf 1237015) (lf 1237015)) (lf 101717040857256) (lf 53332555817045) (lf 8523833403)) (node (lf 123705863938193) (lf 4228358193) (lf 17114587343) (lf 3211529)) (node (lf 128105521160357) (lf 5436448837) (lf 57731273498665) (lf 3260743))) (node (node (node (lf 9731956871) (lf 138548935098396) (lf 9731956871) (lf 9731956871)) (lf 12148170899) (lf 9003002018649834406084) (lf 2007267)) (node (lf 10537361555) (lf 16845889723) (lf 105180088500219139439820828) (lf 68726725247036)) (node (lf 125906229469349) (lf 15369609413) (lf 6913040483) (lf 3162395)) (node (lf 3288703013) (lf 8707854109071898083468) (lf 16712016101) (lf 3293533))))) (node (node (node (node (node (lf 141838207991812) (lf 3293535) (lf 141838207991812) (lf 141838207991812)) (lf 7315234853) (lf 6375989319) (lf 15638241449)) (node (node (lf 13892968591) (lf 123156577386536) (lf 13892968591) (lf 13892968591)) (lf 1482805) (lf 9003002018649834291348) (lf 2023635)) (node (lf 18143888236565) (lf 4094124085) (lf 123709890977949) (lf 9445872513900345131196)) (node (lf 810742502202318980) (lf 117111747289221) (lf 57731139264549) (lf 3211553))) (node (node (node (lf 13221568645) (lf 3211631) (lf 13221568645) (lf 13221568645)) (lf 4228243495) (lf 1513262256791076940) (lf 139104127590605)) (node (node (lf 10134659219) (lf 136351656640566) (lf 10134659219) (lf 10134659219)) (lf 9002857884217955877012) (lf 14564384981) (lf 16443547861)) (node (lf 8117414157133615939724) (lf 95509714816837451367415836) (lf 9298154428528259072156) (lf 9445881521099733975230)) (node (lf 96218610196615) (lf 127008023044231) (lf 8707908163813707907236) (lf 3326247))) (node (node (node (lf 13355786375) (lf 117657408552976) (lf 13355786375) (lf 13355786375)) (lf 1450033) (lf 1712273) (lf 140203773452463)) (node (node (lf 10182836931262867980292) (lf 126458870415456) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 105015642742935) (lf 4501428942933745877018) (lf 9445854497302812360920)) (node (lf 999903581619568782) (lf 69823216705591) (lf 140202833862871) (lf 3187075)) (node (lf 468396903785332744) (lf 1044953874094915720) (lf 128108608413863) (lf 3277119))) (node (node (node (lf 756683911430455428) (lf 2064508) (lf 756683911430455428) (lf 756683911430455428)) (lf 797232803100295312) (lf 51132995510293) (lf 1153052362061512880)) (node (lf 12282159251) (lf 4094124083) (lf 68725718605853) (lf 17114816731)) (node (lf 55528894308389) (lf 4161241136) (lf 53332622934048) (lf 3244303)) (node (lf 8560118005452542083208) (lf 5167947789) (lf 1621361843598311464) (lf 3244363)))) (node (node (node (node (lf 9798992004) (lf 3195235) (lf 9798992004) (lf 9798992004)) (lf 15906250925) (lf 14027448519) (lf 16712016041)) (node (node (lf 97316511015049) (lf 100067638165556) (lf 97316511015049) (lf 97316511015049)) (lf 32988906012708) (lf 51682885648406) (lf 2056371)) (node (lf 33537319477269) (lf 68723570860085) (lf 123709890928845) (lf 9445872510601273245884)) (node (lf 30239724216359) (lf 56630687948871) (lf 59930430971973) (lf 3326241))) (node (node (node (lf 13221666949) (lf 3309935) (lf 13221666949) (lf 13221666949)) (lf 7449600047) (lf 14027448465) (lf 69826438291535)) (node (node (lf 10403111059) (lf 123159530176596) (lf 10403111059) (lf 10403111059)) (lf 34638307680279) (lf 16711885015) (lf 16712130791)) (node (lf 10805797007) (lf 103915996946589) (lf 53332690001999) (lf 141304359002361)) (node (lf 127004935774343) (lf 13356277897) (lf 1892455) (lf 3260715))) (node (node (node (lf 13356032135) (lf 138548129792016) (lf 13356032135) (lf 13356032135)) (lf 3288703017) (lf 6107603027) (lf 16040960209)) (node (node (lf 117110136283283) (lf 126459138850916) (lf 117110136283283) (lf 117110136283283)) (lf 9076626847213796245654) (lf 14832853147) (lf 9445854497302006923448)) (node (lf 53328528777233) (lf 140200551866551) (lf 17114603743) (lf 3252619)) (node (lf 101716168335525) (lf 745549) (lf 9076870068535266394278) (lf 3227973))) (node (node (node (lf 95118293082253) (lf 100066027552796) (lf 95118293082253) (lf 95118293082253)) (lf 3557187603) (lf 50583239688212) (lf 1007667)) (node (lf 14429642887) (lf 8254906427) (lf 68725987057741) (lf 68727732019293)) (node (lf 10773132750418941878276) (lf 4026925088) (lf 9445746397716005191888) (lf 3293461)) (node (lf 483373) (lf 14832771277) (lf 128108608659625) (lf 3178833)))) (node (node (node (node (lf 4630585349) (lf 3178857) (lf 4630585349) (lf 4630585349)) (lf 12684992653) (lf 16040714439) (lf 1639370194458083372)) (node (node (lf 7674638256168252850312) (lf 136351522422836) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 103916265447589) (lf 135804653068487) (lf 9224480056518695862450)) (node (lf 3394471143134332141580) (lf 8389107765) (lf 123709890863261) (lf 69826438225983)) (node (lf 56628540153895) (lf 14430101703) (lf 486445941139456036) (lf 3260709))) (node (node (node (lf 1543577607) (lf 3195259) (lf 1543577607) (lf 1543577607)) (lf 12819243183) (lf 15101206733) (lf 1648386740299874350)) (node (node (lf 1220629) (lf 138552693194836) (lf 1220629) (lf 1220629)) (lf 34088551858198) (lf 16711950553) (lf 17114783959)) (node (lf 14966595735) (lf 851282596235411612) (lf 69825364418639) (lf 141304358969569)) (node (lf 819750800968704134) (lf 14564335813) (lf 61029808365639) (lf 3326257))) (node (node (node (lf 1188959098322862084) (lf 1474612) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 11215841098488869093392) (lf 14430150867) (lf 17248919785)) (node (node (lf 117110136283269) (lf 138553901154406) (lf 117110136283269) (lf 117110136283269)) (lf 136901614297269) (lf 14698569883) (lf 8389615707)) (node (lf 10805813393) (lf 17114325175) (lf 140202699579599) (lf 3326211)) (node (lf 101716168335497) (lf 1794255) (lf 9076870067985174806694) (lf 3162439))) (node (node (node (lf 918828891648401540) (lf 125354795368476) (lf 918828891648401540) (lf 918828891648401540)) (lf 11289668611578937106450) (lf 119311307415701) (lf 67076786634802)) (node (lf 1270064574820999186) (lf 16845873339) (lf 51132995575837) (lf 68727664902204)) (node (lf 95119098552453) (lf 1459212463857246212) (lf 9445746397715736690848) (lf 3277079)) (node (lf 1532079) (lf 15906611405) (lf 16712016103) (lf 3178845)))) (node (node (node (node (lf 4630814725) (lf 3195245) (lf 4630814725) (lf 4630814725)) (lf 1433647) (lf 8781650092566125265038) (lf 15906676909)) (node (node (lf 3422724115) (lf 117659958689846) (lf 3422724115) (lf 3422724115)) (lf 6936804533563976614036) (lf 9076770979996205891734) (lf 16712114357)) (node (lf 103914386137229) (lf 33538661785629) (lf 139103053717661) (lf 69826371108926)) (node (lf 10846928735012546469894) (lf 14430036103) (lf 130307497681061) (lf 3211559))) (node (node (node (lf 4764917767) (lf 3342715) (lf 4764917767) (lf 4764917767)) (lf 16040452263) (lf 123709085556881) (lf 17114718415)) (node (node (lf 29139004465157) (lf 126458199326806) (lf 29139004465157) (lf 29139004465157)) (lf 101717107957927) (lf 6241869907) (lf 16577650871)) (node (lf 14966841495) (lf 8523341883) (lf 123710025195735) (lf 17249050849)) (node (lf 26940786663461) (lf 14564335753) (lf 495453140528414758) (lf 3195197))) (node (node (node (lf 11342520455) (lf 1835104) (lf 11342520455) (lf 11342520455)) (lf 97318390276241) (lf 14430134419) (lf 1153052362330144976)) (node (node (lf 47832446984211) (lf 139654889193596) (lf 47832446984211) (lf 47832446984211)) (lf 136351858475188) (lf 68725987057755) (lf 13946306041455445753914)) (node (lf 1351717) (lf 4228358177) (lf 1843297) (lf 3227913)) (node (lf 101716705222793) (lf 6241787981) (lf 66527500754985) (lf 3293511))) (node (node (node (lf 11745239183) (lf 139648446742556) (lf 11745239183) (lf 11745239183)) (lf 12550856883) (lf 8117540287063797563540) (lf 2007251)) (node (lf 12550643867) (lf 12550824091) (lf 105181121531399715726917660) (lf 139105067180221)) (node (lf 125905424130181) (lf 15369674949) (lf 194620404039779) (lf 3195163)) (node (lf 4094042157) (lf 1695823) (lf 1908965) (lf 3342685))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x23861c7852f0919 0xb26164868905a1 0xa7e14f86810551 0xaa60688181065e) (w 0xa7a168c2790599 0x1c72471c0d102f6 0x113424748e58daa 0x23a6336846891cf)) (q (w 0x19b438e48eb8dea 0x23be2fd83c491db 0x1c2e387867b0e15 0x1c3e35b85570931) (w 0x23c62e086730571 0xd54392823f05a5 0x1c2c196833503f2 0x169c33e85ac91e7))) (q (q (w 0xd240c782b48b4f 0x1e443d6817103e6 0x1d143a687470e9e 0x1a4c2e745ad800e) (w 0x1a3439148f58d12 0x19bc15b48f78d0e 0xf6247dc71d11f3 0x23fe2a688fd8a86)) (q (w 0x3a480c675091d 0x12040178903819a 0x19fc23f490588fa 0x1a34240447f890e) (w 0x241e13582b6890f 0x242635186e10e09 0x1272485c44d08d5 0x76c151490d8d6e)))) (q (q (q (w 0x32c090490f854e 0x1a1c250491181fa 0x15141cb849b8936 0x24561c084829227) (w 0x20b43d1491781ae 0x226430d88928f47 0x246e2be85bc9233 0x247643284b510b5)) (q (w 0x219448fc4b710bd 0x248e226848c9243 0x1b3a492c6410489 0x1f92368c6d10cf2) (w 0x1b8438449279072 0x24ae34e86c69253 0x1ccc37083310e11 0x24be1ac81f8925b))) (q (q (w 0xb32498c60f0da1 0x2182499c6b906ae 0xe742e949358c0e 0x24e61ce849e926f) (w 0x1c6249dc5490939 0xdec23e493d8cda 0x25063708706927f 0x12824a1c2791265)) (q (w 0x128635b855b073e 0x1c724a2c39f0935 0xb6c49849478686 0x24a639989289293) (w 0x1dfa4a5c5db1189 0x1dcc071477f9072 0x253e30486d0929b 0xa8a4a8c17503f1))))) (q (q (q (q (w 0x1dcc07249538d12 0x8b411482b492ab 0x8b61bd847e8453 0xa4a4abc4430af1) (w 0x186c385495984d6 0x1d563aa877892b7 0x1de634c86a31169 0xf4c3d888090fd5)) (q (w 0x19040fc495d83e6 0x25860d582ce92bf 0x3a4b1c27d0545 0x183c3664965819e) (w 0x25a61cf800e92cf 0xb324b5c175053d 0x1d643d9496d8676 0x115c24047b383e6))) (q (q (w 0x25c6339859892df 0x25ce19986a50e11 0x1dd24bac33b06d9 0x1a8c24047759066) (w 0x14741ec49778a3e 0xf224bdc50b12f3 0x1dea4bec3c707da 0x1884385477b8eb2)) (q (w 0x127a4c0c52112ff 0x33423f4983873e 0xa8a4c2c37b0a3a 0x69416449878666) (w 0xd3e1a781f89313 0x262e356872f0d91 0x1b224c6c4eb10cd 0x1844385498f85b6)))) (q (q (q (w 0x264e226846c9323 0x197a4cac6db0e39 0x1a5416749978c36 0x14542b749998d0e) (w 0x267633a846c9337 0x25ca3d8c7b103e5 0x105c325499f8a32 0x268e1fa865e9343)) (q (w 0x269626483f307b1 0x269e2bb8579082a 0x23ce47986810e09 0x26a6230810309b1) (w 0x19a24d5c26103d5 0x1c9a4d6c62304c2 0x23b424749af8cf6 0x26ce35f82ce9363))) (q (q (w 0x261e13c86a5130d 0x26d627983230df1 0x2592482c97b1209 0x9ac14849b781ae) (w 0x26ee0b382949373 0xce41e58025054d 0xdec23f851b07de 0x116422d83d9001e)) (q (w 0x133434b49bd8d2a 0x3c1ec827d137f 0x120c240838106f6 0x11fa4dec9b7137a) (w 0x3c28e837b01a6 0x241422c845b07b2 0x270e28e822c9383 0x271e22c89c587b2)))))) (q (q (q (q (q (w 0x269624189a50901 0x21624e4c6d50df1 0xad24e5c85705ae 0xdfc2d449cd8686) (w 0x57c0b38861139f 0x274e375869693a3 0xf2a4eac0b70529 0x271a4ebc37b0872)) (q (w 0x7dc4de890501aa 0xa3a482c1b703ea 0x6f416e49bd8646 0x75c4eb49c78556) (w 0x271e25a89c710aa 0x26f24ecc73510d1 0x1cec433869d13a2 0x27463968868937b))) (q (q (w 0x26f44edc66f0df1 0xc5439d886709e6 0x271c42c82d910aa 0x12d436386cd10ae) (w 0xb5c48249bd8d3a 0x1a7425a86cd05b6 0x271e33a8290920b 0x1b4c37189b510cd)) (q (w 0x277e19d82b493bb 0xc8c4e488690e5a 0x120426d850910ce 0x9a442b84b5134a) (w 0x269622c869d0d2e 0x11f426489cd13a1 0x3c142838105f2 0xafc42c89a50156)))) (q (q (q (w 0x11644ee869704d2 0x241442b89bd07b2 0x12d436689c110a6 0x13c0c686af0732) (w 0x1a742e485cb0b8e 0xf4c4938826850b 0x71217cc635057f 0x19bc4a345c982be)) (q (w 0x1c8a482c531139a 0x20cc3a649a58dc2 0x270600387ad137b 0x2746195833103f1) (w 0xf4c00389bd0fcd 0x277600f81c6937b 0x1c3a4874b1299 0x25364a882a48e97))) (q (q (w 0x1f9a4f0c26b051d 0x19ac2cb49e39066 0x279e13c82a493cb 0x13624f4c5310919) (w 0x168a4f5c1010a1a 0x19cc15a49ed8c4e 0x27c613582b493df 0x27ce196833503f1)) (q (w 0xd6a4fac1670b31 0xd6e0a4814305f6 0x2d23abc7590ead 0x196c0f5475984fa) (w 0x11a433885948cb7 0xd3410881f893ef 0x9e416882a50546 0x27ee13f869693f3))))) (q (q (q (q (w 0x27f623483710b45 0x7124b1c0cb12c5 0x9fc0fc49ff82ce 0x1cd44f488689403) (w 0xe341ce885d089a 0x2172501c28510b6 0x1b5437a4a05873a 0x28261a189f0940f)) (q (w 0x282e27680c308d5 0x1b5437a86110cbd 0x283e1c689e8941b 0x2814142885b089a) (w 0x156c3914a0590d2 0xad442c4a118cf6 0x1254395833b0582 0x217450886c70d92))) (q (q (w 0x284e0c68675089a 0x75450ac3b10ccd 0x1abc36486c70b96 0x1be250bca030b8e) (w 0xb7416087250da6 0x285250cc287062e 0x286e02781b7046a 0x286c1558a191395)) (q (w 0x216c50284eb142e 0x1b2436385cb050a 0x285e50185c70d5e 0xe342468a1110b9) (w 0x14a4142885b1426 0x1abc50b867b0e46 0x171c2e58a03140a 0x14a4491885c9423)))) (q (q (q (w 0x1b843638723092a 0x219a24ac38d0d32 0x280c50284951422 0x171c357828510b6) (w 0xc5c14842858b96 0x280e11a8666892b 0x1984207862507b1 0x189432f4a058cce)) (q (w 0xf6436381f90762 0x105433d86e70dd2 0x2846160872b0e4a 0x83e333820f0cbd) (w 0x284e34e84a90d8d 0x1a7450bc4b50d8d 0x197c107862a9433 0x8d40ea81b69437))) (q (q (w 0x287637481f883ab 0x15aa50fc5530939 0x1a7c4c74a218842 0x288e18b86f8931f) (w 0x1d340034a258daa 0x1a6c2d1474d8e9e 0xa4c33a846a8e9f 0x28a607f8144944f)) (q (w 0x274a515c0dd0575 0x1ecc4184a2d88ba 0x28c61f286f4945f 0x6cc500ca010599) (w 0x28d605b846e9467 0x7e251bc2790541 0x27040f94a398352 0x28ee0c18a369383))))))) (q (q (q (q (q (q (w 0x16a24f3c2d713cd 0xa4251ec15f06e2 0x1eb40f94a3f8cde 0x290633786f48f5b) (w 0xf4a521c66b0b29 0xca40fc47e78fce 0xbdc4a64a45865e 0x19b437c494d8d1e)) (q (w 0x237a524c469148f 0x1362525c7350e76 0x293637385550202 0xa8a527c02d0545) (w 0x1bc10e4a518422 0x295616b8a3694a7 0xb4252bc0ff0605 0x18a42d24a5985ae))) (q (q (w 0x2976337871c94b7 0x1d140034a5f939a 0x13b423547458e8e 0x2986276890a8e8f) (w 0x124a531c4ed0acd 0x15543964a6581ba 0x159a534c6e714cf 0xc7437c4a6b8a52)) (q (w 0x29be1b8846894db 0x1c92538c10107b1 0xcec15d4a738dc2 0x29de226849094eb) (w 0x8bc31a833f145d 0x1b1a53cc7190e3a 0x9ac15c4a15942a 0x2dc26d848094f7)))) (q (q (q (w 0x29fe25a86cc94fb 0x159a540c3890b51 0xc5c37b4a838a62 0x2a1e07e8124950b) (w 0xa42544c06f0129 0x20d43be4a8b93b6 0x2a3633a89e88efb 0x2524dac6d51369)) (q (w 0xe2423f4a8f84c6 0x2a4e4dd88769523 0x2a5622d82810d2d 0x2a5e06680fd0169) (w 0x1cb254cc45b0502 0x30c5304a9b86a2 0x2a7639d866694c3 0xa4254fc73b0d8d))) (q (q (w 0x1be2550c3230186 0x115c24e4aa389d6 0xc0417f8696954b 0xf4c493880085ff) (w 0x2a6a29ec53d0603 0x9541b749278dd2 0x2a9e336848c9537 0x251a554c2110671)) (q (w 0x2ab62988aab8daa 0x8ec392867b1429 0x285602781d5036e 0x2abe26d814b0ae9) (w 0x2ac63738a051439 0x6a4558854f0e45 0x1abc2e381d5142a 0xa1442f804f0b96))))) (q (q (q (q (w 0x28540d98a10942b 0x172e2e585c70d5e 0x1b042e589210d9d 0x171e14285c70d5e) (w 0x172e34f82d70d91 0x21a2367c4b70d8d 0x106453845c78b8e 0x284647f8149028a)) (q (w 0x233250ac5490ae1 0x29c62e382850e82 0x29c2558c37108fd 0x1a5a2e3c5c70e6a) (w 0x13e437c4a7188be 0x2ad633985969567 0x1a7453f4ab78526 0x2ae627c890a94ff))) (q (q (w 0xfc633383f10cc1 0x2aee34e84a90d99 0x11aa55ec07f012d 0x12cc3654abf89f2) (w 0x1d0436446cb8d3a 0x2b0e35785f11583 0x2952562c06f0255 0x1262527c279149e)) (q (w 0x1c9a563c45d0a7e 0x20e43e64ac98a9e 0x2ace36a8ab28f9b 0x2b2e026804f059d) (w 0x2b36317863112b9 0x173a567c6710b81 0x17dc3664ad18b02 0xb3411d81b895a7)))) (q (q (q (w 0x15da56ac6951332 0x145c2bc4ad78862 0xa8c1798aa895b3 0x1fc1224aa9854a) (w 0x2b6e0d982ca848b 0x2a92567cacf0921 0xdc42cc4aa5894a 0x8c012829e95bb)) (q (w 0x2b8631685cc95bf 0x1c1a571c0ff0249 0x11c2e94ae58c36 0x2ba6345872495cf) (w 0x2bae33e86930541 0x2bb633e86930549 0x2bbe2ff84430ccd 0x126a3abc757000d))) (q (q (w 0x6d41674af18a8e 0x2bd603f814895e7 0xd3a57bc07d012d 0x7dc19c434f86aa) (w 0x2bee27c86fc95f3 0x2bf635481850549 0xb3a57fc23f0595 0x2c0613c82d10476)) (q (w 0x2c0e34186e503f2 0x2b6a582c57d0b7d 0x1af41684b078d7a 0x294652882a49613) (w 0xb22585c5471219 0x522586c18d0676 0x2c3e1a982c9047a 0x27e2588c57d0b81)))))) (q (q (q (q (q (w 0x20420f49f99602 0x110c2f983c89627 0x1140248090962b 0x2c660568696962f) (w 0x2c6e006800901b5 0x120258ec04b0595 0xdf42d14b1f8a22 0xe345704b218c3a)) (q (w 0x2c8e0618abe95c3 0x1c6a592c5810b99 0x12dc4a74b278daa 0x2cae1d08b149653) (w 0x2cb6454831d10dd 0x1cac39386411439 0x235c18e8878965f 0xadc19d87269663))) (q (q (w 0x1f3a599c66f0da6 0x278e1bc83d313c6 0x18e4493892f165d 0x1a2c2d54b358d6a) (w 0xd443934b378e0a 0x1caa59cca1d03f2 0x622394c7290d06 0x244a395c02b0426)) (q (w 0x1a7c52a49138956 0x29663598a5894ab 0x279a509c6b11425 0x1acc2e549e78d3e) (w 0x2aee3588aba8b97 0x24b2594c7411651 0x3bc250492d8d4a 0x273e35389ce8943)))) (q (q (q (w 0x293a52dc6a114b5 0x1a9c5404a4f85ae 0x2cde3508b369503 0x2532519c6bd1465) (w 0x564508494d8cf6 0x2b563438ad49423 0x1a479c6e111e5 0x1d2400347538ea6)) (q (w 0x1e3a880068e93 0x7ca3a8c7a903e5 0x1ebc0f947a98f56 0x1eae3dc827683e7) (w 0x9da3d7c7bb04ed 0x1f8c1e942778f7a 0x1eee3f283d28f73 0xf4a3dec7e907a5))) (q (q (w 0x1fb41e947e38fd6 0x1f96408857e87a7 0x15fa3f4c8150afd 0x204c2bf47eb901e) (w 0x15fe406857e8fdb 0x1b7a406c83b0dbd 0x20dc36f480f907e 0x1b7e41e86de9023)) (q (w 0x1f5a3cec8350f39 0x20d43a847d7906a 0x1ee641a87b88ea3 0x1e4a2bfc8350afd) (w 0x20e43df47939072 0x204e41c881e8f7f 0x1ea23a4c8390e91 0x20e43dd47a99072))))) (q (q (q (q (w 0x1fae41c87ea8f77 0x1d7a408c8391021 0x20cc3b5475f9066 0x1e5641987948ed7) (w 0x1f3a3d0c8330f41 0x20cc3ed47cf9066 0x1eae41987aa8fb7 0x1e5a3f2c8330fc9)) (q (w 0x20b44154797905a 0x1f4641687d0902b 0x1fca3eec82d0fb9 0x20b400347f3905a) (w 0x7ce41681f2800f 0x1d823dec82d0f79 0x20243b747619012 0x1e36404878c8edf))) (q (q (w 0x1f7a3e9c8090fa5 0x20243fa47df9012 0x1ff640487fc8feb 0x1d4a403c809100d) (w 0x20243f147539012 0x1e6e3e4879a8fc7 0x1e9a3c1c7c90f05 0x1f243b147a78f92)) (q (w 0x1dc63e487708ec7 0x1e3a3b2c7c90ec9 0x1f243db478f8f92 0x1f2634f8a4e8f6f) (w 0x23ca404ca330591 0x59c55b481f8d72 0x1bf430885aa9057 0x20ce0b3859c905b)))) (q (q (q (w 0x20d60b38971051d 0x116c41bc381001d 0x1a8c288848108fe 0x9bc13689c09073) (w 0x17fc1bf83ca9077 0x940c4483d8886 0xf2a41fc2a514a2 0x23ce2ff84430706)) (q (w 0x6b44b8c6bd0ba5 0x1b9413083369467 0x186c38587050cd2 0x197a527c6010d42) (w 0xf6255bc61d087a 0x1c2259dc5410a96 0xce41514b3d8432 0x2cfe34786e914a2))) (q (q (w 0x2d060be827d0549 0xf225a1c31506dd 0x19825a2c4430c1a 0x2d262fa8b478c72) (w 0x9e45a5c17b0549 0x19ec59f4b4d8d4a 0x26640d5800e967f 0x2d3e218856e9333)) (q (w 0x6b42e74b518a96 0x136c2b34b538c72 0x3cc58b82ce96ab 0x18b438d4b578d7e) (w 0x2d6634586d30bae 0x26925adc6dd128d 0xa825aec6b70ab6 0x1cac0954b5f805a)))))))) (q (q (q (q (q (q (q (w 0x114422789bc96c3 0x2d9629484a296c7 0x27025b3c99d0521 0x1c9a5b4c1930332) (w 0x6340e24b6b8dc2 0x2dbe0cb85be96db 0x3da4cac52d1329 0x65c58240a18142)) (q (w 0x2dce13d8a5696e3 0x1b8c2a9845d13d5 0x117c07480b493d7 0x2dd606580fd04fa) (w 0x11b25bbc273056d 0x13742344b79816e 0x2df6296856696f7 0x156c5b54b7f89ba))) (q (q (w 0x2e0e35b8b6a9703 0x1c225c2c5890ced 0x7cc3e04b878dca 0x3a400747c1864e) (w 0x2df62708b7c9713 0x12025c5c20b0311 0x2e3e06a8b8d894e 0x12025c8c1970b81)) (q (w 0x1a9428f8b9381aa 0x2e5e1fb8708972b 0x24fa387c3970e1d 0x154c1ec4b998a36) (w 0x2e7633782b49737 0x2625cfc1950571 0x2bda5d0c06b00c2 0x136c2354af780ba)))) (q (q (q (w 0x1f403780909747 0x25160778944974b 0x19da4c1c0ef1305 0x1b6437c4ba784e2) (w 0x1cb25d5c3111753 0x1aac48b4bad8d6e 0x3a4077800e922f 0x1aac22b8b8e975f)) (q (w 0x88c112871a971f 0xa9c13c82e09763 0x207430c4bb3853e 0x2ede1008bb58f72) (w 0x88c1108b9d1761 0x2ee600e859c973b 0x1fbe21487b90fdd 0x2eee35d839d0931))) (q (q (w 0x1f525dec2010c31 0x2efe00e83770eae 0x2f0622b84a70939 0x2692122c3530489) (w 0xd5c5b54bc38e62 0x2f1e3988b82978b 0x2f2617587ab0f59 0x3a5e5c6730b81)) (q (w 0x2f3e0798bcd81d6 0x2f4611182210575 0x1bf25e9c2230569 0xdcc4fb4bd583fe) (w 0x1fd42144bd78c26 0x2ea61858ba897b3 0x17025edc5f30cc5 0x8845824bdd807e))))) (q (q (q (q (w 0x15f42cb4bdf844a 0x11bc1b98b6297c3 0x102c2de4be388d6 0xf45ee4be5880e) (w 0x2f9e2ad88de97bb 0x2ee25f4c6390ccd 0xf3c2144bb982d2 0xfa42ce4beb87a2)) (q (w 0x1a3c3844bed87c6 0x1ecc4124bef854e 0x1b7438e4bf1977a 0x16525fac33f17e7) (w 0x1a945f74bf787d2 0x2fe61ce85cc97df 0x2f725fdc6390be6 0x1cc45c04bfd8afa))) (q (q (w 0x101438c4b818d6e 0xda25ffc5330ad2 0x162c33b4c01867e 0x290c37b458b8dde) (w 0x300e018800e9487 0x2f52602c01b038d 0x18e43964bd58402 0x115c2538938980f)) (q (w 0x1b8439887089813 0x2eca606c6a51817 0xcec38e4b6196c2 0x304607882d2981f) (w 0x27de1ee83e113ed 0x1bf2609c6d30e59 0x14cc38e4c158b26 0x306636e871a982f)))) (q (q (q (w 0x306e24183f30a49 0x250260ec63f1349 0x307e35283310c46 0x308604084350129) (w 0x10d431d83a3083d 0x213a611c5590102 0x23aa421c8430a3e 0x185a427c3dd07c2)) (q (w 0x18d2612c7e31046 0x188c10e4c279062 0x2bdc0074c2980de 0xc6c4e04af79742) (w 0x30b63728a569857 0x30be2f986390b9d 0x1ec2600c30b1801 0xdb2618c249049e))) (q (q (w 0x6cc2e74c33868a 0xccc6064c358c7a 0x30e63988c1e986f 0x1be261dc34b06d1) (w 0x184c37e4c3d8dae 0x31063e3834a987f 0x18e425186910b99 0xda2621c5f3073a)) (q (w 0x1cb2622c30b067a 0x3cc24f4c478d16 0xf0a624c6bf073e 0x10c1ec843906f6) (w 0x1c3c24c849f0aa2 0x312e1cf84570d6e 0x1cc460f834f0e4d 0x2fd44ae4c4d8dc2)))))) (q (q (q (q (q (w 0x42e08584c6989f 0x1c32263c44f08d1 0x15f42cc4c518dca 0x3156417863498a7) (w 0x17745b884090b81 0xfc262bc1970afa 0x2eea62cc5f30c72 0x126a5ddc4a708ae)) (q (w 0xf6262dc0dd071a 0x1c1a62ec42d0872 0x90459c4c5f8dca 0x307e60f8b83134a) (w 0x1c1a630c63d0ba9 0x318e0fc89d10c46 0x18e4391868b0b9d 0x1732632c5f10e6a))) (q (q (w 0xa14633c7230d16 0x1cd42f88c650c72 0x31a61ac8b2e98cb 0x1f8a635c4f314d9) (w 0x2dea636c5330a5a 0x12a42404b7b889e 0x1cd45094c6f88ae 0x31ce316871e98e3)) (q (w 0x260263ac4eb0acd 0x24ca63bc73b0666 0x1cbc4a04c7981e2 0x31e613c8c7898f7) (w 0x159a63ec4250ad5 0xe342514c7f89e6 0x1a442e94c8181ba 0xe5c1ec4c838946)))) (q (q (q (w 0x321e36a8c6a990b 0x245a644c31d06d1 0x1b5c37a4c8b88ae 0xe5c2ac8498991b) (w 0x13541bd8c84991f 0x2d42418bc1093e 0x115c13e80cf01d2 0x324e02e83c89923)) (q (w 0x322c0074c95873e 0x1a7c35884af1922 0x23ee1a188fa9923 0x174c2e6823f036d) (w 0xf2401383c0992f 0x32661c583c0804f 0x1b3264dc0cf0905 0x2d7c1514c9d8c12))) (q (q (w 0x327e5cb8c7a96bf 0x126a650c6090d8d 0x3a1cfc39f01e6 0x1b5438c4ca388be) (w 0x115c4c18c90994b 0x1c92648c4af0d62 0x97450e81f906a2 0x18fc50d4ca784c6)) (q (w 0x188428d89089953 0x97403f80949957 0x19041ac8724995b 0x2b6e1a98ada995f) (w 0x354658ca450545 0x329e65386669967 0x32d635687350d8d 0x228a65bc479054d))))) (q (q (q (q (w 0xdba65cc88905aa 0x163c2344cbb8636 0x32fe5ef836c997b 0xe4a5f2cbe50ad1) (w 0x1f4c4114cc18082 0x74661c61706f2 0x131a662c46b0412 0xdcc4754cc78b1e)) (q (w 0x66c15a48eb8c26 0x67415c4cc98682 0x101420085bc9997 0x198a5f2cbe5199b) (w 0x94c1b74ccf8c72 0x334e0d282ca99a3 0x126266ac6110df9 0x81c0b74cd78aa2))) (q (q (w 0x2fee35b8bfa82df 0x173a5a9c5f516a5 0x1ab438885cd0b8e 0x336605884628b8f) (w 0x1d4466dc81d0c2d 0x253e25a894e99bb 0x25404b802100f1 0x1e60a88a628043)) (q (w 0xea256bc54d15ad 0x1a742414cdf882a 0x338e35c8a7299c3 0x2502672c73f0e09) (w 0x144423f4ce7842a 0x33ae30d870499d3 0x2b9a579c6bd15e5 0x1f2c1bc4ae7808a)))) (q (q (q (w 0x1bc04c4ced8e8a 0x187c0c185a499df 0x33ce35786c899e3 0x33d62e682850b9d) (w 0x1b2267bc5810b49 0x33ee39a8cf98bfa 0x33f62f585810e9d 0x33fe03f82350121)) (q (w 0x127a57fc24115fd 0x2c7452c4d0188ae 0x33e258ec2790d66 0x12c0dc4cf98e76) (w 0x34160c682c89a07 0x1b32683c45708f9 0x342e3018d09895e 0x2872686c6ad16d5))) (q (q (w 0xd3c394872715fe 0x2b4e2578ad29a1f 0x3446258837f08f9 0x19a24b7c4a512dd) (w 0xcbc51d4d138886 0x34564e887069477 0x340257ec0d115f9 0x4ec0914d1781e6)) (q (w 0x14ac2b34123826e 0x2f541b7413b89be 0x110c2bb4d198636 0x11aa68ec4ab1a37) (w 0x1a5a68fc4bd0986 0xbc2404d218b02 0x349634e8d2388fa 0x2aca693c1970571))))))) (q (q (q (q (q (q (w 0x9f46014ab3863a 0x34a6242829f0546 0x2722695c7410add 0x14c403c4d2d863a) (w 0x34c632087289a5f 0x90e39482430291 0x34ce22184ab0add 0x34d6069838108fd)) (q (w 0x1cfc69bc4490ae9 0x301e35a8c069a73 0x191469dc3990b99 0x18e43914d3d8d6a) (w 0xba45d34d3f8d6a 0x350e13586769a83 0x1ca25fcc6bb17f1 0xa426a2c63f0a96))) (q (q (w 0x35260618d47862a 0xdfc2414d4b84d6 0x2d063548b409a9b 0x61a6a7c6bb093d) (w 0x1aec49c4d51842a 0x354e2d084849273 0x1ca26aac54f0e51 0x1c326abc63f0aba)) (q (w 0x32626acc6a30a3e 0x12ac3108c99804e 0x15c26adcd130886 0x15240ac8d5d8886) (w 0x3586370899e9abf 0xd9a6b1c6e1195d 0x1cf44cf4d658686 0x359e1cb849e933f)))) (q (q (q (w 0x35a635884a90939 0x24ea6b5c6091969 0x1cbc686493b895a 0x35b635786c69a1b) (w 0xd0c1b44d6f8bee 0x1a642598b1e9ae3 0x306e60d8480963f 0xda23dac7b504ad)) (q (w 0x9541b64d73862e 0x33ee34d8cfa9aeb 0x1b426bbc62d0b79 0xd0c38d4d798e82) (w 0x35f62f58d6c9af7 0x15da6bfc4b70da1 0x13424e4d8182b6 0xe9424d4d838932))) (q (q (w 0x12a46c143a581de 0x2a7a6c2c6b108ae 0xf626c3c6990d62 0x127c24d841108ba) (w 0x1ac425783c912fa 0x1b1a6c4c0450096 0x362e35884ad0e82 0x174a6c6c61b0b49)) (q (w 0x12c24f4d899b12 0x31963578c649b1f 0xada6c8c1590ae5 0x16926c9c26b0686) (w 0x1a146cac707052e 0x186c36386d10d06 0x36662a6856e9b2f 0x1c7a482c1971209))))) (q (q (q (q (w 0x9ac6a34d9b8686 0x35363538d4c9a8f 0x129c5ccc6a31731 0x10b41e54d9d88ae) (w 0x135c26784809b3f 0x36862ac8944899f 0x1c22675c6a119d5 0x12ac4a24da38e7e)) (q (w 0x10f42b84da58a92 0x36a622185749b4f 0x197a6d5c0b71325 0x116c2404dad8472) (w 0x36c60a6836e9b5f 0x199262fc61b18bd 0x116c6a64db3846e 0x36de2c085a89b6b))) (q (q (w 0x2b926dcc54d0ae1 0x104c3944ae58d42 0xe742ea4dbb8822 0x5642b84dbd8d76) (w 0x153c6c04dbf8a2e 0x37062fc86cc9b03 0xa3a6e1c3170df9 0x362464b4dc5862e)) (q (w 0x325e2fb839d0d62 0x1b0e34486c30545 0x362622080710131 0x2b926e3c33312b5) (w 0x199a6e4c6e10666 0x104c3304dcb885a 0x1cc46b14dcd8cd2 0x307e3988c1e9ac7)))) (q (q (q (w 0xf026e7c0b71371 0x10b42ff8dd186fe 0x57c2d34dd3872e 0x375e32186609bab) (w 0xda26ecc3990791 0x36ec3324ddb82a2 0x37760d781e69b77 0x341a6efc4eb08d1)) (q (w 0x1a6c67c4d0786fe 0x287e22e8a1e99f3 0x168a6f0c45d0939 0x35442d14de38d22) (w 0x354633f86910b52 0x79a6f2c4430795 0xd5c1694de7835a 0x37ae39f895a9bd3))) (q (q (w 0x1c126f6c6bf05a5 0x1a84370861b0e62 0x37c611586369bdf 0x37ce34c873b0d91) (w 0x15c26fac1ad059d 0x17c46f94df78a52 0x37ee26d870c9bf3 0x37f613c86a90549)) (q (w 0x68a60ec54b1839 0x84c0c34dff8f42 0x118408180b48427 0x37a635c8de88207) (w 0x37f2700c2d50545 0xe2a701c2d502fa 0x38161e0802707ea 0x1ce41ea84311951)))))) (q (q (q (q (q (w 0x29141a88b729953 0x9745b9c1f9143a 0xe9c6514e0784c6 0x328e35d849b093a) (w 0xae419e809d1381 0xa82704c2b51992 0x1982705c17d04f6 0x1c2c4f9863d04b6)) (q (w 0x6a412d81e89c1b 0x384635e82ca9c1f 0xf2c20b80470751 0x11e41c54e138782) (w 0x1ad42e64e15805e 0xfa425e83d29c2f 0x302635d8c089c33 0x17524fdc6bd13f5))) (q (q (w 0x257270dc6390d6a 0x24aa70ec3470692 0xc40c3492b8966 0x16943a782111c3f) (w 0x186c4ad87050d16 0x8ac0cf4e218e76 0x28ca711c5bd0b82 0x10bc5894e258b02)) (q (w 0x7e44f98c509627 0x2f4062875698a3 0x38a62758a489c4f 0x10ac715c43707b1) (w 0x338e1a78ce29c5b 0x1c1410c82f303f1 0x8c0f04e2f8e12 0x20ec14841e1805a)))) (q (q (q (w 0x341e3538d069077 0x335e35b845d19ad 0x1d2a718c3210df1 0xa54135826f003e) (w 0x3892719c4670522 0x143c49f4e258bde 0x162c1038cdc927f 0x38d637c86f707d2)) (q (w 0xa3c71bc2070df9 0x1042484e398642 0xe5271dc0e10572 0x14c44d84e3d8802) (w 0x1f8c36f4e3f8686 0x390e29888e69c83 0x2c62722c33b11c9 0x8340f04b1985fa))) (q (q (w 0x1aac06b8b4a83c3 0x392607989609c8f 0x2b6a645c4a71915 0x8c0f34adb8d7a) (w 0xd4c1644e4b82f6 0x6cc5684e4d834a 0x393e308859695a3 0x123a728cdfb08d1)) (q (w 0x16045fd493d927a 0x39560c18a5a9ca7 0x353272bc1bd05c1 0x29ca72cc457094e) (w 0x342272dc6390d6a 0x1cd43644d098d62 0x128a72fc60b1cbb 0x398e3968e618d1a))))) (q (q (q (q (w 0x399635687370d91 0x399e36a85310e31 0x242a734c531128d 0x185c37b4e6b89d6) (w 0x39be255849a9cdb 0x3182621c6b71885 0xdfc2424c618352 0x18fc6e54e718d4e)) (q (w 0x171e31c85c69b97 0x29ba739c4eb08d5 0xc144c84a6f89b6 0x39d63ec83949323) (w 0x1acc16c860f0d91 0x39e628c87089cef 0x1c22558c0b71561 0x96455e4e7b8a3e))) (q (q (w 0x39fe1ef85009cfb 0x3a0622184b10af1 0x2ffc200866d13d1 0x2b4635e8ad09d07) (w 0x15a2742c27f14ad 0x17c42e34e878842 0x188421e86688b8f 0x115c3518b8c9d13)) (q (w 0x3a2e3698726971b 0x31ea70ac3f31c29 0x1a746374c7b8d32 0x2c7616b8b1c98df) (w 0x396a6b4c4571ad1 0x129c6834e5b8e62 0x20f6258883c9a0f 0x2d425a6c2d51699)))) (q (q (q (w 0x176c5884b518e72 0x3a362ed8b049623 0x33d25fec5db17f9 0x1ad45a94cf58d5e) (w 0x2b4e3578ad296a7 0x344251dc6a91475 0x1ac449d4d118d4e 0x317e3508c5e9277)) (q (w 0x392268bc6bf1a2d 0x1cc46e44e498d7e 0x383e2fa8e0e9b93 0x382a6e9c4a71ba5) (w 0x19e43614e0b8d52 0x31862fa8c608d87 0x2cfa41cc4b11071 0x176c5f04b3f8dc2))) (q (q (w 0x23ae27a88ea9d1f 0x313264fc6e1193d 0x129c6254c4d8d72 0x32ce3558cb29897) (w 0x3882694c6ab1a51 0x1a0c5ac4e218d36 0x318e3528c6296b3 0x314a5b8c5dd16e1)) (q (w 0x1ae46874e918bba 0x356e39f8d5a9a1f 0x1752706c5f51c19 0x33ea2e8c5d10d0a) (w 0x1cbc64f45d58d5a 0x2f5e27a8bd6993f 0x38824fbc3df13ed 0x13d44274cfb8bfa))))))))) (q (q (q (q (q (q (q (q (w 0x307e35b8c1e909f 0x38862ef85e1119d 0x212e42585db1099 0xf4a749c16712b1) (w 0x27d274ac4dd09d2 0x14646e349f58afa 0x2fbc3468d529b8f 0xccc28f87090e16)) (q (w 0x190c1ec4d5381aa 0x7740ec83b70cce 0x7e401883f50312 0x85424084850546) (w 0x1a3434786e50dc6 0xccc4b98bef0e16 0x766351851f01aa 0xb9404e8bdd1381))) (q (q (w 0x714149828f0446 0x65c13589f10572 0x7140ff828e83bb 0x7760cb826b03ba) (w 0x9ac0ee80130525 0x2fbe0b6829283bb 0x34da74bc7331349 0xb643644d378e72)) (q (w 0x2e8c3824e998d66 0x3a7631d8cf49d37 0x3a7e371850d12e5 0x208a750c60b1be5) (w 0x1ae45e24ea38fea 0xb9417382b4978b 0x27be4f785be9d4b 0x1a5a753c2250446)))) (q (q (q (w 0x3aae3708ea98d72 0x3ab631183310e15 0x1414757c51507b1 0x8647178b2e9d63) (w 0xf642a089a50c82 0x3ac449487050c42 0x15ba759c6e1183a 0x223275ac4430962)) (q (w 0x200429d4eb78bc2 0xeb42404eb98f76 0x3af64db84851d77 0x3afe1e984e308d1) (w 0xae2760c75719da 0x11a2761c0df04e6 0x30aa762c4f51462 0x11ac23486f9003a))) (q (q (w 0x1d143b480c69857 0x3b260fe81729d8f 0x1cb2765c79102e5 0x3847634ecd8c8e) (w 0x145c2ba4ecf81be 0x152c2ba4ed1887a 0x9e47004ed38856 0x3b5618d86f89c03)) (q (w 0xadc15a803d01c9 0x10c023849a9daf 0x1aec1ce8ac69db3 0x1b6c29a8718958f) (w 0x3b7647c871a9db7 0x257276fc7e10729 0xf62770c5350a6e 0x2f12219c43f0866))))) (q (q (q (q (w 0x1a44242443f8e66 0xf7c2b34ee38cfa 0x12a442e4ee58ad2 0x1cec73b4ee790ca) (w 0x3bae06e848e9dd3 0x3bb63a987a50341 0x3bbe45185db1149 0x39fc778c7bd0ff5)) (q (w 0x1fbc129895c9cff 0x1b04773885a9de7 0x3bde71383d29deb 0x3be610a820b0cc5) (w 0x1e6277dc7450eb5 0x22aa77ec1710ea6 0x3bfe74c86c90d5a 0x67e3d687a1033d))) (q (q (w 0x1c7a774c6991dd1 0x13047204f018a6e 0x1c7a5f1c67717c6 0x203633b880d0a62) (w 0x390631084390cbd 0xf62781c4011379 0x3c1e2908f058a1a 0xda41b7833d1861)) (q (w 0x31fe0a88c7e9e13 0xc5c19f8e35051d 0x3c2e338866b0ce6 0x3c3615c86730b7d) (w 0x117c35f80eb0939 0x3c4630d86689e1f 0x136c275870d10cd 0x4a4099812a9e27)))) (q (q (q (w 0x3c560b382928267 0x3c5e10d82190255 0x3c663dc87f709f9 0xa3c148801b1df9) (w 0x2c9c11589f09dfb 0x13d42718e1d12ba 0xcda78dc321061e 0x31020fbc1f503ee)) (q (w 0xb5451b4c4183e6 0x3c7e04e8ec69e3b 0x3c86297852b0fcd 0x2a2a791c2250c69) (w 0x1cb2792c4f90186 0x1af46fa4f27869e 0x391e16a8e469beb 0x3ca635580d70909))) (q (q (w 0xe52795c5e90b9d 0x27c2796c7e70fb6 0x3844de4f2f832e 0x3cce0b38a269e63) (w 0x342e358869b1a15 0x7226bfc6031afd 0x340c1664f35832e 0x1ad43924d038596)) (q (w 0x3b7e3ab8ede9e6f 0x3ce6169838d14c9 0x387e2d28e1f0b45 0x123a79dc4550ced) (w 0x2a40074f3d81be 0x1d2c24840a9805e 0x197632e83c49e7f 0x11a256ecadd0909)))))) (q (q (q (q (q (w 0x29bc3864f4189b6 0x3d1613c82ca9e87 0x2c447a3c48b0575 0x80c10485969e93) (w 0x3d36117895c9e97 0x3d3e18383130f65 0x35927a8c73b0da1 0x9bc5b44f53862e)) (q (w 0x2f2c4e64f5584da 0x1d5c3f04bcb832e 0x3d6618d895c9eaf 0x9e41714f5b8616) (w 0x1d244aa4f5d8592 0xb4a7afc27312ab 0x1ce432f4f6181ba 0x3bee77d80569ec7))) (q (q (w 0x2b3e1c880e1159d 0x3d9636b84e30de9 0x2b2635c83571591 0xa8633c86890541) (w 0x1d2a7b3c52914bd 0x3d1c52f4f69817a 0x3d1e0cb83431796 0x2d126c7c04f1b1d)) (q (w 0x1b5437b4f6b8962 0x3dbe27589c89edb 0xa3a7b8c4df1599 0x57c14a4f7382ce) (w 0x3dde29885649eeb 0x61a7bcc44d08d1 0x9b41474f7b805a 0x14cc31787189efb)))) (q (q (q (w 0x152425285709eff 0x138c2634f818a26 0x58c12781ca9f07 0xa040738a969f0b) (w 0xdd42cc4a9788b6 0xe445884f8782d2 0xcfc60c4f898332 0x3e363d586769f17)) (q (w 0x1d3250ac4ab1429 0x1bd27c7c7ad032a 0x1bda7c8c6d7097a 0xa3a7c9c6d9061e) (w 0xc143854f958b26 0x3e6616a82d09f2f 0x264a7cdc1ff12b9 0x12c42b84f9d86e2))) (q (q (w 0x3e8607b82f09f3f 0xda27d1c2ed01f1 0x3c45524fa58676 0xcfc3d84fa78d7e) (w 0x2ff453b4fa9868a 0x38400a874c9f57 0x3eb676181c50392 0xb4a7d7c44d1d89)) (q (w 0x10241e94fb18d7a 0x2a460698a909f67 0x16fa7dac67f0939 0x65c7614fb78cd6) (w 0x3eee295895c9f73 0x1d3263ec4ef18f9 0x6fc4f84fbd81c2 0x6760ce8ace9f7f))))) (q (q (q (q (w 0x3f06113822f0b7d 0xa3a7e1c55b180d 0x9ac1b389f1037e 0x3b5c00387769f8b) (w 0x15f40ee81c69f8f 0x54c6ba41dd82ce 0x352433a8a0a9f93 0xcec0c689f09f97)) (q (w 0xec02081c89f9b 0xc647d44fcf872a 0xfc78f4fd186de 0x1134473848d1fa7) (w 0x3f3c04e8a769fab 0x1f9c3b887db018e 0x5a40e54fd787a6 0x153c21f4fd98026))) (q (q (w 0x3f6e7968490887f 0xd9a7eec01f0395 0x1242087c36d021e 0x3d5c71e4fdf880e) (w 0x3f863998b6a9eaf 0x12427f1cced08d1 0x12f42634fe58722 0x3f9e3ea83d306f2)) (q (w 0x7247f4c03714ed 0x6e20ccc1990722 0x3fae0a48049047a 0x278c3e98fa91e01) (w 0xb9c1b34fed86f2 0x39e27f7c27705d6 0x11a27f8c73f0666 0x3aca5fbc37317ee)))) (q (q (q (w 0x234446986a50d72 0x18da759c8a3118a 0x6fc5828b110812 0x20944188bbd1d1e) (w 0xde475f4ff397be 0x18dc2df4ebf8faa 0x7140b18acc9feb 0x10246524ff7960a)) (q (w 0x3fee29b848d1ff3 0x13fa7d5c3911f55 0xea27fec7bd0ff6 0xf1404b841900fa) (w 0xf1422184b88833 0xf4427f4fff878e 0x400e71e848ca003 0x1ca2802c54f1a6d))) (q (q (w 0x18e42a783570e72 0x40267918c18a00f 0x1eb4805cfa90a6e 0x20a480487aca01b) (w 0x2fdc335871aa013 0x403e41883d31e46 0x209c3398bf70f75 0x306436e863505e2)) (q (w 0x403c3c187b301ee 0x30f62718c3c81ef 0x1f9a07bc0f71d71 0x3b942b3840109ba) (w 0x403e2268569091a 0x404674a89f70ad5 0x1a94199851916c1 0x18e439c8ca6a027))))))) (q (q (q (q (q (q (w 0x404a80ac4430be6 0x185437b501382b2 0x65c76189bca02f 0xbae1758276a033) (w 0x71c0e582210345 0x407602081c6a037 0x1c6280fc7f709fd 0x3c42810c70d0da6)) (q (w 0x371a811c5ff0e7e 0x371e46988cd0e7e 0x228c4378dc91155 0x39b636c8e6ca04b) (w 0x1ee44ae9027903a 0x9e46f4502989c6 0x40b636c86f6a057 0x5cc0e481ed0345))) (q (q (w 0x407a817d01b1d92 0x39b280fc7b92052 0x65476f4e6d8616 0x101c1a18f470576) (w 0x71a818c44d0922 0x1e640cb8f351d92 0x21fa819c7531dbe 0x7226e3c8df1b8e)) (q (w 0x33b281ac1c71d92 0x5c676503787c6 0x40ee1ee856aa073 0x36a281ec5bb13fd) (w 0xdb281fc7390a9e 0x41066188fd19fa2 0x10fc44d504397ea 0x411644788991122)))) (q (q (q (w 0x59c823c3150529 0x3294204895ca093 0x41363a98276a097 0x14dc36a8faf07a5) (w 0x5ac14a504f8a6a 0x13047d950518626 0x1d4c7d4871d0e3e 0x2394117904a9f67)) (q (w 0x1f7c62a504b994a 0x19dc2be8c55872a 0x251c1a2874b0146 0x123401f871d1db6) (w 0x239c22684c107a2 0x1b4c7f8505386ea 0x1fdc3dc84090e32 0x12341f1885309fe))) (q (q (w 0x1fde43386a510be 0x15c1b38f851f51 0x30c4821814d0226 0x2fd41e987e30ec6) (w 0x11ac26d8da28227 0x1c64369885f089a 0x6cc13c8fb09b47 0x368c1a189d110b2)) (q (w 0xe3c78088630676 0x1a943fb81130812 0x11ac1f180dd10ce 0xdd4473848d007e) (w 0x405a089c44d08da 0x1b5482587f78636 0x123442b8bf50226 0x1134235846d07c6))))) (q (q (q (q (w 0x368e0b181c48227 0x11b423590530225 0x1ccc6b04113889a 0x217c434885310ce) (w 0x3fcc7f74d6190ae 0x19dc05187530eae 0xc9c1b34fb18afa 0x7c40f68227064f)) (q (w 0x15c12a81c50346 0x1e9c3b1858d2036 0x1f643f086770f7e 0x3ec476f83950146) (w 0x1efe1f1848d007e 0x30c40e28163064d 0x65c33b82af04e2 0x1d4c76f87c30afa))) (q (q (w 0x123401f87bf01be 0xf4426084e509c6 0xc9e1ba88e7089a 0x37c3dfc43f10b1) (w 0x191c1ac8a728f87 0xe3c4318a738d6a 0x27443e1875707a6 0xfc35287331252)) (q (w 0x40fa3e1c44d091a 0x219c55c885302b2 0x215c42f88690f86 0xdd41f184db11ce) (w 0x11ac2368113064e 0x110c1e04113889a 0x16dc33b43278be6 0xf442608edb072a)))) (q (q (q (w 0x40bc0a680569f63 0x278c27f838f2086 0x1e6c3b187f91f62 0x1f4c3e7879d0fae) (w 0xde405187cb0faa 0x123401f83e319da 0x3ec606f8cec8ff3 0x123401f83e30ff2)) (q (w 0x19a23fcc8e7089a 0x405e30d8ff38bfe 0x95442084452045 0x5c00f81cb048e) (w 0x218442f88670ff2 0x7142dd81a28ff3 0x1bdc1e982070f4e 0x7b4127831b0812))) (q (q (w 0x412c6528aab0daa 0xf8c5fa87f909c6 0x239c226848d007e 0x408e3708cea8ff3) (w 0x136c433902f8e66 0x1fe4434886110be 0x19dc31c8c12a07f 0x218c35c854f06ae)) (q (w 0x1f2c1c788590afe 0xde44f180df0146 0xf62609c03f19da 0x34dc30e90438a82) (w 0x1ce42ff86691da6 0x954420844502ba 0x5c00f81cb048e 0x2ae427188531826)))))) (q (q (q (q (q (w 0x239c3fc8869207e 0x11b41f184db091a 0x218442f844d08d6 0x304e63985d08ff3) (w 0x224a639c2b10ced 0x224444c889b205e 0x40be3aa80e29da7 0x407a81fc1730389)) (q (w 0x407e271895d0616 0x1ea2829c30b2059 0x1e7c409c8131cda 0x93c80f838f2036) (w 0x7c0e581c70442 0x33b2736c3e3002e 0x277681c819713ba 0x3eca089c1130ff1))) (q (q (w 0x195c1e047f98eae 0x136c78989730cb2 0x13b442983330d4a 0x3fda789c4eb10ce) (w 0x1f8c7968c310b76 0x3c4c36987190812 0x3ece26e838d17ea 0xccc7d98c0d10d1)) (q (w 0x215c25c886710a6 0x136c24484650d82 0x239c226848d007e 0x3ece27684eb0abe) (w 0x3fde1c7819312b9 0x1eb26ffcdff0f59 0x6fc2cb4da39b46 0x9c417882b50cd6)))) (q (q (q (w 0x40e6618836106c6 0x1ec41b382e90ced 0x63c15982b10b1a 0x186481c81c90396) (w 0xdc47d950399f0a 0xc0714fb387c6 0x415674a89e30ef6 0x1b4c38c89470812)) (q (w 0xe341f183711e26 0x122425c84dd007e 0x415e2af84650d82 0x214c82b8dc910d1) (w 0x13ac42b886110ce 0x239c226848d09da 0x13741f19054a0af 0x3f7600b8fdca0ab))) (q (q (w 0x11b40898fb320ad 0x4082089c44d08d6 0x6d42e94fb38812 0x1b4c60782cca043) (w 0x13dc4de4c0f8d06 0x301282bc0c109ca 0x6c0e54c058026 0x28bc79150598026)) (q (w 0x415c7ea9059049e 0x1c7c52f84090456 0xfc04e8f470686 0x2fd4473844d091a) (w 0x40be8178c30a0b7 0x1d2c01f809d20b2 0x2745fa905b20bb 0x1134246803f0226))))) (q (q (q (q (w 0x1bb46b0505f91ce 0xd3c78b8664a0c3 0x34dc39c82d30e42 0x9e435c844902ba) (w 0x21a442c88531082 0x91c12a818d10be 0x4c00d9059038e 0x37426d80b71faa)) (q (w 0x3043a54d3791ce 0x123401f809d1a6e 0x401269bc8e7089a 0x21a4429884102ba) (w 0x17cc70d415d90be 0x57612a815c9c37 0x3c5e26d8fd520b2 0x1f0e42f87c310d1))) (q (q (w 0x1eb40b1838f0fd1 0x1b7c0e2867720ae 0xcf41a082af0566 0x454088844d06ca) (w 0x1d343ab84f909ca 0xfc04e80c10ea6 0x139426d87c2855f 0x219c47380c109ee)) (q (w 0x44c82f8f1709f2 0x214c398897289cb 0x219c43487c38dc2 0x401601f874a9e2f) (w 0x92c3d6505f891a 0x58418982948497 0x72c1ae8a5ca0c7 0x5c00f8293052a)))) (q (q (q (w 0x3da60628f68a0cb 0x418c1f190650ff1 0xc4c6b247f988da 0x1d343a987ad1862) (w 0x27401f905ca0cb 0x7476f505d97ea 0x1c7c23490678812 0x41741a18f4720b6)) (q (w 0x123401f8113013a 0xf4a82dc8e7089a 0x1c7c38e84090db6 0x1b6c2048ffca0bb) (w 0xde2834c71d0e3e 0x41a47d4906b8fa6 0x59c67650699a92 0x123401f80df12b2))) (q (q (w 0x11ac23683e311ce 0x63c832506d889a 0x123401f8bf51412 0x2f406288e7089a) (w 0x82430c5065a0b6 0x41be0b3882b052a 0x41b64ac816520d9 0x239c82fc44d20bd)) (q (w 0x9ac0b085aca0e3 0xa4c13790708b5b 0x1134236816706ea 0x16b60b385aca0e7) (w 0x11b41f190690919 0x412a834c44d08d6 0xa4483484e3061e 0x59c0b0907104de)))))))) (q (q (q (q (q (q (q (w 0x11b41f1848d02ca 0x1fe2825c44d08d6 0x412c3fcc29304de 0x11ac473848d007e) (w 0xfc7b4504b889a 0x1134246904b20d3 0x4194836504b91ce 0x142825d05b2096)) (q (w 0x10243f1506580fa 0x19bc52e871905d6 0x41d63d0901aa0e3 0x1c7283bc8e113c5) (w 0x3cb283cc6dd05ca 0x3fb283dc4e909ba 0x58483b907b0812 0x239c246803f02ca))) (q (q (w 0x41cc27484dd08da 0x11ac3fc844d08d6 0x239c226848d007e 0x1134246803f1ed2) (w 0x102476f47f991ce 0x3141a18f2f0e3e 0x416c3fc80df20da 0x239c226848d007e)) (q (w 0x160470b47f9a096 0x234a7f6c5e90c72 0x412e45188c5087e 0x416e01f81650e95) (w 0x401400b902f0395 0xfc82d829304da 0x1134246846d205f 0x186c2d5505b91ce)))) (q (q (q (w 0x15ec1b8904b0d42 0x219c22684c10cee 0x41b618b816702be 0x13fc3fd87d106f1) (w 0x1f3c1bc507387c6 0x41b483947cf8f5a 0x41b60b38d49062e 0x15fa83bc7e30fd9)) (q (w 0xde44f187cb071e 0xf8c83986f10cee 0xa4c8368290a0fb 0x11b482d800304de) (w 0x1fe4089844d08d6 0x13d427187e6a0b7 0x92e128824aa0db 0x946462851910ed))) (q (q (w 0x41fe30d85ff0b4d 0x92c1108efb038d 0x3df2840c74d0f5a 0x13947694f7d861e) (w 0x1bea272c7f909b6 0x4002188c6d90622 0x42040e24ed3879a 0x41a482d500196d2)) (q (w 0x420e473844d091a 0xfc842c09d0e95 0x239c226848d210f 0x11a469b8856a113) (w 0x416c3fc9089003a 0x1eb269bd083089a 0x11b282dc1c5031e 0x382281bc46b206e))))) (q (q (q (q (w 0x3b4c7f14e09832e 0xba44074ed3879a 0x5944ac4fe38982 0x3a4c81b5083818a) (w 0x416a844d083089a 0xa3c18983071862 0x1ffc769508b84d6 0x58470447ff8eae)) (q (w 0x30c3ff8edf04d6 0x3a948404ed3889a 0x3b4c0e2828f03fe 0x9ac3ff8edf032e) (w 0x422a769c0c3089a 0x1d4c769908d82ce 0xd043d64ed38e9a 0x95433b836705de))) (q (q (w 0x3c2470481550fda 0x9ac845831702c2 0xf9437e508f8f12 0x1d348368ec108d2) (w 0x1d4c226908ea123 0x3b4c84680c30e9a 0x420c3a687532112 0x2cd2769c0e101be)) (q (w 0x423646988cf0a9e 0x3ec77d814d022d 0x33b41e683cf2066 0x1e0422682af08d2) (w 0x3ee07080df0e9a 0x19da3c0c63716e1 0xd9a849c2b505de 0x80c07d50958566)))) (q (q (q (w 0x33b40e287ad07ce 0x11a41598341067a 0x1d3422682af021e 0x113424680e101be) (w 0x33b207dc8e71faa 0x13948198469079a 0x38406f82551df6 0x1234769811301f6)) (q (w 0x1fe469b88e7089a 0xad4176811681f7 0x22c12582711d4a 0x3b7c81981971df6) (w 0x119c67683cd07ce 0x1b5c085408b8e9a 0x42e27c844d187a 0x42440cb8325207d))) (q (q (w 0x33b404583cd1f9e 0x3f5407d84f908d2 0x11342468ed30226 0x1d4c3cc87570fc2) (w 0x34dc47380e101be 0xd0419e8da28117 0x3ee3a6810f0566 0x3b4c0898fd50116)) (q (w 0x37c070844d091a 0x40e208bcd3711ce 0xcf41848369020e 0x1d4c12a8c311df6) (w 0x22c1b98757104a 0x123476981131faa 0x239c06f80e1089a 0x3c22083c1171a6e)))))) (q (q (q (q (q (w 0x41c23481150222 0x3b4c0898fd50ea6 0x37c070844d091a 0x3ea083cd3711ce) (w 0x3f5447380df01c2 0x41c27c8bab1862 0x37c7ea87530116 0x1234769811301c2)) (q (w 0x22e69b88e7089a 0x30423484db02b9 0x44c045801d20b2 0x34dc473848d1da6) (w 0x2032045c7f9089a 0x1f44183835f0afe 0xde414885690f96 0x9bc47084010812))) (q (q (w 0xfc81790550006 0x1374473844d091a 0x422207dc46709d2 0x239c07d803f01be) (w 0x3ee233844d091a 0x422c0e4828d2129 0x403c0a9874b1df6 0x27406287530e9a)) (q (w 0x239c226848d007e 0xa3c7df874a820f 0x403c136830706c2 0x3143a9874d1862) (w 0x1134246803f013a 0x3ec23688e7020e 0xf742b240fb889a 0x11a404e80c519da)))) (q (q (q (w 0x123401f80fb08d6 0x3ee04588e7089a 0x389c20083dd1d7d 0x11ac2348565018a) (w 0x123401f80fb09d6 0x3ee045844d11ce 0x226c4498def1131 0x136c3fc8f17020f)) (q (w 0x3ec04584ed09d6 0x740a88fd4822f 0x57622684690ace 0x11a4246801d1fa5) (w 0x572125c44d11ce 0x22c07d8113022e 0x1d5c412906e81f7 0x13a4275837504de))) (q (q (w 0x59c235846d0526 0x1d34845874a822f 0x1134246803f0ea6 0x45c06280bd11ce) (w 0x59c24688e7007e 0x45e07d844d0116 0x28417883630ad1 0x1df43ce81a30566)) (q (w 0x2ef45f88401103a 0x804110803f176e 0x71c339866b0afa 0x6c7ec8f871772) (w 0x13a42768fd50026 0x44c07d808b09ba 0x113424688e7022e 0x2840ae808a8143))))) (q (q (q (q (w 0x3c0a050c1170226 0x92c2b283750216 0x28427588eb08d2 0x239c04e848d007e) (w 0x44c07d808b089a 0x9b4618408b822e 0x3ee3988bc48143 0x2cda089cdef1146)) (q (w 0x186c4ad83051eea 0x2694179895e822f 0x168c1088685165e 0x186c35085ff20fe) (w 0x1cc4157c6e115ca 0x139601d901c85db 0x1cc42948bc510b1 0x1f4601b81c68f3b))) (q (q (w 0x22c3fcc79d10cd 0x124401e87d0901b 0x203443444e589ca 0x352405083668fa3) (w 0x3ea43fd84ff062a 0x418c1f187e30f7a 0x552050c46b08da 0x3ea41b3836904aa)) (q (w 0x36a227fc161051a 0x1cfc28c87fb82b2 0x14a4061885f10a6 0x14c429a85370142) (w 0x219c22687d10116 0x1efe3df88688143 0x1d5a015c02b0425 0xa4c1ba8e1904de)))) (q (q (q (w 0x59c235846d1056 0x1f462038f3e8427 0xa4c109837504de 0x84e0b3844d08da) (w 0x292406c26d2001 0x43481b889981be 0x9ac1488e3b2106 0x278a69bc44d08d6)) (q (w 0x34dc8398da38a5e 0x11ac2368d1f07c6 0x14ea69bc44d2106 0x13fc262880b0ffe) (w 0x58470487e90cee 0x1d4c71380c32116 0x2f43a287850e9a 0x11341358e3b1a6e))) (q (q (w 0xbbc40744ffa106 0x27c42e187e90cee 0x13fc04542ef84d6 0x6fc1b344ff8142) (w 0x18cc24882ef0566 0x5841468e09072a 0x20c43f087532116 0x389c297852b0a62)) (q (w 0x420c69b80bd0e9a 0xbbe226826b1c76 0x13fa319c6391e6d 0xbbe050808b05de) (w 0x2f43a9874d2115 0x38ec177816712b2 0x1134050826b2106 0x418c3a28cda8143))))))) (q (q (q (q (q (q (w 0xa44137829502ca 0x2074124875085df 0xdc01e86170392 0x13fe4f184070922) (w 0x19bc13686f705de 0x418c14a829102ca 0x64c2e142ef862e 0x347c27a82ee8f0b)) (q (w 0xbbe226846b08da 0x1bec3ffc3e519d9 0x1394144866f08ce 0x2f4062844d0516) (w 0x1d343e8906c9017 0x2f4062844d09ca 0xa2c40584690fa3 0x185a405c2ef089a))) (q (q (w 0x38e466dc6fd07ca 0x19da69bc825062e 0x18e47954e09898a 0x34da75fc6b50b02) (w 0xbbc233880b1c4e 0x1bf41f284fe9da7 0x13fe2268ba9187a 0x3b4c2728161051a)) (q (w 0xbbc062844d08ce 0x1242769c08b0142 0x1ddc77dc40701c6 0x1134713800707a6) (w 0x40a2003c0bd018a 0x14ea781c4f50492 0x200478183671f52 0x12f427587e30f76)))) (q (q (q (w 0x55461d4f0389ea 0x1ec40f9878d0f8e 0x185c3f288208f8f 0x1b6481686771043) (w 0x170c12a82490f8e 0x124401b803d0392 0x3c0c203840b0a6e 0x30ee27a84eb089a)) (q (w 0x208633b88210ded 0x5841468c3b000d 0x11a425e84f50fa2 0x22c177880b1da6) (w 0xbbe22680a11646 0x3a3c33b86151019 0x13142488edf0afa 0x2f4003874b07a2))) (q (q (w 0x2f5c2728213018a 0x22c22682ef02ce 0x3ec424842138142 0xa4427584f520fa) (w 0x2c8c235846d1a3e 0x11341358e3b2106 0x1f460cb85c285df 0x1d4c59184eb211d)) (q (w 0x38ec17780bd0e9a 0x202e841844d04d6 0x389c4058d3708d1 0x38ec050808b05de) (w 0xbbe109844d04d6 0x63c4ff822313e1 0xc3c19087530f62 0x59c4ac828f017a))))) (q (q (q (q (w 0x9ac8418e3b05de 0x28622680a10426 0x406a109cda910bd 0x408c43442ef8f46) (w 0x1cc439f88cc8f47 0x219c3d1d04b0f46 0x5347e8480b89b6 0x3ea460c480d84aa)) (q (w 0x12441278c310b76 0x38c80d81cb038e 0x1e94001801f002e 0x1f8c3dd877313c6) (w 0x22c68f880b0a6e 0x1134235846d07c6 0xde43e987989017 0xdc01e90350fa7))) (q (q (w 0x30ee00084070922 0x202c69bc00113c6 0x11ac2368d1f07c6 0x202e050808b089a) (w 0x44e26d811310d1 0x219c294844d08d6 0x202e045880b0a62 0x1e8a769cdef10d1)) (q (w 0xabc75947a389b6 0x219c82283710e62 0x11343d1846910d2 0x278a157c8670a52) (w 0x1a2c2d147a3803a 0x186c67585ff1d67 0x3c0e1b886a510c2 0x168c321868b1a29)))) (q (q (q (w 0x186c2ff84430cbe 0x3c0c282886107b2 0x1e8c1ed83710d4a 0x345642f85350a6e) (w 0x3454781c73f10bd 0x3cae05d90569a2b 0xc141b782551081 0x36a46f5814b02b6)) (q (w 0x113423484db10c2 0x3454781852910be 0x22c4338857055e 0x223a157c80b0142) (w 0x14a468ac89b01f6 0x31344344da98a62 0x40926f5c5310a52 0x1e8c1ee856b02a2))) (q (q (w 0x14c429784671bd6 0x44c2344deb8a56 0x14c4294844d1bd6 0x202c15788671b52) (w 0x19da089c0a10116 0x191c74b42af8e2a 0x33ac846480b8d6a 0x1b8438487050432)) (q (w 0x33ac4624da98d4a 0x36a637087311b52 0x186c6f5c5e90b45 0x36a446988d90b02) (w 0x101c20587d10d4a 0x37c5bb4f039d72 0x93c8058c3096ef 0x1d5c00f80170396)))))) (q (q (q (q (q (w 0x34dc3f183d3105e 0xd0c7a38b770a6e 0x2dda781c3711e06 0x1242157c273055e) (w 0x5c0e383950562 0xabc33b8757003e 0x3cde29b844d0fda 0x1d5c00f8017038d)) (q (w 0x3c0c42b4f3f9d86 0x11b41f184db1a3e 0x3c0e433844d08d6 0x6547bac03b2069) (w 0x6547ba84909f63 0x3dd63c9874901c2 0x215a7dfc629030d 0x65c1ca4fd18142))) (q (q (w 0x3ec479f87d71fa7 0x3f9c1bc879b0f96 0x1ca27d8c01d079e 0x1704316867313be) (w 0x33b27eac1970fa2 0x3ec4248809d01c2 0x284045844d079e 0x3f4c2484fb1803a)) (q (w 0x1f7400280df1d86 0x14ec40088051eea 0x284045844d1f62 0x2746764fb1803a) (w 0xf342038c3b0922 0x3c0c226801d1f62 0x3ec604580a10226 0xaec33983411fe9)))) (q (q (q (w 0x371a7e9c1970572 0x3f4c6d48eb909ee 0x122c29d8805102a 0x205625e84db080e) (w 0x20047ba80c120c1 0x124404e84bd0a76 0x3c0c2268469102a 0x1f446d488689b8f)) (q (w 0x136c40a8dc70816 0x44c2268fb108d2 0x20567e8808b0142 0x36a61a18b772061) (w 0x43c124824f2019 0x384767874d0ea6 0x747ba88271b52 0x3d1c1a18b77089a))) (q (q (w 0x416412787a89b8f 0x3cac31a8ec7104e 0x3b741388195031e 0x3ec61a182b70576) (w 0x45608a811106d1 0x1f043c5815506d1 0x1f9433b86dd03e6 0x93c12a82b12012)) (q (w 0x6c82c81c70492 0x3ec408a8ecf0026 0x2ddc7a38dc708d2 0x3c0c22685370686) (w 0x1e2c40a88668f17 0x1e2e04580a10226 0x205635a86391d2d 0x1e2a6f5c5811bd5))))) (q (q (q (q (w 0x9c48494f038dda 0x3b0c60280c69fa3 0x54481d83d29fa7 0x3fd600e8ec70eae) (w 0xf742b583611f9d 0x65469b84910576 0x3dd43ec8ff501c2 0x1bb408980a1089a)) (q (w 0x3c0c045852b0a5e 0x19da800c01d08ce 0xcf473a87eb1022 0x37c04f8b770922) (w 0x44c2269001000a 0x14ac298852f0dda 0x19da408c08b1e06 0x30c436f836d055a))) (q (q (w 0x3c247e98d419a82 0x3a543f187710fda 0x11a4276856109d2 0x14bc050844d1022) (w 0x44c78185310a56 0x3cfa408c08b0dda 0x34dc3f68f091a82 0x15842748e950fc6)) (q (w 0x1134408846b08da 0x14bc37681130142 0x3c0c045852b0a62 0x35061ee8cec9023) (w 0x13b40a884690ad6 0x277273acc051d8e 0x39d4235846d09d2 0x20440cb8ec3159e)))) (q (q (q (w 0x113437681131e06 0x1e5c0b948118142 0x81c0b949dd8eda 0x19dc17387ae959f) (w 0x2b3c3c887970afe 0x1e8c2628f91187a 0x1394002801d0226 0x113404580a11876)) (q (w 0x1f2c2bf86769ceb 0x13147608379013e 0x44c045844d0f46 0x3f7a2bfce75003a) (w 0x22c73a857f210a 0x40d22bfc44d003a 0x39d6248803d006e 0x3b062728ec91f9e))) (q (q (w 0x4214781c3950921 0x20143c987dd1d82 0xf94503853b1002 0x11342bf83cd079e) (w 0x119c08980a10116 0x101c73a457f803a 0x1da43b687b90f2e 0x1f760028001018e)) (q (w 0x124473ac4071e59 0x1d5477d4ec1a10a 0x406c3cf87a50f76 0x3b0400180130036) (w 0x3c8c38d4ec18fba 0x19dc76382ad20b2 0x1f940ca882f055e 0x41b43b88fd30fc6)))))))))) (q (q (q (q (q (w 0x413c36a84f909ea 0x22c25e80a1089a 0xabe36c8ba6855b 0x13940cc87971d91) (w 0x11340638ec70eda 0x421424841998142 0x1db61e684071876 0x3cfc3ed81971e6d)) (q (w 0x2e9e07682c88f2f 0x41b43f18d370f2d 0x14d4050844d209e 0x13d436a808b0a6e) (w 0x30ee0c98fce8f2f 0x1d743ad87a90fae 0x72c84280570922 0x7223aec4e5038a))) (q (q (w 0x27402b84911876 0x1d843b780c7000a 0x1e443cc87d70ea2 0xc6c1b1875d02e6) (w 0x15ac37e815102a6 0x2843d183dd07ca 0x2ea4045852b0a5e 0x11346ef801d09d6)) (q (w 0x3fd468c84fe8ebb 0x28405d8151063a 0x13ac045852b0a5e 0x13fe2268ddf003a) (w 0x3fd23cccfb90331 0x1f5e5bb82bb032a 0x1bf261dc52b1b45 0xf741f2856b06be)))) (q (q (q (w 0x13fc76787d71876 0x13ac6ef801d0eba 0x22c226852f0a56 0x34dc67644ff8142) (w 0x11a461e86fd07ca 0x2ec06084f9063a 0x1d76050808b089a 0x1ea40b981930389)) (q (w 0x1e4c61886fd0636 0x3ae4400880707ca 0x284045857f0a76 0x11a400e8ba909fe) (w 0x27740634793889a 0x7123ebc00509ca 0x1e6c3d98acf0492 0x124433b8fe70b72))) (q (q (w 0x3e4404e809f1daa 0x1e4c0cc83cf098a 0x13fc050808b0afe 0x11a400e8ba90eba) (w 0x11a400e876d089a 0x15fe050808b089a 0x1db624884071d71 0x13fc050844d1e3e)) (q (w 0x1e4e27a808b097a 0x204e07188130ee5 0x93c80f84070922 0x1e4c00190590492) (w 0x15fc25e84f50fba 0x13fc050808b089a 0xacc0e2457f8eba 0x1e446188acf021e))))) (q (q (q (q (w 0x101c3a287530922 0x2004337853b1c76 0x3dd461e86f90dfa 0x30427c8bab063a) (w 0x284045844d0176 0x14ea3c9c57f09fe 0x1eb440287e51c12 0x27c761818f03e6)) (q (w 0x124420387d71d8e 0xf9475c41f39d9e 0x7cc18d8c3d0dfa 0x101c3cc8ba909fe) (w 0x11a400e8ecf0922 0x11342bf87930142 0x3b3c3b641f38116 0x15fc27f80a1089a))) (q (q (w 0x13d404584bd0f26 0x1f9433b47d783e6 0x200618586f10f5a 0x1b640aa878d1861) (w 0xacc400882106d2 0x101c24882b18562 0x93c12a8197203e 0x1f5c82c8c050492)) (q (w 0x11343c981f309ea 0x7ce2bf84ff0116 0x95418d8e350389 0x15c1a2833f1f52) (w 0x16e42db9035164e 0x3c7c04f84910cee 0x14dc3f187dd0332 0x1d7436a8faf1d82)))) (q (q (w 0x1e6c22680a10a6a 0x22c0f9904f0ec6 0x924127901e8333 0x1e8c234819920b2) (w 0x14dc29a84ff089a 0x7cc36a8faf0116 0xab423441998eba 0x14dc0cc8dc71e8e)) (w 0x284045844d03e6 0x19dc83587ec8333 0x1f38de2 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,1927051767851252924138447939215366),(16,515044718053547161499015979150),(19,1044953874766020741),(21,98967322140813),(60,53332622876701),(69,4464580491881843695657),(80,4464580488033418518569),(84,108312298430598),(123,42788241224567475544499296963469074238724731139003534442770956306),(125,140204712902839),(129,8080475631340185878675),(131,8117378109642684268596),(133,37782400260718419656286229),(135,34088081924117),(137,307045703586190825836301959209),(138,51131451678741),(139,77380587539282838314983444),(145,8228238735114278961292),(153,8228238752157111845004),(157,563003285842878496),(174,29319919527919615060901909),(183,10773389459995748507652),(204,309521583664761586386100101141),(206,468430991934283783),(207,17531416839961858464342022),(234,833265998501306502),(236,9445872501803636400285),(238,31435871794153345201283110),(240,57128534157826009028796549),(249,20771256487535001392495662641940152324),(251,103915929854108),(263,1153052362061512877),(265,1153043565162791008),(276,30239925592079),(278,990910679573176468),(289,77380661294717441678770326),(290,8781474434586324025489),(293,28413151353713248478396437),(296,9335079443514820132892),(315,14905230450026009223186),(322,1121523314164293729),(335,846777897163456660),(336,1112492474403037348),(340,828761848849604741),(343,563003834994483255),(344,6277727068405007924752491435138287000675901594380857845669904),(351,201766424133708),(356,855785096552431766),(360,9076653869361651949718),(373,14905252968024146075666),(374,1148557008570138820),(375,992859347341563968786670878726),(380,4095636601008770613294),(383,9076897086833086128283),(384,192970331111500),(392,563009333223710749),(403,1040455223477846212),(423,140200551833772),(429,76774980719648480066453646),(463,999917878961954951),(466,999917878962151559),(489,224306412503116),(504,1153052362061488304),(524,4706088545150464891001834642219144),(537,123709689569425),(543,140204712927415),(575,990910679573102740),(579,9261364524272049627284),(586,68723033915412),(589,999917878962077846),(592,140202229817479),(611,50583642480708),(615,9002997515050206584980),(626,3837314625581896466439),(670,4649007398023202455628),(709,37782953708079925550268453),(723,1062977070777794724),(726,2576009637333004807194080471728132),(739,140204444541154),(740,743151116342337574),(741,1153058409375260853),(744,1071984270166769830),(746,140204444524728),(793,1153061709118496958),(813,77682228711867142764789896),(814,9482671397865065422984),(865,9187591057124946780308),(869,9445854497301537136824),(871,9445854497302812360929),(872,1153058409375531192),(879,14905536733288342437946),(901,1153060608667254972),(903,1148536666665402575),(916,1153061708313116862),(917,125355601207437),(930,213856219611140),(931,436895898602283028),(932,216055242866692),(933,243207025469734916),(934,218254266122244),(935,9187541525778134745284),(936,213858904293420),(937,222652312633348),(938,3318039),(939,224851335888900),(940,7748447747163028619411),(943,3252489),(944,3318025),(946,3350797),(949,3252501),(950,311989907624873326180309762070),(951,3318037),(952,3350805),(954,3252503),(956,139104663568468),(957,3350807),(958,3186971),(959,3219739),(960,906210193720700407676339077161),(961,3350811),(962,4058752127206894723113),(965,307045703586190830784238755881),(967,3350817),(970,3252517),(971,172884214037699962546508879578792355881001),(972,164713947643015223703872960041542712729604),(973,3350821),(974,140204711862326),(976,3252519),(977,3689754181594427990037),(979,3350823),(980,216057927548972),(981,14646976032994075500562),(982,217707194990636),(983,14757656497436332810258),(984,222105241501740),(985,224854020571180),(986,14462468055461750177808),(987,3350833),(988,213861052039244),(989,216060075294796),(990,220458121805900),(991,139103321440310),(992,37478951172067865758367772),(993,1148557007965823004),(995,2555821312683680626181793820934160),(996,1121499673590669445),(998,3219781),(999,30225949706245196432637956),(1000,4058752127206894788649),(1001,1319609671501783044),(1005,3252551),(1007,3318087),(1009,222657145061452),(1010,218259904036963),(1011,217709342736460),(1012,224307217989731),(1013,216060880781411),(1014,222108194734179),(1015,405368501919383568),(1017,3285329),(1018,3318097),(1019,68727664844845),(1020,140196054818870),(1021,1153045214564941981),(1022,3318109),(1023,4021840605965778468868),(1027,3318111),(1028,8523251547150365327510),(1029,9408979015306290380975),(1030,1819524071197745169),(1031,15053110685878018850874),(1032,76469022671120475678744617),(1033,2535548811435898907276074845093894),(1034,1148557008704381150),(1039,633902378470230605125892939926),(1040,2535603288657342554105222575570988),(1045,3984965149811403989012),(1046,604183958513249628683049336892),(1049,3984965149812410720297),(1050,3837377668281373466665),(1051,117111210000518),(1052,1139534415078260870),(1053,18135842856281024290144260),(1054,125909182619784),(1055,604183654732200676539210301577),(1057,8154420226473410658320),(1061,8486529173794392449040),(1063,68725181653069),(1100,26297162090371741957390355),(1136,463924093772251215),(1137,6936804533563372576901),(1138,69827377741886),(1139,51682885672982),(1140,67626139820100),(1141,68726255427661),(1142,69825297276990),(1143,8523332619641111781512),(1144,3837386676579804168214),(1145,1031448024222597253),(1146,1071984270166614182),(1147,1153061708313116883),(1148,67624126308374),(1149,69825297047574),(1150,123710025089228),(1151,15101321420),(1152,51682885394454),(1153,959353042293014660),(1154,4685936918815998140457),(1155,34088551882774),(1156,9445881522748330311893),(1157,50583374045204),(1158,9408839395470833500310),(1159,73751411787513494880026761),(1160,6936791011218812985484),(1161,123709488226454),(1162,9002984002601855647877),(1163,972894631594729605),(1164,1067452076055625780),(1165,495453140528439366),(1166,14563606612),(1167,16711884896),(1168,14563606624),(1169,51682885673030),(1170,9408695258289840373902),(1171,1148553160883421371),(1172,9408979022453115945148),(1173,9445854497302006997205),(1174,9408979012007419617453),(1175,140200551858348),(1176,1153058408301527209),(1177,1148519072331612310),(1178,15637749860),(1179,9076843046387410722982),(1180,1040450275608510614),(1181,1121520016703504534),(1182,572017632124526614),(1183,9003024536647971258573),(1184,9445881522748867313852),(1185,1148519072331636886),(1186,122060287959175),(1187,69827176415287),(1188,1153058408301502633),(1189,8412724170455587283040),(1190,75867068878839691840135316),(1191,140754200207544),(1192,837769048171552933),(1193,9113790554088039424148),(1194,387322213545590788),(1195,1153045214430691488),(1196,30240126828564),(1197,1153060608197492924),(1198,3320765255823988736044),(1199,140203773083820),(1200,74355727132375419045724295),(1201,9002857885867424587923),(1202,959366236432547972),(1203,9187586568370605457577),(1204,118210855846020),(1205,6936804533563641110676),(1206,9076626847213796114495),(1207,9003024538847128756372),(1208,8560329705973257527462),(1209,9445872513898734067869),(1210,12818186272),(1211,9335025395928627650708),(1212,995415378712182941),(1213,121510330744989),(1214,1044953874564694152),(1215,1153060607593390268),(1216,1153060606586618013),(1217,1108004270019068039),(1218,972894631258988691),(1219,9334881264245931221140),(1220,7010591510958125162646),(1221,9408979025203170181304),(1222,138544975421525),(1223,9445854497302006636713),(1224,1153060607592603709),(1225,47834460618772),(1226,69825498669118),(1227,9445872507302470000848),(1228,63777626210742464689619076),(1229,77380587521269540660576461),(1230,46733808001044),(1231,9335178538108174377117),(1232,1144045712428294318),(1233,9445804950007913750725),(1234,9445881522749001547998),(1235,77379554463061318557016224),(1236,9224371956933029240979),(1237,8560118007651766665352),(1238,9445872504002324045993),(1239,9445881518900643610814),(1240,572008835561537558),(1241,7932928714643804045462),(1242,572025878662783005),(1243,117110136283270),(1244,32989040254996),(1245,454896551270359060),(1246,3320765255821304053764),(1247,74357940935342691024781490),(1248,2140029502323630850052),(1249,972894631258988692),(1250,8043753310768690602132),(1251,45633759518740),(1252,69827377725500),(1253,136901613240372),(1254,69822679760934),(1255,1044961022799683748),(1256,139100905971886),(1257,74357940935341590908985522),(1258,81917643235364),(1259,1044953875101622408),(1260,17249017982),(1261,68725651243059),(1263,105007051849766),(1264,32989040255012),(1265,3689754181594427990020),(1266,554002134774620196),(1267,1121496924677243028),(1268,572010484829143110),(1269,139102919516317),(1270,76473561146694288360972484),(1271,4058752127206357917734),(1272,34088551882790),(1273,139100905914525),(1274,3837386693623106936873),(1275,468429892288651341),(1276,74357940746170613403664532),(1277,75566866777478066511241399),(1278,604186074354943536038968729682),(1279,3837377660034230853670),(1280,74355948497810652302508182),(1281,9445804950007913504935),(1282,77380034150470326601253037),(1283,69827377856604),(1284,69822679785510),(1285,436895898602479645),(1286,77380034150464824210858076),(1287,896286151345365074),(1288,8301953676907440742550),(1289,1153058409375523029),(1290,1013430876867526816),(1291,9445854497302812360917),(1292,1153058410315186389),(1293,77380550686333686760734924),(1294,140204578291884),(1295,1108005919353659542),(1296,114905475416096),(1297,68727664771125),(1298,69827377725493),(1299,414377898519330836),(1300,8191210155471317213334),(1301,83017289097254),(1302,74357940935341591244529842),(1303,201764276387884),(1304,563017029805252677),(1305,8560329705973257527465),(1306,81919790981188),(1307,9002857885867559002276),(1308,1040433780048076967),(1309,8449437548707872874653),(1310,9003056068993059692581),(1311,67623992074260),(1312,68726725247027),(1313,4612172464368527114300),(1314,103915996954781),(1315,68725651431484),(1316,563000536661000252),(1317,141303955308668),(1318,1148538865957093533),(1319,633901773121805018081938186396),(1320,9002839869819446468756),(1321,71333560125763489279221905),(1322,1121499673590669476),(1323,9224227824150620029085),(1324,1121500773102297238),(1325,9335097462319832473764),(1326,69825297104947),(1327,572008833883758630),(1328,436896998315434013),(1329,436900846605959197),(1330,83019436843078),(1331,9408965512754617868478),(1332,1148553160883396798),(1333,122602056810528),(1334,68727664771101),(1335,121509256011858),(1336,75566940623001156840734867),(1337,1153061709319823535),(1338,105007051751446),(1339,47834460635158),(1340,4686022489958167199788),(1341,30240126844950),(1342,9002984002601855197205),(1343,1121531562716471480),(1344,8560320698775009263749),(1345,572010485164728352),(1346,68727664902197),(1347,8117414157133615890579),(1348,62870636653085369849487502),(1349,563000534983155732),(1350,572010484829044787),(1351,7674624745369370738828),(1352,8449599696438547423365),(1353,68914527372429977790414868),(1354,75566940623001156706558099),(1355,117110270566547),(1356,959367336481177747),(1357,32988100558865),(1358,9335174028461703037104),(1359,9335174032860555051224),(1360,562996686222671901),(1361,563017030140862524),(1362,9076811516241478590614),(1363,67626274054214),(1364,623995531322313148935049543828),(1365,69827377741879),(1366,572025878663061559),(1367,9445746397715198877729),(1368,990910679572062229),(1369,69827377668125),(1370,486445941139071012),(1371,9445804950009323200717),(1372,562997787881611284),(1373,1121523864994226360),(1374,7674638264415596716168),(1375,562996688168656916),(1376,9187586568371679535288),(1377,1121530463137833144),(1378,66497856833787026402869393),(1379,1040455223679320279),(1380,1153061709118447799),(1381,9076694401758298259591),(1382,38387490413869084560539692),(1384,8781695141208258961583),(1385,1121530463137751224),(1386,69521019982603231002017926),(1387,1153045214162182304),(1388,77379554463061318959366301),(1389,1040432681274720431),(1390,4949452701291341344343972727504932),(1391,846777897163235461),(1392,9076843046387409870919),(1393,8117414171977224265876),(1394,1153060609606852796),(1395,9076843046387410083975),(1396,9445881518900173889726),(1397,1022420481855627428),(1398,1022418282630906004),(1399,1153052361860325552),(1400,9408852906269715513494),(1401,8523224525002509566087),(1402,8191210148874247389329),(1403,7674638256169058189457),(1404,1135011021691650204),(1405,563009332753956893),(1406,8449437547608159789189),(1407,9076874545743393079471),(1408,9076626847213997645974),(1409,76473819184913246393303190),(1410,495453140528439334),(1411,8523251547150365376687),(1412,8523251547150365401238),(1413,9408852906269715611798),(1414,828762946816958503),(1415,8191183131675536392342),(1416,544992186539229222),(1417,1071978770998018193),(1418,1040455223477846152),(1419,6494006103054195196039),(1420,609140252142192199291855085715),(1421,116558702747783),(1422,1121500773102297223),(1423,9335174021313602404500),(1424,1099005867797004493),(1425,562996688168853533),(1426,9076870068535266418886),(1427,69827377872958),(1428,16711950520),(1429,1040455223477338247),(1430,1135007172124975158),(1431,9445881518899099844780),(1432,1135033560404377661),(1433,77380661402821421431185430),(1434,1153061707843354796),(1435,77380587570812985120686244),(1436,9445881518899099713708),(1437,140202833862860),(1438,77380587633871627382128813),(1439,9408969982265559056532),(1440,8449437547607555735699),(1441,29140279623709),(1442,1013428676703101064),(1443,9445881513402213130416),(1444,9445881513402145570985),(1445,73751264213560905203613829),(1446,9334876759545986842757),(1447,9445746397716005191887),(1448,1148541614803321039),(1449,1148544913740587177),(1450,121502545199136),(1451,4361173682034490242070852326752391),(1452,9261305965378909757502),(1453,69825297080375),(1454,1153061709319880919),(1455,9002857885867424759941),(1456,41211017341842838838604687573674860692),(1457,3136320334185749331972),(1458,9076766473646993752159),(1459,382843355748802580),(1460,31131979875570177766735876),(1461,9445881522749001416894),(1462,752158315597078564),(1463,4058752127208773836841),(1464,495452590638030889),(1465,1148517422460141725),(1466,118209647976595),(1467,47832917008403),(1468,81919321194564),(1469,53332421550148),(1470,572010485097168925),(1471,572010485097603104),(1472,140204712845502),(1473,9445881522747390746814),(1474,4501496501875354673202),(1475,9445872510600199241915),(1476,118207634522244),(1477,1026918033095172228),(1478,1139531666433941652),(1479,990910129817165981),(1480,3837386691973973729321),(1481,73752592536779443454517405),(1482,9335025395928627847325),(1483,77380587633871627382005948),(1484,1139529467276443853),(1485,122609976590540),(1486,69822679752751),(1487,247725470047715335),(1488,7674638256169058181253),(1489,121501739794452),(1490,53199119357155448965890183),(1491,855785096552431751),(1492,8389361723),(1493,68725651234845),(1494,9408965508355497582782),(1495,14429642884),(1496,69827176046639),(1497,74962403673991226116571284),(1498,4575283472122610548780),(1499,4575283472122610548785),(1500,3984965149810598518789),(1501,127008492937429),(1502,1639378441399271473),(1503,3099395315889445421062),(1504,1108007568553975958),(1505,1148557009711120606),(1506,1153061709319749815),(1507,1148557008100319422),(1508,19042574141505591390339090),(1509,4685941425713019543593),(1510,968374535333134468),(1511,118209782145156),(1512,30239858483222),(1513,247725470584791078),(1514,68725651152941),(1515,563007134804648013),(1516,1824002384541089808),(1517,1071986469190107312),(1518,468430992672219143),(1519,468430992873758767),(1520,486445941273698340),(1521,11510708177673530382704159784512483238466725920772),(1522,3837386691975785865248),(1523,1135029716073300092),(1524,9445881511203122577584),(1525,184724061036560),(1526,468429892825489444),(1527,454892702778163205),(1528,37480722140567033904218156),(1529,69825297104955),(1530,8523595835),(1531,3837377684775725842509),(1532,1071984270166999255),(1533,140203236540631),(1534,544992186538844167),(1535,572024229395554336),(1536,69827377455136),(1537,108312969494662),(1538,468396903785209861),(1539,1148555359436914878),(1540,127008023158934),(1541,1148557009576755388),(1542,1148557007965880501),(1543,75866884406893704238850142),(1544,9076766462650871070886),(1545,70126220825214540153864254),(1546,4612140932571918204965),(1547,572024229395554366),(1548,69826370846779),(1549,5111771402567281864138860839272596),(1550,9445881522749001441487),(1551,1148557008100319413),(1552,932341890627543180),(1553,127008023109777),(1554,4021840617514677665836),(1555,1837529677708247086),(1556,76471494859125663271723153),(1557,2535603285634474602736541807820806),(1558,9334908288592877338781),(1559,1148553160413692070),(1560,222105241526313),(1561,69822209974304),(1562,9076843046387410460847),(1563,1148557007965823133),(1564,140204712566957),(1566,68725584339004),(1567,563005484933161020),(1568,4648863265240792809516),(1569,1148544913472413846),(1570,68723436609568),(1571,9408947493957323702462),(1572,972895731106373767),(1573,140202162692231),(1574,1148557008100057269),(1575,38386863166017186210103340),(1576,76473561164703735578198173),(1577,468430992873914404),(1578,4095636594411230838790),(1579,463926292258414633),(1580,1153061707843215536),(1581,999917878961037335),(1582,1786065),(1583,1153060608197230779),(1584,1108012515215138985),(1585,9445872513896452366510),(1586,1148554809681100897),(1587,633902378211985201893505482950),(1588,9445881518899099721900),(1589,68727664812061),(1590,1824027674583752780),(1591,1121517267924459668),(1592,1148554809748152533),(1593,4501446951832280948759),(1594,563003286044188704),(1595,1139547608681193629),(1596,1148536114828992693),(1597,1148557009912430780),(1598,563003284902903825),(1599,68725987065885),(1600,9076798001593969074199),(1601,609136625549340423124380074134),(1602,119861197504711),(1603,69827377766429),(1604,68723637747741),(1605,118211795656837),(1606,68726725247067),(1607,1108004270019068111),(1608,136903627808949),(1609,8560262142083242008711),(1610,8560262145932203794567),(1611,9187519004480523124904),(1612,70126110225840185393381574),(1613,73752444949314404689027219),(1614,1121531563521802424),(1615,9408979025203169960124),(1616,1153058410315284696),(1617,8523395679932774531204),(1618,69827377872990),(1619,77380661402830224840327313),(1620,9408974512256620175567),(1621,1153061709319676109),(1622,936844940499099788),(1623,1153061709118619823),(1624,73751264213560905539231892),(1625,7859141737249454276765),(1626,1148554810553598168),(1627,604181540181999570305777287332),(1628,8412548563055132721192),(1629,68722698330144),(1630,4021863141561068068946),(1631,3837386693622704234528),(1632,1468220762757849127),(1633,4021840609817492029444),(1634,269901155104287026273338302525),(1635,4021863141561068118101),(1636,56628540227631),(1637,463901001544548359),(1638,468430992672694351),(1639,9408902454662783434928),(1640,32988368994321),(1641,74355948497810652570968233),(1642,130300517253180),(1643,1148538315999994054),(1644,981902380739747991),(1645,110016861721360227189096492),(1646,4021840609816753848364),(1647,1035950524204638342),(1648,9187451443338951557268),(1649,9445881522748464226476),(1650,9335178535360133865692),(1651,77380661434358717813727397),(1652,9335065929974743072916),(1653,1153060609606852828),(1654,3689691126247949647876),(1655,62870636653085369849487496),(1656,9003056068993060610221),(1657,9445854496202495418552),(1658,9187550532977523703905),(1659,9003074085041173471396),(1660,1139547611433050296),(1661,9335174023513095176360),(1662,1121526065091354820),(1663,6457112614906776092808),(1664,9076770979996407218326),(1665,609136019573626447386241253544),(1666,855785096552300583),(1667,125908847091925),(1668,1121530463204860088),(1669,136904567349432),(1670,1148557009912316094),(1671,77380661294714143680905388),(1672,1031448024491663570),(1673,1153051262550024368),(1674,9335052399378812026932),(1675,7969961830873688367239),(1676,68725651120160),(1677,1153045214564909216),(1678,1153045214564901024),(1679,52232909922324),(1680,75566940623003906559590578),(1681,9003002018649834406021),(1682,9187469459386929922181),(1683,463901001544704022),(1684,544758000333941088814342766726),(1685,9187491980684071469264),(1686,69827377725469),(1687,572010484829167645),(1688,1153061707239112879),(1689,1153045214564942039),(1690,990910679572783237),(1691,141574081916109480100317377962121032441863),(1692,9335065933273747423377),(1693,9076870068535266394319),(1694,1148545463832297679),(1695,1153061709118496990),(1696,3689713644246086500356),(1697,549493036112338997),(1698,1153061707440578750),(1699,30240126771220),(1700,46732801359901),(1701,46732935602205),(1702,1031443076219551892),(1703,8523368657784919343254),(1704,70126147096801536703266948),(1705,77380587606841781669765277),(1706,1153061708313141438),(1707,140754602811582),(1708,9335178530960543547549),(1709,626467785988668793330532401328),(1710,1013431976714764448),(1711,1013430876934693021),(1712,567521729212481564),(1713,140204713099439),(1714,69823015346224),(1715,9076770979996205965462),(1716,1121518367436087446),(1717,140204444647640),(1718,9445854496202495418584),(1719,1153058410180960472),(1720,69823015346208),(1721,68723637919776),(1722,34087612186641),(1723,1076417492459208774),(1724,1121523865665339576),(1725,69827176546359),(1726,9445854496202428293336),(1727,1153058409174278328),(1728,9445881507353825247377),(1729,9076798002144061571207),(1730,1121518367436087431),(1731,1139547610493419735),(1732,7563957791726800871560),(1733,1121530463204942039),(1734,9335151507164830122148),(1735,9076770979996205637767),(1736,9445746397716005191837),(1737,69822679785494),(1738,42540427933790804631133878226473394357),(1739,633901773859782880618805395637),(1740,9445746396616225063119),(1741,69826371108919),(1742,139102651064525),(1743,1044953874698895496),(1744,118761685901447),(1746,15101255815),(1747,8302034753247350726816),(1748,2576123539907131835090955940315140),(1749,81919455436868),(1750,9445795942808658780335),(1751,9003002018649833898131),(1752,32988570296337),(1753,9445804952206936891567),(1754,1031443076219043987),(1755,9003056070092773687460),(1756,8302025743848535875744),(1757,77380661366800326631866544),(1758,1071984270166909094),(1759,8302034751047790600349),(1760,75264709168100248393285801),(1761,68726725247029),(1762,68723033915428),(1764,1148557008569802909),(1765,1153061707910340784),(1766,1153051262549876912),(1767,81917643251765),(1768,8560320693277451485382),(1769,125908511531215),(1770,1062977070777794597),(1771,9445795942808591663279),(1772,8560329700476370673800),(1773,53330475188253),(1774,70126220762165797121491079),(1775,563003285440184388),(1776,9076798003793396162710),(1777,9003074085041039106244),(1778,1044958823105200264),(1779,70126220762173494038659208),(1780,1148518522240155798),(1781,1099008066954502340),(1782,7932955736241568268438),(1783,140204712960220),(1784,1648386740299874343),(1785,1139547611433074872),(1786,8523224525002509721750),(1787,8302025743848535490655),(1788,1139547611433066680),(1789,9335178535360133562461),(1790,8449437548707872800916),(1791,30829748465705265861550086),(1792,9002857885317668872340),(1793,1031424932129874068),(1794,71637415128356456358346950),(1795,1148517422661345425),(1797,8449455565305607004329),(1798,77380587570814084632092829),(1799,1040432680737775752),(1800,8523251547150365376678),(1801,72241878047170970334658756),(1802,125359158239381),(1803,9408911461862038323398),(1804,1837528577726980174),(1805,140203236311206),(1806,38386715538020300621275180),(1807,604186074354943536044875022504),(1808,1035953266741813289),(1809,727940178971584252433408524294),(1810,1040457421293019305),(1811,1842018980395655174),(1812,563003285440069692),(1813,123709689569486),(1814,15101280465),(1815,77380587633871626241040558),(1816,563017029805056045),(1817,28110661563314022130049030),(1819,563000534983090213),(1820,563000534513369133),(1821,391858251249369095),(1822,1468229559052197894),(1823,572010484828921878),(1824,1153060608801571021),(1825,572010484829167638),(1826,105011884302430),(1827,7859137233649826865285),(1828,7932928714643804070023),(1829,70124486754712069675851909),(1830,828762948495548566),(1831,1067410293070250020),(1832,626473226745202394264494555204),(1833,140203236565207),(1834,9335097462319832539309),(1835,136351858475049),(1836,125908511531156),(1837,140204712976574),(1838,9408961009155393257656),(1839,9408961009155392864425),(1840,9261373532570748764310),(1841,631423777755100336306609701014),(1842,9408961008055076266168),(1843,572025879535558743),(1844,572024229395619895),(1845,563003285574426644),(1846,93545605664988381443473181798442994119625301590851589),(1847,1013431976379072662),(1848,1031445275242807444),(1849,563003285440184340),(1850,3763563682484472832006),(1851,1153058410180567209),(1852,77380587633871626576560285),(1853,77380587633871625771253917),(1854,7674633757517434462344),(1855,307037240588872628475169177628),(1856,1153045214430666912),(1857,4685909891720273322016),(1858,9224227824150620070045),(1859,114905475432480),(1860,9445872504003465158832),(1861,9445881518899099844731),(1862,544996034964398118),(1863,544994935452770340),(1864,463926291520102436),(1865,454893802491289620),(1866,1837521980522930254),(1867,9408979023553500029150),(1868,9445854496202495025321),(1869,633901773896676370955582980116),(1870,9187523510829667967073),(1871,1153060607526084765),(1872,1139547611432681641),(1873,2990417),(1874,33539064520742),(1875,3837386668333064380454),(1876,77078245471472032650027186),(1877,77078356151936474907336882),(1878,1153060607593193645),(1879,1139534415615705294),(1880,139103322218702),(1881,9261364533069216522436),(1882,1153045214564942037),(1883,9371702663459204046949),(1884,4649011904371877331020),(1885,73752592523266994566897812),(1886,73752592523266994566766726),(1887,140203236565158),(1889,47832447107091),(1890,563017029335531597),(1891,1918587496001439842308),(1893,14315123789751604518916),(1894,77078245480481981489201327),(1895,26296165952668867930267652),(1896,9445746397714998100125),(1897,139103590645886),(1898,68727664771117),(1899,10256777048639016419346),(1900,999917878961578119),(1901,69826371084375),(1902,572017629976780822),(1903,3763487110841554223108),(1904,38386900045993434027507756),(1905,1022438075987951764),(1906,53332622811168),(1907,119311306784854),(1908,139104932520105),(1909,83019436843090),(1910,30829305680793252013326340),(1911,8486529194685113376822),(1912,191870819483724),(1913,27203819665191653647720494),(1914,136903760986196),(1915,27203967239144242988359686),(1916,1071984268623061157),(1918,247606143699950350403966746630),(1919,633900564749441755664700391478),(1920,572017631654699070),(1921,98531217826241567279726598),(1922,1139532215585702045),(1923,139103053660317),(1924,1819487238497837088),(1925,4686035999105701290030),(1926,4058752127205888016406),(1927,999917878961954963),(1928,9445872504003733618864),(1929,619035308942742785653255938133),(1930,454892702778335252),(1931,990891432280555548),(1932,29017651170518961356374044),(1933,314474552341826793549437788213),(1934,9002857885317668872356),(1935,1918587497101152796676),(1936,1783478785128718412),(1937,1648378493358686257),(1938,562996686692458525),(1939,77078245480485829779841196),(1940,8117526774614708363397),(1941,3431477246561202905094),(1942,3763541157889266212870),(1943,463904850171043881),(1944,222855504085979446974875844612),(1945,3726656680787848798228),(1946,3837386668332997222408),(1948,609126650398519927660924878935),(1949,549493036447842323),(1950,423386199232012307),(1951,1012666387416795292665098059782),(1952,121501739794500),(1953,626473226745202399219209117778),(1954,9076653869361651949734),(1955,4685941425714160394281),(1956,299612623073587295913683378214),(1957,468429893160902701),(1958,33551012259561783922475052),(1959,224854221955118),(1960,1139547610493419704),(1961,572025875844210736),(1962,31131795439656287464644612),(1963,3763500621640436334596),(1964,37782252628212985899728942),(1965,4612091385279905505326),(1966,74960411403112167836532886),(1967,3173087706696638316548),(1968,9076653868811560468503),(1969,9408911464061128679632),(1970,68726725238869),(1971,1004372540053184550),(1972,3136189716049103593478),(1973,1013427027435659400),(1974,69827377856572),(1975,572025878663045180),(1976,2576175538225075449395465706487852),(1977,454896551270432809),(1979,572010485164728400),(1980,50583374045252),(1981,810742502202318997),(1982,68723436593188),(1983,572024229798355023),(1984,8302003224201131196573),(1985,68725584339012),(1986,468429889603969032),(1987,3837377684775725506565),(1988,4464575992130506661895),(1989,8523726907),(1990,982961267046021349965711179794),(1991,143617668984422448746939432964),(1992,68726725271643),(1993,68726724976693),(1994,4021845109568224796722),(1995,1153060608667254845),(1996,9076653868811761819798),(1997,27203708975711765798461486),(1998,108307734503444),(1999,8302034753247149424800),(2000,5719941592802475300182913255178258),(2001,1270064577169817627),(2002,12818284576),(2003,1013431976379195575),(2004,222109872152620),(2005,4464575992130507022343),(2006,982955826473883111824445194263),(2007,563017029469773901),(2008,1416238894520877100712518620396019516046483474),(2009,5132053815797784654234914101256263),(2010,9076901588234093125782),(2011,554003234286264358),(2013,240189082819664412155060797484),(2014,14647106637931078631428),(2015,76473302878739515617616004),(2016,468430992672546863),(2017,1148555359436857534),(2018,279256165937225769),(2019,25994192765705135744663556),(2020,53330475032593),(2021,53332018634781),(2022,105014568083509),(2023,98531291680769657035685929),(2024,441397847418920998),(2025,5598202568432198348782636135317525),(2026,633902377325937933076073472041),(2027,9500898103172103200294135469250187886762188251140),(2028,3837377657284981858309),(2029,252566972055261712116812529670),(2030,468412297619251205),(2032,9408979023552627589310),(2033,15053110685878018875453),(2034,463918595878076423),(2036,391859901523107847),(2037,69521425837986203972141206),(2038,140203236565190),(2039,14905212434527920979986),(2040,9335178535359395307677),(2041,1153051262348558512),(2042,1967621539725149485275082934861830),(2043,2089311044680134223620899460161575),(2044,572025878461669447),(2045,572025877991931983),(2046,37480242601799905253621788),(2047,74961961069244091842723976),(2049,98531217857769513719308294),(2050,319785261900906500),(2051,140203236532407),(2055,14610258207224705490976),(2056,1010190507854859483463891394592),(2057,626472621691947233152580427924),(2058,1148553160413683857),(2059,1153060608197394608),(2060,2089311044680208033113542966165508),(2061,727940178934492589958258294790),(2063,20771215912812273885561248037040652316),(2064,74357498236005667501957255),(2067,117270416639039205540323372),(2069,1148518522441482390),(2070,68726724984891),(2075,30226281806164425760096260),(2078,274854124593148583168899940393),(2080,14905541200598582689821),(2081,1148541615004565708),(2083,29139474292756),(2084,454892702174257172),(2085,9335079391288017813558),(2086,17531416866987303042596868),(2087,15053115190025522962517),(2088,55528894341140),(2089,8389492795),(2090,2028481148843450010019422204518406),(2092,468400752277233669),(2093,980479945325401194999694303268),(2094,15053115172981817532478),(2095,28412966877248267751669764),(2097,29140078370836),(2098,7305658333200229924999),(2099,33551454949890504450523142),(2100,3136266277794537988117),(2102,1783494178157273166),(2104,2576098779594782961546606078746642),(2106,982955827027280926587477884934),(2107,3763586205431351590988),(2108,69825297096763),(2109,30831187487404843432730630),(2111,139103590449316),(2112,2109514214635295616627473402347524),(2113,382836208453361669),(2114,243207025671061508),(2115,319785261900931076)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2752634,get4 s2752634 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2752634 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7cc2e181930f9d 0x102c248874b0146 0xc2c69b8eb9080e 0x9543e341f38636) (w 0x1f4c0b942ad8492 0x89c6ff44ff838a 0x1b64156836709fe 0x330c37b44ff9042)) (q (w 0x13fe27f85bd0cd6 0xd2c3e287cd06f1 0x7bc0f6824f06ce 0x12443a580a309fe) (w 0x34dc75c84070816 0x347c23680a103e6 0x13d455c8e6b0116 0x7b6226819908d6))) (q (q (w 0x1244124824f1025 0x7c00b8e6d0396 0x34dc55c8e6b0006 0x347c23584f508da) (w 0x113404580a10332 0x7b429b89e283df 0x22c68f846d03de 0x11340cc846b09ea)) (q (w 0x7be1a087b083db 0x37c0508d37206d 0x1e5c75c84070922 0x13d47358d1f08da) (w 0x1134045819908d6 0x95415841f383da 0x72c0e38249049e 0x1f440f9801f002e)))) (q (q (q (w 0x3ae4203840b0922 0x39ac68f846d0f2e 0x113423584f51572 0x666045819903da) (w 0xf7405d8d371fe9 0x13b42b5846b08d2 0x14bc050844d02a2 0x6643c5808b0a56)) (q (w 0x235c1c68fec83db 0x7476787990922 0x284226846b08d2 0x14c446f88d10226) (w 0x664408808b0f16 0x3afc46b41f383da 0x237c468818d032e 0x11b469b8f3e8563))) (q (q (w 0x3a543b882b11fa6 0x14ac0f681f309d2 0x44c3c5852f0a62 0x22c22688110332) (w 0xdc24841138142 0x2f7c0e241998392 0x3cb44ae81ed9fee 0x139478f8491080e)) (q (w 0x1bf436c85930c2a 0x2840458c3d0df2 0x1134234837517ae 0x27c76341f38226) (w 0x164c2c484e50cee 0x2c9a158c4c51f22 0x2ec40e2822b044e 0x15f480d434b8daa))))) (q (q (q (q (w 0x4009801b1f0e 0x7b43d844ff818e 0x1bbc30a867704ea 0x2e120f6c57d0b2e) (w 0x3f2402b457f8dde 0x64c58281c9045e 0x31c7eb87b3000a 0x1d7c3b58c310636)) (q (w 0x1f8c5d4837503e6 0x377c7358f2107a6 0x1134297852b09d6 0x44c5eb80a10116) (w 0x1d8e04e876c8ebb 0x30c420381910331 0x1da43b787b90ea2 0x281a0c8c0c71d8e))) (q (q (w 0x27c3b186d5170a 0xdd418d82b10322 0x242c2348ba903e6 0x2f5c050808b089a) (w 0x3ae20ccc75d0226 0x40ac42c41f3897a 0x17cc47a42b190d2 0x226c44a8de90c72)) (q (w 0x7140c682b1111e 0x41d23b7cc310563 0x92412a87ad00ae 0xc6c3b787610562) (w 0x165c33586f70616 0x1ce410942b186ea 0xdbc0a5876190d2 0x19dc36c86f1055a)))) (q (q (q (w 0x246c15881630b1a 0x217c06e80a30afe 0x7cc203840b0922 0x14a4050844d000a) (w 0x136c3ae8bd70116 0xab20f9c1130332 0x3e343d642ada05a 0x924156830b0de2)) (q (w 0x3e140e4858d0b26 0x1d2c01e803709ca 0x7cc75c84070922 0x2f5c050844d06ea) (w 0x66425e875d0226 0x162c2ca41f38116 0x1d8a156c57d03da 0x1e8427f42b1897a))) (q (q (w 0xbbc3bb44ff8ed6 0x139476380e30026 0x5545e4836885df 0x72452182550b16) (w 0xf401b81f10616 0x6c0b18ec70322 0x102c248891b05de 0x13fc3c4906d080e)) (q (w 0x11340f9846d0562 0x1d740898bd70142 0x7c60458199097a 0x143f181ed1e59) (w 0x15fc7ad86f683db 0xd2c0f684910146 0x2b347ed41ed8daa 0x19dc38d82750146)))))) (q (q (q (q (q (w 0x7b40b1858d1f52 0x14dc3f186d5089a 0x22c25e811317ae 0xab479641ed800a) (w 0x11b404e809f0922 0x1f8c226800503da 0x12f40898bd70a6e 0x7b604581f10332)) (q (w 0x19dc37b830b0f55 0x1d34272858d0b26 0x7b427f846d06ea 0x7c429b86d50fce) (w 0x22c2268199097a 0x7b60898bd70142 0x43c0e282270f59 0x185427290810e9a))) (q (q (w 0x1bf405d80c10b26 0xc745d58ab908d2 0x44c22681ed09f2 0x7c670e8eb883db) (w 0x3b0c24881971ce9 0x2f5c226800501be 0x22c25e811303da 0x11340f880f683e7)) (q (w 0x44c0f68bd70116 0x7c6840905a81ef 0x1d342c48615055e 0x7c63a681f084eb) (w 0x7c433583250df5 0x139413a83110b2e 0x2ec060831d182a 0x113423584690332)))) (q (q (q (w 0x9d20ccc11303da 0x7c213ac59309ca 0x19ac37b830b0636 0x8ca0f8c4e50b2e) (w 0x1034205818f0682 0x1d4c83687ad1862 0x36a43b642338e9a 0x1634157823301c2)) (q (w 0xdd413a81f102c6 0x44c0f68bd7089a 0x7cc04584bd09d6 0x3e843d441f18332) (w 0xda40aa87870efe 0x3dc20384910566 0x3f64602824904aa 0x1394339857d1d8e))) (q (q (w 0x12f427580a10b32 0x11b40f984f90116 0x1bbc0f6844d03e2 0x66437981130c2a) (w 0x162c138819081ef 0x28430a80f70036 0x13e404584bd17ae 0x7c4236819903e6)) (q (w 0x3de08981ed089a 0x2ee4185831b0321 0x7c423680f71486 0x66425e84f903e6) (w 0x2f5c050808b089a 0x406478140f78226 0x1ec20c8c00501be 0xaec0b18fcf0446))))) (q (q (q (q (w 0x13947c4849104e2 0x1d340708e3b032a 0x3c843f187db0322 0x40620c8c52f0a56) (w 0x315c7c48bf71f0e 0x656089844d0afa 0x14a44348c4d10b1 0x14a405088671a2a)) (q (w 0x666045853101ee 0x11a41ba83730321 0x664089808b089a 0x11341ba819083db) (w 0x13a40cc81130116 0x2ef45dc41f183da 0x7c423681911fb2 0x7b427487e31046))) (q (q (w 0x1134297852b0332 0x64607b81130116 0x15ba0ccc0f710cd 0x1efc42f41ed8886) (w 0x3c9c57f89d083e3 0x6640c881f083e7 0x97431e824483e3 0x2ecc4e882338366)) (q (w 0x13947c4815f10c6 0x2ec406874d1082 0x2164352901310a6 0x1614360885710be) (w 0x14dc3f187e706ea 0x219c29a846906e6 0x113423580b703e2 0x28407b81910226)))) (q (q (q (w 0x404a122c1bd0116 0x3ff4429837316f2 0x34e213ac85f0b0a 0x1f8c406884102b6) (w 0x113442f827509ee 0x3dc08985290d82 0x91425e84db0322 0x7c40de808b0a6e)) (q (w 0x7c605088570332 0x1ad43168b7110c5 0x2eca122cb6b0e52 0xd444e881f919ce) (w 0x1a94399824506b2 0x1b0442b885f10d2 0x44c04585290142 0x2dc0cc81f10322))) (q (q (w 0x9d60de844d08d6 0x14a43988c391669 0xab644888c7119a 0x1ad412283591671) (w 0x21a44318733125a 0x2840c882ad10ae 0x9d426d84bd032a 0x14a408981f10332)) (q (w 0x3cc46d441958116 0x14d4089837506e6 0xd0c5bb808b0a6e 0x2fb20ccc1f1032a) (w 0x4547fe8ecf0036 0x664234846d1f62 0x14dc1a18f4716ee 0x6440f881950a6a))))))) (q (q (q (q (q (q (w 0x44c050808b089a 0x28642a808b81ee 0x3bda07bc0650785 0x39ac13583731c76) (w 0x113443388571bbe 0x6461358e3a8227 0x187c2d241959c4e 0x7c671c8efc8333)) (q (w 0x18040bc861f0b4d 0x2bb4182882c848b 0x9d60be86a9053e 0x34c2156ccaf1671) (w 0xbbe4e882b186b2 0x30e415686890546 0x3a5a188c6a50dc2 0x1c2438586790c9e))) (q (q (w 0x254a192c5750dc2 0x257c396434b8cf2 0x218a206c68f04f6 0x389c27bc8611f56) (w 0x1cb43288e1289ff 0xdc42c5cc070aff 0x119436084890972 0x65622681948ca3)) (q (w 0xdb43a680e117a1 0x1ec2377c34116ee 0x19ec2c546fb9a32 0xd2c1b8840d0546) (w 0x38ec13887b28b17 0xdb41b4874d03fe 0x1bbc2c5833b16ee 0xf742b18f2107a6)))) (q (q (q (w 0x14bc29484890842 0x162e22684690a56 0x194223860d0795 0xdc42b581531082) (w 0x74c1e5475d88d2 0x9e41a782cb03a2 0x1d74210858b10b2 0x2dc14f834b02ea)) (q (w 0x1134234801d06e2 0x122425c80a11216 0x74e2af84650d82 0x64405e826b03e1) (w 0x219c0898857062e 0x14ac297808b10b2 0x2872089c44d1216 0x1ae4328868f19a6))) (q (q (w 0x13fc42b458b8842 0x914328868b16a6 0x10841ee83d30b16 0xd5c3ae86b906e2) (w 0x14ac29785290226 0x284485844d08d2 0x119436084890972 0x94c3f744ff8abe)) (q (w 0xdbc1b4833d0f62 0x1f8c485801d0dde 0x162e226846907ba 0x6940d6894d0afd) (w 0x10841b884890596 0x21647d286b904f2 0xf742b18f210b16 0x13fc0e9875d060a))))) (q (q (q (q (w 0x2dc295852f0a52 0x284485844d08d2 0x119436084890972 0x2ea437d41d38abe) (w 0x2164377886709ff 0xf742b18f210fc6 0x11a400e852b0a5e 0x242c16a875d089a)) (q (w 0x122425c80a1089a 0x158e2af84650d82 0x2d4c42b84f7000d 0xaac29486510d16) (w 0x16144f144f78d72 0x14bc21083dd09ee 0x1134234801d0a56 0xb7c48583570142))) (q (q (w 0x74c360855f0ac6 0x119405084b90eba 0x157c360844d0912 0x13de37784fe83a7) (w 0x124404e80e11fe9 0x15fe30a86fc8ac7 0x1ec43d186770dbe 0xcf41af81a10b72)) (q (w 0x9cc5bb8ec30682 0x1dac3d080c7000a 0x14ac2978f210fc6 0xca2c5c151003a) (w 0x164c0b8465180d6 0xdbc11183688dbf 0x162c24844ff89fe 0x370c45446ef9d9e)))) (q (q (q (w 0xd7c47c46fb911e 0x1bba3aecfaf0dfa 0x219c42c84f702a2 0x14ac2978f210fc6) (w 0x1bbe2268469003a 0xdcc433827510c1 0x26bc528427586e2 0x9e435c8d0f06ae)) (q (w 0x14a404582750dde 0x242c2268469016e 0x9d614380a103a6 0x113423483e50eb9) (w 0x1d8e337828e8ebb 0x219a3b6c2750225 0x1b4c3b7c8571446 0x1db435c83570e4e))) (q (q (w 0x9d60e9852904ea 0x21640a88ecf0eb9 0x1bbc1ee856b10ce 0x11a400e808b050e) (w 0x44e089890b089a 0x21a2377c2d50141 0x9d608986ef04ea 0xd5c0e986b91d15)) (q (w 0x44c29488690ede 0x4054420411384ea 0x218c35a84ff029a 0x1d4c37c866b0b7a) (w 0x3b3c070885f063a 0x1d441a082ba83a7 0x31c76387690082 0x16e43d987e884eb)))))) (q (q (q (q (q (w 0x3b0c33b83410b12 0x13da3b6c09f16ee 0x14ec3ae8803100e 0x7437e831d1d9e) (w 0x11a41f283cf079a 0x2740e944f7889a 0x74203840b0922 0x74e485844d08d2)) (q (w 0x3b3c248876d04e9 0x3e4461e8ed5063a 0x21640e98eb9098a 0x11a400e82870226) (w 0x21a45d4890b089a 0xa9c34985a883a7 0x5f43548607060a 0x13dc45186fd1106))) (q (q (w 0x22c0e9837307ca 0x242c05b82870226 0x74e226846906e2 0x219a13ac5ef1b6d) (w 0x17bc45241d383a6 0x101c20585a70b7a 0x57c2c98eb91146 0x30f4337866b051e)) (q (w 0x1bec18b86110df2 0x44c0458883111e 0x11340e9846906e2 0xa3c2c98efc8a77) (w 0x9ac6e183171c72 0x11a423580bd0322 0x22c29d8857089a 0x370c27b453b83a6)))) (q (q (q (w 0x44c29d83e50df6 0x11340e9846908d6 0x3bf40fe836683a7 0x16e40d044f7851e) (w 0xc1c18987b08a77 0x74e0e988668df7 0x98414f82191a25 0x183439c8d0f02ea)) (q (w 0x28413c885f10d2 0x242c05b81130a52 0x3e520e9c1d30dde 0x215c3378dc3062e) (w 0x74c234875d8ede 0x17bc431476d889a 0x102c0af85bd0b4e 0x3ae4308828f080e))) (q (q (w 0x19bc3358dc3062e 0x44c3b7885710c2 0x74c226846906e2 0x215a089c76d0142) (w 0x11a408983e51b86 0x1dba089c1d3089a 0x44e0e98113098a 0x164c0e9c7630df1)) (q (w 0x44e08988668bdf 0x15ac210860d0781 0xdc4143838d0b16 0x14bc29584b90ac6) (w 0xa1c36084890abe 0x162e29483108ac7 0x191c3228eaf1c5d 0x191635a8e9716d6))))) (q (q (q (q (w 0x217c39980b70b15 0x11a41b9856310d2 0x44c232808b0142 0x218a2c5c44d08d6) (w 0x101c205891b102a 0x29d45b547638a52 0x218c76f86b50082 0x199c32089d08edb)) (q (w 0x3ffc3bfc1df121e 0x19dc134860d0886 0xe34245876d0afa 0x14a4360848908ca) (w 0x7405b80a10d4a 0x2ec399846906e2 0x217c3b1844d08d6 0x1ccc37086448edb))) (q (q (w 0x246c6f88b108c8b 0x1d34414864510c6 0x13143b6849101c2 0x162c3b18eb90976) (w 0x158c42f8d610176 0x1bb4294808b08ca 0x28408986a5050e 0xdcc235801d10d2)) (q (w 0x1dfa262c44d08d2 0x131442c45638d4a 0x180430d85a6898b 0x5f423483710b17) (w 0x284089844d10c2 0x9a433b44c5898a 0x380452881f28c8b 0x1b8435c890b016e)))) (q (q (q (w 0x9e405086a510d2 0x44c29484c50dde 0x90e1ac824283e7 0xf4c1b982ed10c1) (w 0x14bc2958857032a 0x216423483710a52 0x215a262c44d08d6 0x15d23b1c8530186)) (q (w 0x14a43fd476d82b2 0x217c3b185190e66 0x7cc2358869098a 0x3b320f9c113089a) (w 0x3ea262c6b506b2 0x183468940fb8a52 0x2604782870a8eff 0xd3c31f89f30c46))) (q (q (w 0x1e1e1aa873110ea 0x21a408980fb03e5 0x44e3e1886681f7 0x3ec27684eb09b6) (w 0x1cc41778c0c83e7 0x1e2e0ac876085df 0x136c294885310be 0x13e4433478d81f6)) (q (w 0xbba3c6c0fb0f1a 0x3ec26d878d0a52 0x5f413a41f383e6 0xd3c66942758d52) (w 0xd3c522896a8f1b 0x5643b1435586aa 0x7ce0f988568f27 0xc9639989f30649)))))))) (q (q (q (q (q (q (q (w 0x1e5e07d84eb10bd 0x1e6612d826103f1 0x22623e1c60d03ca 0x7c3a68b771f46) (w 0x9ac0ca829308da 0x1fe43c1844d0322 0x13a4790852f1d2a 0x7cc07d84bd09da)) (q (w 0x2f8a3c1c79710be 0x1d341378291060e 0x1e5e23683750afa 0x49403780ff03f1) (w 0x1d823e2c9f30256 0x5c23e3c55f0a52 0x5643e347cd8f22 0x3ec3c184db10a6))) (q (q (w 0x1efe3df88668f8f 0x3ec3e384f90f06 0x1e2e3c588528f07 0x5c229dc53b0ced) (w 0x203c3c886770b1a 0xc7c44c87570e8a 0x11b400f830d021a 0x30c27c89590522)) (q (w 0x1e0c0c8826b0f8e 0x12f4045844d03e6 0x5f478e40fb81f6 0xd340fc41f38d52) (w 0x15f4711430d86a6 0x3ee07d8868863f 0x11a4246801d2009 0x1134473890b013a)))) (q (q (q (w 0x13b408988568f07 0x3ec3c184db09d6 0xfc7b48e6a8227 0x1e0e473844d091a) (w 0x123401f8f691215 0x24d23e3c8e7089a 0xdc479683c10f2e 0x100474a8e271326)) (q (w 0x12e42b4900f0842 0x157c23286c10912 0x1374226848d071a 0x18341e3479789d2) (w 0x1f3e4c9837100ca 0x1e5c0a988411ed2 0x122425c80a10f8e 0xe342af84650d82))) (q (q (w 0x239c226848d007e 0x44e07d81130f06 0x576226815d08d5 0x136c27584ed1e2d) (w 0x57607d885702ba 0x54c21080f71081 0x11a42b3856506e2 0x1b0424484b9089a)) (q (w 0x3de1c6855f08ca 0x40426289f30249 0x1944be83d90aaa 0xffc47088630bf6) (w 0x113405b81951d2a 0x119436084890972 0x1b8426d838d0abe 0x21043e784eb10ce))))) (q (q (q (q (w 0x13ac3cb814b02a6 0x5747e5885301ee 0x239c070848d071a 0x119405084b90226) (w 0x3ec360844d0912 0x105c39140f78abe 0x207a089c3a9082a 0x3f8c33b415d8c46)) (q (w 0x2742262c7570b1a 0x390438386690472 0x163635286210872 0x27443cc86410cc9) (w 0x1c1438383ef0656 0x1e0e35286e10c42 0xa4c1488bef0989 0x1cc40ae44c588da))) (q (q (w 0x1e5e0ba8f1c82bb 0x1460d3808300a1 0x20e2aa855d07b1 0x27ca3e3d0690919) (w 0x1c404c812b04b2 0x3f3472d42598876 0xe2c20c47cf9c36 0x84438544199742)) (q (w 0xdae5ef836a8fa7 0x239c06e894310b1 0x34400747d781f6 0x1fe642987dd8196) (w 0x21623ebc7d710ad 0x1f5e3eb88570dde 0xe3c43187391a7d 0x2cfc37e83e50fce)))) (q (q (q (w 0x41418e810b0e9a 0x11a405b824b0182 0x1134246885708d6 0x136c27c878a8ff7) (w 0x38406f87fb0f17 0x3dc42f88e70a9e 0xc423fdc0fb0fae 0x153c226846b016e)) (q (w 0x136c17743118e66 0x1fec43383111003 0x3dc42f854f10ae 0x19447788628623) (w 0x1f9c420838f088a 0x1bf427f83e5029a 0xc74085874d0ea6 0x11a412580c106e2))) (q (q (w 0x12341c680a108d6 0x17c1e2410b889a 0x37c3c5810a8497 0x217c473854f01c2) (w 0x42e07d87d701ee 0x10c430685630789 0xab4282868907b2 0x153c3c18c3905de)) (q (w 0xdc439986e1071a 0x11342358469016e 0x219c40088570142 0x113424688570216) (w 0x3dc07d885f0a9e 0x91c4ba410b8622 0x110c30686668623 0x158e07b885e89ff)))))) (q (q (q (q (q (w 0x7c37b8593206d 0xa54236866f04de 0xa3a3c5c44d0522 0x1ec23ebc31302d6) (w 0xde23fdcefd060e 0x11a43ae8dc307ca 0x1d763768287089a 0xfc18b8f690f15)) (q (w 0x218435089288f17 0x136c14884c5060a 0x158a262c86708d6 0x239c246878b0f7e) (w 0x1e2e085844d01f6 0x3dc3ae84db0ec1 0x352442981590a9e 0x389c3ea856304d6))) (q (q (w 0x1134246803f018a 0x3ec08588e70f16 0x1464121832481ef 0x37407b88670e66) (w 0x352442981590a9e 0x42c473856304d6 0x131207bc0fb0f16 0x37c07b8291062e)) (q (w 0x123401f878b04d6 0x42c07d844d11ce 0x2340aa40f78ac6 0x18e4130866081f7) (w 0xc54719410b8bea 0x3de07b88688487 0x7e2192c2791be9 0x131610f89f315c6)))) (q (q (q (w 0x17ec6fa86931465 0x1d7611381a08ac7 0x38423b0c15f1c9d 0x5d4150478b835a) (w 0x1efe0d58ba68543 0xae438a83490a75 0xc344c4453b856e 0x7a2400c33113a2)) (q (w 0x180433048038f32 0x682402c8931232 0x1f7c1ca48078456 0x104406c1a10f4a) (w 0x3b7415d85bb0456 0xd0c29b844d0922 0x2032407c08b01ee 0x297c20485bb0456))) (q (q (w 0xfc04583430e3e 0x3dc473844d091a 0xc3433c8cd2901b 0x238c15482a5148a) (w 0x3a408c27902f6 0x2056073881381da 0x207e07b853110bd 0x162433b809f04ed)) (q (w 0x119c4f18ba9140e 0x9de3f186d5003a 0x2086007881110a5 0x113413b846909f2) (w 0x2082414c5370a6a 0x3ebc05088291572 0x3b407380f70daa 0x20a642c86ef10b2))))) (q (q (q (q (w 0x16642ca801b02dd 0x5be43088630afa 0x14d4045844d04ee 0x1e6c36a8faf0a6e) (w 0xc9470180f7209e 0x258213bc0a10dde 0x26c52288210696 0x5641c88757161e)) (q (w 0x2184429886306ea 0x2ae41928e0304f2 0x14a4050827708da 0x1134248904f103e) (w 0x2164377882901ee 0x2086073800e84ef 0x274418687bf1312 0x1a945a68e0114a2))) (q (q (w 0x21e2414c27910ce 0x20a2416c8d7130e 0x28413b88590dde 0x218c5fe831e84ef) (w 0x413c3d3831f90c2 0x380c24580f70116 0x1bbc13b80dd064a 0x1bbc41480a110b2)) (q (w 0x359213bc0a110b2 0x16742d786f31e46 0x35920b7c86102de 0x1b5418d86f70402) (w 0x23e6318901e91df 0x9a410f8a45054d 0x1fb415786771dc2 0x1614354817d11f2)))) (q (q (q (w 0x6c234885302de 0x22c226801d0182 0x1e6c59385310142 0xd0c5bb904f0eae) (w 0x1f8c417880f01c2 0x14dc29a86d51f5e 0x5be07b827711de 0x16a43f6c58110c5)) (q (w 0x23e4354817d0c0e 0x2ae41b8837510c2 0x23bc0b7890b08da 0x3ebc593904f0eae) (w 0x14c4050844d0daa 0x3dc1a18b770a6e 0x5be13b880f01c2 0x20be430817d20fd))) (q (q (w 0x743ab83d306e6 0x1441ad48ef86e2 0x3c042839b00be 0x49408080fd07b2) (w 0x56419983db0022 0x3cac4298ffd1d9e 0x1134477846909b6 0x14c429480a10e22)) (q (w 0xaac40f85370a6a 0x38406e834316ee 0x203c0b7886701ee 0xdd4417405184ee) (w 0xdc41f183d30eae 0x219c028890b08da 0x2ddc40780e102de 0x28422682770686))))))) (q (q (q (q (q (q (w 0x14607b85370a6a 0xc341678a450541 0x6ac0768159161e 0x214c13c86ef0f7e) (w 0x2ae442f88590ff2 0x3dc05b85310a52 0x27440d287c282df 0x5ec0118b5f0656)) (q (w 0x9e43ab809b01b6 0x36a13bc6a510b2 0x6b42fd80a71c96 0x9dc1e942a18ac6) (w 0x1f0e40081f284ef 0xdd406d8861014e 0x218a400c4650022 0x14d413b82a10722))) (q (q (w 0x12441c688590a6e 0x2164400844d08ca 0x37d43e1831e8543 0x1bbc15080dd0916) (w 0x22c42c886704f2 0x14dc29a87e30f4a 0x5bc7fe810501ee 0x14d448583e30a62)) (q (w 0x113405b846d0a6e 0x1c4c639416f81ee 0x160443185bd0b82 0x1aa40be85a90af6) (w 0x1d5c1ba88610c0e 0x203c5bb848b01c2 0xf8c1e9816f0686 0x2dc485846d06e2)))) (q (q (q (w 0x14d4050844d00a2 0x30aa028c0f70a6e 0x38c1a2877520da 0xfc5fa86d511ca) (w 0x3dc473844d091a 0x239c226846d013a 0x218c377832482df 0x10240b742a190b2)) (q (w 0x3dc226848d194a 0x11b405b882882df 0x15f45fb431f889a 0x2164377831e8e27) (w 0x5be028816f0142 0xc7e04e84671855 0x16dc33b80a320e1 0xc7c48584e31e5a))) (q (q (w 0x32947d783450812 0xfc5fa86d511ca 0x3dc473844d091a 0xfc00e9084863f) (w 0x5bc473844d091a 0x20a405047c380a2 0x21640b78051063e 0x200419981f2901f)) (q (w 0x21641ba886710c2 0xc7c82f80a1101e 0x20060b7805111ce 0x1bbc0be858b1151) (w 0x417c1ba88011972 0xdc447380a10116 0x20060b78051063e 0x19dc7f886db04ed))))) (q (q (q (q (w 0x9e460786a50afa 0x20a41c7882f10b2 0x216443382a10dde 0x200400180a310be) (w 0xfc06e80a108ca 0xdc4473844d091a 0x242c1f18051063e 0x9de0b780f70f86)) (q (w 0x9e478986ef181d 0xe3447380dd10b2 0x157c25c844d091a 0x9dc23286c10912) (w 0x5bc1b887c31216 0x14440680f700a2 0x564109405190ae 0x5be143876310be))) (q (q (w 0x3ffc4318c031bcd 0x3c1c6839100c6 0x122406e80e70922 0x218a13bc60d006a) (w 0xa861c683910ac6 0x37d41da827f1005 0xc7e30681ad0ac6 0x185c3398207051d)) (q (w 0x218c25ccfab17ba 0x9dc1508491063e 0x113423284430ae2 0x19540f242778d82) (w 0x218c7ff85d11806 0x3c1c6839100c6 0x37416280e70922 0xa8630680350912)))) (q (q (q (w 0x185418fcfa9164d 0x38942e888610c5a 0xe341c88863035a 0x1c6c79183668ac7) (w 0xb4c78586448cab 0x6b432a833b068a 0xc5c36a88630d7a 0xa842b184910972)) (q (w 0x1bdc0b782770c1a 0x1b042268465062e 0x209c36a85310a52 0x14dc3f188230f76) (w 0xa1c3b181590a6a 0x11b400380f700a2 0x14d4028844d09ea 0x5ba003c4db01ee))) (q (q (w 0x11b4433816f8e7e 0x14c42948051089a 0x11a400384db01ee 0x3dc298844d10be) (w 0x7e2003c0a110b2 0xd9a050c30d1452 0x3ea477082779762 0x81c30b42a1a0a2)) (q (w 0xc5c37b82950b26 0x1f8c411805108ce 0x14d429b86d51f5e 0x1b7a25cc00701ee) (w 0x1bdc14a8207003e 0x12e43b74563862e 0x3dc36a86ed050e 0xa841bc44b980a2)))))) (q (q (q (q (q (w 0xa54337826d003e 0x119c02883151a92 0xf8c3dc87cb0fc6 0x3ff407b85350a6e) (w 0x14dc29a853107c6 0x12e400382a181ee 0x1d8c28c816e800f 0x1c42f88671216)) (q (w 0x14a402882870972 0x41b2003c0f70a62 0x11a405e80c50e9a 0x1e542b1416f88da) (w 0x5bc36a846720da 0x123401f8ca50812 0x3144e044b9889a 0x11ac7189079017a))) (q (q (w 0xfc11784b91392 0x2394473848d194a 0x3dc045844d0daa 0x11b225cc00700a2) (w 0x14422688e70f8e 0x260447f4563800e 0x1cfc0ac83050426 0x136c43388531c66)) (q (w 0x90a109c03f0abe 0x12340288213007e 0x12e400388e7089a 0x2b3438f42138ac6) (w 0xc4c71942439f52 0xe3c1f187e30486 0xd7c7194243807e 0x100420485690e3e)))) (q (q (q (w 0x217c26e82431e5a 0x123401f83e317ea 0x84c02888e7089a 0x84e07b80070ac6) (w 0x11ac00387c711cd 0x1e0288213089a 0x1f7c33b85b90729 0xae415b87a50e2a)) (q (w 0x84e29b848b0a76 0x2e7411480fb06d9 0xc4c3fd42298686 0x684389824389ee) (w 0x1d6c3cf80590452 0x1d4c1ef83eb0f12 0x3ff43a687450e92 0x2824236816f018a))) (q (q (w 0x5be1358d490686 0x5bc1508f1b1c65 0x124406f85370a6a 0x3dc13581910426) (w 0x1c22680510116 0x27c4403871e82df 0x3dc298816e8343 0x90a0b7c007101a)) (q (w 0xf7413583430452 0xf4c02c837307ce 0x22c29885350a6e 0x654061846901ee) (w 0x1d6c3a687890ea6 0x2f40c880c50e8a 0x1c226816f08d6 0x1e003880d00a2))))) (q (q (q (q (w 0x2944522830d19a5 0x9e4359869f0546 0xd2c18682d080a3 0x2c3c522829f02ea) (w 0x225a045c811102a 0x14a40ac808b1652 0x2b02045c007016e 0x1acc34f80f78c1e)) (q (w 0x1c045876310ca 0x3da045c53110be 0x2bc181416f8d66 0x19ec0ba800f03f2) (w 0x2914700829f11c6 0x3e6416581a50356 0x9e446e86b906aa 0x8a625b89308427))) (q (q (w 0x1c9a109c0510425 0x1c44b867b0e6a 0x183c39a8efe8487 0xd5c35982ab0486) (w 0x84c00388971136 0x343a109c529000e 0x1a7c52888690e6a 0x2dc003827910ca)) (q (w 0x22c10987630a52 0x1c432408b816e 0x27e406e88e68427 0x2dc10986b30d3e) (w 0x3a045c8570116 0x90e2c186970162 0x1e5a150c4eb1505 0xd561a9830d148a)))) (q (q (q (w 0x14406580d11025 0xd5452c40518426 0x146109869f00a2 0x1a7c13c8a510619) (w 0x253412143558426 0x2c7416581a5035a 0x279c151817b06aa 0x1a7c35982791c06)) (q (w 0x78418642438426 0x19740f541e1858e 0xf5c3078e770752 0x12242c1869719b2) (w 0x196c2e542c78d66 0x26aa1aac6050b4e 0xb1c17b83390c1e 0x1a7c13c846506aa))) (q (q (w 0x34bc07b88ca858f 0x274416340f790fa 0x78416581a5035a 0x1f240bd8023005e) (w 0x90c05380db0012 0x84c359827908ca 0x2acc429402f80a2 0x78435980f683c3)) (q (w 0x2b4581869681ef 0x7cc06d81750b06 0x3dc4e887c914aa 0xbc1928b0113f2) (w 0x1a7c359827908ca 0x237a06dc0510426 0x3de226887f157e 0x78615189d11551))))))))) (q (q (q (q (q (q (q (q (w 0x2c044e8835701ed 0x3a07bca590d66 0x5d42c181f91632 0x3dc3e48a5503e6) (w 0x2c0416781ab03c2 0x36c017832514b2 0x84c359869f00a2 0x39e2017c2790116)) (q (w 0xbc42b40518e7a 0x22e0bc8a5a805f 0xbc16c82d5112d 0x18f42e7402f800e) (w 0x96c0d381e881b7 0x96c321866481ef 0xf62121c9d10e06 0x155439442c78aaa))) (q (q (w 0xd5630385a48673 0x33aa02dc05b1749 0x186c1aa43df8e7e 0xf9e31481f886ab) (w 0x7e21f5c2370291 0x17ec6ee44b994b6 0x382c57584b88a77 0x79c0f5823513a2)) (q (w 0x158e3058d788973 0x3b7a25cc17d0971 0x182c7a845b98082 0x196e3578dc08c8b) (w 0x216232ecb290425 0x219c01786df955a 0x14ea017c65d10be 0x87c0fc453b80be)))) (q (q (q (w 0x21a43568e5e8ddf 0xbe109869f005e 0x214c199834b1d41 0x92a389c0b71a5e) (w 0xf643fc839b085a 0x31dc74f834b0716 0x238c307873b1d42 0x119469788530666)) (q (w 0x1ab4397898e8497 0xbc12588690e2b 0x1974109860f10be 0x1dbe1a288e48cbb) (w 0x1e2670783b518c1 0xa8c14f827b12a1 0x1e5e1ba846c8f2b 0x124a02dc25f00b5))) (q (q (w 0x14c4472425f871e 0x1f1e2ea88688f87 0x298a3e4c73d0451 0x1fe40a6885f0a62) (w 0x21a400788411682 0x18c03287c91003 0xbc25c871500be 0xbe109860f0cba)) (q (w 0x141c32ec51707b1 0xbe01788569007 0x15fa403c6991315 0x1924396457f8636) (w 0xbc16d88648c93 0x1cdc363402f800e 0x14646c8480d8d5a 0x204630586c6901f))))) (q (q (q (q (w 0x215a40fcc691671 0x14dc246402f805e 0x10c41214829871e 0x18741be85a68487) (w 0x225e1a88798905f 0x27cc3cc86411009 0x9da402c6ed065a 0xdc45bc4277868a)) (q (w 0xf2c20783a891c7 0x18b42e8440f878e 0x23e63a0821291df 0x181c0bf83830b4d) (w 0x246600f8b66921f 0x24b633c86850b51 0x38a414785931b85 0x24d613584eb062e))) (q (q (w 0x16e24a1c1530851 0x124447382b9080e 0xe440f845b9889a 0x7c24a6c44d0922) (w 0x13ac51241f181c2 0x23e647c885e92a3 0x254e017895113b1 0x23e249ac93510b1)) (q (w 0x3a47cc21312a6 0x23e443349539596 0x257e11a81ba91f3 0x258627a84e312b9) (w 0xb4a4b5d0030ac9 0x10e4334497d86a6 0x15e42a1865c9317 0x110c56b85798aee)))) (q (q (q (w 0x1134591892110a6 0x19762af802f000e 0x19724abc4b712ad 0x12dc68d465d91f2) (w 0x344a4d7c54f1357 0x56442949d99c0a 0x1974017844d1646 0x14c1c683c48cbb)) (q (w 0x197632e886693bb 0x239a511c54f1b21 0x24cc39380dd0a52 0x21a4340867b06ae) (w 0x24c474c892112a2 0x23e401780070c1e 0x23e610986b305b2 0x24c6017893510bd))) (q (q (w 0x253249ac69b0d91 0xc5c54580bd04d6 0x2a2c05e886303e2 0x217c275885904d6) (w 0x24c40178317037a 0x21a42c085c683e3 0x217c42c8aad10c2 0x1974109893103e2)) (q (w 0x214a0f8c86711f2 0xed40f4465d89f2 0x26f247cc1ad1466 0x26ba498c391071e) (w 0xe34477494d82b2 0x40dc00f846c91df 0x1df43c849af8526 0xc1c0b884dd01f2)))))) (q (q (q (q (q (w 0xc06f80a50626 0x26bc148829308d6 0x2962268a0b04d6 0x248a07cc081012d) (w 0x20a40d044dd871a 0x11347bc8e950343 0x1e7c7138343037a 0x31472180e10e92)) (q (w 0xf4a3bec02f017a 0xbc0de844d0342 0xd0c3be8373132a 0x3143a987a51c4e) (w 0x9620d0c02f017a 0x390404142598a42 0x1df63708d3f0c72 0xd520f7c33d03dd))) (q (q (w 0x20a635083df0d16 0x26f667586d3128d 0xcb44f987991bad 0x317c3cc8dcc865b) (w 0xcb6300861b065a 0x7e2514c9ad0619 0xb4c349827f01b6 0x38b2521c6bd061a)) (q (w 0xf7e1ef8a4f0dc6 0x189c1be8eb30e09 0x1cec0f84a4f8d42 0x203c4294ab98426) (w 0x14a4298892110be 0x30c55c81f1000e 0x5644ab480f805e 0x217c42989578a32)))) (q (q (q (w 0x30c55c821303e2 0x3c1c4de4ac1805e 0x684430832d865a 0x3ba442c8e4301c2) (w 0x2ae410981f110a6 0x2b04407802f0186 0x5646a488528343 0xe2a407c5291356)) (q (w 0x76c0ef83551d12 0x110c5a280270782 0x1a1440784dd137b 0x182c32286c704d6) (w 0x3ba442f892110b2 0x1a64017800708ca 0x13760f882131572 0x84c560cee910b1))) (q (q (w 0x14c482e4acb83e2 0x264c1b989e90eae 0x9ac22689af0f2e 0x390c06f80e10686) (w 0x68401784dd1596 0x1e5e4f9870889bb 0x21fa565cba31c5d 0x24844084acf8186)) (q (w 0x1c43486ad1023 0x13744344ae38d32 0x2bb62ae8b3895d7 0x1c243838f070c46) (w 0x2c3e3708caf13e6 0x2bb258cc6990d5a 0x1c243838f070c52 0x293a576c6e113e6))))) (q (q (q (q (w 0x15542ae83d91e0e 0x1a6457683591a1a 0x2c644294a4f8d5a 0x11345718a0b15d6) (w 0x137455c821303e2 0x183c403402f805e 0x5942d641f190fe 0x84e0708fe482cb)) (q (w 0x137638586111065 0x165a2d6c3431e5d 0x2daa55cc57d02ce 0x2b8e37087250836) (w 0xa52575c5f70d9d 0x18b467a4aed860a 0xa544c8882a9633 0x1b3e30186ce9057))) (q (q (w 0x7e24c8c63b0ba1 0x19473e4b4194ae 0x2d4e5948890969b 0x197a5b3c63b0ccd) (w 0x13241ec4b798c76 0x2e96070848e970b 0x389c76f83cd20b9 0x3efc2d44bab818a)) (q (w 0x16a25dcc6a10b46 0x1f825dec383030a 0x1134235896b1c4e 0x21ac28c888692d7) (w 0x23125e8c2510bc2 0x36325efc8870bc2 0x3adc4694be38d42 0x191e32385ce97ef)))) (q (q (q (w 0x3d5a5fec5e110c1 0x159404e80c1007e 0x113423589e911ce 0x2262602c4ed0a62) (w 0x11ac4d78291021a 0x436135844d0186 0x2b9426d868b13f9 0x2266350861b12b6)) (q (w 0x2d024d7c26915b5 0x27f635e82d30366 0x264a5a0c443202d 0x1c60ac9590b22) (w 0x30ee31e84fe9857 0x2642634c4db022d 0x188c08549918732 0x7e451c86468217))) (q (q (w 0xdf44f646478d6a 0x2d9e2168b6693db 0x2e1a639c2dd19e5 0x18f431d81f91e0e) (w 0x3c1c3458e9c9973 0x338a669c70b0e0e 0x21a463d86390c46 0xb044fe4cd998e6)) (q (w 0x1c247838991058a 0x32e467a868b0d26 0x217c697885319e6 0x334a4fec6af15d6) (w 0x34bc42989fd0c46 0x1abc5758c7310be 0x1df446e49fd90ca 0xf623bec9fd19b2))))))) (q (q (q (q (q (q (w 0x188c0fc49fd8c76 0x1b9461a870b1973 0x7e2669c7090d16 0x2eac4f44cd986a2) (w 0x14c45d2834308d6 0x2e9672180df089a 0x386a3bec5f30ef9 0x338c10782c10762)) (q (w 0x17425d5c6391cb6 0x27cc31e81b3141e 0x2eac4348d2f10a6 0x33cc6b68c731242) (w 0x1982507c5f3089a 0x2af25d5c623041a 0x283c4324abd84ba 0x1a2c61a477d8efa))) (q (q (w 0x283e35e870d18a2 0x1df63be873b10c9 0x2192639c63b1a75 0x8d43304ce78d32) (w 0x1df6673877c99e7 0x358c673ce8503f1 0x1acc687c6e106ae 0x1a5a63dcc7b0c46)) (q (w 0x13242658d0d057a 0x1c2463d8c9f0a46 0x1acc36488690dc2 0x1cec34c858308ca) (w 0xb7440342bd8abe 0xaf4403c8690997 0x2e8e5d18708857b 0x1a6435989210d8d)))) (q (q (q (w 0x233416e8b2898f7 0x182415e8c7b0996 0x210215ec73b0efa 0x159c0fc815304c6) (w 0x197c33486e50c86 0x10b42cb86110e0e 0x3c1c2ee857d02ce 0x136c431886110a6)) (q (w 0x34bc298873b0d32 0xb4c11f8a028997 0x2f82501c1f9061a 0x31ee4318be18bba) (w 0xf6406e842d1405 0x1a3c37186e51c86 0x1c2c38486230c42 0x1cec35986990996))) (q (q (w 0x1cec34c86c71242 0xaf43be86090d66 0x280e2d688628997 0x2e944524c9f90b2) (w 0x228a5d2c16717c2 0x136c5d288cf120a 0x1a6438387090c22 0xb743644ba58e76)) (q (w 0x1a645d286831a1b 0x14443c4ba58e76 0x2ae2028c699118e 0x11ac06180510bba) (w 0x1c1c384861109b6 0x942028c73b0d32 0x1c2402888a31a96 0x18245d28d0d0d06))))) (q (q (q (q (w 0x1a643be844d0996 0x1b22028c2bd0e76 0x1a6415586b31396 0x223a265c6090e76) (w 0x2d4a364c4cb120a 0x225426586c905ba 0x1463be82bd00a2 0x3a6c3b18b0f10d1)) (q (w 0x338a15ec44d0e06 0x184463d44cb8c82 0xaf438246c982ce 0xaf43708868857b) (w 0x1cec34c88610d92 0xcd426542bd8d66 0x248465044cb93e6 0x1443be82bc8d93))) (q (q (w 0x2ae6321865e857b 0x18443828f07085a 0x34bc429816717c2 0x2e9611f8cf296a7) (w 0x2104223825d1741 0x159c007814b02a6 0x2e9416980ed01ce 0x1bfc4dd89f508ce)) (q (w 0xcd41868b530d1e 0x218c42985dd13e6 0x14c4359873b0d32 0x218430483051a5e) (w 0x1df435982bd0d92 0x146028873b0d32 0x14464f8609100d 0x1c9a028c8570efa)))) (q (q (q (w 0x338c1a7863f170a 0x250438486230c42 0xaf635c87310dc2 0x15a364c0831789) (w 0xc34682405782a6 0x14443246ff838a 0xedc105866880a3 0x16921dbce1f0b4a)) (q (w 0x1a145728e1f0422 0x1cec30d86a10d06 0xedc3a7477d8bfa 0x136c48543b78bfa) (w 0x27ca403c05119f6 0x1a2c32f8ae50c86 0x1d8c78383b7085a 0x1b1c67d861b100e))) (q (q (w 0x17f4350873b0efa 0x32bc4f9405180a2 0x186c35086e11282 0x387c10585a48efb) (w 0x1460288864900f 0x1c324ddcab907b1 0x23ba286c6e30a1a 0x14442a4b53831a)) (q (w 0x1c6419f8acc80a3 0xd444974b858e3a 0x24a628c8928925f 0x1a2c3728c3503f1) (w 0x327e186814898f7 0x21da650c5e919ed 0x2baa679c8c51416 0x10ac6cc4aeb8d5e)))))) (q (q (q (q (q (w 0x33ee186880899ef 0x1bea682c4230ad1 0x1b941f34d0d8ea6 0x18a41868ce687cf) (w 0x14843824ce78e1a 0x59414745218c4e 0x346e19d8f2e9a2b 0x27cc38483e70e15)) (q (w 0xcde179833687cf 0x296a4bec1b312f9 0xa3a3e9c6290fa6 0x1af44be4a5b82c2) (w 0x2cc26b846292fb 0x2ce13f89fb0606 0x391a13fc4ab158d 0x1bc47f1430384f2))) (q (q (w 0xc9616a832488c7 0x264226bc5ff105d 0x1a6c6be46f18be6 0x26463998c1c905f) (w 0x354a4fac5dd13e9 0x1cfc74449fb8d52 0x30760ac8f80958f 0xd52367c69b0d9d)) (q (w 0x1d044d543558d42 0x2ef63548bbc9357 0x30d25a0c73f1681 0x17cc6394c358d7a) (w 0x1486350852098e7 0x2fc260fc55b183d 0x177c79a4bf18402 0x34de35c8f269a63)))) (q (q (q (w 0x1e0a641c6bb1905 0x1d044a647838e62 0x132e39884ca929b 0x3af21f3c6a107cd) (w 0x1a242064d398d56 0x20463608810881b 0x1df247cc5fb11f1 0x2d046ad477d8e62)) (q (w 0x354e0cd8ea69a77 0x962607c68f181d 0x1cc4402425980ca 0x90e39f8242900b) (w 0x293a587c731161d 0x1a6c1db4a4f8c06 0x339e3508ce6876f 0x258a4dec73f1379))) (q (q (w 0x3da4b1c6a50666 0x7e424083bd0776 0x2410a818904f6 0x1a5424285a11a52) (w 0x147c151868f0e1a 0xccc06a829f0d4a 0xa7e39e894e81ef 0x16a0ecc9fb03b1)) (q (w 0xc8c792405b82ae 0xef619988048777 0x339a2d0c72f149d 0x18344de480593e6) (w 0x27ee3578df8937b 0x293e34c873d15d5 0x202e5b5880b1c5d 0xb5c575c6091be5))))) (q (q (q (q (w 0x2032673c0510d66 0x25cc4294d298c12 0x1cbc48584db09da 0x2484694490b8dc2) (w 0x21a434c890b10be 0xd44631490b80a2 0x356e37083591a53 0x15ba5d1c44d1745)) (q (w 0x26ea6b0ccf711fa 0x26ee6b085050e06 0x1a0c2c68ba313a2 0x36525d1c4430d8e) (w 0x1a0c3428d618c36 0x35e630186cf1afe 0x1b8c6bec37d07b1 0x186c6b08c7319fa))) (q (q (w 0x1abc34c873b19f2 0x7e267cc5810bee 0x33f6334865f0472 0x1cec63b8e9f07b1) (w 0xdd43ab8e9507fe 0x34bc235846d10a6 0x33e44304757889a 0x390c07080df0eae)) (q (w 0x1c723abca4f10be 0x58c3a987b105d2 0x18441b3859702d2 0x18c454e865f048e) (w 0x38406f8b710c5a 0x1cec1a185311c86 0x10b442f85dd0afa 0x3a7c431886107b2)))) (q (q (q (w 0xba6304873b18ee 0x12dc4cf86830d8d 0x182439d869905d2 0x150c282856e85d3) (w 0x24845d1885e933f 0x1a6417488531a5e 0x21643ab873b0c12 0xba6028890b19ce)) (q (w 0x1a2c2168e5519f9 0x3a7c3838c5f07b2 0x182434c833318ee 0x365a3abc61b0e76) (w 0x1d5c4298d2f1242 0x1a6439d860905d2 0xba642a80511216 0x282c3568b0f10a5))) (q (q (w 0x113442b886910be 0x1ab440847578d32 0x1d5c2af873d10d2 0x32e23abc2e90d32) (w 0x27cc384870b0dca 0x242e56082e88dcb 0xcb6430873b0659 0x6f40178c150149)) (q (w 0x26f2505ce4301c2 0x203c2328923071a 0x217c39e88110d0a 0x1914505826b0d32) (w 0x1d5c4858a0b1242 0x25ca3abc85705d2 0x1d1c23581f109b6 0x1bb4525898f0d06)))))))) (q (q (q (q (q (q (w 0x1c5416d87c9119a 0xba43078757089a 0x92e16d824a83e3 0x19402f80631001) (w 0x183c38a824b0972 0x1912125c55f05b6 0xb6c0f8824b1242 0x21620f8c2e90eae)) (q (w 0x384c32f424b85b2 0xba65f083710c22 0x219225cc4431375 0x225c39441f183e2) (w 0x1b92322c63f1b96 0x1a2c38647478562 0xdc4759870c8eaf 0x2c4c133480189b6))) (q (q (w 0x99e1cc8b67041e 0x2b940fc868b1ca9 0x197c11c89d118be 0xc3457a80a0901f) (w 0x29cc6948e5a9023 0x250244bc7310dc2 0x4040a2490b972e 0x2d9c11a81b69247)) (q (w 0x2d024b9c5f30de2 0x544429480f901e 0x244b983d8931f 0x25cc02283c49377) (w 0x26ec1c583990de2 0x3a4443149bb885a 0xf641ba81691376 0x41463b8e9f1d8e)))) (q (q (q (w 0x182439d828708ca 0x214a4ddc86110aa 0x2744dd8a0b9a5e 0x218a4ddce4301c2) (w 0x21a44dd8cf9120a 0x217c14389cb10aa 0x26ee0a88d70920b 0x216442f886910a6)) (q (w 0x2bac36183050666 0x1446738905016e 0xc41e546c383e2 0x5a47484905804a) (w 0x34bc7638a4b86ea 0x1a0c3428d6110c2 0x1b446b686c710c6 0xa1c34c873b0c12))) (q (q (w 0x216472180e1013a 0x339c42f885510d2 0x21940f886c300a2 0x1ab46b18b728d87) (w 0x148c6064a739872 0x163415689d10aaa 0x182461c872f0dc2 0x119453986ad1ac6)) (q (w 0xab643286c300a2 0x19262ae83590c91 0x148c11b84c90e51 0x186c2ff858d0cc2) (w 0x27443208dc919d6 0x148e39886e115ca 0x1a0c15387610e0d 0x12e44e846618d12))))) (q (q (q (q (w 0x1b1c341858d0cc2 0x248439e86090d32 0x218443185dd0afa 0x7c405b8855149e) (w 0x12e602882ad0abe 0xab434c873d1af1 0x226a028c4b900a2 0x30c43c42ad959e)) (q (w 0x14443244b9912a 0xd6e1f5835a80a3 0x2c3a1b2c31906c9 0x1ab40f887630d32) (w 0x111c5a643eb90d2 0x19860a983688b1b 0x55c03282590831 0x19844208259888e))) (q (q (w 0x332437d8d65048e 0x119424485e70b5e 0xd0c3b181bd016e 0x206c13580510342) (w 0x215c06287531c4e 0x2164721809d01c2 0x1443078e9903e2 0x217c1f5873b0d32)) (q (w 0xfae39d8d6e8343 0x7c43b1832d00a1 0xe442e2432d8a62 0x2b0220cc74b007a) (w 0x1d8c2d08869065a 0x684028858503e2 0x255c3b141a190be 0x6860f881a10e7a)))) (q (q (q (w 0xb6c42f871310d1 0x684307871503e2 0x68416d87c900a2 0x7a2028c86500a2) (w 0xcac4e88799034a 0x1e520d0c6a51c02 0x3bb450441f193a2 0x7e40c0800e865b)) (q (w 0x4b4169897d036a 0x4ac09880fd01fe 0x1cac35e82790252 0x74843848e8263) (w 0x11ac234853113d2 0x113409884db17a2 0x41402882ab000e 0x1a941998bb30666))) (q (q (w 0x283a098c0510d82 0x16040c185a314de 0x176422681310c36 0x1a941998bb3000e) (w 0x222a098c0510d82 0x168671088890bb6 0x11344c9880108d5 0x171602880070bb2)) (q (w 0x179e44385df118d 0x2154330c5df10c5 0x14400381310d87 0x21ac2f088768263) (w 0x1c1e0038bdf1a5e 0x168c14b8c7b1e85 0x1af42c08ca11caa 0x21e2389c61b0d4a)))))) (q (q (q (q (w 0x179c697886b0bbe 0x113409887070e26 0x1b0417082e30bb2 0x1682098c051000e) (w 0x30e41a78e5b0a46 0x1c1e5fe88548b43 0xa64383861b0b89 0x16844348131016e)) (q (w 0xb8c35282e1000e 0x4c623280510d82 0xe3411b8f6114ed 0x6cc31e85d10cce) (w 0xb8635e80070bb2 0x16860288707000d 0x1c4e44685df11b1 0x168430d8443101d))) (q (q (w 0xb8c00385d90e7e 0x4c609880510d82 0x1c7c7b4835f147d 0x100420485690e32) (w 0x14c424789e9007e 0x41ec4b54715889a 0x1cbe226848f007e 0x113429889e90e2a)) (q (w 0x297c5a9871e8ec3 0xf623cac53113d2 0xab44c947c9933e 0x31cc4f683d90a1a) (w 0x387c10885a306e2 0x160402880070bb2 0x2006350861b1942 0x1a8463989ed07b1)))) (q (q (w 0x31cc1ec480f8b02 0x221e34186e31037 0x222630d86a11ca1 0x110c4e886410cbd) (w 0x1b84398852315ca 0x419c2e249578c36 0xccc38f86d31112 0x21e41a1894701be)) (w 0x34bc30d86a1114a 0x14c424789e9007e 0x96b889a 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,66527433515093),(16,515044718053547161499015979150),(19,1044953874766020741),(21,98967322140813),(23,92915712581717),(40,139096274690133),(43,9740317738225044078596),(45,779215654804922503),(60,53332622876701),(65,17114587340),(69,9335097462319832473769),(80,67102135280663800793243798),(82,2028481147030061177005889980366854),(84,108312298430598),(89,41543324348218522390642658449754120375),(109,9076843046387410395302),(123,1139527816062607517),(124,7674777876553801015432),(125,5841571674519511303467430418939912),(129,8080475631340185878675),(131,8117378109642684268596),(133,9445881522747994382505),(134,30226355606670763282898950),(135,34088081924117),(137,633902378359595182179548192902),(138,51131451678741),(139,77380587539282838314983444),(145,8228238735114278961292),(152,1139512421825306709),(153,8228238752157111845004),(157,563003285842878496),(174,77078356043826441867206806),(178,314454301432251563378183651334),(183,9187577550723842760873),(200,391858251249393671),(202,15089828512194930057237),(204,9003056068993060544676),(206,468430991934283783),(207,17531416839961858464342022),(208,626467784365166144965158535304),(233,563000534983155748),(234,833265998501306502),(236,1153060607123431581),(238,31435871794153345201283110),(240,604172472168369241219746988180),(246,1153045214564942040),(247,222105577119788),(248,76473560930495114478166164),(249,1031427681043259561),(251,103915929854108),(263,1153052362061512877),(265,463918595878346759),(276,1153058408905506985),(278,990910679573176468),(281,127005875363985),(289,76472860120867794385805481),(290,125907236135081),(293,136901614182454),(296,9335079443514820132892),(300,344404307601386261768401205635286740140177),(303,463922444504784918),(307,5192886188119748402865374636654760),(314,1040457421158785193),(315,69827176136751),(319,127008694296791),(322,1121523314164293729),(335,1139547610023633080),(336,4686035998007800537120),(340,828761848849604741),(342,9371756723147742289941),(343,563003834994483255),(344,140754602934447),(350,1148557009576493239),(351,201766424133708),(355,140202699505868),(356,855785096552431766),(360,9076653869361651949718),(368,5192868849703872404246143565488213),(372,348487696004407812768870949045118603436068),(373,14905252968024146075666),(374,1148557008570138820),(375,1148557008100360373),(380,4095636601008770613294),(383,9076897086833086128283),(384,192970331111500),(385,959367338091946117),(390,12819292332),(392,12819243040),(399,1819524076835553324),(402,1040432131384615062),(403,1040455223477846212),(406,2576118576056461943177918998953988),(411,860291444757594268),(412,1153061708313092286),(421,1112492474403037332),(423,140200551833772),(426,1139536614974103716),(429,76774980719650129333895310),(434,279249568196198429),(437,31435871794157193961791520),(463,999917878961954951),(466,999917878962151559),(475,633900564454280362779431305384),(477,68725181423645),(478,77078355904207155763118132),(489,224306412503116),(495,633901773121827542677144805532),(499,9445872502353861918877),(501,1139547611298848984),(504,1153052362061488304),(518,9408839381174900383916),(519,70126184012817578937352326),(524,272377942098592418482066964484),(537,123709689569425),(543,140204712927415),(561,1837537925454864445),(575,990910679573102740),(579,9261364524272049627284),(586,68723033915412),(589,999917878962077846),(592,140202229817479),(604,8486313007608073199637),(610,76472675432724834878128175),(611,50583642480708),(613,1148557005885464733),(615,9002997515050206584980),(619,15369609380),(622,5192923322692562553955805833895977),(626,3837314625581896466439),(635,247606748421128088847904817158),(639,1153052361591488681),(646,9335151509363181977757),(656,9445872513899338244253),(657,9408979014206711562421),(669,1040432680335081607),(670,4649007398023202455628),(689,1121520016770400425),(700,77379554463061319026475165),(703,68726255484973),(709,1139536612960837796),(710,96218610139281),(720,1139536061325303893),(723,1062977070777794724),(726,572013781216305193),(732,252566065286988412263367589892),(738,626471413061293541944122318868),(739,140204444541154),(740,743151116342337574),(741,1153058409375260853),(744,1071984270166769830),(746,140204444524728),(755,8486511172590022500448),(759,37782953708079374922121269),(793,1153061709118496958),(802,9445881511202518589609),(803,77077581330138582339649705),(804,1148555360443424943),(808,59243416400319521383055493),(810,110621398517228526578942012),(813,9187577554024525136041),(814,85770296336469),(816,126451958226985),(865,126455112474729),(868,1153061709319602359),(869,9445854497301537136824),(871,1153058410315161825),(872,1153058409375531192),(879,819724959559196759),(882,9445872510600199127197),(887,12483657775),(888,15503843494),(893,222105442885678),(895,455617249159622868925638058020),(899,125355600846953),(901,1153060608667254972),(903,1148536666665402575),(905,9371981909726180876393),(906,38386973832974678077390901),(916,1153061708313116862),(917,125355601207437),(919,252569087933722976596364156981),(930,213856219611140),(931,77380661434358720095813789),(932,216055242866692),(933,243207025469734916),(934,218254266122244),(935,9187541525778134745284),(936,213858904293420),(937,222652312633348),(938,3318039),(939,9335151509363719110844),(940,7748447747163028619411),(942,10847144917140509089798),(943,3252489),(944,38387158345452511360892981),(945,98966516178965),(946,3350797),(949,3252501),(950,9445746397716005126301),(951,69827377741871),(952,3350805),(954,3252503),(956,139104663568468),(957,3350807),(958,1148557009711046813),(959,1153051262079860905),(960,906210193720700407676339077161),(961,1148557006959190185),(962,4058752127206894723113),(963,631425893412187144059192344604),(964,9076838535088383058089),(965,8523251547150365376681),(966,631423775762676315618001911977),(967,3350817),(969,1013408883010084885),(970,574473998380409084108373213239),(971,77380587633871626240901277),(972,12483698857),(973,3350821),(974,140204711862326),(976,3252519),(977,3689754181594427990037),(979,3350823),(980,216057927548972),(981,14646976032994075500562),(982,217707194990636),(983,14757656497436332810258),(984,222105241501740),(985,224854020571180),(986,14462468055461750177808),(987,3350833),(988,213861052039244),(989,216060075294796),(990,220458121805900),(991,855785096552456327),(992,37478951172067865758367772),(993,572025878663061566),(994,76472675441732034132869265),(995,136904567095422),(996,77380587521266241588805836),(998,14315123785353289572356),(999,9408979015304477073461),(1000,4058752127206894788649),(1001,77380587552798587014054061),(1003,55528894382125),(1005,3252551),(1006,99516339626118),(1007,3318087),(1009,222657145061452),(1010,218259904036963),(1011,217709342736460),(1012,224307217989731),(1013,216060880781411),(1014,15369789542),(1015,405368501919383568),(1017,3285329),(1018,3318097),(1019,68727664844845),(1020,99515802632220),(1021,8194341083903243918820651663769606),(1022,3318109),(1023,4021840605965778468868),(1024,42208120924937126081222498963019194453),(1025,123709890871453),(1026,76473782494107423305220253),(1027,604186074354943536044875063464),(1028,8523251547150365327510),(1029,42540468506039465927905355483297071324),(1030,9408961008055076266200),(1031,9335160514364219105498),(1032,67102135271650004267352209),(1033,100615448576132),(1034,12282159236),(1037,1108012517094539468),(1039,1153061708849987756),(1040,100615448477828),(1044,9335083949321524420772),(1045,5192923322689463487414233655967764),(1046,569508035411300763278066368540),(1047,1153058409308528856),(1049,3984965149812410720297),(1050,3837377668281373466665),(1051,117111210000518),(1052,1139534415078260870),(1053,18135842856281024290144260),(1054,125909182619784),(1055,604183654732200676539210301577),(1057,8154420226473410658320),(1061,8486529173794392449040),(1063,68725181653069),(1091,1139548709938020556),(1092,76473782494089824541753412),(1099,140204712976565),(1100,77380587552798584462811218),(1136,463924093772251215),(1137,108311895253074),(1138,69827377741886),(1139,51682885672982),(1140,67626139820100),(1141,68726255427661),(1142,69825297276990),(1143,1044962118283944007),(1144,3837386676579804168214),(1145,1031448024222597253),(1146,1071984270166614182),(1147,1153061708313116883),(1148,69823804988448438048129193),(1149,69825297047574),(1150,123710025089228),(1151,15101321420),(1152,51682885394454),(1153,959353042293014660),(1154,1044953874765750405),(1155,34088551882774),(1156,9445881522748330311893),(1157,77380661434362020106969276),(1158,9408839395470833500310),(1159,129757741392005),(1160,6936791011218812985484),(1161,123709488226454),(1162,9002984002601855647877),(1163,972894631594729605),(1164,3136216737647807332357),(1165,495453140528439366),(1166,14563606612),(1167,16711884896),(1168,14563606624),(1169,8191340761509778399382),(1170,9408695258289840373902),(1171,1148553160883421371),(1172,9408979022453115682973),(1173,9445854497302006997205),(1174,1112516666678870180),(1175,17114325164),(1176,31133160660864922755940356),(1177,1148519072331612310),(1178,9445854497302007029944),(1179,9076843046387410722982),(1180,1040450275608510614),(1181,1121520016703504534),(1182,572017632124526614),(1183,9003024536647971258573),(1184,9445881522748867313852),(1185,12396648911232129663009),(1186,122060287959175),(1187,69827176415287),(1188,1153058408301502633),(1189,8412724170455587283040),(1190,140204444491933),(1191,140754200207544),(1192,572025878663045173),(1193,74356280539203979342659716),(1194,387322213545590788),(1195,9408979015856314548405),(1196,30240126828564),(1197,1153060608197492924),(1198,3320765255823988736044),(1199,1035927981732978822),(1200,37782363340203724858834988),(1201,1139511872942481555),(1202,959366236432547972),(1203,9187586568370605457577),(1204,118210855846020),(1205,42041500887938355160570405597546733653),(1206,9076626847213796114495),(1207,9003024538847128756372),(1208,8560329705973257527462),(1209,9445773411064881676422),(1210,12818186272),(1211,9335025395928627650708),(1212,995415378712182941),(1213,121510330744989),(1214,1040432131183337622),(1215,1153060607593390268),(1216,1153060606586618013),(1217,1108004270019068039),(1218,972894631258988691),(1219,9334881264245931221140),(1220,7010591510958125162646),(1221,1153051262549860528),(1222,138544975421525),(1223,10469777441),(1224,1148557009711014095),(1225,47834460618772),(1226,69825498669118),(1227,9445872507302470000848),(1228,63777626210742464689619076),(1229,77380587521269540660576461),(1230,46733808001044),(1232,1144045712428294318),(1233,9445804950007913750725),(1234,9445881522749001547998),(1235,77379554463061318557016224),(1236,9224371956933029240979),(1237,136904298971296),(1238,9445872504002324045993),(1239,1040432681274695731),(1240,572008835561537558),(1241,7932928714643804045462),(1242,572025878662783005),(1243,117110136283270),(1244,32989040254996),(1245,572010483016982557),(1246,5132053812775654698786604050751657),(1247,74357940935342691024781490),(1248,2140029502323630850052),(1249,972894631258988692),(1250,8043753310768690602132),(1251,45633759518740),(1252,69827377725500),(1253,136901613240372),(1254,69822679760934),(1255,1044961022799683748),(1256,139100905971886),(1257,74357940935341590908985522),(1258,81917643235364),(1259,1044953875101622408),(1260,5192871331630129770739163484176560),(1261,68725651243059),(1262,1044949475913162761),(1263,105007051849766),(1264,32989040255012),(1265,3689754181594427990020),(1266,554002134774620196),(1267,1121496924677243028),(1268,572010484829143110),(1269,139102919516317),(1270,9335151507164830122189),(1271,4058752127206357917734),(1272,34088551882790),(1273,139100905914525),(1274,463926291520200745),(1275,468429892288651341),(1276,74357940746170613403664532),(1277,139104932913336),(1278,131407143452876),(1279,3837377660034230853670),(1280,74355948497810652302508182),(1281,1035897736974999593),(1282,77380034150470326601253037),(1283,69827377856604),(1284,69822679785510),(1285,702631367368433749),(1286,77380034150464824210858076),(1288,8301953676907440742550),(1289,1153058409375523029),(1290,1013430876867526816),(1291,9445854497302812360917),(1292,1153058410315186389),(1293,77380550686333686760734924),(1294,140204578291884),(1295,1108005919353659542),(1296,114905475416096),(1297,9445881507354093748381),(1298,69827377725493),(1299,414377898519330836),(1300,77380587552787039792849065),(1301,83017289097254),(1302,74357940935341591244529842),(1303,201764276387884),(1304,563017029805252677),(1305,8560329705973257527465),(1306,81919790981188),(1307,9002857885867559002276),(1308,1040433780048076967),(1309,8449437548707872874653),(1310,9003056068993059692581),(1312,68726725247027),(1313,8560329682332012560534),(1314,103915996954781),(1315,68725651431484),(1316,563000536661000252),(1317,463926292660953093),(1318,1148538865957093533),(1320,9002839869819446468756),(1321,71333560125763489279221905),(1322,1121499673590669476),(1323,9224227824150620029085),(1324,1121500773102297238),(1325,270245118056177705),(1326,69825297104947),(1327,572008833883758630),(1328,436896998315434013),(1329,436900846605959197),(1330,83019436843078),(1331,9408965512754617868478),(1332,1148553160883396798),(1333,122602056810528),(1334,68727664771101),(1336,75566940623001156840734867),(1338,105007051751446),(1339,47834460635158),(1340,4686022489958167199788),(1341,30240126844950),(1342,9002984002601855197205),(1343,1121531562716471480),(1344,8560320698775009263749),(1345,572010485164728352),(1346,68727664902197),(1347,8117414157133615890579),(1348,62870636653085369849487502),(1349,563000534983155732),(1350,572010484829044787),(1351,7674624745369370738828),(1352,8449599696438547423365),(1353,68914527372429977790414868),(1354,75566940623001156706558099),(1355,117110270566547),(1356,959367336481177747),(1357,32988100558865),(1359,9335174032860555051224),(1360,562996686222671901),(1361,563017030140862524),(1362,9076811516241478590614),(1363,67626274054214),(1364,623995531322313148935049543828),(1365,69827377741879),(1366,572025878663061559),(1367,9445746397715198877729),(1368,990910679572062229),(1369,69827377668125),(1370,486445941139071012),(1371,9445804950009323200717),(1372,9445795942808659026095),(1373,1121523864994226360),(1374,936844940499099784),(1375,562996688168656916),(1377,1121530463137833144),(1378,66497856833787026402869393),(1379,1139538264174731440),(1380,1153061709118447799),(1381,5192923331761572628255081010708500),(1382,38387490413869084560539692),(1384,8781695141208258961583),(1385,1121530463137751224),(1386,69521019982603231002017926),(1387,1153045214162182304),(1388,77379554463061318959366301),(1389,1040432681274720431),(1390,4949452701291341344343972727504932),(1391,846777897163235461),(1392,9076843046387409870919),(1393,9445881522749001294014),(1394,1153060609606852796),(1395,9076843046387410083975),(1396,9445881518900173889726),(1398,103907405889556),(1399,1153052361860325552),(1400,9408852906269715513494),(1401,8523224525002509566087),(1403,7674638256169058189457),(1404,1135011021691650204),(1405,563009332753956893),(1406,8449437547608159789189),(1407,9076874545743393079471),(1408,9076626847213997645974),(1409,76473819184913246393303190),(1410,495453140528439334),(1411,8523251547150365376687),(1412,8523251547150365401238),(1413,9408852906269715611798),(1414,828762946816958503),(1415,1148557009711169693),(1416,544992186539229222),(1417,1071978770998018193),(1418,1040455223477846152),(1419,6494006103054195196039),(1420,9187523510829667180641),(1421,116558702747783),(1422,1121500773102297223),(1423,9335174021313602404500),(1424,1099005867797004493),(1425,562996688168853533),(1426,9076870068535266418886),(1427,69827377872958),(1428,16711950520),(1429,1040455223477338247),(1430,1135007172124975158),(1431,9445881518899099844780),(1432,1135033560404377661),(1433,77380661402821421431185430),(1434,1153061707843354796),(1435,77380587570812985120686244),(1436,9445881518899099713708),(1437,140202833862860),(1438,77380587633871627382128813),(1439,9408969982265559056532),(1440,139103590686896),(1441,29140279623709),(1442,1013428676703101064),(1443,9445881513402213130416),(1444,9445881513402145570985),(1445,73751264213560905203613829),(1447,9445746397716005191887),(1448,1148541614803321039),(1450,121502545199136),(1451,4361173682034490242070852326752391),(1452,9261305965378909757502),(1453,69825297080375),(1454,1153061709319880919),(1455,9002857885867424759941),(1456,41211017341842838838604687573674860692),(1457,3136320334185749331972),(1458,9076766473646993752159),(1459,1153049063459512496),(1460,31131979875570177766735876),(1461,9445881522749001416894),(1462,752158315597078564),(1463,4058752127208773836841),(1464,495452590638030889),(1465,1148517422460141725),(1466,118209647976595),(1467,47832917008403),(1468,9445795942810202538191),(1469,53332421550148),(1470,572010485097168925),(1471,572010485097603104),(1472,140204712845502),(1473,9445881522747390746814),(1474,38387896242240906133602348),(1475,9445872510600199241915),(1476,118207634522244),(1477,1026918033095172228),(1478,1139531666433941652),(1479,990910129817165981),(1480,3837386691973973729321),(1481,73752592536779443454517405),(1482,9335025395928627847325),(1484,1139529467276443853),(1485,122609976590540),(1486,69822679752751),(1487,247725470047715335),(1488,7674638256169058181253),(1490,1153051262549614759),(1491,855785096552431751),(1492,8389361723),(1493,9445872507302469673133),(1494,9408965508355497582782),(1495,14429642884),(1496,69827176046639),(1497,74962403673991226116571284),(1498,4575283472122610548780),(1499,4575283472122610548785),(1500,626467786025566774630070681732),(1501,127008492937429),(1502,1044961022799421573),(1503,3099395315889445421062),(1504,1108007568553975958),(1505,1148557009711120606),(1506,1153061709319749815),(1507,1148557008100319422),(1508,19042574141505591390339090),(1509,4685941425713019543593),(1510,968374535333134468),(1511,118209782145156),(1513,247725470584791078),(1514,68725651152941),(1515,563007134804648013),(1516,1824002384541089808),(1517,1071986469190107312),(1518,468430992672219143),(1520,486445391383175204),(1521,1139538264443338916),(1522,3837386691975785865248),(1523,1135029716073300092),(1524,9445881511203122577584),(1525,184724061036560),(1526,468429892825489444),(1527,454892702778163205),(1528,4575283464424686755886),(1529,69825297104955),(1530,8523595835),(1531,9371972902526926135401),(1532,1071984270166999255),(1533,140203236540631),(1534,125352446599209),(1535,572024229395554336),(1536,69827377455136),(1537,108312969494662),(1538,4685932415216371015709),(1539,1148555359436914878),(1540,127008023158934),(1541,1148557009576755388),(1542,1148557007965880501),(1543,9261094287949012394078),(1544,9076766462650871070886),(1545,70126220825214540153864254),(1547,572024229395554366),(1548,69826370846779),(1549,5111771402567281864138860839272596),(1550,1013428127954239645),(1551,140204712845493),(1552,932341890627543180),(1553,127008023109777),(1554,4021840617514677665836),(1555,1837529677708247086),(1556,76471494859125663271723153),(1557,36573732677505322381123604),(1558,9334908288592877338781),(1559,1148553160413692070),(1560,222105241526313),(1561,69822209974304),(1562,1044962122311065775),(1563,1148557007965823133),(1564,140204712566957),(1565,9445773420960083730601),(1566,68725584339004),(1567,563005484933161020),(1568,4648863265240792809516),(1569,1148544913472413846),(1570,68723436609568),(1571,9408947493957323702462),(1572,972895731106373767),(1573,140202162692231),(1574,1148557008100057269),(1575,38386863166017186210103340),(1576,76473561164703735578198173),(1577,468430992873914404),(1578,4095636594411230838790),(1579,463926292258414633),(1580,1153061707843215536),(1581,999917878961037335),(1582,1786065),(1583,1153060608197230779),(1584,1108012515215138985),(1585,9445872513896452366510),(1586,1148554809681100897),(1587,633902378211985201893505482950),(1588,77380587539269637263237140),(1589,68727664812061),(1590,1824027674583752780),(1591,1121517267924459668),(1592,1148554809748152533),(1593,135255434215631),(1594,563003286044188704),(1596,1148536114828992693),(1597,76473819464163364680687788),(1598,563003284902903825),(1599,68725987065885),(1600,9076798001593969074199),(1601,70126220933327874010955926),(1602,119861197504711),(1603,69827377766429),(1604,68723637747741),(1605,118211795656837),(1606,68726725247067),(1607,1108004270019068111),(1608,136903627808949),(1609,8560262142083242008711),(1610,8560262145932203794567),(1611,9187519004480523124904),(1612,70126110225840185393381574),(1613,73752444949314404689027219),(1614,1121531563521802424),(1615,8191178622027588354190),(1616,1099008066954502308),(1617,8523395679932774531204),(1618,69827377872990),(1619,77380661402830224840327313),(1620,9408974512256620175567),(1621,1153061709319676109),(1622,936844940499099788),(1623,1153061709118619823),(1624,73751264213560905539231892),(1625,7859141737249454276765),(1626,1148554810553598168),(1627,604181540181999570305777287332),(1629,68722698330144),(1630,4021863141561068068946),(1631,3837386693622704234528),(1632,1468220762757849127),(1633,4021840609817492029444),(1634,269901155104287026273338302525),(1635,4021863141561068118101),(1636,56628540227631),(1637,463901001544548359),(1638,468430992672694351),(1639,9408902454662783434928),(1640,32988368994321),(1641,5192923330552646993319381700149431),(1642,130300517253180),(1643,1148538315999994054),(1644,140200551760044),(1645,110016861721360227189096492),(1646,4021840609816753848364),(1647,1035950524204638342),(1648,9187451443338951557268),(1649,9445881522748464226476),(1650,9335178535360133865692),(1652,9335065929974743072916),(1653,1153060609606852828),(1654,3689691126247949647876),(1655,62870636653085369849487496),(1656,9003056068993060610221),(1657,68917036561995407993487413),(1658,9187550532977523703905),(1659,1153045214430691535),(1661,1040432681274671254),(1663,6457112614906776092808),(1664,9076770979996407218326),(1665,609136019573626447386241253544),(1666,436900846203306001),(1667,125908847091925),(1668,1121530463204860088),(1669,136904567349432),(1670,2250741493062791380996),(1671,77078356160922781629120669),(1672,1031448024491663570),(1673,1153051262550024368),(1674,2576014589999930154452790685089798),(1675,7969961830873688367239),(1676,68725651120160),(1677,860244157368016937),(1678,1153045214564901024),(1679,52232909922324),(1680,75566940623003906559590578),(1681,9003002018649834406021),(1682,9187469459386929922181),(1683,463901001544704022),(1684,77380661434362016550002862),(1685,9187491980684071469264),(1686,69827377725469),(1687,572010484829167645),(1688,4464575966839121977352),(1689,1153045214564942039),(1690,990910679572783237),(1691,9408965508355497320620),(1692,8117526774614909689990),(1693,76473118393303624419164336),(1694,1148545463832297679),(1695,1153061709118496990),(1696,3689713644246086500356),(1697,549493036112338997),(1698,1153061707440578750),(1699,30240126771220),(1700,46732801359901),(1701,46732935602205),(1702,1031443076219551892),(1703,8523368657784919343254),(1704,70126147096801536703266948),(1705,468430989786751023),(1706,1153061708313141438),(1707,140754602811582),(1708,9335178530960543547549),(1709,1153061709319495861),(1710,1013431976714764448),(1711,1013430876934693021),(1713,140204713099439),(1714,69823015346224),(1715,9076770979996205965462),(1716,1121518367436087446),(1717,140204444647640),(1718,9445854496202495418584),(1719,1153058410180960472),(1720,69823015346208),(1721,68723637919776),(1722,34087612186641),(1723,1076417492459208774),(1725,69827176546359),(1726,125908712800453),(1727,1153058409174278328),(1728,9445881507353825247377),(1729,9076798002144061571207),(1730,1121518367436087431),(1731,1139547610493419735),(1732,7563957791726800871560),(1733,1121530463204942039),(1735,9076770979996205637767),(1737,69822679785494),(1741,69826371108919),(1742,139102651064525),(1743,1044953874698895496),(1744,118761685901447),(1746,15101255815),(1747,8302034753247350726816),(1749,81919455436868),(1750,9445795942808658780335),(1751,9003002018649833898131),(1752,32988570296337),(1753,9445804952206936891567),(1754,1031443076219043987),(1756,8302025743848535875744),(1757,77380661366800326631866544),(1758,1071984270166909094),(1759,8302034751047790600349),(1761,68726725247029),(1762,68723033915428),(1764,1148557008569802909),(1765,1153061707910340784),(1767,81917643251765),(1768,8560320693277451485382),(1769,125908511531215),(1770,1062977070777794597),(1772,8560329700476370673800),(1773,53330475188253),(1776,9076798003793396162710),(1777,9003074085041039106244),(1778,1044958823105200264),(1779,70126220762173494038659208),(1781,1099008066954502340),(1782,7932955736241568268438),(1783,140204712960220),(1786,8523224525002509721750),(1787,8302025743848535490655),(1789,9335178535360133562461),(1790,8449437548707872800916),(1792,9002857885317668872340),(1793,1031424932129874068),(1795,1148517422661345425),(1798,77380587570814084632092829),(1800,8523251547150365376678),(1801,72241878047170970334658756),(1802,125359158239381),(1803,9408911461862038323398),(1804,1837528577726980174),(1805,140203236311206),(1806,38386715538020300621275180),(1807,604186074354943536044875022504),(1808,1035953266741813289),(1810,1040457421293019305),(1811,1842018980395655174),(1812,563003285440069692),(1813,123709689569486),(1814,15101280465),(1815,77380587633871626241040558),(1819,563000534983090213),(1820,563000534513369133),(1821,391858251249369095),(1822,1468229559052197894),(1823,572010484828921878),(1824,1153060608801571021),(1825,572010484829167638),(1826,105011884302430),(1828,7932928714643804070023),(1830,828762948495548566),(1833,140203236565207),(1834,9335097462319832539309),(1835,136351858475049),(1836,125908511531156),(1837,140204712976574),(1838,9408961009155393257656),(1840,9261373532570748764310),(1841,631423777755100336306609701014),(1842,9408961008055076266168),(1843,572025879535558743),(1844,572024229395619895),(1845,563003285574426644),(1847,1013431976379072662),(1848,1031445275242807444),(1849,563003285440184340),(1853,77380587633871625771253917),(1855,307037240588872628475169177628),(1856,1153045214430666912),(1857,4685909891720273322016),(1859,114905475432480),(1862,544996034964398118),(1863,544994935452770340),(1865,454893802491289620),(1866,1837521980522930254),(1868,9445854496202495025321),(1871,1153060607526084765),(1873,2990417),(1874,33539064520742),(1876,77078245471472032650027186),(1877,77078356151936474907336882),(1878,1153060607593193645),(1880,139103322218702),(1882,1153045214564942037),(1885,73752592523266994566897812),(1887,140203236565158),(1889,47832447107091),(1890,563017029335531597),(1893,14315123789751604518916),(1895,26296165952668867930267652),(1896,9445746397714998100125),(1897,139103590645886),(1898,68727664771117),(1899,10256777048639016419346),(1900,999917878961578119),(1901,69826371084375),(1904,38386900045993434027507756),(1905,1022438075987951764),(1906,53332622811168),(1907,119311306784854),(1908,139104932520105),(1909,83019436843090),(1910,30829305680793252013326340),(1911,8486529194685113376822),(1912,191870819483724),(1913,27203819665191653647720494),(1914,136903760986196),(1916,1071984268623061157),(1918,247606143699950350403966746630),(1920,572017631654699070),(1923,139103053660317),(1924,1819487238497837088),(1926,4058752127205888016406),(1927,999917878961954963),(1928,9445872504003733618864),(1930,454892702778335252),(1932,29017651170518961356374044),(1934,9002857885317668872356),(1935,1918587497101152796676),(1937,1648378493358686257),(1940,8117526774614708363397),(1942,3763541157889266212870),(1943,463904850171043881),(1945,3726656680787848798228),(1948,609126650398519927660924878935),(1949,549493036447842323),(1950,423386199232012307),(1951,1012666387416795292665098059782),(1952,121501739794500),(1954,9076653869361651949734),(1955,4685941425714160394281),(1956,299612623073587295913683378214),(1957,468429893160902701),(1958,33551012259561783922475052),(1959,224854221955118),(1960,1139547610493419704),(1961,572025875844210736),(1962,31131795439656287464644612),(1964,37782252628212985899728942),(1966,74960411403112167836532886),(1967,3173087706696638316548),(1969,9408911464061128679632),(1970,68726725238869),(1971,1004372540053184550),(1972,3136189716049103593478),(1973,1013427027435659400),(1974,69827377856572),(1975,572025878663045180),(1976,2576175538225075449395465706487852),(1977,454896551270432809),(1979,572010485164728400),(1980,50583374045252),(1981,810742502202318997),(1982,68723436593188),(1983,572024229798355023),(1985,68725584339012),(1986,468429889603969032),(1987,3837377684775725506565),(1988,4464575992130506661895),(1989,8523726907),(1991,143617668984422448746939432964),(1993,68726724976693),(1995,1153060608667254845),(1996,9076653868811761819798),(1997,27203708975711765798461486),(1998,108307734503444),(1999,8302034753247149424800),(2002,12818284576),(2003,1013431976379195575),(2004,222109872152620),(2006,982955826473883111824445194263),(2007,563017029469773901),(2009,5132053815797784654234914101256263),(2010,9076901588234093125782),(2011,554003234286264358),(2013,240189082819664412155060797484),(2014,14647106637931078631428),(2016,468430992672546863),(2017,1148555359436857534),(2018,279256165937225769),(2019,25994192765705135744663556),(2020,53330475032593),(2021,53332018634781),(2024,441397847418920998),(2026,633902377325937933076073472041),(2030,468412297619251205),(2032,9408979023552627589310),(2036,391859901523107847),(2037,69521425837986203972141206),(2038,140203236565190),(2039,14905212434527920979986),(2041,1153051262348558512),(2044,572025878461669447),(2045,572025877991931983),(2050,319785261900906500),(2051,140203236532407),(2056,1010190507854859483463891394592),(2064,74357498236005667501957255),(2067,117270416639039205540323372),(2078,274854124593148583168899940393),(2080,14905541200598582689821),(2081,1148541615004565708),(2083,29139474292756),(2084,454892702174257172),(2085,9335079391288017813558),(2086,17531416866987303042596868),(2088,55528894341140),(2089,8389492795),(2090,2028481148843450010019422204518406),(2092,468400752277233669),(2097,29140078370836),(2098,7305658333200229924999),(2102,1783494178157273166),(2107,3763586205431351590988),(2108,69825297096763),(2111,139103590449316),(2113,382836208453361669),(2114,243207025671061508)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2752634 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc544c98a3d0529 0x267e00385d90186 0x1e52507c42b1b71 0x2d1c4004a3d8686) (w 0x14400385d9100e 0x16842c0861b0d42 0x274463d8888900f 0x1a842d183711caa)) (q (w 0x160461a86bd0c36 0x20043988806947f 0x84434188889003 0x32842268e1f1002) (w 0x1a842c085a306e2 0x1c2ec85a10c36 0x1a0c06d480180a2 0x274426d8ba519d6))) (q (q (w 0x168c1b8889908d2 0x201e30d86a10b02 0x221a291c5231199 0x21fc199888913da) (w 0x11a440384ed0e62 0x168c1b888010a46 0x176422684650b02 0x186c3508051000e)) (q (w 0xfc6a045238b42 0x123c2468565013a 0x741b882ed0a52 0x37bc26d846b08d2) (w 0x113429185e70e26 0x16842c28051000e 0x1a0c371880e8a47 0xdc465082111112)))) (q (q (q (w 0x186c35085810b46 0x113400385d90b42 0xccc7d946e380a2 0x123c01f886f1e5a) (w 0x28f46028b7b09d2 0x1c2ec853113d2 0x113423484db0b5e 0xd2c407480180a2)) (q (w 0x45443a83330a1a 0x4c440088a10686 0xdc44c980b708d2 0x387c51f85230b46) (w 0x186c35085810dc6 0x14400385d90b42 0x1cbc44a434b889a 0x1b8e00384090b66))) (q (q (w 0x1cbe34286930599 0x387c1b882111111 0x303c39785a30b4a 0x220a400c61b0d42) (w 0x20041a188a50bbe 0x1764371871f0676 0x3744f485a10262 0xd2c2f38531091e)) (q (w 0x1442268523000e 0x2dc14e85c48dc7 0x41fc2d1868513f2 0x186c35081310bb2) (w 0x14c424780dd0b42 0x148c003834b0bce 0x20063718051089a 0xccc41685df10d5))))) (q (q (q (q (w 0xdc44c98889016e 0x4c43768c0f1002 0x123c06e8d2f0b42 0x1c1a585e70a62) (w 0x1b8c028844d0a46 0x16cc6cd88828263 0x1b8c098896b0bbe 0xd2c2f3853113d2)) (q (w 0x144003844d0a46 0x18fc1ec41318b42 0x37bc32f85050a2a 0x186c2ec87130886) (w 0x14144fe434b8e7e 0x110c443865f19ca 0xd2c2c085a306fa 0x1a8402880070bb2))) (q (q (w 0x4c439f85a10c36 0x32841088e1e8697 0xbd40a345238b02 0x7e420d833b0296) (w 0x192c20e836706de 0x197c123820d0472 0x176429184431682 0x1c4439f861b0d42)) (q (w 0x36b45a0441d860a 0x226420e89d10886 0x186c098873f0696 0x1c2ec844d0b42) (w 0x28f43b0413180a2 0xd2e00385d9089a 0xd3a20ec3a1001d 0x42e3988e5b0216)))) (q (q (q (w 0x16863cc8a050c8d 0x34fc1a88e170aaa 0x1b843988e5b0c72 0x1c2ec88690bcf) (w 0x2d22323c13100a2 0xd443cc81f90c46 0x21a43988e5b1ac6 0x191e32386850262)) (q (w 0x28cc06e838d14ed 0x1c2ec81ad1486 0x234c2ed88d88dc7 0xa543108f968e27) (w 0x343a2c8c59107b2 0x1644679815d0996 0x3da44c9846b09b6 0xd5c57182ab000e))) (q (q (w 0xfc06e85550d72 0x2f14294848f091a 0x576028844d0e62 0x164644985db1129) (w 0x966425826504b1 0x3bb4110836d02a6 0x1f5c3a981ef13e2 0x2dc25c80bd018a)) (q (w 0x231c615819104d6 0x119424485db114a 0x4c40de85d9089a 0x12e602880070b22) (w 0x8141ee808d04b1 0xa3c02c8ced03fa 0x1bec3ad846900f6 0x1d1474a87670ff6)))))) (q (q (q (q (q (w 0x314713874d0ea6 0x29466480b7017a 0x33cc470819104d6 0x12e446788c51146) (w 0x1134232848902ba 0x1c4c09881bd0bb2 0x14400386470b22 0x2964a588c680f7)) (q (w 0x1c0aec5db10c5 0x1db443b420580a2 0x644086844304a2 0x11342a782052096) (w 0x1ec2af87130e62 0x14400386470b22 0x16bc1a5885e80f7 0xb4c19d871e821b))) (q (q (w 0x174c2e886930c5a 0x27a4247838d01ba 0x2244102c5310d7a 0x6b400385d9089a) (w 0x38642cd410d821a 0xf4c335837308d2 0x1c7c780871b051a 0x2e741158d651db6)) (q (w 0x2ddc0628e271dda 0xd0c5048c2b0322 0x16bc226834b1142 0x223c51e889084a3) (w 0x231451e88a284b3 0x1764226825904a2 0x4c40de810d000e 0x1362086c05100f6)))) (q (q (q (w 0x7e447f83d905ea 0x334c67282e10c42 0x31ec33e86930d22 0x1bc44d68eb10dc6) (w 0x176435e81ad0886 0x1cfc0288131000e 0x5642624251821a 0x3143b18eed0a32)) (q (w 0x30ac0c88b77016e 0x113442c83431412 0x26b40288131037a 0x14400385d90886) (w 0x4342d7873f0262 0x218442b807b04a2 0x2184028800702ba 0x1fa42318d4280f7))) (q (q (w 0x9ac0ca8469051e 0x11344c986e31156 0x4014247410d8b5e 0x9462988a3d13d2) (w 0x31440c8821f0659 0x136c12888751142 0x1b8c05e80c508d2 0x11340868993133e)) (q (w 0x22c2d78585037a 0x168c1b88ca102be 0x16042f386a10c36 0x14400385d90262) (w 0x226c3718258821b 0x22c22685e7021a 0x176403d81310b02 0x3832045c051000e))))) (q (q (q (q (w 0x43639f861b0a32 0x14541ec844316f1 0x1cfc08683df0a0a 0x14400385d90116) (w 0x22e03d861b0262 0xdc423484db1da5 0x1c2ec844d0b46 0x436028861b0d42)) (q (w 0x1a14434877d10a5 0x1ec42f8a61021a 0x91c5108668821b 0x21b40a8825986de) (w 0x25041de84db060a 0x226c08388910e62 0x1c2ec86ed021a 0x186c350858500a2))) (q (q (w 0x11b2086c13100f6 0xfc7b4846b20aa 0x14c44f48715091e 0x162a146c585089a) (w 0xc141b8829502be 0x4c422685c508da 0x1232170c61b0d42 0xa3442f42f58b66)) (q (w 0x8ac776432d8556 0xd0c504871f0b6a 0x27a414688fb007e 0x6f4003844d0a62) (w 0x13da146c0510262 0x9ac0c8819b1a1a 0x231c45083431412 0x2f4062832d051a)))) (q (q (q (w 0x4c40de844d05c2 0x434045807b0b0a 0x96c5a0408b90ae 0x1cfc429851907ce) (w 0x1ec09882e10186 0xf6203dc8570116 0x1e0c671841b09a2 0x3aac61c8731189a)) (q (w 0x7c2045c5830e26 0x574430410d8d4a 0x144003864702bb 0x214c3fc89868323) (w 0x176422682048337 0x4c40d68051000e 0x21620f8c19110be 0x1c2ec844d147a))) (q (q (w 0x7c4028819110be 0x7c62ed88768323 0x644028815d000d 0x27446b188688323) (w 0x162c1b886851112 0x11340be83550d16 0xa36098819100f6 0xccc1468a0b10bd)) (q (w 0x162c34583711112 0x11340c8817d06aa 0x28a20c8c07b0262 0x17640d68e110886) (w 0x64439f8051000e 0x1ec13c813105aa 0x9e4352808a851b 0x144003807b051a))))))) (q (q (q (q (q (q (w 0x2d64565408b8262 0x113453b838d18c2 0x1af40c8873f0d4a 0x384419d832501ba) (w 0x1ec16a81ad04f2 0x3184086428d8262 0x29dc146838d016e 0xb5419286bd01ba)) (q (w 0x22e045813100f6 0x1a944e88b8703f1 0x1c045815c851b 0x96c61d408b80a2) (w 0x136c75682e1851a 0x1ec098844d08d6 0x2cea196c1910e7e 0x21a43708d3f0f06))) (q (q (w 0x91c087434b8e7e 0x14641ec885316ce 0xb8439f85050a2a 0x21641a18443135a) (w 0x1c2ec832d0696 0x64439f807b0262 0x1c0ae80510116 0x90c1ec405180a2)) (q (w 0x141428a868b15ca 0x1440be882906aa 0x4c403d81910e7e 0xd3c5d582bc80a3) (w 0x1ee3988e5b0c72 0x1de4432891d153d 0x22e02885f30d7a 0x27ea087c1671055)))) (q (q (q (w 0x22e04588a705ba 0x414414a816d1075 0x38f425f848c8263 0x68a0b6c7df0fc6) (w 0x186c1db41918072 0x68e2c083eb0e76 0x12c45dc802d19d1 0x16042f6837f139e)) (q (w 0xaf628d83d88487 0x116c4bb42e18a12 0x174832432d819a 0xd5631e86668697) (w 0xe24540802d08fd 0x1af42f98cd28713 0xef62988c0e876f 0x1a8c3708b3d1211))) (q (q (w 0x6d41d0834a87bf 0xf9e13482d28697 0xa54650816710c1 0x188c38683050422) (w 0x9242028c4e88c7 0xcec1b689950e3e 0x3b9426d84631012 0x14c41de85670ad2)) (q (w 0x14442d86a310d2 0x2d541ef43bda0c6 0x396c69f834f0a52 0x39ec42944638dc2) (w 0x144231885a8973 0x21541de84638e62 0x34c1a5800e877b 0x147c19a8a990256))))) (q (q (q (q (w 0x33ec429884100de 0xef40a5815102a6 0x3d321a5c05110b6 0x24f422988ed0812) (w 0x2fd4772848f0926 0x118c43443bd8a62 0x26bc14843bd877a 0x34c095830513e6)) (q (w 0x2104007851f00d6 0x54c07680e710a6 0x3741de814b02a2 0x216c17190630696) (w 0x144360885510ae 0x30ca045c08b10b2 0x2040a4434b8492 0x16042f689ce877b))) (q (q (w 0x59c121886088c7 0x1a8c1db4243852a 0xede028885b0a22 0x217c028824310b5) (w 0x90e42a88570116 0x90c182873f076d 0x22e045885f10b2 0x7e2121c5f91d31)) (q (w 0x4dc75a4237846e 0x348c20e41379d02 0x1a4c34a82811466 0x3fc03986ee876f) (w 0x1d4c092812b0df6 0x165a20ec01101a6 0x23d479c44bf97e2 0x1c6419d862d0ba2)))) (q (q (q (w 0x14c4102866d11da 0x5dc6f342058d7a 0x39c00782c3061a 0xd7c09844c581da) (w 0xc643d844d1868a 0x5c2cc44f78612 0x2e643468ce48b17 0x153c40545918c42)) (q (w 0x166637086b50e66 0x3a022cdc33b14ad 0x216c288814b0e7e 0xc5442945c580a2) (w 0xcec09b82d28bcf 0xc1425883b706d2 0x1af439f85f519a6 0x14443518859035a))) (q (q (w 0x22c2e2805110b6 0x6b42fd8204826f 0x17161368290876f 0xedc434810b10b1) (w 0x22c09b885f10b2 0x42e0668a868117 0x4de35785f714fd 0x191e35785f7142d)) (q (w 0x594007853b10a9 0x364c07080df083a 0x24a40ac88690216 0xc1c182815f0d46) (w 0x216c18a88530a3e 0x39a4434410b80a2 0x28f220ec6d30dc2 0x14c4476853b8bea)))))) (q (q (q (q (q (w 0x1cc443446e38686 0x107438486e30e2b 0xc54429851f10be 0x14442d86a3060a) (w 0x1cce2318860883b 0x42c20e88551d26 0x216c4ac815f1372 0x22c15582df00a2)) (q (w 0x23b43ca408b90ae 0xc5425c410b8a62 0x1a8c323441d860a 0x1cec045805110b6) (w 0x1a8c20e408b8116 0x1a8c28f8796883b 0x1a4475d8ee28973 0xe161c283d88c8f))) (q (q (w 0xfaa3b0c1b30dc9 0x16623b3c699096a 0x132c4c045998a22 0x15542ae82bc8ef3) (w 0x396c69f8caf1c5e 0xaf635a86e10e62 0x2b9a3bec453091d 0x120459586870d22)) (q (w 0x2dc25888390be6 0x217c28886a30116 0x3223c1c05110b6 0x1cca3a2c7450ed2) (w 0x3cf2399c15f02ce 0x55c3e2479588aa 0x1bec02a816c8f2f 0xd141b781c30846)))) (q (q (q (w 0x9542b38ee50ad2 0x1e5c42081531f92 0x1ccc29885af0a3e 0x14442d83b710aa) (w 0x17cc10281b3031a 0x94433a828e8847 0x214c05f80b9062a 0x1ccc2f980b70846)) (q (w 0x14442d83b710aa 0x42a045c8570116 0x21642f982518686 0x22e43487830116) (w 0x1d148428455091d 0xd240c789f08847 0x216c35185988693 0x257222ac08b00a2))) (q (q (w 0x376c429459989e2 0x2c3c20e833b0f07 0x115442f87311cb6 0x14442d86a310ae) (w 0x115604586b50dc2 0xf62049c07d0125 0x2e7a1f6c3ed0826 0xc1441a441381c2)) (q (w 0x1fa655a8f728f8b 0x59c41a8ab10529 0x20063d98c268ff7 0x3dca403c6a11941) (w 0x378c6a6480984d6 0x1a8c30d837f0bfe 0xa541378bbe9017 0x142422c847c901f))))) (q (q (q (q (w 0x1fc49248298d46 0x20b61358d269057 0x148e30d85e90a45 0x20e631b8f3f1061) (w 0x20ee225867115b9 0x355a2d5ccb70b55 0x834332484b86a2 0x38ba208c4110c46)) (q (w 0x285a43bc6e106b2 0x1a2c57248878c12 0x224628483d89113 0x184424283711065) (w 0x224e384870b0d1a 0x1a8c24280b7022d 0x1b2665586c8822f 0x1ae467184111349))) (q (q (w 0x150469f44118c7e 0x23362ae82b09133 0x234e06e897d11b1 0x15ba47dc0a701b1) (w 0xa3247fc4b1086e 0x65c0ee428d9d5a 0xe64042841e83bb 0x83c1a7408592e6)) (q (w 0x355c4668cd8924b 0x1c2428f88789253 0x222c7b98305062a 0xb8443b488b8d46) (w 0x222c69f8e5b0aba 0x34fa445c6e10d46 0x9ac44588cf0106 0x1d4a445ccab0dc2)))) (q (q (q (w 0x9bc00e8c3109ca 0x20d414a867504da 0x24f62f081671ee6 0x252e39482b11a51) (w 0x1424631884b07b1 0x225404182ef0562 0xbba425ccab0dc2 0x355c1ec85090aaa)) (q (w 0x20c4a5496b9ab6 0x147c44940838dc2 0x2dc182831510fe 0x22345fb8e931ee6) (w 0x2d0a449c26b0d46 0x252e0a88315127a 0x25ce0fa825d0041 0xdb24bbc4f71e11))) (q (q (w 0x25dc4c3c3410492 0x2df43f19040933f 0x2efc26d84dc935b 0x13760288ee50ace) (w 0x242418286110fd1 0x1b840b386a30e12 0x13745df87c48fd3 0x20ec24784e5013a)) (q (w 0x159c26d810f016e 0x178435180511dca 0x77442a410f82ce 0x1376449888b0bb6) (w 0x1b2644686c91105 0x1f1643f8bc510dd 0x1f123f4c7e910d1 0x147c170887f0aba)))))))) (q (q (q (q (q (q (q (w 0x17844a587e90f8b 0x34a226ec4dd0d92 0x1fa63708d57119a 0x220441dccab12d5) (w 0x315c31b4881911a 0xce2441c82716e2 0x355c5b883d90c5a 0x32ac15e8877112a)) (q (w 0x165219cc6a31136 0x65c5b88c571072 0x396c425857d1f12 0x1e0c2f0833b0682) (w 0x24246068611060a 0x2204434833903b2 0xcec0cb8f488673 0x5446ab88950ace))) (q (q (w 0x226c43683d9057a 0x1fa417042bd8d46 0x10943f189769073 0x2c4c15d88510682) (w 0x2c44316838d0916 0xffc0a8819716e2 0x212245c52b0a52 0x14a424588d913fa)) (q (w 0x54421685670ad6 0xaf441c887f07b2 0x136c28f85090a36 0x21615588810672) (w 0x223c20882c71789 0x2c143168082857b 0x396c4258be1037e 0x17841b4836f0676)))) (q (q (q (w 0xaf418289090c22 0x32ac37086a30e12 0x1c2415e81d9131e 0x20e65586e10d46) (w 0x2f1444787e907b1 0x1f140a885670a52 0x32ac04184db0a12 0x246c46984928107)) (q (w 0x2a6a15ec4050802 0xaf43f187ef09ee 0x15a42b38ee509c2 0xaf610f81510bc2) (w 0x6fe5f081bf1d19 0x6fc46c85f306a9 0x9545db8851088e 0x13dc31b836f048e))) (q (q (w 0x87c3dd87e3104e 0x23642f98c34837f 0xf842ca857b0afa 0x6fc278856b07ba) (w 0x178415e852f0a56 0x3f0427b41bf82a2 0x1fbc12a8fc906de 0x165215ec1510fc6)) (q (w 0x15f415e83dd07c2 0x27f413343398bc2 0x108419c88d90be6 0xf64294852f0a56) (w 0x142428d85670ad6 0x5440df828d09b6 0x226c13c81d910fe 0x21436480831156))))) (q (q (q (q (w 0x3152041c6ed09ba 0x27a42dd822b0812 0x23b438f8a5d056a 0x14c471f834301c2) (w 0x17cc3b08204810b 0x99e1b1893c837f 0x2972146d0590845 0xe41468f1509a2)) (q (w 0x43c13389ff0396 0x21542f081671296 0xe6042853100a2 0x41340b1858b1f09) (w 0x15f433b80a31792 0x76444781bf112a 0x123c1a2803f10a6 0x114c36d899513d2))) (q (q (w 0x136c74189ad1cfe 0x1bb42b485671dca 0x14c45fa86a300a2 0x21401c88550bc2) (w 0x214c0ec8856821f 0x20c01c810f02a2 0x3ca201cc85f10c2 0xd1c68a40838702)) (q (w 0x43e13584130f2a 0xa3c2098bf302c9 0x43e1358795021e 0x8604a82170041) (w 0x33ac346837f022d 0x2cdc14e8484822f 0x19920b2c37f0d46 0x45c42b41bf9d0e)))) (q (q (q (w 0x33ac4ad868d02ca 0x3e946ab41178c36 0x2234170886b02a2 0x10847f941658a3e) (w 0x7661b7856b048e 0x346c6ab4217860a 0x21fc17088790f8a 0x54410b42678a3e)) (q (w 0xc14291816504ce 0x136c143861b0d46 0xc540ec4165822e 0x5944a0887f02a2) (w 0x136c28f861b0d46 0x263c2b34165822e 0x147c26d81650a62 0xcec6dd4165822e))) (q (q (w 0x18fc1b78369048e 0xc1430d889b07b2 0x85e32189d083b3 0xdbc1238a210cc9) (w 0x186c0ec83d9042e 0xc1428d850909b6 0x21b20ecc11702ca 0x147c0a8887f1072)) (q (w 0x10842ff865e842f 0x60c0fc86430ad6 0x1a3c1ec889b0b56 0x2b9462f89410d16) (w 0x186c351821703b2 0x45c28d850909b6 0x97401041d982ca 0x210c4e88087086a)))))) (q (q (q (q (q (w 0x5440a9886d05c2 0x136c3768a830296 0x7e2010c51b0a3e 0x10d4040818312e6) (w 0x21b417088430b56 0x2a0c0a5815102a6 0x2b9462f868b0d1e 0x146c0b281d90042)) (q (w 0x1bb408b84db0a3e 0x8601c861b0d46 0x217a01cc25d03f1 0x6440e240218042) (w 0x13943a541178396 0x19d41378901003a 0x20d40b38f73052a 0x53c420410f821e))) (q (q (w 0x65c786414f90a6 0x3ea47418bd882cb 0x9541b485691dca 0x766298836f049e) (w 0x140210bc51f186d 0xdec1fe425d9de2 0x3dcc407883484cf 0xe3c48d428d82ce)) (q (w 0xd5674185688673 0x3b94209cbf5135a 0x54c3f7448582a2 0x1bb412e85670aca) (w 0x1e9c0c8425d80a2 0x58c7c28831038a 0x6464a38a790c6a 0x71405181692099)))) (q (q (q (w 0x6442be85bb0cee 0xfc1b0835f021e 0xd144a3848f091a 0xd7481e816c8147) (w 0xd142f081d90df6 0x29e2087c5690ace 0x16540b1866b0afa 0x5a61f48bed07c6)) (q (w 0x21a20b6c48510d1 0x1cc40b681918a62 0x5b642a855f0042 0x7662b389430ac9) (w 0x28a12ec16d04b9 0x21a438c871d17ea 0x17842b485650982 0x1884133448588a6))) (q (q (w 0x4a4097841f07b2 0x2ecc395812b0266 0x43c42b80d50666 0x214c4ca8edb0c5a) (w 0x5b436086a310d2 0x123c01f838d0976 0x12142108453091a 0x21542af80210e62)) (q (w 0x43e12e856709b6 0x1b6c4ca80a31db5 0x114c087886917ea 0x1cc442a85e104ba) (w 0x21a2051c55f0042 0x8439885691d06 0x2d82087c0a30abe 0x147c35180d50666))))) (q (q (q (q (w 0x218c31783388253 0x21a442981290116 0x1b04051810f0296 0x1cc40b688550bc2) (w 0x20ca045c55f0042 0x159442b83e107ba 0x21a442981690252 0x22c1e68ee50296)) (q (w 0x5b442a85e10d82 0x6442af80210e62 0x22e2af80210e62 0x28e0a885310825) (w 0xdba045c08b10c1 0x18d2087c319049e 0x3cb2094c719045e 0x4be246848f007e))) (q (q (w 0x32b2071c26f01c5 0x3b8c402870d023e 0x159a08fc5a30d16 0xaf20b4c52b09c2) (w 0x15ec2c088d917ca 0x17fc42a85a30146 0x3b941bf87310c36 0x157c01086a30ad2)) (q (w 0x1c52051c1690116 0x157c01080a30a62 0xa7414a88568147 0x3b8c38680b7060a) (w 0x41fc2d1815f0d16 0x1a8c30d837f0bfe 0x5a6045856709b6 0x3541828295020d)))) (q (q (q (w 0x1a2c7718d59016e 0x17fc83f85a302be 0x186c43f851f06fe 0x161435186ed0e62) (w 0x8405181690a62 0x2162051c08b0abe 0xdfc2ff8447023e 0x1cc430d8869010a)) (q (w 0x54c420814b0d46 0x840a888530a3e 0x86051808b0abe 0x17641bf87ed0b45) (w 0x8435188550bbe 0x1d12010c08b0c36 0xcf44e0408b8036 0xda400d822303fa))) (q (q (w 0x9ac4dc828f06de 0x6c0a887448147 0x1c2418289b9051e 0x1b8413586a300a2) (w 0xda41118ef2820f 0x47e5be83151686 0x1fcc37d8cd117d5 0x1dcc3bb87550f52)) (q (w 0xc5405f89b882d3 0x97606f8fbc82db 0x2b9426d830504b1 0x186c3708def0e62) (w 0x99e19e87a884b3 0x191215ec42f1bb1 0x10943da43398c1a 0x27021e6cef30f52))))))) (q (q (q (q (q (q (w 0xd0419e81fd033a 0xda414788630172 0x2d0c0b683151372 0x302a0b6c26b02a2) (w 0x1a8c3ca80a3060a 0x214c28f8863033a 0x28e143845502da 0x1d1a07cc42f01f1)) (q (w 0x28c209c5290e62 0x5b435188530a3e 0x41a051c28708aa 0x147c431819d0e62) (w 0x11540b680a310a6 0x147c2098795050e 0xa1c22a816d10a6 0x1fa416340a38d46))) (q (q (w 0x136c3988cab05de 0x41e05188570ace 0x32ac17787e91121 0x215c08385290e62) (w 0x85c42941078146 0x28c083815110ae 0x41e3ef87a48147 0x12342dd853b10c5)) (q (w 0xd0c52f88ed0e3e 0x28c01088690a62 0xf642aa8b6a8147 0xf7c2658411066e) (w 0x1a8c3988cab1816 0xdfc1e2416d8d72 0x5b442c42178c0e 0x136c14383378146)))) (q (q (q (w 0x38c33b43df8ace 0xd142db803f02d2 0x265476d848f091a 0x47c73f84530982) (w 0xd5477285670ad2 0x218c1ef886917ea 0x144376828708aa 0x3bac4cc40e38146)) (q (w 0x160c54a8eab0896 0x1ae437080210d46 0x274208fc0a310b2 0x9e416a83310f1a) (w 0xd3c70841698d72 0x3c7408f8175035a 0xb54351816903e6 0x216413c80210606))) (q (q (w 0x2594086411f8146 0xb5416489890356 0x1efc41041698606 0x5a618182d502d2) (w 0x3b9477983651599 0x1c7c47086310ad2 0x5a419d899511da 0xb5407b885317ea)) (q (w 0x21a405188590042 0x5a60718857023e 0x840b483b710c5 0x47c43480a310b2) (w 0x1e72071c0e310ae 0x38c29888690146 0xa3c00d842281c7 0x147c19b411f8522))))) (q (q (q (q (w 0x5a6071815110a6 0xe4408fc35f023d 0xcde48084931362 0xf141e484770f2d) (w 0x1834032858d088e 0x47a1aac51f071a 0x19d433888ed17ba 0xd54246411f866e)) (q (w 0x218c0b48869023e 0x84028845510ae 0x54c420814b0146 0x47e071815110a6) (w 0x21a207bc2d501ed 0x3dc08f853102da 0x38c0a888530a3e 0x28e051802110b2))) (q (q (w 0x3bf2071c45510c5 0x9640ae40f783fa 0x38c2d780a30bb2 0x1c4c0428eee81c7) (w 0x214434411f8b5e 0x38e071816990b2 0x216452808511b1 0x5b60be837f20fd)) (q (w 0x47a12cc7311075 0x964051802102da 0x1cc4425411f81c6 0x21a20b6c287112e) (w 0x21405185d904a2 0x216408f80e302da 0x5a428f8dee810b 0x2140ae815110a6)))) (q (q (q (w 0x38e22a80858146 0x225c43486e310b1 0x216010808501c6 0xb4a071c15d0145) (w 0x1a4c342872f039e 0x5b61868815023f 0x3b8c38680b715d9 0x168a128c68b0d46)) (q (w 0x243c122907f02da 0x28c2ec86a306fe 0x84071861b010a 0xc920b6c45501c7) (w 0xebc24142599026 0x684086878918c2 0x1a8c12c845b019e 0x5b418182d50d7a))) (q (q (w 0x21407180a30bb2 0x1642010c85f0042 0x21625885110d46 0x21439f8cf70f91) (w 0x8428884b10886 0x2163398fc08043 0xf02051c4591499 0xb4a071c3cb008e)) (q (w 0x76c1e5410d81da 0x4360da810c82db 0x6b416a86bd1e89 0x6d604e87448343) (w 0x2b9c47a823903c9 0x9ec0078a3903f2 0x1e5a12cc68904fa 0x12ac24c42338466)))))) (q (q (q (q (q (w 0x17ec2e943378a8e 0xb0c3934355873a 0xebe0a98a9a86cb 0x12621dbc63b1649) (w 0x3c416643df8cfe 0x104e4e3846a8823 0xf5421c864b1df1 0x187c0c3442383ea)) (q (w 0x10be0c78f8e884b 0x15c223bc6111509 0x1232242c5430a06 0x122e66684030ce2) (w 0x173c2e6804f036d 0x130628281ec8927 0x1262268c04f05a5 0x15145a744dd872e))) (q (q (w 0x13de7db871a89e3 0x13762a284ab09b9 0xe7c7878027001d 0x1514255842b072e) (w 0x140634884988857 0xf7a260c53f0981 0x1adc19b43df8cf2 0x28e28580a2866f)) (q (w 0x146e65288ef0919 0x148e18d830b1dc1 0x14ee68c8ba90f59 0x26622382630131) (w 0x15c635b85471fc1 0x162e7f6804f1d7d 0xede35d8399076d 0xf4a2c6c32114b5)))) (q (q (q (w 0x9343f7459189be 0x1aac06a896e8b2b 0xa0407580b48b57 0x14a447245fb88be) (w 0xb642fc8de68c8b 0x19bc23b85a68ccb 0xc5c14a829102be 0x14401088ae88ef)) (q (w 0x1b6e2a883d88d93 0x24d2371c7411add 0x3f443d447158bfa 0x1cae1c98b630fb2) (w 0x58c5f082010389 0xae413887a88e8b 0x1cac31b8bdd104e 0x23dc19b472b800e))) (q (q (w 0x180c65a47478a8e 0xc5c4f0474b8d36 0x1d8634e88868eab 0x14e23bbc61b100d) (w 0x747aa43018602 0x1b843988ae48a73 0x1e3631783008f13 0x3f1a3cac5171b4d)) (q (w 0x1e7613580bd018a 0x11aa3d2c40712b9 0x291c23547a788a2 0x1f161a38c188f6b) (w 0x1f262df8cc10b79 0x15ba3f4c4df1919 0x140c2b947ed8a9e 0xd5635d83548fe7))))) (q (q (q (q (w 0x28522d5c5130b55 0x3c44084805888a 0x203e06e8b64900f 0x11f2409c4af12cd) (w 0x1bc09048338d56 0x20e613c8ea88243 0x360a41dc7371445 0x14fc6c148438a8a)) (q (w 0x1ba42d08e169097 0x18e42fa868b0dce 0xdaa2d0c7391a7e 0x32fa1b5c57d1f82) (w 0x24a428c57d1f82 0xe6464c409380ba 0x276c7b945f78bee 0x21b618b81d290d7))) (q (q (w 0x21de6a6837f1aa1 0x326a440cc5d0795 0x8041b7488b8d56 0x16044b8488d8412) (w 0x222e22d888a911f 0x15ac2b384030851 0x225618e8db09127 0x11b4235837118d1)) (q (w 0x234e29f8de0919b 0xe1246cc4311a55 0xe7419348ef8aa6 0x23d62858480864f) (w 0x1202484c5131f3d 0x243e355845b019e 0x24d625786091b0d 0x24f601680ab001d)))) (q (q (q (w 0x2fa24a1c31d1ae1 0x213c2b5494b8e72 0x18944c5484f89d6 0xf541eb85248c4b) (w 0x25963018dd092b7 0x2f042a98c85093d 0x221a4b3c4571b3a 0x3c44b348878e76)) (q (w 0x253e39d894e92cf 0x328a4b5c4411959 0x2406c496f975e 0x15ce2a4857292e7) (w 0x25de6b7867d0b8d 0x33d24c4c3a71a2d 0x10ba4c5c6ad15d2 0x12bc6b5499984e2))) (q (q (w 0x173c02781d4935b 0x2b84246404f8b9a 0xdec1ec41d5994a 0x12742698696935f) (w 0x37aa055c0a70156 0x91c33149b18c3a 0x3c435f84a29383 0xee61dc847e938f)) (q (w 0x332a4edc61f1bd5 0x193438449fb97ba 0x2fe434689fd8e1a 0x11aa505c67f0d22) (w 0x29aa3d1c4690f46 0x11146c04a1789b6 0x288635b8bc2888b 0xeda2abc63f0aae))))))))) (q (q (q (q (q (q (q (q (w 0x4a438e43b78bd2 0x201e0ab88068253 0xb3a1d3c3a71a9d 0x3ae35f828101d6) (w 0x85e02f839b042d 0x3a511c0d31205 0x28a66c28d69014e 0x3d621d3c0ef074d)) (q (w 0x32941178a33a0f2 0x25ca51cc6d50e3a 0x2a426c4973801a 0x19ec26c40a988fa) (w 0x28fe0ff836c947b 0x2692521c7311955 0x1b843938e2f0482 0x34945148c6e949b))) (q (q (w 0x2932527c4570952 0x3f2252bc6a30e62 0x2f3c6044a5b8686 0x1ba43cc4a618702) (w 0x122a374c6670e46 0x83411b448b8802 0x19e4617423785e6 0x10ec0494a6b8cfa)) (q (w 0x41e41178a2e94df 0x14d476d88e50252 0xb6c09b41298daa 0xdde00b8376845f) (w 0x28be35e83a12041 0x33c24dfc461137d 0x29ce2f686a90b02 0x1d624e9c46113a5)))) (q (q (q (w 0x1d6613c82a3058a 0x6cc568824105a5 0x2c841ec42418d7a 0x16044b88a81882e) (w 0xa8a543c4610d52 0xb0613c82f30582 0x16a42d283f51035 0x2cc58482971037)) (q (w 0x1a3435485810d7a 0x1184058845f08b6 0xb0454385ce8163 0x160435e80ad0162) (w 0x2a042e740b18d52 0x2c434b86eb12e2 0x1aa435e858104f2 0x2c2414d881a8167))) (q (q (w 0xbf40598759014e 0x1a5c17f82f70dd6 0x9e42c086bd0162 0x33c40fc40b18d52) (w 0x2c435485810366 0x7e414d81988167 0x9e40538241059e 0x160405980b10d52)) (q (w 0x86415340b38d7a 0x66635481830b4a 0x6640fc80e70481 0x9e42c080b10166) (w 0x28bc5de800e8163 0x33c2058c0b10b02 0x34401940b38d52 0x2c62f680b08067))))) (q (q (q (q (w 0x2172086c6bd0219 0x168a0ccc85b00a2 0xff20d9c6a7070a 0x142c4b9402b8056) (w 0x90622c848308fa 0x3b543c784f902a9 0xb064ae83d3111a 0x146a17bcf5d05a5)) (q (w 0x32942d98863035a 0x1c22685d9091a 0xbfe100836685fb 0x1ee4593840b0e39) (w 0x1b5417f8617103a 0x3db427a84e3062e 0x1b5437c82ff862e 0x12f417c4385862e))) (q (q (w 0x1c7438d82250816 0x1b5454283e906ce 0xf6217cc3171392 0x217a230c5030a1e) (w 0x338228dc7410f86 0x19c0118cf50d22 0xf041e384470ca6 0x2252033c4b50be6)) (q (w 0xdfc4ed45b384aa 0xf844ae46eb8d4e 0xdbc1b486fd0446 0x1d723accd191752) (w 0x2732083c395020e 0xfa415f43958cde 0x1b544e486f70caa 0x102c36a86f9097a)))) (q (q (q (w 0x348215fcb2711ca 0x1d7415c47c38d4e 0x80437b475d856e 0x6da100c31b06ce) (w 0x107c35e8049047a 0xfaa40dc5cd0ba2 0x1cd44bb43eb8d32 0x22562a48fa6911b)) (q (w 0x23fa4b8c6a113d9 0x12c449f48ff8a1e 0x212e22e884a927f 0x2592402c15b1009) (w 0x12ac1934965896a 0x221e34c8886864f 0x41a4bbc6bf1821 0x55c40841078082))) (q (q (w 0x255e2ff89569023 0x1d120d1c6990345 0xf542fb47458bba 0x7762ee81dc8bef) (w 0x252a2cac5951de5 0x14443349db8886 0x28be7ce847693db 0x13e423487ff0df9)) (q (w 0x28ba3ffc31d0182 0x3752517c0070bb2 0x119c6e181d30c22 0x13a540c31706e2) (w 0x21a431c894b0d6a 0xdc46d582a4809f 0xa9c1828f6c950f 0x13c4338993016e)))))) (q (q (q (q (q (w 0xdc412c8611150e 0x2c40598bbd1942 0x144354817d04ea 0x160422180070bb2) (w 0x215c0ca8992809f 0x1b546a1419590b2 0x144433885910ae 0x14dc3dd4259889a)) (q (w 0xbf47d784bb04eb 0x219c1cc86d507b2 0x1fac02882591c4a 0x16140de85e51032) (w 0x135c003804f0b5e 0x168469e9042950f 0x160426b8a8710d2 0x9d2543c0070bb2))) (q (q (w 0x1b5412c82fd1f5e 0x9d6028886710d2 0x9d412c853505f9 0x966028886710d2) (w 0x9644a581cd1d7d 0x1fac22185d9150e 0x1c0de85e51032 0x13e02785af0b0a)) (q (w 0xcec06e83e70ced 0x113436a8b2714ee 0x9647d7907684b3 0x123429b8edb0daa) (w 0x16140288867089a 0x18b4447838d0b5e 0x1c2ec85810b9e 0xac26b42598d7a)))) (q (q (q (w 0x28bc42b402b8c3a 0x9d622185750f26 0x3c8c06e896d164d 0x3cb40e1826914ee) (w 0x7c00b85e50cee 0x205c3f288270002 0x1ee43f387bb13c6 0x1b547d7844d000e)) (q (w 0x70c02a82c087cf 0xbfc7b68c31068a 0x9b471382890516 0x1f8c1e986d50abe) (w 0x3fbc7918f8a80ab 0x19dc04f80550f5e 0x1f9441389930bca 0x1eec3f183e7102e))) (q (q (w 0xb8c3dc87bd0fce 0x75429a85370f46 0x6344f686d51f5e 0xaac05886bd04b2) (w 0x1c2ec844d0d82 0x13c2c085af0b0a 0x3ebc0ca83d280ab 0x11a427180550daa)) (q (w 0x18446f54195889a 0x75409786791eca 0x16042d780070bb2 0x37aa0eac44d1ff6) (w 0x96633c892d084a 0x6343d981ff0385 0x124c2e782e7043e 0x70e308864d1eda))))) (q (q (q (q (w 0x7ec77c862d063d 0x9640e185a7030e 0x5c13a85e50cee 0x205c3f28011003e) (w 0x1f9c3f189e309b6 0x14d43d187b907a6 0x6541b881d50a52 0x161422180070bb2)) (q (w 0x3ebc02785810b5e 0x11347fd80550daa 0x206a008c05110ce 0x18ec2a680178732) (w 0xdf44d840558886 0x49c0448076832b 0x19541b6830502aa 0x35ec3c788271e46))) (q (q (w 0x1eec0ac81010686 0x16bc2af885307a6 0x11347fd86d51f5e 0x278c4c940778976) (w 0x1952044c003013e 0x2243d782eb05ce 0x1f8c3f288270cee 0x1dc3f387bd0f76)) (q (w 0x1e8c27c84db0b5e 0x1b547d78ffb0976 0x18ec00b4077889a 0x1764097852907b2) (w 0x3ebc2d78443000e 0x5e2268ffb0daa 0x30f47b282090251 0x27b47fd8077002e)))) (q (q (q (w 0x1aa40598bbd032a 0x17642268011050e 0x16042d78585000e 0x33142634011809e) (w 0xf3c2718c3d1eca 0x1541ec4017889a 0x13c2c080070bb2 0x173c11a849280ab)) (q (w 0x2c8c43f40778cc6 0x1dc31c88df1136 0x19e4354802b0a2e 0x1541be861d032a) (w 0x1c2ec844d00a2 0x4402785810886 0x226156846a80ab 0x145c04486391ec5))) (q (q (w 0xdf430e802b09b6 0x2c435e8c7307b2 0x1c2ec844d00aa 0x4402785810886) (w 0x1ce437388988057 0x1561408102809f 0x44015804f10d1 0x141c2a1876c8023)) (q (w 0x3ebc7fd87a28057 0x219c42986d509f2 0x2b32044c44d00a2 0x35ec10085b1055e) (w 0x218c36a8faf0686 0x1134028800710ce 0x21a442c84bb0022 0x2ec10987fe8207))))))) (q (q (q (q (q (q (w 0x214a05dc44d157e 0x1ce422180bb0056 0x44081858510c6 0xae42c805110ce) (w 0xdb40a58f410ae9 0x91c10585a706e2 0xcec1a7861f1a26 0x1ae437385410e4e)) (q (w 0x2ee22185d90e72 0x12ec2c2808910d1 0x1c226802b0176 0x3c06e80548113) (w 0x389c498803514ee 0x215c1e980c5017a 0x3ebc05b8e031ff6 0x113443486d51326))) (q (q (w 0x2241b883830976 0x113401580bb10ce 0x28202ac00700a2 0x248a081c5431c9a) (w 0xe1417e833b0a52 0x40e08182d510ae 0xf14031805f1041 0x40c06e8a77071a)) (q (w 0x56402a824510d2 0x161422185d90112 0xac433844d0176 0x177c42a800700a2) (w 0xae0088863000e 0x1ee45668523204d 0x1563f1831f0c62 0x5f470188e30b4d)))) (q (q (q (w 0xc143088f6c8113 0x3292044c1f30112 0xd3c59740bb85ea 0x21643aa88568207) (w 0x4a626b817d02be 0xf620e1c73910d1 0xce20eac8691b96 0x4a443483d90a96)) (q (w 0x21540e189ed0056 0xd0c10080548253 0x3fec42c88631556 0x4a436a80171f5e) (w 0x27b40088585089a 0x4a600880070cc2 0xf62081c6b90205 0x344c31f820b09ae))) (q (q (w 0x40c221861f041e 0xac434854f0bb2 0xae0e180070252 0x371453b86730831) (w 0x31405e82070722 0x28bc54287171c4e 0xf4c42b8055070a 0x3ebc7fd82ab0176)) (q (w 0x4a40448585002e 0x1b5422680070bb2 0x4443189ed0056 0x4600880070d86) (w 0x138c7b28cc7002d 0x440ae4017800e 0x18547d4402b800e 0x31c02ac2f9150a))))) (q (q (q (q (w 0x1dac00280010daa 0x41b43f18f2d10d2 0x239c29484070b42 0x5c01585af14ee) (w 0x219c008886111d6 0x1b5402a400180a2 0xdb411880fa80ab 0xd0c6bd8f230c6a)) (q (w 0xc94009801910b2 0x109c02a8857018e 0x1dac3c787f1104e 0x41b41e987bb0fc6) (w 0x11342af86d51ff6 0x23ac00b802b0b5e 0x144433801110c2 0x6000809d01ba))) (q (q (w 0x3fa2009c54f0b41 0x55404680590076 0x2ec4593836d0462 0xc6c29180691f52) (w 0x1d7c1ba858f1eda 0x6f4000906d1326 0x1e3c3b287e30daa 0x109c2d7812f07a6)) (q (w 0x23ac00b87bb0fe2 0x21a47fd801110c2 0x144433802b0026 0x6003855f089a) (w 0x200cccbd140d 0x4c434801909f2 0x1134028886710c2 0x1c1c0158011000e)))) (q (q (q (w 0x286a000c011000e 0x8d42e740119346 0x6635a868b143a 0xc9c1db827f1af9) (w 0xee0fa8af88057 0x15646289f5118d 0x1ac416d869f1025 0x1b5c25e86f880b3)) (q (w 0x22f402888b080d3 0x2365e981c48113 0x3ee2f683830b51 0x4a617382e5056d) (w 0x36ba0aac07114dd 0xeac03b41c3819a 0x160435d85cd02fa 0x1aa42f48deb1942))) (q (q (w 0x8262fe8d8a80ef 0x16e2118c14d1ae9 0x8445942598b6a 0x5642b9427580a2) (w 0x101c7fc42898a32 0x10142018ca48517 0xabe2a187f2855b 0x106c31581f50c95)) (q (w 0x25940ef8a1b0efe 0x110c2598d6f1ed6 0x24ac343869d127e 0x18246c542c18c16) (w 0xbae09a872685cf 0x3d426282d90f15 0x182c6c5400b8016 0xf041f98c9881eb)))))) (q (q (q (q (q (w 0xbf62898d3485eb 0xbfe13c82d51695 0xc7e2ef819711e1 0xc9e080850709b1) (w 0xce622c85031a21 0x41a04cc06f0131 0x3b0c5bb8a770b6a 0x278a06fc00701be)) (q (w 0x329a060c0c107ba 0x18e44c541078c72 0x155439343858e6a 0xb5c36643918dce) (w 0xf3e2858e708757 0xf9e7388d391ef5 0x26ca202cc5d0785 0x1dec76b441984f2))) (q (q (w 0x113c22883d31c3a 0x93c65d44258cea 0x86c1fd862a884f 0x18547a58f6c8437) (w 0x113e298876e87f7 0x324a246c7391d69 0x2bfc68144bb8742 0x148e0ef877e898f)) (q (w 0x2b6201cc2630071 0x148c6f2457382b2 0x822291c3f307ee 0x944e742098d36) (w 0x3de22bac6911aa2 0x185c7b245a189d6 0x31922d8c82507a6 0x1bc54745b58a52)))) (q (q (q (w 0x1796340870c8b73 0x2f022f6cee11709 0x18d635c80f10ab6 0xc7432ac7590ad5) (w 0xf8437a470d89e6 0x16c23acc4ef0aca 0x32042e0475f8f66 0x19d422586710572)) (q (w 0x1db61a087508ecb 0x1c6a386c1510e19 0x316c15d477f91d2 0xd0c0cb85df1796) (w 0x14062808bf88f17 0x265a3c7c62d1419 0x63c04647af8e7e 0x16042f48492811b))) (q (q (w 0x22fa249c6b50c72 0xf8c51847b99cb6 0x65c1ca871a87c7 0x210c1ec43958686) (w 0xd1c17847bb9096 0x22da178c6dd04e2 0x12ac280434789da 0x266a280c6bb073a)) (q (w 0x2cfc42b47bd8e7e 0x1fc613989988fcb 0x269c66f80471bc9 0x150c19340478886) (w 0x15444d48968864f 0xf9466145438dce 0x1bf43ffc5930fe7 0x3142348e3903a6))))) (q (q (q (q (w 0x13ac5518a8b0cda 0x143c116481384d6 0xe6e1cd83c0845b 0x271a40bc4a712cd) (w 0x9bc79d481b8ab2 0x210e1fb862a9043 0x2172425c3231ed9 0x226642d888f8002)) (q (w 0x226e439800110e1 0x22c602280430591 0x8b245bc53f1a65 0x4459422d8962) (w 0x81c14a48df917e 0x185a471c3211eda 0x10a61f084291d46 0x23a627584f310e1))) (q (q (w 0x128a478c4db1ce1 0x8c0074931990a 0x9d613a88be92cb 0x205a364c6c91175) (w 0x13bc7b848178d7e 0x262e4e983d892cf 0x33d43168e6710d1 0x264e2c085c70bd6)) (q (w 0x219c4c984af10b9 0x11644ea84809327 0x136c275885b0366 0x2c442b831710da) (w 0x19342c085a502be 0x18ec4338993105e 0x17ac2c08cf50d36 0x6cc77481a28367)))) (q (q (q (w 0x127a0d1c8590162 0x155449141b3858a 0x247c371885e893f 0x78a0d1c1a30d36) (w 0xb72106c20d0422 0xc6c3d94211850e 0x21c402888728bd7 0x1fec26d886a905f)) (q (w 0x21b634889388ff7 0x217a491c3bb10a5 0x362c0cc49399652 0x1e4c2bc49938d32) (w 0x110c2fb82950ec6 0x264c43383171242 0x2154430885b02ce 0x1abc49581a30d82))) (q (q (w 0x217c3a085cb10ae 0x17de49c82d90be2 0x216249cca450255 0x31fc43745f78bee) (w 0x1994005818a9327 0x1341ce83b504c2 0x1a042e988f91bea 0x6b412186d10cfa)) (q (w 0x172c0d186af05b2 0x2172005c5f110b2 0x171c43482439cce 0x17dc33e8cf50c5a) (w 0xed62f8869910ce 0xed42f884af0da1 0x1abc14281b28b8f 0x1b1449b88590bee)))))))) (q (q (q (q (q (q (w 0x19f433f86af0b8e 0x219a0d9c3b50be2 0x1d8425782858332 0xed60d98d6f0d5e) (w 0xc5c48e84eb03a5 0x1b0442a886102ce 0x172c42b85f70346 0x6cc6b7800b0be2)) (q (w 0x348a005c3b510b2 0xe8c2e841b392f6 0x14c442e43b58c76 0x1cec43385f718fe) (w 0x1f7443845c78016 0x27e457987f88ccb 0x2b4c35785c704f2 0x21ca340c85905ae))) (q (q (w 0x29c721800f01a2 0x2a0c43946c581ba 0xa8c56d8a45131e 0x1b123eec4eb04f2) (w 0x32c2362c7dd01da 0xb5c58e8b070cca 0x14c4722887104f2 0x171c34086c5115a)) (q (w 0xb5c569813710ce 0x2c39d88590bee 0xc5c551885a826f 0x17dc43385c78daa) (w 0x4dc42b800b0e76 0x262453080668ccb 0x12d400585f7073a 0x1abc2f88a7f05b2)))) (q (q (q (w 0x199442e806790b2 0x133c54b8c1a8d03 0x2c6412140b5816a 0x12d42fb84830d22) (w 0xc5c14a80b700ce 0x1ccc005873b10ce 0x1abc53f82d910aa 0x215c42c85f10cca)) (q (w 0x39c05a4067826e 0x19c1c0800f08b6 0x3dcc05b8269021a 0xc5c28d833b052a) (w 0x219c43088550e66 0x29fc25a82d90d02 0x1abc09b88570cca 0x17dc2af85f10346))) (q (q (w 0x19e005873b10b2 0x216c34f895110ad 0x219c03385f70d3a 0xeaa033c00b0e76) (w 0x19c43440b58d3e 0x1252005c00b0e6a 0x39ac433406784d6 0x1cf46b6413780a2)) (q (w 0x86431541a38d32 0x18402e800e8433 0xeae295877c8487 0x1a7422b84a908f9) (w 0xf643cc8624892b 0x15542ae8351125e 0x1cd42fc8c65070a 0x17441f683c886a3))))) (q (q (q (q (w 0x8bc42d43ed878e 0x133e5568868845f 0x1154433835186a2 0x2174259885f045e) (w 0x17e40058abb0cb6 0x2a117c85b0d3a 0x25e40e1435186a2 0x6cc4b7800f0aa6)) (q (w 0x63442983a7076a 0x21a436a8a0918d6 0x217477a8457111a 0x1a742fc800b06a2) (w 0x6ce16d885710b6 0x219c1f584551dcd 0xb6c42d86c10366 0x217c25986e28367))) (q (q (w 0x8bc42d869d0366 0x38400d87528367 0xa3c14887d703de 0x9ac4f882b91d86) (w 0x1a7c16d8ac281c3 0x1b542268d42845f 0xe9c2c389e0874f 0x1fac6a143a7862e)) (q (w 0x1b541d385e31032 0x1b04017801310d2 0x8bc42b81bd0b5e 0x21740d9844d0016) (w 0x6cc232828510be 0x8be01e879c8027 0x664433835110b9 0x4e00981b308ca)))) (q (q (q (w 0x27ac1ec405980b2 0x1b9431081a9076a 0x1a642fc873b1c1a 0x13b443388530026) (w 0xd4626d81b309d6 0x273207ac0f50025 0x3d433e8355031a 0x9ac1a8885f0026)) (q (w 0x3d6005805910ae 0x214c07a883b10d1 0x12b40d188671542 0x6cc2fc835110be) (w 0x16442b826b0026 0xad207ac4db0016 0x68e13582b7045e 0x289443484af1119))) (q (q (w 0x4c02c885701ea 0x3740c68c8280b3 0x219a07acd931412 0x4c02c81b3926a) (w 0x1b4434f82dc8027 0x17c400582ab0dc6 0x217c009891f0e82 0xadc3f882ba80b3)) (q (w 0xb7622c88f4845f 0x2ab44348735020d 0x1abc0a98841088e 0x41e2f880590016) (w 0x2ab463a85b510d1 0x133a1a8c00b00b2 0x164360891d111a 0x217408383510016)))))) (q (q (q (q (q (w 0xd0c1c28868820f 0x17c402c800b0676 0xd564f28a8486a3 0xaac257886d192d) (w 0x9c5c4400b8016 0xe7400584bb070b 0x3f244208447095e 0x17c442a835100b2)) (q (w 0x21ca005c013020e 0xc244ae40138a3e 0x2c3b3886680b3 0x2e0058866820f) (w 0xfac1a8c4af0331 0x51a005c1070016 0x482083c07f06b2 0x3f40838b73148a))) (q (q (w 0x38b401341078196 0x10c02583ec8243 0xd6618e88728097 0x262a180c40b0601) (w 0xbac58542838506 0x19fc33d85471a3a 0xe2c004811285d7 0x15bc70982f50a46)) (q (w 0xbac2a784430dd2 0x24843678cb50cf6 0x24ac2af800b0d82 0x1cdc11487370d5a) (w 0xb6c42b41138c1e 0x272408882908453 0xb6e18e826b1286 0x77c27f854d0c95)))) (q (q (q (w 0x25cc0fb8cdf1ed6 0x12043848e81023a 0x18841c5411d8a22 0x17c6728ceb1bca) (w 0x11c1d4856d0012 0x1a1c08e89bd082a 0x361c36386830d0a 0x2ca4305800b0d32)) (q (w 0x11e3a084b71292 0x4433482391341 0x2d1447e837d07ea 0x182c005805f1bca) (w 0x11c22184b70e82 0xfd447e411d8226 0x2d141e081df1a26 0x110c005811d19be))) (q (q (w 0x182c3a08d8b1652 0x77c577411d896e 0x105420d8c99168a 0x4740fbc44307aa) (w 0x182c3a084b71652 0x7d43158d12823b 0x286c4d082eb8472 0x384a1c5c4431932)) (q (w 0x8e468983f50a92 0x47434d838b1342 0x2c0898741008e 0xe9e22184b70c16) (w 0x199c00881df1bc9 0xe9c4ec41df8886 0x1a6c0ef864b0472 0x182c00581f7023a))))) (q (q (q (q (w 0x110c59484b70e82 0x192a08ec113008e 0x17c41e81df05d6 0x1a1c66f8415127e) (w 0x1a7450c8a130582 0x12dc5948047023a 0x1d0430581130016 0x1b1c3588198808f)) (q (w 0x219a08ec6990e7a 0x214a08ec11d144a 0x144428988671286 0x15bc42b84db023a) (w 0x110c4a4814b0496 0x11c3a089ab0ac6 0x44c434860f096e 0x117c074849c808f))) (q (q (w 0x4761a18d728227 0x10e41be816d09ad 0x77e19e876c82db 0x215a0fbc51f1a69) (w 0x3ed4363424b983e 0x184c3f342c18d62 0x2fc71d874d1dfa 0x1bf433686d70172)) (q (w 0xc8c71c86f91372 0x100455340b984d6 0x2fe19180b90df2 0x3ebc37a858f0f45) (w 0x96415c42eb889a 0x29dc00e82eb0cde 0x1c2d0813701be 0x2d7c42b40df89d6)))) (w 0xbae2ae83bc84b3 0x36f21d3c945001d 0x3b58be6 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,123703179010133),(3,66527433515093),(5,2040039),(8,77380550686333686760734917),(9,9335047914476721061916),(11,563016479982411861),(12,77078282337941882249027756),(16,139102516093015),(19,1044953874766020741),(21,127008962781399),(23,92915712581717),(25,59244043621148172366184581),(28,12483698833),(29,138551150108828),(35,16711950505),(37,70126220915314025257164935),(39,140203236532443),(40,16979255381),(42,69521647351997886754103337),(43,9740317738225044078596),(44,27203708975711764993114141),(45,779215654804922503),(51,68723168157716),(52,68725852823612),(59,71939794170730649237242037),(60,53332622876701),(61,9408979022453585797303),(65,990909030104211589),(66,468430990323638319),(68,1139536064413335652),(69,3099219652963989602310),(70,3837170492802037260324),(73,936836693155217543),(76,779210707002597512),(80,67102135280663800793243798),(81,140202431127709),(82,8486529217774857560160),(84,41543324325933788479261859339272626310),(85,4990076945549871644891738849583251),(88,127008962437301),(89,1044961022799421613),(90,9187586561773535682741),(92,309512818325280985032323039261),(93,38388006931717495716503634),(95,2535533960992348403912193870200861),(96,247615211824328711122280751125),(109,9076843046387410395302),(111,20771641845888924028664703099580252182),(112,3726634149045950914598),(113,1044953874766004359),(117,968375087236694163),(122,574474001885821943895132921909),(123,2028389529189993293027295000412166),(124,932341890627543176),(125,9003051565393433100421),(129,1153061707239055532),(131,77077212170040840950014097),(133,70126220505421030774784055),(134,1040435979809603719),(135,24741763350557),(137,1108007568621101203),(138,51131451678741),(139,727940178934492593807220351012),(142,572025875844210720),(143,8375677594009993519254),(144,8560302679978654875781),(145,8228238735114278961292),(148,33539064520726),(151,30831076793430702073430092),(152,3726512548007116963846),(153,8228238752157111845004),(155,53332153114644),(157,563003285842878496),(167,85771571437601),(170,923325895078453383),(174,126459139006569),(178,4058752127205888040982),(180,139650191335511),(182,8560320693276914426025),(183,9187577550723842760873),(200,139644487065687),(202,134155922612429),(204,16980295892),(205,9334881264245931032604),(206,468430991934283783),(207,17531416839961858464342022),(208,1040435979809628329),(209,3173222820734921252885),(217,16711868540),(218,3099179117818564100100),(223,77380034168461628520775712),(225,9003002018649833971859),(233,563000534983155748),(234,9445777920713299460222),(236,12396648918379894784076),(238,463926290647785513),(239,213859239911468),(240,604172472168369241219746988180),(246,1153045214564942040),(247,222105577119788),(248,8412417925680926089244),(249,1031427681043259561),(251,1139529467276009605),(256,68727664525357),(258,70126220757660545743331415),(260,136904567431383),(262,8560140531697485947046),(263,1153052362061512877),(264,101717040758837),(265,463918595878346759),(267,8449568166842706763911),(268,1135037413527748797),(269,138554371768461),(276,136901614182452),(278,123709353992340),(279,2287643987311497232388),(280,34087612162065),(281,76473081477279882985767057),(283,12819341489),(288,73752555643291295095881863),(289,9799082121),(290,125907236135081),(293,140204712845364),(296,626468994877572400713564594212),(300,9002857885867223064628),(302,1787976884513071108),(303,463922444504784918),(307,1769949291864244268),(314,1139537163924217958),(315,69827176136751),(319,127008694296791),(321,74357940935334443680751763),(322,14363033724),(324,9445872500154570563741),(325,69827377619015),(326,257522056647699677509469937670),(335,1139547610023633080),(336,4686035998007800537120),(340,828761848849604741),(342,69827377635407),(343,9445746396066469290144),(344,140754602934447),(350,8560329700476303057032),(351,572025878998401084),(352,77380439978842148375814294),(355,140202699505868),(356,855785096552431766),(360,9076653869361651949718),(365,572025875844210717),(366,9002997515050206601364),(368,139103053717710),(371,136905574064343),(372,348487696004407812768870949045118603436068),(373,9408771827179080302737),(374,1148557008570138820),(375,1148557008100360373),(376,571990141984759834),(378,70126110248360382821957830),(379,74962477469975819721162902),(380,572025878998401077),(382,1013428677709635717),(383,9002835366219214913669),(384,4095609582160590848076),(385,959367338091946117),(390,12819292332),(392,12819243040),(399,4464575975085928947734),(402,1040432131384615062),(403,1126023616599310493),(406,1139529467276009619),(411,1148541614467727558),(412,125909182669013),(419,9298113844446847803421),(420,571987392802971689),(421,69822142816288),(423,140200551833772),(424,139104932798676),(426,4612172464368526991396),(428,963856090553565245),(429,76774980719650129333895310),(434,633902378359595177779555393687),(437,3837386693622570016800),(443,1459212463857246217),(450,70125667499476617041993862),(452,70126147164368727669645445),(453,42540448221148541441108033903078834380),(456,1153061708849963198),(458,572017632728244265),(461,8560262142083846406279),(463,999917878961954951),(466,999917878962151559),(467,999917878961651844),(469,53332421566486),(471,53330340814865),(474,130857387614374),(475,127008962699471),(476,8117540287063730061449),(477,68725181423645),(486,1967616585244909200079824204693544),(487,8449595191189451284628),(489,224306412503116),(495,1103503968993730758),(497,68727664648261),(499,4645216557236566517705732846297222),(504,1153052362061488304),(509,4686036001857030864941),(514,981903479311728776),(518,9408839381174900383916),(519,70126184012817578937352326),(520,9076766462650938220722),(521,414377898989232148),(524,7932928714644005372054),(526,9445872513898263322677),(529,9371990951015598104741),(530,314462765019928638537383469100),(531,68722496970784),(532,4021840612566875078672),(533,1044958823038181559),(535,17531453724441157293981700),(537,123709689569425),(543,140204712927415),(546,1153061707440652433),(551,572025878663061551),(554,139103724535895),(560,123709890928846),(561,127008962683044),(571,8560320682276428357652),(575,990910679573102740),(578,8302021240249244057760),(579,9261364524272049627284),(581,468430991934496847),(582,1148541614937571541),(585,9408879935012090527912),(586,1121517267924459716),(589,999917878962077846),(591,9408825870374608806038),(592,140202229817479),(604,9445872513898264248477),(607,2515276312909971341079932716826660),(608,9445872500154771898583),(610,70126220793698691430146184),(611,609138741132487128346504085672),(613,1148557005885464733),(616,74356280566225577106915463),(619,15369609380),(622,1108009217821393103),(626,3837314625581896466439),(632,9445746396616225120463),(635,4685968447862754230310),(640,8781695141207990845655),(646,9335151509363181977757),(656,9445872513899338244253),(668,255036504018761268568699232277),(669,1783494178089844768),(670,4649007398023202455628),(673,77077138554231571340304516),(683,140204712845519),(689,1121520016770400425),(696,1148557008301646014),(697,9445746394416664912029),(698,574473397090852727759310225545),(700,77379554463061319026475165),(703,68726255484973),(709,140203236565127),(710,562979093835259945),(712,15053106167432971141196),(714,3320778767723590533169),(716,240188478467435059386320781341),(717,9224218816401005322303),(720,563003285574426692),(723,1062977070777794724),(725,1013428127954018461),(726,572013781216305193),(728,123315045737117300424278060),(729,68722228437009),(732,7674624745370176069774),(738,32989308690452),(739,954832948380311605),(740,743151116342337574),(741,1153058409375260853),(744,1071984270166769830),(746,140204444524728),(754,9335178530961013309619),(755,10469482549),(757,1842040971165384750),(758,2576168108166508437493298183389228),(759,37782953708079374922121269),(765,968374535534575763),(786,1153049061714428077),(793,1153061709118496958),(794,140202162692279),(802,122604070346814),(803,9003033546046249164948),(804,1148555360443424943),(808,59243416400319521383055493),(810,37782510945688110338900000),(814,85770296336469),(816,126451958226985),(865,126455112474729),(868,1139533865389334624),(869,9445854497301537136824),(871,1153058410315161825),(872,1153058409375531192),(877,1148540514956067020),(879,819724959559196759),(885,127008962683053),(887,12483657775),(888,15503843494),(893,222105442885678),(895,455617249159622868925638058020),(899,125355600846953),(901,1153060608667254972),(902,563003285775695901),(903,1148536666665402575),(905,9371981942711529709673),(906,1153058410315161784),(916,1153061708313116862),(917,772468305686171296656277982380905747113042722044642639876),(919,1022421581367271574),(930,463926289976598566),(931,9445881514501254865094),(932,216055242866692),(933,140204444524760),(935,9187541525778134745284),(936,213858904293420),(938,68723168157732),(939,9335151509363719110844),(940,563017030140936269),(942,88859811125191751070040070),(943,309515236103133249541041930284),(944,140754200477909),(945,98966516178965),(946,609133602643964089856338354214),(949,3252501),(951,69827377741871),(952,3350805),(954,3252503),(955,139103724937380),(956,9445881522746249633949),(957,3350807),(959,4685968441264476553278),(960,906210193720700407676339077161),(961,85768417034300),(962,4058752127206894723113),(963,631425893412187144059192344604),(964,140204712960188),(965,549710667369640007405794680873),(966,314470321470442572765213671500),(967,77379812681405018284089436),(969,1013408883010084885),(970,8302034751047588905117),(971,9335043388883103547537),(973,3350821),(976,3252519),(978,28715308972093318854197292),(979,50583239294995),(980,216057927548972),(981,14646976032994075500562),(982,217707194990636),(983,9335124485567065891024),(984,222105241501740),(985,224854020571180),(986,563000536660934676),(987,3350833),(988,9408979005958091751510),(989,74357239914028594649202823),(990,9335065933273479381197),(991,855785096552456327),(992,37478951172067865758367772),(993,75566940564456010818404530),(994,69826370822199),(995,136904567095422),(996,98531513050719486512644174),(998,14315123785353289572356),(999,9408979015304477073461),(1000,4058752127206894788649),(1001,77380587552798587014054061),(1003,55528894382125),(1005,3252551),(1007,3318087),(1009,222657145061452),(1010,9408969982263881269300),(1011,217709342736460),(1012,68726725288027),(1014,9445881507354093748432),(1015,405368501919383568),(1017,490947339595644932),(1018,3318097),(1019,68727664844845),(1020,99515802632220),(1021,534854476883333206077973372969),(1022,3318109),(1023,490930295487635460),(1024,4095636594410358423596),(1025,123709890871453),(1026,123709823836305),(1027,8191322743263783526545),(1028,454896551404675113),(1029,1139536614303375508),(1030,9408961008055076266200),(1031,9076766473646993301527),(1032,8191178622027387027601),(1033,4612122914324514005045),(1034,12282159236),(1035,139102651064503),(1037,968389382498730167),(1039,1153061708849987756),(1040,549493036447866899),(1044,1139531116745236676),(1045,9408695258289840373905),(1046,463901001746030614),(1047,1139528367697264668),(1049,8117540287063797563573),(1050,3837377668281373466665),(1051,117111210000518),(1052,77078245471472032650027189),(1054,125909182619784),(1055,604183654732200676539210301577),(1057,1135037413527888044),(1061,572025879400980509),(1063,563003285440143392),(1064,468430992873742368),(1077,4612140932571314167849),(1083,574473397201542190603923783812),(1088,1044954974814503048),(1089,118479379365666524575940649),(1091,139104933036245),(1092,1153060608197550268),(1093,972894630655205523),(1095,123709420413013),(1096,1139532216055480524),(1097,12396648917279309037584),(1098,123709488275639),(1099,140204712976565),(1100,123709421158521),(1101,8301998720048258031644),(1112,855785096552194183),(1115,1153045214430716119),(1126,77380587539208613629698068),(1129,9076811514592278274198),(1132,9187491980684071469263),(1135,8486515701484524347494),(1136,463924093772251215),(1137,572025875709927444),(1138,69827377741886),(1139,51682885672982),(1140,954848891298914397),(1141,68726255427661),(1142,69825297276990),(1143,8449613206687674122437),(1144,1031441426750275677),(1145,1031448024222597253),(1147,1153061708313116883),(1149,810733704968315012),(1151,1153045214564884685),(1152,51682885394454),(1153,959353042293014660),(1154,1044953874765750405),(1155,34088551882774),(1156,8302034749398522790045),(1157,77380661434362020106969276),(1158,9408839395470833500310),(1159,990910679572979859),(1160,6936791011218812985484),(1161,123709488226454),(1162,9002984002601855647877),(1163,972894631594729605),(1164,3136216737647807332357),(1165,495453140528439366),(1166,14563606612),(1168,14563606624),(1169,85770296270901),(1170,77380661366798127675728055),(1171,1148553160883421371),(1172,140754602811564),(1173,9445854497302006997205),(1174,1112516666678870180),(1175,17114325164),(1176,74357129242571351646634134),(1177,1148519072331612310),(1178,16980582615),(1180,66497598583873594096517260),(1181,1121520016703504534),(1182,98417364869254),(1183,1099002018432434381),(1184,9445881522748867313852),(1185,572025875844038685),(1186,122060287959175),(1187,69827176415287),(1189,9408884439714115485872),(1190,140204444491933),(1191,139104932765880),(1193,74356280539203979342659716),(1194,387322213545590788),(1195,1148557008570056885),(1196,30240126828564),(1197,1135030266232430748),(1198,3320765255823988736044),(1199,1035927981732978822),(1200,37782363340203724858834988),(1201,1139511872942481555),(1202,81923415285894),(1203,314474553005990655443782287404),(1204,118210855846020),(1205,923334141616988300),(1206,9076626847213796114495),(1207,1040453574210543748),(1208,1139538264443338957),(1209,98966516703367),(1210,12818186272),(1211,968378385771675814),(1213,121510330744989),(1214,1040432131183337622),(1215,1153060607593390268),(1216,1153060606586618013),(1217,1108004270019068039),(1218,972894631258988691),(1219,30239724216352),(1222,138544975421525),(1223,10469777441),(1224,1148557009711014095),(1225,6715317473098133651510),(1226,69825498669118),(1230,46733808001044),(1231,1819484488779169821),(1234,9445881522749001547998),(1238,140204444647639),(1239,119861063303365),(1242,572025878662783005),(1243,117110136283270),(1244,32989040254996),(1245,572010483016982557),(1247,74357940935342691024519315),(1248,1071986469257216049),(1249,972894631258988692),(1250,8043753310768690602132),(1251,999917328870719671),(1252,69827377725500),(1253,136901613240372),(1254,69822679760934),(1255,1044961022799683748),(1256,139100905971886),(1259,1044953875101622408),(1261,1148545463832289456),(1262,1044949475913162761),(1263,105007051849766),(1264,32989040255012),(1265,3689754181594427990020),(1267,1121496924677243028),(1268,572010484829143110),(1269,139102919516317),(1270,8322211925),(1271,4058752127206357917734),(1272,34088551882790),(1273,139100905914525),(1274,463926291520200745),(1275,468429892288651341),(1276,74357940746170613403664532),(1277,3837386691972967055367),(1278,9335178535360335151292),(1279,3837377660034230853670),(1280,74355948497810652302508182),(1281,1035897736974999593),(1282,77380034150470326601253037),(1283,69827377856604),(1284,69822679785510),(1285,76473118420327971163889852),(1287,1013430876934627488),(1288,8301953676907440742550),(1289,1153058409375523029),(1290,1013430876867526816),(1291,122610378350624),(1293,77380550686333686760734924),(1295,1108005919353659542),(1296,1148557009174118615),(1297,117108525670534),(1298,69827377725493),(1299,414377898519330836),(1300,9187478466036428349572),(1301,83017289097254),(1302,74357940935341591244529842),(1305,314474552378742799696000426030),(1306,81919790981188),(1307,9002857885867559002276),(1308,38388006882170751916015677),(1309,8449437548707872874653),(1310,9039904516195934159002),(1311,34088954470432),(1312,68726725247027),(1313,140204712829133),(1314,103915996954781),(1315,68725651431484),(1316,563000536661000252),(1317,463926292660953093),(1318,77380661434359821083853020),(1319,1121518367771648213),(1320,9002839869819446468756),(1321,71333560125763489279221905),(1322,1121499673590669476),(1323,9408979023552426246357),(1324,1121500773102297238),(1325,572010482681323537),(1326,69825297104947),(1327,572008833883758630),(1328,1040449725718372535),(1329,436900846605959197),(1330,83019436843078),(1331,9408965512754617868478),(1332,1148553160883396798),(1333,140204176105638),(1334,68727664771101),(1336,75566940623001156840734867),(1337,127008962420909),(1338,105007051751446),(1340,4686022489958167199788),(1341,30240126844950),(1342,9002984002601855197205),(1343,1121531562716471480),(1344,70126146709430938404036629),(1346,68727664902197),(1348,62870636653085369849487502),(1349,563000534983155732),(1350,572010484829044787),(1352,8449599696438547423365),(1353,68914527372429977790414868),(1354,75566940623001156706558099),(1355,117110270566547),(1361,563017030140862524),(1362,9076811516241478590614),(1364,623995531322313148935049543828),(1365,69827377741879),(1366,572025878663061559),(1367,9445746397715198877729),(1369,69827377668125),(1371,9445804950009323200717),(1372,9445795942808659026095),(1373,1121523864994226360),(1374,936844940499099784),(1378,66497856833787026402869393),(1379,1139538264174731440),(1380,1153061709118447799),(1382,38387490413869084560539692),(1386,69521019982603231002017926),(1387,1153045214162182304),(1391,846777897163235461),(1393,9445881522749001294014),(1400,9408852906269715513494),(1403,7674638256169058189457),(1405,563009332753956893),(1406,8449437547608159789189),(1408,9076626847213997645974),(1409,76473819184913246393303190),(1412,8523251547150365401238),(1413,9408852906269715611798),(1414,828762946816958503),(1416,544992186539229222),(1418,1040455223477846152),(1419,6494006103054195196039),(1421,116558702747783),(1422,1121500773102297223),(1423,9335174021313602404500),(1425,562996688168853533),(1427,69827377872958),(1428,16711950520),(1429,1040455223477338247),(1430,1135007172124975158),(1431,9445881518899099844780),(1432,1135033560404377661),(1433,77380661402821421431185430),(1434,1153061707843354796),(1436,9445881518899099713708),(1437,140202833862860),(1440,139103590686896),(1448,1148541614803321039),(1451,4361173682034490242070852326752391),(1453,69825297080375),(1454,1153061709319880919),(1460,31131979875570177766735876),(1462,752158315597078564),(1463,4058752127208773836841),(1464,495452590638030889),(1465,1148517422460141725),(1466,118209647976595),(1469,53332421550148),(1471,572010485097603104),(1472,140204712845502),(1473,9445881522747390746814),(1474,38387896242240906133602348),(1476,118207634522244),(1477,1026918033095172228),(1478,1139531666433941652),(1479,990910129817165981),(1480,3837386691973973729321),(1481,73752592536779443454517405),(1482,9335025395928627847325),(1485,122609976590540),(1486,69822679752751),(1488,7674638256169058181253),(1491,855785096552431751),(1492,8389361723),(1494,9408965508355497582782),(1495,14429642884),(1496,69827176046639),(1497,74962403673991226116571284),(1498,4575283472122610548780),(1501,127008492937429),(1502,1044961022799421573),(1504,1108007568553975958),(1506,1153061709319749815),(1507,1148557008100319422),(1509,4685941425713019543593),(1510,968374535333134468),(1511,118209782145156),(1514,68725651152941),(1515,563007134804648013),(1517,1071986469190107312),(1518,468430992672219143),(1521,1139538264443338916),(1522,3837386691975785865248),(1523,1135029716073300092),(1526,468429892825489444),(1527,454892702778163205),(1529,69825297104955),(1530,8523595835),(1533,140203236540631),(1534,125352446599209),(1535,572024229395554336),(1536,69827377455136),(1537,108312969494662),(1539,1148555359436914878),(1540,127008023158934),(1541,1148557009576755388),(1545,70126220825214540153864254),(1547,572024229395554366),(1548,69826370846779),(1549,5111771402567281864138860839272596),(1550,1013428127954239645),(1552,932341890627543180),(1553,127008023109777),(1554,4021840617514677665836),(1556,76471494859125663271723153),(1558,9334908288592877338781),(1560,222105241526313),(1564,140204712566957),(1566,68725584339004),(1567,563005484933161020),(1568,4648863265240792809516),(1569,1148544913472413846),(1570,68723436609568),(1571,9408947493957323702462),(1572,972895731106373767),(1573,140202162692231),(1574,1148557008100057269),(1575,38386863166017186210103340),(1577,468430992873914404),(1579,463926292258414633),(1580,1153061707843215536),(1582,1786065),(1583,1153060608197230779),(1587,633902378211985201893505482950),(1589,68727664812061),(1590,1824027674583752780),(1591,1121517267924459668),(1592,1148554809748152533),(1593,135255434215631),(1594,563003286044188704),(1596,1148536114828992693),(1598,563003284902903825),(1599,68725987065885),(1602,119861197504711),(1603,69827377766429),(1604,68723637747741),(1605,118211795656837),(1607,1108004270019068111),(1608,136903627808949),(1610,8560262145932203794567),(1612,70126110225840185393381574),(1614,1121531563521802424),(1615,8191178622027588354190),(1618,69827377872990),(1619,77380661402830224840327313),(1620,9408974512256620175567),(1622,936844940499099788),(1623,1153061709118619823),(1625,7859141737249454276765),(1626,1148554810553598168),(1639,9408902454662783434928),(1640,32988368994321),(1642,130300517253180),(1643,1148538315999994054),(1645,110016861721360227189096492),(1646,4021840609816753848364),(1647,1035950524204638342),(1648,9187451443338951557268),(1653,1153060609606852828),(1655,62870636653085369849487496),(1661,1040432681274671254),(1663,6457112614906776092808),(1664,9076770979996407218326),(1665,609136019573626447386241253544),(1666,436900846203306001),(1667,125908847091925),(1668,1121530463204860088),(1669,136904567349432),(1670,2250741493062791380996),(1676,68725651120160),(1678,1153045214564901024),(1679,52232909922324),(1681,9003002018649834406021),(1682,9187469459386929922181),(1686,69827377725469),(1688,4464575966839121977352),(1689,1153045214564942039),(1690,990910679572783237),(1691,9408965508355497320620),(1692,8117526774614909689990),(1693,76473118393303624419164336),(1694,1148545463832297679),(1695,1153061709118496990),(1698,1153061707440578750),(1699,30240126771220),(1700,46732801359901),(1701,46732935602205),(1702,1031443076219551892),(1704,70126147096801536703266948),(1705,468430989786751023),(1706,1153061708313141438),(1708,9335178530960543547549),(1710,1013431976714764448),(1711,1013430876934693021),(1715,9076770979996205965462),(1717,140204444647640),(1720,69823015346208),(1722,34087612186641),(1723,1076417492459208774),(1725,69827176546359),(1727,1153058409174278328),(1728,9445881507353825247377),(1729,9076798002144061571207),(1731,1139547610493419735),(1732,7563957791726800871560),(1733,1121530463204942039),(1735,9076770979996205637767),(1737,69822679785494),(1742,139102651064525),(1743,1044953874698895496),(1744,118761685901447),(1746,15101255815),(1753,9445804952206936891567),(1754,1031443076219043987),(1759,8302034751047790600349),(1761,68726725247029),(1762,68723033915428),(1764,1148557008569802909),(1765,1153061707910340784),(1767,81917643251765),(1769,125908511531215),(1773,53330475188253),(1776,9076798003793396162710),(1778,1044958823105200264),(1781,1099008066954502340),(1782,7932955736241568268438),(1783,140204712960220),(1786,8523224525002509721750),(1787,8302025743848535490655),(1789,9335178535360133562461),(1790,8449437548707872800916),(1792,9002857885317668872340),(1793,1031424932129874068),(1795,1148517422661345425),(1800,8523251547150365376678),(1802,125359158239381),(1804,1837528577726980174),(1805,140203236311206),(1808,1035953266741813289),(1812,563003285440069692),(1813,123709689569486),(1819,563000534983090213),(1820,563000534513369133),(1824,1153060608801571021),(1828,7932928714643804070023),(1833,140203236565207),(1835,136351858475049),(1836,125908511531156),(1837,140204712976574),(1838,9408961009155393257656),(1840,9261373532570748764310),(1841,631423777755100336306609701014),(1842,9408961008055076266168),(1847,1013431976379072662),(1848,1031445275242807444),(1849,563003285440184340),(1862,544996034964398118),(1863,544994935452770340),(1865,454893802491289620),(1866,1837521980522930254),(1871,1153060607526084765),(1874,33539064520742),(1880,139103322218702),(1887,140203236565158),(1890,563017029335531597),(1893,14315123789751604518916),(1895,26296165952668867930267652),(1896,9445746397714998100125),(1898,68727664771117),(1899,10256777048639016419346),(1900,999917878961578119),(1904,38386900045993434027507756),(1905,1022438075987951764),(1911,8486529194685113376822),(1916,1071984268623061157),(1923,139103053660317),(1927,999917878961954963),(1928,9445872504003733618864),(1930,454892702778335252),(1932,29017651170518961356374044),(1935,1918587497101152796676),(1943,463904850171043881),(1945,3726656680787848798228),(1955,4685941425714160394281),(1959,224854221955118),(1960,1139547610493419704),(1961,572025875844210736),(1967,3173087706696638316548),(1970,68726725238869),(1971,1004372540053184550),(1974,69827377856572),(1975,572025878663045180),(1977,454896551270432809),(1979,572010485164728400),(1982,68723436593188),(1983,572024229798355023),(1985,68725584339012),(1987,3837377684775725506565),(1993,68726724976693),(1996,9076653868811761819798),(1997,27203708975711765798461486),(2004,222109872152620),(2006,982955826473883111824445194263),(2011,554003234286264358),(2013,240189082819664412155060797484),(2016,468430992672546863),(2017,1148555359436857534),(2018,279256165937225769),(2020,53330475032593),(2021,53332018634781),(2026,633902377325937933076073472041),(2030,468412297619251205),(2037,69521425837986203972141206),(2038,140203236565190),(2045,572025877991931983),(2051,140203236532407),(2056,1010190507854859483463891394592),(2083,29139474292756),(2084,454892702174257172),(2089,8389492795),(2092,468400752277233669),(2111,139103590449316),(2113,382836208453361669)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2752634 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xab615685330ac9 0x215a1dec5f313b5 0x35442b43eb8b56 0xfd62a288d887db) (w 0x1c92200c43d0f79 0x207a20ac6411b66 0x13cc54544bb8ab6 0xc5c54544cf862e)) (q (w 0x146e52c885689ff 0x215a291c39107b1 0x137c2b3427d84fa 0x51c11b80908a9b) (w 0x35606a8938828f 0x215a197c32f10ad 0x5d442b41818302 0xa96152885682eb))) (q (q (w 0x215a154c2a910ad 0xa8c42b42d185a2 0xb5e16b88568547 0x215a153c2a710ad) (w 0xa1c06c456d9222 0x346068885681b3 0x215a065c0cb10ad 0xa6442b40cf819e)) (q (w 0x35e06b88568533 0x215a14dc29b10ad 0x1a9442b45878d3e 0x16ae35588568b1f) (w 0x215a2dac6a910ad 0xb5442b417b82f6 0x9e613c885685ab 0x215a13dc27b10ad)))) (q (q (q (w 0xcac42b43298652 0x5f60be88568657 0x215a0c1c18310ad 0xa1c1714185830a) (w 0xb7e14382de85c7 0x62a0c3c287030d 0xa5c42b418b850e 0xa7614e8856852f)) (q (w 0x215a199c33310ad 0x28dc42b43318662 0x17c652a88568bc7 0x215a2fbc9f910ad) (w 0x279c42b45f9948a 0x172e2e588568c1f 0x215a315cadf10ad 0x2aa442b465b94a2))) (q (q (w 0x199e4e888568ccb 0x215a340cb0110ad 0x2dd442b469f972a 0x1aa641f88568d4b) (w 0x215a355cc4d10ad 0x2ecc42b46af9872 0x1b8e48b88568d8b 0x215a372ccb310ad)) (q (w 0x2c7442b46e9936e 0x1d3663c88568e67 0x215a3a9cb8f10ad 0x28ec42b47679922) (w 0x1df657e88568edb 0x35423cccdc910ad 0x322c42b479d850e 0x1ef670188568f47))))) (q (q (q (q (w 0x215a3eecdfd10ad 0x34e442b47eb9c0e 0x206670088568fe3 0x215a40fce9f10ad) (w 0x3e6442b43038606 0x20fe58188569077 0x215a436cb0910ad 0xbbc42b440d881a)) (q (w 0x1d8e143876285df 0x215a3fcc7f910ad 0x2dcc42b4325864a 0x7860f0885690e3) (w 0x215a0f9c1f310ad 0x225c42b488d92c6 0x23d65de8856912f 0x215a47cc95710ad))) (q (q (w 0x68442b419b8336 0x115614384548343 0x215a47dc28711f5 0x20cc42b48fd921e) (w 0x20e641c88569067 0x215a445c88b10ad 0x2cc42b40338066 0x1e4e14387928167)) (q (w 0x25ca120c2870481 0x2c442b490f850e 0x1de03b88568163 0x15d220cc41910ad) (w 0xbfc42b4575850e 0x2d605a885685ff 0x21da041c08310ad 0x29cc42b4287850e)))) (q (q (q (w 0x41e083885690ef 0x215a488cb9310ad 0x26745f740d581aa 0x2c459485786ea) (w 0x160407d4917916a 0x1c6c18088e481f7 0x246414a43018daa 0x13cc05c4919818a)) (q (w 0x14bc05f85648173 0x22fa05cc4f30172 0x21c205fc91700a2 0xa9a2b2c5f9158a) (w 0x3472194c27b0652 0xc2c2f549178a8e 0x247e69a89028bd7 0x24de22b84a70e1d))) (q (q (w 0x1f8c6ed810f1f51 0x195c1fe493982a2 0x23ec01180290796 0x20cc2a488ff154a) (w 0xdec22b893f0cf2 0x307411684ab086e 0x28f41ec4029886e 0x2a9447d812d1a46)) (q (w 0xa422b84ab09ba 0x244c05483d8825b 0x19e43418d2311f6 0x2a601484570956) (w 0x3782096c12d1ab9 0x244c1ec853f0152 0x12ac00688fd014e 0x348c007400d8052)))))) (q (q (q (q (q (w 0x369422b84ab0cf2 0x3694374400d801a 0x12ac2a4800d025a 0x342218c1c801b) (w 0x1eec41b847e801b 0x115c00684810cf2 0x1362054c4ab0052 0xf6429f8de1015e)) (q (w 0x19e433d84dd0152 0x12ac014800d0902 0x2724433400d88ae 0xf6407489128053) (w 0x2a6006850f0a06 0x11e41e18ed912c9 0x2bc48a800e815f 0x36941cb83df08ae))) (q (q (w 0x110c054800d0956 0x140c28783d90a8a 0x234c1ec400d801a 0xe0c01284d7125a) (w 0x3212054c4ab11e6 0x1e32057c5050a2a 0x272459388e509ce 0x4b427d89c8825b)) (q (w 0x564768412d863a 0x3c106862a8787 0x39c076830d098a 0x6b416a83250342) (w 0x23941008ee0841b 0x19cc5c843df8daa 0x161c17343fd856a 0xe346bb88f685cf)))) (q (q (q (w 0x12ac2a38af11616 0x154439144378e72 0x309223cc6b70dce 0x1bdc7bf84ef09be) (w 0xff2240c6d50df2 0x226c43d43fd832e 0x18742ff85a2898b 0xf94212437d86fa)) (q (w 0x1f0226cc46b08de 0xd0c1b48d930252 0xb410a81868253 0x1a1c496874f19c2) (w 0x4c46042158d0a 0x1fea009c317062a 0x5f42d344dd862e 0x17fc44045038c0e))) (q (q (w 0x13de1a184f68a1f 0x68c4f081df0f99 0x2a04714453f818a 0x181e27584ff062e) (w 0xd6446083050f11 0x195e18682c88c57 0xaec01f827301c9 0x65c2ef83fd139a)) (q (w 0xd0c3d688010eea 0x19e61f78524807f 0x133a270c4e10b31 0xc8c37e4599816e) (w 0x217c0a7856a8647 0x108422184470e47 0x136c2ff837f0782 0x22a4267886e8e9f))))) (q (q (q (q (w 0x24f43e186bd12b2 0x11642668d4d016e 0x118c0ca815f0a4a 0x1224010895b0752) (w 0x1dd62af874f0d4e 0xdfc170847710f9 0x396405b8dd30bfe 0x367441483d88f1b)) (q (w 0x219c3ddcdd306fe 0x217472c878d0b32 0x144436445998eea 0x1e362cc885e8eeb) (w 0x18c01185751a99 0x2dc23b457586fe 0x3c6da88670f87 0x1dd43c6883d0aea))) (q (q (w 0x1dd62cc85ff06fe 0x16643ba800d10bd 0x21ec42588dc8b33 0x1964509847911b6) (w 0xf2c2d386110c9e 0xdfc011802d0a1e 0x237232cce590bfe 0x236c464887b136a)) (q (w 0x196447d8a29121a 0x196622b800d1cb2 0x1b34211816d030d 0x219426b85ff1ad6) (w 0x19e426b83cb004a 0x196426484970a4a 0x1a9c006839d0f76 0x16643a785ff06fe)))) (q (q (q (w 0x108e2cc886482db 0x11c3a082150ec1 0x197a10ac5ff06fe 0x8544ad861b0e76) (w 0x103c1d483b3082e 0x1d3c0b684230016 0x14920b6c5ff06fe 0x1a4402f837d107a)) (q (w 0x9046a6880b050e 0x1a9c0b68009121e 0x3620b6c5ff06fe 0x11fc348845b0712) (w 0xdfc353816d08fa 0x367c1ec416d8bfe 0x1e74007837d00be 0x2a440e1869108b2))) (q (q (w 0x17fc1bf86a708fa 0x10b410b41c382da 0x116c1ec879d001e 0xe6a10ac5ff06fe) (w 0x353210bc3d9085a 0x142c10b82151206 0x17fc0b681c30a3a 0x15d4287424186fe)) (q (w 0x5b40e1850b0482 0x3a0b6c5ff06fe 0xb74348821711ea 0x1a9c1f689c31a9a) (w 0xdfc0b6888b0bfe 0x906445800e8387 0x38a143c37f02da 0x1b8a10bc2170872))))))) (q (q (q (q (q (q (w 0xa1a1c4c8f50d22 0x5b41c4837f042e 0x108439142878bfe 0x20cc26d83390386) (w 0x3c071844708b2 0x5b44458389050e 0x21a20b6c37f0bfe 0xf640a780a31eee)) (q (w 0xfb41e741c390ba 0xa1e1ec814f08b2 0x70e25381c30ad5 0x3dfc4718a390901) (w 0x2dc05188690daa 0x13bc26f84591ce2 0x219c1ec8863029e 0x136c2c28561050e))) (q (q (w 0x111c21c842d0386 0x21a20a7c16d0842 0x214c2b485310146 0x217443383d909e6) (w 0x111c0e1814f0673 0x129c2108439085a 0x8442e414f82da 0x5b4253814f0387)) (q (w 0x14c41f68872829f 0x39c40168569030e 0x129c2b584db09e6 0xa1c01681868713) (w 0xe2450384db1ce2 0x193c43385cd0d0e 0x1bac43486110c36 0x16042318fed1bd6)))) (q (q (q (w 0x17fc1bf86a7029e 0x10b421c84470842 0x23c20a7c16d0762 0xc5c23b81d3016e) (w 0xe6e1bf85ff0713 0x53e0a7817d02be 0x15aa1c4c37f0711 0x1bb425382870672)) (q (w 0x142c1918852850f 0x1f0c738432389b6 0xf6430882870646 0x10842ff814f0b4e) (w 0xdfc2168439088e 0x70c433414f82da 0x53e0b684a7029e 0x217a0e1c45907b1))) (q (q (w 0x10e421681c3029e 0x299a0a7c16d0962 0xb4a143c3910c9a 0x10e1e280450086) (w 0x107c493808703f1 0x1342022c63f0aba 0x60c2d3404d809a 0x12c442f40878c3e)) (q (w 0x219a19cc16d0647 0x186c19c83b1955a 0xece0b684a710ba 0xf3e0b684a710b9) (w 0x4e009802110cd 0x114c7bf87591471 0x19dc42e88630a62 0x39c414780130daa))))) (q (q (q (q (w 0x140c1358959016e 0x37ac19c816d094e 0x1a9c2d1857b0d22 0xdfc1d985a702be) (w 0x27742e040138bfe 0x177c0e3c197038e 0xec2207c885117e 0x57c009840f0042)) (q (w 0x168c6f585a70af6 0x17fc1bf86a70766 0xce40a7816d094e 0x218c36181c68027) (w 0x53c2ff837f10aa 0x137c7528f9a838f 0x1bd437b81c509de 0x219c0cb88e1011a))) (q (q (w 0x184442a88630d86 0x19ac338857b0b46 0xdfc35381c70ce6 0x23601083390bfe) (w 0x18dc41390530f51 0x14c0e48d5303fa 0x16fc1c6838f078a 0x1b0c43381971722)) (q (w 0x15ec308885510c6 0x2340af89cf0b4e 0x4c0a785ff06fe 0x103434b40538042) (w 0xf646e286d30992 0x8ec26d8a410dea 0x1ad475f81c307ce 0x34f42c58fed0926)))) (q (q (q (w 0x219c0af88690c22 0x118c0ca8deb0dd6 0xdfc35380530b02 0x8415580130bfe) (w 0x197c20d889080a7 0x290c17687311bde 0x2362ff837f0c36 0xf3a0e3c685188d)) (q (w 0x1d540be405380a6 0x15740e341fd82be 0xa1c1ec82ed8c7e 0x135c4e785a70d16) (w 0x230449781fd125a 0x129c2ff88c3011a 0x914009814f02da 0x24ba1c7c37f00a6))) (q (q (w 0xbb41bf8053048a 0xbb414383d885db 0x1a142ff84d70b4e 0x14c122892f0d16) (w 0x7f4433424586fe 0x84029824503fb 0x4e0098869071e 0x273a10ac4590429)) (q (w 0xe3c010801303fa 0x169a009c5ff00a6 0xc5c0af805399aa 0x136c2ff837f0736) (w 0x2174010886708e2 0x21620fec16d094e 0x166c4ad42458026 0x18b4325871b03f2)))))) (q (q (q (q (q (w 0x19a432f868b0472 0x1be430883050b46 0x219c26d86d5140e 0xbb63a1808710d2) (w 0x16fc0e2862d1381 0x205418682f7031a 0x2214342857b0bbe 0x9d42d1815f030a)) (q (w 0xbb430d907f0042 0x91405887bd04f2 0x12c425a84a70d4e 0x21c0b68475029e) (w 0xbb61bf85ff03fa 0x2a5c022804d001d 0x23d4266852507b2 0x11c425886a71072))) (q (q (w 0x21c1a7827902da 0x7f435c837f0bfe 0x18740a782ed011a 0xc1437e8866808b) (w 0x12d4022859f0d8a 0x53c04684750f7a 0x5b426d81fd05da 0xf62022c6110d4e)) (q (w 0x21c428e850b0c92 0xc7442982f78d16 0x30921c7c4db0dfa 0x346420183e10a56) (w 0xbdc4c7856b0ace 0x168c433838f09b6 0x1a9c2c2885d008a 0x1ae41bf85ff010e)))) (q (q (q (w 0x23419c81fd094e 0x21640b6814f05da 0x16ec4f440138026 0xdfc23b8866808b) (w 0x53c04680b70bfe 0x10e0268042811b 0xe34026ca8d0525 0x74432b41fd90ba)) (q (w 0x29c0fe83c503b6 0x5b425380b7029e 0xce4046886902be 0xdfc2d1861f030e) (w 0x17fc12289cf005a 0x273c016800f0d4e 0xe2446040a78bfe 0x17c1e2838d009a))) (q (q (w 0x186c30f8187014e 0x168c0af802d10d2 0x17fc1bf86a7139e 0x11cc05b8339029e) (w 0x1360b684a7011a 0x944239839b1181 0xdfc0af816d094e 0x29e026859f0026)) (q (w 0x37477c811f030d 0x1c74480862d0676 0x19bc05385310e32 0x9140a785ff0526) (w 0xb40af804d016e 0xb619c808d10d2 0x1c74007833b0085 0x2dc2678853019a))))) (q (q (q (q (w 0x17fc36a86930d0a 0x219c0268245029e 0x14c41bf802d20fe 0xce40b684a710ba) (w 0x214a026c08d10d2 0x219c02680d3099e 0xb483f80b70672 0xc34021402d86fe)) (q (w 0x1e143d9404d801e 0x13bc19083d312ce 0x281c7b685df09be 0x230445f88851f26) (w 0x105c69b886913d2 0x941e2838d19be 0x187c1ff8c730012 0x8540bf86110c36))) (q (q (w 0x1a1c346844b0386 0x39c44e785a306fa 0xdfc353802d1dc6 0x53c0b684a70bfe) (w 0x2612280130672 0x23d4343845b0099 0x4c0a78ee31ce2 0x9e41bf85ff010e)) (q (w 0x1d5a016c2450012 0x186c83f85a3053a 0x4c2ff837f0d4e 0x28ca009c02d0012) (w 0x21e422785311efe 0x137c27984ef06b2 0x184436a8a071eda 0x1a1435c85a310d2)))) (q (q (q (w 0x13402186e8809b 0x21c0a786a7061a 0x2c413c837f0bfe 0xce401683ed094e) (w 0x219c0b682450012 0x2ae433340098026 0x119448e40138e02 0x198a016c16d0012)) (q (w 0x1d409940438c86 0x1d62218908809b 0x20a046c7391a89 0x1a3436986f909b6) (w 0x1fac0358c20814f 0x47e2f58cd081a7 0x31fa099c52d0a99 0x1b5c2b5870d0806))) (q (q (w 0x1d820a7c4f30df2 0x1acc367416d8d66 0x2d635980b482ff 0x4aa020c041033d) (w 0x16c20cfc06b01a2 0x28fc1b441db8806 0x352433a88cc83fb 0x1f643e442158186)) (q (w 0x306438d87a90cd6 0x9460c282a6848b 0x241a149c631164d 0x14fa01ec9f1007a) (w 0xc5c27f826b1c72 0xbb655689ec853b 0xa9a17bcb9d0799 0x17bc7144321946a)))))))) (q (q (q (q (q (q (q (w 0xce627583171b86 0x18844c0841513e5 0x18dc3e4437f8872 0xe3e06288568713) (w 0xe6e39f83330e15 0x3b3c473852f01bd 0x25fa06fc9ed026e 0x1d8c42d43b18a2a)) (q (w 0x1e7c1a082668767 0x1404e875d120e 0x1adc25d426784d6 0x3c41f8a70878b) (w 0x178c12c858302ea 0x37d42c7866703e6 0x1afc34082791c92 0xf3e7248bcc879b))) (q (q (w 0xf7c1ae83770395 0x1c3798bed0b3a 0xf9e2f587d50616 0x184c1ef835d022d) (w 0x21543d083e7140e 0xa9c40c87ad02be 0x9e415583050616 0x45e36a87f70b56)) (q (w 0x13f44f4844b0105 0x29e400783d10516 0x3ea4770810d0ffa 0x136c309833b067e) (w 0x45c4e48f6d057e 0x9e40828a9707da 0x1fdc003885b0b5e 0x20e36a80b110c2)))) (q (q (q (w 0x12c4116848507b1 0x2104224815b022f 0xffc42a86e90b66 0x217c3f181a1021a) (w 0x139c27d833b1f52 0xc744e482bf09e6 0x16bc13c808310a6 0x21843fb800710b6)) (q (w 0x214a041c6d50162 0xdb418e814b00ea 0x2ec413b885f0a52 0x20c1a2844f0ede) (w 0x1d636a800710b6 0x1d42ec820d0e0d 0xd741ef40758162 0x1f52041c30b0492))) (q (q (w 0x7141bb81930bd6 0x314c1f180830396 0xa9c40c815f10aa 0xc1418e885307da) (w 0x16ac23286d504f2 0xfb450781168107 0x217c42984b10886 0x32945c2896709ce)) (q (w 0xd9c0a5833f1dc2 0x136c36a827706de 0x2a5c0ab8af6822f 0x12c40ad8df6841b) (w 0x13cc273885f170a 0x1b54223820d10a6 0x30042f6415b89b6 0x83636a814d09ce))))) (q (q (q (q (w 0x1b9400783530f7d 0xc0c1068853152e 0x210412a885505aa 0x184c08b824702b6) (w 0x20c0148f6d04ee 0x21840ae857d07f6 0x219c36a82790012 0x26433807510c6)) (q (w 0x217c0f983051545 0x1c00086c302ba 0x1b5403a800910b6 0x662004c86910ce) (w 0x2624480090042 0xf3a014c02d02b9 0x1d616a83250606 0x9e401480b10e0e))) (q (q (w 0x1d613c80748107 0x3cc0d883531bd9 0x18b42f98500822f 0x217c000885d164e) (w 0xe4529415b8a52 0x3f240e2884102be 0x21543838bb10456 0x3c430883251002)) (q (w 0x214c18283170616 0x14cc42e8a07164e 0x56c2988c6b1546 0x7ec2d785850daa) (w 0xcec186834d11ca 0x1eac04f846a8073 0x1eb456684c30cee 0x184c30a83170616)))) (q (q (q (w 0x2c9c50389c90c62 0xe4431857d11ca 0xe636a82ab0676 0x138c42f80010601) (w 0xcec01c84eb09ea 0x16bc17c80b08073 0x3c07880a8813f 0x12ac2158f0f073e)) (q (w 0x217438e85290bfe 0x56e43086d50002 0x60c1f18a350d89 0x18c42da81f319ba) (w 0xc5c185831b061a 0x2a8c5038b27060a 0x218c0ad885f09d6 0xcec01c8861013e))) (q (q (w 0x2f0201cc6d50d82 0xa8c35f85290586 0x16ac1f6885d11ca 0xc5c42982790012) (w 0xcec37c8305063a 0xe442d86d50e22 0xa62d78028813f 0x259c42e83eb10bd)) (q (w 0xc5c18588530012 0x220adc711063a 0x45409682572092 0x15843db8f19029a) (w 0xd9c1f48e19184a 0x12f40ad83691eda 0x18c4100862f013e 0x1c4419d88e5164e)))))) (q (q (q (q (q (w 0x27e01c885b0daa 0x1d436285c910a9 0x21741f68bb10456 0x242d588531002) (w 0xc1418e830b0636 0x2c9c15f840b05f2 0x1b5438886c111ca 0x20c42e407590c6)) (q (w 0x27c03a82f90012 0x1c4419d803910b6 0x1d653e86f88073 0x21a2041c1f310a9) (w 0x3be201cc03906ae 0xb4a04fc5f3088e 0xd1c43e411581ce 0x144461412d91d2))) (q (q (w 0xe7419b415b9172 0x7ce1be83d88363 0x1d7a0f5c1eb10a9 0x5f442a420d9d8a) (w 0x95e156842482fb 0x21c2156c5a113d9 0xb0e55e87eb19de 0x26e217cc5df000d)) (q (w 0x385410b407580ea 0x79c42a42178a12 0xc060e38bfa83cf 0xc0e392831107e1) (w 0x1eca188c16706a9 0xda41b7833f049e 0x20021a3c34b1e9e 0x29746bd834d8816)))) (q (q (q (w 0xfdc1ec43558cde 0x6c0da43778992 0x33fa0dac907007a 0x3c438806b004a) (w 0x1fe4073860f0cb6 0xb5c399851b0596 0xd5c35c82790b0e 0x216c2d586a8873f)) (q (w 0x69411a80070122 0x1ac438815d00fe 0x1fe400782a90efa 0xb2c42e80ed01ce) (w 0x1ae413c874d1266 0xf3e1cf886506ae 0x5240fa807d0371 0xf461ab855b100e))) (q (q (w 0x1fc11a84410129 0x1c42d851d01aa 0xf6403883d110ba 0x9e4169849f05d6) (w 0x219436183570d72 0x15744bd8122812b 0x18414b865081ab 0x25ec1ec812b070e)) (q (w 0x28c069806180d6 0x1fe4007800710b6 0x3c407680e710ba 0xf3c16a86c3012a) (w 0x21044c7839f10ca 0x2560a5815102a6 0x3c091c4b105f9 0x355211ac0e701da))))) (q (q (q (q (w 0xb5c39b82ff098e 0x216c00088650b0e 0x1ae413c80d1046a 0x3c078885d06ae) (w 0x131a11ac0e701da 0x39946aa85d9005e 0x21942c382d70e6e 0xd5c35c82790002)) (q (w 0x96401d8d02805f 0x10cc6c0429784f2 0x216c1918739055e 0x214c0a68841005e) (w 0x52c078885d046a 0xb4a017c09510be 0xd5c017883b1fd6 0x1ae40a582790a9e))) (q (q (w 0x401c017c09510be 0x34c03082a2812b 0x219c60380a7060a 0x16ac01080a301aa) (w 0x1c420885b00d6 0x1fe442f870702a6 0x684432885d001e 0x9e41ab810d01ce)) (q (w 0xbc058800b0296 0x186082809501e2 0x184053c98f10bd 0x401c0534061812a) (w 0x19ec7e140d3805e 0x60400382a710ba 0x15b428e800f10b6 0xbac037856507b2)))) (q (q (q (w 0x1fe438381531082 0x414005886510be 0x17e4438814b093e 0x2541ab810d12fa) (w 0xc94058827901a6 0x17da030c02f00c2 0x2204ac5870d66 0x1afc069c85d00c2)) (q (w 0x26004885c81ab 0xc3415489531cdd 0x3c42a486a505a2 0x34e13c80d501a6) (w 0x2d5a06ac15310bd 0x1bc13c800f04c6 0x1a94168830d0552 0x21040a586bf01e2))) (q (q (w 0x18400480d301aa 0x2c5c5c585f081a7 0x17e43b6806f00b6 0x1a0418680d10ff2) (w 0x1acc28d8095059e 0x4140a5827910ca 0x16e06a884101a6 0x17e40128cff0595)) (q (w 0xa8c152806b061a 0x3c2c386b30cb6 0x41413c88650ff2 0x210402d80ed01ce) (w 0x96069814b01aa 0x940698b2910c9 0x2c6c2c7865a804b 0x2401c889510ce))))))) (q (q (q (q (q (q (w 0xc34053806104f2 0x1d04365405b804a 0x219435980951636 0x9407680a700b6) (w 0x1afc004886480b7 0x3b402d82d10a36 0x12ac4b7405b80c2 0x199c1e682590372)) (q (w 0xb4401c88670b1e 0x3c42a484190d02 0x18413c80090d7e 0x1ae02d8025014e) (w 0x24ec256856315a9 0x6e204ac00b01e2 0x9e41678681008e 0x5ba023c00b0d66))) (q (q (w 0x199414b40d38b0e 0x2c13c86e9053e 0x51a076c6b30b0e 0x4e409e806d0046) (w 0xec18681e1027e 0x34c0768199052e 0x11c073800f04b2 0x214c0a68841012a)) (q (w 0x16c053814b04f2 0x219435985870016 0xf62011c02500d6 0x201428a85051226) (w 0x214c0a6884101e2 0x219405380610012 0x219a012c02305ae 0x225442d80251566)))) (q (q (q (w 0x2194434800910a6 0x8c16b8061014e 0x145c50889c6804b 0x1cc153812b0cfe) (w 0x3c2fc80a10302 0x524024823d0ff2 0x37b435281050a92 0xca01dc0f104f2)) (q (w 0xfdc1f9821d011e 0x3c1ec812b0302 0x404197806f0ff2 0x51440380490102) (w 0x37b435281050292 0x2392023c0f104f2 0x136c37c805b86be 0x16c551406b8daa))) (q (q (w 0x1ac3a986d510b6 0x217c42080470a52 0x52c01c803b01aa 0xb5c432800910d2) (w 0x11e01280610046 0xf640cf8155001d 0xccc35285591e0e 0x98c10e405b93d6)) (q (w 0xccc3cb829b0c46 0xe92035c06f03ea 0x3c5448091077e 0x46436281810416) (w 0x1ac78380810286 0x210402d880700de 0x3c416a814b01aa 0xccc2c780090d4a))))) (q (q (q (q (w 0x1840238867004a 0x16e01182d710ca 0xc3428c86230735 0x11c433805b0076) (w 0x1840a588650012 0x26012802305ae 0x492011c06f0125 0xdda012c0fd0196)) (q (w 0x1cc4355894115c6 0x163c35c834f1816 0xb142eb403b8d5e 0x151431d83a30946) (w 0x1cfc1d840478d7e 0x186370890a80b7 0x313a035c0690a99 0xc82036cbff0266))) (q (q (w 0x1be2758e29060a 0x219a047c60d10a9 0x12d41a840918d32 0x28613a80be812b) (w 0x27b205fc0d51081 0x16ac48840d38542 0x39e63a89ec81ab 0x30a2076c02d11f1)) (q (w 0xe0c28740fd866a 0x43637382868203 0x2aa08cc00d1a75 0x5c4f640ab815a) (w 0x2a62ff80a8802f 0x4a056c6d504ed 0x182c42a40138e06 0x4ce1308854824b)))) (q (q (q (w 0x215209cc17710a9 0x181442a413d82ea 0x50e3008854827f 0x21520a3c5f510a9) (w 0x99442a415585b2 0x5d60e6885482df 0x21520bbc25b10a9 0x17c42a406580ca)) (q (w 0x5ee0bd885480bf 0x21520d0c2d510a9 0x69c42a41a5834a 0x6a60d48854834f) (w 0x21520d7c1af10a9 0x5e442a41ad835a 0x18e031885482f3 0x21520e6c1d710a9))) (q (q (w 0x74442a41cf839e 0x6ae0d5885483a3 0x21520ebc22910a9 0x7a442a41e183c6) (w 0x7960f2885483c7 0x6e20dbc1bd036d 0x6f40c441b9837a 0x61e0de81868313)) (q (w 0x8420f4c1bd05c5 0x5f42d441bd837a 0x6b42e9420b8b6a 0x18c47e0871a8423) (w 0x8a62ff8606843b 0x84211ac23b036d 0x19d427242118d7a 0x397211dc28f051a)))))) (q (q (q (q (q (w 0x8ac1aa42598d5a 0x8ae15b82bb04e2 0x15ac20180690ca9 0x1fa4503853c80d3) (w 0x986034856684b7 0xd0c6bd87f70455 0x3a34468422b8daa 0x244ba897684cb)) (q (w 0x9de45481e904f2 0x1272143c5ab054d 0x7e2146c4a3075a 0x370a14bc13302ee) (w 0x1cc43bc429b89d6 0x4740a58d1c853f 0x161c0488aab0a52 0x2463a081251b16))) (q (q (w 0x22b208ec4ad07e9 0x8442d42a18a92 0x1e8c12042a390ce 0x1a5c23d85fa8483) (w 0xa0464284d309aa 0xa340078d010b06 0xe041bd8bcf14c2 0xabe22b8c490d7e)) (q (w 0x150a15bc97b1a69 0x24dc15b8cd70a16 0xb3e2f084dc858b 0x18b433989df1759) (w 0xb460cb87d11722 0x6be1d081af0ba1 0x6ea169c9691a01 0x2e2424d41bb9b1e)))) (q (q (q (w 0x906157824085ab 0x902157c1250d99 0x90622b8c49005a 0x79a157c155055d) (w 0x7aa16cc1eb12be 0x93c37f41eb8266 0x1f72171c1fb02c2 0x208406442eb82fa)) (q (w 0xbfe1a182be85fb 0x7e00f801d12b1 0x123a191c30f0b89 0x29fa192c491080e) (w 0x49412c432f824a 0xb2c11b81e084b3 0xa4e1a2829286a3 0x1a7435984b5055d))) (q (q (w 0x32947e087a4855f 0x15f4566871b1236 0x5ac2cb43458daa 0xfbc20a416b8c2a) (w 0x188403087050cce 0x1b22030c58f0dc2 0x41221aac8cb0496 0x1547b98e8d0a72)) (q (w 0x15618a88c7118a 0x37bc10a8509115d 0x40c3c381fb00aa 0xcec4638f2f1142) (w 0x11e45c18d3f0c5a 0x15637086c90aa2 0x411c0b382151189 0xf6452188af0186))))) (q (q (q (q (w 0x856364855700aa 0xc1445088091189 0x21d44c0829f0a42 0xd5402a83d9042a) (w 0x232c36485570dc2 0x27ac1bf83d880ab 0x30c2768a26842b 0x4e40f240c382ce)) (q (w 0x23c31c81ae86ab 0x51c0d480da835f 0xdde0cb89ee81b7 0x5f4009888917c5) (w 0xc40c340138286 0x4cc33440318fa6 0x169a0c3c1430c3e 0x1d1a1bfc14302fa))) (q (q (w 0x141c1ec8c850c7e 0x151c1c1cd330a2e 0xe6e2f48ab6870f 0x252c00cc20f0031) (w 0x5e42d2439f8c72 0x178a1d0c6a10c52 0x3cc20c43a3827a 0xe8a079c1a10356)) (q (w 0xcc62c781a10662 0xe8e44e8007113d 0x68a1d2c1a10e99 0x13ac14e43ad8676) (w 0x13ac130429d8672 0x1841ec43b1862e 0xec61d88866877f 0x2eb21e6c00910b1)))) (q (q (q (w 0x1a2c1e2892f0c9a 0x156c105837f010e 0x10a452040878286 0xdb41268221056a) (w 0x100c2d887b30682 0x159c4278d190ad6 0x21a110c4eb1752 0x10fc433437f86e2)) (q (w 0x29344c88eb0879f 0x1ce4046852287a3 0xf8e04083d887bf 0xf421f3c7390789) (w 0xf4635b85470e72 0x8521f5c62d1759 0x1adc37087310aae 0x15443118102842b))) (q (q (w 0x155c78383d90e16 0x219c14f84cb0e62 0x181c430410390b2 0x23c0818339053f) (w 0x40e42f8fcb10a6 0x214c14e821510cd 0x40c42f8d4b0912 0xa762218a148207)) (q (w 0x214a1f9c5571d61 0x219c21583bb1006 0x34cc1f9808f10b2 0x19a1fac5470e72) (w 0xe1c43e43f78f26 0xfcc1fa8d4b07ee 0x110c39c8d330aee 0x216c08184ab0a8e))))))))) (q (q (q (q (q (q (q (q (w 0xe1e41883888207 0x2f9437d8f4f0fbe 0x21721c4c57d10a2 0x13ac03443f3800e) (w 0x278a1fac9ed01ce 0xab414d88e107ca 0xfde4f6844d002e 0x27b443387891179)) (q (w 0x21721ffc305062e 0x176c1ff891907ee 0xce430388ce87ef 0x217c1fb80a111ae) (w 0x223c081808f07e6 0x3102050c85b0206 0x2161918291010a 0x2162081c13d03d5))) (q (q (w 0x3bc146413d874a 0x9f410588f5001e 0x7ae0a186930d2a 0x3e0a105c24b10cd) (w 0x15ac201853d06fe 0x1c388884f0ace 0x194161428d89d6 0x29c1bfc0bf088e)) (q (w 0xa36430828d0296 0x14ec3d987db070d 0x100c431857d10a2 0x1c2b3856b1a32) (w 0xe1e38884eb1752 0x52c0a8837f10a5 0x217c105828d070e 0xdc4037428d8142)))) (q (q (q (w 0x5f42da808703d6 0xa3442e406f8d6e 0x1a4c1904087800e 0x16d42d385a506e2) (w 0x92a146c61103d7 0x61c1f343218142 0x2ccc53643878e72 0x10dc40180dd10a6)) (q (w 0xe1c4308ca90afa 0x110c04788670d6e 0x151c39c8d3309b6 0x284190813d10c6) (w 0x151c39c8382827b 0x21e09e80868707 0x1b04262835915f5 0xd440d285f8827b))) (q (q (w 0x9e40a1817d0106 0x21c42e43878342 0x156c0374087800e 0x219c043885f02ba) (w 0x39ca037c0a10496 0x287a125c4eb148e 0x189429383df026a 0x34cc48b83c50266)) (q (w 0x21c2ec87390706 0xc8425585470d6e 0xdc4029406f80de 0x176c45e40539492) (w 0x14413a8799026b 0x8840a5837e8643 0xdfe2c2885f10b2 0xab409b801d01bd))))) (q (q (q (q (w 0x4d445f40df802e 0xab60528eef01be 0x5721bfc10506fe 0x219c1bf86b9070e) (w 0x1bc04380a10642 0x9d407681348643 0x88442c40ed80a2 0x219c2c280a710be)) (q (w 0xc740a88260826b 0x4d405282ad025a 0xc141fa413590ce 0x24041885f10ba) (w 0xc740f88b308443 0x2940968c7500d2 0x219c09a80090442 0x21c050832101da))) (q (q (w 0x13e4029406980de 0xac443884c50c56 0x61c43384d71676 0x110c39c80ed02fa) (w 0x446f85db117a 0x21c2ec806f00d2 0x1a642d80a10d82 0x3a037c3050519)) (q (w 0x2bc4090845f0096 0x12ac13f839d0362 0x2863988b5c810f 0x37462140a59152) (w 0x2940508a7b17ce 0xed40d6818d0e22 0x217a050c0690c72 0x28418b88591026)))) (q (q (q (w 0x1a431c83b5035a 0x2960a386068143 0x51c0d68a6b00f5 0x1f3c1cc82c681db) (w 0x269472080ed113e 0x1ad44f688670e62 0x3b603481470c72 0x217c052833910c1)) (q (w 0x286050806901da 0xe7c107892f0e49 0x1ce431c86b50886 0x28603481470142) (w 0x1cc4030847907b1 0xd442f140a58aae 0x173c007867d02f6 0x6840d680eb01e6))) (q (q (w 0x18e40a3885904f2 0x3ae05080690d6a 0x3b602f8063001d 0x29d2090c6b518cd) (w 0x156c62181c701ba 0x4b61da8bfb031a 0x51c0bb81a903c5 0x3ac31c812c826b)) (q (w 0xd5c70840eb80d2 0x4b613c81a1035a 0x37c0a8831d07e9 0x28444b886681bf) (w 0xa0c007418780d2 0x3ec06d8d3d03f2 0x21dc0be85b5032a 0x6bc0a386b50b02)))))) (q (q (q (q (q (w 0x1a4096885881b7 0x37c42e40fb8142 0x61c07580a101f6 0x26441df40df90be) (w 0x49c09e40eb8e72 0x184400083030296 0xbcc39c843d0cbe 0x210c319821b05f6)) (q (w 0x83c1cf865f052e 0x32a41ec843d07e2 0x21c075886701b6 0x18e40a3804f0e72) (w 0x37c05080690d6a 0x6d40ef876880d3 0x286133801b0192 0x2812034c06910b5))) (q (q (w 0x249c59a8121052e 0x51c31c86b50a9e 0x1c9a064c739009e 0xcec06e838d1cc2) (w 0x1adc797882d1faa 0x1a341c682d081b7 0x37e35b849d0936 0x2a8a075c0bd0f4d)) (q (w 0x216207dc30f0db2 0xcec1f5412181e2 0x49e0cb82bb02ca 0xcda096cf1f1ce5) (w 0xc7c093838d0d1a 0x151c06f80dd0a8e 0x49e13d8a2c81bf 0x37e2ef84ab01bd)))) (q (q (q (w 0x4f613984510ced 0xde20b2c2b31f59 0x9bc2368f1509d2 0xc05e845101d6) (w 0x61e3dc88668007 0x17847108e5b11a1 0x2e0443341b180d2 0x27b419d81b590ba)) (q (w 0x7c672988c483c7 0xce414d81610fe5 0x314523846903a6 0x31618b84eb1516) (w 0x1a20e9ce531145 0x31642f81e3018a 0x21820e9c1d31149 0x83e2f086610162))) (q (q (w 0x543ff422180d2 0x7140e48b7b1eca 0x310420182270a7a 0x15ac68c884f0ace) (w 0x1c445d488590012 0x31424484eb00d2 0x8840e941e383c6 0x1a40f185df0bc2)) (q (w 0xe640f941e3818a 0x3fb42c085b514d2 0x229445186b50c72 0x1a41d185df0bc2) (w 0x98410783f284c3 0x314034833b03c6 0x1f2c00140c590be 0x7140b081df12aa))))) (q (q (q (q (w 0x34c44168197006e 0x2e0446b4003a106 0x58472d886682c3 0x31419d80690006) (w 0x2f421741e38912 0x420c74989ff0fae 0x394c0b0420f84d6 0x99e03485df0362)) (q (w 0x2f1c2ab80610db5 0x219c030c6b70e62 0x78e19d826703c6 0x38a42c683e519b9) (w 0xc5c13583390536 0x9be0ef8eca84cf 0x54137831b1c6d 0x9d66988197038a))) (q (q (w 0x9fe2758cdb1c51 0x213c2b381db0ad5 0x1ecc40e827f06be 0x13ac1a0833d03be) (w 0x1b4c7e1886283b7 0xcec13a81db1daa 0xd040f1826709d6 0x9d603480c5067a)) (q (w 0x2c443a28f870e55 0x65c5b88c570afa 0x72c00280568507 0x41640a88593018e) (w 0x1ed41b78e290dfa 0x163b4875b09d6 0x16247ee813d018d 0x96c5bd86d71a3e)))) (q (q (q (w 0x159c2b5840312ba 0x1da4002831d06be 0x13ac1a0833d03be 0x9d42bf800597ae) (w 0x78c13384eb0912 0x1a4062833d0682 0x218c31c83b480af 0x31c04e82b9031a)) (q (w 0xf941bc87d50ee2 0x1bf40a8866f003a 0x346476a824b1c52 0x177c2f081db0636) (w 0x78c275826700ae 0x3141a0833d00d2 0xe2ef800280af 0xcf43d4888304dd))) (q (q (w 0x1e64439413d8682 0x1d141b788bd02a2 0x54001813d0406 0x177c6988197038a) (w 0x1c444f6818710ce 0x15c06280690676 0x99c00281da8007 0x16003833d0682)) (q (w 0x714438818d1055 0x211c10388730fd6 0x34641d786fd02a2 0x1c00281fb0636) (w 0x99c27580570676 0x31419e83410006 0x3afc45e400580d2 0xae4192818d117e))))))) (q (q (q (q (q (q (w 0x1f543b880c7013a 0x741f289e306f2 0x1bf40a8866f0cda 0x3b541258e29187a) (w 0x17840ed831b1a32 0x13ac13380050bbe 0xcf41a080570006 0x11ba001c0c500d2)) (q (w 0x38a2002cfdd20b2 0x231a00ec24b003a 0x1cb4603862d16de 0x337202bc6d30cd6) (w 0x31637c86f709ea 0x4f646386390601 0xdf2001c00310bd 0xb2a0e5c68b0cf6))) (q (q (w 0x72c132818d04ee 0x18b431c83d911ae 0x22a4394868f0dce 0x1adc2b885470e4e) (w 0x23403487390d82 0x227a0e5c0030676 0xc00081cb079e 0xdbc55786f88397)) (q (w 0x1bd426d8d3283b7 0x1e6c412861703bf 0x7140e4801502e6 0xc5c1858c41044e) (w 0x72c034871103b6 0xf6421e83db0da6 0x151c35b87270dce 0xc19d808d0e72)))) (q (q (q (w 0x78e1e18b3082e7 0xc2c62082271d1a 0x5cc21e86ed03b6 0x1b9c316863907b2) (w 0x151c39387290da6 0x23439c87110d6e 0x5ce0e5833b0006 0x10f4369835903b5)) (q (w 0x153c1ef8ac90786 0xc39c80010676 0x72c0b9889f0d72 0x620b9c0030002) (w 0x18e431983bd0be6 0x235a00cc4430e72 0x33740ef40df81be 0x2dc40f141cb87b6))) (q (q (w 0x37c21e81db0396 0x18e436986e707b2 0x151c39487270c5a 0x23439c86b70ae2) (w 0xcf41a0885d00d2 0xc00081730676 0x1a2c37381f281bf 0x21c3938e210cf6)) (q (w 0x1ce403486b70a8e 0x237a0b9c5d9011a 0x1a42ef81730032 0x1adc2a38b2e8033) (w 0x37c0fd885d0e72 0xcec00180010032 0x37e18b83cc8007 0xc1b68367036a))))) (q (q (q (q (w 0x3cbc0b04173800e 0xc4338e5b00c2 0x1d94096406180d2 0x146988197006e) (w 0x310c431412d89d6 0x8bc06e812d825a 0xc5c35b84eb000a 0x1a41b38061063a)) (q (w 0x398a030c1730006 0xaec316838d01ba 0x1adc0cb837707fa 0xc0348061027a) (w 0x10ba030c55b02e6 0x13ac4f880fb01d6 0x5ce5e288a2827b 0x27fc431838f16d1))) (q (q (w 0x1c2c26d80eb02e6 0x1cc43c486231a7e 0xd9c18383050dc2 0x22a20b9c00300d2) (w 0x5cc35741cb86ae 0x1842ad892f0396 0xdb406f836680c3 0x218a030c00300c2)) (q (w 0x288469f862d06ee 0x156c39886e100d2 0x3afc2c5823481bf 0x54435b812c82e7) (w 0xd9c06f8867062e 0x374001806906da 0x13ac002822f0ab6 0xc03480df10ce)))) (q (q (q (w 0x1cc4465400580c2 0x1442f405580aa 0x2418b81b4800b 0xdb41b3889f06ae) (w 0x376183820e80c3 0x1abc40f892907b1 0x1e244c088bd01ba 0x1a41b383050e62)) (q (w 0x217206ec0070006 0xf12002c007000a 0x37443940df8e62 0xc6443380df00c2) (w 0x1c00183670636 0xdb2002c00503f6 0x52c48b40618012 0x14001873906da))) (q (q (w 0x1a4330800587e6 0x37e72981b081bb 0x8842f085d9053d 0x74c06e80df03e2) (w 0x1a400285df0bc2 0x2fec33e807a81bf 0x17842ec8e5311a2 0xd5c06f412d80d2)) (q (w 0x142f085df03a6 0xbc1b640df80d2 0x231c45289ed0c0e 0x177c2ec88bf1c42) (w 0xc1ff83668363 0x76e03480050bc2 0x184451817304c1 0xc06f81b103b6)))))) (q (q (q (q (q (w 0x18603480050bc2 0x1a206fc1731145 0x3b1466e41b18cc2 0x19bc33a81db9482) (w 0x6340db82b5043e 0x6de1558ebf0b16 0x6da0efcbfd00d1 0x219c75284eb0636)) (q (w 0x77c75f8789031a 0xc1b383050362 0x1a4002885f0bc2 0xd5c452400380c2) (w 0x1400c80690bbe 0x110c49240618006 0x1764030863901be 0x6439c80690bc2))) (q (q (w 0x22f2030c003000a 0x37404380df82e6 0x400c80610556 0x142ec85e10006) (w 0x3c1c6f7400380d2 0x285c6f740058aae 0x213c4494019978e 0x1fd440e827f06c6)) (q (w 0x13ac5d487b10ea2 0x22a410a886e80c3 0x9b41b984be810f 0x59c7b988350ce6) (w 0xd5c00381b481bb 0x1541058fcb010e 0xf34449408780d2 0xce44758c310fea)))) (q (q (q (w 0x95427580611752 0xa520d8c24f0492 0x6c442f41b588ce 0x21e0018069010e) (w 0x3f2c03c85290d55 0x3741b18388836f 0x1e24044803b0492 0x219c0db88730996)) (q (w 0x1a400380030e22 0xbc3fa88928077 0x2ea419c88eb1862 0x93c01d84eb00c2) (w 0x22fc45d82550492 0x1a400380870746 0x1cc4788402f8006 0xec03088d68077))) (q (q (w 0x924127884d088e 0x178471088c704aa 0x1a401785d90bbe 0xec2017c003048e) (w 0x3cbc19d83610032 0x21e200cc0690006 0x352c00c88d7000a 0x2943208666800b)) (q (w 0x219c00cc6b70f12 0x156c06d4005800a 0x5841d68e928077 0x1a4003803b119e) (w 0x235c0ee88d08077 0x82c034803b0e62 0xbc02a83f3000a 0x88c133400580d2))))) (q (q (q (q (w 0x2f5484180fb027a 0xa0c431403b89d6 0x954124806111d6 0x1a400184eb17aa) (w 0x9c40ed40878e22 0x15a06dc66f0cea 0xcf41ae80c50ab6 0x15e12786b70676)) (q (w 0x1024138896101b5 0x15c1bb83fd056a 0x15e1278d53032e 0x354c02b88eb0505) (w 0x1404388c71176 0xbc0018711000e 0xc144f0400580d2 0x235c45f87890032))) (q (q (w 0x924030401993da 0x15e2758bd504aa 0x704710885f0032 0xbc00285df0bc2) (w 0x1ea002c00300d2 0x31641ec40198d42 0x91c398855708f2 0x71a017c6390006)) (q (w 0x18e43888bfb17ce 0xbc0e58005005e 0x27c07e402f800a 0x211c1a781b7105e) (w 0xbc1d1818710ce 0xc123806904aa 0x1c00286390b5e 0x6fa017c06900aa)))) (q (q (q (w 0xf647e2862106c6 0x288423c833b0a52 0x1cc42ab8e5b014a 0x18631c86b5048e) (w 0x2024749835d0345 0xc030886680f7 0x21e034802f000a 0x5cc044807b112d)) (q (w 0xc043818710ce 0xaac00380050b5e 0x1a402a8069005e 0xc0d88068805f) (w 0x2741174055805e 0xd8c125801d018e 0x1fd4449836102a2 0x1eb43d888eb0ed6))) (q (q (w 0x95412480571752 0x7601d84eb17aa 0xbc001806900aa 0x21ac0da8834805f) (w 0x217a01dc31702ce 0x4b40e9402f805e 0x15603485e10b5e 0x227c43380191179)) (q (w 0x1a42f085d900aa 0x394c03088d08033 0x16bc06f818680ab 0x27b400c82ab00aa) (w 0xc01785e1000a 0xbc2f0805700d2 0x1642f80690006 0x110c2558d811081)))))))) (q (q (q (q (q (q (w 0xc03482550e72 0x11144204003800a 0x14001888e8033 0x59c11d400390b6) (w 0x1f8c2978d04800b 0x7bc3d681650756 0x3f2463e830b0682 0x54c2138255075e)) (q (w 0x13c1cd83d8805f 0x295a027c6390e72 0x1adc52185571122 0x54418e814e80ab) (w 0x25a44c28c8480af 0x24dc25382b7058a 0x24bc329872c80c3 0x317409c86e7078a))) (q (q (w 0xe0403183cb05b2 0x126407482df12d2 0x23c2538bc11b06 0xc22b86b70d82) (w 0x15c050806680d3 0x2eec001407b8eaa 0x26fc60d406980d2 0x1ba403087f104fa)) (q (w 0x360c24c858312d2 0x129c030c02d0f46 0x16ac02a84570d6e 0xc5dd800300d2) (w 0x1a431a800280d3 0x214a034c003001a 0xb3c430408780ae 0x1a4253802d10ce)))) (q (q (q (w 0x182034c00300aa 0x115c35b84a71776 0x15400140618b56 0xc034806080ab) (w 0x156c001800d00aa 0x1860a38cce80ab 0xfbc1dc891f11f5 0xf1c1e0804b00c6)) (q (w 0xdec253839d1812 0x36241f180968097 0x10d41ec406982ae 0x5bc6c480690113) (w 0x11bc00f874880d3 0xf476b81a30ee6 0xf6200fc0eb04d6 0x5042ac811b12d6))) (q (q (w 0xcd41a9807f100e 0x27ac0ab80f113e6 0x16e42ac8c9e80ff 0x55c07884350102) (w 0x15841a38e948103 0xf468640978a66 0xf61a483431f8a 0x2192034c15700d1)) (q (w 0x1a3c2f2409f926a 0x189c3ab89708143 0x36e1128800814b 0x6b4108869312ed) (w 0xf642c180aa81bb 0xb1448f89c48157 0x115c2538c4b0e1e 0x55403388aa81bf))))) (q (q (q (q (w 0x31bc55d8c71016e 0x13ac26d885b024a 0x260c00740e990ca 0x12bc358886f019a) (w 0xabc294894708ae 0x115c5278c6f1a4a 0x3a442d86d5095e 0x219426d84eb09e6)) (q (w 0x3ae1868a0081d3 0x27e04f80e910cd 0x229c35f8a9705a5 0x302446e88d50b5a) (w 0x129c69a8baf01be 0xb0206fc8b510f6 0x3a636886b106ca 0x27d4430855911dd))) (q (q (w 0x293c24a837110c6 0x13cc06f885b0016 0x27e04f84db09d6 0x186c0ca850d07b1) (w 0x3ee2f98a0a81bf 0x27e04f81b310c9 0x15ca07ec741116d 0x1d0407e83d9087a)) (q (w 0x3f4715411b823a 0x4e604f885e825b 0x4e425684db0235 0x341c1bd80aa8237) (w 0x1a7447d80d91ace 0x12542548c6f1a4a 0x2ae358800b08ae 0xf6421e82a10add)))) (q (q (q (w 0x122408e874101fa 0x2ae05588af095a 0xb241d081a501d5 0x13e40d940d98e5e) (w 0x15240f640eb90ea 0x136c433873d095a 0x82454940fd81d6 0x4b208ec4f9062e)) (q (w 0x1cdc2a3856f11b2 0x47407e412d895a 0x21ba08ec0eb0ec6 0x1d0436881550122) (w 0x13e443f84ad024a 0x47407e84db025a 0x27c26d80ab01d6 0x3445a40918236))) (q (q (w 0x27c6af88c88157 0x2324255809109b6 0x2322075c091013e 0x3f6048809f0956) (w 0x100426084f107b1 0x13e4055411b8e7e 0x21ec07e811b11b6 0x27c46480eb0a92)) (q (w 0x216a048c4db0122 0x197442d409f931a 0x3ae03183548157 0xe041eb83970809) (w 0x3a031c2b700c6 0x2a5c6248c8f056e 0x3f625384570d7e 0x46208ec32707b1)))))) (q (q (q (q (q (w 0x1cfc2608ac7190a 0x2bc17a41198956 0x9a44b68a5c825b 0x54418a8d708273) (w 0x3c418680d8827b 0x53e6d0800e8283 0x5861d98d4710a5 0x5961d9904910a5)) (q (w 0x24d44338a2510d1 0x3aa048c8650122 0x6ec0de800f0266 0x128465780e90226) (w 0x1ac400583c50ab6 0x19ec30487350da2 0x2442578d6b0cfe 0x19ec243409190ca))) (q (q (w 0x48c54b800e81d3 0x44e0d6820481d7 0x386c53586470b9d 0x23c35c8639035a) (w 0x257436c8c6a8267 0x5360a6894282df 0x5ce434894310b1 0x61e675868b17c5)) (q (w 0x5dc0d3818b03c9 0x12e4076800f03ea 0x62e01681f7065a 0x27820cac2e91069) (w 0x22e13582910116 0x646048819110b9 0x214a0d1c02d10c1 0x1b1c09e86830316)))) (q (q (q (w 0x1a74092873b10d2 0x216209ec86710ca 0x219409e818b855e 0x4f45558868827b) (w 0x21940c5891d0322 0x1a7442d413d90b6 0x2194092813d196a 0x1acc0de413d923a)) (q (w 0x182439d88870da2 0x4f448e886510ce 0x68c2ee87fa8317 0x219418b800b10c6) (w 0x216c09e891d0316 0x10746e78b1e827b 0x1d20c5c8650e82 0x62c43383170daa))) (q (q (w 0x21a449586830d0e 0x12cc34e8741024a 0x2ca203ac86510be 0x1d40c5c865037a) (w 0x35ac155813d10be 0x4f442f84b30d3a 0x5b442c407590ca 0x217c3a0807502db)) (q (w 0x1d642d8865027a 0x27b418b8f6f10bd 0x4f6048885d00ea 0x3d4c05e821301ed) (w 0x216403389e104d6 0x113409e8b2902aa 0x219418b800b10c6 0x24442e807513da))))) (q (q (q (w 0x35ac303892081ef 0x1d44f680f710d2 0x1a6c304809110ba 0x62a07bc86510c2) (w 0x5fe432874102fe 0x3dc0bf860710bd 0x27b4432860910c2 0x3de048885d00ea)) (q (w 0x19c42987930af1 0x5541ea83bb10b2 0x2ca422184b70716 0x2c434813d0e82) (w 0x1d44f6805108ca 0x2194304809110ba 0x27b2028c0f70b0a 0x217403a80f70672))) (q (q (w 0x4f642f80678122 0x4f4591894d10a5 0x27b4432844d00a2 0x146048885d00ea) (w 0x182400580910329 0x110c2ee816710ca 0x19c42f89210e82 0x218c18b80f700a2)) (w 0x217403a89ed0016 0x28c8650122 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,123703179010133),(1,17114497145),(2,257522056758416179545309093929),(3,66527433515093),(4,12281348129),(5,2040039),(6,15101255893),(8,77380550686333686760734917),(9,633901773121809521683376537640),(11,66526561099861),(12,1153061707440652304),(14,4612122914324178411561),(15,3394588265863916740661),(16,139102516093015),(17,7674624745370176069767),(18,8117414157133615882292),(19,1044953874766020741),(20,117106109390951),(21,127008962781399),(22,1876181),(23,37782769222621489598373905),(24,42540427889220429376047691204699529257),(25,59243416400315122732539956),(28,105015642398841),(29,4612154448319676325929),(30,4685720721841541234692),(31,21103948879496264838898684770952511529),(32,21460573363691889757585447),(33,8707908152267560583343),(34,38387490413872933589631015),(35,571996610760657136103563141303),(37,574474001738247999557028192296),(38,67405731934249298007662740),(39,1148544913942257870),(40,983093),(41,70126146885093315647807548),(42,17114521721),(43,8389402653),(44,27203708975711764993114141),(45,139103322087612),(47,9195020328),(48,9408902454111483854888),(49,7969961830870936494120),(50,9731907624),(52,981871040161447976),(53,563003285842657312),(54,2576175541549400078886664677982240),(55,574473395282612384192801513524),(59,71939794170730649237241908),(60,53332622876701),(61,309515841008791924677215092776),(63,9335020879133048807569),(64,968387731620339857),(65,1031427681042202664),(66,20937876492335541792812127441509515284),(67,10470006881),(68,119860794851473),(69,25389656068923176257732614),(70,140202833731774),(71,1908776),(73,936836693155217543),(74,16980582617),(75,38386973869007873545510953),(76,779210707002597512),(79,138552692973661),(80,1139540462862303411),(81,140202431127709),(82,76473561146694287958319292),(83,15033663521),(84,8449622213886458642565),(85,116558702551133),(86,69827377463343),(87,1139534415615680711),(88,127008962437172),(89,1044961022799355956),(90,1121523865061089332),(92,37782510923150869070675997),(93,38388006931717495716503634),(95,15033565217),(96,247615211824328711122280751125),(97,3726679198785985650717),(98,309521885748574968614087933996),(100,140203236532264),(101,86321663205428),(103,117107988783156),(104,86321663090740),(105,572010484829167648),(106,8117540287063797243956),(107,117107988668468),(108,5132058766349348026573252604379176),(109,4095636594410358448172),(110,70126220901793330233794600),(111,76473561142190687391285405),(112,3726634149045950914598),(113,1044953874766004359),(115,436900846740611104),(116,1130524467246309524),(117,1013427026428928134),(118,9799016488),(121,968374534258720808),(122,574474001885821943895132921909),(124,932341890627543176),(125,9335092953771664892092),(126,118211795673245),(128,1031444175931900037),(129,8560118007649551155240),(131,77077212075463598836686900),(133,70126220505421030774784055),(134,1148553160816287934),(135,24741763350557),(137,70126220757639103253241896),(138,9076653868811560468627),(139,968374537145409671),(140,1139538264174813360),(141,9335065933273747882199),(142,9224385462233481183389),(143,15089999627539622133777),(144,14429642806),(145,123709353599109),(146,16712015912),(147,74357940935341591244529716),(148,314474248708243681211106689046),(150,5132024102819174781987519360303312),(151,30831076793430702073430092),(152,3726512548007116963846),(153,77077544387103691992367144),(154,1040432680737505320),(155,53332153114644),(156,74355727132360023063904307),(157,563003285842878496),(159,136904835899432),(160,5132058766349348139163243288821800),(161,15638241320),(163,15638257704),(166,572025875844014097),(167,972895730904744068),(173,1144053407936053374),(174,126459139006569),(176,116558701977653),(178,954848889687941161),(180,139650191335511),(181,4612154448320548741165),(182,140754200207414),(183,309514329593235979305451094045),(185,1144014369299103773),(186,97317987590184),(187,11879702568),(188,125905692565544),(189,90718635196456),(190,125905154768936),(192,95118829854772),(193,125905692565556),(194,125905155432500),(195,9445872504003733717156),(196,1026915284114505769),(204,16980295892),(205,9334881264242776244252),(206,468430991934283783),(207,66497856775238581174181940),(208,101717106917416),(209,1744996),(210,100617059360808),(212,127005338427432),(213,100616522227752),(214,127005875298344),(215,140203235794984),(220,1035923583015108649),(225,117112150016204),(230,101716033871912),(231,101716034101288),(232,91820295004200),(234,9445777920713299460222),(235,136901613223976),(236,12396648918379894784076),(238,463926290647785513),(240,8560118009300832780328),(242,8560081975006121230376),(243,8560118003803140194344),(244,136351857418281),(245,584377824689692690899568074804),(251,1139529467276009605),(254,4161118240),(256,68727664525357),(260,136904567431383),(262,2535603288052326241976796079046700),(264,8560329705973257527336),(267,626467785988650779481845440647),(268,1135037413527748797),(269,138554371768461),(270,4686022491058282971183),(276,1031393040654835765),(277,4686036000757518884886),(278,123709353992340),(280,34087612162065),(281,76473081477279882985767057),(283,12819341489),(288,972895731307700276),(289,9799082121),(290,2576138397908276654113774499119148),(296,73752924452052735045443636),(299,21104029974474172029588672571012210732),(300,1148554810553204776),(302,1787976884513071108),(303,463922444504784918),(316,12282388532),(317,12550823988),(318,12013690932),(322,14363033724),(323,7859159749997756579892),(324,9445872500154570563741),(325,69827377619015),(329,69827377815599),(331,12483698728),(332,103916265185332),(334,123709823836320),(337,68177841807444),(338,9002839868169239298100),(339,9002857882567748780084),(340,828757449729155124),(343,136903493345320),(350,8560329700476303057032),(351,572025878998401084),(353,77076695566629534834950196),(359,65289853135181856356343849),(362,8191327264457341583492),(363,136901614297140),(365,572025875844210717),(366,9002997515050206601364),(367,136351858475061),(368,139103053717710),(369,55617339886201041999732777),(371,136904298913844),(373,8449437548705657290792),(374,572010484829167671),(375,1148557008100360244),(376,571990141984759834),(379,21103462049670784391548020204891373608),(380,544992185599828009),(382,5598247137599339362155264620011524),(383,572025878998384695),(390,12819292332),(392,4612172464368526991401),(401,68723436593172),(403,1126023616599310493),(404,9002853371271070253108),(405,139100906020916),(406,1139529467276009619),(407,1121531561441165352),(408,1139511322648936488),(409,139100905775156),(418,2576175536109455283082613892792364),(421,69822142816288),(422,4095636603756207259692),(424,4990047223805073543605530114949160),(429,76774980719650129333895310),(437,3837386693622570016800),(446,134155788370125),(450,70125667499476617041993862),(453,42540448221148541441108033903078834380),(455,55531041890309),(456,1153061708849963198),(458,572017632728244265),(463,77380661425344924375326928),(467,999917878961651844),(471,53330340814865),(473,116558701961237),(474,130857387614374),(475,127008962699471),(486,3624304673),(488,1148557009576796375),(489,224306412503116),(502,117108525670452),(509,4686036001857030864941),(512,1139534415682797773),(520,9076766462650938220722),(521,414377898989232148),(531,68722496970784),(533,1044958823038181559),(551,572025878663061551),(554,139103723774005),(560,123709890928846),(578,8302021240249244057760),(581,468430991934496847),(582,1148541614937571541),(589,999917878962077846),(608,9445872500154771898583),(619,15369609380),(620,2576135918400793430707230954848276),(624,29319882571365127322697757),(632,9445746396616225120463),(635,4685968447862754172966),(657,9445881518898026217662),(694,6936696433976699617332),(707,16712114228),(712,15053106167432971141196),(714,3320778767723590533169),(725,16443416628),(726,572013781216305193),(729,68722228437009),(730,16443547700),(739,954832948380311605),(740,743151116342337574),(741,1153058409375260724),(746,140204444524728),(755,10469482549),(757,224858516987950),(764,103915527053364),(786,1153049061714428077),(802,122604070346814),(813,9002839868169843277876),(819,139100905914420),(847,9335025395928627650612),(850,118208037281844),(855,140204712501300),(879,819724959559196759),(882,7859141735599918260276),(884,117107988676660),(887,12483657775),(888,15503843494),(893,222105442885678),(905,9371981942711529709673),(906,1153058410315161784),(933,140204444524760),(936,213858904293420),(937,990910129816969268),(938,68723168157732),(940,563017030140936269),(944,140754200477909),(947,136903627808820),(949,3252501),(952,3350805),(955,139103724937380),(957,3350807),(959,4685968441264476553278),(960,906210193720700407676339077161),(961,85768417034300),(965,549710667369640007405794680873),(967,77379812681405018284089436),(970,8302034751047588905117),(977,118211795263540),(982,217707194990636),(983,9335124485567065891024),(985,224854020571180),(992,37478951172067865758367772),(994,69826370822199),(995,136904567095422),(1003,55528894382125),(1007,3318087),(1010,9408969982263881269300),(1011,217709342736460),(1013,1148515222295814196),(1014,9445881507354093748432),(1015,405368501919383568),(1016,8117526774614909304884),(1018,3318097),(1019,68727664844845),(1020,81922609283100),(1024,4095636594410358423596),(1025,123709890871453),(1030,9408961008055076266200),(1031,9076766473646993301527),(1032,8191178622027387027601),(1035,139102651064503),(1037,968389382498730167),(1040,549493036447866899),(1051,117111210000518),(1057,1135037413527888044),(1064,468430992873742368),(1077,4612140932571314167849),(1078,8523251547150365147188),(1080,1148513574035103796),(1083,127008962355252),(1091,139104933036245),(1094,1139511871331786804),(1100,123709421158521),(1112,855785096552194183),(1138,69827377741886),(1141,68726255427661),(1142,69825297276990),(1146,1044961022799028276),(1150,990910679572701236),(1154,1044953874765750405),(1164,46733271146501),(1166,14563606612),(1168,14563606624),(1169,85770296270901),(1172,140754602811564),(1175,17114325164),(1176,74357129242571351646634134),(1178,16980582615),(1179,140202162692303),(1180,314466089750377500405987090461),(1183,1099002018432434381),(1185,572025875844038685),(1186,122060287959175),(1191,139104932765880),(1196,30240126828564),(1198,3320765255823988736044),(1203,314474553005990655443782287404),(1204,118210855846020),(1211,968378385771675814),(1213,121510330744989),(1217,1108004270019068039),(1219,30239724216352),(1223,10469777441),(1225,6715317473098133651510),(1226,69825498669118),(1231,1819484488779169821),(1238,140204444647639),(1239,119861063303365),(1244,32989040254996),(1245,572010483016982557),(1252,69827377725500),(1253,136901613240372),(1254,69822679760934),(1259,1044953875101622408),(1269,139102919516317),(1270,8322211925),(1273,139100905914525),(1274,463926291520200745),(1275,468429892288651341),(1277,3837386691972967055367),(1278,9335178535360335151292),(1281,1035897736974999593),(1283,69827377856604),(1284,69822679785510),(1287,1013430876934627488),(1293,77380550686333686760734924),(1297,117108525670534),(1301,83017289097254),(1313,140204712829133),(1317,463926292660953093),(1325,572010482681323537),(1327,572008833883758630),(1329,436900846605959197),(1330,83019436843078),(1346,68727664902197),(1354,75566940623001156706558099),(1355,117110270566547),(1361,563017030140862524),(1365,69827377741879),(1366,572025878663061559),(1369,69827377668125),(1374,936844940499099784),(1382,38387490413869084560539692),(1387,1153045214162182304),(1414,828762946816958503),(1418,1040455223477846152),(1423,9335174021313602404500),(1427,69827377872958),(1428,16711950520),(1429,1040455223477338247),(1430,1135007172124975158),(1436,9445881518899099713708),(1440,139103590686896),(1448,1148541614803321039),(1453,69825297080375),(1462,752158315597078564),(1471,572010485097603104),(1478,1139531666433941652),(1485,122609976590540),(1486,69822679752751),(1488,7674638256169058181253),(1491,855785096552431751),(1492,8389361723),(1498,4575283472122610548780),(1501,127008492937429),(1509,4685941425713019543593),(1517,1071986469190107312),(1518,468430992672219143),(1521,1139538264443338916),(1522,3837386691975785865248),(1529,69825297104955),(1530,8523595835),(1534,125352446599209),(1535,572024229395554336),(1536,69827377455136),(1537,108312969494662),(1545,70126220825214540153864254),(1547,572024229395554366),(1553,127008023109777),(1554,4021840617514677665836),(1558,9334908288592877338781),(1560,222105241526313),(1567,563005484933161020),(1568,4648863265240792809516),(1570,68723436609568),(1575,38386863166017186210103340),(1577,468430992873914404),(1582,1786065),(1583,1153060608197230779),(1589,68727664812061),(1590,1824027674583752780),(1593,135255434215631),(1598,563003284902903825),(1599,68725987065885),(1602,119861197504711),(1603,69827377766429),(1604,68723637747741),(1610,8560262145932203794567),(1612,70126110225840185393381574),(1614,1121531563521802424),(1618,69827377872990),(1619,77380661402830224840327313),(1620,9408974512256620175567),(1622,936844940499099788),(1623,1153061709118619823),(1661,1040432681274671254),(1666,436900846203306001),(1668,1121530463204860088),(1669,136904567349432),(1676,68725651120160),(1686,69827377725469),(1689,1153045214564942039),(1695,1153061709118496990),(1708,9335178530960543547549),(1717,140204444647640),(1720,69823015346208),(1722,34087612186641),(1725,69827176546359),(1727,1153058409174278328),(1731,1139547610493419735),(1733,1121530463204942039),(1742,139102651064525),(1744,118761685901447),(1746,15101255815),(1759,8302034751047790600349),(1765,1153061707910340784),(1773,53330475188253),(1778,1044958823105200264),(1781,1099008066954502340),(1782,7932955736241568268438),(1789,9335178535360133562461),(1805,140203236311206),(1835,136351858475049),(1863,544994935452770340),(1866,1837521980522930254),(1874,33539064520742),(1880,139103322218702),(1890,563017029335531597),(1898,68727664771117),(1904,38386900045993434027507756),(1923,139103053660317),(1927,999917878961954963),(1930,454892702778335252),(1935,1918587497101152796676),(1945,3726656680787848798228),(1955,4685941425714160394281),(1960,1139547610493419704),(1967,3173087706696638316548),(1970,68726725238869),(1971,1004372540053184550),(1974,69827377856572),(1982,68723436593188),(1983,572024229798355023),(2004,222109872152620),(2011,554003234286264358),(2013,240189082819664412155060797484),(2018,279256165937225769),(2020,53330475032593),(2021,53332018634781),(2045,572025877991931983),(2056,1010190507854859483463891394592),(2089,8389492795),(2092,468400752277233669)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2752634 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0xea2033cad707b1 0x16fa03ac3c101c6 0x46a020c5bd0082 0x25da048c4a50a22) (w 0x158460040e384d2 0x3dfc26f8c4f12ba 0x15f40b540f78daa 0x37ac7588030827b)) (q (w 0x17a43bb861b0d42 0xc639f83b70b02 0x34120aac06500d1 0x5fe37d895d18da) (w 0x18c196814f07b1 0x18e4f58d9d094e 0x15642a9804b07b1 0x14a4609404b9776))) (q (q (w 0xd0c50480f5031a 0x25ec511813281eb 0x4ce0d686f1035e 0x37a044c43b0111) (w 0x206a06fc6a1076e 0x135c34883d9190a 0xc0ad418b97c6 0x64c7db871882b7)) (q (w 0xc45c41918c62 0x65627785908327 0x69e297848b0ad1 0x283c07481c30239) (w 0x47628984b1045a 0x6c603a8541135d 0x118208ec1590239 0x23c016848d1952)))) (q (q (q (w 0x120dac54f0367 0x1784188886b07d2 0x216a002c31700a2 0x126a0dbc00d1246) (w 0xa742838c85070a 0x36940db81591b7e 0x6de22184ab0a92 0x87407b41bb811e)) (q (w 0x15f44e4813d09de 0xb4025886302ba 0x23c551885b0346 0x14402a88690daa) (w 0x217418b81bb10be 0x3ac421588588097 0x15241d9811b1372 0x1cfc255800d0512))) (q (q (w 0x13c402d83d8827b 0x1cfc260851913e6 0x214c18a813c80b7 0x12ac08c817700b6) (w 0x216202dc867011e 0x15443488171ae2 0x13b4209411980a2 0x29c08c885b0766)) (q (w 0x37208cc85f10a6 0x3a542b340dd873a 0x15f40208be50e2e 0x218c3d9886102ba) (w 0x73c071828e8083 0x16140c580d902e2 0x1d443c880dd0082 0x48435f833b067e))))) (q (q (q (q (w 0x2164129824d06d2 0x2fc48c8d7106de 0x27ac42d81551082 0x154434811900c6) (w 0x217c433808f00a2 0x10642e804b00b6 0x3c1c4fe40d98bce 0x1bc41da868b0cfa)) (q (w 0x23c1ce81ad0422 0x1ecc808895c81bb 0x5742be885117ca 0x218c028885b10c2) (w 0x24c42ac8f0681c7 0x1a4c34a80a106fa 0xc340a081cf12ee 0x1a8430d818b02f2))) (q (q (w 0x48435f80dd01c6 0x2dfc4f5808f10b2 0x216c028805510d2 0x9340bf40a180c6) (w 0xd0c00f836d09d2 0xc1c05f8b7f0142 0x216c02083050626 0x21a44f581551082)) (q (w 0x219c06c806300aa 0x2174025805b10be 0x368416a401f80a2 0xb841c08c850ab2) (w 0x129c5c684830a12 0xf62020c6a308ae 0x12e3508f07014a 0x20da02dc2810229)))) (q (q (q (w 0x23c0768de51656 0xe402d40638962 0xf6202dc6bd035a 0x121403282bd13ae) (w 0x5cc0a6814b1082 0x12c42218711011e 0x2264031805b10b2 0x7c22a88670912)) (q (w 0x33408e406580a2 0x2264031806510a6 0x217c00f848900a2 0x19408986de80cb) (w 0x7c22a8867011e 0x219c099808680cb 0x115400180c910be 0x1ea050c01f00a2))) (q (q (w 0x28442c826b0fae 0x11940d180c910be 0x219c03288690006 0x7c02885af08aa) (w 0xc8c0888c0080cb 0x4c203dc4e7068a 0x3ac08e8035016e 0x2a14309807b10a6)) (q (w 0x226418b80ad1392 0x1b542be816b0912 0x1ee02880010546 0x27ec18b82db0115) (w 0x208403d885904d6 0x15f400082a30daa 0x217c44c80290346 0x6c203dc0510912)))))) (q (q (q (q (q (w 0x1ec43481b31952 0x110c2588021005a 0x1224028885f1132 0x194431808f003e) (w 0xc5c07b89c880f7 0x1b541fd844f0eb2 0x68c01482a30afa 0x144032886308ca)) (q (w 0x28603d801f0a62 0x27b4003844d0175 0x294050885a814b 0x1ec03288630a62) (w 0xbf2050c051003e 0x3df436c876b0036 0x31f40428c410fce 0x69c1b4806b06d6))) (q (q (w 0x28c0aa8841017e 0x68c2be816b0abe 0x21c03288630052 0x11941518057062e) (w 0x1ec05088690006 0x6e1558051003e 0x26c0c680ed03cd 0x1d5404580e102be)) (q (w 0x23c36082df062e 0x119415180b90346 0x1ec00d8859033a 0x21a40018029003e) (w 0x19443180510142 0x7e4f682a28037 0xa602885e10075 0xa443085ff036d)))) (q (q (q (w 0xa6006885b0036 0x3400d828902c9 0x8e4325403b8956 0x2d042ff87af0856) (w 0x1cfc01d88610062 0x6c221802910ce 0xa642f805100aa 0x218c1ce85f301e9)) (q (w 0x6c430803183ba 0xee028805510d2 0x6c01d802b1405 0x2164028805510d2) (w 0x68a014c85f0052 0x217400f801b059e 0x14401488990962 0x129c167402990be))) (q (q (w 0x171c028801b10c2 0x14402a88690052 0xc442c402b90ba 0x154434801b102e) (w 0x3c1c119403180a2 0xa5442080b70102 0xee014801b075e 0x3c5479980970271)) (q (w 0x3c1a032c01b0052 0x1ae34880fb18e6 0x128c783804d07b1 0x33ec19a806b1036) (w 0x1364f586bf073a 0x31b45fa81910ea1 0xdcc30c881d1046 0x13443189f51d1e))))) (q (q (q (q (w 0x3c41718065016e 0x59c36086bf03d2 0x214c02a88690bc2 0x219c018885b0186) (w 0x136028801b0052 0x21644ac80bd0079 0xc442d838f009a 0x21840b3802b10ce)) (q (w 0x217402a88690036 0x8a442d402b80a2 0xc6014802b005a 0x57c06f83050075) (w 0x3f2c42989eb0316 0x17fc014802d10b6 0x1fc040804a8077 0x71201ec9eb0bfe))) (q (q (w 0x210412a8fc9161a 0xec43185df007a 0x214c4f5818b02be 0x1b040f48fcb01e2) (w 0xac016885b0bfe 0x14442e801b0052 0x37a01dc03110ce 0x16b47e28863060a)) (q (w 0x6c01681610686 0x2164028805510d2 0xac01888670076 0x1c002402b90ba) (w 0x6c015801f0bc2 0x3b14097400580a2 0x14c436a85df1ff6 0x21a400b8007089a)))) (q (q (q (w 0x140d1800310b6 0x14400d802b003e 0x367402040058052 0x152c1cf8d3e802f) (w 0x6e39c804f0862 0x297c38f88ed0089 0x159a014c3430a62 0x14a43c5402b89c2)) (q (w 0x141998d588063 0x10600281268077 0xccc34f8695050d 0xea022c00507da) (w 0x61a01dc51f01d2 0x140be873f0286 0x141f6803a809b 0x141958c5e8077))) (q (q (w 0x9a40af8286809f 0x20040c789cd038a 0x804182830b01b6 0x1b545938f47057e) (w 0xa92028c0050686 0x196002827d019e 0x22c203dc3e11849 0x6840f081e7046e)) (q (w 0x90203fc0050356 0x21a2040c005094e 0x53c4bd40858e96 0x1422b80d50d4a) (w 0x1428980d48117 0x16d46fd81ea812f 0xccc3c1409b800a 0x2f8c345809b060a))))))) (q (q (q (q (q (q (w 0x281a04dc0050c36 0x219c04f805300de 0xc43483430136 0xb4432885910b6) (w 0x14e002814302fa 0x2392037c00310c9 0x1e2a018c3430062 0x2861a181971ece)) (q (w 0xe4c072877b0fc1 0x18bc2db827317ba 0xe545e589cd0576 0x3222052c343032e) (w 0x1e3c59340b782a2 0x157c433874309d6 0x3e42ac835a8173 0x12c077807d00ba))) (q (q (w 0x27ac0ab8333001e 0x1dfa025c005111a 0x14cc636803f07ba 0x267c08783090ad6) (w 0xda41a584ed14c6 0xfe1a1898f10a6 0x2e404d81850095 0x21641a185ff088e)) (q (w 0xb4001885b10d2 0x210401f800510ca 0x395c001886914b6 0x219442c885b10ba) (w 0x5a2025c053005a 0x12e025802d0006 0x113409b80c108d1 0x13ac2b589ed09d6)))) (q (q (q (w 0x14bc0a889ed0276 0x2192029c9ed18fe 0x14b403d404b8096 0x1765ff85670ad6) (w 0xb0a03dc251001d 0x217203ec00502ae 0x25442d89ed1b0e 0x12c433802d0c06)) (q (w 0x26e016885a812b 0x251405dcda11735 0x16d41be88f5001e 0x1fe403d40bd800a) (w 0x2f434986911306 0x214c2da83050d4a 0x1b5464386f9000a 0x180c35884af010a))) (q (q (w 0x148a03dc09b09d6 0xdf4059892f1252 0x7aa042c0050b6a 0x17e443881830c3e) (w 0x1cd4042868b195e 0x14c43488530d5a 0x216403d885d05da 0x26c27586030b0a)) (q (w 0x12e00280950096 0x4a029c9ed10b9 0x1cfc0268eb10862 0x4e002804b10be) (w 0xa92026c0050301 0x14154407b800a 0x25600282a6810b 0xfb2059c0050ad9))))) (q (q (q (q (w 0x1406740c1800a 0x33600282988187 0x9f2067c00501ad 0x1406340d7800a) (w 0x3660028586818f 0x16d206ec0050b55 0x1413c40df800a 0x38e002827a81c3)) (q (w 0x272a072c0050665 0x142fc40e9800a 0x3be00285ca81d7 0x199a07ac0050cb5) (w 0x1435240f7800a 0x3ee00287e481f3 0x1f02088c0050d5d 0x143724113800a))) (q (q (w 0x4660028752822b 0x1e8a090c0050ecd 0x143f54127800a 0x4c600287f0825f) (w 0x21b2099c0051e3d 0x141774137800a 0x4f600287f88273 0x23f20a0c0050335)) (q (w 0x14019414d800a 0x53e00286e88067 0x1da058c0050161 0x1405a4077800a) (w 0x5860028876816b 0x32a06ac00501a9 0x1416b40cb800a 0x41e002810682cb)))) (q (q (q (w 0x67a068c00501a1 0x141944167800a 0x5ae00282e682d3 0x5f20b8c00503ad) (w 0x140bd4173800a 0x96002802482f3 0x682004c0050011 0x14041417b800a)) (q (w 0x5f600282ea8107 0x40a0bfc0050661 0x141434103800a 0x3ce00280f28303) (w 0xf320c1c00503d5 0x4c4334005800a 0x219425580a08027 0xb442f81990412))) (q (q (w 0x4e00988670096 0x217c0cc83d110d1 0x219c025802d01be 0x17c1e440138026) (w 0x34409e80cb12d2 0x35c05e405f820a 0x40205ec4ab0d26 0xa74076800f0a0e)) (q (w 0xda40a580f91b4a 0x17c05e8095060a 0x37c0b984430956 0x17e0a1804b10be) (w 0x2ae42980ab1a59 0xc434834300be 0x217c06f8d8b10ca 0x4c01681430096)))))) (q (q (q (q (q (w 0x1d040b88d7e80bf 0x17c42e800110ca 0x17e04d804b10be 0x80433a82710419) (w 0xd0c4e682930516 0x177c36a81971796 0x824432800310d2 0x26c009802d0b0a)) (q (w 0x17e02f804b10be 0x2ac193815900cd 0x21a401680df06fa 0x203434186850d0e) (w 0x1d042fe80df0d8e 0x4490800110ca 0x12c42f805f10ba 0x1bba009c0130136))) (q (q (w 0x12c42f40418082 0x1dc31e81f88097 0x2174027886302c2 0x219c4f6861b0e7e) (w 0xc2c18d834c809f 0x17e15f88e5164e 0xf6427a804112b9 0x102c5038f6520a6)) (q (w 0x80455586110c3a 0xd0c593862d00ee 0x1b540b0858101be 0x21a442e86bb076e) (w 0x17a4432801b0002 0x26c02788630016 0x3a009c04b0026 0x3214013401b81a2)))) (q (q (q (w 0xa743ca800f0a0e 0x17fc22184ab1b4a 0x9e0ac80f90a92 0x7e2009c01310b1) (w 0x38c0fc404182d2 0x13e0c988b48097 0x19e432800310d1 0x217435f814306a1)) (q (w 0x3dc0d2809b13da 0x5ec0b980e110ce 0x104203bc0130106 0x38443280bd8072) (w 0x342c00986bf02f6 0x34603b801302f6 0x442f80d300cd 0x37e42e802d0d82))) (q (q (w 0x4f42ea8ab310d1 0x37c432813f00fe 0x20c0b9809b01a2 0x4c004817b02fa) (w 0x594685407780ee 0x17602e8a0680ff 0x298c31685330489 0xf422388530cc6)) (q (w 0x7f47e482471082 0x26c1a5848906da 0x1dc2ef80130012 0xe4a041c5ff0c36) (w 0x14cc2e181b9006a 0x198c531862d047e 0x1f7c01e844710a6 0x91c12a8c311082))))) (q (q (q (q (w 0x2c404d84890012 0x186c03b85df0026 0x44a01ac18d0bfe 0x57c101818309da) (w 0xd41b781c5060a 0xcec19f8977031a 0x186c2ff885f0106 0x2404d834b01c2)) (q (w 0x4c03b85df10ce 0xd600980b110c6 0x3c08b8c2d03f1 0x219201ec0e101f2) (w 0xb40334035806a 0x3a01ac035005b 0x15246d280a91e1e 0x12ac2ff842b01e2))) (q (q (w 0x17201ac0350026 0x161442f86d509d6 0x4c004809b084e 0x9c429405d80ee) (w 0xd2c21380c5063a 0x26c00485851802 0x17436a80770026 0x4c03f8035005a)) (q (w 0xbe4432402790ba 0x1dc00980b110c6 0x217a016c0270136 0x2438a874101a6) (w 0x4c01681650d66 0x1f1a013c0270136 0x9c016801302ca 0x394186803c8027)))) (q (q (q (w 0x49c25383a6804f 0x3674061814f0176 0x22a00bc017094e 0x214c016c127094e) (w 0x5c43386d518d6 0x36a01ac85d10b6 0xf636a8b27182e 0x5e45780171195)) (q (w 0x5c18e802d10e9 0x5e1a188af06d2 0x22ec00b802d014d 0x5e01a88a1115e) (w 0x219c02b80fd10a5 0x1ea016c85b102e 0xd606e80cf02f2 0xb642e802d002d))) (q (q (w 0xb445780811175 0x27dc2ca4017802e 0x1e42b5836d0a66 0x13b40a889bb0612) (w 0x31a016c343132a 0x8ac3b88375013a 0x95c56683d308d2 0x2c9c4758c1709b2)) (q (w 0x1b5476a86f51752 0x26542328867013e 0x4c430802d0686 0x3a3c1b98bb480bb) (w 0x794431815f18a6 0x305c0c6862d076a 0x44c36e8ea50f8a 0xda40fe8247173a)))))))) (q (q (q (q (q (q (q (w 0x3b40aa80bf06da 0x3e41a18995011e 0x4c430802d10a6 0x214c02e86ed13d6) (w 0x4c00b8861005a 0xdc099402d90b2 0x63c82c82bb0392 0x7402f8c1709b2)) (q (w 0x13ac02b8ed50dea 0x7605283430daa 0x1c40b38093001d 0x308c1ec8f070882) (w 0x3e407289eb02ae 0x219c01f884110c6 0x5c52d80a5003a 0x16449c401d805a))) (q (q (w 0x7442c402d93ee 0x111c05f836c803b 0x1b5476a8ba9007a 0x1c44433809f0172) (w 0x203c5ad403d88ca 0x2e740ff81130252 0x1a405f836d06d2 0x3b407289eb00d6)) (q (w 0x1aec1a1885301f2 0xbda01fc6ed073a 0xdb418c83090a66 0x5444dd80790ad6) (w 0x176c01e803f09da 0x26542ec886102ba 0x4c00b801d0686 0x2164009801d17fa)))) (q (q (q (w 0x219a00ec86510be 0x1afc0708141017a 0xc3201ec0f302f6 0x3c443382cd02fe) (w 0x1afc070803d00ae 0x58c5b6403d82f6 0xebc19d81131bda 0xfe07082551f92)) (q (w 0x9c011c023001d 0xfc420815702ce 0x218407285e101f2 0x136c275809f0842) (w 0x11945fa85670ad2 0x414004834b01e2 0xcfc01f40278026 0xfe004834b1f92))) (q (q (w 0x59c40880890045 0x27ac01f884102ae 0x39443085e101f2 0x3c426d84eb10ce) (w 0x2182011c013020a 0x17ac37c40598026 0xfc3f7405d8daa 0x17844fb83d300ba)) (q (w 0x14cc011856b00b2 0x3c408280270a52 0x8e0048b7f0696 0x15aa013c07910a5) (w 0x1784276810f005a 0x9c299886110a6 0x245bf834b0046 0xc32011c03d0026))))) (q (q (q (q (w 0x3e4166800f010a 0x5ec35f80e101e2 0x8c00b402781e6 0x2174432885f003a) (w 0x6e065801a802f 0x4940b880d91a11 0x5a00ec85d002e 0x321c42940238242)) (q (w 0x28ac24e402d90ce 0x3174482403d832e 0xf434a845d012a 0x3e44a2801b001e) (w 0x1ac406c83050c8a 0x218c1a18609095e 0x272400b800b003a 0x8c04f886701d2))) (q (q (w 0x1ac406c8c9d002e 0x5c49a8017095e 0x8c49a802c8047 0x2fc6ba4023802e) (w 0x300c020402d9092 0x2af41e580990036 0x18242238243192a 0x55c07c80d9095e)) (q (w 0x5944508343005a 0x7600e80170046 0x3272016c9351195 0xf635880d9095e) (w 0xb200ec017003a 0x29c43a80171286 0xf200ec023003a 0x8c00e88a102ca)))) (q (q (q (w 0x65c27b4017802e 0x5e00b885c803b 0x8443240238052 0xb655680168053) (w 0x22cc1a181470215 0x219c0118029002e 0x452011c01713da 0x51c09a81030096)) (q (w 0x5c55680228053 0xf600f88648047 0x1fd40ec403f802e 0xfec3ac8fa912ce) (w 0x2394652833f0c5e 0x1b5429885db0afa 0xb2a020c01310c2 0x1af4070817b0072))) (q (q (w 0x1044318859035a 0x8c00b803f10ca 0x5ec0d58ba68047 0x5c40928f508083) (w 0x14c43386c1123a 0x12e00b84890046 0x25ec421842d0085 0x45406a80f502ee)) (q (w 0x214a021c0130182 0xb4025405d9a5a 0x1a1c3448042805b 0x5c406c84b5065e) (w 0x1bb41578993024a 0x12c01180170a62 0x242b34023805a 0x216c275853110b2)))))) (q (q (q (q (q (w 0xb401180170087 0x188c0c440238096 0x4c0fb803b008a 0x18bc18c802a805b) (w 0x745f98d710c62 0x760a883430bba 0x1d64227842700d9 0x1b7a015c5310daa)) (q (w 0x8c00b802b0012 0x3d40c4402b807e 0x33410b87088077 0x1824443894f0d06) (w 0x4c06c814f0e76 0x1cec00e816c807f 0x164016885310c6 0x219c0058531096a))) (q (q (w 0x760158023002e 0x182425a80b510b1 0xac00b85311556 0x1224142401d803a) (w 0x8c55680428047 0x5e42f8017003a 0x110c047812d1a65 0x4c048873f0956)) (q (w 0x32641cb8802803b 0x12ac0ac8dbf053a 0x3d1a011c0130886 0x30408e402b8bbe) (w 0x5c006885c805b 0x5c2a4801c8087 0x8c4420401d90ce 0x218c1ec88531846)))) (q (q (q (w 0x28426082890802 0x5c2a4873f0686 0x2174433801d0956 0x2bc08d401d802e) (w 0x3c42a484ab0936 0x219c42e801d10b2 0xdc7af401d802e 0x7240e289cd002a)) (q (w 0x17c1158249031e 0x178400e83430062 0x23c011401580b2 0x217400b8aab0a52) (w 0x8e021801d0156 0x2ac011802710b1 0x8e42e801d0086 0x217400b84ab0029))) (q (q (w 0x11c40140158046 0x254095867d0cfe 0x6c007804d00e6 0x1240fc80eb0372) (w 0x52416680ff047a 0x56407c814512ee 0x1afc01c80f10a92 0x2ac00a885901c2)) (q (w 0x10c00e885d0046 0x5ac4324015802e 0x5600b801510ba 0x5c000802d10b5) (w 0x7608482f08037 0x13ec1b482bf068a 0x6c429805d063a 0x16447285350402))))) (q (q (q (q (w 0x1b540bd88590686 0x2c52011c015003e 0x11843788399039a 0x5742588063029a) (w 0x5c000885b0046 0x3b82011c013002a 0xd0c5558369003a 0x7618e80ad09f6)) (q (w 0x3c1a2805b10c5 0xe401a8c010082 0x7442c80e10012 0x214c02e84fb09ce) (w 0x216c36a87f70036 0x8c00b8001003e 0x198a00dc01500b2 0x210c31d86f102ea))) (q (q (w 0x53403280f508c2 0x12c403180d70186 0x57437680dd0886 0x1764000801f10b6) (w 0x5c011801b0026 0x5a00dc865002a 0x7c00a401d805a 0x2aac29b8050803f)) (q (w 0x8e00a80590bc2 0x3294431862d17b5 0xd1430882470892 0x3db41b788411dc2) (w 0xc742d984fb09ce 0x300400e885300ba 0x5c72b80090696 0x178400f86d50fee)))) (q (q (q (w 0x9e02c80150036 0x8e060802310b1 0x214c015831d05fd 0x8e00a802310b2) (w 0x218c1458a65026d 0x139c770834507a6 0x74429805d09f6 0xe41a58c010f66)) (q (w 0x1fdc01380230012 0x6c2f0801f0daa 0x442d801500b2 0x64328015002e) (w 0x26009803b00f5 0x6e259803f163d 0x286c36a862d1af5 0x1a1c49f801b10ce))) (q (q (w 0x110c304876101d2 0x43a080d91652 0x4200dc013002e 0xf546bd80750c5a) (w 0x6644f6838b0daa 0x110c30480e910b6 0x12243888b29096e 0x43a0800b002a)) (q (w 0x600d8013002e 0x442e805510d1 0xf400ac8650023 0xf642aa8138802f) (w 0x1cc4088892905c2 0x25ec08c401b9486 0x7e0008868803b 0x137c0ca811f12b9))))))) (q (q (q (q (q (w 0x159c68c8fba8047 0x21445f28c7d0046 0x2fc2ed857d188a 0x157c05181551082) (w 0x2d444344023803e 0x144c11682dd07b2 0x5c011885f0962 0x1c02780c101ba)) (q (w 0x400a80590bb6 0x1bb40da88688047 0x8c043885f0002 0x54003804f002e) (w 0x216400080590bb6 0x8e2978c7e802f 0x97a00bc01710c9 0x840ad40278a5e))) (q (q (w 0x443380110912 0x3c07d8a948057 0x6940d58115029e 0xe443486b90596) (w 0x3840bd803501ba 0x1c4c003402d8002 0x44016804f0006 0x5c2d785830056)) (q (w 0x1e43280010026 0x386c378897b0261 0x6a40758180802f 0x35c22d8017039e) (w 0x182015c1af0182 0x5a401982970436 0x3c0bc838118ba 0x3740d7802b01da)))) (q (q (q (w 0x8405180130182 0x1c42988630006 0xae0038862801f 0x116c03281d1002d) (w 0x37401481af01da 0x214c00780030056 0x15c064885e801f 0x219c007800710c6)) (q (w 0x7c00880030042 0x24dc00e400390ca 0x5c412c801e800f 0x219a001c00301b2) (w 0x22007c01f0036 0x1f45d0824301ae 0x2104097844702ae 0x395c42e85e1005e))) (q (q (w 0x30402c80dd10ca 0x1e001885b000e 0x21a008c341016d 0x7c42d800f000e) (w 0x35aa003c85910be 0x37400386c1123a 0x1722003c01f10b6 0xc146208095044e)) (q (w 0x9547e483af05ca 0x1f2007c0010006 0x210400bc4470486 0x214c0608a97001e) (w 0x1784002842700ae 0x544328861007a 0xaac42d80dd10be 0xc00f800701c2))))) (q (q (q (q (w 0x247464e400f8026 0x1ae400786c102ca 0x7c42d80dd000e 0x395c34a8008800f) (w 0x37406080970246 0x62004c0030962 0x2442980030b66 0x3442e803d0e72)) (q (w 0x2625880dd1ad6 0xe404684610fd9 0x2174432803d0012 0x12c422187391ad6) (w 0x1c06e801f001a 0x261c001400790b6 0x3623280068013 0x36006806f003d))) (q (q (w 0x400180270f01 0x3c525825c801f 0x31142f587ad1062 0x54c1d784270012) (w 0x26003800313da 0x3e05983f90049 0x440118c3f02dd 0xc7409d84eb084e)) (q (w 0xc003815113da 0x5629480e68023 0x1c40078cad01d5 0xc2c4288c40801f) (w 0xc21383af1f92 0x55c00740198002 0x3644d6400f802e 0x75200dc01f001a)))) (q (q (q (w 0x19a40838721021a 0x55c00b8ca7001e 0x244208447025e 0x217442f801110a6) (w 0x182402c86ad0036 0x4006801f0e6a 0x55c05980168013 0x2c0048862801f)) (q (w 0x177400c4009801a 0x2cb46ed40038006 0xe4419d800f10de 0x18941ec821b0432) (w 0x111c1318dcb0cd2 0x5459c400f8026 0x111c653800f0c82 0x22940028003108a))) (q (w 0x2445188a1113e 0x1bb4005860901de 0x1cd4356801b00a6 0x4c003800d003e) (w 0x12dc6b588688007 0x4001800d01b2 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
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
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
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
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h28 h32 h44 h58 h59 h64 h76 h79 h100 h120 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3920 u12 12) u76 76)
  have u81 := (R (R Z3921 u12 12) u76 76)
  have u33 := (R (R Z3926 u12 12) u76 76)
  have u97 := (R (R Z3927 u12 12) u76 76)
  have u53 := (R (R Z3934 u12 12) u76 76)
  have u117 := (R (R Z3935 u12 12) u76 76)
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2752634 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3752,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 Z1080 21),(R u37 Z1959 37),(R u120 Z2686 120)⟩,⟨⟨(R u79 Z335 79),Z4017,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u121 Z1277 121),Z2166,(R u121 Z2934 121)⟩,⟨(R u79 Z648 79),(R u85 Z1493 85),Z2354,Z3200⟩,⟨Z926,(R u100 Z1753 100),(R u121 Z2516 121),Z3445⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3813,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1130 21),Z2011,(R u120 Z2793 120)⟩,⟨⟨(R u1 Z417 1),Z4056,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1336,Z2221,(R u121 Z2977 121)⟩,⟨Z718,Z1518,Z2375,Z3257⟩,⟨(R Z959 u17 17),(R u100 Z1801 100),Z2586,Z3501⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z3895 u12 12) u76 76),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1170 85),(R u120 Z2053 120),(R u120 Z2841 120)⟩,⟨⟨Z477,Z4131,Z477,Z477⟩,Z1372,(R u37 Z2284 37),Z3052⟩,⟨(R u79 Z771 79),(R u32 Z1558 32),Z2411,(R u120 Z3307 120)⟩,⟨Z1002,(R u100 Z1865 100),(R (R Z2618 u59 59) u179 179),Z3602⟩⟩,⟨⟨⟨(R u100 Z180 100),(R (R Z3932 u12 12) u76 76),(R u100 Z180 100),(R u100 Z180 100)⟩,(R u120 Z1221 120),(R u121 Z2109 121),(R u120 Z2907 120)⟩,⟨Z532,(R (R Z1445 u76 76) u96 96),Z2333,(R u121 Z3132 121)⟩,⟨Z894,(R u32 Z1614 32),Z2439,Z3357⟩,⟨Z1036,(R u37 Z1908 37),Z2662,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3756,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1085 21),(R u37 Z1970 37),(R u120 (R u100 Z2690 100) 120)⟩,⟨⟨Z353,Z4026,Z353,Z353⟩,Z1294,Z2170,(R u121 Z2938 121)⟩,⟨Z675,(R u32 Z1503 32),Z2361,Z3207⟩,⟨(R Z932 u81 81),Z1758,Z2547,Z3471⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3821,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u21 Z1141 21),(R (R Z2034 u36 36) u56 56),Z2797⟩,⟨⟨(R u65 Z437 65),Z4063,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1340,Z2252,(R u121 Z2981 121)⟩,⟨Z722,Z1532,Z2382,Z3261⟩,⟨Z969,(R Z1817 u97 97),Z2591,Z3517⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3909,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u32 Z1187 32),(R u120 Z2057 120),Z2852⟩,⟨⟨(R Z481 u12 12),Z4138,(R Z481 u12 12),(R Z481 u12 12)⟩,Z1388,(R u101 Z2304 101),Z3100⟩,⟨(R u79 Z775 79),Z1571,(R u79 Z2415 79),Z3319⟩,⟨(R (R Z1014 u28 28) u148 148),(R u100 Z1869 100),Z2636,Z3613⟩⟩,⟨⟨⟨(R Z272 u5 5),(R (R Z3939 u12 12) u76 76),(R Z272 u5 5),(R Z272 u5 5)⟩,Z1235,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u120 Z2911 120)⟩,⟨(R u79 Z551 79),(R u21 Z1456 21),Z2340,(R u121 Z3144 121)⟩,⟨Z899,(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3412⟩,⟨Z1040,(R u37 Z1913 37),(R u120 Z2674 120),Z3666⟩⟩⟩,⟨⟨⟨⟨Z35,Z3769,Z35,Z35⟩,(R u85 Z1107 85),(R u101 Z1986 101),Z2753⟩,⟨⟨Z400,Z4041,Z400,Z400⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u121 Z2942 121)⟩,⟨Z684,Z1510,Z2367,Z3211⟩,⟨Z942,Z1785,Z2557,Z3488⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3825,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1145 21),(R u120 Z2045 120),Z2824⟩,⟨⟨(R u65 Z447 65),Z4116,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1355,(R u100 Z2260 100),(R u121 Z3028 121)⟩,⟨(R u79 Z753 79),Z1544,Z2388,(R u120 Z3292 120)⟩,⟨Z979,(R u100 Z1849 100),Z2595,Z3524⟩⟩,⟨⟨⟨Z139,Z3917,Z139,Z139⟩,Z1194,(R u57 Z2074 57),(R u120 Z2890 120)⟩,⟨⟨Z502,Z4146,Z502,Z502⟩,Z1392,(R u101 Z2313 101),Z3104⟩,⟨(R u32 Z793 32),(R u79 Z1595 79),Z2420,Z3323⟩,⟨Z1018,(R u37 Z1879 37),Z2643,Z3637⟩⟩,⟨⟨⟨Z288,Z3950,Z288,Z288⟩,(R u57 Z1248 57),Z2144,(R u57 Z2926 57)⟩,⟨(R u79 Z557 79),(R Z1470 u157 157),Z2344,Z3168⟩,⟨(R Z906 u17 17),Z1712,Z2483,Z3420⟩,⟨(R u21 Z1050 21),(R u101 Z1934 101),(R u120 Z2678 120),Z3690⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3794,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u85 Z1111 85),(R u101 Z1997 101),(R (R Z2777 u53 53) u56 56)⟩,⟨⟨Z405,Z4048,Z405,Z405⟩,Z1326,Z2217,(R u121 Z2973 121)⟩,⟨Z704,(R u32 Z1514 32),Z2371,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z946,(R u100 Z1797 100),(R (R Z2565 u58 58) u178 178),Z3495⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3868,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1159 85),(R u120 (R u100 Z2049 100) 120),(R u120 Z2837 120)⟩,⟨⟨Z465,Z4123,Z465,Z465⟩,(R (R (R Z1365 u28 28) u59 59) u155 155),(R Z2272 u76 76),(R u121 Z3038 121)⟩,⟨(R u79 Z762 79),(R Z1550 u96 96),(R Z2404 u15 15),(R u120 Z3298 120)⟩,⟨(R Z985 u81 81),(R u100 Z1857 100),Z2610,Z3557⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),(R (R Z3924 u12 12) u76 76),(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,Z1214,(R u121 Z2096 121),(R u120 Z2899 120)⟩,⟨⟨(R Z506 u76 76),Z4153,(R Z506 u76 76),(R Z506 u76 76)⟩,Z1429,Z2325,(R u57 Z3112 57)⟩,⟨(R u79 Z807 79),(R u79 Z1599 79),(R u79 Z2426 79),Z3328⟩,⟨Z1026,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2647,Z3644⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3954,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u121 Z1265 121),Z2161,(R u121 Z2930 121)⟩,⟨(R (R Z642 u5 5) u15 15),(R u85 Z1484 85),Z2348,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z922,(R (R Z1735 u33 33) u36 36),Z2487,Z3428⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u101 Z1940 101),Z2682,Z3745⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3753,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u21 Z1081 21),(R u37 Z1960 37),(R u100 Z2687 100)⟩,⟨⟨(R u79 Z343 79),Z4018,(R u79 Z343 79),(R u79 Z343 79)⟩,(R u121 Z1280 121),Z2167,(R u121 Z2935 121)⟩,⟨Z651,Z1496,Z2356,Z3204⟩,⟨Z927,(R u100 Z1754 100),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3449⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3816,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1131 21),Z2020,(R u120 Z2794 120)⟩,⟨⟨(R u1 Z420 1),Z4057,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1337,Z2222,(R u121 Z2978 121)⟩,⟨Z719,Z1519,Z2377,Z3258⟩,⟨(R Z962 u17 17),Z1808,Z2588,Z3503⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3896,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1171 85),(R u120 (R u100 Z2054 100) 120),(R u120 Z2842 120)⟩,⟨⟨Z478,Z4132,Z478,Z478⟩,Z1373,(R u37 Z2287 37),Z3088⟩,⟨(R u79 Z772 79),(R u32 Z1560 32),(R u79 Z2412 79),(R Z3313 u96 96)⟩,⟨(R (R Z1010 u28 28) u148 148),(R u100 Z1866 100),(R (R Z2619 u59 59) u179 179),Z3603⟩⟩,⟨⟨⟨(R u100 Z183 100),(R (R Z3933 u12 12) u76 76),(R u100 Z183 100),(R u100 Z183 100)⟩,(R u120 Z1224 120),(R Z2112 u97 97),(R u120 Z2908 120)⟩,⟨(R (R Z533 u12 12) u15 15),(R (R Z1446 u76 76) u96 96),Z2335,(R u121 Z3137 121)⟩,⟨Z896,(R u32 Z1620 32),Z2444,Z3359⟩,⟨Z1037,(R u37 Z1910 37),(R Z2669 u56 56),Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3757,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1103 85),(R u37 Z1972 37),(R u120 Z2691 120)⟩,⟨⟨Z370,Z4027,Z370,Z370⟩,Z1296,Z2188,(R u121 Z2939 121)⟩,⟨Z677,(R u32 Z1504 32),Z2362,Z3208⟩,⟨(R Z934 u81 81),(R Z1763 u97 97),Z2548,Z3472⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3822,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1142 21),(R u100 Z2042 100),(R Z2804 u117 117)⟩,⟨⟨(R u65 Z440 65),Z4064,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1341,(R u100 Z2254 100),(R u121 Z2982 121)⟩,⟨Z723,Z1533,Z2383,Z3262⟩,⟨Z970,(R u100 Z1845 100),Z2592,Z3519⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3910,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1188,Z2064,(R Z2858 u117 117)⟩,⟨⟨Z491,Z4139,Z491,Z491⟩,Z1389,(R u101 Z2307 101),Z3101⟩,⟨Z777,(R Z1579 u15 15),Z2416,Z3320⟩,⟨(R (R Z1015 u28 28) u148 148),(R u100 Z1870 100),Z2639,Z3632⟩⟩,⟨⟨⟨Z284,Z3943,Z284,Z284⟩,(R u57 Z1239 57),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u57 Z2923 57)⟩,⟨Z554,(R u21 Z1458 21),Z2341,(R u121 Z3150 121)⟩,⟨Z901,(R (R (R u32 Z1630 32) u64 64) u160 160),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3415⟩,⟨Z1041,(R u37 Z1914 37),Z2675,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3773,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1108 85),(R u101 Z1987 101),Z2770⟩,⟨⟨Z401,Z4042,Z401,Z401⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u121 Z2943 121)⟩,⟨Z687,(R u32 Z1511 32),Z2368,Z3225⟩,⟨Z943,(R (R Z1787 u33 33) u36 36),Z2560,Z3489⟩⟩,⟨⟨⟨Z87,Z3854,Z87,Z87⟩,(R Z1154 u151 151),Z2046,(R (R Z2827 u53 53) u56 56)⟩,⟨⟨(R u65 Z450 65),Z4117,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1358,Z2261,(R u121 Z3029 121)⟩,⟨(R u79 Z754 79),Z1545,Z2390,Z3293⟩,⟨Z980,(R u100 Z1851 100),Z2600,Z3525⟩⟩,⟨⟨⟨Z141,(R (R Z3918 u12 12) u76 76),Z141,Z141⟩,(R u32 Z1196 32),(R u57 Z2076 57),(R u120 Z2893 120)⟩,⟨⟨Z503,Z4147,Z503,Z503⟩,Z1393,(R u101 Z2316 101),Z3105⟩,⟨(R u32 Z797 32),(R u79 Z1596 79),(R u79 Z2421 79),Z3325⟩,⟨Z1019,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2644,Z3639⟩⟩,⟨⟨⟨Z290,Z3951,Z290,Z290⟩,(R u57 Z1251 57),Z2147,(R u57 Z2927 57)⟩,⟨Z558,(R u85 Z1475 85),Z2345,Z3178⟩,⟨(R Z908 u17 17),Z1729,Z2484,Z3424⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u101 Z1936 101),(R u120 (R u100 Z2679 100) 120),Z3692⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3800,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1112 85),(R u101 Z1998 101),(R u120 Z2790 120)⟩,⟨⟨Z406,Z4049,Z406,Z406⟩,Z1328,Z2218,(R u121 Z2974 121)⟩,⟨Z705,(R u32 Z1515 32),Z2372,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z954,(R u100 Z1798 100),(R (R Z2566 u58 58) u178 178),Z3496⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3870,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1166 85),(R u100 Z2050 100),(R u120 Z2838 120)⟩,⟨⟨Z466,Z4124,Z466,Z466⟩,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2276,(R u121 Z3039 121)⟩,⟨(R u79 Z763 79),Z1553,(R Z2406 u15 15),(R u120 Z3301 120)⟩,⟨(R Z988 u81 81),(R u100 Z1858 100),Z2613,Z3559⟩⟩,⟨⟨⟨Z173,(R (R Z3929 u12 12) u76 76),Z173,Z173⟩,(R u120 Z1215 120),(R u121 Z2100 121),(R u120 Z2900 120)⟩,⟨⟨(R Z507 u76 76),Z4165,(R Z507 u76 76),(R Z507 u76 76)⟩,Z1435,Z2329,(R u57 Z3117 57)⟩,⟨(R u79 Z812 79),(R Z1601 u96 96),(R u79 Z2427 79),Z3351⟩,⟨Z1029,Z1905,Z2649,Z3645⟩⟩,⟨⟨⟨(R (R Z326 u5 5) u15 15),Z3958,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,(R u121 Z1268 121),Z2163,(R u121 Z2931 121)⟩,⟨(R (R Z644 u5 5) u15 15),(R u85 Z1487 85),Z2349,(R (R Z3183 u58 58) u190 190)⟩,⟨Z923,(R u100 Z1749 100),Z2488,Z3430⟩,⟨Z1076,(R u101 Z1941 101),(R u100 Z2683 100),Z3746⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3754,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 Z1082 21),(R u37 Z1961 37),Z2688⟩,⟨⟨(R u79 Z344 79),Z4024,(R u79 Z344 79),(R u79 Z344 79)⟩,(R Z1282 u81 81),Z2168,(R u121 Z2936 121)⟩,⟨Z671,Z1500,Z2358,Z3205⟩,⟨Z929,Z1755,Z2541,Z3469⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3817,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1133 21),Z2026,(R u120 Z2795 120)⟩,⟨⟨(R Z429 u137 137),Z4058,(R Z429 u137 137),(R Z429 u137 137)⟩,Z1338,Z2250,(R u121 Z2979 121)⟩,⟨Z720,Z1520,Z2379,Z3259⟩,⟨Z967,Z1809,Z2589,Z3505⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3902,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1180,(R u100 Z2055 100),Z2849⟩,⟨⟨Z479,Z4133,Z479,Z479⟩,Z1375,(R u37 Z2290 37),Z3094⟩,⟨(R u79 Z773 79),(R u32 Z1562 32),Z2413,Z3317⟩,⟨(R (R Z1011 u28 28) u148 148),(R u100 Z1867 100),(R (R Z2620 u59 59) u179 179),Z3608⟩⟩,⟨⟨⟨(R u100 Z186 100),(R (R Z3937 u12 12) u76 76),(R u100 Z186 100),(R u100 Z186 100)⟩,(R u120 Z1227 120),Z2117,(R u120 Z2909 120)⟩,⟨(R (R Z534 u12 12) u15 15),(R u21 Z1449 21),Z2336,(R u121 Z3138 121)⟩,⟨Z897,(R (R u32 (R Z1627 u28 28) 32) u160 160),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3380⟩,⟨Z1038,(R u37 Z1911 37),(R (R Z2670 u36 36) u56 56),Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3765,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1104 85),(R u37 Z1973 37),(R u120 (R u100 Z2692 100) 120)⟩,⟨⟨(R Z376 u136 136),Z4033,(R Z376 u136 136),(R Z376 u136 136)⟩,Z1305,(R (R (R Z2191 u44 44) u59 59) u171 171),(R u121 Z2940 121)⟩,⟨Z681,Z1506,Z2365,Z3209⟩,⟨Z936,Z1765,Z2551,Z3473⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3823,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1143 21),(R u120 (R u100 Z2043 100) 120),Z2806⟩,⟨⟨(R u65 Z441 65),Z4114,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1352,Z2255,(R u121 Z3026 121)⟩,⟨(R u79 Z751 79),Z1536,Z2385,Z3263⟩,⟨Z971,(R u100 Z1846 100),Z2593,Z3521⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3911,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u32 Z1190 32),(R u57 Z2067 57),(R u120 Z2887 120)⟩,⟨⟨Z492,Z4140,Z492,Z492⟩,Z1390,(R u101 Z2310 101),Z3102⟩,⟨(R u32 Z791 32),(R u79 Z1591 79),(R u79 Z2417 79),Z3321⟩,⟨Z1016,(R u37 Z1873 37),Z2641,Z3633⟩⟩,⟨⟨⟨Z285,Z3944,Z285,Z285⟩,(R u57 Z1242 57),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u57 Z2924 57)⟩,⟨(R u79 Z555 79),(R u21 Z1461 21),Z2342,Z3158⟩,⟨Z903,(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),Z2465,Z3417⟩,⟨(R u21 Z1044 21),(R u101 Z1932 101),(R u100 Z2676 100),Z3670⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3774,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1109 85),(R u101 Z1995 101),Z2771⟩,⟨⟨Z403,Z4043,Z403,Z403⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2201,(R u121 Z2944 121)⟩,⟨Z690,(R u32 Z1512 32),Z2369,Z3227⟩,⟨Z944,(R (R Z1788 u33 33) u36 36),(R (R Z2562 u58 58) u178 178),Z3491⟩⟩,⟨⟨⟨Z88,Z3866,Z88,Z88⟩,(R u85 Z1156 85),(R u120 Z2047 120),(R (R Z2829 u53 53) u56 56)⟩,⟨⟨Z455,Z4121,Z455,Z455⟩,(R (R (R Z1363 u28 28) u59 59) u155 155),(R u100 Z2263 100),(R u121 Z3036 121)⟩,⟨(R u79 Z756 79),Z1546,Z2394,(R u120 Z3295 120)⟩,⟨Z982,(R u100 Z1853 100),Z2604,Z3546⟩⟩,⟨⟨⟨Z147,(R (R Z3922 u12 12) u76 76),Z147,Z147⟩,(R u32 Z1199 32),(R u57 Z2080 57),(R u120 Z2894 120)⟩,⟨⟨Z504,Z4151,Z504,Z504⟩,Z1422,(R u101 Z2317 101),(R u57 Z3106 57)⟩,⟨(R (R Z799 u12 12) u15 15),Z1597,(R u79 Z2424 79),Z3326⟩,⟨Z1020,(R u101 Z1889 101),Z2645,Z3641⟩⟩,⟨⟨⟨Z293,Z3952,Z293,Z293⟩,(R u57 Z1254 57),Z2156,(R u57 Z2928 57)⟩,⟨(R Z562 u76 76),(R u85 Z1481 85),Z2346,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z920,Z1732,Z2485,Z3425⟩,⟨(R u85 Z1060 85),(R u101 Z1937 101),(R u120 Z2680 120),Z3694⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3810,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1128,(R u101 Z2000 101),(R u120 Z2791 120)⟩,⟨⟨(R u1 Z408 1),Z4054,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1331,Z2219,(R u121 Z2975 121)⟩,⟨Z709,(R u32 Z1516 32),Z2373,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z956,(R u100 Z1799 100),(R (R Z2567 u58 58) u178 178),Z3498⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3871,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1167 85),(R u120 Z2051 120),(R u120 Z2839 120)⟩,⟨⟨Z469,Z4125,Z469,Z469⟩,Z1368,(R u37 Z2278 37),(R u121 Z3040 121)⟩,⟨(R u79 Z767 79),(R u32 Z1554 32),(R Z2408 u15 15),Z3302⟩,⟨Z989,(R u100 Z1859 100),(R (R Z2615 u59 59) u179 179),Z3560⟩⟩,⟨⟨⟨(R u100 Z174 100),(R (R Z3930 u12 12) u76 76),(R u100 Z174 100),(R u100 Z174 100)⟩,(R u120 Z1218 120),(R u121 Z2102 121),(R u120 Z2905 120)⟩,⟨⟨Z512,Z4166,Z512,Z512⟩,(R (R Z1441 u76 76) u96 96),Z2330,(R u57 Z3118 57)⟩,⟨Z818,(R u32 Z1608 32),(R u79 Z2428 79),Z3352⟩,⟨Z1030,(R u37 Z1906 37),Z2651,Z3647⟩⟩,⟨⟨⟨(R u79 Z331 79),Z3959,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u121 Z1271 121),Z2164,(R u121 Z2932 121)⟩,⟨(R u79 Z645 79),(R u85 Z1488 85),Z2351,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z924,(R u100 Z1750 100),(R u57 Z2490 57),Z3441⟩,⟨(R u21 Z1077 21),Z1957,(R u120 Z2684 120),Z3747⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3755,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R u21 Z1083 21),(R u37 Z1969 37),(R u100 Z2689 100)⟩,⟨⟨(R u79 Z346 79),Z4025,(R u79 Z346 79),(R u79 Z346 79)⟩,Z1288,Z2169,(R u121 Z2937 121)⟩,⟨Z672,(R u32 Z1501 32),Z2359,Z3206⟩,⟨(R Z930 u81 81),Z1756,Z2545,Z3470⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3820,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1140 21),(R (R Z2032 u36 36) u56 56),Z2796⟩,⟨⟨(R u65 Z434 65),Z4062,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1339,(R u100 Z2251 100),(R u121 Z2980 121)⟩,⟨Z721,Z1525,Z2380,Z3260⟩,⟨Z968,Z1811,Z2590,Z3506⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3908,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1182,(R u120 (R u100 Z2056 100) 120),Z2850⟩,⟨⟨(R Z480 u12 12),Z4134,(R Z480 u12 12),(R Z480 u12 12)⟩,Z1384,(R Z2299 u173 173),Z3099⟩,⟨(R u79 Z774 79),Z1566,Z2414,Z3318⟩,⟨(R (R Z1013 u28 28) u148 148),(R u100 Z1868 100),Z2630,Z3610⟩⟩,⟨⟨⟨(R Z188 u76 76),(R (R Z3938 u12 12) u76 76),(R Z188 u76 76),(R Z188 u76 76)⟩,(R Z1229 u96 96),Z2135,(R u120 Z2910 120)⟩,⟨(R u79 Z550 79),(R u21 Z1452 21),Z2339,(R u121 Z3143 121)⟩,⟨Z898,(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3385⟩,⟨Z1039,(R u37 Z1912 37),(R (R Z2672 u36 36) u56 56),Z3665⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3767,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R u85 Z1106 85),(R u101 Z1985 101),(R u100 Z2693 100)⟩,⟨⟨Z385,Z4034,Z385,Z385⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u121 Z2941 121)⟩,⟨Z683,Z1507,Z2366,Z3210⟩,⟨Z941,Z1782,Z2553,Z3475⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3824,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1144 21),(R u100 Z2044 100),Z2823⟩,⟨⟨(R u65 Z443 65),Z4115,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1353,(R u100 Z2257 100),(R u121 Z3027 121)⟩,⟨(R u79 Z752 79),Z1543,Z2387,Z3291⟩,⟨Z972,(R u100 Z1848 100),Z2594,Z3522⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3916,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u32 Z1193 32),(R u57 Z2070 57),(R u120 Z2888 120)⟩,⟨⟨Z495,Z4141,Z495,Z495⟩,Z1391,(R u101 Z2311 101),Z3103⟩,⟨Z792,Z1592,(R u79 Z2418 79),Z3322⟩,⟨Z1017,(R u37 Z1875 37),Z2642,Z3635⟩⟩,⟨⟨⟨Z287,Z3945,Z287,Z287⟩,(R u57 Z1245 57),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u57 Z2925 57)⟩,⟨(R u79 Z556 79),(R u21 Z1462 21),Z2343,Z3166⟩,⟨(R Z904 u17 17),(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),Z2482,Z3418⟩,⟨(R u21 Z1046 21),(R u101 Z1933 101),Z2677,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3793,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1110 85),(R u101 Z1996 101),(R (R Z2776 u53 53) u56 56)⟩,⟨⟨Z404,Z4047,Z404,Z404⟩,Z1325,Z2213,(R u121 Z2945 121)⟩,⟨(R Z695 u142 142),(R u32 Z1513 32),Z2370,Z3231⟩,⟨Z945,(R u100 Z1796 100),(R (R Z2563 u58 58) u178 178),Z3493⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3867,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1157 85),(R u100 Z2048 100),(R (R Z2830 u53 53) u56 56)⟩,⟨⟨Z459,Z4122,Z459,Z459⟩,(R (R (R Z1364 u28 28) u59 59) u155 155),(R u100 Z2266 100),(R u121 Z3037 121)⟩,⟨(R u79 Z757 79),(R Z1547 u96 96),Z2399,Z3296⟩,⟨(R Z983 u81 81),(R u100 Z1855 100),Z2606,Z3551⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R (R Z3923 u12 12) u76 76),(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,(R Z1205 u56 56),(R u121 Z2093 121),(R u120 Z2896 120)⟩,⟨⟨Z505,Z4152,Z505,Z505⟩,Z1424,(R u101 Z2320 101),(R u57 Z3111 57)⟩,⟨(R u79 Z805 79),(R u79 Z1598 79),Z2425,Z3327⟩,⟨Z1023,(R u101 Z1895 101),Z2646,Z3642⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3953,(R Z296 u69 69),(R Z296 u69 69)⟩,(R Z1256 u17 17),Z2158,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R (R Z640 u5 5) u15 15),(R u85 Z1482 85),Z2347,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z921,(R (R Z1734 u33 33) u36 36),Z2486,Z3427⟩,⟨(R u85 Z1066 85),(R u101 Z1939 101),(R u100 Z2681 100),Z3742⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3811,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1129,Z2009,(R u120 Z2792 120)⟩,⟨⟨(R u1 Z414 1),Z4055,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1335,Z2220,(R u121 Z2976 121)⟩,⟨Z714,Z1517,Z2374,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R Z957 u17 17),(R u100 Z1800 100),Z2574,Z3500⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3872,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1168 85),Z2052,(R u120 Z2840 120)⟩,⟨⟨Z476,Z4126,Z476,Z476⟩,Z1369,(R u37 Z2281 37),(R u121 Z3041 121)⟩,⟨(R u79 Z769 79),(R u32 Z1557 32),Z2409,(R u120 Z3304 120)⟩,⟨Z990,(R u100 Z1862 100),(R (R Z2616 u59 59) u179 179),Z3599⟩⟩,⟨⟨⟨(R u100 Z177 100),(R (R Z3931 u12 12) u76 76),(R u100 Z177 100),(R u100 Z177 100)⟩,Z1220,(R u121 Z2106 121),(R u120 Z2906 120)⟩,⟨⟨Z528,Z4167,Z528,Z528⟩,(R (R Z1443 u76 76) u96 96),Z2332,(R Z3129 u53 53)⟩,⟨Z883,(R u32 Z1609 32),Z2435,Z3353⟩,⟨Z1032,(R u37 Z1907 37),Z2656,Z3649⟩⟩,⟨⟨⟨(R u79 Z334 79),Z3960,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u121 Z1274 121),Z2165,(R u121 Z2933 121)⟩,⟨(R u79 Z647 79),(R u85 Z1490 85),Z2353,Z3193⟩,⟨Z925,(R u100 Z1752 100),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3443⟩,⟨(R u21 Z1078 21),Z1958,(R u120 (R u100 Z2685 100) 120),Z3749⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
