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
private def s2745328 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 12080930868) (lf 57349) (lf 57349)) (lf 6715398561535624495238) (lf 1035941177349128326) (lf 1153052362330144976)) (node (node (lf 11342585993) (lf 139650191573046) (lf 11342585993) (lf 11342585993)) (lf 15906218125) (lf 1712209) (lf 141304224653501)) (node (lf 47832446984211) (lf 103916265447589) (lf 138553297944780) (lf 3244321)) (node (lf 53328528777233) (lf 68723570810909) (lf 9076870067985174806694) (lf 3318163))) (node (node (node (lf 873787397950718084) (lf 15436374118) (lf 873787397950718084) (lf 873787397950718084)) (lf 97318121824393) (lf 1679555) (lf 2007251)) (node (node (lf 11745239183) (lf 16913031292) (lf 11745239183) (lf 11745239183)) (lf 12819226791) (lf 5839151123) (lf 69827176415294)) (node (lf 1319049) (lf 30239925518358) (lf 139652943790286) (lf 3162411)) (node (lf 1859747) (lf 8523341879) (lf 15638241449) (lf 3211631))) (node (node (node (lf 7231862348606289805445) (lf 11274993704) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 385059) (lf 6241755149) (lf 17114783975)) (node (node (lf 7674638256168252833928) (lf 1925206) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 97318524493969) (lf 6241869907) (lf 3195139)) (node (lf 33537051025429) (lf 12416622761) (lf 59930430971973) (lf 3326271)) (node (lf 125905692598437) (lf 4094042145) (lf 13429788191944845393964) (lf 98965710602256))) (node (node (node (lf 7305658333200028598407) (lf 126455917625396) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 3288703013) (lf 7449731143) (lf 16846119099)) (node (node (lf 46732801122323) (lf 139653278580836) (lf 46732801122323) (lf 46732801122323)) (lf 12282405043) (lf 53332555816989) (lf 3227925)) (node (lf 8117288054694580748428) (lf 12550824091) (lf 61029942616135) (lf 3244363)) (node (lf 56627600613383) (lf 55531042086981) (lf 17114718439) (lf 100066027552796)))) (node (node (node (node (lf 286727) (lf 1597475) (lf 286727) (lf 286727)) (lf 1384489) (lf 1712325) (lf 1153052362061512880)) (node (node (lf 15944059559941) (lf 1597526) (lf 15944059559941) (lf 15944059559941)) (lf 4228259887) (lf 1712335) (lf 9445872513900345131228)) (node (lf 1237139) (lf 9002857885867424759972) (lf 1826911) (lf 3178789)) (node (lf 1319069) (lf 139100906021045) (lf 66527500754985) (lf 3228003))) (node (node (node (lf 4630585349) (lf 1925283) (lf 4630585349) (lf 4630585349)) (lf 128105521160357) (lf 1925327) (lf 2023635)) (node (node (lf 13892968591) (lf 786516) (lf 13892968591) (lf 13892968591)) (lf 16040583343) (lf 50583239802948) (lf 141304358887615)) (node (lf 1270064574820999186) (lf 105015777091751) (lf 53332622934048) (lf 3309867)) (node (lf 29139809902597) (lf 11732696719070832541742) (lf 893035) (lf 3342703))) (node (node (node (lf 2617434119) (lf 11275165736) (lf 2617434119) (lf 2617434119)) (lf 876603) (lf 15906513101) (lf 8523849851)) (node (node (lf 5570207763) (lf 15301640288) (lf 5570207763) (lf 5570207763)) (lf 11879686313) (lf 4501428942933745877018) (lf 3260675)) (node (lf 51131384602653) (lf 4094124083) (lf 486445941139456036) (lf 3227973)) (node (lf 99517413499013) (lf 34088887386144) (lf 16980484301) (lf 9664380944))) (node (node (node (lf 1188959098322862084) (lf 138550545711156) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 3020201997) (lf 7449731087) (lf 68727731888189)) (node (node (lf 46732801122309) (lf 138553901154406) (lf 46732801122309) (lf 46732801122309)) (lf 12282388627) (lf 68725987057749) (lf 3211543)) (node (lf 8117414157133615890572) (lf 4094124085) (lf 61029808136231) (lf 3178833)) (node (lf 88859811084653856798556166) (lf 15369609413) (lf 17114718383) (lf 10469687324)))) (node (node (node (node (lf 1204357) (lf 1335380) (lf 1204357) (lf 1204357)) (lf 216195324652584968) (lf 1044949476048404616) (lf 1007667)) (node (node (lf 112710479126669) (lf 15302418532) (lf 112710479126669) (lf 112710479126669)) (lf 7449468967) (lf 14027432081) (lf 9335178535360133824700)) (node (lf 12282159239) (lf 9002857885867424645268) (lf 69825498701911) (lf 3309861)) (node (lf 1335331) (lf 139100905971869) (lf 1621361843598295080) (lf 3211625))) (node (node (node (lf 2508919334607006007301) (lf 16912769148) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 8560118009301034123428) (lf 1679437) (lf 2056371)) (node (node (lf 2951695233922430500872) (lf 1925204) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 3288719401) (lf 52232641470487) (lf 9445881521099733975230)) (node (lf 12550643867) (lf 9076653869361651925158) (lf 6913040483) (lf 3277107)) (node (lf 55528894341157) (lf 12819292335) (lf 1941739) (lf 3219847))) (node (node (node (lf 10134560903) (lf 139649252048936) (lf 10134560903) (lf 10134560903)) (lf 1532077) (lf 15906611405) (lf 8523833403)) (node (node (lf 10134659219) (lf 983136) (lf 10134659219) (lf 10134659219)) (lf 1466419) (lf 14967070931) (lf 3350935)) (node (lf 86322065875085) (lf 8254906427) (lf 130307497435301) (lf 3162439)) (node (lf 8412490009117514285188) (lf 581699) (lf 139104127590573) (lf 15771762704))) (node (node (node (lf 11342520455) (lf 12214517814) (lf 11342520455) (lf 11342520455)) (lf 12685025453) (lf 16040730831) (lf 68727664771132)) (node (node (lf 10537312403) (lf 16912449643) (lf 10537312403) (lf 10537312403)) (lf 29140480991253) (lf 68725987057693) (lf 3326231)) (node (lf 855771900466610318) (lf 68723570860061) (lf 495453140528185382) (lf 3244381)) (node (lf 127005338443943) (lf 1630279) (lf 140203773255855) (lf 10469859356)))) (node (node (node (node (lf 1335431) (lf 1335392) (lf 1335431) (lf 1335431)) (lf 468400752277356552) (lf 745551) (lf 67076786634802)) (node (node (lf 918828891648401540) (lf 1925315) (lf 918828891648401540) (lf 918828891648401540)) (lf 11879702695) (lf 5839167571) (lf 69827243532351)) (node (lf 1237129) (lf 30239992635415) (lf 12913288357932669026382) (lf 3227943)) (node (lf 811043) (lf 1564735) (lf 1908967) (lf 3244397))) (node (node (node (lf 11074117765) (lf 100066832859176) (lf 11074117765) (lf 11074117765)) (lf 8560118009301034107016) (lf 6241755205) (lf 16980549861)) (node (node (lf 7674566190327676371080) (lf 786518) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 26941055115281) (lf 47834259308566) (lf 17249067261)) (node (lf 14698373275) (lf 9076653868811560468630) (lf 1876069) (lf 3309885)) (node (lf 88255274378863047984037892) (lf 1144019321196298414) (lf 1941613) (lf 85771570872336))) (node (node (node (lf 13355835527) (lf 12080283700) (lf 13355835527) (lf 13355835527)) (lf 1532067) (lf 5436465223) (lf 16980599003)) (node (node (lf 7748434236364146507923) (lf 15301697636) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 3959873587) (lf 9224371956933029675162) (lf 3293449)) (node (lf 121508719763613) (lf 16845873339) (lf 9003056068993060733092) (lf 3293511)) (node (lf 25841275035655) (lf 1630403) (lf 69826438291503) (lf 10469269532))) (node (node (node (lf 9731907717) (lf 12214689846) (lf 9731907717) (lf 9731907717)) (lf 11611185293) (lf 16040845519) (lf 139105067180253)) (node (node (lf 12147990677) (lf 16912449656) (lf 12147990677) (lf 12147990677)) (lf 29140413874196) (lf 105181121531399715726917660) (lf 3293467)) (node (lf 999903581619536014) (lf 4094009373) (lf 9076870068535266394278) (lf 3211615)) (node (lf 100617059360903) (lf 12027664488512300269574) (lf 17248919761) (lf 139648446742556))))) (node (node (node (node (node (lf 155653) (lf 12214255651) (lf 155653) (lf 155653)) (lf 8486322024707362447522) (lf 14027382981) (lf 1153052362330144944)) (node (node (lf 1187977) (lf 688195) (lf 1187977) (lf 1187977)) (lf 8707709976289488437388) (lf 53331750412305) (lf 141304224522429)) (node (lf 47832446984199) (lf 101716973625493) (lf 121510666272924) (lf 3277089)) (node (lf 6509830173) (lf 68723570745373) (lf 1908841) (lf 3342687))) (node (node (node (lf 1089541) (lf 876579) (lf 1089541) (lf 1089541)) (lf 128104984289447) (lf 1794253) (lf 2007219)) (node (node (lf 13892722831) (lf 17046683715) (lf 13892722831) (lf 13892722831)) (lf 11745419407) (lf 14698569875) (lf 69826371108926)) (node (lf 1515657) (lf 34088551759894) (lf 53332690051105) (lf 3195179)) (node (lf 1351717) (lf 8523341871) (lf 15638241449) (lf 3244399))) (node (node (node (lf 1105927) (lf 11275075624) (lf 1105927) (lf 1105927)) (lf 483375) (lf 7315496973) (lf 17114783927)) (node (node (lf 1204243) (lf 983126) (lf 1204243) (lf 1204243)) (lf 11879702697) (lf 8255152219) (lf 3219847)) (node (lf 51131384569883) (lf 101717040857256) (lf 57731139018789) (lf 3350935)) (node (lf 99517145063557) (lf 34088887386144) (lf 16980484325) (lf 100065222246416))) (node (node (node (lf 1122313) (lf 12080472116) (lf 1122313) (lf 1122313)) (lf 4094042157) (lf 5302181903) (lf 2072701)) (node (node (lf 29139004465157) (lf 15435915366) (lf 29139004465157) (lf 29139004465157)) (lf 12550840499) (lf 68725718605909) (lf 3277077)) (node (lf 8117414157133615939732) (lf 16845856923) (lf 57731273252903) (lf 3260747)) (node (lf 56628540203047) (lf 55531042021381) (lf 16040911055) (lf 10469531676)))) (node (node (node (node (lf 286739) (lf 1335363) (lf 286739) (lf 286739)) (lf 26940786663461) (lf 1613961) (lf 1153051262549885104)) (node (node (lf 24740957921293) (lf 786499) (lf 24740957921293) (lf 24740957921293)) (lf 7449485359) (lf 14027448465) (lf 9445872513900345131196)) (node (lf 12282159251) (lf 9002857885867424759956) (lf 53332690034775) (lf 3195173)) (node (lf 10805813393) (lf 139100906021021) (lf 66527500738601) (lf 3309923))) (node (node (node (lf 2483200005) (lf 983075) (lf 2483200005) (lf 2483200005)) (lf 101716705222793) (lf 1794243) (lf 2023603)) (node (node (lf 927837190414786694) (lf 15301640276) (lf 927837190414786694) (lf 927837190414786694)) (lf 16040452239) (lf 50583239802900) (lf 141304358756543)) (node (lf 1270064576834273307) (lf 101717107859607) (lf 53332622835744) (lf 3326251)) (node (lf 55528894308389) (lf 12819325111) (lf 909419) (lf 3252619))) (node (node (node (lf 4764917767) (lf 15771959336) (lf 4764917767) (lf 4764917767)) (lf 10994736881380318609442) (lf 14832738501) (lf 8389615707)) (node (node (lf 1812127763) (lf 15435874400) (lf 1812127763) (lf 1812127763)) (lf 11879686289) (lf 14967087323) (lf 3293443)) (node (lf 51131384569877) (lf 8254890043) (lf 468429893160960036) (lf 3260741)) (node (lf 125906229502117) (lf 4161142816) (lf 16980484269) (lf 9664462864))) (node (node (node (lf 1188972292462395396) (lf 139650057355316) (lf 1188972292462395396) (lf 1188972292462395396)) (lf 7315234853) (lf 4058707078566841466894) (lf 68726792364093)) (node (node (lf 10182836931262867980292) (lf 139653412798566) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 12550824083) (lf 53332555767837) (lf 3227927)) (node (lf 12819062927) (lf 4094124061) (lf 495453140528414790) (lf 3293521)) (node (lf 88859811120685952352403462) (lf 13758931077) (lf 16040714415) (lf 10469769244)))) (node (node (node (node (lf 1335429) (lf 704547) (lf 1335429) (lf 1335429)) (lf 468400752277372964) (lf 647245) (lf 811091)) (node (node (lf 95118293049477) (lf 15436636262) (lf 95118293049477) (lf 95118293049477)) (lf 4228243471) (lf 14027432081) (lf 9445872510601273245884)) (node (lf 12282159251) (lf 1499191) (lf 69825498701903) (lf 3326245)) (node (lf 303139) (lf 139100905906333) (lf 15638257893) (lf 3342697))) (node (node (node (lf 9463472261) (lf 17046683683) (lf 9463472261) (lf 9463472261)) (lf 8560081976655523119240) (lf 5436448837) (lf 1859795)) (node (node (lf 114908697043081) (lf 983124) (lf 114908697043081) (lf 114908697043081)) (lf 26941189333009) (lf 52232641372183) (lf 9445881521099197104318)) (node (lf 14698127515) (lf 9076653869361651925142) (lf 106993846205060452603936802) (lf 3309875)) (node (lf 55528357404677) (lf 140200551833775) (lf 1958123) (lf 3277179))) (node (node (node (lf 11208302727) (lf 100067638165556) (lf 11208302727) (lf 11208302727)) (lf 1925293) (lf 14832738445) (lf 8255135803)) (node (node (lf 14161191059) (lf 16912449632) (lf 14161191059) (lf 14161191059)) (lf 3691421747) (lf 14967070875) (lf 3178761)) (node (lf 103914386186381) (lf 4501284810151336230938) (lf 9003074085041039229124) (lf 3211591)) (node (lf 8412526040113556504708) (lf 680003) (lf 139104127393965) (lf 9664659472))) (node (node (node (lf 1122439) (lf 12214599734) (lf 1122439) (lf 1122439)) (lf 11879686285) (lf 14966972615) (lf 563017030879117372)) (node (node (lf 12147925139) (lf 16913358972) (lf 12147925139) (lf 12147925139)) (lf 33538661720085) (lf 68725718556749) (lf 3162395)) (node (lf 999887088542466190) (lf 4094074925) (lf 495452590436827174) (lf 3277149)) (node (lf 100616656707719) (lf 56630687948871) (lf 17248936169) (lf 15771861020)))) (node (node (node (node (lf 1597575) (lf 15301640227) (lf 1597575) (lf 1597575)) (lf 97318121824421) (lf 876623) (lf 2023669)) (node (node (lf 918828892453707908) (lf 983107) (lf 918828892453707908) (lf 918828892453707908)) (lf 12819243183) (lf 6107603027) (lf 69826438225983)) (node (lf 1515671) (lf 34638307581975) (lf 12913288357382577635406) (lf 3260711)) (node (lf 1351843) (lf 4228341815) (lf 15638257833) (lf 3309933))) (node (node (node (lf 13221601413) (lf 11274838056) (lf 13221601413) (lf 13221601413)) (lf 385069) (lf 7315497029) (lf 16980549813)) (node (node (lf 7674638247921714299016) (lf 15301640278) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 3288702993) (lf 51682885550102) (lf 17249059068)) (node (lf 981886983818403986) (lf 101717107974313) (lf 59930162520133) (lf 3162431)) (node (lf 88255274414894044026257412) (lf 4228358193) (lf 68726792429645) (lf 9663963152))) (node (node (node (lf 11208417415) (lf 12080300084) (lf 11208417415) (lf 11208417415)) (lf 1925307) (lf 6376005711) (lf 16980598971)) (node (node (lf 1220629) (lf 15772450916) (lf 1220629) (lf 1220629)) (lf 3691405331) (lf 1810525) (lf 3326217)) (node (lf 121506572181645) (lf 12819325107) (lf 9003074083391570215076) (lf 3342663)) (node (lf 56628003282983) (lf 1728707) (lf 13503584176538450182222) (lf 10940022812))) (node (node (node (lf 11342520453) (lf 15772074038) (lf 11342520453) (lf 11342520453)) (lf 15906218149) (lf 14966972559) (lf 141304224719069)) (node (node (lf 12147925125) (lf 17046683768) (lf 12147925125) (lf 12147925125)) (lf 270245118056103956) (lf 105181121517887267174711324) (lf 3326235)) (node (lf 999903581216882830) (lf 8389107757) (lf 8781695141208057757862) (lf 3244383)) (node (lf 127005875364007) (lf 12027736546106338197510) (lf 17248919729) (lf 11274616867))))) (node (node (node (node (node (lf 286725) (lf 12215148598) (lf 286725) (lf 286725)) (lf 8486285992611741450374) (lf 1630405) (lf 1071986469257216176)) (node (node (lf 11342585993) (lf 1597524) (lf 11342585993) (lf 11342585993)) (lf 1433647) (lf 53331750395921) (lf 139104664527069)) (node (lf 1252030384766599174) (lf 103915996881045) (lf 138553297944732) (lf 3293473)) (node (lf 6509830161) (lf 95509714816837451367415836) (lf 66527500755045) (lf 3162467))) (node (node (node (lf 1409359877) (lf 1925155) (lf 1409359877) (lf 1409359877)) (lf 101716705222821) (lf 1925325) (lf 2056439)) (node (node (lf 11745222791) (lf 17047249022) (lf 11745222791) (lf 11745222791)) (lf 16040452263) (lf 119860928987282) (lf 572024230268092478)) (node (lf 828750302433935496) (lf 279253416822489110) (lf 53332689952801) (lf 3244331)) (node (lf 29140078370853) (lf 69823216705591) (lf 1908905) (lf 3285391))) (node (node (node (lf 1543577607) (lf 125355600674856) (lf 1543577607) (lf 1543577607)) (lf 876591) (lf 14027432133) (lf 16577781943)) (node (node (lf 1543675923) (lf 16912449622) (lf 1543675923) (lf 1543675923)) (lf 11879702673) (lf 6376087635) (lf 3227907)) (node (lf 33537319477269) (lf 1531963) (lf 59930162274341) (lf 3178821)) (node (lf 125906229469349) (lf 4161241136) (lf 15906676941) (lf 13087408144))) (node (node (node (lf 22541129293831) (lf 15772057652) (lf 22541129293831) (lf 22541129293831)) (lf 7315267629) (lf 7449862223) (lf 68727732019293)) (node (node (lf 46731190509573) (lf 15772467302) (lf 46731190509573) (lf 46731190509573)) (lf 12148170899) (lf 51133398294557) (lf 3293461)) (node (lf 8117414157133615939724) (lf 9224227824150620029082) (lf 61029808365639) (lf 3293515)) (node (lf 56628540137479) (lf 11953868503918561476612) (lf 16040911023) (lf 13087506460)))) (node (node (node (node (lf 9518817198302440767492) (lf 1597603) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 26940786663433) (lf 1908945) (lf 1007715)) (node (node (lf 86321394720901) (lf 1597536) (lf 86321394720901) (lf 86321394720901)) (lf 4228243495) (lf 14027448465) (lf 9445872513900345000124)) (node (lf 1237127) (lf 9002839869819446395028) (lf 69825498701915) (lf 3227941)) (node (lf 1319057) (lf 103915996946589) (lf 1621361843598311524) (lf 3342691))) (node (node (node (lf 4630683653) (lf 1335416) (lf 4630683653) (lf 4630683653)) (lf 128105521225897) (lf 1925339) (lf 2056419)) (node (node (lf 1187857) (lf 15435874388) (lf 1187857) (lf 1187857)) (lf 8781505959783715618958) (lf 46734747664404) (lf 9445881521099734106334)) (node (lf 1270064576834265106) (lf 105015642742935) (lf 53332488618016) (lf 3211569)) (node (lf 55528088969221) (lf 140200551866551) (lf 876643) (lf 3187075))) (node (node (node (lf 4765048839) (lf 11275272232) (lf 4765048839) (lf 4765048839)) (lf 1433773) (lf 15906480325) (lf 8389615675)) (node (node (lf 3422740499) (lf 876640) (lf 3422740499) (lf 3422740499)) (lf 11879653521) (lf 16846135515) (lf 3318163)) (node (lf 3394471143134332141580) (lf 4228341811) (lf 486444291670442020) (lf 3293509)) (node (lf 125906229436549) (lf 4026925088) (lf 15906480301) (lf 125353990062096))) (node (node (node (lf 9731907719) (lf 13087719478) (lf 9731907719) (lf 9731907719)) (lf 7315365933) (lf 14027448519) (lf 68727664902236)) (node (node (lf 10182981046450943836164) (lf 983147) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 1482805) (lf 68725987057741) (lf 3277079)) (node (lf 14966546575) (lf 8389107771) (lf 495453140528414758) (lf 3342673)) (node (lf 100617059377319) (lf 15369543813) (lf 140203773452495) (lf 125354795368476)))) (node (node (node (node (lf 1597573) (lf 1335382) (lf 1597573) (lf 1597573)) (lf 468396903785332744) (lf 745549) (lf 811059)) (node (node (lf 112710479093893) (lf 876611) (lf 112710479093893) (lf 112710479093893)) (lf 7449600047) (lf 1712273) (lf 2089087)) (node (lf 12282159239) (lf 34638307680295) (lf 69825364451415) (lf 3162407)) (node (lf 319523) (lf 1135011022429913260) (lf 15638257893) (lf 3178861))) (node (node (node (lf 10000343173) (lf 17046986878) (lf 10000343173) (lf 10000343173)) (lf 8560118005452542083208) (lf 6241787981) (lf 1859763)) (node (node (lf 114910844559501) (lf 16912449620) (lf 114910844559501) (lf 114910844559501)) (lf 3288719377) (lf 51682885648454) (lf 9445881518900173848766)) (node (lf 120407060603027) (lf 9076626847213796245654) (lf 15504023779) (lf 3195197)) (node (lf 55528894275589) (lf 17114325175) (lf 1925347) (lf 3309947))) (node (node (node (lf 13355786375) (lf 12080144436) (lf 13355786375) (lf 13355786375)) (lf 1532079) (lf 8707854109071898083468) (lf 114248139091603012690067514)) (node (node (lf 14161207443) (lf 17046683744) (lf 14161207443) (lf 14161207443)) (lf 3959857203) (lf 14698569883) (lf 3211529)) (node (lf 121506572230797) (lf 12819341499) (lf 9003074085041039229092) (lf 3227975)) (node (lf 1368103) (lf 811075) (lf 1957999) (lf 138548129792016))) (node (node (node (lf 11342520455) (lf 125356540198966) (lf 11342520455) (lf 11342520455)) (lf 15906250925) (lf 16040714439) (lf 68726725247036)) (node (node (lf 99516339626131) (lf 17046683755) (lf 99516339626131) (lf 99516339626131)) (lf 32988906012708) (lf 51132995575837) (lf 3195163)) (node (lf 999903581619568790) (lf 4094074909) (lf 131407143526599) (lf 3293533)) (node (lf 127005875314855) (lf 56630151012359) (lf 16040927409) (lf 10469965852)))) (node (node (node (node (lf 1335443) (lf 15302156388) (lf 1335443) (lf 1335443)) (lf 101716168335525) (lf 876635) (lf 2056437)) (node (node (lf 1216014783430647814) (lf 1597560) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 11879702671) (lf 5704933395) (lf 69827176546398)) (node (lf 1319061) (lf 34088551858214) (lf 17114587355) (lf 3309863)) (node (lf 1368227) (lf 8523341883) (lf 15638257833) (lf 3342701))) (node (node (node (lf 11074183301) (lf 13087604776) (lf 11074183301) (lf 11074183301)) (lf 368675) (lf 5167947789) (lf 16443547829)) (node (node (lf 7674638256168252850316) (lf 15435874390) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 3288670225) (lf 1794139) (lf 3162371)) (node (lf 1286173) (lf 12416639157) (lf 59930162520101) (lf 3211583)) (node (lf 99517413531813) (lf 4228358177) (lf 68726792429613) (lf 10939924496))) (node (node (node (lf 13355901063) (lf 12080382004) (lf 13355901063) (lf 13355901063)) (lf 1053944579064430754) (lf 7449747535) (lf 17114816731)) (node (node (lf 29139004465171) (lf 15301804132) (lf 29139004465171) (lf 29139004465171)) (lf 3959840787) (lf 53332555817045) (lf 3244303)) (node (lf 121508719730829) (lf 12819325083) (lf 9003074085041038983332) (lf 3162443)) (node (lf 30239321546759) (lf 1859779) (lf 13503516619794991923246) (lf 92369446043676))) (node (node (node (lf 1122437) (lf 12214796342) (lf 1122437) (lf 1122437)) (lf 12684992653) (lf 16040714383) (lf 141304224719037)) (node (node (lf 99516339626117) (lf 139654889193596) (lf 99516339626117) (lf 99516339626117)) (lf 32988905898004) (lf 139103053766813) (lf 3178785)) (node (lf 1318945) (lf 8389107741) (lf 9076843046387410583718) (lf 3277151)) (node (lf 127005338427527) (lf 15503843527) (lf 17248886961) (lf 11275624488))))) (node (node (node (node (node (lf 155655) (lf 548899) (lf 155655) (lf 155655)) (lf 8486322024707295297670) (lf 1712327) (lf 1153052362329948336)) (node (node (lf 1384585) (lf 704579) (lf 1384585) (lf 1384585)) (lf 3288719399) (lf 1513254010252525584) (lf 139104664527037)) (node (lf 1252047976952643590) (lf 6936804533563976614036) (lf 138553297830044) (lf 3326241)) (node (lf 1297089471455658000) (lf 103916399665309) (lf 57731273498665) (lf 3195235))) (node (node (node (lf 2483101701) (lf 1335403) (lf 2483101701) (lf 2483101701)) (lf 128104984289445) (lf 1695939) (lf 2023651)) (node (node (lf 13892706439) (lf 704596) (lf 13892706439) (lf 13892706439)) (lf 12819226767) (lf 51132995510293) (lf 141304358985919)) (node (lf 1270046982634954770) (lf 101717107957927) (lf 53332622934096) (lf 3260715)) (node (lf 55528357437477) (lf 69823216672815) (lf 1925227) (lf 3309935))) (node (node (node (lf 4764803079) (lf 126455112319016) (lf 4764803079) (lf 4764803079)) (lf 483363) (lf 14832771277) (lf 2056315)) (node (node (lf 3422724115) (lf 17046683734) (lf 3422724115) (lf 3422724115)) (lf 97318390276241) (lf 8255168603) (lf 3252619)) (node (lf 51129505521685) (lf 4228358203) (lf 486445941139456068) (lf 3195205)) (node (lf 125905424130181) (lf 4161241120) (lf 15906676909) (lf 9664364560))) (node (node (node (lf 22541129293829) (lf 12080578612) (lf 22541129293829) (lf 22541129293829)) (lf 4094009381) (lf 6375989263) (lf 68727732019261)) (node (node (lf 46732801187861) (lf 15436021862) (lf 46732801187861) (lf 46732801187861)) (lf 12550856883) (lf 53332555767885) (lf 3326229)) (node (lf 8117414155484147122316) (lf 1548349) (lf 56631493189671) (lf 3342667)) (node (lf 88858040197222780681601030) (lf 11953940561512599404548) (lf 17114718415) (lf 10469670940)))) (node (node (node (node (lf 1106053) (lf 688163) (lf 1106053) (lf 1106053)) (lf 57727649128485) (lf 1908873) (lf 1007699)) (node (node (lf 95118293082253) (lf 15301640259) (lf 95118293082253) (lf 95118293082253)) (lf 3154436111) (lf 1712333) (lf 9445872513899808129212)) (node (lf 1499287) (lf 9002857884217955877012) (lf 53332690001999) (lf 3260709)) (node (lf 10805813393) (lf 139100905971885) (lf 1621361843598311464) (lf 3178857))) (node (node (node (lf 4630814725) (lf 16912449571) (lf 4630814725) (lf 4630814725)) (lf 6789194545579406164104) (lf 1053962173398220994) (lf 2056403)) (node (node (lf 26940249612297) (lf 876628) (lf 26940249612297) (lf 26940249612297)) (lf 1450033) (lf 50583239688212) (lf 9445881521099734106302)) (node (lf 10537361555) (lf 7010591510958326464662) (lf 1859683) (lf 3227955)) (node (lf 29140078338053) (lf 17114325179) (lf 1007723) (lf 3195259))) (node (node (node (lf 9597689991) (lf 138549740404776) (lf 9597689991) (lf 9597689991)) (lf 1417379) (lf 13758931085) (lf 8523833435)) (node (node (lf 3025491222364862709779) (lf 1925216) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 797232803100295312) (lf 14832853147) (lf 3326211)) (node (lf 3394471143134332092428) (lf 4228341787) (lf 486445941139210276) (lf 3342661)) (node (lf 6641602578041397330052) (lf 565315) (lf 139104127590605) (lf 126453501706256))) (node (node (node (lf 9731907719) (lf 12214501430) (lf 9731907719) (lf 9731907719)) (lf 11879686309) (lf 14966989007) (lf 68727664902204)) (node (node (lf 10182981059645553156114) (lf 1925240) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 33538661834773) (lf 53332555702301) (lf 3293463)) (node (lf 12819030159) (lf 68723570860085) (lf 468430992672604198) (lf 3178845)) (node (lf 96218610196615) (lf 1026932878448541828) (lf 140203773452463) (lf 126454307012636)))) (node (node (node (node (lf 1204359) (lf 786467) (lf 1204359) (lf 1204359)) (lf 468400752277372936) (lf 876621) (lf 679987)) (node (node (lf 112711552966797) (lf 1925187) (lf 112711552966797) (lf 112711552966797)) (lf 4058562945784431820814) (lf 1728595) (lf 69827243663423)) (node (lf 1237141) (lf 34638307680279) (lf 69825364418639) (lf 3211559)) (node (lf 417827) (lf 1135011022429847708) (lf 128108608659625) (lf 3195245))) (node (node (node (lf 11074084997) (lf 98967321215016) (lf 11074084997) (lf 11074084997)) (lf 8560118009301034123400) (lf 7315529805) (lf 9224480056518695862450)) (node (node (lf 6493974569610265067656) (lf 17046683732) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 3288703017) (lf 51682885648406) (lf 9408965512754617893054)) (node (lf 120409073885339) (lf 9076653869361651826838) (lf 8634112179769926238370) (lf 3277117)) (node (lf 88253503491431971867082756) (lf 17114325167) (lf 2056427) (lf 3342715))) (node (node (node (lf 11208351879) (lf 13087703092) (lf 11208351879) (lf 11208351879)) (lf 1925295) (lf 1695823) (lf 17114833147)) (node (node (lf 14161240211) (lf 126459138850916) (lf 14161240211) (lf 14161240211)) (lf 3557187603) (lf 16846119067) (lf 3227913)) (node (lf 121508719730843) (lf 12685107355) (lf 8707908163813707907236) (lf 3260743)) (node (lf 30239724216359) (lf 1614019) (lf 69826438291535) (lf 139647641436176))) (node (node (node (lf 9731907717) (lf 126456051843126) (lf 9731907717) (lf 9731907717)) (lf 12684992677) (lf 13893165199) (lf 141304224768221)) (node (node (lf 10537312389) (lf 17047576702) (lf 10537312389) (lf 10537312389)) (lf 32988906012692) (lf 68725718556701) (lf 3244315)) (node (lf 999903581619568782) (lf 8389107765) (lf 9076870068535266394310) (lf 3342685)) (node (lf 127004935774343) (lf 56630687883271) (lf 17248936145) (lf 138548935098396)))) (node (node (node (node (lf 1597587) (lf 15435874339) (lf 1597587) (lf 1597587)) (lf 101716705222823) (lf 12175328519692063703106) (lf 2007267)) (node (node (lf 9731956871) (lf 16912449603) (lf 9731956871) (lf 9731956871)) (lf 16040468655) (lf 6107619411) (lf 69827176546366)) (node (lf 1515669) (lf 34088551858198) (lf 17114587343) (lf 3326247)) (node (lf 1466531) (lf 4228309039) (lf 1908965) (lf 3162479))) (node (node (node (lf 13221798021) (lf 11274977320) (lf 13221798021) (lf 13221798021)) (lf 483373) (lf 7315628109) (lf 138554908639412)) (node (node (lf 7674638256168252850312) (lf 876630) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 11215841098488869093392) (lf 6376104027) (lf 3187075)) (node (lf 18143888236565) (lf 12416639145) (lf 55531981545509) (lf 3277119)) (node (lf 95119098552453) (lf 4228259873) (lf 13429720636300764741676) (lf 92368640737296))) (node (node (node (lf 13356032135) (lf 125356405981236) (lf 13356032135) (lf 13356032135)) (lf 1417261) (lf 6375989319) (lf 17114816699)) (node (node (lf 46731190509587) (lf 138553766936676) (lf 46731190509587) (lf 46731190509587)) (lf 92484965266054652776169490) (lf 68725987057755) (lf 3178773)) (node (lf 6936696433977169445004) (lf 16845889723) (lf 1892455) (lf 3195211)) (node (lf 56628540153895) (lf 1613893) (lf 13503584176538449985582) (lf 98966515908636))) (node (node (node (lf 11342520453) (lf 138550679928886) (lf 11342520453) (lf 11342520453)) (lf 15906349229) (lf 8781650092566125265038) (lf 141304224653533)) (node (lf 1237015) (lf 99517816152213) (lf 139103053652125) (lf 3211553)) (node (lf 2214830097) (lf 68723570810925) (lf 9076870068535266164902) (lf 3293535)) (node (lf 127005875298439) (lf 15503777927) (lf 17248690353) (lf 12080021539))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12d232ac5af0ca9 0xcda47fc3f30a1e 0xc42197c32f0c56 0xe34183c3070c46) (w 0xcca188c0fd0392 0x70c183433785c2 0x1924350490181fa 0x241624c84b69207)) (q (w 0x241e13b827902bd 0x2426336860f0951 0x1042485c60f0d41 0x113c04c490d8b3a) (w 0x1a4c30e868e921f 0x113c22581668d1f 0x1abc152833882cf 0xe2c1c9825d0766))) (q (q (w 0x187c2ae46938d1e 0xaac05545578aae 0x18ac31a85788abb 0x244e308831e9223) (w 0x185c25b49158d42 0x2466169831e922f 0x57a48dc4990955 0x8248ec12f01ea)) (q (w 0x81a48fc109021a 0x1c6a490c2a10652 0x170c42f471b8f4a 0x170c455492390d2) (w 0x18ec47c4925916a 0x24a6298856a924f 0xab2495c4990969 0x1ec43af492d8bd2)))) (q (q (q (w 0x24c61a0884c925f 0xcba499c3b704b9 0xed41994935876a 0x170c2a949378c86) (w 0x24ee307869c9273 0x24c4433493d896a 0x250632b868a927f 0x6f40e288db04b9)) (q (w 0xe8435049438336 0x251e2c288c8928b 0x41237ac7b10de9 0x6240b849498dd2) (w 0x2536315830a9297 0x4924a7c6e9020d 0x624092495181f2 0xa3c18e495381f2))) (q (q (w 0x6240b9428f8526 0x255616982f88527 0x1bba4abc5c30d1d 0x1e043b246cd8d9a) (w 0x1bbe125841f0e52 0x219a4acc5e904b9 0xb94185495b8c76 0x118c234893c92bb)) (q (w 0x24f60de830688d3 0x1cae12586d10e55 0xcba4afc6430665 0x7cc030496183e6) (w 0x259630a854a92c7 0x259e1c8863b0d19 0xf2a4b4c65b04b9 0x1eac375496b8732))))) (q (q (q (q (w 0x1f9c07c88588dd7 0x20dc19f885292db 0xd0419e883892df 0xcfc3f0496f92de) (w 0x1b4437849718fba 0x9724b9c1050de3 0x2274010497584de 0xcfc43c489d905a)) (q (w 0xcfc43e49779092 0x13fc2e4868e92f3 0x25f6288852a92f7 0x25fe0fa86450afd) (w 0xcba4c0c3910615 0xeb412e498383da 0x66c0ce8234930b 0x26262dc868e930f))) (q (q (w 0x1a824c5c4990959 0x16944c3498d8c9e 0x26461648236931f 0x12b24c9c6430669) (w 0x1ca412549958c2e 0x16740fb82368e53 0x1a4c3118688932f 0x128c09a84d88d27)) (q (w 0x2054444891e826b 0x2214408891e9333 0xb8431d8980923f 0x13c41c086709303) (w 0x267616982f69337 0x19c2266c4cd0c6d 0xe8418e499f8c92 0x134e26985209343)))) (q (q (q (w 0x11ce0bc817108e6 0xc724d1c6110ce1 0x24bc3d049a58732 0x26a62ee89a7883e) (w 0x25124d5c1a30425 0x14444d6c9a10c22 0x26c632b86ac935f 0x1c944d9c7ab0d89)) (q (w 0xe3c12e49b5801a 0x26cc3b049b78712 0x8524d9c41f001a 0x10e429349b9805e) (w 0x1b0436189489377 0xb4c17a46c3801a 0x26fe3d58760937b 0x14b24e0c5110969))) (q (q (w 0x173c2a949c3830a 0x271e1b3830a938b 0x9724e4c2d30639 0x152a4e5c38b0726) (w 0xd741dc49cd8356 0x1b3a4e7c17902e6 0xb9406c46cf8da2 0x274632e86368da3)) (q (w 0x274e25486130a8d 0xc2c1d5827704b9 0x27561708337061a 0x154a4ebc2e70c6d) (w 0x25724ecc4a907be 0x6ac109495d81ea 0x2776173825c93b7 0x27224efc6490cd9)))))) (q (q (q (q (q (w 0x39c25549e18742 0x18024f2c4eb13c7 0x279e324866d0b72 0x18224f4c1a305f1) (w 0xbda203c21f080e 0x173421749eb86ee 0xf64304860308da 0x27be1da86ae93db)) (q (w 0x27c614c821f0401 0xf324f9c65f04b9 0x120429649f586ee 0x19241bb867093ef) (w 0x1b1c362800c93f3 0x1b1e09881748d8b 0x1ea24fdc4991381 0x10ec33649fd8e56))) (q (q (w 0x7ec4ee833293ff 0x36c2574a01833a 0x281617083089407 0x92a503c1f104b9) (w 0xf7c2ac49b5936a 0x184417b4a098346 0x1c96392824a9417 0x151a506c6110cd9)) (q (w 0x1d8420f4a0f8c1a 0xe341c3825c8ec3 0x284e30786709423 0x4cc26c4a158952) (w 0x12ba50bc65d0a3a 0x9dc1854a1989d6 0x287609883649437 0x12b250fc5d10aa9)))) (q (q (q (w 0x18443504a2187be 0x32512c9a11447 0x12aa35ec6bf0d7a 0x289e3fb86bf89d6) (w 0x246a514c495017d 0x13ac2944a2b89d6 0x28be07f84ba945b 0x1424518c3b50d6d)) (q (w 0x27ce2db89f29467 0x28d632e851d0d6d 0x12a251bc37d0ce1 0xb9c1b24a3987be) (w 0x28f632b86ae9477 0x12e24f8c19d13e1 0xe744fe4a3f8932 0x1a7435082950bba))) (q (q (w 0x2906169832093fb 0x2742521c5110a51 0xddc33749d18946 0x291e4d182f6948b) (w 0x266a379c7ad0de5 0x14444284a498c92 0x4bc06c4a4b9082 0x293e1d786b6949b)) (q (w 0x492515c0e71455 0x1dc05c4a51821e 0x295604080be94a7 0x5c252bc13302c5) (w 0x39c17b4a59825e 0x13a43384a5b8702 0xd8c1b0863694bb 0x107c497877886c3))))) (q (q (q (q (w 0x23452943638a36 0x24be1ab83948a37 0x2aa527c65f149d 0xaf41e64a538546) (w 0x298630784b494bf 0x129252ac2cd14a9 0x19244a24a6381aa 0x13dc3384a658a22)) (q (w 0xbe430a854894cf 0x29ae27b891a94d3 0x112630484490c05 0x1a962b5860d0d49) (w 0x16d444c8a630c6d 0x5da531c5b7085a 0x28405f4a6d8152 0x29c627b84aa94df))) (q (q (w 0x972539c08f02d1 0x36c1854a758bde 0x1d1e3d8874694ef 0xcd2533c64914cd) (w 0x5a253cc05d00be 0x17643774a7b84f2 0x184c2b74a7d8bae 0x2a0629a857894ff)) (q (w 0x2a0e2ea83f10b01 0xab2542c0f9060d 0x7ec1984a878142 0x29fe53f84b89513) (w 0xd601a8037060d 0x58a545c5d50aed 0x170c3454a8d8262 0x2a4634588f2951f)))) (q (q (q (w 0x1fd24bac29b12e9 0x2a4e06d80f914e2 0x2a5630f86350611 0xc3254bc6410af9) (w 0x3254cc61f0c6a 0x19042bc46cf8d9e 0x2a760ff83349537 0x2fa54fc0a102f1)) (q (w 0xecc4c24aa1813e 0x18f40e6830c930b 0xcdc15083349547 0x196c12e8aa585c2) (w 0x14c42b64aa78c4a 0x2aae32283369553 0x5e250dca1b0619 0x2ab61d8832f0546))) (q (q (w 0x15ba557c985066d 0x2a944ea4ab18a62 0x2abe3218aae93ab 0x2ace2e283e90aa5) (w 0x29c2545c3f11515 0x192434f4ab581ce 0x1ac42f489f2956f 0xdf43f74ab98d6a)) (q (w 0x26fc3a44abb91d2 0x24da4dfc3e7083e 0x2ae255ec2e1021e 0x19042f08a4f1266) (w 0x9741d786b09267 0x189435a4abf93e6 0x9e40e846b38d66 0x11f42ae46b58072))))))) (q (q (q (q (q (q (w 0x243e01d890e8abb 0x1ad2529c05714a5 0x67410146b58336 0x10061ec84008407) (w 0x129229bc3dd0a6d 0xf5c1f743db87b6 0x8060ce820087df 0x812103c19d040d)) (q (w 0x66c0e84205833a 0x73e0cd81ce83a3 0x24820e9c19b03a5 0xcf455e44a5833a) (w 0x25d60cd89749243 0x16fa2e0c5a90b81 0x6540f345bf8b52 0x7ae0ca81ea83cf))) (q (q (w 0xb7a0f4c19503d1 0xf3c1f342df832e 0xfe61e883f887cf 0x6da1fdc3d107f5) (w 0x16ac2ef41b78326 0xf961e783e48bbf 0x17722edc5ab0bb5 0x16b429945dd8b56)) (q (w 0x6e60c981b88a67 0x265a0ddc1930375 0x18e450f499780ea 0x146e0c7851a943f) (w 0x27b2500c6451401 0x145c23449ed84a6 0x29f62d58a7c88d3 0x32349c6570d25)))) (q (q (q (w 0x1b0400646cb8d96 0x36364800c8d83 0x92a364c7210495 0x1c9c12547218e46) (w 0x1c8e39782de8497 0xb7a393c73105bd 0x1d7420f42df8e66 0x1cc63af841e8e5f)) (q (w 0x107a399c763083d 0x1d9c20f475d8eca 0x1d7e3c48532883f 0x14ca3b1c78d0a65) (w 0x1e2c29947658f0e 0x14ce3c285328ecf 0x19523c2c7b30ca9 0x1ebc32a47878f6e))) (q (q (w 0x19563da86548f13 0x1c5239dc7ad0e75 0x1eb43a847158f5a 0x1e2e3d6879e8ea3) (w 0x1cba364c7ad0d91 0x1eb4299472f8f5a 0x1c2e3d8870a8a67 0x1e5a39ac7b10e69)) (q (w 0x1ec4360478d8f62 0x1c863d887208d83 0x1d92398c7b10e61 0x1ec43c447658f62) (w 0x1b5e3d586d68f13 0x1c32370c7ab0dc1 0x1eac38c470d8f56 0x1d263d587488e33))))) (q (q (q (q (w 0x1c8a3aac7ab0ea9 0x1eac3af47238f56 0x1c3e3d2870e8ebf 0x1d5a3a5c7a50e95) (w 0x1e9400647578f4a 0x92e3d2824a801b 0x1b62399c7a50e65 0x1e0437246d98f02)) (q (w 0x1be63c086f88dcb 0x1d32382c7810e09 0x1e043ac474d8f02 0x1dae3c0876a8eb3) (w 0x1dfa3bac7810ee9 0x1e04365477f8f02 0x1d763c0875c8d97 0x1c4a3a0c7430e81))) (q (q (w 0x1d0c37d47138e86 0x1c7e3a1871e8df7 0x1b9a36dc7430db5 0x1d0c38346e78e86) (w 0x1d0e44c80208e0f 0x82213c4270041 0x202401043d787ae 0xf661ec80208f03)) (q (w 0x821eec3dd0041 0x10ac01044218842 0x1e5e41e80208857 0x823cfc8910041) (w 0x228401047a5910a 0x1eb645280208f57 0x823d7c8890041 0x224c01047b190da)))) (q (q (q (w 0x1ed644680208f67 0x823dbc8570041 0x1f9401047c58f8a 0x7e00f842e8043) (w 0x10ba3f2c80d085d 0x6c2174015802a 0x10be41487e48037 0x14da3a1c8290e85)) (q (w 0x6443c045378342 0xf760d083dc8f03 0x1d9a3b1c1990ec5 0x66429947678332) (w 0x1d960cc87648a67 0x1e5a3afc1990ebd 0x20743cf47978ffa 0x1e9640887a48f3f))) (q (q (w 0x1eb23d5c8310f55 0x20543d747ad906a 0x1ec640287b08f5f 0x1ed23d9c8210f65) (w 0x20043db47b59032 0x1ef63de87c48f6f 0xcba010c7db0041 0x190c34947c59402)) (q (w 0x1f960d58a688d27 0x202633a85b90ab5 0xbd2406c1ab0a9d 0x26d2414c1ab12ca) (w 0x6a441ec2d705aa 0x74242bc2fd05ee 0x7461868a1b006e 0x5400d801f1139)))))) (q (q (q (q (q (w 0x42c44e486d91de 0x19142be48858222 0x257a446c1f51113 0xdd41e64891930a) (w 0x99421d86ee9127 0x22662a4854b0b52 0x166c450c5e10c05 0x257e0e1830c914b)) (q (w 0x1f7a4b2c63b05c2 0x53a500c37706fa 0xeb44ba40898112 0x244411b82350662) (w 0x7d432185e10b36 0x29a60fa8578875b 0x136c2944abd8bc2 0x2b0e32889449583))) (q (q (w 0x26ce24e849b1365 0x184c18381a30a95 0x2b1625784a901b6 0x25a24cac99505ed) (w 0x9d6347868d04ea 0x25a60ed81e11369 0x84a563c6570d61 0x2632564c1a303aa)) (q (w 0x3d43d2498d8a1a 0x32e06581289597 0x2872566c1df1551 0x64c1094acf85c6) (w 0xb6c18f4ad1832a 0x2b5626e84a895a7 0x137456bc50d0a51 0x2b6e26d898895b3)))) (q (q (q (w 0x1cda56ec53b0c31 0x5e239bc3850496 0x138456b4adf813e 0x2b86227809a95af) (w 0x2b8e29881df0add 0xc72572c4510d19 0x7741904ae78c22 0x5400d87ac95d3)) (q (w 0x5b405e4aeb91ee 0x23403c80c095db 0x2a860378aa080f3 0x1a44577c4db0955) (w 0x2de04780b695e3 0x64c0cc85491035 0x16bc33788f095e7 0x16bc3364af58b52))) (q (q (w 0x2be616c861895ef 0xdc457dc64d0ce1 0x1e4550889c95fb 0x2c0624a807895ff) (w 0x2c0e144828b0d3d 0x2c161e983cf0951 0x2c1e2d785ab0d3d 0x16a439787950b81)) (q (w 0x2c0a585c2651613 0x2b9e144828715ce 0x1da2586c02d0a9d 0x17023b4c4870e5e) (w 0x1b3c3a74b0f84ca 0x2c461e7802d07ca 0x26c2543c3b1150d 0x2c562f08b138d72))))) (q (q (q (q (w 0x152258bc3b5158d 0x18542b74b198b5a 0xa2414383229637 0x2bde2d48af6963b) (w 0x19d258fc5310c31 0xf844e94b2184c6 0xdb457d4b238b76 0x2c9e2cc8604964b)) (q (w 0x16ec2198a0f0cd9 0x2cae025856e9653 0x2cb614582871551 0x26ca597c5310a91) (w 0x2c1425584af07c2 0x117c232856a9663 0x2cae0248b2a9667 0x2c3259ac5310a8d))) (q (q (w 0x10fc2a74b0d835a 0x18c43464b378872 0x1cac3ce4b39861e 0x1a7259dc5a9161e) (w 0x1a8259ec5af0b56 0x151a59fc39d0ca2 0x18ec59c4b41887e 0x166424a86049673)) (q (w 0x2d162988b2a9687 0x1a725a3c4950821 0x2d26289852b08ba 0xf1a58cc5a91631) (w 0x14f430c4b4b873a 0x283c337453d8cca 0x2d3601f83d6941f 0x1e7a5a7c02b0429)))) (q (q (q (w 0x2d4600a801f0036 0x2c825a9c43b083d 0x178435b4b2184ca 0x2d5e2cc841096ab) (w 0x2d6632b86b90d19 0xe643504b5b8c76 0x2d360cd8b4c96bb 0x2d7e219843713a5)) (q (w 0x1a825b0c5450ce9 0x16b42a34b638a26 0x194434f4b658b52 0x2da62e5894096cf) (w 0x1025b5c63b071e 0x123405e4b6d8896 0x75419c4b6f8146 0x10cc21b890896e3))) (q (q (w 0x2dd63d485dc96e7 0xa0e04785cb0505 0x125403c8aa10f3d 0x2dde1bd89b49543) (w 0x15e2550c18b1541 0x2d2a5bcc5990bc2 0xadc3944b4b86da 0xe8c1e54b7b8562)) (q (w 0x17940fd857896fb 0x2e061c88b5a96ff 0x1eba5c1c6b916d5 0x230400f80150036) (w 0x2bfe0c58afe970b 0x19c25c3c3a9078d 0x16ec33a4b898c96 0x2e3639f83a89717)))))))) (q (q (q (q (q (q (q (w 0xf1a5c7c39f0795 0x1ada5c8c36d0736 0x26143584b938c5a 0x2dae32b86b916d6) (w 0x8525cac36b078d 0x2cfc3774b9783aa 0x2e6e0a084c89733 0x21b25cec49b0951)) (q (w 0x1a425cfc4ff09fa 0x14c42a54ba18cb6 0x2e963d385dc9747 0x161c56684610add) (w 0x9725d3c1df0a62 0x196c2be8577054a 0x1a3c34685cb0c5a 0x1224247886c9753))) (q (q (w 0x2eb632d868a9757 0x1a2a5d7c5e50afd 0x2ec612e89b70b96 0x1d7251bc4f1146d) (w 0x2b525d9c5130a1a 0x7c5754ad58936 0x17543514aeb91ee 0x2ede2748528976b)) (q (w 0x14b2571c58715c5 0x2ee62738485890a 0xcd25ddc4f10a51 0x66c1844b97972e) (w 0x13a443f4bbd833e 0x2b141b38a14977f 0x2f0e1be83c69783 0x24525e2c64b0cd9)))) (q (q (q (w 0x16d429b49158742 0x2f1e0ef82128a6f 0x13fc0b44bc98346 0x2f36324869c9797) (w 0x2f25e7c09102d1 0x1aba5e8c2c50142 0x2a225e9c5e9076e 0xdec1e64a898762)) (q (w 0x2f5e59683ca97ab 0x9725eccb051105 0x181452782c90586 0x2f760d1823297b7) (w 0x2f6a599cb330a55 0x1341fc4bdb8bc2 0xf9c3a6879a97bf 0x9b40168be18b7e))) (q (q (w 0x15045ce4be38956 0x16ec1f0890897cb 0xe7c0f1831c9213 0x2fa60f2832097cf) (w 0x2fae22e84590ad5 0x166c5ed4b339666 0x166c2f0860497b7 0x2fbe0f6833097db)) (q (w 0x6da5f8c5b90ce9 0x16642bb4bf384d6 0x166c55e4bf58bc2 0x1adc2ea856c957b) (w 0x2fde33886470c1a 0x108e28384230a09 0x1b24282c7950b7d 0x2fe60c18a2c8a0f))))) (q (q (q (q (w 0xc2a04dc09b0181 0xa9c0554bfb81f2 0x28f25fec17502e6 0x170c3444bff8c86) (w 0x300e3228a9c9803 0x1042602ca990ab1 0x1d141f34c078902 0x157435b4c098d7a)) (q (w 0x303604780c09817 0x302a607c46107f5 0x72c2aa4c0b8c62 0xedc3584c118b8e) (w 0x305629a85549827 0x14a2234c46908d5 0xf32235c4df0a16 0x12aa60bc37b1642))) (q (q (w 0xc72262c4bf098a 0xc8260cc195032e 0xdf45334c1b83be 0x307e2748b04983b) (w 0xf444e08c131145 0x307c4414c1387a6 0x308e0c185289843 0x1aca612c51117f1)) (q (w 0xaac0bc4c278bd2 0x92c3c24c298d66 0x2d563208b549857 0x17b4616c3fd0aed) (w 0x2a40bc4c2f8c82 0xd040e283069863 0x19042f086ac9867 0xf4c1e889c0986b)))) (q (q (q (w 0x30e61a58af8986f 0x12e261dc2d30c31 0x220a61ec3d307a2 0x19045ed4c3f9316) (w 0x310610d857897b7 0x39c621c37505ed 0x2c12623c2d3188b 0x2f62624c88309b6)) (q (w 0x147c3594bd989d6 0x168c2ac4c4b8bce 0x313e3238618989b 0xf12628c65717a5) (w 0x2040924c538742 0x30dc4454c55831a 0x31661d083c698af 0xf2a62dc2cd0181))) (q (q (w 0xe8434f4c5d857a 0x31862e1855498bf 0xb4c631c3a1063d 0x26be0ef89ae98cb) (w 0x227a633c3a10d45 0x228c4418c1f0d72 0x135c09d4c69986e 0x31a444344d78cb6)) (q (w 0x31ae1cc8c2698d3 0x148c3f183c71396 0x2c1425a84eb0a12 0x202c1e88c371146) (w 0x31b61b383d3112e 0x304c0b4828104b9 0x14243f181890262 0x2c1425a861b09d6)))))) (q (q (q (q (q (w 0x228c06d86570d1a 0x31b43478c371316 0xf4c44b880b07a2 0x227a609cc49079e) (w 0x220c4438c13183e 0x18e46004c1398d2 0x304e609888a9803 0xf3261bc1c50619)) (q (w 0x170c5d64c6982fe 0x31b629a8558975b 0x19d2547c639151d 0xddc17a4c6f86ee) (w 0x124c04880c098e3 0x195c1c88a8e98e7 0x31de244860898eb 0x11c630584710c05))) (q (q (w 0x155a628c6b918a1 0x17ac3014c798346 0x308e2848c2298f7 0x222a63ec183078d) (w 0x12a2610c89f1842 0xffc2bb4c7f89d2 0x58c06d8c3e9903 0x6240ba83b71396)) (q (w 0x304c1e788971016 0x27044518c211892 0x12d42848c3d01fe 0x304e1e9888b07a2) (w 0x1f8c4458bd91105 0xcd23f1c8871826 0xed419c4bd985d2 0x30860c283cc9827)))) (q (q (q (w 0x195c2e186b90d11 0xa442ef4c3f8c72 0x320e3218a309893 0xcc2642c1d50add) (w 0x7d419a4c87876a 0x322e31a83349913 0xc32646c4db0d21 0x492647c2e10c7a)) (q (w 0x3cc1864c918816 0xf12649c63d038a 0x1c640f54c9586a2 0x32661a883c6992f) (w 0xc2a609c6431825 0x7146474c9b8676 0x245c1904c9d8676 0x5400f87a4993f))) (q (q (w 0x2b3a650c8b10036 0x27cc5088acf875e 0x328e16582c504ba 0x329607980fb0f49) (w 0x329e07880f70f49 0xc841cd80c51369 0xc22654c31d17ce 0x27ea655c1c505c6)) (q (w 0xb0c3014cad87e6 0x32be34789cb0bca 0x32c60f882c3046d 0x15da659c6450661) (w 0x12fc20f4cb58c82 0x19144eb4cb7887e 0x1784320857e93af 0xe941d386ee9973))))) (q (q (q (q (w 0xfe01f81ce9977 0x32f611c82990469 0x79a65fc9b7060a 0x33062b5856f0522) (w 0x2e8612e89cb1741 0x330e07080e90d9d 0x2ffa662c4e91429 0xd5412e4bff930a)) (q (w 0x1a34344827f198f 0xac3678cb69993 0xbd433882f70cde 0xe4019822e9997) (w 0x20f641e82f68067 0x492666c37f0ce1 0x11643b44ccf8106 0x12d4293864b086e))) (q (q (w 0x126427486710cea 0xb5c01786c299a3 0x129c17b82fd05a6 0x14f413585068d87) (w 0x141e338866f087e 0x1c340818ae90371 0x334e39487250d96 0x330c66ac4c70f0d)) (q (w 0x159c30c82f7120a 0x9ac33a4cd78932 0x107c39484f319b3 0x3a40708cc30d96) (w 0x117c66b82f705ea 0x28fc2b38619098e 0x30aa66bc9050932 0x131c66b837306ee)))) (q (q (q (w 0x28fc24c85670c32 0x336417a4c2b920a 0x13425c4cd786fe 0xfea66cc1030642) (w 0x65c6384cdb88b2 0x1d7432a4cdd8326 0x3386288890499bf 0x1eea671c7311291)) (q (w 0x327440d4ce58106 0x339e2c485850ff6 0x204a674c271045d 0x66432486190932) (w 0x1b4a675c80f032e 0x118403485df0f16 0x8542b6856f057a 0x6542cc881f15a2))) (q (q (w 0x6640c98009000a 0x1e2e67585830482 0x1e2e3c585a50ff5 0x1a42e0878d0da9) (w 0x206c579854b0876 0x2b4410a82bd0b3e 0x64c0048005032a 0x1e2c11ec23d0332)) (q (w 0x1e2e2c185a50ff6 0x33ae19d80fb12c9 0x1e02544c6451511 0x25d2676c1110216) (w 0xcbc11b82350756 0x3ec3c081f300e2 0xcec3c5882501e6 0x12044be881699df))))))) (q (q (q (q (q (q (w 0x21c092841102fa 0x152c2b783df07e2 0x1e2c0cc8193032a 0x204c32188330676) (w 0x206c322881f19ce 0x25f64158cef193a 0x25f467680fb12bd 0x257e19d82e10c36)) (q (w 0xc1c11c8271198d 0x20940c881c300f6 0x33be043823892fb 0x28441aa839704e2) (w 0x64418683070c76 0xcdc552878b104a 0xcec4af82e1021e 0x275431080d899e3))) (q (q (w 0x33c40de825d06ba 0x20940c8897d0f02 0x7cc19b8aa50f16 0x257c170810f066a) (w 0x3ec3c0435d8676 0x7cc1ae897d81e6 0xb844af810f066a 0xec4197435d8676)) (q (w 0x2a1c3dd495f83da 0x15b415782bd0baa 0x1fec0cc819515a2 0x191440f8ce706ba) (w 0x154435a4a879056 0x125405d86050822 0xaf403183f10f76 0x65456882150ade)))) (q (q (q (w 0x1e2c3fd81990326 0xa644158ce706ba 0x186c18682a50546 0x2a1c322881f05c2) (w 0x2ec0878aa48177 0x1adc28484b68177 0x2a060fd8a808aa3 0x182543c2e11511)) (q (w 0x8542b7806307e2 0x33b43c0832f054e 0x64c0ca80f301f6 0x207c2c480bb0332) (w 0xd743fd882b150e 0x1e040fc897c8f03 0x203a05dc33d0176 0x19240fcc6190932))) (q (q (w 0x6640cb85e11066 0x65c32381f88f03 0x28c441941f98332 0x186425a86490a12) (w 0xfc40fc8637092e 0x6640cb87810aee 0x162440f85350c8a 0x162c40d863d1026)) (q (w 0x20ac3c5835d0ff6 0x323425441f985c2 0x196c3c0c499092f 0x72c1ef825d101e) (w 0x26dc2e185550aa6 0x64440981f9105e 0x1e2c31e80bb104a 0x207c2c5881b0a6a))))) (q (q (q (q (w 0x20ac1ae87fb0b12 0x126c21987688177 0x60c25584af0a5a 0x118415e881709d6) (w 0x1f6440f856f0ada 0x25f407c81ff101e 0x208c403819901b6 0x1fec05d819515a2)) (q (w 0xcf4170833506ba 0xc2c31d882e83f3 0x1f641e3836706fa 0x1eea4bec17d031e) (w 0x7e4092897d057a 0x2b4417083370732 0x64c0ca821500c6 0xcf41ae87fb0176))) (q (q (w 0x1aec2e1881a83f3 0x182430285b9165e 0x175415e87bb092a 0x190c322881f0ada) (w 0xabc3c5819903f2 0x2ec0c9819515a2 0x2ee087835d0ff6 0x26820fcc93b096d)) (q (w 0x200c1aec197032a 0x21c65f478b8176 0x170c2aa8a99152a 0x71431d88250322) (w 0x72c50f41919036 0x17843208a3c904b 0x25f636d80689277 0x2b442ef82bd0f52)))) (q (q (q (w 0x15b42b783f3042a 0x24ec40f8a318b12 0x26841cc88331026 0x6541a087fb1832) (w 0x64c0048005032e 0x200c41582410332 0x6545184a878176 0x6640c98009000a)) (q (w 0x6143dd40058482 0x90624084950a56 0x18042dc85c315e5 0x175425985a50482) (w 0x6640ca856d0ade 0x160c2c281909463 0x204c00287fb1462 0x20ac1908a87102e))) (q (q (w 0x65c0ca80bb1006 0x24ec1cc8c188323 0x200c4198191103e 0x20ca0c8c78b0176) (w 0x6460c886b90f16 0x1e2e32485110d39 0x203c543c4e91235 0x313c35b4ad181b6)) (q (w 0x6640cb85090962 0x2bce2df866e8963 0x20bc29484e9101d 0x15cc40f4c4f8322) (w 0x12cc25885d50bc2 0x6541908199189e 0xe641ae8833032e 0x15ce05d88031832)))))) (q (q (q (q (q (w 0x334440f85e10961 0xd0440787fb000a 0x1eec07c8083024a 0x60c0c283bd0fb2) (w 0x208c403857302fa 0xc8407f835d1066 0x20bc60c8399032e 0x200c41581950322)) (q (w 0xd0462a44b18176 0x1904002881e8ae7 0x20ac1ae88330962 0x28b2403c0bb1006) (w 0x15bc40787d90966 0x206c09285850312 0x1eec0e28185010e 0x3fc0cc8573061a))) (q (q (w 0x186c0ca81970642 0x12c4320881f0c56 0x1fec1a0835d1066 0x2ec401882b100e) (w 0x205c0c8882f15a2 0x7c45d740bb9026 0x44403881248323 0x2ec66e87fe86bb)) (q (w 0x1eee2f38c768963 0x12aa403c2e70661 0x136c51c482389d2 0x26261b389889473) (w 0x492568c08714a1 0xc8407f8baf810e 0x65c0ca8ad11006 0x18c1dd821095a3)))) (q (q (q (w 0x306419080ff024a 0x313e0c98197032a 0x170c29a840b0aa5 0x162440d881f0c72) (w 0x18c10a85830b16 0x200c5288193032a 0x2b443fd82f5189e 0x12c44178193032e)) (q (w 0x102e41580bb0ffe 0x14528c75307f5 0x144422f850b0f12 0x91c00484b9120a) (w 0x1e1a002c4990962 0x24288850b12e6 0x1a42004c2470016 0x113c1f786390b86))) (q (q (w 0x12a426d81690076 0x160c11e400b87be 0x12d412083f10822 0x126425880050012) (w 0x3392002c82b102e 0x140318211057a 0x20bc0ca83130016 0x66430c86470962)) (q (w 0x1f640c982f506ce 0x2ec3ff881713ca 0x1fec1a181970932 0x28c2002c0bb0816) (w 0x2a3c40f881b0b0a 0xe6441986b91276 0x200c60c832113c2 0xbd41b38005067e))))) (q (q (q (q (w 0x20bc0c981950816 0x65c30c86470962 0x1ffc41588170332 0xbe2002c4990176) (w 0x2ec3ff8193032e 0x1f640c4800501b6 0x1ffc24c881713ca 0x2702002c80f0176)) (q (w 0x265a484590c1e 0x287205dc6451501 0x1204295419385ce 0x65e1b38ada832b) (w 0x1d9a002c0051025 0xf543af419987aa 0x9061ea8762847b 0x1d92123c3d50a65))) (q (q (w 0x1ae449d43d587aa 0x12c619d89648817 0x2aa2299c5851561 0x16145a2475f8b0a) (w 0x1d963208abc8ec7 0x31d23b3c6391759 0x166c65847d98d72 0x1ffe2d48cb68ff7)) (q (w 0x324a401c63d1955 0x166c0c8480f8682 0xd7619f835c8323 0x2422409c585165d) (w 0x190c5b5481789e6 0x22607280889037 0x2b3240fc63b1761 0x161c5d1482b8b0e)))) (q (q (q (w 0x20ce2cd8cae905f 0x15ee2bd86270afd 0x2c8a2bfc2e5101d 0x10d45af480f89e6) (w 0x24ee21a8b289213 0x235a4b2c4f316e5 0x1f3a518c5890b16 0x2552540c7cd0b0a)) (q (w 0x113c0b24ab18356 0x139c20f41658896 0x14c44e6444f89ba 0x26d255ec585139b) (w 0xa241a380c51656 0xc8410982f905ea 0x140ef82d31392 0x84c13182f4936b))) (q (q (w 0x26d60ef82d3136a 0xb4c4da802505f1 0x6d417c49b58fc6 0x2b460028c08959b) (w 0x259a56dcaef0d11 0x2c5a591c65909fa 0xd2418e4b178c86 0x236c5a84b29868e)) (q (w 0x172c1c7868e968b 0x21fc49088fc96a3 0xd045fd4b5f90d2 0x1c40f9823496d7) (w 0x2eb62c5885096e7 0x2ec639887790a31 0x5e40bd81890275 0x107c27184a89813))))))))) (q (q (q (q (q (q (q (q (w 0x143678ad11833 0x40416d8320989f 0x13cc4ff84a898eb 0x19c40168b7693ff) (w 0x2dde00284ab0952 0x1435e86df01d5 0x32361a08bae98ef 0x6ea649c2610375)) (q (w 0x17bc35b4cab8e12 0x32c608587b4995f 0x32de08681090f69 0x31da53ac5b314e9) (w 0x326a65fc1010206 0xdec3384c9b85c2 0x29b61db8a6c99bb 0x58c153827d198d))) (q (q (w 0x9f60ba829302c2 0xc7c18e8049020d 0x193c28a869c998f 0x339e489869e99cb) (w 0x1bba676c75b07f5 0x33c600285150a2e 0x33ce29584350a51 0x27f24e9c58513a5)) (q (w 0x1453e49fd800a 0x215e002885694fb 0x22624b4c00512d1 0x1435e4899800a) (w 0x36002800c8d7b 0x26ca360c0050d81 0x1436749b3800a 0x1b1600286c48d9f)))) (q (q (q (w 0x1ca2365c0050d95 0x143954729800a 0x1c9600287248e57 0x1c82364c0050d91) (w 0x141254721800a 0x2cc60028b308497 0x1bba5ccc0051731 0x145bd46ef800a)) (q (w 0x1cde002873696f7 0x2cea588c0051621 0x146154b3b800a 0x32a60028ca89857) (w 0x1b0a65dc0051975 0x1441e46c3800a 0x332e0028cca907b 0x330a283c0050a0d))) (q (q (w 0x146694cc3800a 0x1c40f98236800b 0x3c407b889c99a7 0x1b2c38e81e899eb) (w 0x21d42c2887699ef 0x33ee19f887e99f3 0x1ca267ec7330ee5 0xaec3774cff8d96)) (q (w 0x33cc681c7691a03 0x10ec2e04d058a56 0x14c44e685491a0f 0x9bc3024d098356) (w 0x1af43694d0b84f6 0x6e436587109a1b 0x344628b86a29a1f 0x186459884c319bd))))) (q (q (q (q (w 0x344e28886a299bf 0x1ed268ac6190f0a 0x233c00f80150036 0x172424786009a2f) (w 0x346e367841e9a33 0xe6c5bd4d1d88b2 0x2eea68fc3c7079a 0x170c3054bbb8306)) (q (w 0x348e0d582f89a43 0x193432585bb0ddd 0x5a2692c6710cea 0x281a140c28104fe) (w 0xcf45524a07833a 0xbdc0158d0e954b 0xa444e44d0f85ea 0x138c65d86ef156e))) (q (q (w 0x349e1bf836f09e6 0x2e324a4c6c11291 0xcec5024b8d8496 0x34ae0628c769a53) (w 0x34b6287850b0ec1 0x2772697c28b0bb9 0x2776197889103da 0x34c627b80e7148d)) (q (w 0x34ce07d833d1545 0x322269ac9850d6d 0x7d42c04c898c8a 0x13a434788f29a6f) (w 0x29a269cc5b109b6 0x164c2bc4a698c8a 0x16cc1138c409a77 0x16cc64042278b6a)))) (q (q (q (w 0x1d541fd4c418b6a 0x29ac3f94c818ec2 0x1a2a69ec0db01f2 0x34fe2d885b70c76) (w 0x346a6a0c1df1391 0xcc443d4d438206 0x35160ef82168663 0x33b2603c3f1180d)) (q (w 0xfc45174ced8d9e 0xfc2a94a2f8672 0x16c4129803f8aaa 0x3844584d478b6a) (w 0x352e25086189a93 0x12da6a6c0f70249 0x15c6044d4f8202 0x4ea6a8c01700b6))) (q (q (w 0x23ca6a9c0f901e6 0x22c26aac4db0d22 0x1644e74d578932 0x27ec458405980ba) (w 0x356647b83f11182 0x16dc5194d5b919e 0x355c25a4a338b66 0x28cc6afc8c11abb)) (q (w 0x15e462082011ab6 0xfc412b85b50b66 0x356c3208d589ab7 0x62c09d4d59919e) (w 0x15c09dc17902f6 0x804290801700b6 0x15ec65a86450772 0x10a412d85b30aee)))))) (q (q (q (q (q (w 0x94c16785b5085a 0x23ca0bdcd5904ae 0x252425c4d598722 0x5ee2cc817a9ab7) (w 0x1ada6b0c5111181 0x358447b864112d6 0x25ae2d982af0b6e 0x219407f80f90ae5)) (q (w 0x75443d89c90646 0x1adc2bc8399076a 0x16d42d985b70c82 0x358c6b088f69ac7) (w 0x6140c187d10fe6 0x233c2cc817b12d6 0x236c4a1855492d7 0x16d42d8825b04ae))) (q (q (w 0x16d42d98a689287 0x15ec1f88d5e94d3 0x357e2d9859912d6 0x357c6b0c1d51449) (w 0x21ec4b588f70742 0x25ae2cc817b14d2 0x219418380f90fe5 0xf2c4e483670306)) (q (w 0xe640ea821f078a 0x190435b82270af2 0x1664534887b12d6 0x16d42d985b7119e) (w 0x1ada113c17b055e 0xe641d088f70c82 0x5ea4b5c5b30b6e 0x191469b4a698b36)))) (q (q (q (w 0x15ea69bc5b50b66 0x23da534c5b314d2 0x7541118cb5135a 0x16cc69b887b14d2) (w 0x89c284817b0b6a 0xfc42848d5c82f7 0x5ee0bd82271182 0x89e0c282cd0fa1)) (q (w 0xe841e589ad919e 0x240c6aa4a69855e 0x233c4d685110a52 0x186c2d885b706ce) (w 0x26b615783c51182 0xcfc69bc10f065d 0x21ec4d683991aab 0x126457849ad94d2))) (q (q (w 0x36c1be88b111e6 0xd045b5830b0fe6 0x29a61b385b10b6e 0x152c1ef85ff0821) (w 0x21c35982350346 0x12e425b83f10a12 0x239429885850b66 0xe641a08d5702f6)) (q (w 0x26b447b88c11286 0x13ac4674af18c36 0x36c07c84ab0fe6 0x2bc407f8087024a) (w 0x5f41a088b10932 0x18ac1578a69079a 0xf12578c61b1182 0x18ac1578af114d2))))) (q (q (q (q (w 0x3492578c61b1182 0x131c3c285190a46 0x12e425b861907e6 0xc840f286c50942) (w 0x92c3928531112e 0x2dae2d387210ef2 0x2dac081831b1951 0xbdc1cd81b1036a)) (q (w 0x169c1e283cd05ea 0xb4c5f382af112e 0x1b125b5c17b11ca 0x246c254802d01c2) (w 0x1a4424c84db19b2 0xda439288f31162 0x2dac1b3837306ee 0x225c2d885a70b6e))) (q (q (w 0x5ec47282d317ce 0x23cc3c088b09abb 0xf7c17a836706ee 0x236c2aa85530346) (w 0x2bc443282d31aba 0x23dc32188c110f6 0x16c42db861b135a 0x28e434847818b6a)) (q (w 0x22c431c84990aa6 0x16dc1b3837711e6 0xcc24d6c5b50b62 0x89417a82d105a6) (w 0x331446743318346 0x18e41ef88b111e6 0xe6419885550aae 0x16d42d889ad078a)))) (q (q (q (w 0xcc64608781055e 0x270a51cc8971611 0xb3430087d10902 0x21ea578c5b10b66) (w 0xe641d08d5d9aaa 0x1b140748acc9abf 0x4041698be70e4a 0x35542a8887b0ec6)) (q (w 0x225c2d385b30b6e 0x154624c817b11ca 0x233c15782270795 0xda42a888b09acb) (w 0xe646af88f706e6 0xcc446d88c11aca 0x2dac6ae45518f02 0x35941cc8d5f0aa2))) (q (q (w 0xcc619888db1182 0x154608481c30e85 0x2042b98235021a 0x6143f987d101f2) (w 0xabc1a083cd0306 0x2dae1988865119e 0x250e46d863d1285 0x240408981150e85)) (q (w 0x33c26aec33b066a 0xe844a28ab70bb2 0x169c3248d5d10f6 0x357e0bd88e5112e) (w 0x14cc6b2c4b30645 0x13a427185189acf 0xc6425c8b7707e6 0x225c2d3861905b6))))))) (q (q (q (q (q (q (w 0x5ec47281e503c6 0x15241f181b696ef 0x2ddc333866913a6 0x1c94390870d0ef2) (w 0x14c42d38d6703c6 0xdec0bd88e50b0a 0x34f45d741b786da 0x6dc25b80ff0682)) (q (w 0x82415783cb02fa 0x2edc46741b790ca 0xe641de86b70a12 0x23dc2d985b7036e) (w 0x1fcc6af8d5d10f6 0xdec1be836d101e 0x18ec6ab88f31162 0x23942c288650c46))) (q (q (w 0xcd20dbc36702f6 0x199e19d82e114c6 0x21940d183410469 0x142429588ce93a7) (w 0xe841de88f70d6e 0x298e2d985b70732 0xd0409282ff0469 0xf2c18f817d01fe)) (q (w 0x21ec53482d1055e 0x250c5b581b70cce 0x1e0419888651182 0xfc424f84b485ff) (w 0x1adc208875d0a12 0x1ca447b848117d6 0xe641cd83a114c6 0xf7c21d826d05fe)))) (q (q (q (w 0x16dc4e9854b0a92 0x14c444b85a70b66 0x21ec53482d117ce 0x16145b581b70cce) (w 0x21940bd88e51286 0xbfe46087810662 0x8ac01a80750e85 0xd9c53482e505fe)) (q (w 0x23044a18b6b036e 0xd619888650f02 0x1d6133826d0a91 0x1caa01ac03511dd) (w 0xcd20dbc36906e6 0x2c6c4d0422b821e 0x1b3c3ad42ff83be 0x199e04184108663))) (q (q (w 0xdb43c0c37b0ddd 0x2c1c8886493a7 0x36c227818b1986 0x262c25483f70fe6) (w 0x12644fd8cad184a 0x169c2db83df1162 0x125430086bb112e 0x16c412b8253059e)) (q (w 0x5ec47286950b66 0x199a534c8cf006a 0x95c12982cf092a 0x199e4608a69006a) (w 0x27c48583990275 0x100402e89c1002e 0x1484288866707e2 0x10b4214825b1182))))) (q (q (q (q (w 0x1a5412b8253059e 0x5e467817b006a 0x253a09dc1ab11b5 0x6a410c46678d82) (w 0x21946a3813a929f 0xcbc19c833d0c46 0x3434034413b9096 0x2c6e191810314d3)) (q (w 0x29fe1fb810314fd 0x225c4608c7514d2 0x9c0bd88e5015a 0x4ee087813a96d7) (w 0x2dac43d8643076a 0x16241578213042e 0x23dc0bd88e51096 0x94c01a82cf002e))) (q (q (w 0x31c44324b7784ae 0xcbc19c833d05a2 0x190c1da810f0276 0x23cc5bb81df10f6) (w 0x16cc24a86010d72 0x212c0bd88e50b62 0xd4167801711ee 0x5e477825704a6)) (q (w 0x77c6a28b6b0425 0xabc321803590f6 0x239412b8253059e 0xd209dc20902f6) (w 0xb3c09d86af076a 0x16cc2db82530412 0x5ec47282af04ae 0x5a01ac0170b06)))) (q (q (q (w 0xd4425813b8b4a 0x3c40848c54806b 0x5c4355829296d7 0x43405c812502a2) (w 0x17f401a4151813e 0x1c343924035802e 0x192c271866c8527 0x186c31583088d57)) (q (w 0xd9c1bb8a9096ef 0x246a548c5b10b6e 0x3e43f988b10292 0xf141b3830b01b6) (w 0x186c46082af0796 0x43c19783350732 0x32b43974d0d867a 0x233c3ca83e1131a))) (q (q (w 0x212c46d8d09139a 0x23cc458822d0c72 0xddc1b98a91066a 0x169c1cc83c5021e) (w 0x219446082af112e 0x5ec47285831a1a 0x5c2fe803511ee 0x25224e6c10f0672)) (q (w 0x55c3444d0981c2 0x5d43f988f30d16 0x1484288818319a2 0xb3c05688b1119e) (w 0xe640be832f045a 0x186c54883c5079a 0x94c2fe810f139a 0x10b421482570b6e)))))) (q (q (q (q (q (w 0xabc44b85b10b4e 0x5c68688651182 0x28920abc03511ee 0x77c1d082ff1aca) (w 0x27362cf88da845b 0x21ec09d822d1095 0x239400b858302ae 0x230401a88f702f6)) (q (w 0xbd40d589cc8277 0x21ec17088651522 0x160c42585fd045a 0x23dc0bd88e5002e) (w 0x188c16888c1006a 0x5e00b85a50276 0xd602982210409 0x16c4111821b0aa9))) (q (q (w 0x1ea209dc0170b6a 0x86c2ab41578e56 0x136c0b442218446 0x15bc1fa89be9523) (w 0x10ec306864b15a2 0x19c433a802d01c2 0x169c1bb8a47198a 0x239400b81d5112e)) (q (w 0x22c4274853902f6 0x26ac2aa43f5919e 0x16c44a1863d1096 0x5c0ea82af0b6a) (w 0x4ec6a349ab8a72 0x21941fa88f30c72 0x33121fac59f1356 0x18e41ef88f306ee)))) (q (q (q (w 0x250c09d822110ca 0x167c1fa85891096 0x239400b85b10a72 0x4ee46788b102f6) (w 0xbcc110c98b1181 0x161429888b10a96 0x5ec472813b11b6 0x17fc69c8af087eb)) (q (w 0xf7c20888cf1162 0xd41b383f51287 0x236c29983f104ae 0x5c0ea817b11ca) (w 0x89c1e643f58276 0x88c46782af07ea 0x75415789db1096 0x4ec46d8585002e))) (q (q (w 0x1d0a113c17b11ca 0x3e40208c8d00b6 0x1f443f980b516d6 0x87c0be81850306) (w 0x14cc1f8821b0822 0x239409d88db119e 0x5c01a822303aa 0xfd61ef825702f6)) (q (w 0xfc412b80351285 0x239409d88db0a66 0x5c11181d502f6 0xc1c06d88b10442) (w 0x87c10d822710ca 0x33146ac4221802e 0xf340c183f50fe6 0x22c4157822106ce))))) (q (q (q (q (w 0x8861138865119e 0x60c3f9833d12a1 0x5ec00b803502fa 0x1a6c294403584ae) (w 0x1cac3d4844f0bbe 0xf341e58295068e 0x84c02d81a7006a 0x88442582050406)) (q (w 0x169c12b822710ca 0x118445882af112e 0x233c2c285331552 0x5ec472813b11b6) (w 0x5e477801703aa 0x267a01ac6490cdd 0x27dc302413b89d2 0x80e26f8a7c82f7))) (q (q (w 0x149a110c1ab05e9 0x126425442238a22 0xfd61cc8d36844f 0x151a34dc1d50ebd) (w 0xbd24a1c54b17e6 0xb6418e495185aa 0x144c2eb869c9357 0x2fce3b186ca95e3)) (q (w 0x852686c6c90f29 0xadc10c4d398ad2 0xf8c2a54d47834e 0xfdc2994d57835a) (w 0x1b043964d5983c2 0x35762d286028e5b 0x1b126afc2910e55 0x19b26b2c72503ba)))) (q (q (q (w 0x1a3a6b3c64b097e 0xcec19b4d6986ce 0x16cc2db89ee866f 0xd4a4f7c8f70c86) (w 0x190c5194d6b8252 0x4aa519c51111ee 0x1c8438b434f869e 0xe743944d6d83d2)) (q (w 0x1d8c51f4d6f8746 0x40c01386c49ae3 0x35ce63a8213042e 0x177469782910646) (w 0x169c3b087310f42 0x12644ff4d75912e 0x49403880aa9aef 0xd0421482570ae6))) (q (q (w 0x10b44e781751aa6 0x354e12b825b0772 0xce269ecd3d1161 0x118420f4d798c8a) (w 0x35f62cc85789af7 0x22c461289530fe5 0x43c19e88cf081e 0x14ac0c287d0881f)) (q (w 0x254e4678481092a 0x16cc4a9840f0c09 0x233c28880170b62 0x254c303440f91ee) (w 0x27c09787429aff 0x5d43f987d10046 0x60c0c286c1139e 0x177467987a102fa)))))))) (q (q (q (q (q (q (q (w 0x75c4e084611aea 0x289448586a3131a 0xe8407f81030202 0x21ec1dc822d122a) (w 0x225c12d8257081e 0x144421684290a42 0x35d642588cf11ee 0x1f426c0c9530c09)) (q (w 0x118467983cb1a02 0xa444e0817d031a 0x242c351898d1aa6 0x24541d080ff144a) (w 0x169c59f840f10f6 0x10b42148521112e 0x35d446788f70a22 0x148607c8c8c881f))) (q (q (w 0x86416b802d14d1 0xef41df82f505fa 0x34064678897030a 0xdcc4588ad91611) (w 0x2cea6a9c8cf112e 0x2ccc6a983cd056e 0x14c459f83a31a02 0x6ac409843b1ab2)) (q (w 0x23942cf88db157a 0x14444a986050b32 0x233c2d885b3002e 0xdcc51c4d0191de) (w 0x288c4c688ff05ea 0x204c21d8d011216 0x239446d81ab157a 0x254c30285990b3e)))) (q (q (q (w 0x23bc00b85b10b66 0x23dc33188cf0a22 0x103e425840f10ca 0x16cc20786bb1afd) (w 0x23dc28880170b62 0x16946c0440f919e 0x28e600b85b10b66 0xbd2680c8cf0a22)) (q (w 0x1c843608373035e 0xa442b481e90e2e 0x40c48586a31382 0x24544f083a10202) (w 0x2cfc44b85a705a6 0x103a0d7c8cf0a22 0x12207c8f71a02 0xac0d581a51a92))) (q (q (w 0x225c2d3899d05ea 0x77c63a4d0185a6 0x354e47280051a93 0xb5c48b802d1291) (w 0x6ac55e82f505fa 0x167c47288db1ab2 0x16cc4a986050b32 0xc4c00b88970b62)) (q (w 0xddc47788cf1466 0x27bc42586b911e6 0x103c49088650d2a 0x27be4678a331472) (w 0x23926bac07b1a99 0x18ac320830f1792 0x1fcc0c1852c9793 0x1a24240839109b6))))) (q (q (q (q (w 0x18ec35c86071a7e 0x5c2d885b30b6e 0x34fe4678865081e 0x21ec207861b1791) (w 0x254c5934bc993de 0x2c9e00b85b10b66 0x6146bfccd11161 0x360646788970b4e)) (q (w 0x233c6c08bb71161 0x9c1358cfe9b03 0x148c6a282130cea 0x233c44b85a7077e) (w 0x23940ef839f0736 0x19d26c1c50912d6 0x1d74276852d086e 0x29fc63a8d831a3e))) (q (q (w 0x142c4b588e503be 0x169c6c085090a1e 0x233c4f7887b112e 0x225c2d38d7e9b03) (w 0x233c6c083c5057a 0xc43654d7f9096 0x3314077820b041a 0x1b9418e8cd90202)) (q (w 0x1844489843b0886 0x19c433a8b7b0dde 0x142c2918b251426 0x23cc44b85a70a1e) (w 0xf1415882b71a7e 0x27bc43d83c70306 0x23cc6c08d7f119e 0x2fa018c84b1a7e)))) (q (q (q (w 0x120c0b687d10106 0x136c26f86ef02c6 0x1204284852919e6 0xef45e48a630d6e) (w 0x16dc1cc839f0776 0x5c44b85a70b66 0x34f44f7887b081e 0xdec1b68367119e)) (q (w 0x3be1be87f30312 0x31d410980271635 0x2c9c47281df1a8a 0x21ec44b81850782) (w 0x212c07788cf13de 0x23943098b32841b 0x1bbc22c8b27096a 0x14a467982b109be))) (q (q (w 0x169c10683cb0a56 0xdec1b688cf112e 0x2fa106c84b01de 0x58c041849502d6) (w 0x5c21684250a02 0x16cc5a144258312 0x1ada221c0170b62 0xf043e88bc9084a)) (q (w 0x103c2d985b7030a 0x1fcc1b388cf1a7a 0x834284884b06fa 0x2734302442591e6) (w 0x13b429684811276 0x10941e582b10dde 0x3bc106850f0a16 0x16cc018836d06f6)))))) (q (q (q (q (q (w 0x5c44b85b10b4e 0x34fc47988cf10ca 0x1ae46ae40319096 0x3be00b85b10b66) (w 0x8e4117859b040d 0x83608687430386 0x1f44040857316d6 0x95c0c181850fe6)) (q (w 0x10961a088cf002e 0x2042b981090419 0x8361a0801704ae 0x1bba242c4ed0909) (w 0xf1c14482bb0736 0x21ec44b85a7079a 0xad45c7457393de 0x15cc1b6837b0e56))) (q (q (w 0x143c2858485083e 0x109410687d11472 0xc407788f31a7a 0x103c46788970b4e) (w 0xc643289ef10f6 0xf141cd839f1a01 0x3be01889ef10f6 0x327c106c1030d89)) (q (w 0xe6c392442598ea 0x82c21289c90ae7 0x3bc0d481a50562 0xb4c44b85a705ea) (w 0x3be01889ef10f6 0x1ae4301840d0c0d 0x16cc077837711e6 0xc442580170b62)))) (q (q (q (w 0x25ac6a940ef881e 0x225c2d3839b073e 0x109610589c8881b 0x694206893b878a) (w 0xb4c17a81a90356 0x1ab430d868a881b 0xd9c1bb88f30d72 0x3bc284840d0d5b)) (q (w 0x16c42d985b71096 0xc44f7887b081e 0x29fa206ca3901df 0x34940dc49cd83ca) (w 0x1bbc39284ed0e1a 0x298e46788970b4e 0x98466b85230799 0x1acc35c88f314c6))) (q (q (w 0x16cc1cc839b073e 0x23ce467850905a6 0x40c080872d057d 0xc7c1438261030a) (w 0x23cc1e283c71392 0x225c17b82f50056 0x27bc43d82d3081e 0x143c07782090062)) (q (w 0x1ab4467840d0a16 0x103c2d885b30b6e 0xc620685090062 0x3be14682950ad9) (w 0xf144e4820b05e9 0x3437642bf85a6 0xba4526440d998e 0x14c44da8214881f))))) (q (q (q (q (w 0x61462e45b78356 0x311430b89e48d5b 0x26d60ea89c88e5b 0xc446049ef8732) (w 0x28cc4b5887a8063 0xaf41e589530a12 0x110c3e888c1030a 0x212c2c488e50c0a)) (q (w 0x160c00b85b10b66 0x110e46788ef0062 0x6142958a331181 0x181424084950fa2) (w 0x160c00b85b10b66 0x236a425c8cf0062 0x255417b8543135a 0x3e4256886505a6))) (q (q (w 0x1264018858301b6 0x74c4d682f492a7 0x358c25282330346 0x1d0c0978bfd02ea) (w 0x160c00b842904a6 0x6bc47b82d30062 0x494221820910ca 0x212c43d89530312)) (q (w 0x62400b8b0084a7 0xa1c1b48cfe894b 0xf2c1e381010576 0x30241cc8919063a) (w 0x12943e880ab030a 0x95c12980110046 0x169c216842904b6 0x12641698cd9112e)))) (q (q (q (w 0x212c43d88cf10ca 0x28e42848443010e 0x6244a98c8d0886 0x110c425887b1182) (w 0x5c04f8a2884a7 0x95e22180710312 0xc42c186411881 0xbd407488f284b7)) (q (w 0x236c4d683c705ee 0x61412d88e50b0a 0x143c28582570fa2 0x6bc47b82531472) (w 0x254c646886505a6 0x82401885830312 0x212c43d88c10886 0x5ea0d7c8cf11de))) (q (q (w 0x16c42d9818309d6 0x233c0188583002e 0x5ec0d787f282f7 0x8e402d855082f7) (w 0x160c00b8341046e 0x5e221817b0062 0xe6c1cf8c2b11c9 0x246465a8cd90642)) (q (w 0x144443d88f705a6 0x28fc1f884b71466 0x225c2da85a70b66 0x5ec07f80310b06) (w 0x5a018c8cf0932 0x110c0188865010e 0x85a00bc8b11182 0xc61fd8047009a))))))) (q (q (q (q (q (q (w 0x5ee1e683791add 0x12d40d7c04b1a55 0x94e3f18499120a 0x3ac01880c5147d) (w 0x107c3b086e70eaa 0x6b410c42578fc6 0xeac1b2425b804a 0x10a664084b88577)) (q (w 0xf12216c02f0431 0x12e20a2c3cb028a 0xcc466d444388be 0x129656884a88663) (w 0x2e722a8c3f70971 0x1d3c20f83e7097e 0x85c0228a3e8b4f 0x34420f0c1e107ee))) (q (q (w 0xf9c4df874d1ade 0xd241e245b1879e 0x12a22d9c2df069a 0x18622dac3e11682) (w 0x1d0e2d782490e4e 0x2aa429984610bbd 0x1ea458788130416 0x30623e8cb2d0f3a)) (q (w 0x18623f9c74f07ce 0x69c53e484b8986 0x2f32432caa90426 0x145c25a887b88c2) (w 0x22c61fb8d70912f 0x2306399877309f1 0x2fc23b809f0801 0x19044d844018822)))) (q (q (q (w 0x106427c44778bc2 0x236e66d84b4919f 0x2d9a472c3b50815 0x35bc28b88ef9a5e) (w 0x1c9247bc72511e7 0x1a7a3d1c7a311de 0x107c69785b50c1a 0x16d439848ef8f52)) (q (w 0x17741a987a10c2a 0x1cac0948b670ca2 0x2e22094c8ef0df6 0x4a45d848ef89c6) (w 0x116426e87608253 0x14ac25a8cf30a52 0x242429649538932 0x26b62de866e92d7))) (q (q (w 0x107c514c3e10951 0x28e63678a33889e 0x20ac63a85ab1a35 0xd3416f4a4d83be) (w 0x86414381ea869b 0x13410a4a63842a 0x2c9e3b784f89637 0x2d060dd823f05bd)) (q (w 0x2d0e34886470d39 0x21d43f087d91101 0x2bce3268af29713 0x138c39786ef0f2a) (w 0x2f26326866e971f 0x6ec10b823b03d5 0x15f25feca631926 0x1c7c5314c098c4a))))) (q (q (q (q (w 0x31061e78ad09833 0x31763978b8f164d 0x1a7a579c36d15e5 0x33b264fc6510ad2) (w 0xe84116832303ba 0x126425c845f187a 0x35146498214987b 0x1b2c676871103be)) (q (w 0x206c3ec87da99b7 0x324c10b4d01802e 0x10e45684d25842a 0x34fe0148ad09a7b) (w 0x21aa6a9c4330a59 0x190c4754d5d926e 0x29126b1c3350c8a 0xf2a6b8c5a90b5e))) (q (q (w 0x2cfc5bd817b82f6 0x2cf423086ee9aff 0x1bba6c0c3d1179a 0x1b2c16f4d8387e6) (w 0x19246bb841e9b0b 0xbf26c3c5150a2e 0x35ea6c4c3730362 0x35bc35086a30986)) (q (w 0x36026c5c6cb1af7 0x36065e68903052a 0x14c41fd87591749 0xe8c4a480cd0c32) (w 0x1f8c3508ce5128a 0x130c20c84b50096 0x2e961f189050932 0x1a41e28d471add)))) (q (q (q (w 0x2dec6bf817f0292 0x1f8c20f875d0db6 0xdec4d64d8d967e 0x1cbc6c68b26935b) (w 0x69c1094b278fc6 0x35ec5bd81eb1b1b 0x2aaa6bdcb3f0e3a 0x21cc4658d8f867a)) (q (w 0xfcc68883990742 0x10e407f8b2708c2 0x241424c84b50096 0x2c7c1fd4b2787c6) (w 0x1b3c3aa80cd163f 0x1924230841f0ec2 0x21726c8c04b179a 0x1f8c5d28d91164e))) (q (q (w 0x241425a84ab0872 0x2c9e24c84ad07c6 0x1b2c36787d10b65 0x16ce2988619019a) (w 0xa341c2c3850789 0x84c0f582430476 0x14fc5318069057a 0x186439a871f0db6)) (q (w 0xfec06687530eb6 0x12c3f185b319da 0x1cd621c84b50b67 0x2dec10981a70709) (w 0x77c30c831705b2 0x1b2c67687390a62 0x12c3f187350202 0x130c27284e3096a)))))) (q (q (q (q (q (w 0xf8c48284990832 0x17bc1db8a3c870b 0x82c55447358c82 0x1ce658585df1026) (w 0x2e96439892111a9 0xdac1a887390789 0x14c430c8cdf0486 0x1e8406683fb09f2)) (q (w 0x1cc436787550ede 0x1f8c20f87610e5e 0xf8c02584ab0872 0x2aba3b7c499095a) (w 0xcf41708d63033a 0x26da6c9c7e1002e 0x190435c8b5b17a6 0x235446988cb0cae))) (q (q (w 0x24143b783f31032 0x2c9c1c284db096a 0x5c24c84ab095a 0xa54554476f90ba) (w 0x2dec1e283a903b6 0x33430c864d0cd2 0x107c3ae87410d9e 0x2934025853107e6)) (q (w 0x7423a0c04b07e6 0x345c24784110246 0x187c31a8633142e 0x19042cc85e10aee) (w 0x1d0464088cb08ae 0x217446a87eb01f2 0x2c9c1c2876f14d6 0x10e41ef84db0fc6)))) (q (q (q (w 0x12d402583f10956 0x12b41f18539120a 0x293467643858932 0x1864066800d0e86) (w 0x16bc20d841d0b5a 0x10e43f183e3070a 0x12d402584ab095a 0x18621c2c9050932)) (q (w 0x130c67283fb0aca 0x5fc03446338832 0x13e41f98d7f17fa 0x1b6c3b88633137e) (w 0x1d2438a87510e26 0x3343a2874f0e9a 0x10e43f18ad107ce 0x2b423a0c4b50096))) (q (q (w 0x1f8c3a087438202 0x126425a804b0872 0x195c6004741920a 0xbc69c8c808edf) (w 0x2f3423089bf0052 0xcf44c04b2789c6 0x18cc6c14d3981f2 0x1c5c392872303d6)) (q (w 0x303c35146338e42 0x1d6431983a1045a 0xa1c59f82b716f6 0xa40178219042a) (w 0x10e43f187410006 0x241424c84b50096 0x12c21c87e3164e 0x18ce4828499096a))))) (q (q (q (w 0x4043a0cba510b9 0x12c21c87e315a2 0x303e19e8992964f 0x23546078b8910fd) (w 0x130c272861905a2 0x360e37581049aff 0x902671c7e319c5 0x306610a85671832)) (q (w 0x1c746cac6cd0209 0x35fc67183f314c6 0x12c07f84991832 0x32e260cc21503aa) (w 0x23544658ce38b2a 0x30640ef8d7f9192 0xbc10a81d510ba 0x241459380030052))) (q (q (w 0x126425a83f10872 0x6ec1094b278c66 0xf141d4823b051a 0x1864326866916f6) (w 0x1d3439d82470e26 0xfcc06687450e9e 0x10e44df8ad107ce 0xdb462e473b8096)) (q (w 0x2f2260cc4e30dde 0x2bcc3904c5d86da 0x298c38b878d8f1a 0xa1c15b8c1907e6) (w 0xa40178219042a 0x126439d8af38872 0x39dc4e30096 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1182075622925584638699248678375628351238979588),(4,4685909891720273322016),(5,5132068659290048619850567758028882),(6,1805979735667294212),(10,1053962173398220933),(11,235),(13,1053962173398220935),(15,1053962173398220947),(16,702641815212294172),(24,98531291680769657035685929),(25,6789194545579405975685),(26,69827377856572),(31,604186074354943536044875022504),(44,76774980796214072717869191),(58,468429893160902701),(60,7674638256169058181253),(68,27808430067862573416587269),(77,4219246330294658346999938901147780),(91,53199119357155448965939336),(93,8781695141208258961583),(101,1270064574820999191),(119,468430992672546863),(148,2926690972311310702631997023846183530495433847101859799377796485423005714),(154,9224371956933029240979),(157,572025878663045180),(162,34088081924117),(168,5213210680429446585336746107535495),(171,1652879341253935148),(178,7564052382712339865754),(179,7564052382712138514580),(189,14905541226987331518493),(200,1108012515215138985),(201,9224227824150620070045),(202,114905475432480),(203,1153060600143388733),(204,222108194734179),(215,21460868502579972841578500),(219,1842030525804879918),(220,10773348923201055662084),(221,10773348927599370608644),(231,810742502202318980),(232,604183654732200676539210301577),(233,1026919682631049348),(240,31435871731119442756968455),(243,10846928735012546469894),(244,10847144907794660253702),(245,10847144912193109417990),(252,572017632124526614),(256,819750800968704134),(257,21104030009139818081447655068085469228),(258,1035923583082487942),(259,1035927981531652230),(262,119989097627488584571437060),(272,454896551270432809),(273,572010485164728400),(275,50583374045252),(277,1107986675685277862),(278,4685941425714160394281),(286,218259904036963),(288,224307217989731),(291,213861857525859),(293,1806001728584532012),(297,28412966877247168575610884),(299,79328117759325935279950677376647362230653533160644612),(301,3837377657284981858309),(314,5192923329947815094563755007525026),(318,4746633559128831132592460893700244),(320,8744747577974843482260),(321,76471494859125663271723153),(327,30239925592079),(329,1319612968828518444),(349,9224218816401341038746),(351,279256165937225769),(367,14905230450026009223186),(383,4685941425713019543593),(387,846777897163456660),(392,828761848849604741),(407,855785096552431766),(408,30830597092504843537399812),(411,9076653868811761819798),(422,14905252968024146075666),(423,1270064577169817627),(430,824251651279978631),(432,9076897086833086128283),(433,311992929939422362203222278210),(450,228689857253927585985362827678836639211540),(470,77077655117091787232321672),(490,216060880781411),(491,887298196832829572),(492,896305396087570564),(493,14631461010),(494,124804368744580),(498,1459212463857246212),(499,1459221259950268420),(503,125358017388676),(506,101167352037439),(508,1468220762757849094),(509,1468229558850871302),(512,574473699137772625688639185032),(515,77380034150459880301207719),(517,140204712976574),(518,212945636320753039272520499204),(519,7748456756011550802067),(527,15053020595190753755202),(528,923326993851793540),(529,16913244316),(530,2287643992259836583973),(531,932334193106534532),(532,17614339972785212019921104479910543366),(533,986377388634980484),(534,3837233542096905895941),(535,119860593524899),(545,427889798859579414),(548,1153052362061488304),(551,123314344747336099095494722),(564,38387453479846891496267846),(565,563003285842878496),(568,1153051262549876912),(569,9371842310234642235534),(571,1153061709319823582),(578,563003284902903825),(587,626473226745202394264494555204),(594,2028468767025094827514121668313092),(600,9334876759545986842757),(610,52232909922324),(614,74357940935342691024781490),(617,139652943691931),(619,1139548704904274066),(642,1747456585514975276),(643,2535603289865604191844110128496677),(653,936835043887792261),(656,815244452025311382),(665,544992186539229222),(667,15436906723),(670,37782953708079925550268453),(680,463918595878076423),(683,1062977070777794724),(686,131401304367238),(697,14610298722576773791788),(701,1071984270166769830),(703,125906229469331),(723,8275485591804860788177345702281220),(728,21103725760615455960891343508947173380),(729,51839621188487870308075883239098896302404405320275957516698050564),(730,3837377684775725842509),(731,262474724200294771623815618598),(735,1639370194458083372),(736,1639378441399271468),(749,1648386740300070990),(750,1648378493358686254),(751,1648386740299874350),(793,1416241617112261471273198826978822711794892841),(810,14905536733288342437946),(819,3173137230899041058820),(839,1153060608667254972),(841,42540468506035234244706733728592011414),(845,752167665607172197),(850,38387453524891684802445374),(853,68726725238869),(854,53330475032593),(857,1153061708313116862),(858,125355601207437),(862,1751936540138848260),(863,436895898602283028),(864,1769950938648330244),(865,230282539526695494737429979142),(866,1787965337157812228),(867,8191210155471317213334),(868,1751958533056086060),(869,1823994134176776196),(870,3318039),(871,1842008532686258180),(872,7748447747163028619411),(875,3252489),(876,3318025),(877,3350793),(880,3252501),(882,3318037),(883,3350805),(885,3252503),(887,262470492037476332793191841836),(888,3350807),(889,3186971),(890,3219739),(892,3318043),(893,3350811),(898,3318049),(899,3350817),(901,3219749),(902,3252517),(903,3285285),(905,3350821),(906,3186983),(908,3252519),(909,3285287),(911,3350823),(912,1769972931565568044),(913,14646976032994075500562),(914,1783483730447679532),(915,14757656497436332810258),(916,1819512527466643500),(917,1842030525603495980),(918,53332018634781),(919,14352044320389790793794),(920,14499618272979467206722),(921,14794766178158820032578),(922,1153061709319823535),(923,307041168527758110209454997532),(924,273885225530917456765047414666132268988028084870823977),(925,51839671307209317510422632589677679802793792438628944836970119191),(928,69275675443252),(929,2028456384904139219190497333526532),(931,3219781),(932,3252549),(933,3285317),(934,3318085),(936,3187015),(938,3252551),(939,3285319),(940,3318087),(942,14942340130748496445506),(943,544996034964398118),(944,14610298737421724516418),(945,544992186538844167),(946,1148544913740587177),(947,1153060608197230779),(948,32039854998555396720312336),(949,3318097),(951,1153061709319807196),(954,3318109),(959,3318111),(960,2535563670948496279326199804018734),(962,14757962780698666025018),(963,15053110685878018850874),(964,14499708363666732302394),(965,572025879535558743),(966,118781573940592284986097708),(971,756685010740740136),(975,1026900988382969956),(977,8032148671856337681366504849129516),(978,80273342496852),(981,1134987379439861884),(982,1143994578694602878),(983,80273342496854),(984,819735405523927094),(985,1035908187637710950),(986,80273342496864),(987,810728206269186100),(989,1153061707910340784),(990,657604719426961424),(994,70730683699002957085638806),(1000,67793183675686473214771921759121055785),(1004,1148557008569802909),(1009,67),(1010,3984965149811403989012),(1017,67793163348704680587203968074812768260),(1021,1040432680737775752),(1023,15053034108739421585474),(1025,8449455565305607004329),(1027,9076653871010986516646),(1028,604183958513249628683049336892),(1030,3984965149812410720297),(1031,563007134804648013),(1033,544994935452770340),(1035,68726255427661),(1037,77078356106898277798420642),(1039,633901773896631307477961785506),(1041,563003285440184340),(1042,9335097462319832539309),(1044,3837377668281373466665),(1045,495452590638030889),(1047,463926291520102436),(1049,5192923327529963504891684208263325),(1054,2150098844208105591415719610859524),(1061,441403896880578610),(1067,2150098844208105591415721020260358),(1074,172880724449120223613434894247043149406246),(1078,119860593524856),(1085,572025878461669447),(1090,100615448461432),(1092,8560329705973257527462),(1094,8560329705973257527465),(1096,631420148985217471730276384918),(1097,29140279623709),(1099,572025877991931983),(1100,17282012711237326575327518455906025508),(1102,80273342496888),(1104,9445881513402213130416),(1106,9445881513402145570985),(1112,4464575992130507022343),(1120,2515281263158786803703400460992540),(1127,105181121531399714988720156),(1133,98531217857769513719308294),(1138,140204712976567),(1143,68725584339004),(1145,67133437463521998369287479569699708972),(1147,549962109153704294039309749282246177964076),(1151,463924093772251215),(1152,6936804533563372576901),(1153,69827377741886),(1154,51682885672982),(1155,6383316631413488566420),(1156,468429892288651341),(1157,69825297276990),(1158,8523332619641111781512),(1159,108313439240333),(1160,1071984270166614182),(1161,67624126308374),(1162,69825297047574),(1163,51682885394454),(1164,34088551882774),(1165,50583374045204),(1166,6936791011218812985484),(1167,10134519892),(1168,17114259637),(1169,1067452076055625780),(1170,130300450209876),(1171,134702322122872),(1172,495453140528439366),(1173,51682885673030),(1174,9408695258289840373902),(1175,1135011022027194523),(1176,101716973256744),(1177,77380661348783180349800610),(1178,1148519072331514006),(1179,1148519072331612310),(1180,9335151507164830122180),(1181,2287666511357753499685),(1182,6936804533563641110676),(1183,101712879058984),(1184,9445881522748867313852),(1185,722988418740655753939327975428),(1186,69827176415287),(1187,1026887242541228128),(1188,2435213424755130548228),(1189,855770251199168654),(1190,9113790554088039424148),(1191,3837161484502867968005),(1192,32989308690468),(1193,980480551227332701892322541600),(1194,30240126828564),(1195,1153060608197492924),(1196,9408915966558156980386),(1197,139104663568436),(1198,9002857885867424587923),(1199,828762948495548566),(1200,7010591510957722353799),(1201,59848580340445931772117127),(1202,68725181653069),(1203,9445872513898734067869),(1204,2150190453584585897409895756611588),(1205,31435797989182994966487072),(1206,81919253839900),(1207,101708449873960),(1208,833251696594714652),(1209,1842001935952134150),(1210,1053947328648847525),(1211,101712006660136),(1212,101716167950390),(1213,1153060606586618013),(1214,1841981044291584004),(1215,8781695141206178586793),(1216,9334881264245931221140),(1217,7010591510958125162646),(1218,9408893424920318804130),(1219,1044936279962443912),(1220,1153060607592603709),(1221,47834460618772),(1222,69825498669118),(1223,101166412488840),(1224,8560118007651766681736),(1225,9408668240540568174742),(1226,382843355748802580),(1227,1040432680804884615),(1228,10134519894),(1229,563017030140600349),(1230,32989040254996),(1231,69827377725500),(1232,69822679760934),(1233,68725651243059),(1234,105007051849766),(1235,13540387581146570522690),(1236,274854729019115366590001463342),(1237,34088820334630),(1238,68727664844845),(1239,4685936918815998140457),(1240,9445881522749001547998),(1241,262468981064678267941168398340),(1242,91813382119477),(1243,9335106447525834768546),(1244,3837233538248413872133),(1245,436900846270783557),(1246,32989040255012),(1247,262473514794756239832709087236),(1248,572010484829143110),(1249,53332488618001),(1250,76473561146694288360972484),(1251,9002839869819446263869),(1252,34088551882790),(1253,9335106447525364908189),(1254,468430991934283783),(1255,76774980719648480066453646),(1256,77078097897519443577553043),(1257,309517049676330112222436499502),(1258,4990076947966431863398354908266644),(1259,75566866777478066511241399),(1260,604186074354943536038968729682),(1261,3837377660034230853670),(1262,5172593862300327173842513933123734),(1263,69827377856604),(1264,69822679785510),(1265,414377900465627165),(1266,436895898602479645),(1267,77380034150464824210858076),(1268,90713266470932),(1269,68723033915412),(1270,77380034150470326601253037),(1271,105014568083509),(1272,833265998501306502),(1273,1148555905367113890),(1274,68723033899040),(1275,114905475416096),(1276,69827377725493),(1277,572010484829167686),(1278,38387896255756103330676780),(1279,563017029335531597),(1280,98966516506685),(1281,81919790981188),(1282,9002857885867559002276),(1283,8634116660276118233255),(1284,9003056068993059692581),(1285,67623992074260),(1286,68726725247027),(1287,4612172464368527114300),(1288,8633927506343123763357),(1289,68725651431484),(1290,563000536661000252),(1291,1148538865957093533),(1292,436895897662758932),(1293,9002839869819446468756),(1294,9224227824150620029085),(1295,9335097462319832473764),(1296,108307600261140),(1297,69825297104947),(1298,572008833883758630),(1299,76168082578372321199407124),(1300,454914145604223053),(1301,436896998315434013),(1302,436900846605959197),(1303,609126650398519927660924878935),(1304,1035953266741813289),(1305,8275485592107166052579144664465474),(1306,1148553160883396798),(1307,68727664812061),(1308,144296507045541279525348927843585333706756),(1309,9224227824150620070042),(1310,9445881522749001547966),(1311,47834460635158),(1312,30240126844950),(1313,572010485164728352),(1314,68727664902197),(1315,563000534983155732),(1316,572025878662783005),(1317,1144006670839177256),(1318,140213118500505720982149428001397092171780),(1319,1148553160883421371),(1320,1765467134257324038),(1321,113260906021007),(1322,936841641964216462),(1323,8117553784115428565140),(1324,7010483410271739207822),(1325,562996686222671901),(1326,563017030140862524),(1327,32988100558865),(1328,67626274054214),(1329,727940178934492589958258294790),(1330,572025878663061559),(1331,572025877857533981),(1332,2435051291319650533380),(1333,562997787881611284),(1334,9408839390520346411162),(1335,7674638264415596716168),(1336,562996688168656916),(1337,66497856833787026402869393),(1338,9408915964908889538722),(1339,9002857885867424759829),(1340,9076694401758298259591),(1341,66497856833789775383339156),(1342,314470321470415540720478142508),(1343,3837386685925653004295),(1344,8486529173794392449040),(1345,9076838540034976899143),(1346,846777897163456669),(1347,563003285574426644),(1348,1040432681274720431),(1349,9076843046387409870919),(1350,8117414171977224265876),(1351,1153060609606852796),(1352,6936696433976766726237),(1353,6678392459754866384978),(1354,1022420481855627428),(1355,9408884439714182512806),(1356,1022418282630906004),(1357,9408911461862038323366),(1358,74357461130824696753995911),(1359,8191210148874247389329),(1360,8412508017467434606692),(1361,8449437547608159715461),(1362,1107986125795221654),(1363,5132071146352543551689834926194838),(1364,495453140528439334),(1365,8523251547150365401238),(1366,8191183131675536392342),(1367,631420148985217473379543826582),(1368,454893802491289620),(1369,1099005867797004493),(1370,562996688168853533),(1371,69827377872958),(1372,77380661402821425928437922),(1373,1135033560404377661),(1374,4464575992129231691817),(1375,633902378211967181993612247202),(1376,121502545199136),(1377,69825297080375),(1378,465521072037195040879723323460),(1379,9445881522749001416894),(1380,752191854459879465),(1381,6678428501746964791380),(1382,454892702778163205),(1383,9408965480865357799581),(1384,30225949706249592599789572),(1385,34088551628819),(1386,53332421550148),(1387,572010485097168925),(1388,572010485097603104),(1389,633901773896676370955582980116),(1390,4501496501875354673202),(1391,8191210140627239051399),(1392,887303695062114436),(1393,463926291654434857),(1394,77380587633871627382005948),(1395,69822679752751),(1396,247725470047715335),(1397,1144034165945630846),(1398,67405289081771745413832844),(1399,121501739794452),(1400,572024229798355023),(1401,6277751591327182541103339121138895837612671171173093302386693),(1402,16912310332),(1403,8389484636),(1404,549493036112371767),(1405,68725651243067),(1406,68725651234845),(1407,7674638254519052542072),(1408,792721505884708997),(1409,69827176046639),(1410,6174711875),(1411,8523702334),(1412,37480722203628425615786028),(1413,37480722203628425615786033),(1414,3984965149810598518789),(1415,1639378441399271473),(1416,3099395315889445421062),(1417,1148557009711120606),(1418,1148557009711063262),(1419,1153061709319749815),(1420,58830852235300),(1421,3837242545447534395399),(1422,30239858483222),(1423,807173781578177826368549961734),(1424,68725651152941),(1425,1153060607526084765),(1426,8389361723),(1427,1382790499314465536560895249569850169535922217),(1428,33539064520742),(1429,468430992672219143),(1430,468430992873758767),(1431,486445941273698340),(1432,262473817100029646078455365636),(1433,3837386691975785865248),(1434,486445941273698372),(1435,468429892825489444),(1436,77380587498732848476881044),(1437,37480722140567033904218156),(1438,8523702366),(1439,8523595835),(1440,8194816467083355486296141260275716),(1441,626471413061253009550160543838),(1442,1026940575633997924),(1443,1044943978355630216),(1444,572024229395554336),(1445,69827377455136),(1446,108312969494662),(1447,3837107435808439205893),(1448,1153060607593193645),(1449,123314455468331288261861442),(1450,1148555359436914878),(1451,1040445876421034120),(1452,1148557009576755388),(1453,1148557007965880501),(1454,105011884277854),(1455,1134976383651856436),(1456,4612140932571918204965),(1457,572024229395554366),(1458,58830852235332),(1459,69826370846779),(1460,9445881522748866920621),(1461,828755250706014353),(1462,66800715437450194964250757),(1463,932341890627543180),(1464,9076653868811560337447),(1465,8560118013149324804231),(1466,1837529677708247086),(1467,1112492474403037348),(1468,1148553160413692070),(1469,1819512527466668073),(1470,69822209974304),(1471,9076843046387410460847),(1472,1148557007965823133),(1473,140204712566957),(1474,119860593524822),(1475,96114251509117461299839008),(1476,76471273520688934074892316),(1477,563005484933161020),(1478,38085074311363111413989420),(1479,170158797759884624772029103481517429342252),(1480,68723436609568),(1481,9408947493957323702462),(1482,34088820146205),(1483,4989928379747691908088833499234312),(1484,2576128491365168170659189658861612),(1485,302085782737004513073710735381),(1486,50583642480708),(1487,1139532215585316984),(1488,5132053815798301307210009802981533),(1489,468430992873914404),(1490,99514258817078),(1491,463926292258414633),(1492,348491185552484632519179147932068046405794),(1493,14631444600),(1494,9371702663459204046949),(1495,828755250907365524),(1496,311992929976338370547801489474),(1497,122408425186410819356295234),(1498,131400163115070),(1499,563003286044188704),(1500,436895898266763281),(1501,68725987065885),(1502,1098981675520925859),(1503,9297978721614351212598),(1504,455616642962511951453179519044),(1505,68723637747741),(1506,68726725247067),(1507,3837386668332997222436),(1508,68726724984891),(1509,76472122102460217629507724),(1510,69827377872990),(1511,66498484090639526938181777),(1512,936844940499099788),(1513,1153061709118619823),(1514,68722698330144),(1515,3837386693622704234528),(1516,9076626847212990808211),(1517,631420755293017883389604470946),(1518,8560081976655522889765),(1519,1468220762757849127),(1520,4021840609817492029444),(1521,269901155104287026273338302525),(1522,4021863141561068118101),(1523,56628540227631),(1524,463901001544548359),(1525,468430992672694351),(1526,9408902454111483855017),(1527,74355948497810652570968233),(1528,130300517253180),(1529,1002768005627685544232784904196),(1530,1148553160413692102),(1531,42374132388109497791028127430919815206),(1532,53332622876701),(1533,9002857885867424759965),(1534,400220582430492951235215441899464352120836),(1535,633902378470239620021729198242),(1536,1153060609606852828),(1537,8523224525002509566087),(1538,604184865318294815096062640276),(1539,1044942874816946247),(1540,9261310487124506099878),(1541,631423777164660390964994629766),(1542,62870636653085369849487496),(1543,9408663735841429176470),(1544,9003056068993060610221),(1545,1148518522240155798),(1546,9003074085041173471396),(1547,68725651120160),(1548,1393940871249035713170429693314288212014104604),(1549,463901001544704022),(1550,69827377668125),(1551,68725986992195),(1552,53330340872209),(1553,122602056810525),(1554,572010484829167645),(1555,1153061707239112879),(1556,77380661294717441678770326),(1557,11510507473687174853929569284694967027631380414470),(1558,9076870068535266394319),(1559,1148545463832297679),(1560,8191286718315256610966),(1561,1031427680908943508),(1562,1153061709118496990),(1563,73752924434039987816964244),(1564,441397847553171511),(1565,549493036112338997),(1566,21103604038919223993065111063061741572),(1567,140204712960220),(1568,3689691126247949647876),(1569,29140413816852),(1570,46732801359901),(1571,46732935602205),(1572,1648386740299874343),(1573,140754602811582),(1574,9003042556542897692836),(1575,170158797759864816824706172686144343425028),(1576,140204713099439),(1577,69823015346224),(1578,828755250236260497),(1579,8523538499),(1580,69823015346208),(1581,7674606730970861240456),(1582,8389492795),(1583,69827176546359),(1584,9335151507164830122148),(1585,69822679760918),(1586,69822679785494),(1587,69826371108919),(1588,32988570296337),(1589,1153061707238989887),(1590,9003056070092773687460),(1591,68726725247029),(1592,68723033915428),(1593,7563957791726800871560),(1594,47832447107091),(1595,19949194611137382822494212),(1596,1062977070777794597),(1597,9445795942808591663279),(1598,53330475188253),(1599,563003285440184388),(1600,262474119257666047147430658054),(1601,1148555359906676919),(1602,752158319288533062),(1603,9408947464267556602022),(1604,8523224525002509721750),(1605,9076820502547864535190),(1606,815244452025254036),(1607,8449437548707872800916),(1608,887310292400390292),(1609,10773348927599706152964),(1610,67623992123440),(1611,14647174191377277050886),(1612,67623992123424),(1613,9002857885317668872340),(1614,1031424932129874068),(1615,4685936904520669290535),(1616,119860593524820),(1617,77077654891907956163715217),(1618,99515802632276),(1619,86321663098964),(1620,17614360195764021198591594200123359236),(1621,14315123789751604518916),(1622,4685936918815998386255),(1623,77078245480481981489201327),(1624,824241753930367072),(1625,8523251547150365376678),(1626,9408911461862038323398),(1627,10134519904),(1628,1148545463832068262),(1629,2576128490155799620174094440783916),(1630,8560118008751278293128),(1631,215421516141055859897210675204),(1632,727940178971584252433408524294),(1633,15089819494550180372486),(1634,563003285440069692),(1635,10256777048639016419346),(1636,5192923331761572821935160869372066),(1637,170161456337575601869779096912309474443270),(1638,563017029805056045),(1639,828750302433935505),(1640,2535563673064706809012201162506256),(1641,8560118013149794607239),(1642,15053110685878018891834),(1643,563000534513369133),(1644,391858251249369095),(1645,1159774876231773952154741563768845182663966724),(1646,68727664771117),(1647,772470550095933517331647990608296416822087462681416089604),(1648,572010484829167638),(1649,1148544913942036646),(1650,69826371084375),(1651,572017629976780822),(1652,57128534157826009028919432),(1653,1139511323186765957),(1654,30830486412040401280090116),(1655,1044936280432255140),(1656,2576128491667288936085707345477676),(1657,53332622811168),(1658,86321663099000),(1659,252559716987521837668862312452),(1660,8486529194685113376822),(1661,1135008822265348150),(1662,12876304794493026664514),(1663,262463237744553761983627837444),(1664,77078356084380279661568028),(1665,2150158271677774314969489413120046),(1666,17614238570641620622588732232777973792),(1667,1639378441399214124),(1668,210469755947025351500909035524),(1669,1071984268623061157),(1670,1643872141999194156),(1671,2028404386586195586886435954900998),(1672,572017631654699070),(1673,572017632325853246),(1674,544472392338743929706584993514618278592562),(1675,119860593524832),(1676,1153060608801571021),(1677,262470492037476332790507159556),(1678,2150158271677700505475193753354244),(1679,14905446626106859135008),(1680,9445872504003733618864),(1681,454892702778335252),(1682,722988418703555085364703068164),(1683,21104029996757394931255398484823957557),(1684,9002857885317668872356),(1685,19949194611138482535448580),(1686,119687567288493311217205314),(1687,1648378493358686257),(1688,562996686692458525),(1689,1031424932129947781),(1690,5172633493308538258687149508755618),(1691,104465954168998),(1692,139100503318685),(1693,9076870067985376362662),(1694,30226576895548098724544516),(1695,30225949706249592599814150),(1696,463904850171043881),(1697,17614096576439607659654618920056406020),(1698,3837386668332997222408),(1699,468429889603969032),(1700,463918594066292755),(1701,549493036447842323),(1702,6789122481387224498309),(1703,423386199232012307),(1704,8191336257911895941255),(1705,436899746557763616),(1706,104465886945446),(1707,3837377684775725506565),(1708,4464575992130506661895),(1709,215426352397799705313294729220),(1710,55617340021349719261298740),(1711,15089936610131060293671),(1712,752170963067977783),(1713,55617340012335922936791142),(1714,17613609726801645310645872814238875652),(1715,68726725271643),(1716,1153060608667254845),(1717,5719941592802475300182913255178258),(1718,262474118076930293647676858374),(1719,1819524075560099884),(1720,8389484597),(1721,8052374130474456311964522525278231),(1722,6789163015433608151173),(1723,563017029469773901),(1724,8523251546600273920150),(1725,20490936672138531363484674663961569876435225334561590600867846),(1726,1108016365720846502),(1727,7305658320003204415584),(1728,314474552378742798596153229356),(1729,1787958740423688198),(1730,163425616602537183589726994436),(1731,1010197460063806521014512951362),(1732,55528894341140),(1733,4549524901556820678545424012304464993990000644),(1734,3837377657285250457638),(1735,1040435979809628310),(1736,1416267478904474738999285174506310595434962948),(1737,5172462635214963568955334637043740),(1738,1823987537442652166)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2745328,get4 s2745328 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2745328 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x34fc0ef89b915a1 0x8540ea8d7e9373 0x34fc4dc8ad1005e 0x2c9c535873b0202) (w 0x12b421c87e30c66 0x12d402583f10956 0xe161c289050932 0x1d3c38a871317f9)) (q (w 0x2a5a319c3e70e8a 0x23341c2473b8a6a 0x2a5e3678d8a870b 0x118429583bf1a21) (w 0x2cfc15886ef08b2 0xfcc0ed86ee964f 0x325e64b872497fb 0x32042308d110746))) (q (q (w 0x351c593821717fa 0x69c10a4d7f967e 0xe9c1d2831b0e52 0x1b2c22784611a22) (w 0x12c6bf81010d9e 0x13744828499096a 0x2c9e15b8b269aff 0x1b6c03a8c2100d1)) (q (w 0xfcc432844f17fa 0x219626e87e30a62 0x1a436d86d91af5 0x14ac68881850746) (w 0x2194640845908c2 0x12d40258b3f164e 0x35fc26e89050932 0x363439248658fc6)))) (q (q (q (w 0xe9c1d2831b1843 0x11842958d11015e 0x1b3c362844f08b2 0x35fc432810114d2) (w 0x126425a804b0fc6 0x2be1f18439120a 0x1d7464087a70e71 0x34e444047398562)) (q (w 0x259c6c948658ff2 0x35ee43286b91706 0x23fc5af88650cae 0x362e3f187391aff) (w 0x325632a834b1929 0x16ce3f1875d0b66 0x12c07f8d8b1afe 0x183410585489aff))) (q (q (w 0xf0416c8353063a 0x18626c5cb7b077e 0x14fc39483c50696 0x8640eb831b0632) (w 0x351c2e08d8b042e 0x254c0c28a691a8f 0x1b2c3ce86f70196 0x362e08086cf0d8a)) (q (w 0x10e426d87e31afe 0x241424c84b50096 0xf8c27584e909ba 0x2d5c4304d7f815e) (w 0x1f0447f8083092a 0x2d5e1f882bd0e72 0x16cc47f88e510c1 0x362c435886910a6))))) (q (q (q (q (w 0xf8c0578d7f16ae 0x12c21c83df0fc6 0x13744828499096a 0x412057c4eb09d2) (w 0x113c4df86f10006 0x85418d8d108b67 0x2b44640802f08c2 0x12c08089b91a7e)) (q (w 0x10e43f185b296af 0x25f43a745b389ba 0x10b2319c3e70c66 0x614319842d8052) (w 0x16cc47f84590a56 0x13745ab804b164e 0x241424c84b50872 0x248443246338fc6))) (q (q (w 0x13ac2748b5f1712 0x12542ca841092fb 0x23843eb88eb0106 0x1dbc4b387ec964f) (w 0x23a25abc6570d72 0x2d5c671c8df19c6 0x85415e81d5164e 0x34fc568802f0432)) (q (w 0x1f8c4be81011372 0xfc421c83df09b6 0x25f627584e90096 0x14d42ca89230aa5) (w 0x217c31c88ff10c2 0xc4dc4d7f90d2 0x35fc4df8c810b66 0x1f8c057863312fa)))) (q (q (q (w 0x12d4025843907be 0x13a426e89050932 0x2c6469f8214815f 0x21e418783190346) (w 0x3e41c882d1019a 0x1fc430c863b1a72 0x16bc2d6886311e2 0xe1427484eb015e)) (q (w 0x12b425a84390096 0x1f8c24c89050956 0xe162308b42815f 0x2a9a319c6cf089d) (w 0x7fc2be497d802e 0x191c5ae8332954f 0x13d468d4b5d8c4a 0x2d3a6bfc0e509ca))) (q (q (w 0xac10c4b4f804a 0x55c6974d8b804a 0x35fc1298d8b056e 0x1a8c51284610522) (w 0x3143f1822d0742 0x241424c84b50096 0x21fa0abcb3f167a 0x36545bd4d8d867a)) (q (w 0x12c0628d8b1b27 0x2cfc0ab8d959292 0x2bc06287e3167a 0x241424c84b50096) (w 0x36661708c0e9b2f 0x23f26cdc86510e6 0x30626cec87f1b32 0xfcc2b388f51aae)))))) (q (q (q (q (q (w 0xcf41708d63181e 0x367443984f303aa 0xac415b81d51b36 0x940158d8b042a) (w 0x241407f87e304a6 0x2522607c499096a 0x1f8c6078d9b81ca 0x126425a804b018a)) (q (w 0x2e043f54c0f920a 0x16bc2d686189b3f 0x368e2cc8cb89b43 0x7540ef88d51196) (w 0x94c012802b042a 0x303c24c84b507e2 0x69c1f982409b4b 0x84c30c8d7f0e4a))) (q (q (w 0xc5c18d86551b42 0x12641e1839b073e 0x13dc272814b028e 0x39436586c50d9e) (w 0x347a272c04b018a 0x1b2c0a58147119a 0x12d402580c501ca 0x36943f189050932)) (q (w 0x365e0578d97181e 0x1bc45ab87d11af5 0x219432b80ff020a 0x3fc6ce804b018a) (w 0x35ee1768d968fa3 0x1f8c25a804b1291 0xe845bd81449b3b 0x1b2c6ce8b3d167e)))) (q (q (q (w 0x12a40168d2b018a 0x12d402587e31af6 0xbb405789050932 0xace15987249af7) (w 0x369e0d2837305f9 0xbf410c83bb1445 0x36a6014802f05f2 0x1f8c684c0e91a11)) (q (w 0x10e46d48a969b57 0x314a54bc4ad1b4e 0x1b2c3928b7b06e6 0x1f8c6ca4da98d8a) (w 0x365659f80c50096 0x11846d6c02d19d9 0x55c35184a91b5f 0x3146ca83a1045a))) (q (q (w 0x35ec3f180af10c6 0x241424c84b50096 0x1184327841e82af 0x23026bdc6a30d42) (w 0x1a84351864f08c2 0x36c63a683e69b2b 0x36ce6228d951ade 0x4044aa81ab15a1)) (q (w 0x10e448284b50096 0x36d624c84ab095a 0x2cfc4f081d71b51 0x126425a804b0fc6) (w 0x3840748b3d120a 0x9b42e04da982ae 0x36de0d587e505fa 0x36d64aa81a91b69))))) (q (q (q (q (w 0x12c6dcc7e31291 0x241424c8d9c9b77 0x20340cb88289b3b 0xb5c6ce41978952) (w 0x12b40d583e305f2 0x36cc25a4dbd8932 0x126425584ad0872 0xdbc6c04db3967a)) (q (w 0xb5c17b8db309c6 0x6a40d581a51b3a 0x12b421c84b50fc6 0x2a5a6c0c4990956) (w 0x360454bc2f905ae 0x12d402587e3167a 0x360624c84ab120a 0x1f8c6cec04b1a11))) (q (q (w 0x126425a8d811b67 0x36a46da4d81920a 0x55e3f181571b02 0x366a6c0c09f00c1) (w 0x298a6cdc0c50fc6 0x1bb4398871b11fe 0x2b5427381050dd2 0x94016802b0952)) (q (w 0x2cf43f18d9b04a6 0x31424c84b50096 0x10cc2434da9920a 0x12a4293818108b2) (w 0x1b3c2758a2d0eda 0x12d402587e31a56 0x60648280c50932 0x11843ae87a71a5d)))) (q (q (q (w 0xc6c0ef84e70d46 0x362c10a84a915aa 0x604012802d0056 0x24143f180af1b52) (w 0x55c59e8499096a 0x36a647f89be8303 0xd1e32883470d41 0x139c26e8b3d1901)) (q (w 0x36fc23085b09b7f 0x1f8c0d481a51b52 0x12b448284b50096 0x12ac6de84e709ba) (w 0x12ac54b8b3d0932 0x12d40258b3d0fc6 0x1f8c68489050932 0x241424c84b50096))) (q (q (w 0x1a8c2308cec8b63 0x36d407483a11a82 0x1f8c0c085b10202 0x241424c84b50096) (w 0x14d465a415782ae 0x164c2d8c5e10303 0x1f8c0d48948952f 0x364c10c4d098096)) (q (w 0xbe416a8dbb0052 0x12b4684c04b1a12 0x364e4828499096a 0x232431c85c30ab5) (w 0x130c30c852f07be 0x6ac0d188d30932 0x1d2c1f34da986ee 0x36d621c84f90ee6))))))) (q (q (q (q (q (q (w 0x1d26392874907cd 0x31141bb8da91b69 0x1d740cc4da98356 0x1d141f982469b7b) (w 0x19a430c83e7137e 0xbda6dfc4391b6a 0xc16b82f91b52 0x126425584ad1b26)) (q (w 0xce26c9c0af119a 0x138c3b04da98c86 0xae41594dc189e6 0x170c2cf85568567) (w 0xa1c53482148573 0x1f8c36287250566 0x25461b789508567 0x19ca6cbcd9710b9))) (q (q (w 0x233a1b8c64d06e2 0xacc10948cf8826 0x364a4b4c7e312d2 0x241424c84b51b66) (w 0x36e60628db89b87 0x241424c84b50096 0x12a4607885c9b8b 0x364c0ab8dc5005a)) (q (w 0x1c92607cdc30932 0x12b26c9c21303ae 0x32a269ec4ab1a7a 0x233c2524dc383be) (w 0xd2c3c344a58826 0x6a44aa434b8986 0x2ac469e44c381d2 0x364a6e2c4c30932)))) (q (q (q (w 0xbd41b9836916f6 0x1ddc2524dc785a6 0x6946e144a58d9e 0x129467682d31b42) (w 0x37263f1849901ce 0xbd41318b290565 0x33b40ef8dc90426 0xb4c6d087e3094a)) (q (w 0x371a6e4c0e70932 0x36846e48dcb8356 0x1b14365849905a6 0xe7c3924dc98fc6) (w 0xaf430c83c506a2 0x347c6e181870332 0x1f8c6e38377034a 0x373638082d31b42))) (q (q (w 0x1f8c36286cb0932 0x37146e48dcb01ce 0x368426186c50d96 0x4043f1849905a6) (w 0x13942544dc98206 0x29a40bf814c9b97 0x104c20a8cdb025a 0x126427284a915a2)) (q (w 0x40c08086c50dee 0x5041e1412d8fc6 0x5fc30883170992 0x177c41541419b86) (w 0x1b3c3d48ced029b 0xc741a886188787 0x33b459683c28def 0x374618d83c49b9f))))) (q (q (q (q (w 0x1c9421e82670259 0xe6c56882131b42 0x12a418d8317073e 0x1b1424c84e5028a) (w 0x12d43f181030202 0x4b648282530932 0x336c254841315a1 0x1f8c15e8a691b2e)) (q (w 0x2bc09681030202 0x241424c84b51b92 0x2e6a096c157181e 0x13dc24c88ef0c96) (w 0x29a40d38140862f 0x351452682130b56 0x94c67681df1056 0x129c3f181010206))) (q (q (w 0x126425a8dc9015e 0x4b41f08c0f120a 0x13960d387248283 0xc6c1cf839b1841) (w 0x50420d8b9b828a 0x2bc129812d0d8a 0x40c24c84b51b92 0x1f8c60789050202)) (q (w 0x372405782531b96 0x241424c84b502ae 0x351a0a0c7e3181e 0xe6c1b583c7027e) (w 0x1b2c15e8b7b14d2 0x106c3f186cf0f3a 0x94c09683e11b9e 0x12d40ab8dc9015e)))) (q (q (q (w 0x241408081030932 0x4fe0a087e3181e 0x2d940a581471a3d 0x4b4365813f0952) (w 0x12d46e480af04a6 0x241408081030932 0x2e6a09fc7e3181e 0x40c27b8af70d8a)) (q (w 0x94c48281010fc6 0x13dc57b8afd16f6 0x94c365812d027e 0x2bc08181010fc6) (w 0x241424c84b51b92 0x369442e412d981e 0x4b401680e50952 0x241425a8dc9015e))) (q (q (w 0x4b60ab8499181e 0x23d446c8c3f11e1 0xef41238d14827f 0x14ac3a2874b06d2) (w 0x116423083e705ee 0x16cc00182d711fe 0x126425a804b1a12 0x129c27384dd120a)) (q (w 0x12c0808dc48283 0x1d2c09f81408e97 0x126425a89050fc6 0x253a0a0c4a709b6) (w 0x37423a5cad11a7e 0x29a46e3821705e6 0x1b144a981851292 0x1f8c06280e90d96)))))) (q (q (q (q (q (w 0x241424c84b50096 0x36841698948929f 0x12d402587e3129e 0x3a448280c50932) (w 0xbd42128948929f 0x254c16a8369077e 0x3a436586c516f6 0x12d402587e3018a)) (q (w 0x24144a7813f0932 0x12640a084ad09b6 0x2b442198526827f 0x12ac25480c501d2) (w 0x12d402587e3027e 0x55c09689050932 0x116421987f2827f 0x2bdc29380e91986))) (q (q (w 0x4fc27484ab0952 0x126448284b50096 0x21a209fc12d0fc6 0x506435885f187e) (w 0x165429a8c090015 0x23844758b270722 0x23f2212cb570ff2 0x14ac0be842519c6)) (q (w 0x77c6d08c8108b2 0xfc40a087d10632 0x85425a82bd03aa 0x4012802b0432) (w 0x1f8c24c890504a6 0x137426d80db02ae 0x4b427584e909ce 0x94a0abc13f015e)))) (q (q (q (w 0x12a4294802d0306 0xb40d744258932 0x126448284a9096a 0x55c21241af8fc6) (w 0x4fe096813f015e 0xb5c367879d1b6d 0xbe427384e907c6 0x6ac3f184ab095a)) (q (w 0x1b146e3894882af 0x126425a804b0d96 0x3a407087e3120a 0x12d4482804b02ae) (w 0x126409681ab1632 0xf042954157827e 0x7ac18d80cb06a6 0x11643ca86f30e2a))) (q (q (w 0x12c5858b0f1676 0x18342988265050e 0x355c58682150c2a 0x94c012802b04b6) (w 0x1f8c26e84e709d6 0x55c057813f025a 0x32e24c84b5120a 0x2bc06584250259)) (q (w 0xc5c68e40cb82ae 0x12a40d7852707c6 0x32c274881715ee 0x241406284b50096) (w 0x4fc09687e30932 0x2322057c157015e 0x234c26d80cb987e 0x4fe16a8b7a825b))))) (q (q (q (q (w 0x4b624c812d0955 0x21d40abc6b9162d 0x812129cc3f03d7 0x17a42f08da900ae) (w 0x190c35886b30c62 0x1d2c09f82f8862f 0x26fc00180010352 0x94c47883538eba)) (q (w 0x14243f1812d0a1e 0x12ac21c84db098a 0xd4a096c499095a 0x4b447a88d50a1e) (w 0x12ac25684c50872 0x94a096c7e30932 0x25621a9c50909b6 0x189c55c89b106aa))) (q (q (w 0xae42a9819b04ee 0x2a3c2e186390b3e 0x1ae438ac0170cae 0x1f461ef85090e97) (w 0x1fce0bc847d0d6d 0xd4c25487d103d5 0x5e21a9c5090932 0xc5e08783b5062e)) (q (w 0x28c04f80150f55 0x10cc29681850faa 0x23c425389bf0862 0x6023e8c01711a6) (w 0xfdc20888e90bee 0x1f520c0c59f07e2 0x85c15782bd1602 0x60425c8049008a)))) (q (q (q (w 0x10c3d583ed00fa 0x1f44254844f1986 0x5e418b8133025e 0x43c1da818902ea) (w 0x1fdc469850f0a16 0xd4c47888df10fe 0x39c28487e30932 0x606057812d01d2)) (q (w 0xabc25c81e11291 0x1254208840107e2 0x61447587d70106 0x10cc2a9852d0a6a) (w 0xf7c25389bf0b3e 0x238447a87e30932 0x154218bc50b0a1e 0x14bc29a88eb1656))) (q (q (w 0x1eb42cf83ed0aa6 0x9f4661812f0086 0xc5c25484db089e 0x2354287810f0312) (w 0x23843fc86390b86 0x23d441a88fd1102 0x39c07480e10302 0x1f8c24c812d01b6)) (q (w 0x4b600b80af0a12 0x1e6c2878775119d 0x2cdc2e08b0906ea 0x1f942628da705fa) (w 0x6060d584990956 0x2c6a18bcb1710e5 0x142418b4353808e 0x11dc43b45f78d72)))))))) (q (q (q (q (q (q (q (w 0x34b43628d59162e 0x126435c819707c2 0x17dc0d58b190a12 0x65e07080e90fc6) (w 0x12e42fbc0450429 0x32d42bc83f103aa 0x17845aa85990c5a 0x34b43628d5911d2)) (q (w 0x2c64284849907c2 0xdcc584477591a6 0x12a44068829166e 0x143c28583b50eea) (w 0x65c43f864311a6 0x38407481ab0932 0x65e3f180af0302 0xd4c25c80490bed))) (q (q (w 0x143c2858a3906a7 0x3a4070819711aa 0x4b40d58b190302 0x4b605787e30932) (w 0xdd4622813f0789 0x1ccc6b7877309f2 0x369c21c88cd0eba 0x26fa09fc4ab095a)) (q (w 0xaf40c3419781d2 0xbcc6b783c5078e 0xec461844f9834a 0x1a4409989cb1a2e) (w 0x624087881904fa 0x48c5cb45f7802e 0x345c244841100c6 0x12e41f885f709fa)))) (q (q (q (w 0x18b431a83531292 0xae42a981a30c4e 0x43c31c85c30b3e 0x1f8c43988c90fd6) (w 0xf7c24c843100c7 0x39c06d87e3032e 0x29ea091c0e101d2 0xfb42aa81cf0726)) (q (w 0x17dc31680630b3e 0x1fac31c85c30312 0x2bc28488731192 0x126425484db05da) (w 0x48c25488c10862 0x39c06d8509119a 0x145c09f80e101d2 0x4b405785110a2a))) (q (q (w 0x144446984990fc6 0x28a2031c12d015e 0x384367841f166e 0x60458c835301d2) (w 0x145428b80630356 0x2bc3f18499025a 0x48e18b88d480c7 0xf8c3ff82d70d9d)) (q (w 0x12ac25687e505f2 0x117c6ad412d8356 0x4b41f182d7027f 0x1f8c24c84ad05f2) (w 0xb544b4412d8356 0x65e08080ce8303 0x336426181431a7a 0x126425582d305ee))))) (q (q (q (q (w 0xc5e28789be8287 0x131421c81431b6a 0x368426184ab095a 0x14620a1c49905a6) (w 0x13e42638783094a 0x6946e182410c32 0x330c0738da11b8e 0x1af437e86c50d96)) (q (w 0xb4c66c814301c2 0x129626187e30932 0x90430c83510f0d 0x13e616989c90ae2) (w 0x129603184a5015d 0x13e418d820b0789 0x370c1fd85db0972 0x1b2c6e381a505e6))) (q (q (w 0x142c28887a90eb6 0x1b146d08cc30a1e 0x3364261814301c2 0x1f8c252849905a6) (w 0x371a0a1c063015e 0x255407086cb0d8a 0x368466c81430356 0x126403182d30986)) (q (w 0x1af428240638fc6 0xb5c17e81a91b4e 0xac4364414385ee 0x1242df82170f2a) (w 0x26fc22f84b9008a 0xb5433781430417 0xbdc57a81a90c22 0x198c1bb8da705fa)))) (q (q (q (w 0x12ac25684c509e6 0x2b420a1c4990fc6 0x184425386730876 0x1264178835305de) (w 0x12963f180e101d2 0xd4c362813f1b81 0x1f8c07080e90932 0x12942548af5027f)) (q (w 0x126433182f105de 0x10ec2df44a58286 0xddc66b84f98cea 0x131c30c45058f3a) (w 0x14d42f08d3a8bb7 0x330c28245f78c82 0x50c25384a50fc6 0x19d421d820a8dfb))) (q (q (w 0x82e24c8b2511de 0x1bf41a981a505e6 0x12642528da1094e 0x2bc031814301d2) (w 0x41425c46fd8fc6 0x107c376877388be 0x1f8c24c8cc3001a 0x2e3a006c0e101d2)) (q (w 0x14623bac4f30562 0x1de43ba83c51ade 0x12fc274875d0e62 0x61c5c3477589e6) (w 0x1ca412587050e7e 0x16fc11e87988e7f 0x2f243e8c6190f33 0xaf4158873f0c9a)))))) (q (q (q (q (q (w 0x11402482170ae2 0x117c23285170972 0x12646d087e30eea 0x19ba3bac4f309d2) (w 0x323ccc6190f32 0x4fc0d282f30eea 0x1bf425484bf09e6 0x2bc0a184a51b42)) (q (w 0x4fe24c8063156a 0x204c30c85bd0301 0x131c25c8ced0a62 0x38400689490832) (w 0x2c641a9812d01d2 0x126409f81ab101e 0x4b603180af0fc6 0x13cc6df87430971))) (q (q (w 0x12b426282f709d2 0x36842618ab50956 0x4fe24c82d319b2 0x37320a1c1df0ae1) (w 0x1b143658ab509d2 0xb4c66c813f01c2 0x60626187e30932 0x330c0c085050951)) (q (w 0x18c05787e3027e 0x4b424c82d319b2 0x276c14489c8827f 0xdfc365872903ae) (w 0x255417a80e106de 0x368466c813f0356 0x18c09682d30986 0x12e2031c7e30932)))) (q (q (q (w 0x1ba40828519193e 0x1c7453187310ef2 0x4b610a87e30eba 0xd240968523078d) (w 0xbc01482df069a 0x1cbc3a283e70006 0x10e426287e30eba 0x4b624c84ab095a)) (q (w 0xbc014871b14c5 0x33408289490dda 0x117c23284b90ad6 0x12b430a87e3025a) (w 0x1c445a0412d8932 0x1c00083531b62 0x12ac2568439025a 0x4443da412d8932))) (q (q (w 0x18c09680ae827f 0x12ac27588cc825b 0x21e469c87f10932 0x206c47a418191e2) (w 0x18c0c08862894b 0x10e45d8412d825a 0x220419e897c8303 0x1dbc5a88c01106a)) (q (w 0x141435c88d48a0b 0x21745af80ff1192 0x1f8c0c0845f0972 0x5fc0bd418189b6) (w 0x35bc5b3417b857a 0x12e415b8b7b0ad2 0x4145318219042a 0x1c74001802f0052))))) (q (q (q (q (w 0x1d7439886e9137e 0x18c3f181810a2e 0x2bc262812d1b42 0x126425584ad0872) (w 0xf9c3a687108303 0x1140248d250a0b 0x1bb6000845f0972 0x60437ec001137e)) (q (w 0x12ac25684c50872 0x2bc3f184991b42 0x2192096c12d00c6 0x13ac0a0818184a6) (w 0x142424c84ab09b6 0x2bc096851116be 0x30fc46a412d80c6 0x1eaa38dc4db1192))) (q (q (w 0x2abc08587438222 0x323c5518a1b0336 0x23f46c6863d05c2 0x5c43488df10fe) (w 0x209c25288788eeb 0x1c5446444a5802e 0x36c3ba83df0d72 0x126438d84a911aa)) (q (w 0x1c5606d87750a12 0xb43bac7e3137d 0x323c0d18352901b 0x236419e80c71b0a) (w 0x36c3f182491b42 0x253e31685528493 0x27544acc6270aa5 0xcf42e1810f0b3e)))) (q (q (q (w 0x18ec06d88c91032 0x25f6439801707be 0xd4c514c0df1afd 0x34e418687eb0346) (w 0x1f8c24c82e1067a 0x21cc466863b01b6 0x145c24c897d0952 0x2bc469885d0e2a)) (q (w 0x214a38ac12d00c6 0x14244bec86b02ae 0x34040f54a398a22 0x10cc296818310ca) (w 0x142424c8249101a 0x129c28585110a1e 0x60c5c441eb805a 0x21e440684330a5a))) (q (q (w 0x144428784a703d6 0x13ac0c041eb8a16 0x12640f584a909b6 0x2d7c51c85110a12) (w 0x2bc09687150a22 0x1a6430c412d80c6 0x7ae2c985528303 0x238447585350b86)) (q (w 0x11940a1863b0196 0x23345d8471588be 0x40456947158e2a 0xadc4798b7a9473) (w 0x1b3c01780290432 0x1bf43ae841f0f4e 0x8b451c8b070a2e 0x1c561ef87150742))))))) (q (q (q (q (q (q (w 0x60616d81811471 0x8541fd83190971 0x1864367802f0052 0x145c24c81990302) (w 0xbc014821491e7 0x2172534cc750d9e 0x10e426d84c50e2a 0x1f8c24c84ab095a)) (q (w 0x11c692471591a6 0x12e253dc1dd008f 0x1b0408181dd008e 0x77c1fd40478e16) (w 0x29ec53487511547 0x169c1f387130e8a 0xb43f18415083a 0x18544d286b2883b))) (q (q (w 0x77c0a1856f0baa 0x3140818ad08adf 0x126420a841d0972 0xb403180af0fc6) (w 0x31d455184b8883b 0x11c3ab80070202 0x107428c87790efa 0x18c05787e30932)) (q (w 0x314568441d805a 0x104c22f86ed0972 0x1f8c24c802d083a 0x2bc031812d0e2a) (w 0x126438d84a8883b 0x28e461e441d883a 0x16bc34f471b8742 0xac415b8d2f11ee)))) (q (q (q (w 0x32fc36286cb028a 0x11c3d0871b0206 0x145c3f18499005a 0x23de11683a11472) (w 0x1e846c582b70e41 0x16ac51485dd18ee 0x339c16c81dd03ae 0xe843f1831f0646)) (q (w 0x52c0a383c6934b 0x1c0c0c383c68297 0x1864328824b0e6e 0xc646d087a3047a) (w 0x85415882b7057a 0x32fc012802b1b16 0x23dc25489a50296 0x145c1d08a39045a))) (q (q (w 0x194638a87e30932 0x4b4328841d11a5 0x7aa20ec0af00c6 0x5c12e41eb8a6a) (w 0x194600b869284bb 0x2752349c0170f89 0x5c4e54703802e 0x1e8e00b8a108e2b)) (q (w 0x25d23e2c0171265 0x5c4c24933802e 0x261600b89b692eb 0x2aba4dbc017157d) (w 0x5c44849cb802e 0xeb600b83ac9123 0x9d200ac0170029 0x5c00d4275802e))))) (q (q (q (q (w 0x7e00b801e8037 0x2ea240dc0171035 0x5c40f49d5802e 0x284600b8bda903f) (w 0x2ffa53dc0171991 0x5c4194aa3802e 0x2abe00b8ca29067 0x9f255cc0171741)) (q (w 0x5c69a427d802e 0x281e00b8a06957f 0x107200bc01713b9 0x1bda4eec2090cc6) (w 0x2d3c07546f785b2 0x354c20f4ad398ea 0x1f8c63b86cf0306 0xefc0184b07805a))) (q (q (w 0x12e419184330a5a 0x2c1c08181dd0dfa 0x18c24c80470ea6 0x143c331812d0fc6) (w 0x277410480af0a16 0x1862585c02d094e 0xe6c52883d50f12 0x4040638a390972)) (q (w 0x4b424c8b0b000e 0x142c288850f0cc6 0xf5610480af13ba 0x23d447186411629) (w 0xf2c18a86188f13 0x294661c8b7b0caa 0x1b9c0cc8d1f15a6 0x148c273844f0eba)))) (q (q (q (w 0x12641ea84a909d6 0x142c28787e300c6 0x4b44ee85110f12 0x82405785090cc6) (w 0x347c5288a6887ab 0x113c3ae86fd0332 0x12ac256852309ce 0x18c24c878907aa)) (q (w 0x198c09685090fc6 0x2bc28585110a1e 0x2b421eac9dd0412 0x60c254852d0866) (w 0x1f8c5a78c7709d6 0x12b427389b894a3 0x31d453f8a510956 0x4b44ee83d503be))) (q (q (w 0x1f8c03184990cc6 0x2bdc47843d58412 0x1b8c38781ba9373 0x294613581ba93bb) (w 0x1c9a09fc10b027d 0x1c3c12386190692 0x359c4778a510e12 0x4b457b880d098e)) (q (w 0xd4c003802d094e 0x82405780630dda 0x91c30c43498932 0x313c1f380c70e8a) (w 0x2bc24c880d098e 0xb4104812d0fc6 0x92443c42478692 0x36e4221424990c6)))))) (q (q (q (q (q (w 0x9240578349048e 0x12641048063005a 0x1240228d24848f 0x324c01883498972) (w 0xfec25c444386a6 0x1d5c2218db90e4f 0x14643bc877d0e16 0x104c20a843b13be)) (q (w 0x18c0578499048e 0xb42538209025a 0x20d42fb8820848f 0xd22221c19d103a) (w 0x1b8c397870f08be 0x407582490dbe 0x32021a4c7e3000e 0x36e425c875788be))) (q (q (w 0x1b343b94a7f8fc6 0x298c38b871d0e62 0x29fc00180250056 0x1eaa3b9c3490fc6) (w 0x34bc34f4a7f8212 0x186463b83151b16 0x8f40ee87a70302 0x37043738ad30eba)) (q (w 0x361c32484f709e6 0x12fc3f180630932 0x2be20c0c209015e 0x1c3c64943158c9a) (w 0x31dc371835303c2 0x1f8c031849901d6 0x36e425c41e18412 0x1b8e209845f0dda)))) (q (q (q (w 0x29a43aa81df11e5 0x361c6e0875d0dfa 0x14543f180630932 0x192410480af0a2e) (w 0x24843fc46ed89e6 0x76c018470f8fc2 0x1b4c390875111e7 0x36e403484b90daa)) (q (w 0x2be61a982130432 0x1a425c88f3042d 0x1b940758007018a 0x1c443a886c90db2) (w 0xf0457c81bb0e12 0x19d40c1818506f6 0x2034219843b0a5a 0x2bc285850f00c6))) (q (q (w 0x13a459283d51372 0x126463f802d0412 0x2c1c60b820a8db3 0x18c06f818306fa) (w 0x2bc285850f0fc6 0xf5410484e91372 0x82e24c8c7f005a 0x2c1a479cd4903c1)) (q (w 0x2be651c832303ba 0x19d218bc50b062d 0x10cc21d852d077a 0x82c65f8af9062e) (w 0x31fc4dc802d0db2 0x1264287850b09d2 0xf543f18063015e 0x1bf4568420b8412))))) (q (q (q (q (w 0x12a447786750876 0x39427b837d0492 0x18c057849901be 0x84a18bc2090fc6) (w 0xdec39081bb03b6 0x10ec3858b7b0cea 0x14645d887790efe 0x1f8c03180af048e)) (q (w 0x12a40168b250416 0x3aa36cc4990412 0x1c2e003835313ba 0x1cac52882b10425) (w 0x18642d385670e26 0x3140638cdd0972 0x78420a84c71ace 0x18c05782470db2))) (q (q (w 0x2c9418b820b0fc6 0x126410484a9005a 0x1264254802d0dc6 0x91e1048063015e) (w 0x169e25c845f1761 0x1f8c03184991a56 0x82405784bf0416 0x1e3437446d989e6)) (q (w 0x117c25c86e3820a 0x362c15882b71832 0x13cc1a486d90006 0x2bc24c8247097e) (w 0x82c10487e300c6 0xcf44e34247862e 0x21e457a863d05a2 0x91c4318da111b2)))) (q (q (q (w 0x8241ea80630932 0xc6c109424781b6 0x1c245bd8a51028a 0x117c35e86cb0972) (w 0x1de4308851919b2 0x11c47786710cea 0x39427b8afd06fa 0x18c057849901be)) (q (w 0x91c10582090fc6 0x8f42ed8518808f 0x75c12587250efa 0x1c2c63b80c718ea) (w 0x1f8c65f84b908be 0x19d421d8bb08497 0x82c125837b11de 0x12e422f88f3164a))) (q (q (w 0x18c254802d197e 0x126412387e3008e 0x169a125c209015e 0x1f8c0318499197e) (w 0x12fc02382470416 0x92c2798209015e 0x1c9411e86188bb7 0x2dea11ec36d0cd2)) (q (w 0xf1c32681870e0a 0xc6418d823d0f32 0x306422f84b9047b 0xac415b82bd03be) (w 0x13cc2ed8d8b169e 0x2bc24c80470496 0x91c10582090fc6 0x84a023c20b119a))))))))) (q (q (q (q (q (q (q (q (w 0x35bc15e837b0a0e 0x2adc03483a3073a 0x18642b385651a4a 0x78469580c70972) (w 0x1dcc28b875d0692 0x145418b86491aee 0x1b6c389849900c6 0x2bc3f180471b0e)) (q (w 0xadc60c41e18412 0x12a40f08d8b0562 0x82c3f18499101a 0x35dc05785170a2a) (w 0xc5c10480470c92 0x2adc1dd8d8a83c3 0x7842d5824915ea 0x8241ea80630932))) (q (q (w 0x16ac0c041e1808e 0x23dc116869f0952 0x145c32481e10742 0x18c0578499008e) (w 0x36c40cc40478412 0x1d220c0c6690c32 0x3340c0857103b6 0x117c23284b91292)) (q (w 0xdb43f186fd1762 0xaf439f418186f6 0x14140dd41e18562 0xa3464b41bb8426) (w 0x19340f083c50376 0x61c1e641bb8f32 0x18345f0866e83c3 0xf9a0ddc1bb0ad6)))) (q (q (q (w 0xf141d4873d0e8e 0x6ec11f823b056e 0x119425c8949019a 0x1f8c37e8bb108be) (w 0x131425680630302 0x13cc5358a87015e 0x82424c80470956 0xac415b86e28303)) (q (w 0xa457982190972 0x29ac5438003005e 0x12ac27984ad0dfa 0x2bc0318047098a) (w 0x6ee24c82090fc6 0x6ec0c08517137d 0x2bc26284ad0fc6 0x126402384ab09e6))) (q (q (w 0xd9c5fd41818412 0x1fc4168863d067a 0x368446c887915ea 0x18c24c818110c6) (w 0x8240238a6b07aa 0x6ee1cf87288303 0x40403186fd1a79 0x1bb45d8845f0972)) (q (w 0x13cc54384c5095a 0x2bc3f180470956 0x82e0c084990412 0xac415b82bd0479) (w 0xbc0148219042a 0x119425c81430416 0x12b43768bb108be 0x13cc5358a87098a))))) (q (q (q (q (w 0x11c0c084990956 0x233410487e3015e 0x2c1a014c047150e 0x12a421980df0dfa) (w 0x60c275852d0956 0x23c43f180630932 0x1074057850b0a1e 0x11e1ea82090052)) (q (w 0x12e447483f1152d 0x12a40168cbf11e6 0x1f8c03184990956 0x144447e88df025a) (w 0xf5410480af083a 0x23a20a1c0470052 0x237c0ea81df0bee 0x1bf4534418191fa))) (q (q (w 0x1b9c0c08ad3095a 0x11c0a184e7089e 0x107428785110a16 0xf54014812d11e2) (w 0x1f8c03180af0932 0x11425c40298412 0x2cb41094047842e 0x3204377812d97fa)) (q (w 0xd4c69584b908be 0x19d432685450b7a 0x18c05788ef0ce2 0xf8c40782090fc6) (w 0x50e01484990952 0xd4c30c80c718ed 0x131c6b385450a76 0xa3455b41818fc6)))) (q (q (q (w 0x192458182130522 0x355c2988a628417 0x3ac00080250056 0xb740968728847b) (w 0x152433285bd0c32 0x199456e412d8a62 0xa543568068847f 0x1c0ed8aa9042e)) (q (w 0xdec07582570e56 0x50c36b86e116f6 0x107c3ae8b2507c6 0x13a463f8a871a5a) (w 0x2bc24c850f0a16 0xa440787e300c6 0x3142d341db8412 0x76402342478fc6))) (q (q (w 0x1cbc3648b7b08be 0x3ac63b86df0dca 0x2b744ef40478fc6 0x11c06382470c92) (w 0x50c1f1837b0302 0x126448d84a9164a 0xa44078063015e 0x1d020a1c1db0412)) (q (w 0x76c104818180c6 0x4b429e854683b3 0x1c6411e41db8a62 0x4b4640423d8dc2) (w 0x19ba096c0070eba 0x12e4066823f13a6 0x4b6324820b025a 0xb740668a7d0851)))))) (q (q (q (q (q (w 0x14fc6b786190d3e 0x192424c812d034e 0xa440785170eba 0x8243f180af097e) (w 0x76c640412d800e 0x12b406280c70972 0x1d7424c8007025a 0x12fc014880f0a2e)) (q (w 0x2bc3f181d90286 0xdb4391412d8412 0x14fc2a286190cde 0x12b41f186c506a6) (w 0x19243b0812d047a 0x50c25f81d90a2e 0x1f8c03180af0932 0x4b61048029101e))) (q (q (w 0x514109828d0e49 0x16f41a982b30d8a 0x19d406f80e50a8a 0xdf457e8a6b0952) (w 0x1f8c24c812d09ee 0x2a143f8412d8052 0xcf40d184f706ce 0x21e458c8af715ea)) (q (w 0x824031812d10c6 0x2ec2096c6630052 0x77c3ab41d99976 0x1c0808c750972) (w 0x4b440787e30932 0x82405784bf0052 0x12640ec812883b7 0x203c10487e3015e)))) (q (q (q (w 0x364a094c029025a 0x16f418a820b8566 0x8f63f186c50a76 0x82e3f186c50415) (w 0x82c30683830ce5 0xd4c11e83710a92 0x37c072837d16c2 0x126425584a90286)) (q (w 0x8f20a1c029025a 0x82a11ec54506a6 0x1834337836d06f6 0xa5a105c3530a92) (w 0x119c23281d7073e 0x1b2c6e0872516f6 0x1c6c2d3423f8d8a 0x14fc18a823f0206))) (q (q (w 0xf8c11e820b034e 0x4b440787e30932 0x2bc25f84e90052 0x82e0a181db0412) (w 0x1bfc37a8d6b0e41 0x12e418d83c7030e 0xac415e812908be 0x14c463b825b169e)) (q (w 0x18c2a583530c2a 0x2bc25f84e90fc6 0x12b40ed84f70412 0x199409684990416) (w 0x50c33580290b7a 0x14f416c80468253 0x18c2de81290056 0x82405784bf101e))))) (q (q (q (q (w 0x12b40a181db09ee 0xa409684990416 0xdb41bd80468253 0x12b40948a0f161a) (w 0x12fc27b81db0416 0x18c05784990286 0x11e014880f0412 0x4a657b84e91199)) (q (w 0x29343934047808e 0x1ca2096c0070202 0xc8c0d380310512 0xd4c6ac84b905b2) (w 0x1b140818cd903ba 0x34b43ae8755025a 0x2932018c50f0a16 0x2e9c6ac85b51aae))) (q (q (w 0xa43f184990a62 0x21945c0870e825b 0x14c464a86188287 0x12e406387391902) (w 0x1f8c3ae8db9160e 0x19541b58c9883b7 0x1c8c1a68b948417 0x14fc0c1820b0c32)) (q (w 0x76c003835301d6 0xf84696875d0dc2 0x126425584a907c6 0x11c01487e300c6) (w 0x2bc28585110a1e 0x50c4be41db8412 0x2d7c0ed84db09d6 0x1444023850900c6)))) (q (q (q (w 0xc20a1c209015e 0x126425483e307c2 0x82401487e3015e 0xf8c01841db8286) (w 0x8243f180af0932 0x76c27381430052 0x96c5878b0c8417 0x1e6c10584ad0062)) (q (w 0x50c0ed84e70eba 0x2bc24c850f0a16 0x82402380290fc6 0x5400f87b08063) (w 0x82401881808287 0x4940c687ca8303 0x43c3f581d102f6 0x21cc1708d39067a))) (q (q (w 0x14e40e8c63b0412 0x12a41f085170eba 0x60446987e30a2a 0xa424c84ab01b6) (w 0x82405780470062 0xc4104806310ba 0xc402388d283b7 0x9742e586908417)) (q (w 0xec41d584d7130a 0x63404f817902e6 0x3cc07d87cb0f6a 0x13d43ae81d102f6) (w 0x206469c810f0fd6 0x1f8c31d84db10e6 0xc401485390a12 0x2bc28b81db097e))))))) (q (q (q (q (q (q (w 0x217410581810412 0x5ee018820900c6 0x1f120c0c01f0f55 0x232c0e8c6b91706) (w 0x5ec0578509025a 0x18c42e88190416 0x76e01888d50412 0x77c6ac8c7518ed)) (q (w 0x17b4589423d8fc6 0x8f44658641047f 0x1fac5c084ff1a2e 0xf0c2b7423d90ba) (w 0x261446582851ab2 0x2e0c5ad82478f8a 0x235440c87e30d72 0x2e0c12389408493))) (q (q (w 0x92428184510d72 0x12f411e813d01be 0x235431d81db0832 0x1f8c031881910ba) (w 0x5ec01880af0a12 0x12a41f184ab0416 0x76e01484990412 0x5400f801b0f65)) (q (w 0x206428481d0847b 0xc442e88cb11aa 0x76c25f812d00c6 0x824057817b0416) (w 0xf846a1871a825b 0x145401487e307c6 0xe8451c80af0a2e 0x7460bd8209025a)))) (q (q (q (w 0x230465f802b166d 0x12a425689a50296 0xe841168a3903a2 0x5ec09685150a2e) (w 0x18c05784990062 0x11c01482090fc6 0x1e2441584a48063 0x16ac01480af0a12)) (q (w 0x23c4104806310c6 0x2332014c0470062 0xc401480478a22 0x1b12014c209015e) (w 0x12e407280df07ee 0x126440784ab0ec2 0x18e1f884b88063 0x330c057c2d319b1))) (q (q (w 0x168431e8c04825b 0x171c2aa417b838a 0x76e2d081c103a3 0x155a105ccd71a1d) (w 0x91e2d081c10b8e 0xc1c54c83671011 0x5a124c1c50c7a 0x92e0878017876a)) (q (w 0xed449b86310d61 0x5e212bc643021e 0xed449b8c551816 0x96e321835d021e) (w 0xace20984150a31 0xb9408681c30f59 0xb761858c8d060e 0x309a18acbd3136d))))) (q (q (q (q (w 0xd264c28317876e 0x2e0c18a862b0616 0x9721a6c63b0cae 0x31444db435d876e) (w 0xc2c183862b037a 0x186c4a643718c76 0x4b624c812c8753 0xf2c36281031639)) (q (w 0x1ca21e1c39f1472 0xf0c1eacb25182e 0x107642788390833 0x21dc33a85b91421) (w 0x36e4075876306fa 0x10441f884b9018a 0x21d404385a5131e 0xb41ef849910fe))) (q (q (w 0x3140818b068853 0x169420883f10972 0x10740bd8429010e 0xb41ef80db0932) (w 0x3302214c6e105da 0x248421444679656 0x10cc2928d2d0eba 0x143c28480290902)) (q (w 0x12a4582891b0a16 0x2c043cb44298932 0x333c5578109021a 0x12963fe87dd0f7e) (w 0x135e04085a5168d 0x19d227ac3df0f86 0x203430c86550b7a 0xef40f485670e52)))) (q (q (q (w 0x28e463a839f0736 0x1c64075800705b6 0x143c696875d0dc2 0x141e0c1802d0a16) (w 0xf7c1f084d70f99 0x141c49084f489af 0x3fc25c83f109ae 0x614252817b191a)) (q (w 0x10a4296817d0306 0x2c1406d802905da 0x246c24c84a907be 0x12962a281b88853) (w 0x34b417a8cd70e1a 0x19d4338843b0c22 0x151e427883706ee 0xf541e68289078d))) (q (q (w 0x21fc2d3c3770adf 0xf5443445db90a6 0x2c142ed812d0786 0x246c24c84a9005a) (w 0x7d45fb886087ab 0x62449a8a0103aa 0x21a412d810f076a 0x62412d45db8c86)) (q (w 0x176c39685a70fee 0x34b420f875d07aa 0x143c28484330a4a 0xb42a380db0a16) (w 0x12642548b051236 0x2c043d8466b8052 0x330c5b582cd0086 0x19ce42987c30fc2)))))) (q (q (q (q (q (w 0x141e65f85070971 0x107c33986d7825a 0xb4582850b0a1e 0x60c0be84990952) (w 0x31bc43f4673830a 0xef448946d990a6 0x32fc36dcd770cea 0x10ec0168b0510d2)) (q (w 0xf62371c4990952 0x2dac166815100f2 0x21c24a898f0822 0x237c3fb87d50b42) (w 0x10ec36c86e318de 0x151c1ef867307c2 0x12642548b05005a 0x96c0c2818302fa))) (q (q (w 0x151c335852d02fa 0x36c28480290852 0x1264254802d160a 0x60c28341519236) (w 0x34b43ae841d0a0f 0x1076016850b0a1e 0x60c1de8cbf1225 0x10ec6bb852d0cea)) (q (w 0x25bc427841d0866 0x2c141768341067a 0x107624c84a9005a 0x335c17a85450b7d) (w 0x1b641bb86710c22 0x1b5c19f896f19f6 0x1d743cd83d50306 0x142c2878d2d083e)))) (q (q (q (w 0xb420e8547067e 0x12642548b051236 0x293c50343d58052 0x100432085e10bee) (w 0x91c0438495059a 0x31bc46f87d50b42 0x5f40c181850dc6 0x10cc21d852d0db2)) (q (w 0x151c19f83d507c2 0x14240148151083a 0x12a401683df160a 0x10620a8c91b0932) (w 0x92443a45078a0e 0x10ec36d46d790fe 0x237a36dc4990952 0x184417a46ed82f6))) (q (q (w 0xb433985468deb 0x19ce24c84a9160a 0x36b41cf839b1855 0x3fc25c89190642) (w 0xb4c63787d518aa 0x1b6437180e1015e 0x60c0c286730876 0x36c287866b0a5a)) (q (w 0x246c01684290a8e 0xa424c84a9160a 0x10a60a8850904ae 0x19ae48d80290839) (w 0x19ce30485e10801 0x2042d182cd092a 0x1b8c63787d511be 0x1b640be8183030a))))) (q (q (q (q (w 0xf84219843b0a5a 0xa4335854707aa 0x12a401683df160a 0x10a40a8891b0932) (w 0x34b43ae850682a3 0xf56016850b0a1e 0xf541f0824911c1 0x2c1406d82ed083a)) (q (w 0x214424c84a907be 0x2d4c637424991fa 0x2204124886b025a 0x246c014815111fa) (w 0x142c58284990952 0x1d8c58341518a1e 0x23ac3fc80df0062 0x23846468c890312))) (q (q (w 0x10a44288c9d021e 0xbb4170833d16be 0x12a448d80db0052 0x143c2858b050932) (w 0x1f5a018c1510626 0x43c2d38c55030a 0x36c21488fd10d6 0xb4018854702a2)) (q (w 0x12642548b051236 0x10ec63742498052 0x92447e886b0eba 0xc42a3833f0852) (w 0x12a4582802d02a2 0x1264287850b1236 0x169420840318052 0x92654c8c4c82a3)))) (q (q (q (w 0x32321eac0291085 0x15bc1ea841d82fa 0x32fc081837d0d96 0x117c25c80ff018a) (w 0x12a401680db05da 0xc8a214c91b0932 0x1b7c02686c9073e 0x902283c0eb18ee)) (q (w 0x14ec2b385478e56 0x28e463a8619073e 0x32fc25c8507018e 0x359c4778cdd06fa) (w 0x21cc2148bb1098e 0xbb43f18031164a 0x246c24c84a9005a 0x1062214c03111a6))) (q (q (w 0x146436d877b0efe 0xb433a837d197e 0x12a421d84150826 0x1b5c37684198932) (w 0xf7c06d82ed0fc6 0x141e24c84a907c2 0x141c42784191071 0xa421482ed0fc6)) (q (w 0x210a214c91b0062 0x10a401880290682 0x5400d81808853 0x15ac2cb88768303) (w 0x21d422f84650aae 0xbd40d185451762 0x19c447786110c1a 0x214c36c83770b72)))))))) (q (q (q (q (w 0x1f8c01880291072 0x126421484a907be 0xbd42a28d0e8a0f 0xb4c637837719ae) (w 0x12a425580e1015e 0x141c42e856f8932 0x10a43f180310052 0x1b6463784188a0f)) (q (w 0x1f8c01885070876 0x126421484a90956 0x343c13083c48833 0x159c0f4442985ea) (w 0xc7c190839f0a0f 0xdcc39445a78966 0x1064469466b86d2 0xdf43ee44198062))) (q (q (w 0x1b6649088508daf 0x106418980311749 0x1b8e37a86708db7 0x31bc1bb86ed8a8a) (w 0x165442346fd90ba 0x11940d1856b0aae 0x18345d882f508be 0x10ec33888ef0c22)) (q (w 0x211463783770b72 0x1bf41ef8b05106e 0xc424c84a90db6 0x176c43547058052) (w 0x246c06d86db0a12 0x106620c8705067e 0x335c17a85050371 0xddc21d86710c22)))) (w 0x1b6c37e841918de 0x126448d84a9005a 0x20cc0310052 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1182075622925584638699248678375628351238979588),(4,4685909891720273322016),(5,5132068659290048619850567758028882),(6,17614197995917986568899581996653780998),(10,119860593524869),(11,77075810226505036154028182),(13,119860593524871),(15,119860593524883),(16,702641815212294172),(20,544992735355641897),(24,41873237750448439985584822679629389909),(25,6789194545579405975685),(26,69827377856572),(31,604186074354943536044875022504),(35,69826169790551),(44,76774980796214072717869191),(49,109407246106646),(58,468429893160902701),(60,7674638256169058181253),(68,27808430067862573416587269),(77,4219246330294658346999938901147780),(87,391858251249393671),(91,53199119357155448965939336),(93,8781695141208258961583),(101,1148557007965159520),(119,468430992672546863),(145,9445872498499262349366),(148,8389484629),(150,123615875171906914477318165),(154,9224371956933029240979),(157,572025878663045180),(159,100615448461408),(160,8117378109642684268596),(161,8043708269823003770934),(162,34088081924117),(165,51131451678741),(166,906210193720700407676339077161),(168,936857587298934920),(171,140204712902839),(178,7564052382712339865754),(179,7564052382712138514580),(189,8449491592453157101716),(192,1135026966690889852),(200,1108012515215138985),(201,9224227824150620070045),(202,114905475432480),(203,26297162090371741957390355),(204,222108194734179),(215,28413151353713248478396437),(219,1842030525804879918),(220,10773348923201055662084),(221,14905446627756328017964),(231,810742502202318980),(232,9003056068993060544676),(233,1026919682631049348),(236,17614218290707897049534109230584750124),(237,1099004218327802025),(240,10625756965009499586576),(243,10846928735012546469894),(244,10847144907794660253702),(245,1099008066954502340),(252,572017632124526614),(256,819750800968704134),(257,21104030009139818081447655068085469228),(258,1035923583082487942),(259,1035927981531652230),(261,20771215902900592399545999120702521350),(262,119989097627488584571437060),(272,454896551270432809),(273,572010485164728400),(275,50583374045252),(277,1107986675685277862),(278,4685941425714160394281),(286,1035947774888738918),(287,9408979023553030242511),(288,224307217989731),(291,125907236135081),(292,604183957406390950413750010004),(293,9408668240540165546146),(297,9408979010358151512118),(299,1153061707239063735),(301,77077212183564285021257876),(302,102266259734690),(314,633901773675207329297907171490),(318,549711874340253388804092772500),(320,8744747577974843482260),(321,76471494859125663271723153),(327,30239925592079),(329,1319612968828518444),(345,1576329145255452749),(348,139103590449316),(349,9224218816401341038746),(351,279256165937225769),(366,5152336210892998292207900950691966),(367,14905230450026009223186),(383,4685941425713019543593),(387,846777897163456660),(392,828761848849604741),(394,77380661420849020724936866),(395,140754602934447),(407,855785096552431766),(408,30830597092504843537399812),(411,9076653868811761819798),(419,69825297096763),(420,77380661434346623252996258),(421,15053110685878018875453),(422,633902378470167534939766276244),(423,1270064577169817627),(425,3837314625581896466439),(430,1148522920823586978),(432,9076897086833086128283),(433,311992929939422362203222278210),(440,42540468506031001307075497059574628500),(450,5132053815797784654234914101256263),(468,1112492474403037332),(470,9408879910273145970824),(481,119989097627488586182164484),(490,6198651001502368981077),(491,887298196832829572),(492,896305396087570564),(493,14631461010),(494,124804368744580),(498,1459212463857246212),(499,1459221259950268420),(503,125358017388676),(506,101167352037439),(508,1468220762757849094),(509,1468229558850871302),(512,574473699137772625688639185032),(515,77380034150459880301207719),(517,140204712976574),(518,212945636320753039272520499204),(519,7748456756011550802067),(524,41873237760356493845509921230457331797),(526,815244451354148897),(527,15053020595190753755202),(528,923326993851793540),(529,16913244316),(530,29319919527919615060901909),(531,932334193106534532),(532,2028404387190916764624879892971526),(533,986377388634980484),(534,468412297619251205),(535,119860593524899),(545,89618654216292),(548,1153052362061488304),(551,123314344747336099095494722),(563,727940178971584252433408524311),(564,38387453479846891496267846),(565,563003285842878496),(568,1153051262549876912),(569,9371842310234642235534),(571,1153061709319823582),(578,563003284902903825),(587,626473226745202394264494555204),(594,88255606532848564664836100),(600,9334876759545986842757),(609,382836208453361669),(610,52232909922324),(614,74357940935342691024781490),(617,139652943691931),(619,68916077389842123378434064),(626,119687567306487366009823269),(634,7305730401234527371280),(636,110016861721360227189096492),(643,88859700516782703827542022),(653,936835043887792261),(656,815244452025311382),(665,544992186539229222),(667,15436906723),(670,37782953708079925550268453),(675,32040297805993102333558828),(680,463918595878076423),(683,1062977070777794724),(686,131401304367238),(695,309512818325312516277162909736),(697,14610298722576773791788),(701,1071984270166769830),(703,125906229469331),(723,5963273564316567879037003734777862),(728,1148545463832322246),(729,17614299425298978765985462970919084038),(730,3837377684775725842509),(731,262474724200294771623815618598),(735,1639370194458083372),(736,1639378441399271468),(750,1648378493358686254),(751,1648386740299874350),(763,140203236565158),(793,2150175606465360032561454028734468),(808,5192928284428129117191315299475606),(810,14905536733288342437946),(819,3173137230899041058820),(821,1819512527668027438),(825,5192928278080235438456144915472520),(839,1153060608667254972),(841,8523251547150365327510),(845,752167665607172197),(850,38387453524891684802445374),(853,68726725238869),(854,53330475032593),(857,1153061708313116862),(858,125355601207437),(862,1751936540138848260),(863,436895898602283028),(864,1769950938648330244),(865,230282539526695494737429979142),(866,1787965337157812228),(867,8191210155471317213334),(868,1751958533056086060),(869,1823994134176776196),(870,3318039),(871,1842008532686258180),(872,7748447747163028619411),(875,756690507694317608),(876,824258248886435880),(880,3252501),(881,563000534983155748),(882,3318037),(883,3350805),(885,3252503),(886,37782953708079374922121269),(887,262470492037476332793191841836),(888,3350807),(889,3186971),(890,67623992074276),(891,441397847418920998),(892,3318043),(893,3350811),(897,609140250592629665003625169044),(899,3350817),(902,3252517),(903,815237302917185564),(906,1139514621251829917),(908,3252519),(911,3350823),(912,1769972931565568044),(914,1783483730447679532),(916,1819512527466643500),(917,1842030525603495980),(918,53332018634781),(919,14352044320389790793794),(920,14499618272979467206722),(921,14794766178158820032578),(922,1153061709319823535),(923,307041168527758110209454997532),(925,9408884439714383839398),(928,69275675443252),(929,9297983254904349687932),(933,1148557008570138820),(934,3318085),(936,3187015),(940,3318087),(942,14942340130748496445506),(943,544996034964398118),(944,14610298737421724516418),(945,544992186538844167),(946,1148544913740587177),(947,1153060608197230779),(948,32039854998555396720312336),(949,3318097),(951,1153061709319807196),(954,32040223973969267557703684),(959,3318111),(960,2535563670948496279326199804018734),(962,14757962780698666025018),(963,15053110685878018850874),(965,572025879535558743),(971,756685010740740136),(975,1026900988382969956),(977,851279847053607069),(978,80273342496852),(981,1134987379439861884),(982,1143994578694602878),(983,80273342496854),(984,819735405523927094),(985,1035908187637710950),(986,80273342496864),(987,810728206269186100),(989,1153061707910340784),(990,657604719426961424),(994,9445881510652762488994),(1000,302090316577803481804960055340),(1004,1148557008569802909),(1009,67),(1010,3984965149811403989012),(1017,631424986976067851716553605270),(1021,1040432680737775752),(1023,15053034108739421585474),(1025,8449455565305607004329),(1027,9076653871010986516646),(1030,32040223973969267557703701),(1031,563007134804648013),(1033,544994935452770340),(1035,68726255427661),(1037,9408979010355669147810),(1039,77380587633839737786450082),(1041,563003285440184340),(1042,9335097462319832539309),(1044,3837377668281373466665),(1045,495452590638030889),(1047,463926291520102436),(1049,633901773380108981306104496285),(1054,2150098844208105591415719610859524),(1061,441403896880578610),(1067,2150098844208105591415721020260358),(1078,119860593524856),(1085,572025878461669447),(1090,100615448461432),(1092,8560329705973257527462),(1094,8560329705973257527465),(1096,77075810226508334890238102),(1097,29140279623709),(1099,572025877991931983),(1100,17282012711237326575327518455906025508),(1102,80273342496888),(1104,9445881513402213130416),(1106,9445881513402145570985),(1112,4464575992130507022343),(1120,2515281263158786803703400460992540),(1127,12839492374438441771036),(1133,98531217857769513719308294),(1138,140204712976567),(1143,68725584339004),(1151,463924093772251215),(1152,6936804533563372576901),(1153,69827377741886),(1154,51682885672982),(1155,6383316631413488566420),(1156,468429892288651341),(1157,69825297276990),(1158,8523332619641111781512),(1159,108313439240333),(1160,1071984270166614182),(1161,67624126308374),(1162,69825297047574),(1163,51682885394454),(1164,34088551882774),(1165,50583374045204),(1166,6936791011218812985484),(1167,10134519892),(1168,17114259637),(1169,1067452076055625780),(1170,130300450209876),(1171,134702322122872),(1172,495453140528439366),(1173,51682885673030),(1174,9408695258289840373902),(1175,1135011022027194523),(1176,101716973256744),(1177,105015844151461),(1178,1148519072331514006),(1179,1148519072331612310),(1180,9335151507164830122180),(1181,2287666511357753499685),(1182,6936804533563641110676),(1183,101712879058984),(1184,9445881522748867313852),(1185,722988418740655753939327975428),(1186,69827176415287),(1187,1026887242541228128),(1188,2435213424755130548228),(1189,855770251199168654),(1191,9261364533069216522436),(1192,68723436593188),(1193,980480551227332701892322541600),(1194,30240126828564),(1195,1153060608197492924),(1196,9113790580479540109508),(1197,139104663568436),(1198,9002857885867424587923),(1199,828762948495548566),(1200,7010591510957722353799),(1201,59848580340445931772117127),(1202,68725181653069),(1203,9445872513898734067869),(1204,17614380569782094230370428678681182212),(1205,31435797989182994966487072),(1206,81919253839900),(1207,101708449873960),(1208,833251696594714652),(1209,1842001935952134150),(1210,1148522920622260386),(1211,101712006660136),(1212,101716167950390),(1213,1153060606586618013),(1215,8781695141206178586793),(1216,9334881264245931221140),(1217,7010591510958125162646),(1218,1139514621721690274),(1219,1044936279962443912),(1220,1153060607592603709),(1221,47834460618772),(1222,69825498669118),(1223,101166412488840),(1224,8560118007651766681736),(1225,9408668240540568174742),(1226,382843355748802580),(1227,1040432680804884615),(1228,10134519894),(1229,563017030140600349),(1230,32989040254996),(1231,69827377725500),(1232,69822679760934),(1233,68725651243059),(1235,13540387581146570522690),(1236,274854729019115366590001463342),(1237,34088820334630),(1238,68727664844845),(1239,4685936918815998140457),(1240,9445881522749001547998),(1241,262468981064678267941168398340),(1242,91813382119477),(1244,16912310364),(1245,436900846270783557),(1246,32989040255012),(1247,262473514794756239832709087236),(1248,572010484829143110),(1249,53332488618001),(1250,76473561146694288360972484),(1252,34088551882790),(1253,77075810226509984157679766),(1254,468430991934283783),(1255,76774980719648480066453646),(1256,77078097897519443577553043),(1258,42540427923887284169272374888295268514),(1259,75566866777478066511241399),(1260,604186074354943536038968729682),(1261,3837377660034230853670),(1263,69827377856604),(1264,69822679785510),(1265,414377900465627165),(1266,436895898602479645),(1267,77380034150464824210858076),(1268,90713266470932),(1269,68723033915412),(1270,77380034150470326601253037),(1271,105014568083509),(1272,833265998501306502),(1273,1148555905367113890),(1274,68723033899040),(1275,114905475416096),(1276,69827377725493),(1277,572010484829167686),(1278,38387896255756103330676780),(1279,563017029335531597),(1281,81919790981188),(1282,9002857885867559002276),(1283,1040433780048076967),(1284,9003056068993059692581),(1285,67623992074260),(1286,68726725247027),(1287,4612172464368527114300),(1289,68725651431484),(1290,563000536661000252),(1291,1148538865957093533),(1292,436895897662758932),(1293,9002839869819446468756),(1294,9224227824150620029085),(1295,9335097462319832473764),(1296,108307600261140),(1297,69825297104947),(1298,572008833883758630),(1299,76168082578372321199407124),(1300,262471398990104467994314973190),(1301,436896998315434013),(1302,436900846605959197),(1303,609126650398519927660924878935),(1304,1035953266741813289),(1305,8275485592107166052579144664465474),(1306,1148553160883396798),(1307,68727664812061),(1308,47832917008403),(1309,9224227824150620070042),(1310,9445881522749001547966),(1311,47834460635158),(1312,30240126844950),(1313,572010485164728352),(1314,68727664902197),(1315,563000534983155732),(1316,572025878662783005),(1317,1144006670839177256),(1319,1148553160883421371),(1321,113260906021007),(1322,936841641964216462),(1323,8117553784115428565140),(1324,7010483410271739207822),(1325,562996686222671901),(1326,563017030140862524),(1327,32988100558865),(1328,67626274054214),(1330,572025878663061559),(1331,572025877857533981),(1333,562997787881611284),(1334,9408839390520346411162),(1335,7674638264415596716168),(1336,562996688168656916),(1337,66497856833787026402869393),(1338,9408915964908889538722),(1339,9002857885867424759829),(1340,9076694401758298259591),(1341,633901773896676362166604251298),(1342,314470321470415540720478142508),(1343,1134990128218931324),(1344,8486529173794392449040),(1345,9076838540034976899143),(1346,846777897163456669),(1347,563003285574426644),(1348,1040432681274720431),(1349,9076843046387409870919),(1350,8117414171977224265876),(1351,1153060609606852796),(1352,6936696433976766726237),(1353,6678392459754866384978),(1354,1022420481855627428),(1355,140203236565190),(1356,1022418282630906004),(1357,9408911461862038323366),(1358,74357461130824696753995911),(1359,8191210148874247389329),(1360,8412508017467434606692),(1361,77380661434355418943291554),(1362,1107986125795221654),(1363,74357498236005667501957255),(1364,495453140528439334),(1365,8523251547150365401238),(1366,8191183131675536392342),(1367,9408654726442077364369),(1368,454893802491289620),(1369,1099005867797004493),(1370,562996688168853533),(1371,69827377872958),(1372,626471413061253001856599474333),(1373,1135033560404377661),(1374,4464575992129231691817),(1375,631424986976139917556459077794),(1376,121502545199136),(1377,69825297080375),(1378,465521072037195040879723323460),(1379,9445881522749001416894),(1380,752191854459879465),(1381,6678428501746964791380),(1382,454892702778163205),(1383,9408965480865357799581),(1384,30225949706249592599789572),(1386,53332421550148),(1387,572010485097168925),(1388,572010485097603104),(1389,633901773896676370955582980116),(1391,8191210140627239051399),(1392,887303695062114436),(1393,463926291654434857),(1394,77380587633871627382005948),(1395,69822679752751),(1396,247725470047715335),(1397,1144034165945630846),(1398,67405289081771745413832844),(1399,121501739794452),(1400,572024229798355023),(1402,16912310332),(1403,8389484636),(1405,68725651243067),(1407,7674638254519052542072),(1409,69827176046639),(1411,17614238565689860465460718631649427462),(1412,37480722203628425615786028),(1416,3099395315889445421062),(1419,1153061709319749815),(1422,30239858483222),(1423,807173781578177826368549961734),(1424,68725651152941),(1425,1153060607526084765),(1426,8389361723),(1428,33539064520742),(1429,468430992672219143),(1431,486445941273698340),(1432,262473817100029646078455365636),(1433,3837386691975785865248),(1434,486445941273698372),(1436,77380587498732848476881044),(1437,37480722140567033904218156),(1438,8523702366),(1439,8523595835),(1441,626471413061253009550160543838),(1442,1026940575633997924),(1443,1044943978355630216),(1444,572024229395554336),(1445,69827377455136),(1446,108312969494662),(1447,468396903785209861),(1450,1148555359436914878),(1452,1148557009576755388),(1453,1148557007965880501),(1454,75866884406893704238850142),(1455,1134976383651856436),(1457,572024229395554366),(1458,58830852235332),(1459,69826370846779),(1460,9445881522748866920621),(1461,828755250706014353),(1462,66800715437450194964250757),(1463,932341890627543180),(1464,9076653868811560337447),(1465,8560118013149324804231),(1466,1837529677708247086),(1467,1112492474403037348),(1468,1148553160413692070),(1469,1819512527466668073),(1470,69822209974304),(1471,9076843046387410460847),(1472,1148557007965823133),(1473,140204712566957),(1474,119860593524822),(1477,563005484933161020),(1478,38085074311363111413989420),(1480,68723436609568),(1481,9408947493957323702462),(1484,2576128491365168170659189658861612),(1486,50583642480708),(1487,1139532215585316984),(1489,468430992873914404),(1491,463926292258414633),(1493,14631444600),(1494,9371702663459204046949),(1495,828755250907365524),(1496,311992929976338370547801489474),(1497,122408425186410819356295234),(1498,131400163115070),(1499,563003286044188704),(1500,436895898266763281),(1501,68725987065885),(1502,1098981675520925859),(1503,9297978721614351212598),(1504,455616642962511951453179519044),(1505,68723637747741),(1506,68726725247067),(1507,3837386668332997222436),(1509,76472122102460217629507724),(1510,69827377872990),(1511,66498484090639526938181777),(1512,936844940499099788),(1513,1153061709118619823),(1514,68722698330144),(1515,3837386693622704234528),(1516,9076626847212990808211),(1518,8560081976655522889765),(1519,1468220762757849127),(1520,4021840609817492029444),(1521,269901155104287026273338302525),(1522,4021863141561068118101),(1523,56628540227631),(1524,463901001544548359),(1525,468430992672694351),(1526,9408902454111483855017),(1527,74355948497810652570968233),(1528,130300517253180),(1529,1002768005627685544232784904196),(1530,1148553160413692102),(1532,53332622876701),(1536,1153060609606852828),(1537,8523224525002509566087),(1539,1044942874816946247),(1542,62870636653085369849487496),(1544,9003056068993060610221),(1545,1148518522240155798),(1546,9003074085041173471396),(1547,68725651120160),(1549,463901001544704022),(1550,69827377668125),(1551,68725986992195),(1553,122602056810525),(1554,572010484829167645),(1556,77380661294717441678770326),(1558,9076870068535266394319),(1559,1148545463832297679),(1561,1031427680908943508),(1562,1153061709118496990),(1563,73752924434039987816964244),(1565,549493036112338997),(1567,140204712960220),(1568,3689691126247949647876),(1569,29140413816852),(1570,46732801359901),(1571,46732935602205),(1572,1648386740299874343),(1573,140754602811582),(1576,140204713099439),(1577,69823015346224),(1578,828755250236260497),(1579,8523538499),(1580,69823015346208),(1581,7674606730970861240456),(1582,8389492795),(1583,69827176546359),(1584,9335151507164830122148),(1585,69822679760918),(1586,69822679785494),(1587,69826371108919),(1588,32988570296337),(1589,1153061707238989887),(1590,9003056070092773687460),(1591,68726725247029),(1592,68723033915428),(1593,7563957791726800871560),(1594,47832447107091),(1595,19949194611137382822494212),(1596,1062977070777794597),(1597,9445795942808591663279),(1598,53330475188253),(1600,262474119257666047147430658054),(1601,1148555359906676919),(1602,752158319288533062),(1603,9408947464267556602022),(1604,8523224525002509721750),(1605,9076820502547864535190),(1606,815244452025254036),(1607,8449437548707872800916),(1608,887310292400390292),(1611,262474118076966323544475885574),(1613,9002857885317668872340),(1614,1031424932129874068),(1616,119860593524820),(1618,99515802632276),(1619,86321663098964),(1620,17614360195764021198591594200123359236),(1621,14315123789751604518916),(1622,4685936918815998386255),(1623,77078245480481981489201327),(1624,824241753930367072),(1625,8523251547150365376678),(1626,9408911461862038323398),(1627,10134519904),(1628,1148545463832068262),(1629,2576128490155799620174094440783916),(1630,8560118008751278293128),(1631,215421516141055859897210675204),(1633,15089819494550180372486),(1634,563003285440069692),(1635,10256777048639016419346),(1637,170161456337575601869779096912309474443270),(1638,563017029805056045),(1639,828750302433935505),(1640,2535563673064706809012201162506256),(1641,8560118013149794607239),(1642,15053110685878018891834),(1643,563000534513369133),(1644,391858251249369095),(1646,68727664771117),(1647,772470550095933517331647990608296416822087462681416089604),(1648,572010484829167638),(1650,69826371084375),(1651,572017629976780822),(1652,57128534157826009028919432),(1653,1139511323186765957),(1654,30830486412040401280090116),(1655,1044936280432255140),(1656,2576128491667288936085707345477676),(1657,53332622811168),(1658,86321663099000),(1659,252559716987521837668862312452),(1660,8486529194685113376822),(1661,1135008822265348150),(1662,12876304794493026664514),(1663,262463237744553761983627837444),(1665,2150158271677774314969489413120046),(1666,17614238570641620622588732232777973792),(1667,1639378441399214124),(1669,1071984268623061157),(1670,1643872141999194156),(1671,2028404386586195586886435954900998),(1672,572017631654699070),(1673,572017632325853246),(1675,119860593524832),(1676,1153060608801571021),(1677,262470492037476332790507159556),(1679,14905446626106859135008),(1680,9445872504003733618864),(1681,454892702778335252),(1683,21104029996757394931255398484823957557),(1684,9002857885317668872356),(1685,19949194611138482535448580),(1686,119687567288493311217205314),(1687,1648378493358686257),(1688,562996686692458525),(1689,1031424932129947781),(1691,104465954168998),(1692,139100503318685),(1694,247613700556306142509884555268),(1696,463904850171043881),(1698,3837386668332997222408),(1701,549493036447842323),(1702,6789122481387224498309),(1703,423386199232012307),(1704,8191336257911895941255),(1706,104465886945446),(1707,3837377684775725506565),(1708,4464575992130506661895),(1710,55617340021349719261298740),(1711,15089936610131060293671),(1712,752170963067977783),(1713,55617340012335922936791142),(1714,17613609726801645310645872814238875652),(1716,1153060608667254845),(1718,262474118076930293647676858374),(1719,1819524075560099884),(1720,8389484597),(1721,8052374130474456311964522525278231),(1722,6789163015433608151173),(1723,563017029469773901),(1724,8523251546600273920150),(1725,1010197459362776192571587182654),(1726,1108016365720846502),(1728,7305658333200229924999),(1729,1787958740423688198),(1731,1010197460063806521014512951362),(1732,55528894341140),(1733,468400752277233669),(1734,1135008823070654518),(1735,1040435979809628310),(1736,1416267478904474738999285174506310595434962948),(1738,172884047579944536523232365190066219761692),(1740,1148518522441482390),(1741,3136189702854964060166),(1742,25692293401736602496196629),(1743,9408979009256022605852),(1744,7181320242),(1745,140203236311206),(1747,29140078370836),(1748,9408695262138332397718),(1749,3136189716049103593478),(1751,274853518949503037197898629126),(1753,3136266277794537988117),(1756,243207025671061508),(1757,319785261900906500),(1758,262474119626695511910847709250),(1760,119688268305299409180672066)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2745328 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x234a282c0db1235 0x14ca018c0310832 0x155a20cc9291892 0x18622edc5a10b86) (w 0x12e42d3839b0caa 0x32fc00380c71472 0x226232ac7e301d6 0x1bbc03a83cd04c2)) (q (w 0x2c1c66c861505b2 0x19540c180df0786 0xc433180291072 0x1d7448d802d05da) (w 0x1c64370850b0a1e 0x126425483e11a5a 0x4343d846db8fc6 0x6240618901191a))) (q (q (w 0xbb43f080eb0722 0x21da061c34101b6 0x1bf61f883f7121a 0x261c382c6b90699) (w 0x12e43b188770b3a 0x14b458384810dfa 0x21c061818301be 0xb41ef80db05da)) (q (w 0xd0424c891b0952 0x68c44c83cc8187 0xb64185830d06ce 0x2c1c66c82d10c2a) (w 0x19540c180df0786 0x18ec17686630052 0x246c01680db0062 0x1b84285850f0eba)))) (q (q (q (w 0x12a41f08d2d0e32 0x220237ec7e30932 0x1b6c1a086fd0186 0x14241f08d2d0dc2) (w 0x142c28787e30062 0x1f72061c4990952 0x211442880310fb2 0x10cc4df46db8052)) (q (w 0x1b6c37ec1830a5a 0xb4285850f0fc6 0x30c48d84990952 0xf7c0bd88748db7) (w 0x5ec26b470b8682 0x26fc219852d030a 0xfc41a083df01b6 0x1f8c1768cbf0972))) (q (q (w 0x126448d84a9005a 0x30c36d870b0dfa 0x246c06d84a9005a 0x1f8c24c850f0a16) (w 0xc321eac3d50187 0x1c1426bc19f0336 0x18ec1a080db0db7 0x18ec26b834c8dfb)) (q (w 0x142437e88d48e17 0x246c1ea80c30062 0x18ac1db8ac68187 0x135c619830d130a) (w 0x30a21eac1c50c76 0xedc35946fd876e 0x2a64340855a8e27 0x18ec0e28c3307aa))))) (q (q (q (q (w 0x714124455b8682 0x7b41d88d548493 0xc2c26b89850db2 0x18ec014891b01b6) (w 0xc4061833d05c2 0x19041db8cae8187 0x7400987b08db3 0x97404987b08e37)) (q (w 0x5a40b18131025e 0x8fc0a147238e36 0x1c5439184ff09fa 0x21dc32086d90e36) (w 0xf8400680431162 0x142c32b80db0a12 0x50e39687e10312 0x154c0cd86270629))) (q (q (w 0x170c2ed85a1048e 0x50c43a86390d72 0x1424014883910a6 0x126425483df0956) (w 0x4b432a41438cae 0x1d7420f86e10e32 0x142c28784991a5a 0x1ae42d28672847f)) (q (w 0x21c3e68495059a 0x21142968189030a 0x4f411f83e10866 0xf7c3f186630052) (w 0x126425584a9005a 0x19ce01880c30286 0x12e443083f11219 0x21c08188b10902)))) (q (q (q (w 0x37c41b8b070a5a 0x107c11f812d0306 0xc4331802907c2 0x12a401683df0fc6) (w 0x143c24c80c30956 0x1cb43f6471b8a16 0x50c339871b10be 0x1f720a1c0310186)) (q (w 0x50a339c8370e5a 0xf7c01885090e96 0x21cc0a1c4990952 0x11de23b88ca8e37) (w 0x142422f84651252 0x14c423b47238d72 0x1c8c5d884c70c32 0xacc01885090d72))) (q (q (w 0x12ac3f1812d0f06 0x50c38d82d30932 0x1d3c3c182b307ce 0xb43f1885d025a) (w 0x126406184ab0952 0x1faa0a1c71b0286 0x256418a44778312 0x1ae42e185a1048e)) (q (w 0x131e40c86390cae 0x100430285750aa5 0x125416685c30822 0x61404385a30fae) (w 0x10cc470852d0c72 0xc4331823f07c2 0x12a401683df0fc6 0x22040c4802910a2)))))) (q (q (q (q (q (w 0x12ac43580e70ff2 0x23540a184990186 0x14240ab41438286 0x6240c687b88aeb) (w 0x540468bca8e37 0xcfc3fe87970e2a 0x11f4155855d199e 0x6c218800c8abb)) (q (w 0x4bc099855d0086 0x11f408780db0626 0x25c412d8672801b 0x5d40bc86b7001a) (w 0xc4c284810f076a 0x36c28586430cae 0x15d40a1400d81ce 0x11dc12d40318062))) (q (q (w 0x6245d7455d867e 0xcfc339c10f0aeb 0x36c07387f90e47 0xc4428886b0956) (w 0xa424c80c30286 0x1eac01186548063 0x6246468109021a 0x36c42787f710fe)) (q (w 0x50e0c487dc8187 0x18ec0a183410db5 0x43401180208db7 0x1f7464686550212) (w 0x30c36d8b810fc2 0x1424014849901b6 0x1d7427584e909b6 0x1b9c38f84e7097e)))) (q (q (q (w 0x143c01887e3089e 0xa7452980328187 0x2341db8a6d02ee 0x240402087a302a6) (w 0x1eac009807b0386 0x6246468109021a 0x213c3fb834101f2 0x54e1cd8cde8067)) (q (w 0xb441e38cd90b4e 0x70c183830d06ce 0x4341f184b90042 0x32343f680ff0212) (w 0x1c7c27386db0ab6 0x1f741a087e10c76 0x12b41ef80331702 0x113c28484e90932))) (q (q (w 0x136c291850f0fc6 0x156e014803109d6 0xd2635c834916b5 0x3cc07d80210032) (w 0xf7c0198b810ab6 0xa424c80c3095a 0x13ac27484db0a12 0x34e45af40338062)) (q (w 0x13ac01983130e1e 0x234a019c03109d2 0x136c5d884f31b3e 0xcc3f18031097e) (w 0x3e464688428187 0x28fc07f84770052 0xcc06187eb08be 0x20641a488d28187))))) (q (q (q (q (w 0x136c06184f70a12 0x24f2019c0330062 0x30e1d989750f46 0xcc01884e910b9) (w 0xb6c0a98a388767 0x2aa42b386c502a7 0x1ae461a886107ee 0xf0c25689bf0bbe)) (q (w 0x12e43db8023047e 0x126407f8109021a 0x1d8429186570a12 0x143c3ae87a709d6) (w 0xa442a84bf09ce 0xcc42e83b310d2 0x14c40a943c38062 0x30d41f188610d8a))) (q (q (w 0x195c42a81410d72 0x54e24c84ad10d2 0x3c407b87b70086 0x1d8426d850901b6) (w 0x215428784bf09ce 0xcc1d984eb0fbe 0x22c4430455b8062 0x195c0a986b9186a)) (q (w 0x8fc25689bf10d2 0x136c28484990046 0x143c25f84e70ec2 0xecc01484eb10aa) (w 0x169e019885d0062 0x8fc0158ba310c1 0x54c35c8c35094e 0x143c3b086570282)))) (q (q (q (w 0xa425f84e710aa 0x1edc02183b310d2 0xf0c13e812f0b4e 0x156c0c484db0a12) (w 0xc427587df1002 0x2ec20a9c03310ba 0x55c434423f897e 0x214c018850909d2)) (q (w 0xcc42e803302a6 0x54e08889608067 0xece07880f70f69 0x13a444584f3047d) (w 0xb2412e423f8062 0x97c50343c38586 0xe7c1cd88cb0e52 0x156e0ea89c90ae2))) (q (q (w 0x15c62d283c30465 0x1b2c09880870ab6 0x36c07481a304fa 0xb4c080899d05ea) (w 0x222c26d8509015e 0x62440c80291086 0x11941bb84f70fd6 0x117c25c80ff09d2)) (q (w 0x54c1d9455b8932 0x21cc19f855d076a 0x210c3f5823f0ab6 0x142401484e909ee) (w 0x65a11fc0330062 0xbc3628a39069e 0xb4c09682f9095a 0xd3e37d8499015e))))))) (q (q (q (q (q (q (w 0x1424091c6b90245 0x30d443b455b91a6 0x195c12988b10d72 0x96c427455d90fe) (w 0x3412dc84f19f6 0x157417680290312 0x1d841a780db1986 0x1f8c287844f09ce)) (q (w 0xcc11f84eb097e 0x36284803109b6 0x342d3c1570fed 0x136c2848cc30aba) (w 0x139c3b0834f047e 0x13ac3f1850f089e 0x3601884bf0066 0x14c432ac36919bd))) (q (q (w 0x30d416b887705ee 0x94c1f186b90d8a 0x21fc32b84ad0fc6 0xb5c32a82f684a7) (w 0x12b41f185310d8a 0x23c098825c8cab 0x1b6e38a816902c6 0x136c284849904a5)) (q (w 0x1d841a7823f001a 0x1f8c287844f09ce 0xcc01884bf09d6 0x8fc26d85090aba) (w 0x113c2738761069e 0xcc27587e30a1e 0x1eaa006c031097e 0x96c0a982e901ee)))) (q (q (q (w 0x43c0c483b5126e 0x340ab884f19f6 0x113c2738761069e 0xcc27587e30a1e) (w 0x142411f8031097e 0x13ac00685a70052 0x3611f80310a12 0x12b2129c23f0ab6)) (q (w 0x146421c87831986 0x1dc212dc4bf1762 0x96c4678777069e 0x1f8c24c80af097e) (w 0x3412982d3188a 0x360198031047e 0x283a019c7090371 0x141c30c423f8a7a))) (q (q (w 0x18f40e28d2884a7 0xec41d5825c84b7 0xc427488d48a0f 0x16946694519801a) (w 0x54c1cc83cb055e 0x1c8c07b80f10f5a 0xcfc27585230ff2 0x3401488511102)) (q (w 0x14f600688d50062 0x18ec1c880f905b9 0x6241a7886b0682 0x139c22787f91a5a) (w 0xc425f850f09d6 0x23f4451802910a2 0x235429e800d0a32 0x36ac543400d801a))))) (q (q (q (q (w 0x241424c84b50096 0x126421284aa8063 0xd3e0be8bae85bb 0x109648d80db0a52) (w 0x109228cc5cb0ca1 0x1862212c90501fe 0x14f6367853f0696 0x261229fc02f1a7a)) (q (w 0x3464345860b053e 0x156e31d85c9091e 0x26141e185e90c0d 0x1a2434584470712) (w 0x157631d86570b92 0x2674256853f12a9 0x2b3429e453f85a6 0x14f625682f905ee))) (q (q (w 0x10cc22c876d090d 0x12a416e81851986 0x1f8c294891b0a4e 0x241424c84b50096) (w 0x3e4061833685bb 0x21fc3fb88690c86 0x30e4b7884f1062 0x20e43ee8d39106d)) (q (w 0x146635c8518866f 0x3c43db81f31269 0x214c0c48baf01ee 0x34a22d3c0ff1702) (w 0x18ec1c78651837a 0x1f843ef87db1396 0x25bc06183370b4e 0x62429040c381fe)))) (q (q (q (w 0x213c3fb88690a43 0x2e0441b45a781fe 0x20cc43046fb8fba 0x152c2a785310b72) (w 0x1f8c2538c770056 0x1f022a7c80109b6 0x1c3e2088185092a 0x1b1404385a512a6)) (q (w 0x153c25683df07c6 0xfc43f181410d72 0x40424c84b50096 0x30c2d386fb0a42) (w 0x136c01484e909d6 0x3448280ff05ba 0x7bc05280608187 0x1c8e14086908a9f))) (q (q (w 0x5400f801b0041 0x15741a4851d0a3e 0x1f7c393c7db0d72 0xa42d386fb0186) (w 0x13ac27484db120a 0x237a061c00d05ba 0x68c0e08b091026 0xb24474823911fe)) (q (w 0x5c12f83ad0b4a 0x20c43f1887f19f6 0x2441f745a7810e 0x1e4060890d0a6a) (w 0x178416684950aee 0x23a43ea859d0c82 0x113c4a988ff030a 0x3a466181890d8a)))))) (q (q (q (q (q (w 0x21c2d381010a7e 0x3fc014884f0fee 0x13ac27484dd07e2 0x12d4482804b09ce) (w 0x3416e80c30932 0xb9c5b845a78fc6 0x17a4423825d1552 0x25d4551840b0baa)) (q (w 0x1ae43b78519108a 0x3fc41c86430ffa 0x13ac3ee84db120a 0x254a37dc02905ba) (w 0x333c36287bf030a 0xd0c0a180db01d2 0x1bec18981010a7e 0x13ac27480ff0052))) (q (q (w 0x12d4482804b05da 0x3416e80c30932 0x6520a1c5a70fc6 0xf7c27a8411030a) (w 0x12d20cac5a5010e 0x1bee24c84f59b66 0x21c4c78519002d 0x1bec2568195067e)) (q (w 0x126425a83f101fe 0x5a41608714832b 0x1ce624880910182 0x1cf66d189ef0815) (w 0x1cfe03c83ef0801 0x1f3c16684950e72 0x1dbc2d2873d1042 0x5f40c280870d72)))) (q (q (q (w 0x1b14227895311fe 0x14fc06d80e91986 0x136c1f881950202 0x12d4482804b09d2) (w 0x3416e80c30932 0x6560a185a70fc6 0x19563b086550b65 0x172c11c82770d1d)) (q (w 0x1d1e35c85a50592 0xa43f08971002e 0x1f6c2d384db01fe 0x24142758195010e) (w 0x50e0a1800d05ba 0x113c47f873d0fdd 0x50c080853f1986 0x13ac06185a7032a))) (q (q (w 0xfc402582dd09d2 0x12643f18905096a 0x327446440c3801a 0x68c2a4414390ba) (w 0x9f6097827c832b 0x67c0ce89931009 0x12ac06d834c8a7f 0x12646cd84aa869b)) (q (w 0x514143831c8b4f 0x16f439285a7073e 0x19c421d861115a2 0x3941be86c50cea) (w 0x12a459280c5035e 0x12d402587e30956 0x1faa0a2c9050932 0x3fc01488430a42))))) (q (q (q (q (w 0x21740a284f7120a 0x147428f8d16828b 0x1ae4385855d035f 0x12ac06d85a79032) (w 0x126442188d30682 0x3406181450052 0x169a385c0c310ba 0x169e01488430682)) (q (w 0x1c42a7898516b5 0x169c07980fb0f6a 0x241407f84b507e2 0x1264421881911a6) (w 0x21fa2a7c4db0052 0x5142a745a78e86 0x2174385800d0186 0xbc69e41458186))) (q (q (w 0x2eba29ec2f90a7a 0x151469e454f8766 0x184416b802f0cde 0x126417b82fd095a) (w 0x98405881e08e17 0x118c687806b04d2 0x1b0c6e0823f08b2 0x36ac169856f05ea)) (q (w 0x1b0436286d50dfe 0xddc38580c501d2 0xa44458499156a 0x174c34841e18096) (w 0x147c1b386231a2e 0x48c36189370a3a 0x206400b86571116 0x136c439833f01fe)))) (q (q (q (w 0x12b429e84aa8247 0x12ac09184ac847f 0x12c0f088d31b56 0xa44218499096a) (w 0x340a280c3120a 0x186432987288247 0xfcc2988be7083e 0xdcc0d882f488c7)) (q (w 0x118c39e88ca8a7b 0xfc424c83e10a7a 0x3a43658cc305a6 0x147468b456f9116) (w 0x10c420884c70912 0x15bc4648ad10b46 0xa4421888b07be 0x131e07488d307e2))) (q (q (w 0x14f429885b508c5 0x1ca2231c2d30932 0x32a2b7cd0f06d2 0x136c4678ced08c6) (w 0x126404384c70952 0x311446980291086 0x1ddc07486cb05a6 0x40411f888b1986)) (q (w 0x12c0f0812305a6 0x12644458905096a 0x30e0a280c3001a 0x61a065c2e91911) (w 0xdd436141238162 0x7862748424828b 0x1fe2231c2e11911 0xb7427581250312)))))))) (q (q (q (q (q (q (q (w 0xa442888d5010e 0x30c006890501fe 0x21441a080db098f 0x1fe2329c0c30052) (w 0x235426384eb01f2 0x30c01488510682 0x131e32984990956 0xbd40f882c117b9)) (q (w 0x4cc0b183670e2a 0x1f5c2ce873915d6 0x115c47f818511d6 0x113c4a984db11fa) (w 0x21c46a82dd09d2 0x36c41a802910a2 0x12c07486c51986 0x228c0708499096a))) (q (q (w 0x34482818905a6 0x131c43580e70ff2 0x21ac48286fb0186 0x194e00680c3098e) (w 0x12c45183f30ca9 0x12ac26e84ad0872 0x18d444646558932 0x195236ac59d1912)) (q (w 0x1b5447586530062 0x12d41f88881067e 0x21ac48280ff0932 0xa4428800d098e) (w 0xc606188d50186 0x40417b8377047d 0x12c451803105a6 0x21ac4828499096a)))) (q (q (q (w 0x194c00680c3098e 0xc614681e8801b 0xc8434c83a704a5 0x141c4c140c3863e) (w 0x434092423f930a 0x42413e425380e2 0x248c2d0860284fb 0xa440f444c790be)) (q (w 0x19563ac83fa8ca7 0x13437dc1e90e3a 0x339c19185690522 0xe8428b84990972) (w 0x210a3a1c029001a 0x1d26014800d0a22 0x15a4148871f03d1 0xe843518a251af6))) (q (q (w 0x139c274884f066e 0xa441d8c2505ba 0x241424c84b50096 0xa4437d42dd801a) (w 0x1a8c51284610ad2 0x12d402580290742 0xcde00689050932 0xa43a482dd1085)) (q (w 0x141c30d8bee85bb 0x2404188830d0f46 0xb7a188c2e10386 0x277c29d8619018e) (w 0xb425389bf164a 0x1fba16fc75d0c92 0xb7a37dc8e91302 0xb7e3248d770932))))) (q (q (q (q (w 0x31e00380c7163d 0x40158ba307f5 0x21cc0a180c701d6 0x1cc43a986490972) (w 0x144428a87e30a2e 0x41400080ea818f 0x12a427b80c7018a 0x145416e849905be)) (q (w 0x1b9c3248d770a2e 0x343f18d870de2 0x21cc0878c8c818f 0x7413e42df88ee) (w 0x31c53582de84fb 0x31e16e800d0a22 0x7b416fc5071aa9 0x326c50d89850e63))) (q (q (w 0xd0431d84d705c2 0x31c3a4c8d310e6 0x31e16e800d0a22 0x141a3aaca6b0fd5) (w 0x26140a98d29037a 0x7dc2cb82348eaf 0xd0400c875683ef 0x1ed40a983b10c76)) (q (w 0x165e439834111a6 0x3e407980fb0eaa 0x3428880c701b6 0x11dc64640c785ba) (w 0x10741e3475581ca 0xf844648c3306ce 0x32fc20f8a290952 0x1f8c24c87550d9e)))) (q (q (q (w 0x232220ec10301fe 0x107c36783e302f6 0x246c25683df0872 0xd042888499083a) (w 0x40c1d08a3905ba 0x145c3f180c70e86 0x32120bdc00d0a2a 0x156411a88cb0a5e)) (q (w 0x18f40e285a303ee 0xd043da80711192 0x107c36783e307be 0x3ec48d84ad0872) (w 0x40c0bd80db01e6 0xe843a18a390966 0x145428b87e3018e 0xb7400684990a22))) (q (q (w 0x5ee4b9844e818f 0x25220a1c14310e5 0x12c1e880ff0eaa 0x24140628499096a) (w 0x254a0fbc0c705ba 0x7dc5d7817d1b06 0x12c1e880ff018a 0x31c4828499096a)) (q (w 0x36420fbc2dd0682 0xf8c3a483d109c6 0x10e424c84b50286 0x341403a83c88287) (w 0x14c435185d914fa 0x1a5c0f38aa88793 0x14c430c83c90746 0x10e408285b3019a)))))) (q (q (q (q (q (w 0x1c6464080cd89ba 0x14ac4a984590dd6 0x50c26e8baf02fa 0x7dc48d84ad0872) (w 0xf4407f8b3f0052 0x241424c84b50096 0xb741a0800d018e 0x1fac27b85968287)) (q (w 0x1a442fc815083cf 0x2d74153898514f6 0xb8431d815312c6 0x1f6c3fb8021010e) (w 0x79c61281e10fc2 0x246c25684db07be 0x36c07c80f301f6 0x3fc16e83410286))) (q (q (w 0x31c25a83f1120a 0x16d2010c00d0932 0x71463641438a62 0x31c19b802082a3) (w 0x30413c81d28043 0x217203cc23300f2 0x8400680c78a22 0x2174656817a83a7)) (q (w 0x21544b786d510c2 0x3fc4298029106e 0x31425a804b07e2 0x342548905095a) (w 0x5ee01081d30932 0x20dc253842510b9 0x1c3c06641e18052 0x21c0258b3f0b4a)))) (q (q (q (w 0x217422786f10e3e 0x1b5443083f307be 0x215448280ff07e2 0x12d44b781e11236) (w 0xa441b88530932 0x3401081d302f6 0x3340638336819b 0x492010c00d0042)) (q (w 0x31e06d80e708ee 0x1264043810f095a 0xcfc00685110042 0x1a7c69783c4819b) (w 0x1444066887282f7 0x14440148843001a 0x1b1c12e40cd801a 0x2c0c1e241d38a0e))) (q (q (w 0x36246b78cf103c3 0x10c1bb870a83cf 0x1fac5d780db0766 0x8424c8ab508ee) (w 0x43c19f80cd079e 0x232a021c00d0a22 0x322436789bf1162 0xbf416882d7005e)) (q (w 0xf3c20f8375188a 0x2304010810f067e 0x145c28a84a70872 0x7de0068511079e) (w 0x36c0738477175d 0x43c02181f71236 0x342888021067e 0x342888873019a))))) (q (q (q (q (w 0x9ac01784a48087 0x3361bb866f05fa 0xb5401781e707cd 0xdd462282fd0c22) (w 0x1d143ae84a70042 0x145428b84390e5e 0x10e446083cf001a 0x3428b85150a22)) (q (w 0x1c5439141e7879e 0x18d419c83b10a0e 0x210a0fbc62d0c3e 0x3401485110086) (w 0x3a43628dc08087 0xa9e25684a901c2 0x129c6e0870d0199 0x2f3423082a70c92))) (q (q (w 0x12643f184b50096 0x3840748cfe819b 0x267c2558ccd068e 0x2f340258295019a) (w 0x240c3f18905096a 0x3401484990c92 0x29ea066c0430042 0x367425a41918322)) (q (w 0x12643f18905095a 0x51216ec0430042 0x29f43514145879e 0xdcc36143c99ade) (w 0x10e41e7875d0792 0x6240a9854e8793 0x13743f58d950732 0xfcc1e4441d867e)))) (q (q (q (w 0x14ac46543c98096 0xbdc19783bd03ea 0x1a7435186110732 0xf24640845908c2) (w 0xf3c59f8145083a 0x3fc19f8439094e 0xeac49941458096 0x54c5b98cd30757)) (q (w 0x109607887aa883b 0x126448281450969 0x3340218021001a 0xef436140cd85ba) (w 0x1164230852b0d46 0xf3c59f83c91902 0x51602584dd0872 0x12644398905096a))) (q (q (w 0xb740218021001a 0x13d448240cd819a 0x33424c84ab0086 0x36ac25540cd8042) (w 0xbdc13381b88793 0x51416e43cf85f2 0x10c48284b5001a 0x33401084991086)) (q (w 0x12c01083c90052 0x10c4828499096a 0x18642b383fa8087 0xc7c38e86990eb2) (w 0x145c25980c30642 0xa3c09183ca8187 0x15ba066c3a115ce 0x50c091c42906e6))))))) (q (q (q (q (q (q (w 0x1c5c03580cd03d2 0x10d422087010da6 0x1b1435e86c10d96 0x12b415380e91182) (w 0x31141d089e10fc6 0x349c361414585a6 0x14543f1814503ce 0x30c25c81010a2e)) (q (w 0xa400682d3015e 0x30e02184990042 0x5164e486530d45 0xcdc00685110185) (w 0x33409140c38086 0x10cc3f182d30742 0x107c03583e1087a 0xa428885150a2e))) (q (q (w 0x4b407384a9001a 0x1b4c36287010d96 0x1f8c05780e90d7a 0x126406184ab01c2) (w 0x10c19b80210086 0x16bc023869c801b 0x238a010c00d0b56 0x16ac0ea81f50ada)) (q (w 0x212464380438b5a 0x8447a86430052 0x218c43c833d05c2 0x10c19a4047801a) (w 0x34424890501fe 0x4a400640c38052 0x236406d8c36819b 0x2b42091cb65095a)))) (q (q (q (w 0x36c016830d032a 0x23d44138348832b 0x246c0f3c4db0a12 0x23c431d8123032a) (w 0x225420b85a9019a 0x8443180291092 0x16bc30c82db05a2 0x1264023800d0b5a)) (q (w 0x48c31e88d8832b 0x261453b412396ca 0x18ec0f386d90956 0x238c06688f10cae) (w 0x65408184b907ee 0x11c01088f5104e 0x16bc30c82d10a12 0x3443184990b5a))) (q (q (w 0xa442488630682 0x18ec0a84021801a 0x4a41f188f111b2 0xf7c4718ced0b3a) (w 0xc6425a81230ada 0x404081861905a2 0x106c2d78499120a 0xd0444a85ad0b56)) (q (w 0x212443180470042 0x321a010c029001a 0x233428888f50c86 0x21e401488490086) (w 0x16bc30c82d105a6 0x3424c80210b5a 0x30c32188f48087 0xb442d580430d3a))))) (q (q (q (q (w 0x16bc30c82d310f2 0x3401085ad0932 0x1864169802912ee 0x842d684990b5e) (w 0x86468800d801a 0xf7c20840298a22 0x11e49088fa8087 0x340148867001a)) (q (w 0x22141a78bb68053 0x260447c88d10622 0x3401480db105a 0x23440be8a2c8187) (w 0x30c3fa810f191a 0xa606d8029001a 0x219a061c0ff1209 0x290a014c00d0052))) (q (q (w 0x1e8c32840cd89d2 0xcbc30d83b10a0e 0x22740f98885066a 0xb8433980f501fa) (w 0x299a091c00d105a 0x12c418388f906ce 0x286c11f41298386 0x29c449388f90616)) (q (w 0x4a441682e1110a 0x4a600687f50932 0x141c0de8ce916ed 0x1c40a981f3066a) (w 0x43c07d80f3113a 0x4a4006882d05c2 0x3402380290246 0x287a014c00d10ce)))) (q (q (q (w 0xcec43340478382 0x1fd2014c00d0052 0x43444e4123983a 0x5941f741298212) (w 0x5962f2857882a3 0x65612e89f3159d 0x1e8c0f3c5a51979 0x21c09481c31202)) (q (w 0x8da11fc00d105a 0x1482153c2c303de 0x13dc5e0423f847e 0x27dc031841085bb) (w 0x12642d282dd07be 0x2344043818309ee 0x18e006823f0fea 0x34b436283e305b9))) (q (q (w 0xdf427b86750b76 0x1fd44688183176e 0x40c080823f0fc6 0xa4006887d00c6) (w 0x148448081288053 0x1ae41a640638722 0x144447d8509105a 0x1fd427584990a52)) (q (w 0x18c3fa818300c6 0x14744364063801a 0x13ac4b387f4847f 0x18c01042dd89b6) (w 0xa6014800d11f2 0x1ec152829f045d 0x94c1db889d0d6e 0x94e2d1855480c7)))))) (q (q (q (q (q (w 0x2a64171839704fe 0x198c0e2863d061a 0x21b41f48248853f 0x624031851f0a3a) (w 0x20b418387a30afe 0x3e418686310c56 0xc1a031c1c50c7a 0x92654981c5053e)) (q (w 0x338447d849900c6 0x3fc290824880c7 0x237424c802100c6 0x94a031c00d0052) (w 0xe4454242498b86 0xf543408252853f 0x71431e83071532 0x14a4284851111f6))) (q (q (w 0x1fd427585050306 0x237446881c5053e 0x5e2129c00d11f2 0x287c12e429f8536) (w 0xa403182528623 0x200c54a83108053 0x8d411c8299130a 0x71404385a300c7)) (q (w 0xc4608487b084a7 0x1b3a0cac7a30329 0xc6647f841f139a 0xcde03d80710f55) (w 0xc1a1a6c1090f3d 0x232a1a7c0f90f46 0x18a1cbc7ef184a 0x33b2031c1c5130e)))) (q (q (q (w 0xe8c48143c9809a 0xb8c0de825c87ab 0x1e8c20bc30b060e 0x10d61f184ac8837) (w 0x240a21cc3f30975 0x34433443d8a22 0xa4434f40298052 0x129650b886c8883)) (q (w 0x824006893f0051 0xfcc28b84b48053 0x1ec03883dc8963 0x15fc2d080630492) (w 0xfa42ab44f5838a 0x147c11f45058b8a 0x8dc15086b2847f 0xe244c283c30bd2))) (q (q (w 0x8fc1b8c34106e2 0x21c416855d01b6 0xb7424c84ab0b4a 0xebc1e1452f8cae) (w 0x114426585028a9f 0xf0c2f484c68abb 0x198c400838b0e2a 0x7861d181e0898f)) (q (w 0x15ea2b3c10d14fd 0x17ec2ab45978baa 0x1fc0e383ed0472 0xfb42ab45b58b42) (w 0x26522fcc5a3038e 0x4341884651805e 0xbd42a28c6e8623 0xb4c2748377198a))))) (q (q (q (q (w 0x43c339c87d0ca7 0x342c2518baa8d03 0xccc35386a90c6e 0x14dc0df889d05d2) (w 0x16941d68cd30472 0x190c00b82c9010e 0x121a34bc82d067e 0x117c1e446a7830a)) (q (w 0x126425c89050642 0x1a0434b86728793 0x1aec176863f11ba 0x34468802911f2) (w 0x4a408d85b48ce7 0xb240e08cee8b6b 0x34416833f002e 0xfdc10546978b42))) (q (q (w 0x226c10484990972 0xddc52380e10a72 0x40c10546a985a6 0x14e444d82090d52) (w 0x13a41bb8a4701c2 0x82e006802905a6 0x91c11f8a4f04b9 0x8740f884050a0a)) (q (w 0x19042f085f70b62 0x6245d7820b11ce 0x291c52d80db0fea 0x16d434b887d05a6) (w 0xddc27486730b42 0x20b447c88d10d76 0x27e2202c029001a 0x29e41ec45b589d2)))) (q (q (q (w 0x1aa60c48d748ce7 0x8d4103c299040d 0x75419046c38472 0x1bae22784a88dab) (w 0x1b1a380cd0d0b7d 0x3434046c7875e 0x46c36146818052 0x24142e385090f8a)) (q (w 0x1a0446e85f9038e 0x434043882d0b4a 0x21f463288fb0252 0xa400680ff021e) (w 0x1a0600688f9080a 0x4ee1bb813b11f5 0x182c17489d11755 0x334c0df827b113a))) (q (q (w 0xb2431f85370472 0x190c00b8697075a 0x21c006882d067e 0x101c2fb427b8b4a) (w 0x82c47385b10bc2 0x6245d7865311ba 0x279452387f501b6 0x12642d2827b10fa)) (q (w 0xa41bb840505da 0x1a0400688f909d2 0x9ee46d85268417 0x23e4010820b0275) (w 0xce2105c029001a 0xfcc68d43ad8762 0x79467f440587ee 0x14de1f88596880f))))))))) (q (q (q (q (q (q (q (q (w 0x35d4078841d1139 0x10760878189175e 0x344688c250fea 0x4c40a845978b4a) (w 0x17fc1e1805f0822 0x79c11c82350e2a 0x3c444e89e90b4a 0x6245d78d7501b6)) (q (w 0x21f41698ce101fe 0xa461287f50b2e 0x14e4043882d0416 0x23420a8c00d11a2) (w 0x79e00680ff19c2 0x13f42548bab0085 0x168c20e404389b6 0x234461287f50b2f))) (q (q (w 0x34f401784ac8b63 0x2ebc06d863f85f2 0x338408181010312 0x1fd42d8887d05a6) (w 0x234444d8499184a 0xa40a881e711ba 0x29d44884151801a 0xbda0f3ccb305ce)) (q (w 0x1e141b485511986 0x50c30c841f0e66 0xb4c10586630932 0x1b0a0a1c5310052) (w 0xc922d8c5590a6a 0x1cac080839f03c6 0x12ac1b4834b0d9e 0x186429e82f7159a)))) (q (q (q (w 0xb4c10586630932 0x26fa192c5310052 0x12ac001865389ce 0x1c22340c63f095a) (w 0x6e426e812b0de6 0x404067837306d2 0xbdc17c84ab0006 0x12644f282d30c7e)) (q (w 0x1a5e35c88fa819f 0x546006820b02a2 0x1b3a379c3f11255 0x194a21accc3086a) (w 0xb0412e40018002 0x144434b42c1858e 0xb1e00680210416 0x113c258c4b10289))) (q (q (w 0xe841048499044e 0x40c36087171986 0xa407080e919c2 0x1264258841e8ca7) (w 0x2634258c0290412 0x512329c65307c2 0x27844fd86a30ad2 0x1ae447d89050206)) (q (w 0x40c36087170412 0x38444d80e9120a 0x5141d08696828b 0x5444bc820b0052) (w 0x5161638021001a 0x1b3c1f083a10961 0x262c1f186c10e2e 0x404006889b0206))))) (q (q (q (q (w 0x137425544b199c2 0x33c258c4990962 0x1ae447d8ce10206 0xa4010889b0416) (w 0x34104815112f2 0x6e20a2c145058e 0x30d447341518526 0xe6c1cf8cfe858f)) (q (w 0x226c0a182c68d2f 0x21f432b850b0a1e 0x82c28888fb162e 0x50e0068509028a) (w 0x40421a889b1465 0x2c5c43e81430206 0x1444287850b11f6 0xa424c85090042))) (q (q (w 0x340a2889b0416 0xcfc08780c68287 0xb1e0a18904818f 0x23ec61281890fe9) (w 0x330c1d08652886b 0x38407486cb0e3a 0x13fc39c46538052 0x25e408186528e17)) (q (w 0x226c06d8435175e 0x194e00688fb01fe 0x169420e84b110f9 0x3447d8c250fea) (w 0x23ec25889788e1f 0x194c3878653001a 0x194e68c823e8963 0x1c3e32b8c350bc2)))) (q (q (q (w 0x126427384dd0631 0x1c7e01480e901c2 0x12f45d586f30821 0x12a41ef83e10632) (w 0x169438788e70e3e 0x3444d820b0932 0xa407480e1028a 0x6ee1cd81ba8de7)) (q (w 0x25e425880870de5 0x3406d80ff175e 0xa407387f50312 0x2bbc3a346f3801a) (w 0x21f44bc8017010e 0x1c7e006882d0932 0x1694387832511cd 0x226c105871f0206))) (q (q (w 0x1a5407f8145001a 0x8416386f30962 0x17c425241438286 0xedc35886b30c52) (w 0x1a2434685cf0e2a 0xb1e32b8639105a 0x1ec2d183ed0b61 0x4a4086811b038e)) (q (w 0x2c5c0a188dd0c72 0x514105851111f6 0xc9600680210a12 0x1c5412e85d11281) (w 0x129631c86fd0d8e 0x27943fa8189064a 0x1264284851111f6 0x514416820b0052)))))) (q (q (q (q (q (w 0x84006814311ba 0x25e42cb887c864b 0x10d621a8bae8963 0x237461284b10fe9) (w 0x12c600680210286 0x24dc0e086350491 0x92e31c810f0496 0x21f44bc84b111f6)) (q (w 0x50c46e882d0416 0x191c4a244b1801a 0x23740a2820b1802 0x12c400683250286) (w 0x1c541e18c7a8963 0xf0c238438b8716 0x16842e1838b0ece 0xe2e27f84fd10da))) (q (q (w 0x514416820b0962 0x27943fa814311ba 0x3424c80290042 0x1a242e7823e88e3) (w 0xb1e32b8639058e 0x13fc11f80c30949 0x62423888fb058e 0x126419289e50fea)) (q (w 0x514416820b0052 0x84006814311ba 0xb9c0b2825c8043 0x191428383390c6a) (w 0x30e4f287f48053 0x1fe20a1c62109b1 0x13fc575414581ce 0xb1e0cd82488417)))) (q (q (q (w 0x3502192c1030aa1 0x11e456344718742 0x241a252c6570d5e 0x26243f244b1825e) (w 0x178c2bd455185fa 0x16c650e825c8b2f 0x25d2379c1fb0051 0x180238fc40b0b96)) (q (w 0x1c8e4368bab0bc6 0x972342c4fd0d0a 0x19fc0b44733814a 0xe62ac85530072) (w 0x353233fc103096d 0xba444e873980fa 0x1914197833303fe 0x33b42098d7a8e87))) (q (q (w 0xe2209c0e91986 0xe631c83ed01ee 0x22723a3c0730249 0x7342ac474980e6) (w 0x330c3ad475587da 0x9ee24c84ab04f6 0x1d5e421858b1191 0x20743b1c63918c1)) (q (w 0x66c0d087fd0b16 0x2eb447047678b06 0x1dbe04389868edb 0x20da2f7c5ef0af1) (w 0x25023b8c85f0b16 0x12c198455d8aba 0x241429380c501ca 0x144424c84ab1382))))) (q (q (q (q (w 0x42c5d7433189d6 0x18b44ec477381e2 0x170c4ab8a8f09b6 0x196c51d47778c72) (w 0x7ec2d847798262 0x2bfa2d8c6450672 0x4bc048886d0916 0x1dee0b181690266)) (q (w 0x1df64aa85431315 0xff42cb4783801a 0x97450385ee8b2f 0xfa44e245ef8c82) (w 0x21b41fe89d48f0b 0x19e641686590cf2 0x1c8e34784fd0e45 0x21b432d84fd0d19))) (q (q (w 0x20b42f285e304ba 0x189433c478992f6 0xfbc051851a8cf3 0xa6416780830822) (w 0x21b4304859707fa 0x19e434684fd1756 0x1c8c4bd85cb0f12 0x234461287f512f6)) (q (w 0xb3c38788fa859f 0x17842f18aea859f 0x146e28385b087df 0x97233cc5cb04b9) (w 0x104c4e04723875e 0x144433f83a10956 0x104e67081010932 0x180a167c599059d)))) (q (q (q (w 0x1bca3c4c5cb04e2 0x1fd438a8393021e 0x29ba379c82d184a 0x26f443e478d858a) (w 0x23ec46886f38de6 0x166443381ab0e1e 0xb3e16788dd06ce 0xc9c12e865b0b61)) (q (w 0x43c283802903f6 0x23ec61287f5105a 0x1d0a193c8d10d72 0x20b408781890a0e) (w 0x23ec61287f5064e 0x21b2193c8d10d72 0x58c0b48133012e 0x2b023a1cb9f0b63))) (q (q (w 0x9cc3e98169030a 0x12242f186050596 0x14442e581890e86 0x9ce2cc8c250fea) (w 0xffc0ff8c8b0af9 0x47c07b8cf5110a 0x1fd4322832704e6 0x234435c88fb184a)) (q (w 0x1f43a442738b32 0x58c092812f064f 0x12260c4895501b6 0x241420980ff09b6) (w 0x157c139887d0686 0x14440d5889b11da 0x1ae447d8c250fea 0xb3c43388dd11a2))))))) (q (q (q (q (q (q (w 0x9cc1b386f284e7 0x237446888fb0356 0x166416786b910ce 0xb3e35c870e84e7) (w 0xaea2f1c5e31859 0x1a3c2e5825d026e 0x1fd44bd868510da 0x20b4311861d184a)) (q (w 0x187c5bf85e311f6 0x4de2cc88d10c36 0x255443680db14ad 0x1fd426d897b0312) (w 0x21f44688c250826 0x226c476855f026e 0x178c47d895b0356 0x4de2cc861b0c3e))) (q (q (w 0x59415dc2990c05 0x30943fa87150bca 0x166409b868711a2 0x23ec416861f0c36) (w 0x47c54e8cf4826f 0x43c0c4851b0b62 0x178c311861d105a 0x30943fa861b0c3e)) (q (w 0x1222209c8fb11a2 0x21f41a18ce101fe 0x234461287f50826 0x23ec09b867b0cfa) (w 0x256c46e81ab059e 0x97209bc59904e6 0x147c21781938326 0x195c58b83b518a2)))) (q (q (q (w 0x161c597427392f6 0xe4c2f48aa28827 0x17ac300442f8e2a 0xaee15282ba8913) (w 0x1fd44bd823f162d 0xbf435c83750a37 0x39c28d45b18356 0x1ae446e88670b62)) (q (w 0x1fd407382fc8a37 0x20b428d8367085e 0x1ae443388dd0356 0xb5c17c451b91f6) (w 0xf8c1b9836912d2 0x161c29881ab0a96 0x16c65958db88a97 0x12644e0804b0a95))) (q (q (w 0x1a60c280688a97 0x24140d5854b05f9 0x16c4482454b8a22 0x2344288854b01d2) (w 0x146c298858711da 0x239c46e88670626 0x14f4654451b826e 0x77c192895501d2)) (q (w 0x6ac28d887d05a6 0x226c43388dd11ce 0x4de24c813711da 0x2b6a28dc26f0c15) (w 0x2f4c38a454b8cae 0x170c31c86571282 0x18e424c854a8b63 0x146c2aa454b8b86))))) (q (q (q (q (w 0x13f43168bab007e 0x170c31c868f0d16 0x43c19c451b8b3e 0xaec31386350a0e) (w 0x146c1c98715007e 0x23ec61286018fea 0x20b42e186390a96 0x9bc2aa454b8b3e)) (q (w 0x39c300467b807e 0x170c31c88d10a96 0x4dc2cf8867105a 0x2eac244886c8a97) (w 0x18b460084ff09fa 0x146c1c98715007e 0x167c41685c30c72 0x122462387f48913))) (q (q (w 0x219c09b854b10fa 0x196427e86908913 0x97428383648a37 0xb1416581550c6a) (w 0x20c05f80b90cf6 0x5f40c287d30146 0x19dc27f852910da 0x23442cf882d09b6)) (q (w 0x18e42e1851b1756 0x180651085528a97 0x18e42a586910c5a 0x2eaa2a5c59f0b86) (w 0xa944a586050266 0xce4151c2990546 0x189c31a8507021e 0x152c1c98715007e)))) (q (q (q (w 0x20b42e186390932 0x30943fa85110b3e 0xa9646886b911f6 0xf5c194807300c1) (w 0x11f423c812f02f2 0x3244685890708ea 0x154c2aa80390e86 0x43c2cf882d007e)) (q (w 0x170c28d8bab0312 0xa6430240398c72 0xce450e825d0bd6 0x17c02144798a0e) (w 0x10e24c820500e6 0x155a23ecbb511f5 0x11f42e18d0b0016 0x93402183390732))) (q (q (w 0x1a4427f886d08f2 0x189c31686350a6a 0x126428d8bab0072 0x167c41685c30c72) (w 0x62408780db0a22 0x23ec1528c250fea 0x7da01cc8d10d72 0xfc28386270546)) (q (w 0xe434183930e2a 0xa9406d810f0312 0x167c41685c30c72 0x1ae447d8c250fea) (w 0x75429b403991a2 0x227425881ce8087 0x324403e80730572 0x18fc06d8189024a)))))) (q (q (q (q (q (w 0x338433f80ff0202 0xe443e834305a6 0x23ec2888c250fea 0x219c24486b911a2) (w 0x126409b85391136 0xe7453e4039909a 0xd7203ec6a10d3a 0x2dfc12e4137875e)) (q (w 0x1f820fbc62d0cb6 0xa8e40288810b62 0x2e2152c5931829 0x27943f6435d8916) (w 0x141c34944799192 0x120e241852a88fb 0x64a244c6cb0cd5 0x64e34885d10a0e))) (q (q (w 0x1a0425580010959 0x173c27f86888003 0x9742e9868e8917 0x7ec1d644b18e2a) (w 0x12440488454875b 0x12462e783e909fe 0x14a229bc1a505e9 0x19141d6454b877a)) (q (w 0x35c26a83da875b 0x35e17389d706ca 0x34ca01dc03b15c1 0x19a41a543db85c2) (w 0x54e19f81528697 0xc42231c33b08c5 0x167c2824311821e 0x14162cc859689ab)))) (q (q (q (w 0x334a2c9c33f16e5 0x18e41244597867e 0xb1e0d082c68493 0x2dfa2e7c63d0ea9) (w 0x16642f145d18c8a 0x122e31c848a8ba7 0x2cea1e9c3d31365 0x1f8c63b45e384ca)) (q (w 0x19a62c48d448bd7 0x34aa33bc643157d 0xf44676467d8fc6 0x65e16d81968cff) (w 0x106a129c34104a5 0xd0427a441b89ae 0x105e5de841689eb 0x1c0a217c6b9085d))) (q (q (w 0x162c109468189ae 0x1a161e88c808d07 0x101228cc24f0a31 0x1ae42d8440587a2) (w 0x1a1e3188b5c8b63 0x131a344c0850e15 0xcfc12544c78d72 0x1a4e1e88d7a8497)) (q (w 0x1dea379c33f0ee5 0x18e40c9470b8316 0x1c3e59e89fc8327 0x25721e4c7e30791) (w 0xb1a3a4c63b0722 0x12840cb42c78c72 0x13d631c84f4832f 0x9f23aac3811a61))))) (q (q (q (q (w 0xe44263427d81e2 0x1a4e59e8692898f 0xea20c9c7150325 0x207a3b9c39101f2) (w 0x196c33c477b875e 0x19e638a868d0d1e 0x18b432d804704b9 0x107406141938326)) (q (w 0x160c433849911a2 0xe419f88ed0042 0x21f43be88668187 0x23b401c80210186) (w 0x97438a8b68883b 0x1a3635c86c70dfa 0x179c3dd854f0d65 0x40c44d80ce8a9f))) (q (q (w 0xe2a347c20919c2 0x23ec4168c3f0d72 0x107446e80390d1e 0x234424c89e50fea) (w 0x30e43380c310fa 0x136c1ef894f0d21 0x107661287f48717 0x1072347c59f1271)) (q (w 0x23ec06186fd9a72 0x74a3bec87d11a2 0x18ca3cbc507153e 0x21b404c84570046) (w 0x17ec2e585c90e16 0xc3c59c86310d22 0x5a40b186b50266 0x18ec44d88ed09b6)))) (q (q (q (w 0x62448d85fb8722 0x40408187f501f2 0x23ec0618ce1184a 0x18ce468877d0a72) (w 0x257420b82a71139 0x3e4153c3911202 0x21c4688c250fea 0x18ec31983410b4a)) (q (w 0x1802319c8fb0186 0x239a300c4990a6a 0x213430086b5935e 0x167c3be882d04a6) (w 0x23742e1863b11f6 0x94e46880c30c66 0xe444bd823f0d19 0x20b40be81830fea))) (q (q (w 0x14a2300c6b90c76 0x180435c865705ba 0x2414061825301fe 0x2bbc1a442dd91a2) (w 0x126416e8509105a 0x102a061c0c304a6 0x1ae432b87350ef6 0xb76572894084a7)) (q (w 0x31621a4c13302e9 0x6b441746018306 0xf8c25441ad87c6 0x4f40c4867d0bf6) (w 0xe417680db0932 0x241408180c3018a 0x21f420e88dd0a22 0x234447d80390dfa)))))))) (q (q (q (q (q (w 0x115c1fd89c08bf7 0x1e143c7886d0ea2 0x14e42af85350b1a 0x40c24c86b50b3e) (w 0x146c43e8511120a 0x1894005458d8b86 0x1e142a9886d0ba6 0x30c06d84990a6a)) (q (w 0x2e2e1851b0b3e 0x2c47381df0429 0x19f401580250b1a 0x30c09e83910312) (w 0x2414081863b05da 0x1fd437e887d0a22 0x23ec01c85fb184a 0x20aa005c84d11a2))) (q (q (w 0x248401c42158baa 0x65411f87128b1b 0x2d6c5cf85e7105a 0xe4435c8b8312f6) (w 0xc622f3c00b0072 0x239c2c384a907c2 0x140c25e84cb186a 0x12645ad894108a2)) (q (w 0x226c476863b0cae 0x13ac06180df01ca 0x2f1a18cc6b90fea 0x2b8a25ec4e50b0e) (w 0x1bdc25e86c507ee 0x123c2e48607055e 0x1acc0ef8531047e 0x126412983b711ce)))) (q (q (q (w 0x1ae4416889b11da 0xc644c285e9050a 0x30c06f80e5105a 0x163443e85e70fea) (w 0x2134005803911ba 0xa6c26586b28633 0x167c2ad86030a06 0x17a43ec8c010b86)) (q (w 0x1ae432b8a8f130a 0xd72272c82d097b 0x139418c435d8146 0x2e468800b0072) (w 0x1fba01cc14510d5 0x273a0a2c86101ce 0x6141e3429f853e 0x214344873e8633))) (q (q (w 0x3382042c4950316 0x1e4447d86c10206 0x824473858f059e 0x23b401085831136) (w 0x2c4bc80e901c2 0x8fc2a742cf8186 0x1c5433c897b173e 0x1aca272c6b9105a)) (q (w 0x1ae42f483b70ca6 0x153c3a183148ab7 0x13944bd861b047e 0x195c35c855b0e2a) (w 0x2143e94315905a 0x20b462982af0632 0x62418a88fb0742 0x842c180e70fea))))) (q (q (q (q (w 0x2c4bc80db11da 0x14e42c843198186 0x1e4c5f3866b0632 0x157c1928cc30d96) (w 0x226c1048499059e 0x3a407088ed0042 0x30c005897905a6 0xc52167c86711a2)) (q (w 0x842c180db0312 0x39c3fa88ed0016 0x3fc21a43158186 0x144425b88d101b6) (w 0x2c24c831511f6 0xb3c061886711a2 0x2c1048930859f 0x1ae42974315859e))) (q (q (w 0xc6600582cf11a2 0x21c20e863b054d 0x36c18a831911f6 0x2c01085830186) (w 0x2e16788d111da 0x2782061c985082d 0x161442342a799ee 0x12aa167ca31108a)) (q (w 0x160c24c898b0716 0x232a18ac00b001a 0x1fb218cc8430b12 0x1d5c61287dd0b16) (w 0x16244754325801a 0x187c345438b90a2 0xca42e587890af2 0x1ae420585e112ea)))) (q (w 0x282a20bc6450cae 0x1a743518dab077a 0x12c22c84610a56 0x126428884b71382) (w 0x83b 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,144296340892041806410864814867705147834388),(2,1182075622925584638699248678375628351238979588),(4,4685909891720273322016),(5,139096274690133),(6,66527433515093),(10,119860593524869),(11,77075810226505036154028182),(13,119860593524871),(15,119860593524883),(16,761166618121920597),(20,70126220757663846895992982),(24,10847144917140509089798),(25,14315123785353289572356),(26,69827377856572),(28,9371756723147742289941),(29,108313439338637),(31,604186074354943536044875022504),(33,1044962114592628775),(35,9335097462319832473769),(44,76774980796214072717869191),(49,76473118411300978417803400),(52,9740317738225044078596),(58,468429893160902701),(60,315819923719697673369051389503997968785544),(62,314473646016437503046470615084),(66,42041541455247345005129325713986584721),(68,27808430067862573416587269),(77,4219246330294658346999938901147780),(87,391858251249393671),(91,53199119357155448965939336),(93,8781695141208258961583),(97,626471411142615977805137330324),(99,55314591859408530156462101),(101,8523224525001905586323),(102,4686035998007800537120),(103,16617317556470261567869634688198017030),(107,619043772641100309865040404663),(119,468430992672546863),(145,702631369247752277),(148,10134519928),(150,123615875171906914477318165),(154,9224371956933029240979),(155,140200551743650),(157,9371509005375081455669),(159,100615448461408),(160,8117378109642684268596),(161,9224475540824038006938),(162,8486313007608073199637),(165,51131451678741),(166,906210193720700407676339077161),(168,262473513614020486333089488900),(169,104465886945415),(171,140204712902839),(178,9076843046387410395302),(179,7564052382712138514580),(189,110621398517228526578942012),(192,1135026966690889852),(200,348491185633619225716220577145691166810274),(201,5132024103121221598290560886784157),(202,9408654724793481052317),(203,391843405895991315),(204,222108194734179),(214,463926292660953093),(215,140202699489376),(219,1842030525804879918),(220,10773348923201055662084),(221,1819512527802261548),(231,810742502202318980),(232,9003056068993060544676),(233,549700692219197857197966205078),(236,17614218290707897049534109230584750124),(237,1099004218327802025),(240,69827176136751),(243,5172588922931881048809895034667170),(244,10847144907794660253702),(245,1099008066954502340),(251,626473529050426283464194359458),(252,572017632124526614),(256,819750800968704134),(257,21104030009139818081447655068085469228),(258,1035923583082487942),(259,1035927981732978822),(261,76776124593445627868979326),(262,119989097627488584571437060),(266,1076416942568824873),(272,454896551270432809),(273,572010485164728400),(275,50583374045252),(277,1107986675685277862),(278,4685941425714160394281),(286,1035947774888738918),(287,140202699489400),(288,224307217989731),(291,125907236135081),(292,1139536614974103716),(293,9408979014203959746722),(297,1148557008704020642),(299,1153061707239063735),(301,1031427681043259561),(302,102266259734690),(313,5192928284428498043068340424245405),(314,633901773675207329297907171490),(317,2069045968353243100729199479398406),(318,999920074294010003),(320,8744747577974843482260),(321,76471494859125663271723153),(327,30239925592079),(329,1319612968828518444),(335,76774980719650129333895310),(337,633901773749034834687433293852),(338,1099008066954502308),(339,21103563402289821823983136526930329604),(345,1576329145255452749),(348,139103590449316),(349,1153051262549614759),(351,279256165937225769),(352,837766848812695697),(355,139103590228131),(359,1035953269896061033),(366,77380661434362020106969276),(367,824253301151547554),(383,4685941425713019543593),(387,846777897163456660),(392,10134519862),(394,626471413061293541944122318868),(395,140754602934447),(396,1035920281392980064),(402,68914970526673998346641493),(403,9799016568),(407,855785096552431766),(408,38387158345452511360991261),(411,1135000024628928636),(419,69825297096763),(420,8191340761509778399382),(421,1837537925454864445),(422,1026903737162039396),(423,6789217066326187851933),(425,3837314625581896466439),(430,932333093527847048),(432,9076897086833086128283),(433,311992929939422362203222278210),(440,42540468506034024875989613248339148936),(450,5132053815797784654234914101256263),(453,9371981909726180876393),(459,8486204905274097721429),(468,1112492474403037332),(469,105015642824869),(470,1040432131183337622),(473,86321663098976),(481,102266461036706),(484,252566065286988412263367589892),(487,88255274419400942389723140),(489,32039670540121858879045636),(490,69827377741871),(491,887298196832829572),(492,896305396087570564),(493,125906363785349),(494,124804368744580),(498,1459212463857246212),(499,1459221259950268420),(503,1076487319165960318),(506,101167352037439),(508,1468220762757849094),(509,1468229558850871302),(512,574473699137772625688639185032),(514,262474421489161483201370275844),(515,17614360195764928077432756408097587204),(517,140204712976574),(518,212945636320753039272520499204),(519,7748456756011550802067),(521,486445391383175204),(523,77078356097896026480238754),(524,906210194384796718875747663942),(525,73751264213558706180432020),(526,38386973832974678077390901),(527,15053020595190753755202),(528,923326993851793540),(529,16913244316),(530,9297866160213721120892),(531,932334193106534532),(532,2028404387190916764624879892971526),(533,986377388634980484),(534,468412297619251205),(535,9408978992213727133853),(540,463922444504784918),(542,572025878663061566),(544,572024227046481959),(545,89618654216292),(548,1153052362061488304),(551,123314344747336099095494722),(561,1040432131384615062),(563,727940178971584252433408524311),(564,38387453479846891496267846),(565,563003285842878496),(568,572013781216305193),(569,9371842310234642235534),(571,10805313564),(572,8412417914134711648309),(574,8523224525002107011222),(577,436900846203306001),(578,563003284902903825),(580,262463237855265752722788368388),(581,9445872513899338244253),(584,1139536613564719249),(587,626473226745202394264494555204),(594,9445881522749001294014),(600,633901772789696058665725083805),(606,1148557008569802914),(609,382836208453361669),(610,52232909922324),(611,77078355904207155763118132),(614,74357940935342691024781490),(617,139652943691931),(618,15369609380),(619,1098979476296196244),(634,139103590326441),(636,110016861721360227189096492),(642,15503843494),(643,105015642783906),(652,77078356043826441867206806),(653,9335151509363181977757),(656,99517144998038),(665,544992186539229222),(667,270245118056177705),(670,55528894382125),(671,1148519070989205558),(675,32040297805993102333558828),(677,436900847075975229),(680,5192923322689463487414233655967764),(683,1062977070777794724),(686,633902378470266635574729736348),(691,138548599619708),(695,549913919243585091562594045135280276652038),(696,6862949995027451101320),(697,14610298722576773791788),(698,828755250706038932),(701,1071984270166769830),(703,125906229469331),(713,1044935730206638215),(715,1044935730676441223),(723,9297839136966555172918),(728,9408979023552895533213),(729,17614299425298978765985462970919084038),(730,572025878663045173),(731,262474724200294771623815618598),(735,1639370194458083372),(736,1639378441399271468),(743,1044961022799421573),(744,1044962122311065775),(745,135255434215631),(749,1139536612960837796),(750,1648378493358686254),(751,1648386740299874350),(753,4575283464424686755886),(757,1918587496001439842308),(759,631419546256495266526410383522),(763,140203236565158),(764,129757741392005),(768,572010483016982557),(799,2028451434957260068077355105665030),(808,3136216737647807332357),(810,1824013929413140486),(819,3173137230899041058820),(820,4464575966839121977352),(821,1819512527668027438),(825,609126650177158998776142250116),(827,77078245444448234050519202),(829,604186074354943536044875063464),(830,1918587497101152796676),(831,3763487110841554223108),(832,74357940746170613403664532),(833,4464566955791106752548),(834,32040297760945562395926534),(835,9261094287949012394078),(839,1139544861513105604),(841,15053115172981817532478),(843,262463237929061735117369688068),(845,752167665607172197),(850,38387453524891684802445374),(851,12396648911232129663009),(852,828755250706038917),(853,68726725238869),(854,53330475032593),(862,1751936540138848260),(863,436895898602283028),(864,1769950938648330244),(865,574473698252265855907775185030),(866,1787965337157812228),(867,9408839379524223475862),(868,1751958533056086060),(869,1823994134176776196),(870,3318039),(871,1842008532686258180),(872,7748447747163028619411),(874,91812912316438),(875,756690507694317608),(876,1148555359436914863),(877,626464157218677832465591206033),(880,3252501),(881,563000534983155748),(882,3318037),(883,3350805),(885,1010191112170141293344006373442),(886,37782953708079374922121269),(887,262470492037476332793191841836),(888,3350807),(889,824251651280052371),(890,67623992074276),(891,441397847418920998),(892,3318043),(893,569508035411300763278066368540),(896,32947139744644019507281964),(897,609140250592629665003625169044),(898,77078356052834191414673556),(899,3350817),(902,3252517),(903,4686022489958167199788),(906,1139514621251829917),(908,3252519),(909,10804756496),(911,9408979018605227597986),(912,1769972931565568044),(913,1148522920018280610),(914,1783483730447679532),(915,77078356043825342087135260),(916,1819512527466643500),(917,1842030525603495980),(918,53332018634781),(919,14352044320389790793794),(920,824254950620340386),(921,837764099563708551),(922,1153061709319823535),(923,307041168527758110209454997532),(924,828750302903713925),(925,9408884439714383839398),(926,9408979015304477073461),(927,38552277396534929782225582266392912008),(928,69275675443252),(931,828750302433935495),(932,1139511872942481555),(933,1148557008570138820),(934,3318085),(938,68725181423645),(939,1026913082138239072),(940,3318087),(942,14942340130748496445506),(943,544996034964398118),(944,14610298737421724516418),(945,1139538264443338916),(946,1148544913740587177),(947,1139503075641204841),(948,32039854998555396720312336),(949,3318097),(950,9371972902526926135401),(951,127555698237603),(952,8412526037911579992116),(953,1139546507760279709),(954,32040223973969267557703684),(955,77380587552798584462811218),(956,9334908288592877379741),(959,3318111),(960,2535563670948496279326199804018734),(961,36573732677505322381123604),(962,9335151507164830122189),(963,15053110685878018850874),(965,572025879535558743),(966,936844940499099784),(971,549700692145365843807141281937),(975,1026900988382969956),(977,851279847053607069),(978,80273342496852),(981,1134987379439861884),(982,1143994578694602878),(983,80273342496854),(984,819735405523927094),(985,1035908187637710950),(986,80273342496864),(987,810728206269186100),(990,657604719426961424),(1000,302090316577803481804960055340),(1004,1148557008569802909),(1009,67),(1017,631424986976067851716553605270),(1021,1040432680737775752),(1023,15053034108739421585474),(1027,9076653871010986516646),(1030,32040223973969267557703701),(1031,563007134804648013),(1033,544994935452770340),(1035,68726255427661),(1037,9408979010355669147810),(1039,77380587633839737786450082),(1041,563003285440184340),(1042,9335097462319832539309),(1044,3837377668281373466665),(1045,495452590638030889),(1054,2150098844208105591415719610859524),(1061,441403896880578610),(1067,2150098844208105591415721020260358),(1085,572025878461669447),(1092,8560329705973257527462),(1094,8560329705973257527465),(1096,77075810226508334890238102),(1097,29140279623709),(1099,572025877991931983),(1102,80273342496888),(1104,9445881513402213130416),(1106,9445881513402145570985),(1138,140204712976567),(1143,68725584339004),(1151,463924093772251215),(1153,69827377741886),(1154,51682885672982),(1156,468429892288651341),(1157,69825297276990),(1158,8523332619641111781512),(1159,108313439240333),(1160,1071984270166614182),(1161,67624126308374),(1162,69825297047574),(1163,51682885394454),(1164,34088551882774),(1166,6936791011218812985484),(1167,10134519892),(1168,17114259637),(1170,130300450209876),(1172,495453140528439366),(1173,51682885673030),(1174,9408695258289840373902),(1175,1135011022027194523),(1177,105015844151461),(1179,1148519072331612310),(1181,2287666511357753499685),(1184,9445881522748867313852),(1185,722988418740655753939327975428),(1186,69827176415287),(1187,1026887242541228128),(1189,855770251199168654),(1192,68723436593188),(1194,30240126828564),(1199,828762948495548566),(1202,68725181653069),(1203,9445872513898734067869),(1205,31435797989182994966487072),(1206,81919253839900),(1207,101708449873960),(1208,833251696594714652),(1209,1842001935952134150),(1210,1148522920622260386),(1213,1153060606586618013),(1215,8781695141206178586793),(1217,7010591510958125162646),(1218,1139514621721690274),(1221,47834460618772),(1222,69825498669118),(1224,8560118007651766681736),(1227,1040432680804884615),(1228,10134519894),(1229,563017030140600349),(1230,32989040254996),(1231,69827377725500),(1232,69822679760934),(1233,68725651243059),(1235,13540387581146570522690),(1236,274854729019115366590001463342),(1237,34088820334630),(1238,68727664844845),(1240,9445881522749001547998),(1242,91813382119477),(1244,16912310364),(1245,436900846270783557),(1246,32989040255012),(1248,572010484829143110),(1249,53332488618001),(1252,34088551882790),(1254,468430991934283783),(1255,76774980719648480066453646),(1261,3837377660034230853670),(1263,69827377856604),(1264,69822679785510),(1265,414377900465627165),(1267,77380034150464824210858076),(1269,68723033915412),(1270,77380034150470326601253037),(1272,833265998501306502),(1273,1148555905367113890),(1274,68723033899040),(1275,114905475416096),(1277,572010484829167686),(1279,563017029335531597),(1281,81919790981188),(1282,9002857885867559002276),(1284,9003056068993059692581),(1286,68726725247027),(1289,68725651431484),(1290,563000536661000252),(1292,436895897662758932),(1293,9002839869819446468756),(1294,9224227824150620029085),(1297,69825297104947),(1298,572008833883758630),(1299,76168082578372321199407124),(1301,436896998315434013),(1303,609126650398519927660924878935),(1304,1035953266741813289),(1306,1148553160883396798),(1307,68727664812061),(1308,47832917008403),(1310,9445881522749001547966),(1311,47834460635158),(1312,30240126844950),(1313,572010485164728352),(1314,68727664902197),(1315,563000534983155732),(1316,572025878662783005),(1317,1144006670839177256),(1319,1148553160883421371),(1321,113260906021007),(1322,936841641964216462),(1324,7010483410271739207822),(1326,563017030140862524),(1327,32988100558865),(1328,67626274054214),(1330,572025878663061559),(1333,562997787881611284),(1337,66497856833787026402869393),(1341,633901773896676362166604251298),(1342,314470321470415540720478142508),(1344,8486529173794392449040),(1345,9076838540034976899143),(1347,563003285574426644),(1348,1040432681274720431),(1349,9076843046387409870919),(1350,8117414171977224265876),(1351,1153060609606852796),(1352,6936696433976766726237),(1353,6678392459754866384978),(1354,1022420481855627428),(1355,140203236565190),(1357,9408911461862038323366),(1360,8412508017467434606692),(1362,1107986125795221654),(1363,74357498236005667501957255),(1365,8523251547150365401238),(1366,8191183131675536392342),(1367,9408654726442077364369),(1368,454893802491289620),(1369,1099005867797004493),(1370,562996688168853533),(1371,69827377872958),(1372,626471413061253001856599474333),(1373,1135033560404377661),(1374,4464575992129231691817),(1377,69825297080375),(1378,465521072037195040879723323460),(1380,752191854459879465),(1381,6678428501746964791380),(1382,454892702778163205),(1386,53332421550148),(1387,572010485097168925),(1388,572010485097603104),(1391,8191210140627239051399),(1395,69822679752751),(1396,247725470047715335),(1397,1144034165945630846),(1398,67405289081771745413832844),(1400,572024229798355023),(1402,16912310332),(1403,8389484636),(1405,68725651243067),(1412,37480722203628425615786028),(1416,3099395315889445421062),(1419,1153061709319749815),(1422,30239858483222),(1424,68725651152941),(1425,1153060607526084765),(1426,8389361723),(1428,33539064520742),(1429,468430992672219143),(1432,262473817100029646078455365636),(1433,3837386691975785865248),(1434,486445941273698372),(1438,8523702366),(1439,8523595835),(1441,626471413061253009550160543838),(1442,1026940575633997924),(1443,1044943978355630216),(1444,572024229395554336),(1445,69827377455136),(1446,108312969494662),(1447,468396903785209861),(1450,1148555359436914878),(1452,1148557009576755388),(1453,1148557007965880501),(1457,572024229395554366),(1459,69826370846779),(1461,828755250706014353),(1462,66800715437450194964250757),(1463,932341890627543180),(1466,1837529677708247086),(1468,1148553160413692070),(1469,1819512527466668073),(1470,69822209974304),(1473,140204712566957),(1474,119860593524822),(1477,563005484933161020),(1478,38085074311363111413989420),(1480,68723436609568),(1481,9408947493957323702462),(1484,2576128491365168170659189658861612),(1486,50583642480708),(1489,468430992873914404),(1491,463926292258414633),(1493,14631444600),(1495,828755250907365524),(1497,122408425186410819356295234),(1499,563003286044188704),(1500,436895898266763281),(1501,68725987065885),(1503,9297978721614351212598),(1505,68723637747741),(1506,68726725247067),(1507,3837386668332997222436),(1510,69827377872990),(1511,66498484090639526938181777),(1512,936844940499099788),(1514,68722698330144),(1515,3837386693622704234528),(1516,9076626847212990808211),(1519,1468220762757849127),(1520,4021840609817492029444),(1521,269901155104287026273338302525),(1522,4021863141561068118101),(1523,56628540227631),(1524,463901001544548359),(1525,468430992672694351),(1526,9408902454111483855017),(1528,130300517253180),(1529,1002768005627685544232784904196),(1530,1148553160413692102),(1532,53332622876701),(1536,1153060609606852828),(1537,8523224525002509566087),(1539,1044942874816946247),(1542,62870636653085369849487496),(1544,9003056068993060610221),(1545,1148518522240155798),(1547,68725651120160),(1549,463901001544704022),(1550,69827377668125),(1551,68725986992195),(1553,122602056810525),(1554,572010484829167645),(1559,1148545463832297679),(1561,1031427680908943508),(1562,1153061709118496990),(1565,549493036112338997),(1567,140204712960220),(1568,3689691126247949647876),(1569,29140413816852),(1570,46732801359901),(1571,46732935602205),(1573,140754602811582),(1576,140204713099439),(1577,69823015346224),(1578,828755250236260497),(1579,8523538499),(1580,69823015346208),(1581,7674606730970861240456),(1582,8389492795),(1583,69827176546359),(1585,69822679760918),(1586,69822679785494),(1587,69826371108919),(1588,32988570296337),(1589,1153061707238989887),(1591,68726725247029),(1592,68723033915428),(1593,7563957791726800871560),(1594,47832447107091),(1596,1062977070777794597),(1598,53330475188253),(1601,1148555359906676919),(1604,8523224525002509721750),(1607,8449437548707872800916),(1611,262474118076966323544475885574),(1616,119860593524820),(1618,99515802632276),(1619,86321663098964),(1621,14315123789751604518916),(1624,824241753930367072),(1625,8523251547150365376678),(1626,9408911461862038323398),(1627,10134519904),(1628,1148545463832068262),(1629,2576128490155799620174094440783916),(1631,215421516141055859897210675204),(1633,15089819494550180372486),(1634,563003285440069692),(1635,10256777048639016419346),(1637,170161456337575601869779096912309474443270),(1639,828750302433935505),(1640,2535563673064706809012201162506256),(1642,15053110685878018891834),(1643,563000534513369133),(1644,391858251249369095),(1646,68727664771117),(1648,572010484829167638),(1650,69826371084375),(1653,1139511323186765957),(1657,53332622811168),(1659,252559716987521837668862312452),(1660,8486529194685113376822),(1661,1135008822265348150),(1662,12876304794493026664514),(1665,2150158271677774314969489413120046),(1667,1639378441399214124),(1669,1071984268623061157),(1671,2028404386586195586886435954900998),(1672,572017631654699070),(1673,572017632325853246),(1675,119860593524832),(1676,1153060608801571021),(1679,14905446626106859135008),(1680,9445872504003733618864),(1681,454892702778335252),(1683,21104029996757394931255398484823957557),(1686,119687567288493311217205314),(1691,104465954168998),(1692,139100503318685),(1701,549493036447842323),(1703,423386199232012307),(1704,8191336257911895941255),(1706,104465886945446),(1707,3837377684775725506565),(1708,4464575992130506661895),(1710,55617340021349719261298740),(1711,15089936610131060293671),(1712,752170963067977783),(1713,55617340012335922936791142),(1714,17613609726801645310645872814238875652),(1716,1153060608667254845),(1718,262474118076930293647676858374),(1719,1819524075560099884),(1720,8389484597),(1721,8052374130474456311964522525278231),(1723,563017029469773901),(1724,8523251546600273920150),(1726,1108016365720846502),(1728,7305658333200229924999),(1732,55528894341140),(1733,468400752277233669),(1734,1135008823070654518),(1735,1040435979809628310),(1740,1148518522441482390),(1744,7181320242),(1745,140203236311206),(1747,29140078370836),(1748,9408695262138332397718),(1749,3136189716049103593478),(1751,274853518949503037197898629126),(1753,3136266277794537988117),(1756,243207025671061508),(1757,319785261900906500),(1758,262474119626695511910847709250),(1760,119688268305299409180672066)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2745328 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9ec27384dd0d09 0x10d624c84b70096 0x126428889c1083a 0x1f8c46c875709cb) (w 0x343b882cf0abe 0x1394421452f8016 0x1db4297858b1092 0xc4c19e8771082e)) (q (w 0x157c3f187670b06 0x14be005800d059e 0x34167876704a5 0x153e005852f0686) (w 0x270451280430d45 0xe843ab80438a22 0xb3c2c1849910ea 0x210a2adc00b001a))) (q (q (w 0x162c4b783a10086 0xbb42a7876d0ab6 0x1264167852f0686 0x14be005800d0b06) (w 0x2bac28d80391315 0x154c1ef85d30f0a 0x342c1803f04ee 0x170c15285350016)) (q (w 0x1184387454f8c72 0x126428889c11686 0x345a2adc6910c8e 0x14d431c85d30f0a) (w 0x1fac23b81688b1b 0x136c2ad885d01ce 0x153c4c580db0952 0xfc12f827704f2)))) (q (q (q (w 0x126419e8645082e 0xf7c152855f0ece 0x170c31c85350aa6 0x2c00685830a5e) (w 0x19642e98aea882f 0x18e424b458f8c4a 0x100c30244978b86 0x5942bb81fd13e2)) (q (w 0x189432d825d0bca 0xd0c4128301092e 0xa942a983df082e 0x1d9c2c184990a6a) (w 0x170c31c800b001a 0x51425541fd8a5e 0x100e61f84db0932 0x16244b789e312e1))) (q (q (w 0x2a3c26d842f0806 0x126432b86b9187e 0x340fe852f0ece 0x100e19e83130016) (w 0x218447184e50631 0x105e005800d0fc6 0x1a743088dab0001 0x2414025856119ca)) (q (w 0x126428889c1083a 0x25bc4218001801a 0xe2c20b85891092 0x1f8c189833d0806) (w 0x340fe852f0a72 0x36bc18a44038016 0xe443518647092e 0x1fbc1d089450202))))) (q (q (q (q (w 0x30942e1863910ee 0x144425b89c10096 0x319c4b744178932 0x270420b85890ac2) (w 0x1f8c00684990a22 0xe2c18c800b05da 0x7f42018343097a 0x2c00687670a5e)) (q (w 0x144459e84e483fb 0x262c50482fc8807 0x342c180e706ea 0x3140c185ea8a5f) (w 0x12ac13d8529005a 0x187c53d84db0952 0x12c6d18cb50542 0x12dc25a83d107e2))) (q (q (w 0x157c3b385830932 0x30d428485e10816 0x3416786570d72 0x2c00687570016) (w 0x20e42c5887484f7 0x17961d080428b23 0x13942c88d390ee1 0x270459e83d10bca)) (q (w 0x12643ab83250a22 0x34167855f0b06 0x3413d876d0016 0x22842a7427b8016) (w 0x2c00685830cf6 0x9ec29a85c30c72 0x26140fb8496859f 0x18e42a983df104a)))) (q (q (q (w 0x14d42e886450b86 0x153c35c82ce864b 0x9dc3128496859f 0xa9424c803f059e) (w 0x18e429a855307be 0x342c1827b0b86 0x18940b242cf8016 0x261426d82bb1802)) (q (w 0x154c1ef87770952 0x5962e186390a6a 0xaee3b384bd11a9 0xe4424b87850b1d) (w 0x59427586b90ff2 0xf7c16782bb0952 0x160c24c85350aa6 0x18e4005800d0ece))) (q (q (w 0x31020b2c27b0b86 0x149c062804b0866 0x1d2c28484b7096a 0x12ac254802d07be) (w 0xc641c58c3f09b6 0x2c006849902ca 0x16320b2c27b0a72 0x125c2ad86250cb2)) (q (w 0xa942af825f04ee 0x154c1ef84a909b6 0x9ec2e186390a6a 0x59424c800d0b06) (w 0xe441c242bb8016 0x12dc02587e10d0a 0xcc456a84e7167a 0x160c28889c10bca)))))) (q (q (q (q (q (w 0x12a426d855f001a 0xb3e3f1800b0932 0xe4428d83a90b19 0x21cc1d0814b0fd6) (w 0x36c25481fd059e 0x5942a983df1316 0x14d415d803f064a 0x1d9c13d85c30c72)) (q (w 0x1264005800d0b06 0x158421a88608297 0xaee1e8800d08c2 0xb3e31386350665) (w 0xfc1ef8277092d 0x1a1c16785530aaa 0x20e201fc5c30c72 0xfc1d088770b12))) (q (q (w 0x160c15d86a30732 0x2cf44e0827b03fa 0xc6428884b701fe 0x12640b2800d0296) (w 0xc1418a403f8016 0x154c313870301b6 0x7f43b385830572 0x3fc13d85c30c72)) (q (w 0x52c18c8511096e 0x2c24c8165001a 0x16243ee42b9807e 0x125c06d83910df6) (w 0x1a1c15c83df1316 0x309413d81fd0cc6 0xc6428884b701fe 0x12640b2800d0296)))) (q (q (q (w 0x20e215cc03f0016 0x105c2c4856118ce 0x27041e8803f0572 0x5940a583190a22) (w 0x9ec005800d0932 0x12642f28402807f 0x52e3f1800d0b06 0x4bc25680db02cd)) (q (w 0x11541f5842107be 0x172c24784ff012e 0x4cc0a1851a82cb 0x5942c783ef09fa) (w 0x142438a80290b96 0x28fc25a87f901fe 0x21ac1f883ff1456 0x17442bc88d5106a))) (q (q (w 0x160c24c8765111a 0x7d4322800b001a 0x7d416f4143807e 0x146c105869082cb) (w 0x5960b285cb0726 0xfc0b28a2b0ff1 0x235428288e510d6 0x68401f81f511ca)) (q (w 0x50e0a1862d0c3e 0x1f5c166849500f1 0x33dc14383cb030a 0x21c0dd89c903aa) (w 0x3a429e86cb0312 0x2bc169803901c2 0x23d443588810f06 0x342c1849911c2))))) (q (q (q (q (w 0x17ba01cc7e30412 0x32d428e83c313da 0x102c2f08c35075e 0x235203cc6570d72) (w 0x6742bc40398072 0xe42f0864100f2 0xfc005800d0b06 0x22920b2c1430abe)) (q (w 0xebc1e1825d0b96 0xe435c840b18a2 0x50c2af803f0016 0xe60b281a10c4e) (w 0x223407f83f1147d 0x342c181f50052 0x23842c288ea8053 0xbf42e48d688287))) (q (q (w 0x5962c28543047a 0x1464139881d085d 0x12ac26d816508f2 0xc4c0068dab1316) (w 0x147432183b5094a 0x12dc25a804b01fe 0x126435c8b170a12 0x161443041658016)) (q (w 0xb34042416790be 0xf2c0c280859502 0x6ec4e48cf7050e 0x384074853d0d96) (w 0x2bc16980db028a 0x238c43b88cb0f06 0x160c24c85851042 0x59c3f1803f0412)))) (q (q (q (w 0x2120a2c00b001a 0x98413484330162 0x27417a806b1882 0x15bc33586d30952) (w 0x1b2c35e844f0dba 0x3840748cc30d8a 0xb4c0678be701b6 0x21d423c88ff015e)) (q (w 0x235c46c881d1192 0x160c24c8165028a 0x1f8c0a1803f0412 0x2c006803902ce) (w 0x1ae19f80168073 0x2642042c9471195 0x206404382df067e 0x7d42af85830296))) (q (q (w 0xe64351409d801a 0x15ec31a85d50672 0x12dc1f880ff0afa 0x2c628886451382) (w 0x342c1849910ba 0x153204ec09d03ea 0x18341f084a90ffe 0x344434f82f3083e)) (q (w 0xa446298ce50d46 0x3a46618cf715ce 0x27843c180af1472 0x52c46688730742) (w 0x33e3f1855f0932 0x52e42985e510b9 0x33c46485e510e9 0x342c184990296))))))) (q (q (q (q (q (q (w 0xe401f8209013a 0xc4c272409d8016 0x16140a288e31196 0x3404e81670fc6) (w 0x2782067c00b0072 0x232400089c10ac6 0x3424c88d711b2 0x2740b380cf0fc6)) (q (w 0x60058039001a 0xbd4120834b1875 0x2204169812d0952 0x1264451898b0052) (w 0x36ec25b40398abe 0x27628885e51382 0x2ae40578285054d 0x136c04e87eb10e6))) (q (q (w 0xa407080e90952 0xe44c5852f0fc6 0x157c29c82090932 0xf7c15281a3008e) (w 0x1e431c85c30aa6 0x160c01f8535058e 0x52a01cc00b001a 0x1e401c886b0052)) (q (w 0x14d402382c70932 0x342c18001007e 0x1cc40c940298016 0x12a426d8c3f0ff2) (w 0x1264023855307be 0x170c31c800d0b06 0x2c515803f058e 0x43c19f82ce8073)))) (q (q (q (w 0x1c541ef8496808f 0x141c1d887f9048e 0x43c19f8047126e 0x28ac01c862d0c6a) (w 0xe601f82c70932 0xb1c01c824b11a9 0x113a01cc03f0002 0x23ac44088ff025a)) (q (w 0x12a426d8c3f11ea 0xa400084991316 0x3a424440478fc6 0x2bc5f382f501c2) (w 0x23ac44082d312aa 0x1e63f1849911ea 0x25041b389bd0545 0x68c31380790d72))) (q (q (w 0x11c1ef85db0aa6 0xfc00685831456 0xa400085c30c72 0x68c17a40478016) (w 0x31143f540798492 0xd9c03c86270b62 0x21cc35c894105a6 0x18e401c804711aa)) (q (w 0xfc00082c70b86 0xabc4fb860a8073 0x1f7c0c18047879a 0x250426384db06ce) (w 0x21ac0a0885d0d72 0x342c186630072 0x170c31c85390016 0x12b201cc03f0002))))) (q (q (q (q (w 0x12c6d584ab0b66 0x270420e8b3d096e 0x1e629c84990a22 0xf7c17e81a30bb5) (w 0x126418a84ad06ce 0x2762e18639007e 0x31a067c5610969 0xfc1898079010e)) (q (w 0x158c1488cf6818f 0x12c1d089e10d46 0x14444e08079122a 0xfc104800d0932) (w 0x10a203cc00b0fc6 0xb4c05781e30912 0x233443983a113c2 0x3a406380791196))) (q (q (w 0x12643f1809d01c2 0x429c803f0412 0x1eda03cc0390052 0xe640a981890de6) (w 0x30942b087df0d46 0x144400684991382 0x21842fc803910ba 0x170c03c800b0052)) (q (w 0x2702000c03f0002 0x214c1d08a250ac6 0x218442e85110002 0x3424c803900f2) (w 0x106a000c0290016 0x1fe4014c7fb01f2 0x12ac2758341010e 0x64201cc49911aa)))) (q (q (q (w 0x12ac25a84db07e2 0x431d803f0932 0x30d428486410816 0x15e203cc6570d72) (w 0x1e404ec19d0342 0x160c01c85e10c82 0x3401f80010c76 0x1fec06140398016)) (q (w 0x18ec41a8341010e 0xe406d803f0002 0x1e631d80c28073 0x190404e82530001) (w 0x342c180390bc2 0x259c39340398016 0x1ae432b84db09d6 0x2a040408370813b))) (q (q (w 0x14b429381850a12 0xb0c2f486090902 0x36c1a084d700f2 0x1ae4042809d0956) (w 0x160c24c80390286 0x18ec01f800b001a 0x126405840398002 0x7d4005800d0b06)) (q (w 0x33ac09f409d807e 0xfc2318039013a 0x21c014409d8002 0x160c24c85e50fc2) (w 0xa61a08c25001a 0xffc13a85ff1219 0x3ec07987b5132e 0x21c3fd898500f2)))))) (q (q (q (q (q (w 0xf7c25584db0682 0x126401488191316 0xe4000863b007e 0x1fea014c09d0016) (w 0xd0426b8079010e 0x36c000863b007e 0x16143f640298052 0x309469c839700f3)) (q (w 0x4005800d010a 0x1fba04ec0290072 0x270461285630a42 0xe846708a2501fe) (w 0x214288809d19f2 0x3424c80390052 0x13d4000803f0016 0x2082000c001007e))) (q (q (w 0x2a6a005c81d0b0a 0x6740d088350bc2 0x7c00a83dc8053 0xb9c2f740398036) (w 0x6ac2a8403f8c6a 0xbf40da883c813b 0xac45be40c39b12 0x4fe0518178818f)) (q (w 0x28c0bc846f017d 0x51614d825c8283 0x28ba0a5c5e30a91 0xe642ea857b1222) (w 0x2c4307890b0d3a 0x2232058c6450a22 0x30a0b2c3dd07b2 0xde439440c38cd6)))) (q (q (q (w 0x193c264419186d6 0xbda0c9c515093e 0x18d4659420b85aa 0xfc42ea83990b02) (w 0x12dc25d81f91216 0x242c02141f98c8a 0x13425d40438a22 0x2c211ec1030642)) (q (w 0x69400240b183ea 0xe745bd40058356 0x12123c3cd078e 0x25ea002c7e305a6) (w 0x127c25b4249885e 0x1af436f80ec8497 0x12846a742698fc6 0x9d60c586da84e7))) (q (q (w 0x12da13dc3a10085 0xa8e1348db90942 0xa9e1d381d71391 0x12d215cc4ef0ddd) (w 0x42c06542bb9506 0x37436540cb867e 0x242c15d86a2858f 0xb7e04f80b88577)) (q (w 0x262182c10315d1 0x1cac5ba431584a2 0xc960fa8d548633 0x882152c6390549) (w 0x38c566433185a6 0xbf416b8b108697 0xe16050892c86e3 0x5e21c5c2d31835))))) (q (q (q (q (w 0x2840a0817109a6 0xe5e36a857c8283 0x16da1d4c51f062d 0xe9439443d183be) (w 0x312c1d4872287df 0x100e0c88d1e8753 0x105e1cf82b10795 0x2e9c2ef44038806)) (q (w 0x5c220dc7a11056 0xb1412e435786ae 0x10d61398268883b 0xbf222accfd09f5) (w 0x20a20a4c149028e 0xdc60d5822106e2 0x14aa231c06d0249 0x2cf447a40098012))) (q (q (w 0x14a4353852688f3 0x2628880088913 0x125e1bc82b70799 0x12d425b804b0d09) (w 0x142c2708528898f 0xb1616281408993 0x832269c33d0d01 0xd9c023420d8202)) (q (w 0x1c82023ca8f09b6 0x12cc1cb44d78736 0xed4192439787e2 0x12ce3ac871c864b) (w 0x30fa031c5a300c5 0x11e32b85c3008e 0x1c94365820d17d1 0xf12272c39b0376)))) (q (q (q (w 0x31413444ef8746 0x60c0c287b889eb 0x1c841b482f489f7 0x7a467b8717036a) (w 0x28e418f81030a7a 0x14020dac2d31392 0x5a40af8447099e 0x61452f41e98182)) (q (w 0x16ac2c4856c8a33 0x75c6b245218b5a 0x54601581508a5f 0x2fac22d86130969) (w 0x11ec02780aa8a93 0x13e08c81751296 0x15e42bb805f0401 0x46615483b88157))) (q (q (w 0x153642c800110b5 0x20542a7c0010f49 0x7400980190aa3 0x2e140008ca08ab7) (w 0x125416580c08adf 0x2a5c02f85f68b03 0x14de1bf853680bf 0x107a151c4350545)) (q (w 0xad43b4443589be 0x2fb435d860a8b1b 0x4437458f8b36 0x43c6c7459190e2) (w 0xdf44b6830a8b47 0x5922d6c2ed06ce 0x7d411a859300f6 0x22a2065c0cb067e)))))))) (q (q (q (q (q (q (q (w 0x6842be41658002 0x1bdc39045b1833a 0xfe41e987530b67 0x104c132821287a7) (w 0xb6439041a7834e 0x177c59587a10642 0x26f21e9c00d07a6 0x170c152441386ee)) (q (w 0x1ec41888d78854b 0x1e922dbc3990742 0x7440a85cb801a 0x1ec22e8c0190026) (w 0x1dbc19f8ab70742 0x742c587fd0052 0x176e2c180190026 0x4c0cf801d0b6d))) (q (q (w 0x110a0cfc19d0032 0x20842e885db156e 0x110c0cf80288887 0xa641085d10b06) (w 0x175401485511061 0xa600c8013003a 0x4c00e80190b95 0x10c40c44438b06)) (q (w 0x110c2bc86450f62 0x64009801d033e 0x208440a81a1033a 0x1eb43208d7c833f) (w 0x6744108029033e 0x64009801d0342 0x5f45488cd68053 0x1f6c070802b09ca)))) (q (q (q (w 0x2f9c4de83c5079a 0xddc55a899d05a6 0x1edc1ca87b10132 0xd0419f82af059a) (w 0x1354043876f0466 0x342c4800b0ffa 0x66c12788110932 0x209c4058259033a)) (q (w 0x153c41880290abe 0x110c00c8013003a 0x1ff408f876e8017 0x2c3d2800d0b12) (w 0x4c00e80290886 0x2a3a005c82d0032 0x1032014c6570d72 0x26616980e101d2))) (q (q (w 0x4c00e800b0f5d 0x1274255400b8032 0x68650984aa833f 0x15aa127c3a516cd) (w 0x2f1212cc56d17be 0x23c0af439589be 0x110e30784b8881b 0x1eba272c1bb0795)) (q (w 0x1eba2a7c0f301f6 0x1eba2a8c07700da 0x2f5a2b5c07100f6 0xb7a077c53101de) (w 0x268c17d406f80de 0x427488fc85bf 0x9b413283cc85f7 0x14a422d848684db))))) (q (q (q (q (w 0x9e401d44878a5a 0x9e60c4827c8077 0x9f60b0892f02d1 0x36022b6c37d18d1) (w 0x27c23981410532 0x11ce1be8c588283 0x16de27489650a59 0x172e35185230795)) (q (w 0x12d22e8c2d90a5d 0x3622edcbcd1516 0x17140f545e385d6 0xb4025867c8bcb) (w 0x1f022f3c4b5120a 0x17e624084951386 0xf2a2fdcb2b17d1 0x203425545ff830a))) (q (q (w 0x182624c850b0952 0x2f3414a83470f01 0xf2a14ac6490d42 0x27c05e426384c6) (w 0x18961d086ac868f 0x1e922a4c4590a91 0x512319c1110216 0x2de20a2c35504e2)) (q (w 0x119a138c61f0c36 0x119e25d84b50c26 0xffe32283ff154d 0x3042266c4a30999) (w 0x184e2ca863d0a6a 0xb84185832b0da1 0x2ec15483388657 0x7a05dc64503f6)))) (q (q (q (w 0x2224154c4751566 0xce6251863d0a6a 0xb841aa83290615 0x11342e9801e8653) (w 0xc041aac5590aaa 0x14d432280d71556 0x128c06a862f0c7a 0xca419c857881ab)) (q (w 0x14d432280d301aa 0xaa42bc40d38c7a 0x34c31b86611112 0x18f4322853505c2) (w 0x2aac181835481ab 0xd7c06a832b01a2 0x18dc1b083590cc2 0xb8429a864501a6))) (q (q (w 0xdf43f340d38c7a 0x7ec608825c81ab 0x34c00e863d0a6a 0x97418181d08553) (w 0xb8406880bb066a 0xaa4069801d0c7a 0xc3a068c6450a6a 0x18f40e5855504fe)) (q (w 0x97408980ba83a3 0x7406980d103a2 0x1ed205dc2e10a6a 0x1e943d787ad13f6) (w 0x66009801901a3 0x3442be805b1805 0x14d432285cf0ce6 0x6605d801905c2)))))) (q (q (q (q (q (w 0x1eba068c53507fd 0x2ec06887a503fa 0x66c15240d18676 0x1eb43c587b481a7) (w 0x19cc2be81ff0f5e 0xb8429a86450b9e 0xfc42d8419b8176 0x191419e80190336)) (q (w 0x34e06988308033 0x261412e81f701ad 0x18f417086451512 0x35e29a88250a0e) (w 0x14d406b85cf01a1 0x1eac08a847c81a3 0x3446c685cf0c26 0x14d4189801901a6))) (q (q (w 0x173c1ec40198176 0x15e42bb819d03fe 0x2ee05d85350c8a 0x175400c40d18bc2) (w 0x304200cc0d10176 0x165400c40bb8c7a 0x3460888c028033 0x34e41f80011081)) (q (w 0x2164433800d10b5 0x22cc00088c281af 0x2adc23286a08337 0x6762df87950e5e) (w 0xa2c23284bf1351 0x2bd41e286a10d3e 0x1924522843f0cc6 0x24ca0fbc377133e)))) (q (q (q (w 0xcbc11b81fd85ce 0x32c19f80871912 0x1bba065c1f50b3a 0xf1c33a8289086e) (w 0x7fe60b8b25079a 0x9fe1fd84b30061 0x269a154c6111341 0x267c337817b087e)) (q (w 0x192433884bf0c92 0x5ee55b890308ca 0xc06316865f0bdd 0xc82181c10d08c5) (w 0x19ba018c31f0062 0x9961bd83c504ca 0x1e12194c13102ed 0x13fc258432b8c72))) (q (q (w 0x136026827e8673 0x1e5a13fc5ab0631 0x161c0d343198316 0x916122858c834f) (w 0x340a1aac58707a1 0x1f8c04c4245848a 0xa5659e82948133 0x237a0ffcaf703fd)) (q (w 0x31e21acc8e90b0a 0x129c63786e30b72 0x9f21b0c37707be 0x2bdc40643d1921e) (w 0x17921fdc4a90956 0x11e4263444d87d2 0x1aac5f18b9c88c7 0x126420a84e311de))))) (q (q (q (q (w 0x35dc44b83fa882b 0x33e0678bcc88eb 0x25d223cc975100d 0x35dc1fd447d8016) (w 0x1aac5f28414894f 0x213a20ac00d09c6 0x64a258c8df0b16 0x36f430c4127824e)) (q (w 0x349c17b41939b42 0x126444b82d3025a 0xd413589bc825b 0x12fc33844b386fe) (w 0x445544bf8c96 0x333a2c3c8bb0afb 0x1022c6c10f067a 0x111413e816904ee))) (q (q (w 0x13dc4544445888e 0xfb42ac45b189e2 0x158c1e445e58b2a 0x17be00088ac8793) (w 0x2f32309c45f10f5 0x97222ec45d08b6 0xb3c4c181db83b6 0x18d417381da859f)) (q (w 0xccc17382ce83b7 0x19742268180859f 0x6241a4444d8c3a 0x8ba30fc51d0c3b) (w 0x29402b825d0592 0x47c17c87ab0346 0xcdc41880db01ee 0x231401088b4823f)))) (q (q (q (w 0xf0c2c7402191e2 0x8428083590502 0x1041f683eb0812 0x20c412e8093037e) (w 0xcdc47c81310c3a 0x1812140c175025e 0x112c22880410452 0x60404a844504fa)) (q (w 0x934155829d0152 0xd0430e81790502 0x5d40978337024a 0x7042c783588083) (w 0xf0c2b885cd091e 0x97401088f91062 0x29c05280570036 0x5e441880410f56))) (q (q (w 0x4bc19b81310c3a 0x68c4aa402182ea 0x4c408f81788083 0x1eac0a9887f05a6) (w 0x21a40ba812f01ee 0x3352010c02101f2 0x7245b6409586a2 0x4c4099825d0302)) (q (w 0x24740af81690f56 0x82052c8310f46 0x316a054c16b02da 0x4941898343088e) (w 0x3207bc18d02c2 0x33dc68780990b0a 0x272414382610092 0x3841cc83c51232))))))) (q (q (q (q (q (q (w 0x60426588b50042 0x26744de802b01ee 0x2a40af816106ce 0x21a41a182d30412) (w 0x63444f8125014a 0xc4c04f80a30142 0x23c2c040a58106 0x3de31182ce8153)) (q (w 0x23e400685830161 0xef442b40b191a6 0x344c23183a30012 0x369c2ea84dd09ce) (w 0x12c6d585770956 0x21a44fd890507e2 0x213c25885350032 0x23c42af86450162))) (q (q (w 0x342c18499113e 0x234c47c88fd0a22 0x10945d740b18626 0xe640c486a902a6) (w 0x158407f87f71a26 0x14444fd8905184a 0x1624427833f11a6 0x2c447488f9001a)) (q (w 0x158c49540b191fa 0xe8413d8a2511d2 0x342c180b110fe 0x234c47c88fd0a22) (w 0x21a402082388163 0x36c07880f9066e 0x160c4698499144e 0x21fc06d88f9001a)))) (q (q (q (w 0x47e0ea8c748083 0xe7c1e783730525 0x17fc2a1802f079a 0xd144aa898b030a) (w 0xb4c16683c30faa 0x34469883111e2 0x54e157820911f2 0x54c43480f9144d)) (q (w 0x234c24c887f0082 0x9bc00b404181b6 0x1eac2d385930b2e 0x1aa00bc3131062) (w 0xf411c82c9022e 0x160c4188337002e 0x42c1748936802f 0x23e40068041002e))) (q (q (w 0x34b413940178162 0x1c2438684e70d7a 0x150c01783cf0956 0x25544c582d3015e) (w 0x5c67d834110d2 0x126444f88f101b6 0x82447c800d11a6 0x262c2a1863e802f)) (q (w 0xb4c006849912aa 0x9f422380b8807b 0x1f540488081014a 0xf3428f81850302) (w 0x97c130861f0042 0x82421481b90732 0x1c240c4886905a6 0x32e2010c89f0d7a))))) (q (q (q (q (w 0x14f41ac81bb136a 0xb4c2c188f10a72 0x21a417980208083 0x23a40ea873a8043) (w 0x19ac0dd8be71392 0x237c01089bd06e6 0xf407486cb0082 0x241413983f101fe)) (q (w 0x160c44f88f1096a 0x2bc00b80b1001a 0x23e462287f70932 0xd0443482d311a6) (w 0x2f9c0cc403d99f6 0x1c9425483e11876 0x1b2c227841f0f0e 0x330c1b483730d8a))) (q (q (w 0x25544de80e101d2 0x106169889f11e2 0x113c255811b0041 0x5c44f88f10d9e) (w 0x1041698c450fee 0x2bc01e850f0a16 0x1a5467d834110d2 0x126446988f90162)) (q (w 0x3a4017898a8043 0x28fc2b1804c80d7 0x340808c751472 0x1b3c2a186ea809b) (w 0x104035804d0042 0x2bc01e850f0a16 0x23c467d834110d2 0x344698499113e)))) (q (q (q (w 0x824058869511f2 0x21a405780408043 0xf0c11c81a3037a 0x14242858a4f04ba) (w 0x1a542c184991062 0x2c42f0864111a6 0x21c01083590ff6 0x1fda01ec8f9001a)) (q (w 0x24145fc80ff0aea 0x1064698021002e 0x1ae07284330ee9 0x13ac35f84a91386) (w 0x31540c487d50fee 0x126407f80a5975e 0x23c42858021002e 0x234c287803d0a72))) (q (q (w 0x23c405240b98082 0x142c01080170932 0x104287803d0a72 0x2a5c361401791a6) (w 0x159c086807b038e 0x2e451f83f1002e 0xc4c020850f007a 0x84058800d0b06)) (q (w 0xd6200bc8d311f2 0xc941da893701ee 0x21fc3218831021e 0x2c447c800d002e) (w 0x320c05540178042 0x12d4284844d0db2 0x14d454b8c2f07e2 0x162447486410bc2)))))) (q (q (q (q (q (w 0x2c400b884f0962 0x126447c800d0b06 0x197428e86b0802f 0x231400b88b48043) (w 0x10628f8140807b 0x331a052c18d0605 0x127420f8cbb0de2 0x1822055c6170936)) (q (w 0x162c294850f0b6e 0x2164431886701ae 0xadc5ea40b190b6 0x16f403a80348173) (w 0x39628883d480eb 0x107207bcd5f0f51 0x13a411341018596 0x107c2df86aa8283))) (q (q (w 0x188c0ed41538f3a 0x144424c85da8303 0x191429a859510b6 0x21a442e886b10b2) (w 0x1dc406b41998a9a 0x66643382090332 0x66441b88010195 0x44c60940cb821e)) (q (w 0x6660fa80cb05d2 0x16741ff86351825 0x45608a80cb03ea 0x1edc0df807f0ae1) (w 0x20041288199022a 0x12ec42d407f83ea 0x19dc4bf850907e2 0xfc6d480ff0602)))) (q (q (q (w 0x1fc4ba81f50b3a 0x32c2f080cb1002 0x20dc2c580d6807f 0x35da01fc03f10ce) (w 0x143c35b86090c8e 0x126427484b50a12 0x2a5c1f8885d10b2 0x32c32288630bc2)) (q (w 0x217c2a6886910b6 0xfe06583b5007e 0x100401d8b6b1699 0xb3404f80c10472) (w 0x21c0c6849514aa 0x3574066885a8077 0xec3e081850302 0x25bc434895f10ba))) (q (q (w 0x16240b3854d106e 0x200408780d70b06 0xfc430831310ce 0xfe0ff852c8077) (w 0x216203fc4f106fa 0x10dc336403b8076 0x32fa065c4ed0a4e 0xfc40588a3f0306)) (q (w 0x2184435802d152e 0x13a453284ab0952 0x5c24c85890ee2 0x215442d854d01ae) (w 0x20dc433885310b2 0xe7c36440b18076 0x2c6058885c81af 0x149a08ac5c50c09))))) (q (q (q (q (w 0x216449584e908b2 0x2174287854d10d2 0x2174274885882cf 0x1fa0c0c54d10d2) (w 0x12e465f81998306 0xb42fc841107e2 0x105425584a907be 0x214c42a88590932)) (q (w 0x219c2a688690076 0x21c0c0816710ba 0xee42d80b10b4a 0x1fa2058c5d513cd) (w 0x9020b3c8b917f2 0x324190861903be 0x102c45e4181818a 0x77c154869e837f))) (q (q (w 0x13ac45a41c98742 0x1a64395809483b7 0x18a4269409586a2 0x336462041ff8c42) (w 0x12a4637843b1176 0x3a42748a5d0c1e 0x89e46482d301c2 0x77c3238b5511ad)) (q (w 0x1cac63a85090302 0xe7c1cd82690546 0x24ec29b83050732 0x26f401582d311b2) (w 0x232453288e1133a 0x28e41cf85728303 0x1c4438686e501da 0xa8a114c02b0372)))) (q (q (q (w 0xf34291823d847a 0x6041148cd704c2 0xac16988d9044e 0x4f4464899d137a) (w 0x89e2be88df0303 0x1e7a120c10d0699 0x4bc12e8b450082 0x252c0bc81310266)) (q (w 0x23c120818b103a 0x299447040418122 0x2074283813710ea 0x9461208172849b) (w 0x11fa059c0b308fd 0x23842f882ad016a 0x15602a80b2816b 0x2ce0c580f90b19))) (q (q (w 0x2cc01d837719a1 0x2324056888f11b2 0x22ac45d800111be 0x4bc036879e8167) (w 0x9040c581710082 0x3c42f14041811a 0x2d1412e879f09a2 0x28c050809f02da)) (q (w 0x904048808f103a 0x9340204281811a 0x446f808f0502 0x10645d88ab1192) (w 0x4d4175815d1439 0x2d1412e879f0cc2 0x207405180a1013e 0x1040468091011e))))))))) (q (q (q (q (q (q (q (q (w 0x232467080b4826b 0x1e7c02e805b1176 0x4bc12e80ff168a 0x5dc19481790266) (w 0x23c0c5881d026a 0x104455808d0122 0x11b4120806080b7 0xa8414d8055017e)) (q (w 0x4dc283825d0232 0x9044e74055903a 0x4dc283805504aa 0x4cc1284055903a) (w 0x2440c58055168a 0x23c02d8041011a 0x1e7c097825080ab 0x104046818b00aa))) (q (q (w 0x3640ad84d880ab 0x1e7c251835f06b6 0x27c0b58b4504ba 0x1540b780a30142) (w 0x244046804100b6 0x22ea020c81d011e 0x23841da8875044e 0x136c01d88df133e)) (q (w 0x5841b387a30e2a 0x207405080f102be 0x15609780410316 0x2f4223846f1689) (w 0x57c0b081450996 0x1540b980f1103a 0x90409780410316 0x16e0c088ba80ab)))) (q (q (q (w 0xd9c02d80b310e9 0x1e8c01d81750a12 0x5c4050871511be 0x90440e818b025e) (w 0x3c40af405580aa 0x1040c5812f00aa 0x15616d85d08083 0x16e2888897098d)) (q (w 0x12cc48180cb1975 0x2b9c14b405d8c92 0xe9c14785d903c6 0x2ce1b78afa80c3) (w 0x151405ac43b17c1 0x12a466b86e30cea 0x2974523860f01d2 0x101a06cc2d309d2))) (q (q (w 0xb4c48c8321051a 0x5d423d81708233 0x56e16b8d4a826b 0x1460298051065d) (w 0xbf20aec81f0075 0x5be1bf803504d6 0x5c627484f10fcd 0x22f20b9ccf308a9)) (q (w 0x59445c41818bde 0x78e276820282cb 0x80e063866b048d 0x2912113c51d0691) (w 0xdec39542418c22 0x90612082f6848f 0x9363f380010fd1 0x19fa128cbbb0fc1))))) (q (q (q (q (w 0x3f456542818096 0xb4c4f540fd8fce 0x45438016851f 0x1fe25f807e8527) (w 0x92a14bc4310eb9 0xa1c0da424b8a16 0x40c01586ca836b 0xbd417b853d0376)) (q (w 0x1f8c4e4832118ea 0x12404c429b85a6 0x31944f082f90133 0xc7214ec2d30742) (w 0x266169831f0132 0x1f8c18f80550645 0xaa61bb82be80ab 0xaa2037c18d00dd))) (q (q (w 0xc1434b42a98742 0xaae16987e3057e 0x13a456283671989 0x2841db8176855b) (w 0x6543d1840c82ef 0xb3e07a812f02ee 0x5dc0af808f0329 0xc0636b884e85d7)) (q (w 0xbda181c37d0fd1 0xb4c239899f028e 0xe6c06b432586fa 0x4535801681af) (w 0x343c2dd87608653 0x3740718cd90d8a 0x267433a860f0c96 0xb4c1c08cd70ce2)))) (q (q (q (w 0x19c422c8a6081bb 0xfea071c38101ba 0x12646bb866d0a82 0x18441e48320866f) (w 0x13451f802d066e 0x13a400681410526 0xcde28f87f2809b 0x21021a2c51f027d)) (q (w 0x29121a4c83f001a 0x1da21a6c3770dea 0x10540c2896511fe 0x213c24c88491076) (w 0x210c42683518002 0x31422c828086b3 0x208c25a84b7005a 0xd6424c884f0282))) (q (q (w 0xa06421883f01a6 0x12e21acc4c506c5 0x3e401d435b880a 0xd7e1bb8a4681f3) (w 0xea1bfc1850a51 0x137c29442e585ca 0xf0e1da80208747 0xf3452282610de9)) (q (w 0x53a1e4c37304da 0xe3401d414f89ee 0x6f60de803a871b 0xea184c3090075) (w 0xc2c01d430d861a 0xc3e187803a8617 0xea183c3070075 0x3d401d43cf923a)))))) (q (q (q (q (q (w 0x3ce079803a81eb 0xea07dc0fb0075 0x18f401d43d58c76 0xd061a0803a87d7) (w 0xea0e1c1c30075 0xcf401d433b8676 0xb86170803a867b 0xea171c2e30075)) (q (w 0xe2401d4387870e 0x7160e2803a8713 0xea0e5c1cb0075 0xbb41a141cd839a) (w 0x73e17681ce8687 0xea1c8c3910075 0x281401d438f871e 0x1026340803a880f))) (q (q (w 0xea206c7a30075 0x286c01d441d9242 0x10de4c2803a884b 0xea222ca930075) (w 0x206c01d4447952a 0x113e5c1803a889b 0xea22acb5b0075 0x329401d44599866)) (q (w 0x11be3ec803a88db 0xea239cc8f0075 0x2abc01d447b8afe 0x126e591803a88ff) (w 0xea251caa50075 0x34e401d43db87b6 0x131e6cc803a8963 0xea268c7050075)))) (q (q (q (w 0x96c01d4195832a 0xd3e1a7803a84b7 0xea269c7730075 0x94c01d44d98e92) (w 0x13762e7803a84a7 0xea25ec4bd0075 0x16b401d406380c6 0x15362d1803a8a87)) (q (w 0xf4213ec2ed04f9 0x74401d42ed85da 0x2ee05d803a83a3 0xea00cc0190075) (w 0x7fc01d43d18a9e 0x3f607e803a83ff 0xea156c2ad0075 0xbac01d42cf859e))) (q (q (w 0xbae29a85e48077 0x153e074865105f9 0xe62bc84490071 0x149a06ec4f101b9) (w 0x16bc06e850f01c6 0xe043f184f10ce2 0x1034539819481bb 0xb8c1c3830e81c7)) (q (w 0x91e1b682468703 0xee01d81770819 0x1d7463e84971add 0x33cc5cc41778306) (w 0xf5e00583d6870f 0x5a224cba31155 0x18ac18640178002 0x17ec33345618c36))))) (q (q (q (q (w 0x158e30b849d0642 0xfa42e2859f0aa5 0x12bc21d80aa87d3 0x10fc2df40ab8956) (w 0x159e1bb8671148a 0xca2b8cb490ddd 0x3a404c89bd01ae 0x15ce0be83cc8067)) (q (w 0x15d651e81450c05 0xb2c2ab844b04f9 0x9f663985c50122 0xd7c1bb83611989) (w 0x306c438444b89d2 0x15e642082d105c2 0x18c07c83031189 0xd9c22c847b0ad6))) (q (q (w 0x23141b3802880c7 0x84a22cc0f90606 0x22f40d181d50b12 0x21c42a68407065e) (w 0xe6422c88c70742 0x26641b388c307d6 0x60c45c445981f6 0x1fa422c83cb0aff)) (q (w 0xa4463445981f2 0xf2c18183a1118a 0x1cc092817d0312 0xb944cc88710f5e) (w 0xc1c18581cd05c2 0x1ce1b383eb08b2 0x494181c1cd1331 0x2fc04f83d1060e)))) (q (q (q (w 0x1f2424a818d0106 0xd9c03982af057a 0x1cc031884080e7 0xabc2d0823880c7) (w 0x1cc2bf83cc80e7 0x71403180f90fd2 0x1ca22cc47b0ad6 0x1ce0e2847b0ad6)) (q (w 0xb0616086d5045d 0x1f241e681851171 0x18c40a80ff0582 0x11cc438847b0ad6) (w 0x116418682e305a2 0xb0603981c507d6 0x1cc16085730249 0x11ec2b5806308b2))) (q (q (w 0xb06007899880e7 0x1ebc2bc82eb1179 0xb041e8830d01fe 0xc3417283eb00e6) (w 0xc0c1f582c107a2 0x49404f83d08583 0x63424a8083017e 0xf3415782bd0f92)) (q (w 0xb04039884100c6 0x3e42bf87e885d7 0x5f466740a5814a 0x2941e842c18582) (w 0x22e2052c2eb0582 0x18c05287c90a32 0x1fa031c0731082 0xc043ee85290a1e))))))) (q (q (q (q (q (q (w 0xae2039c8411086 0x36c0b7407f89c2 0x171c0e58556814b 0xae63138b9282df) (w 0x2fc42ab42c18a3e 0xc062b489c085d7 0x902181c2450799 0x1cc427424186ee)) (q (w 0x210c3ee81831076 0x4f442784f100e7 0x11ee0e5830e88b3 0x138623f808d16dd) (w 0xe8a2b4cb4b0ae1 0x116c5dd43a38a1a 0x19c4325852d0332 0xda4105419989e2))) (q (q (w 0x13a42a586a08a1b 0x20fc324884314ba 0x152c00b88408a97 0xd44420454b907e) (w 0x213c27485270a52 0x20fc2a58851187e 0x26f21a8c843109a 0x179c411454b84c2)) (q (w 0x210c22c844b0282 0x210406980170932 0xd444238595107e 0x54e22d815286a3) (w 0x1002131c263078d 0x1efc0808083092a 0x6540be818504aa 0x157c1fd816f0b6e)))) (q (q (q (w 0x13a424c85390ffa 0xf7c1a485830896 0x20fc00b88430282 0xe5c51f416f9082) (w 0x20e42dc8cbf141a 0x14d432080190aa6 0xb41f5816f108e 0x504149844b07be)) (q (w 0x142c274807308b2 0x160c4218a4b0a1e 0x34c1a8883b0692 0x213441f8841002e) (w 0x2724024891882df 0xb4c66b803286a3 0x1c021cbc37706be 0x267c1bd89df12ca))) (q (q (w 0x5c0728223167e 0x20fc42488411496 0x1a540b784db0a72 0x100653280168447) (w 0x108e0b780d30845 0x210424c850b07f5 0x1494069884f0b6e 0x5bc26d853908b6)) (q (w 0xa044204459907e 0x5bc26d84590a52 0x140421883fa8503 0x133c24c850f0a16) (w 0x3e401d8841109e 0x61428487bf01a6 0xa04296852702fa 0x5bc26d85390ffa))))) (q (q (q (q (w 0x20fc211822310a2 0x5c2c1844a81a7 0x34c41f88410692 0x5be501830e81a7) (w 0x129a069c0d31099 0x210a111c0170932 0x1bb466240d381a6 0xa06274837718de)) (q (w 0x13212cc5df04b1 0xa4c65f89050a1e 0x107441c404d802e 0xa041f18851009a) (w 0x105440b84a900b6 0x13a442683490b0a 0x210400b84991086 0x211441d8849027a))) (q (q (w 0x1ca02dc83f01a6 0x20fc00b84f70002 0x16e420805b0fba 0x135a039c3511ad9) (w 0xc448c8717073e 0xc61698007018a 0x34e1d384411391 0x11742eb851708d1)) (q (w 0x96e12d805a8693 0x2c9452381510dc5 0x1254685415186ee 0xe840fb43fb8b32) (w 0xe9c25983ee8847 0xfbe5df886e874f 0x335c4e4839f02a1 0x76c3fb415185a6)))) (q (q (q (w 0x446341db82e2 0x112c45b4441916e 0x4d4529894a88b3 0x43e4445d8312) (w 0xcf443844698f8e 0x63409f44a780c6 0x8e611c805a827f 0xc320e2c1c500b5)) (q (w 0x5a172c0f305ca 0x30340ca41418282 0x1d1a267c78d08fe 0x162c00644d7821a) (w 0x32292c79f0f4a 0x1c402d45278b12 0x34617080d080e3 0x272211ac23500b5))) (q (q (w 0xadc39541b5836a 0x6dc1e383cd073a 0x119413f456b818e 0x18445118c5f08cb) (w 0x132c2288b848ae3 0x132e01584f488a3 0x15ce48c84f586a2 0x141c19a861b0849)) (q (w 0x1096170805100a6 0x13ec3e5817f0fd5 0xdc2b084a3069e 0x5f407d812500ee) (w 0xde087800b067a 0x7fc212840f0f69 0x2c19e80f9024a 0x15e619e8cce8ac3)))))) (q (q (q (q (q (w 0x22a40b28c1d0079 0x23542b0857f8fd6 0xdc087841d02fa 0x36c14987e88ac3) (w 0x16060c180f912da 0x5f4092808309f5 0xcf408785610b02 0x109420787bc89f7)) (q (w 0x4940ff84fb0af2 0x5f42b081850b02 0xdc087800b067a 0x4bc07a8162806f) (w 0x2504252845081eb 0x11f45ac86b9089a 0x113c2ad83d50c86 0xb7632b82dc884b))) (q (q (w 0x2e62228c6390d1d 0x15ba1d1cb490746 0x2c21384210856 0x169402d44218f56) (w 0x10ae00b88ae884f 0x3421e1c6430785 0x44c20740d1867a 0x103e06680168227)) (q (w 0x10204ac5af0129 0x2edc00b40118022 0x13ee6bb80168083 0x1c02141c3930505) (w 0x44550455b8b52 0x150e1bb85428023 0x26a220ac415002d 0x7416745618b56)))) (q (q (q (w 0xb3e22288b2803b 0x1062027c121009d 0x19240f041218b0a 0xee0c5803a83c3) (w 0x38a009c01309c1 0x1ae42ba40e38316 0xd261f983488833 0x199a002c1a90009)) (q (w 0x14fc44843f38fc6 0x16a222c2e10626 0x6f402d42c98592 0x13862d0805a837b) (w 0x16a29fc59b00b5 0x86c02d42cd859a 0xb0e161805a8437 0x16a10fc21f00b5))) (q (q (w 0x21c02d40818102 0x1ee03d805a810f 0x16a0e1c1c300b5 0xcec02d433f867e) (w 0x7b60f6805a8677 0x16a0f7c1ef00b5 0x7d402d41f183e2 0x7060e0805a83eb)) (q (w 0x16a0e3c1c700b5 0x87402d4225844a 0x7ce0f9805a843b 0x16a1a0c34100b5) (w 0x8bc02d42318462 0x8de11b805a845f 0x80202dc23300b5 0x82410242018412))))) (q (q (q (q (w 0x73e10481ce840b 0x672104c2090685 0x7142ac419d8b52 0x2045a3423387d6) (w 0xc440924343884e 0x15663208bf48623 0x1e7a2bac00d0f5d 0x160c2c285890466)) (q (w 0x15643d983d70aea 0x1e7a119c3dd07b2 0x10842c185850896 0xf741ec85590f66) (w 0x8ce3d285750466 0x32450984f104d1 0x13c615082008193 0x1eb43d781851485))) (q (q (w 0xf5c1a182330f7a 0x8ce3da800b07b2 0x1e9411984e90f69 0x14943d742338842) (w 0x1eb21a1c2330a72 0x1ecc2dc8a9713be 0x13a42c185890aa6 0xfac3d787b5001a)) (q (w 0xf6411983430f3e 0xf741eb84210016 0x112c21042338f4a 0x1e7c2c182330f4a) (w 0xd0e3da87a50aea 0x10841a182810f69 0x8ce44e82330f4a 0xbd41b8861706a5)))) (q (q (q (w 0xb6414885708687 0xfa1a9c31f0646 0xfe296845b097e 0xd8e1ca89df06c5) (w 0xd4a1cac03f0a51 0x19241d08c5f135a 0xb240e0805a86a7 0xf66043823687af)) (q (w 0x8d21eec08700b5 0x8ca292c33f010e 0xb0c12e455383e6 0xc0dc45598592) (w 0x1b3436481070e12 0xbe4335836906e6 0x26418f81e505ee 0x31ba0dcc2d3063a))) (q (q (w 0x1ae412441e589d2 0xe6431a82ba8493 0x7e407f832f066a 0x8ca0fcc64503ea) (w 0x42c11942bb80e2 0x8ca2b8c11105f3 0x61a2bac10d0212 0x854213457980ca)) (q (w 0x1faa10ac60b0c0e 0xece06d83b31886 0x160607d81c3060d 0x8d22bfc0f90afd) (w 0x71c103c239040e 0x1636087810d196e 0xcbc19a81fd046d 0xcbc0f6825c83fb)))))))) (q (q (q (q (q (q (w 0x163e448897505ce 0xd5a2c9c2c90471 0xb8c1868309023a 0x15e0f7805704ba) (w 0x4bc09887330465 0x22a208ec17502f2 0x165e4688357801a 0x1fac23b80f90249)) (q (w 0x88c09684f70682 0x105427d8349083e 0x161432488cd1116 0x5944698589010e) (w 0x4b646885971152 0x160c096811b0b19 0x165c0428589010e 0xf5a096c55f11a2))) (q (q (w 0x2ab43da81d303e6 0x1fac23b873904f2 0x88c26d84f7021e 0x105406783490a12) (w 0x59446986491032 0x126404385850b06 0xcfc2af80851152 0x165c2c4812d10e6)) (q (w 0x714239412d91a2 0x222c1fa81f68447 0x9e646581f5067e 0xcfc32282e10455) (w 0x9e409688cb03ea 0x8ae0b288d3025a 0x1ec119810b17b1 0x162c1ab427980e2)))) (q (q (q (w 0x8ac00c83499192 0xf5e468812d1196 0xfd629c825f0ab5 0x11dc231850903a5) (w 0x1d5427188970fd6 0x20641fa88a90932 0x10fc0f0839d0d2a 0x19241bb8671148a)) (q (w 0xf5c0fb810f075a 0x232c0b288d31116 0x341a141d3825a 0x291421f858b0356) (w 0xeb632483770ce2 0x74c16885370ab5 0x78421f83ad1192 0x7dc522839d0ce2))) (q (q (w 0x222c11583d706ee 0x23440b288d30c92 0x28e466541d3825a 0x192456183a506de) (w 0x222c211422b85a6 0x59446981d310e6 0x11dc54643ad825a 0xd9c1be84db0fd6)) (q (w 0xa140f0866d04ba 0xb6439581d1033a 0x14540c9841f05a2 0xe844a282650afe) (w 0x14e446688191116 0x13ec09688cb0a6a 0x225c00685830c92 0x74c43988a90932))))) (q (q (q (q (w 0x64e468816511a6 0x2bc61d822b0a8d 0x225c0c984b301a6 0x222c29c88a90932) (w 0x21cc0968649119a 0x34e0b288d303a6 0x90c62e85bb0ac1 0x9fa0c9c64918be)) (q (w 0x19241328c5f03c2 0x99413f419d8742 0x345a0e8c5170c92 0x24c04b8233014e) (w 0x58c099813104ba 0x24e40c80f502d2 0x354402c85990af5 0x4cc098816b0466))) (q (q (w 0xc5202cc9cf025e 0x5d40af83b908a6 0x61c01180ad00b2 0x16ec20f87070d9e) (w 0x273c04984db13be 0xd4c1e580ff0206 0x3e40e8828515ce 0xd9c1be87eb08ee)) (q (w 0x145c2ea8193033a 0x317c51c85090a2a 0x23241d683a1128a 0x232c0e9887301a6) (w 0x222c34a8649025a 0x1660b288d3119a 0xb4418783eb0691 0xc1c1a081d7063a)))) (q (q (q (w 0x1a0c464409391a2 0x6f40e582b103ae 0xe7c04981950346 0xa1402c88d51032) (w 0x7d4138409391a2 0x3446480850b16 0xb8418588a907d6 0x16446a88d1067a)) (q (w 0xd040408124814f 0x2c7415887cb01fe 0xf1c1e2817d02fe 0x24c3f5837d01a7) (w 0x234c0538873073e 0xca43f5409382ca 0x29e06d80f91152 0x3d602c83130e81))) (q (q (w 0x3d4439839f01a5 0x24c1b3840d0fd6 0x24e1428819014e 0x28e45f381b50851) (w 0xb4c15f8351078a 0x14fc11b40d3873e 0x32c42c740f583ea 0x8dc0e081c703e6)) (q (w 0x1d7c46484e10472 0x1f2c04080f51196 0xabc1458287056a 0x49207ac33f1032) (w 0xba41d9823300f6 0xcbc49b81f305a2 0xf140be8399021e 0xddc19f80f513ea)))))) (q (q (q (q (q (w 0x30bc51a8d1681eb 0x232c29a85e109aa 0x16240d188c9025b 0x85c10885830b16) (w 0xd5c2c4812c82d3 0x4b602c88d511a2 0x1e7435e87070af1 0xb5c01285670f2a)) (q (w 0x1b8c17e81490c22 0x232409681a305ea 0xe640b489f51116 0x16446a8377078a) (w 0x96468816511a6 0xd5a096c58b13b5 0xa3409680250b06 0x190c07a82b1078a))) (q (q (w 0x24c1bb80d310e6 0x59446988cd1116 0x8ec02c88d511a2 0xbc0168954804b) (w 0x26741b78004805f 0xdbc105409392aa 0x12e422f84b681a7 0x71c17c858e81eb)) (q (w 0x21404382390382 0xcfc40c81f503e6 0x9e411b412d8b06 0xcfc2cb8583025a) (w 0x16446a88d10c86 0x104c0d183dc825b 0x234c09688730682 0xf620a4c42702ca)))) (q (q (q (w 0x19d20a4c149084e 0x3424c84a90a82 0x11dc1be88a90b62 0x71465b88c9024a) (w 0x68c20980a70386 0x23440b288d30472 0x171468b40a7810e 0x89c6e0855708ae)) (q (w 0x1fac26580ad05da 0x1bfc0be8147030e 0x83412f83c909b6 0x232468781510d82) (w 0xac1cc80ff0206 0x2724520829b01b6 0xddc1698413051e 0x109c0538341043a))) (q (q (w 0x21cc0a481d518ea 0x2354466888b025a 0x29e0b288d300b2 0x4dc52080ff08b9) (w 0x15b43f5834f0262 0x234c02c88d51032 0x2b60ea87cb02ca 0x2b4439810f0b1d)) (q (w 0x235440c821f0436 0x11e2056c2af00b2 0x17f435741038c86 0x13c11a412d8bea) (w 0x104c0d18427026e 0x15b43f581950262 0x16446a810310e6 0x1f2c157816511a6))))) (q (q (q (w 0x156416682c3015a 0x13e05382c91032 0x12fc15980f503b1 0x16444582730942) (w 0x6ec3bf816511a6 0x126405740ad919a 0x1b9405680ed0d96 0x6c414d81bb0636)) (q (w 0xac1bb88cd1116 0x2b60b288d30826 0x13540d7811b02e9 0x4c409b817d044a) (w 0xf1405688c90fd6 0x5fc1bb82d305ee 0x21cc3e582af13ea 0xd040b288d3067e))) (q (q (w 0x20642ac82cd009e 0x16446a80a70592 0x69417887d0809f 0x97c4f98676814f) (w 0x2544439855b03f6 0x206433280a70826 0x2e341e240a79196 0x31740d2820f000a)) (q (w 0x12d428480a7069a 0x2a5c50a83f109e6 0x232c1b085e10bee 0x160c2c585891192) (w 0x22a4006849901c2 0x16446a88cd06ee 0x594469804f004a 0x591a2))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,16979255381),(2,52782397038613),(4,572010484829118496),(5,163),(6,66527433515093),(8,1026917482600996964),(9,77076658673141387415822388),(10,119860593524869),(11,8322211925),(12,127008962437172),(13,119860593524871),(14,77077212075463598836686900),(15,119860593524883),(16,1153061708849963198),(18,6443163695),(20,140204712960188),(23,37936842579973),(24,262474117966281354402810994707),(25,17614299398061879127627072391117864981),(26,69827377856572),(27,12281348129),(28,5192905996973802632397758341185702),(29,631416521395984781813470076980),(30,2064508),(31,37782510959200007927332896),(32,436900846740611104),(33,70126220505421030774784055),(35,77380661434352123494801440),(38,164712784304815400008827147735835892482052),(39,6443163688),(40,855785096552194183),(42,32038821863774984626946052),(43,332147163012125101016360841724503811063848),(44,8523612247),(45,8560081975006121230376),(46,21104029996758604189170456233704349749),(47,140203236565127),(48,572013781216280623),(49,125906430115892),(52,9740317738225044078596),(53,2150183033198901393649530917068821),(55,114358941220999),(56,9195020328),(57,17614339903451804111510816558892253223),(58,4686036001857030864941),(60,8412417925680926089244),(61,9195003944),(62,314473646016437503046470615084),(63,2150175606465101724096830399414301),(64,9731907624),(66,1035953266741813344),(67,1122344),(68,27808430067862573416587269),(73,2535563670040953260794049395326994),(74,4575346525265165926444),(76,3173222820734921252885),(77,4219246330294658346999938901147780),(78,633901772789241148365995319316),(82,671106171855609901),(84,779210707002597512),(85,172881555277442533867509609379641036210196),(87,391858251249393671),(88,77379812681405018284089436),(89,68725651234869),(90,490947339595644932),(91,53199119357155448965939336),(92,68722496970784),(93,1044961022799355956),(97,1000287592003346619396503273478),(99,69822142816288),(100,309514329371897559621302272004),(101,563017030140936269),(102,4686035998007800537120),(103,38388006931717495716503634),(104,127005875036212),(105,68723436593172),(106,85770296262717),(107,1751958533391704108),(108,4612122914324514005045),(110,37782510923150869070675997),(113,631415917375819351915316256820),(114,572025878663061551),(119,468430992873742368),(121,10000425012),(122,47834259382294),(123,13540410107939457957927),(124,10537312308),(125,10000310324),(126,671110017394835484),(128,102266460979345),(137,945856537599049875),(138,8781695140107338227888),(140,17614360195764928077464281604348329988),(142,549702807765550169408197017732),(143,91815059841043),(144,110621361619237330831917126),(145,702631369247752277),(147,698236568946338024480699547666),(148,10134519928),(150,9408965512754282086577),(154,932349587209011350),(155,140200551743650),(157,9371509005375081455669),(159,999912929481638033),(160,53332153114692),(161,9371981942711529709673),(162,105016045478050),(165,2515276312909971341079932716826660),(166,906210193720700407676339077161),(167,37782068079683264107937804),(169,67793163348704680956152361997153353772),(171,140204712902839),(173,549493036447866899),(174,77380587633839737316589620),(178,2072672),(179,85768215904341),(183,604171565252566992884712636468),(184,85770296369245),(185,168797668231356120405593561662920270807068),(187,21103644608691097889752363335728570397),(189,38388006936220543708807228),(192,16980426854),(200,1819512527667970077),(202,9408623198495906701364),(203,391843405895991315),(204,4612122903879153352733),(205,2072696),(207,50583239294995),(208,563000536660934676),(211,463926289976598566),(214,463926292660953093),(219,1842030525804879918),(220,17614360279953314336452625570325708840),(221,1819512527802261548),(222,95118829191208),(223,1148557005951909974),(225,90718635196456),(226,125905154768936),(228,572017632728244265),(229,125905692565556),(230,125905155432500),(231,774709854475821097),(237,138548934877277),(241,2576175538225075449395465035399212),(242,563009333559468085),(243,5172588922931881048809895034667170),(244,5111632738773631978111855227928712),(245,1099008066954502340),(246,100617059360808),(247,96218475716648),(248,127005338427432),(249,100616522227752),(250,127005875298344),(251,4686036000755170132021),(252,69822255308792517060386856),(254,4990047222293879299030754662613032),(255,950360136756658228),(256,819750800901324841),(257,14905541226987667136544),(258,1035923583015108649),(259,574473698252265853157117050920),(260,101717039816745),(262,14647106643980540108804),(266,77379960255384544518905911),(272,454896551270432809),(273,8449437548705657290792),(276,17614299400537456790225941803330404373),(278,4685941425714160394281),(279,6789194543930004275240),(280,8560118009300832780328),(281,9798992004),(282,8560118003803140194344),(283,8560118009300832550952),(284,8560118009300698333224),(286,232759024621528839717965176836),(287,140202699489400),(288,68726724927508),(290,262470492148165809932799000625),(291,1842040974185308206),(292,9408979001009820156061),(293,53332421566486),(294,16979820572),(295,69826370822199),(296,6715317473098133651510),(297,1148557008703864884),(299,1153061707239063735),(300,7424169089927126147656722250580014),(301,1031427681042202664),(302,102266259734690),(305,4161118240),(308,3099179116718851145732),(310,7315234848),(312,140204176105638),(313,51682885427219),(314,76472675441733133644497041),(317,8560329651540653170743),(318,343043178113363137955597617142497981562933),(319,4095636594410358423596),(320,563005485268770869),(321,9334845229950213267601),(327,68723168157716),(329,53332153114644),(330,314474552378742799696000467005),(331,14942785995908504469570),(334,4685860351023115575332),(335,76774980719650129333895310),(337,28412966872730374338822148),(338,139103724937380),(339,571987392802971689),(340,572025875844210729),(341,2150150837689829395888759013261316),(342,455599717226260582550557196340),(348,1148548762098712766),(349,80273543823400),(351,279256165937225769),(352,1148548762098589886),(353,11879702568),(354,76773800096494868011032712),(355,122406174444905658178387972),(356,11879686184),(358,11879456808),(359,671105072008675380),(366,9445881522748867059900),(367,4612100382582011887636),(368,12282388532),(369,12550823988),(370,1098979475155214388),(373,70126147029229946415054908),(381,9371513496330056687701),(383,4685941425713019543593),(384,38387490413872933589631015),(385,2150158271677774314969489547411488),(386,391843407506776071),(388,9002857885867223318580),(389,9002857885867223187508),(390,9002839868169239298100),(391,9002857882567748780084),(392,6789122476438482616374),(395,140754602934447),(396,67102135271651103778979985),(402,572025875844210717),(403,9799016568),(405,1139538264443338957),(407,855785096552431766),(408,454896551404675113),(411,77078245480468785201938582),(412,77380587431177754084917405),(413,101717106917416),(414,12416639028),(415,12416639016),(416,12415565864),(417,2109620688964945342835172097466404),(418,9408771827179080302737),(419,7674638256168252833927),(421,454892702778236933),(423,6789185535631103860788),(424,34088551882759),(426,3911173669917072728105),(427,66527433588823),(428,2555846082063600412712607599312916),(429,2150190460839210897409972111556612),(430,932333093527847048),(431,68725651185684),(433,20771378196849113179449797110888235074),(440,257522056647699677509469937670),(447,53332622934033),(448,9002853371271070253108),(450,9408695258289840373905),(451,21103644608692307258302842932247756832),(452,139100906020916),(453,463901001746030614),(454,103915459944500),(455,139100905906228),(456,139100905775156),(458,4612122918173207396384),(459,2535563673971327382243277839704104),(465,172884214057987323003660170750971936604192),(467,122106193817080500637327413),(468,1153061706232332450),(469,105015642824869),(481,140754602909879),(484,68723033874464),(487,6936696433976699617332),(488,81922609561652),(489,6328060360181297961070076001270360651977022056877330660638724),(490,16980549684),(493,125906363392052),(498,1459212463857246212),(499,1459221259950268420),(500,134155788370125),(501,16443547700),(503,1135007168165814326),(505,387322213545590788),(508,1468220762757849094),(509,1071983716518371473),(511,1044962122311065735),(512,572010484829167671),(513,14905446623357140467741),(514,262474421489161483201370275844),(515,9002857885867558862900),(516,74357940746170611323273268),(517,140204712976574),(518,851275997957562420),(519,572010484829167648),(521,68723168157732),(522,66526561099861),(523,30239724216352),(524,631425893670504636228209975458),(525,118479379365666524575940649),(526,17114259508),(528,80273342496892),(529,4686036000755170074677),(530,9408978991663970697268),(531,1908776),(533,8322375767),(534,468412297619251205),(535,9408978992213727133853),(538,1010196854899879905402200621122),(539,1139514621251829812),(540,463922444504784918),(542,572025878663061566),(544,17047724158),(545,67625804152854),(546,9408668240540165390388),(547,1022420481855488052),(548,8412183728603288600612),(549,8560320643241886785589),(550,9408979010355668992052),(551,140204712501300),(552,139103590695108),(554,1148557007965880372),(556,76775349866172746115588149),(562,4095636603756207259692),(563,727940178971566247381821734952),(564,16979722256),(565,563003285842878496),(566,81922609545268),(567,1148557008569606196),(568,572013781216305193),(570,2576175541549510750351607013744722),(573,73752924452052736723288116),(574,140200551833772),(575,9408636703796895031348),(577,436900846203306001),(578,563003284902903825),(579,12396648917279309037584),(580,12396648918379894784076),(581,9445872513899338244253),(584,1139536613564719249),(587,24741763350557),(589,1153060607525888052),(593,1107986125392363572),(594,9445881522749001294014),(595,125899853185076),(600,139100503121972),(601,572025875844210733),(606,1148557008569647156),(609,382836208453361669),(610,52232909922324),(611,1148518521434718260),(612,436899197472735261),(613,3099219652964123844614),(614,74357940935342691024519315),(615,631412290155629643059306758196),(616,77078356052834190139490356),(617,1139546507760082996),(618,15369609380),(619,101165808386183),(620,1139511871331786804),(622,1044961022799028276),(624,15638241320),(626,14905446623357610328096),(631,69823015288879),(632,860287595594170409),(634,207992666979528472166406479893),(636,110016861721360227189096492),(642,15503843494),(643,105015642783906),(646,3959857172),(652,53330340814865),(653,9335151509363181977757),(656,544994385696464934),(658,1044935730005311528),(659,544992185599828009),(663,2150098843603716459575852614696964),(665,544992186539229222),(667,562979093835259945),(670,55528894382125),(671,15638257704),(673,9002839868166621528125),(676,468430991934496847),(677,270246217769164845),(678,127006345191476),(679,46733271146501),(680,80274080735318),(681,824250550828695592),(683,1062977070777794724),(684,102266460979240),(685,4021840609816753848364),(686,633902378470266635574729736348),(688,33551455035463848864268334),(689,17282053276055325211179734345282011140),(692,172884214057987323003512596798382260191264),(693,15090008667724762652704),(695,139102852333772),(696,12282159236),(697,25389729855899471700000789),(698,1237124),(702,139103522553943),(704,846777893941313576),(707,16980410468),(711,77075810226505035684167720),(712,16980033590),(713,8560118007651430891560),(729,973052911028459847600014983206),(730,572025878663045173),(731,563003285440143392),(736,1639378441399271468),(741,4685968444013792444464),(745,135255434215631),(750,1648378493358686254),(751,1648386740299874350),(757,1918587496001439842308),(759,139103656788055),(763,140203236565158),(768,572010483016982557),(777,69827377619015),(782,999919526551462038),(783,1148538314254688406),(786,572010482681323537),(793,100615448461396),(810,1824013929413140486),(820,4464575966839121977352),(821,1819512527668027438),(830,1918587497101152796676),(841,15053115172981817532478),(845,752167665607172197),(850,38387453524891684802445374),(854,53330475032593),(864,1769950938648330244),(866,1787965337157812228),(867,9408839379524223475862),(868,1751958533056086060),(869,1823994134176776196),(870,3318039),(880,3252501),(881,563000534983155748),(883,3350805),(887,262470492037476332793191841836),(888,3350807),(892,3318043),(902,3252517),(906,1139514621251829917),(908,3252519),(909,10804756496),(911,9408979018605227597986),(912,1769972931565568044),(914,1783483730447679532),(916,1819512527466643500),(917,1842030525603495980),(918,53332018634781),(919,14352044320389790793794),(922,1153061709319823535),(923,307041168527758110209454997532),(924,828750302903713925),(926,9408979015304477073461),(927,38552277396534929782225582266392912008),(928,69275675443252),(934,3318085),(938,68725181423645),(940,3318087),(942,14942340130748496445506),(944,14610298737421724516418),(945,1139538264443338916),(949,3318097),(954,32040223973969267557703684),(956,9334908288592877379741),(965,572025879535558743),(966,936844940499099784),(1009,67),(1031,563007134804648013),(1033,544994935452770340),(1035,68726255427661),(1041,563003285440184340),(1044,3837377668281373466665),(1045,495452590638030889),(1061,441403896880578610),(1097,29140279623709),(1099,572025877991931983),(1138,140204712976567),(1143,68725584339004),(1151,463924093772251215),(1153,69827377741886),(1154,51682885672982),(1156,468429892288651341),(1157,69825297276990),(1161,67624126308374),(1162,69825297047574),(1163,51682885394454),(1167,10134519892),(1170,130300450209876),(1172,495453140528439366),(1184,9445881522748867313852),(1185,722988418740655753939327975428),(1192,68723436593188),(1205,31435797989182994966487072),(1209,1842001935952134150),(1210,1148522920622260386),(1213,1153060606586618013),(1222,69825498669118),(1228,10134519894),(1229,563017030140600349),(1230,32989040254996),(1231,69827377725500),(1232,69822679760934),(1237,34088820334630),(1240,9445881522749001547998),(1244,16912310364),(1245,436900846270783557),(1246,32989040255012),(1248,572010484829143110),(1252,34088551882790),(1254,468430991934283783),(1261,3837377660034230853670),(1264,69822679785510),(1273,1148555905367113890),(1277,572010484829167686),(1279,563017029335531597),(1286,68726725247027),(1289,68725651431484),(1290,563000536661000252),(1292,436895897662758932),(1298,572008833883758630),(1304,1035953266741813289),(1306,1148553160883396798),(1307,68727664812061),(1310,9445881522749001547966),(1314,68727664902197),(1315,563000534983155732),(1316,572025878662783005),(1319,1148553160883421371),(1324,7010483410271739207822),(1326,563017030140862524),(1330,572025878663061559),(1342,314470321470415540720478142508),(1351,1153060609606852796),(1355,140203236565190),(1368,454893802491289620),(1371,69827377872958),(1372,626471413061253001856599474333),(1373,1135033560404377661),(1374,4464575992129231691817),(1377,69825297080375),(1380,752191854459879465),(1382,454892702778163205),(1386,53332421550148),(1387,572010485097168925),(1388,572010485097603104),(1391,8191210140627239051399),(1398,67405289081771745413832844),(1400,572024229798355023),(1412,37480722203628425615786028),(1419,1153061709319749815),(1424,68725651152941),(1426,8389361723),(1428,33539064520742),(1429,468430992672219143),(1432,262473817100029646078455365636),(1433,3837386691975785865248),(1434,486445941273698372),(1439,8523595835),(1446,108312969494662),(1447,468396903785209861),(1450,1148555359436914878),(1457,572024229395554366),(1469,1819512527466668073),(1474,119860593524822),(1477,563005484933161020),(1478,38085074311363111413989420),(1480,68723436609568),(1489,468430992873914404),(1491,463926292258414633),(1493,14631444600),(1497,122408425186410819356295234),(1499,563003286044188704),(1500,436895898266763281),(1501,68725987065885),(1505,68723637747741),(1507,3837386668332997222436),(1510,69827377872990),(1511,66498484090639526938181777),(1512,936844940499099788),(1523,56628540227631),(1529,1002768005627685544232784904196),(1532,53332622876701),(1539,1044942874816946247),(1542,62870636653085369849487496),(1545,1148518522240155798),(1547,68725651120160),(1551,68725986992195),(1553,122602056810525),(1559,1148545463832297679),(1567,140204712960220),(1569,29140413816852),(1571,46732935602205),(1573,140754602811582),(1576,140204713099439),(1577,69823015346224),(1579,8523538499),(1585,69822679760918),(1586,69822679785494),(1589,1153061707238989887),(1591,68726725247029),(1592,68723033915428),(1593,7563957791726800871560),(1594,47832447107091),(1598,53330475188253),(1601,1148555359906676919),(1611,262474118076966323544475885574),(1619,86321663098964),(1621,14315123789751604518916),(1625,8523251547150365376678),(1631,215421516141055859897210675204),(1634,563003285440069692),(1635,10256777048639016419346),(1639,828750302433935505),(1643,563000534513369133),(1644,391858251249369095),(1646,68727664771117),(1650,69826371084375),(1657,53332622811168),(1660,8486529194685113376822),(1667,1639378441399214124),(1675,119860593524832),(1676,1153060608801571021),(1680,9445872504003733618864),(1681,454892702778335252),(1691,104465954168998),(1707,3837377684775725506565),(1708,4464575992130506661895),(1712,752170963067977783),(1713,55617340012335922936791142),(1719,1819524075560099884),(1720,8389484597),(1721,8052374130474456311964522525278231),(1733,468400752277233669),(1747,29140078370836),(1753,3136266277794537988117)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2745328 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x174c68b82a11469 0x14d402f83e90402 0x19042f085f70032 0x162446488cb07d6) (w 0x13c02c88d50b16 0x29e468835711a2 0x6ec4d54005800a 0x156a056c2b716f6)) (q (w 0x34c0d58103887e 0xbf46d38241148e 0x13c00280a706ee 0x160b288d3004a) (w 0x1142012c1fd0469 0x594469404f8a6a 0x9740de8238814f 0x8ca029c1ef00a6))) (q (q (w 0x5600a801b003e 0x14cc49480f70241 0x7e02982308037 0x101a029c07b0465) (w 0x3cc20440f7837a 0x3ec2a940f38216 0x190c0798409098e 0xe3c07b40f38682)) (q (w 0x22e207bc3d50676 0x3443840fb800a 0x13a41cb411b90de 0x6f41a741218502) (w 0x88c08b80f28263 0x52079c33f07d6 0x1384023411798e6 0x312c00a40478d72)))) (q (q (q (w 0x6e461f839909fa 0x51e45f86b91176 0x8e20a4c4c11095 0xe04161801f00a6) (w 0xb9427080f9069e 0x7e0e2834107d6 0x220c0b880d50729 0x3565f9811880a7)) (q (w 0x52031c34100c5 0x4c40ca41198146 0x112c43a41518682 0x35401941698502) (w 0xe6c07087e30376 0x3c42a940338132 0x43c092832f0e72 0x624043833f076a))) (q (q (w 0x3439687e901ab 0x22ec245814682e3 0xf429e86570d72 0x26740908be70066) (w 0x153c0b8811b05a6 0x3439687e9117e 0x1d643d482588243 0x3bc599866b036e)) (q (w 0xb3439f40ef8a62 0x5f40c28469092a 0xa44bd88bb01de 0xd9c1bb803d0d72) (w 0x109c34a80870242 0x1cb43f488bf117a 0xa2090c00d1172 0x21c4225803d085e))))) (q (q (q (q (w 0x5c600588bb0fd2 0x5c02084e9007d 0x98445f803282ff 0x5fc0b8899d137a) (w 0x1cb42a787e3079a 0x23fc21d87748067 0x10540a081e51ae2 0x51a0c3c0170932)) (q (w 0xb34639803d17ce 0x5c43e4844b05a6 0x6140c388bb0fd2 0x153c396803302fa) (w 0xf401488ba8067 0x51e1b38377002e 0x51c21380870065 0x112c46b40338b0a))) (q (q (w 0xcc0c088e90502 0xce213812101f6 0x63430f83450029 0x12543c687148243) (w 0x6140c187c70fce 0x1ae4547804702fa 0x195c043800b1156 0x7cc6534171916a)) (q (w 0xed40c48125065e 0x21c0c3c33f021e 0x9a404a815a8327 0x26f401585730546) (w 0x92c0954095933a 0x2b34365820d032e 0x1f9a095c6f905a6 0x175434d4197830e)))) (q (q (q (w 0xe641578a3d046e 0x60c1ba8c7d1126 0x1ae4321833f032e 0x341c4094197916a) (w 0x1e7409582f30892 0xda433581b70e4a 0x14e444188af012a 0x14f44e68be70a62)) (q (w 0xb1c0dd409585a6 0xdd463e8c430696 0xb4c4e6853d012a 0x5c4213819710de) (w 0x22a44568883115e 0x60c0294095810e 0x148c66b40538fce 0x16ec637412b8792))) (q (q (w 0x4ac377822909da 0xa8c1cd824b01ea 0xac2b984cb0192 0x104c1478be7139a) (w 0x4f40c3886f05a6 0x21c04a837700a6 0x229c4568883115e 0x1f9a04ac0331152)) (q (w 0x1ae42178b171846 0x31f41cc80208193 0x314438a87e70a06 0x68c26a87630c4e) (w 0x136c064886f137a 0x1ae40148c3f06ce 0x21ba010c8a90016 0x4ac11e40c98326)))))) (q (q (q (q (q (w 0x104c01582d30452 0x4f4064812b851e 0x22a401088b500a6 0x161445588a7115e) (w 0xcc45680950b06 0x2560de85928067 0xd040a884d318a1 0x242406d83588193)) (q (w 0x13ac284852d09a2 0x2ccc06487e902ce 0x221c45f88150d2a 0x22ec29883411172) (w 0x133a064c00d00c6 0x1f243f48171892a 0x20540be81850306 0x3406488bc830f))) (q (q (w 0xf7c603801a8193 0xab4592852d182e 0x2ccc064803d09d2 0x18c45d8531030e) (w 0xcc34a80870682 0x109c45c88bf117a 0x18d40b7401b801a 0xfac2ab855507be)) (q (w 0x13a450988228193 0x8d40f7820682df 0x64e0438341069e 0x65e50a83df05d5) (w 0x161445d419d86fa 0x6d6005801e835f 0x504149802d0099 0x6bc45e4141882a)))) (q (q (q (w 0x1f8c0428cf90282 0x70609e81b5037b 0x190c25181310889 0xb0c11c41318676) (w 0x8cc0e1834f038f 0x21c09881110216 0xcc0e0833b0016 0x6ba085c01b0b06)) (q (w 0x2c0008181097a 0xc241b381968003 0x8e40ed855905c6 0x2c04380fb0682) (w 0x160c1f581c5007a 0xdf40c183948223 0x44404281bd03b6 0x2aea088c03d0fc6))) (q (q (w 0x2edc01f837d00f2 0x3cc04281db183e 0x401e8111006e 0x600d80330216) (w 0x8ba00dc1830991 0x49201fc32d028a 0x64c0c481c3123e 0xd04043881101f2)) (q (w 0x21602988b480f3 0x1124136843b1611 0x15a079c8831026 0xd0411a8811123e) (w 0x68c103800f010e 0x15f42988b3301e6 0x21433183d5008e 0x1e43f381830036))))) (q (q (q (q (w 0x229c4568811026e 0x109c1a08087012a 0x3e00088a90066 0x22ac25e801f0109) (w 0xcc454800f0b0a 0x107400088ad1022 0x11f40f340018066 0xcfc292823704de)) (q (w 0x3e0fa853f010e 0x1ae438f84191281 0x9c400fc5e10c82 0x52019c53f03ea) (w 0x1cf41fe80478a3a 0x26c468c803310e2 0x2c00b803d0d72 0x429f85e10c82))) (q (q (w 0x14fc00781688067 0xcc1bb80fb01b2 0x8da019c0010016 0x15e29f82c303e2) (w 0x1e60fa83b51965 0x5fa06cc2e10676 0x42e0a0818306fa 0xcc00582530079)) (q (w 0x142412841118002 0x15c12e8a4f02a2 0x19041a08087012a 0x2c06c853f0bc2) (w 0x36608880330002 0x61c2948509149d 0x4c627485e10c82 0x972085c7e30215)))) (q (q (q (w 0x21c04a80570262 0x2c06c810b0682 0x444000853f0066 0x35c36f403381f6) (w 0x36601580ed0ae6 0xc609581b10062 0x3e000800b001d 0x272416481d50071)) (q (w 0xe6409b851f0a3a 0x190435c840b1362 0xa3a01cc53f0bc2 0xc606e84130062) (w 0x157c0058039116a 0x229c45488af0002 0x3e019800f10de 0xe60d1861718e1))) (q (q (w 0xd04043805702a1 0x3c4548253010a 0x3e019800b0002 0x2f3a019c0e1033d) (w 0x193452e40dd831e 0x2cc39240ed86de 0x2ce3f180330d8a 0x42e29a85950655)) (q (w 0x97410981a30701 0x11ea088c1d50542 0x1862095c3eb071a 0x1012098c2db093a) (w 0x8c30784a10196 0x18cc12584b70976 0xea0a0c8af01fe 0x35ca0b4c51d0266))))))) (q (q (q (q (q (q (w 0x2b7c119417f8636 0x139c1f34187923e 0xcc16b84ad1a46 0xe00180e1093a) (w 0x16420c9c1bf0079 0x520cbc00b089a 0x43c0c483370786 0x190c32b86b90492)) (q (w 0x2c438803d0fd2 0x29c0c183cc833f 0x5c1cc819f06ea 0xd9c2ae8454835f) (w 0x1ae41ea8197079a 0x67c01e8183027a 0x6bc00b86950e82 0x69405a41978732))) (q (q (w 0x12a4371828103ca 0x13a452380e91426 0x2d40f241af86ee 0x6bc00740b599ae) (w 0x520cbc0fb032e 0xfac51a83fd07d2 0x19042f08a970a6a 0x16242c5887710ea)) (q (w 0x10740d7c00f0236 0xa0cbc1970732 0x69406b83f30e8a 0x77c02285210426) (w 0xe26186690716 0x276c29e80e10a5d 0xb4c26187e31562 0x14dc21d855a81c3)))) (q (q (q (w 0xb4c14081e5198a 0x35c65541a586ee 0x13a427c8cc48363 0x14a40a9852c837b) (w 0x1e540de83bd0b6e 0xe6c3f180d70e56 0x198c27489b9073e 0x69c6ab83d282a7)) (q (w 0x20ac5d385310a66 0x1c03441bf83be 0x60c2a280eb0432 0xf3466286751b16) (w 0x1b7c36984e90342 0x10b409880ea800f 0x2b5432584c50a76 0x14b422d86ef06c6))) (q (q (w 0x1c1be83bd0a52 0xe7c1cd80d70dbe 0x1f8c33184e91372 0x16240014007901e) (w 0x1c8420d81b08007 0x1fa2034c39f0736 0xf3445d818308de 0xc0348267034e)) (q (w 0x19a40ef8213004e 0x64c01e88bf0b12 0x3c1cc8695002e 0x1c0a94003832e) (w 0x341cd839f034a 0x6540ea8384800f 0x9ac3f4847f0426 0x146433a81830f92))))) (q (q (q (q (w 0x1c12f837b182e 0x13a41cc800b001a 0xe6c1cf8003034a 0x22ea003c00f032e) (w 0x3d40ea88bd0bee 0x1b9c07580c50642 0x10ec3ba83e70e9e 0x60c308860f005a)) (q (w 0x5bc66288ef0cea 0x54c1bd8c1719ba 0x26e400385890b16 0xc33184e9034a) (w 0x65c007839b073e 0x10b46c584ae8007 0x5bc0168cc4800f 0x1400188b8804f))) (q (q (w 0x3445c40038006 0xf2c0c1819e800b 0x1dc1194069814e 0x4c603b8c7281af) (w 0x272407680330a5d 0x198c27489b90fc6 0x17dc02f84f082a7 0xdc1bb8068832f)) (q (w 0xf2c1e28871076a 0x3861b480e080d3 0x113c24d83a90029 0xa44bd88bb01c2) (w 0xd9c45f800b0d72 0x34001800f078a 0x2441e7855081c3 0xedc071419f98e6)))) (q (q (q (w 0x3fc0cf85010242 0x11fc07c805502d2 0xf42748377000e 0x1f243f4806901c2) (w 0x1ab40be818306ce 0x22e445f83cb078a 0x34001800f0016 0x1a407087e8800f)) (q (w 0xf141bd8379007a 0x1e003800d0006 0xf2a034c2d30a6d 0x3e418740e1806e) (w 0xc7410982d10346 0x112c20e40e383be 0x28c44658877002e 0x67e2c48583117a))) (q (q (w 0x162c00181470789 0x6ba0d0c00f000e 0x6840708875032e 0x1c2c58003033e) (w 0x20c0b840e1801e 0x2c3e787ef028e 0x51e007858b0b12 0x185c50689ff0ab5)) (q (w 0x80418e82850c22 0xc4c2fb805f03aa 0x1f3423f801082e3 0x3c2c5800b0fda) (w 0x13a41bd81708023 0xa40ea803d1652 0x51c0d080110bee 0x1ab40be818306ce)))))) (q (q (q (q (q (w 0x162c00183cb078a 0x384007800701f6 0x1e0cb88ba8007 0x6f41e085b7090d) (w 0x1ca4364876b0f2a 0x52a008c4e9164a 0x20a430a82d507c2 0x1132070c1ab0442)) (q (w 0x2c3968bf90a12 0x3841e080ee828f 0xa42c384250562 0xf40a387e9085e) (w 0x34001800b0d2a 0xa0420e40e1801e 0xac415b80e10022 0x46c45e88b9057a))) (q (q (w 0xc007800d117e 0x3be35c8d2081c3 0x1254077801111d1 0xaf415882b70f9e) (w 0x162c51888cb11c6 0x3c07085830b12 0x333a070c003055e 0x1fa407f80db02b2)) (q (w 0x311c104838b133a 0x3be1b3800d0626 0x59c63e850918d5 0x3bc23784370fd2) (w 0x2c0148c3f06ce 0xc00782bd0f92 0x16ca014c6b9001a 0x177c6ab87a10ac6)))) (q (q (q (w 0x22ec5d3882b0a62 0x22fc01e81df0052 0xac415b80a7117a 0x3843f180030d2a) (w 0x692014c00d001e 0x130c07681530512 0x22f2076c4e91642 0xac40088817037e)) (q (w 0x198c4dc800d057a 0x3c00184e91642 0x3401488b90d2a 0x5c45e402981c2) (w 0xaf4158801081c3 0x384077c4e91642 0x16242c580fb11c6 0xa6001800f0052))) (q (q (w 0xa0a00fc639003d 0x25d40a3824d07f6 0x46c0c9803d0f92 0xabc007800b057a) (w 0xa42f0855f0006 0x262053c0a7001a 0x94c1988ab10776 0x64c01e81970b0e)) (q (w 0xa42af80030016 0x3c0538313001a 0x46c01b8486814f 0xa0440b8b7b0ed6) (w 0xac415b8011164a 0x3445f84e9057a 0x460538003001e 0x9c07580c500a9))))) (q (q (q (q (w 0xefc0c183c102de 0x205c370876b090e 0x3bc59287250e52 0x198c4dc82bd0562) (w 0x9e07684e91642 0x29c001800f0022 0x7c45d4005800a 0x160c0058871007a)) (q (w 0x64a008c00f0b16 0x44189855f000e 0x142c58029002e 0x26e40774007801e) (w 0x162c003866309d2 0x3ec0078003000a 0x1628c87c68007 0x27c09780d70181))) (q (q (w 0x5d404b84930202 0x48436381790632 0x1f1c003c18b021e 0x22d400583770a32) (w 0x3c4548157010a 0x21bc20e83b50006 0xbbc0a440118006 0x6ac04e837101e6)) (q (w 0x30fc4558d590a62 0x14ac67984db0a92 0x22d435c800f0a52 0x43c090401f8006) (w 0x1f9c12480468053 0x2c252801f0306 0x22d435c85090c86 0x22b41da841d0006)))) (q (q (q (w 0x404098401f8006 0x304c17482e70466 0x2f440a0806f040a 0x540c584930122) (w 0x146428e851f0f8e 0x1424456800b06ee 0x21bc008801f00a6 0xc00788a9114e)) (q (w 0x46001886f083a 0xd54455859f0041 0x7e00188af001e 0xd9416e81390029) (w 0x10dc09b83a905c6 0x7c22783d502ba 0x2c32b86b9062e 0x860018011115a))) (q (q (w 0x104c03480d9051d 0xaf40338668808f 0x5d409781870f8e 0x1560118189123e) (w 0x3032037c0ad09c9 0x1f1c1578083092a 0x4dc35683cb0312 0x1bc36580550732)) (q (w 0x220c457800b0172 0x3c4e681df18ea 0x1dc08b40558006 0x1b405b40138026) (w 0x61c119813702d6 0x3e401d81690026 0x6143e3847f003a 0x4f4023805502fa)))))))) (q (q (q (q (q (q (q (w 0x2c01088b5010a 0x22b40ef8c75115e 0x229c00788a90022 0x40400240218006) (w 0xb7410a83670712 0x7c25e83d51156 0x3c00586b90b92 0x1624780031152)) (q (w 0x1bc26f85490eb9 0x77c05c85290a56 0x1f1c04184ce803f 0x624023801f030a) (w 0x1445a80851776 0x147c00a8431091e 0x31d401085090a3a 0x22b4453801103be))) (q (q (w 0x3c44188af0016 0x1a002c0031152 0xddc28c87c7076a 0x239404288b50016) (w 0xc00788a9000a 0x6ac1a14011883a 0x36c5768160803f 0x2e3401480d30122)) (q (w 0xe6415782b1031e 0xf1c1e684db0902 0x1a541e485290a56 0x1f1c284886f115e) (w 0xc00783770a32 0x17dc56484d48043 0x10c4453801f1156 0xabc0418c728077)))) (q (q (q (w 0x5f41da80290076 0xddc28c87c70042 0x144728085116a 0x21bc008800f1152) (w 0xed42a640118006 0xc43780050022 0xdd419c87e68023 0x147428f82bf002a)) (q (w 0x26c439a8399075e 0x190400586b90816 0x47c2fb40218bc2 0x6ac0d488ab0556) (w 0x22d4209837700d2 0xc45788a70042 0x860078011000a 0x120a014c003114d))) (q (q (w 0x5fc125875d0a1e 0xdb41cf81bb0e4a 0xaf428c86ad090a 0x23c0f4403b8172) (w 0xedc09b806d081a 0x7400981870466 0x3e4005816908fe 0x61401d40138312)) (q (w 0x2c1298012803b 0x3f40b6815e8027 0x2f441a380bd081a 0x147c00a84930122) (w 0x62c23f80130a3a 0x21409e801d0f8e 0x840148253116a 0x3c44188af0016))))) (q (q (q (q (w 0x4400280031152 0x9f401c84b4800b 0x43c00381210a12 0x329c041818f076a) (w 0xfc402f85830016 0x14643e38085152e 0x6447288b506ee 0x22b42c588ab114e)) (q (w 0xc00780050b12 0x5424781148023 0x65c1008299146a 0x178432085830022) (w 0x2a5c1fe805f0bee 0x1624456858b1156 0x22a4001800f000a 0xdf40cc40038006))) (q (q (w 0x46405f40058306 0x52007c18b18e6 0xbc3604011891a 0x331c04c86e9095e) (w 0xcc16987e306a2 0x14dc110855a8027 0x86005825c803b 0x1c52014c00b13e5)) (q (w 0x2c21b402f8016 0xe60058ab88067 0x65201dc00b0a0d 0x2c1a740478016) (w 0x17e005827480ab 0x512036c00b026d 0x2c080406f8016 0x21600584ce80ef)))) (q (q (q (w 0x542047c00b0239 0x2c01f40918016 0x25e005858e807f 0x1a04ec00b0221) (w 0x112c46e40078016 0x4a4047400b8502 0x27e0cd88f8811f 0xb12053c33f03f1)) (q (w 0x103c45940ad8762 0x22cc09d8016816f 0x17cc11c40bd9186 0x25c12b8c830592) (w 0x190c1da83330c62 0x296204bc10f067e 0x193451b40a18142 0xa0405a40bf8dde))) (q (q (w 0xd7c0748377142a 0x21f416980b589d2 0x30646188b3002e 0x25a062c183176d) (w 0x31416f85090346 0x13a406080bd01ce 0x230c459801706ee 0x3543fa4097810e)) (q (w 0x25e06080bd012e 0x142400385190fa5 0x25c3aa87f506ee 0xed446188b3002e) (w 0x2a003c0c1017a 0x1e341658029025a 0x6143e98083001e 0x187c5d580070082)))))) (q (q (q (q (q (w 0x190c1da810f0312 0x1d543fa80bd0182 0x234446188b3002e 0x2e0b98528800f) (w 0x233204bc18111d1 0x21fa05ec5ab0f16 0xe8404c40c18b22 0xdcc2a58c52818b)) (q (w 0x254427a831e81ab 0x132a06bc2d3074a 0xa3c4de8351018a 0xddc1d08c65064a) (w 0x3661ce8102818b 0x1ce1d0807313c1 0x19ac3778bb30905 0x30bc2f682c081c3))) (q (q (w 0x3a621588be81cf 0x22da075c0030881 0x13b421a40ed8006 0x143c2a4852a81df) (w 0x3424c80ce81e7 0x7d469b40cf802e 0x7dc4388399067e 0x3f645e87e30846)) (q (w 0x3ea012c10f0049 0xac11e40318062 0xae16982f705ea 0xb4c00180b5116d) (w 0x1f8c21180b5800e 0xabc14885ca8203 0x68c286805b00e6 0x229c14e80990026)))) (q (q (q (w 0x3544d0804303aa 0xf407484410742 0x3ec043853f0202 0x1c16980030abe) (w 0x29c2da886e80b7 0x1ce07d851100b6 0xcfc0fa86450049 0x16c0018881004b)) (q (w 0x40629f8087000e 0x3f408080730079 0x1ce080855f007a 0x14fc03980250b21) (w 0x2412012c05b010e 0x27ec28882931b66 0xc2039c86f00b7 0xc601288e911c6))) (q (q (w 0x78c14a86f9024d 0xac56183a715e2 0x1f8c01884b304e6 0x144432486a10f16) (w 0x5c05a80fa8057 0x9400088b71102 0x108c43b4031800e 0xac43740b58fc6)) (q (w 0x35c406580b5019e 0x1c01285111336 0x3ec01886490cc6 0x1a8c48583008057) (w 0x2d61d08511144a 0xf404b80c102ca 0xae01880250056 0x3ec2c1844b0285))))) (q (q (q (q (w 0x445b800d002e 0x22b2018c007004a 0x29409240cf80b6 0x137c0c4810f00fa) (w 0x29744cf805309da 0x1444067808706ee 0xcfc18980250fc6 0x3ec01886490056)) (q (w 0x8d41d5823680a7 0x329c092407d865e 0x33cc18140a58312 0x2b5c1ba80090a56) (w 0x7cc05287e70306 0x2cfc043842700fa 0xcfc3f18511021e 0x5c07480310056))) (q (q (w 0x14c01e816500a6 0xddc52e88b88057 0x44638649114e 0xc60158007004a) (w 0x29f45d986930d49 0x143406184e7036e 0x2640dc8013133a 0x22fc45387e3131a)) (q (w 0x22f4169806101aa 0xac46383a106a2 0x3ec00380250002 0x4c2c281b88027) (w 0x22f445f88a700c2 0xac46383a105a6 0x600380250002 0x10840f9842700f9)))) (q (q (q (w 0x21c39c812501e2 0x1cb4126810f0312 0xcfc01e802b114e 0x22e401880010182) (w 0xdcc07040018056 0x415884ee8027 0x12c4b980ee804b 0xb5c48b89c1112e)) (q (w 0x32c1ce801d0c2e 0x10f4288899f006a 0x43f180e50c92 0x35c069402b86ee) (w 0x12ec309805c8063 0x1b145a7831b0496 0xc413987250126 0x292421e8511017a))) (q (q (w 0xc1403487e3054e 0xa92018c00105a6 0x11c414e81810346 0x1c00184410002) (w 0xa72025c03d114e 0x229c02585870356 0xc220811b0002 0x2702029c03d000e)) (q (w 0x1a8c485827f08c2 0x35423883a11586 0x110415380530a22 0x46c0018001007a) (w 0x231a029c00701f6 0x46c0298003018a 0xc445b405d800e 0x3ec029805d001a))))))) (q (q (q (q (q (q (w 0xc6003811b0006 0x14643e485510159 0x3ec0008367005e 0x4a029c189021e) (w 0x2b6406383691772 0x43f181850a32 0x5541ae401381f6 0x15bc01d8039026a)) (q (w 0x2b4017851b0152 0x1c00184910106 0x62408785c30c72 0x14c01d80a08073) (w 0x6240878393005e 0x4c01c8468805f 0x14e00380eb117e 0x2a4010803b0ef1))) (q (q (w 0x1760878083015a 0x4c234871b005e 0xc07588bf0062 0x2314453824d000e) (w 0x4e45380fb0e5a 0xc45385b5118d 0x4e07d8013000e 0xfdc2b2815b0209)) (q (w 0x92c32789c10bba 0x1b343d4849f19ca 0x24101856b0016 0xe42348185018e) (w 0x14440188313049a 0xc45b80fb0002 0x3445a87e3115e 0x14a2005c0070026)))) (q (q (q (w 0x9424b800900fe 0x22bc3f183750306 0x407d8511167e 0x4c0068003116e) (w 0x2e0058025800e 0x325c3a683e51579 0x80c679806700ca 0x61410c89db018e)) (q (w 0xdcc02e8469057a 0x2cfc018831306ce 0x9412681890a22 0x22bc00188b701f6) (w 0x4c00680010356 0x10cc4dd4025800e 0x40128829003e 0xc45b80fb0a22))) (q (q (w 0x22ac0098007001a 0x4c00688b50016 0xac07d400b800e 0xc45b80310626) (w 0x1c009800d115e 0x9ec025400b8016 0x2c2c480970b06 0x1c01e80eb0002)) (q (w 0x229a009c0c101f6 0x7e00585830896 0x7c00082a900e5 0x2c2c184590026) (w 0x3ec00980070006 0x39427480b28027 0xf425980af01f6 0x238443a84990986))))) (q (q (q (q (w 0x22ac46c85871176 0x4005858b0026 0x1fa2009c0070006 0x4c45380530e5a) (w 0x19642668690804b 0x2d342b7827705d2 0xa942e983ed039e 0x162c00b8925009e)) (q (w 0x191401e810b0c72 0x25c009853507fe 0x160c00380010b12 0x9407d402b8016) (w 0x7c012c03d0056 0x291459f801c803f 0xfc44e0861706ee 0x191406585d50aee))) (q (q (w 0x1444072878b0a6a 0x160c45b88ad0c92 0x94009800b0b12 0x7c00380030002) (w 0x9400585830896 0x16c07d401d81f6 0x7445588bb11c2 0x162c00180130626)) (q (w 0x600380010016 0x18a003c19102ed 0x4253400b8002 0x8d403780508027) (w 0x40f9833b0462 0x7e0008340803b 0x96119807b040d 0x2f1a015c19d0ff1)))) (q (q (q (w 0x1bc43ad402f8b12 0xb6c59583f9020e 0x268419185d70aca 0xe840ef81c905fe) (w 0x374008878c8063 0xe4407c818d00be 0x60c5e140118002 0x13a40588ab68073)) (q (w 0x1412025c03d0d76 0xa7c04b85091ac2 0x2340d18999005e 0xd740518381055e) (w 0x146c5c28021001e 0xfac07c84910152 0x198c00188c710e2 0x12543c680330b86))) (q (q (w 0x86000818d0106 0x73415784310135 0x3241e58bb30396 0x59c27581830806) (w 0x170c0198021049a 0x20c24a878d0096 0x1f240c683a10b3e 0xc46388710c4a)) (q (w 0x230c453800b117e 0xca005c0010fc6 0x942238071038e 0xb9427082a50ec6) (w 0x8600081c507d6 0xbe2888a6504a1 0x76c017802b116d 0x7c0da8021007a)))))) (q (q (q (q (q (w 0x2c00181c509c2 0x10c2f740218002 0x12e1d0822d0057 0x167c02585890055) (w 0xae532803d0742 0x1264324841508e9 0x21bc060859107de 0x6ea015c5390056)) (q (w 0x336448980f50caa 0x283465f844306f6 0x16e4016866d0cea 0xf7c47581eb0526) (w 0x3400284a90b12 0x23d417d803d0932 0xac07588b71102 0xc3f183eb0042))) (q (q (w 0x4aa010c0010016 0xae00080bb0c6a 0x62415c84dd011d 0x12a2016c00100da) (w 0x13a424c829300d6 0x11ac274852d002e 0x2eec2878183002e 0xdfc3e9404f802e)) (q (w 0x2eac2e2860500ee 0xb4284851d047e 0xac02382550bd2 0x167c02787f501f2) (w 0x5c27488ed0a72 0x100447d80011166 0x8400588b310fa 0x40c580848017)))) (q (q (q (w 0xae000830c8043 0xf52016c0010615 0x41f540478002 0x14600082e0809f) (w 0x1072029c0010721 0x4019405b8002 0x17600082ce8067 0x17aa030c0010e6d)) (q (w 0x41ed40638002 0x19e000867c80cb 0x152034c0010961 0x426c40558002) (w 0x1be000894280d7 0xf4200cc0010031 0x40ff40718002 0x1de000846c80e7))) (q (q (w 0x3e203ec0010679 0x40e2407f8002 0x136000804c810b 0x70a046c00101a1) (w 0x401b408f8002 0x24e00082e4806f 0x160204cc00104b5 0x4048409b8002)) (q (w 0x28600080f68123 0x38a04ac0010129 0x404e40a38002 0x2e00580fa8003) (w 0x2adc1b6837b08c9 0x22ca04ec17b1206 0xc46340a581da 0xc46a40ad9186))))) (q (q (q (q (w 0x76270801c815f 0x13c03280930465 0x74005833f010a 0x760058099010a) (w 0x23ea032c07f0245 0x2c00c88eb0a4e 0x27a00cc0a5003a 0x4a042c03d01d6)) (q (w 0xe1a009c00b0626 0x2628880090036 0x1f9c06384971152 0x22bc009803700d2) (w 0x362049c00b003a 0xf1c4cf82b1056e 0xf42a183cd006a 0x14e4052807d0126))) (q (q (w 0xdc00e8051009e 0x3ea00ec7e30016 0xd60058037081e 0x7401a805b0031) (w 0x492005c0130016 0x158412740138576 0x144c48482448033 0xdac5fc852d0796)) (q (w 0x263427581830c02 0x114033401d8742 0x75c6c58323042e 0x9c04e8b630156) (w 0x13a40028cdd0cda 0xc41d088bf0c92 0xd6273896a804f 0x63409280db1431)))) (q (q (q (w 0x266400940458102 0x7c029806b0136 0x2664092401380fe 0x29741b380870136) (w 0x624009803d0c92 0x1f22009c01f00fe 0xf845dc8999008a 0xd9c1b582450136)) (q (w 0x31f428983cb0a5a 0x1fa40b384eb0306 0x221c45d801f0026 0x22e41d0898d117e) (w 0x4cc2b740458016 0x136c282816301ba 0x355c03388bd0956 0x183402481d503be))) (q (q (w 0x1a844858915144a 0x63445d858b0742 0x22e402286250f92 0x1fc09e88c3114e) (w 0x62024c00b00a6 0x98c01a80610062 0x22fc44383c7018e 0x22ec2c583a1131a)) (q (w 0x13fc00840198016 0x4630e813f0ade 0x141427f84fd0add 0x2a43c6800100be) (w 0x28c45e8047092a 0x11c45d88c30b16 0x17a000c00b00a6 0x12543c6800f09fa))))))))) (q (q (q (q (q (q (w 0x18c598400f855e 0xc8c01182db03ba 0xe8407f857518c6 0x3c00080108047) (w 0x8c03f818d0106 0x142428980190a46 0x22ec1d0803d0092 0x22e402286250f92)) (q (w 0x4f445f88c3114e 0x162c01340018016 0x400e87e8801f 0x221c022858b001e) (w 0x230c45388bf1176 0xb2000c00b1172 0x7b40f9803300e2 0x11c050803b065e))) (q (q (w 0x4c3f48005007a 0x221c087807d00a2 0x13a466e8568801f 0x1a008cad90c92) (w 0x1fa40b385131766 0xd4008803d00d2 0x221c007858b018e 0xdc56c88bf1176)) (q (w 0x4438800b1172 0x53a000c8a71186 0x2003c3830116 0x14fc021400f816a) (w 0x3c00088ad0742 0x45328001002e 0x2cd40d985c08023 0x10441ef806f1746)))) (q (q (q (w 0x1c643ca846707e2 0x1d8439784810e1a 0x33cc2958427010e 0x161429880f30036) (w 0x15f401b80e90a22 0x2c0608069049a 0xac04786328027 0x7d43228077066a)) (q (w 0x1440098097011a 0x5c3f180c1003e 0x5c459803d008e 0x1222009c0110002) (w 0x32c6b781e30ed6 0xe742d585d700ea 0x16142988903179a 0x22aa00cc6490a22))) (q (q (w 0x6443a8037019a 0xc4200cc00b0fc6 0x15c02a8189011e 0x1fc00f8877010e) (w 0x144402088ac8037 0x762888037014e 0x6400e801b005d 0x21f401b80b68033)) (q (w 0x4400080130032 0x12c2cc80968023 0x162c0348591001e 0x22cc008803d0b0e) (w 0x3e0058001002e 0x60c24b80c70011 0x24007824c8013 0x4400b88af1106))))) (q (q (q (q (w 0xe8a004c001007a 0x192406580e50172 0x462b80bd0a22 0x21d42c5811a801f) (w 0x4532800f006e 0x44c193400f8016 0x6240878073024a 0x2eec43e87f500fa)) (q (w 0x3c459840100ca 0x4400480010a22 0x2402c80008013 0x26047803e8003) (w 0x2c46e800311c1 0x4042400f8002 0x4e00080ac8023 0x3c2c2800d0149))) (q (q (w 0x9200cc0010026 0x4a4084808f084e 0x1fc0c484d7024a 0x81a00dc087003e) (w 0x7c0868129011e 0x8e24c805c803b 0x6ea012c50f1775 0xdf406f83c7000e)) (q (w 0x1d743b0820d06b6 0x13a424c80891716 0x941be818308d6 0x333c213801c800f) (w 0x8c00387d3031a 0x1f8c07d801b0fea 0x23b42af800f0022 0x64043801f10fa)))) (q (q (q (w 0x1e0008013014a 0x23ea007c50f0871 0x1c00c800100b6 0x4600088c6800f) (w 0x13200cc0010149 0x1420a84a907c6 0x5c24c80af05f6 0x64005800111c2)) (q (w 0x43f188810022 0x308c5aa40058006 0x244014806d0fea 0x7c0438057012a) (w 0x14fc459808509d2 0x1447d800711ce 0x1600288d10002 0x46000800311d5))) (q (q (w 0x15c403d80090135 0x440fa8d631966 0x1c000833f00a2 0x1e44734009800a) (w 0x14419f800911f6 0x160008007000a 0x12003c39f0071 0x340564009882e)) (q (w 0x6447d88e10b16 0x3600580050002 0x4002800f0299 0x40d6820c8003) (w 0x2e4412387250f52 0x61428c80b90012 0x600c8005002e 0x2604184950041)))))) (q (q (w 0x52007c0410031 0x6ec51a80e7052e 0x143c1e586410732 0x17842cc800f0a16) (w 0x61405c800111ce 0x23b400487d3057a 0xc00b889b11ba 0x60058019000a)) (q (w 0x1c0128b8b017d 0xdf423584e90172 0x1400c8183002e 0x226c47680010fea) (w 0x4c005800311ba 0x34001887d11a2 0xd00b6 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1.H4 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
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
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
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
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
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
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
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
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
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
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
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
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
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
  intro h28 h32 h44 h58 h59 h64 h76 h79 h100 h108 h120 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u107 := (R u108 (R u100 (R u76 Z2258 76) 100) 108)
  have u106 := (R u108 (R u100 (R u76 Z2264 76) 100) 108)
  have u112 := (R u108 (R u100 (R u76 Z2267 76) 100) 108)
  have u124 := (R u108 (R u100 (R u76 Z2269 76) 100) 108)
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
  have u130 := (R Z3330 u207 207)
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
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2745328 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3984,(R u1 Z3 1),(R u1 Z3 1)⟩,Z983,(R Z1817 u107 107),(R u120 Z2906 120)⟩,⟨⟨(R u76 Z184 76),Z4064,(R u76 Z184 76),(R u76 Z184 76)⟩,(R u85 Z1112 85),Z2011,Z3199⟩,⟨Z528,Z1325,(R (R Z2376 u106 106) u112 112),Z3471⟩,⟨Z792,Z1519,Z2646,Z3756⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4004,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1021,(R u101 Z1890 101),(R u121 Z2933 121)⟩,⟨⟨(R u79 Z334 79),Z4100,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u85 Z1166 85),(R u57 Z2080 57),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u108 (R u76 Z609 76) 108),(R (R (R Z1365 u28 28) u59 59) u155 155),(R (R Z2429 u107 107) u112 112),Z3517⟩,⟨(R u85 (R u65 Z875 65) 85),(R u32 Z1560 32),(R u120 Z2686 120),Z3820⟩⟩,⟨⟨⟨Z87,(R Z4024 u107 107),Z87,Z87⟩,(R u21 Z1049 21),(R u37 Z1914 37),(R u121 Z3036 121)⟩,⟨⟨Z405,(R Z4128 u107 107),Z405,Z405⟩,Z1214,(R u37 Z2281 37),Z3319⟩,⟨Z677,(R u76 Z1434 76),Z2553,Z3612⟩,⟨Z922,(R u32 Z1620 32),(R Z2777 u56 56),Z3901⟩⟩,⟨⟨⟨Z139,Z4043,Z139,Z139⟩,(R u21 Z1077 21),(R u37 Z1970 37),(R u121 Z3150 121)⟩,⟨⟨Z469,Z4147,Z469,Z469⟩,(R u121 Z1265 121),Z2333,Z3415⟩,⟨Z719,(R u85 Z1490 85),Z2600,Z3665⟩,⟨Z946,Z1729,(R u120 Z2837 120),Z3945⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3990,(R u1 Z10 1),(R u1 Z10 1)⟩,Z989,(R u108 (R u100 Z1855 100) 108),(R u120 Z2910 120)⟩,⟨⟨Z258,(R Z4084 u107 107),Z258,Z258⟩,(R u21 Z1131 21),(R u120 (R u100 Z2043 100) 120),Z3205⟩,⟨(R u79 (R u76 Z539 76) 79),Z1336,Z2382,Z3488⟩,⟨(R u79 (R u76 Z804 76) 79),Z1533,Z2656,Z3769⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4008,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1030,(R u101 Z1896 101),(R u121 Z2937 121)⟩,⟨⟨(R u79 Z346 79),(R (R Z4115 u106 106) u112 112),(R u79 Z346 79),(R u79 Z346 79)⟩,(R u85 Z1170 85),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3246⟩,⟨(R (R Z640 u5 5) u15 15),Z1372,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3524⟩,⟨Z897,(R Z1579 u15 15),(R u37 (R u21 Z2710 21) 37),Z3825⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4028,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1057 21),(R u101 Z1934 101),(R u57 Z3106 57)⟩,⟨⟨(R u1 Z415 1),(R Z4133 u112 112),(R u1 Z415 1),(R u1 Z415 1)⟩,(R u120 Z1221 120),(R Z2299 u173 173),Z3323⟩,⟨Z687,(R u21 Z1452 21),(R (R Z2563 u58 58) u178 178),Z3635⟩,⟨Z926,(R (R (R u32 Z1630 32) u64 64) u160 160),(R u120 Z2793 120),(R Z3908 u107 107)⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z4048,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,(R u21 Z1082 21),(R u37 Z1974 37),Z3168⟩,⟨⟨Z479,Z4152,Z479,Z479⟩,(R u121 Z1277 121),Z2341,Z3424⟩,⟨Z723,(R u32 Z1501 32),Z2613,Z3689⟩,⟨Z959,(R u100 Z1750 100),(R u120 Z2841 120),(R Z3951 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3996 u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R Z1010 u28 28) u148 148),(R u100 Z1867 100),(R u57 Z2925 57)⟩,⟨⟨Z288,Z4088,Z288,Z288⟩,(R u21 Z1142 21),(R u100 Z2050 100),Z3209⟩,⟨(R u76 Z546 76),Z1340,Z2388,Z3495⟩,⟨Z830,Z1545,(R (R Z2673 u36 36) u56 56),Z3794⟩⟩,⟨⟨⟨(R Z61 u130 130),Z4014,(R Z61 u130 130),(R Z61 u130 130)⟩,Z1037,Z1905,(R u121 Z2941 121)⟩,⟨⟨(R Z376 u136 136),(R Z4119 u106 106),(R Z376 u136 136),(R Z376 u136 136)⟩,(R u32 Z1187 32),Z2183,Z3260⟩,⟨(R u79 Z647 79),Z1389,(R u57 Z2490 57),Z3559⟩,⟨Z901,(R u79 Z1596 79),(R u101 (R u85 Z2736 85) 101),Z3868⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4033,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1062 85),(R u101 Z1939 101),(R u57 Z3118 57)⟩,⟨⟨(R u65 Z434 65),(R (R Z4138 u112 112) u124 124),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1235,(R u101 Z2313 101),Z3328⟩,⟨Z702,(R u21 Z1462 21),Z2586,Z3642⟩,⟨Z932,(R u37 (R u1 Z1672 1) 37),Z2797,Z3913⟩⟩,⟨⟨⟨(R u76 Z175 76),(R Z4055 u107 107),(R u76 Z175 76),(R u76 Z175 76)⟩,(R u85 Z1104 85),(R u101 Z1987 101),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨⟨(R u76 Z486 76),Z4158,(R u76 Z486 76),(R u76 Z486 76)⟩,Z1296,Z2345,Z3430⟩,⟨(R u79 Z771 79),Z1510,(R (R Z2619 u59 59) u179 179),Z3745⟩,⟨Z969,Z1765,Z2852,Z3955⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4000 u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R Z1015 u28 28) u148 148),(R u37 Z1879 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨(R Z296 u69 69),Z4094,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1156 85),(R u57 Z2067 57),Z3227⟩,⟨(R u108 (R u76 Z600 76) 108),Z1355,(R Z2406 u15 15),Z3501⟩,⟨(R u21 (R u1 Z849 1) 21),Z1553,(R u120 (R u100 Z2679 100) 120),Z3813⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4018,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1041,(R u37 Z1910 37),(R u121 Z2977 121)⟩,⟨⟨Z401,(R (R Z4124 u107 107) u112 112),Z401,Z401⟩,Z1194,(R (R (R Z2194 u44 44) u59 59) u171 171),(R u120 Z3292 120)⟩,⟨(R u79 Z660 79),Z1393,Z2541,Z3603⟩,⟨Z906,(R Z1601 u96 96),Z2753,Z3896⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4039 u106 106),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1069 85),(R u37 Z1959 37),(R u121 Z3137 121)⟩,⟨⟨Z455,Z4142,Z455,Z455⟩,(R u57 Z1248 57),Z2325,Z3357⟩,⟨Z713,(R u85 Z1482 85),Z2591,Z3649⟩,⟨Z942,(R u101 (R u65 Z1698 65) 101),Z2824,Z3941⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4059,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u85 Z1108 85),(R u101 Z1998 101),Z3192⟩,⟨⟨(R u76 Z497 76),(R Z4165 u124 124),(R u76 Z497 76),(R u76 Z497 76)⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2353,Z3447⟩,⟨(R u79 Z775 79),(R u32 Z1514 32),Z2642,Z3752⟩,⟨Z979,(R Z1787 u36 36),(R u120 Z2899 120),Z3960⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3985,(R u1 Z5 1),(R u1 Z5 1)⟩,Z984,(R u100 Z1845 100),(R u120 Z2907 120)⟩,⟨⟨(R u100 (R u76 Z185 76) 100),(R Z4081 u106 106),(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,Z1128,Z2020,Z3200⟩,⟨Z532,Z1328,(R (R Z2377 u106 106) u112 112),Z3472⟩,⟨(R u32 Z793 32),Z1520,Z2647,Z3757⟩⟩,⟨⟨⟨Z35,Z4005,Z35,Z35⟩,Z1022,(R u101 Z1891 101),(R u121 Z2934 121)⟩,⟨⟨(R u79 Z335 79),Z4101,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u85 Z1167 85),(R u121 Z2109 121),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u108 (R u76 Z611 76) 108),(R (R (R Z1366 u28 28) u59 59) u155 155),Z2439,Z3519⟩,⟨Z883,(R u32 Z1562 32),(R u100 Z2689 100),Z3821⟩⟩,⟨⟨⟨Z88,(R Z4025 u112 112),Z88,Z88⟩,(R u21 Z1050 21),(R u37 Z1915 37),(R u121 Z3038 121)⟩,⟨⟨Z406,(R (R Z4130 u107 107) u124 124),Z406,Z406⟩,(R u120 Z1215 120),(R u37 Z2284 37),Z3320⟩,⟨Z681,(R (R Z1442 u96 96) u124 124),Z2557,Z3613⟩,⟨Z923,(R (R u32 (R Z1627 u28 28) 32) u160 160),(R u120 Z2790 120),Z3902⟩⟩,⟨⟨⟨Z141,Z4044,Z141,Z141⟩,(R u21 Z1078 21),(R u37 Z1971 37),Z3158⟩,⟨⟨Z476,Z4148,Z476,Z476⟩,(R u121 Z1268 121),Z2335,Z3417⟩,⟨Z720,(R u85 Z1493 85),Z2604,Z3666⟩,⟨Z954,Z1732,(R u120 Z2838 120),Z3947⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3991,(R u1 Z15 1),(R u1 Z15 1)⟩,Z990,(R u108 (R u100 Z1859 100) 108),(R u120 Z2911 120)⟩,⟨⟨Z261,(R Z4085 u112 112),Z261,Z261⟩,(R u21 Z1133 21),(R u100 Z2044 100),Z3206⟩,⟨(R u76 Z541 76),Z1337,Z2383,Z3489⟩,⟨(R u79 Z805 79),Z1536,Z2662,Z3773⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4011 u124 124),(R u1 Z43 1),(R u1 Z43 1)⟩,Z1032,(R u101 Z1898 101),(R u121 Z2938 121)⟩,⟨⟨(R Z349 u69 69),(R Z4116 u106 106),(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1171 85),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3247⟩,⟨(R (R Z642 u5 5) u15 15),Z1375,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3525⟩,⟨Z898,(R u79 Z1591 79),(R u37 (R u21 Z2716 21) 37),Z3854⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4029,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1936 101),(R u57 Z3111 57)⟩,⟨⟨(R u1 Z417 1),(R Z4134 u112 112),(R u1 Z417 1),(R u1 Z417 1)⟩,(R u120 Z1224 120),(R u101 Z2304 101),Z3325⟩,⟨Z690,(R u21 Z1456 21),(R (R Z2565 u58 58) u178 178),Z3637⟩,⟨Z927,(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),(R u120 Z2794 120),(R Z3909 u112 112)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z4049,(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,(R u21 Z1083 21),(R Z1983 u167 167),Z3178⟩,⟨⟨(R Z480 u12 12),Z4153,(R Z480 u12 12),(R Z480 u12 12)⟩,(R u121 Z1280 121),Z2342,Z3425⟩,⟨(R u79 Z764 79),(R u32 Z1503 32),(R (R Z2615 u59 59) u179 179),Z3694⟩,⟨Z962,(R u100 Z1751 100),(R u120 Z2842 120),(R Z3952 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3997 u107 107),(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R Z1011 u28 28) u148 148),(R u37 Z1873 37),(R u57 Z2926 57)⟩,⟨⟨Z290,Z4090,Z290,Z290⟩,(R u21 Z1143 21),(R u120 Z2053 120),Z3210⟩,⟨(R u79 Z550 79),Z1341,Z2390,Z3496⟩,⟨(R u21 (R u1 Z836 1) 21),Z1546,(R u120 Z2674 120),Z3800⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4015,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1038,(R u37 Z1906 37),(R u121 Z2942 121)⟩,⟨⟨Z392,(R (R Z4121 u106 106) u124 124),Z392,Z392⟩,Z1188,Z2188,Z3261⟩,⟨(R u79 Z648 79),Z1390,Z2511,Z3560⟩,⟨Z902,Z1597,(R u101 (R u85 Z2742 85) 101),Z3870⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4034,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1064 85),(R u101 Z1940 101),(R u57 Z3124 57)⟩,⟨⟨(R u65 Z441 65),(R Z4139 u112 112),(R u65 Z441 65),(R u65 Z441 65)⟩,(R u57 Z1239 57),(R u101 Z2317 101),Z3351⟩,⟨Z705,(R Z1470 u157 157),Z2588,Z3644⟩,⟨Z934,(R u37 (R u1 Z1677 1) 37),Z2799,(R Z3915 u124 124)⟩⟩,⟨⟨⟨(R u100 (R u76 Z176 76) 100),(R Z4056 u112 112),(R u100 (R u76 Z176 76) 100),(R u100 (R u76 Z176 76) 100)⟩,(R u85 Z1105 85),(R u101 Z1995 101),(R (R Z3183 u58 58) u190 190)⟩,⟨⟨(R u76 Z488 76),Z4159,(R u76 Z488 76),(R u76 Z488 76)⟩,Z1305,Z2346,Z3441⟩,⟨(R u79 Z772 79),(R u32 Z1511 32),(R (R Z2620 u59 59) u179 179),Z3746⟩,⟨Z970,Z1782,(R u120 Z2890 120),Z3956⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4001,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1016,(R u37 Z1880 37),(R u121 Z2930 121)⟩,⟨⟨(R Z298 u69 69),(R Z4097 u124 124),(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1157 85),(R u57 Z2070 57),Z3231⟩,⟨(R u108 (R u76 Z601 76) 108),Z1358,(R Z2408 u15 15),Z3503⟩,⟨(R u85 (R u65 Z862 65) 85),(R u32 Z1554 32),(R u120 Z2680 120),Z3816⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4020,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1044 21),(R u37 Z1911 37),(R u121 Z2979 121)⟩,⟨⟨Z402,(R Z4125 u107 107),Z402,Z402⟩,(R u32 Z1196 32),(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R (R Z3313 u96 96) u112 112) u124 124)⟩,⟨(R Z669 u69 69),Z1422,Z2547,Z3606⟩,⟨Z908,(R u32 Z1608 32),Z2770,Z3898⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4040 u107 107),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1073 85),(R u37 Z1960 37),(R u121 Z3138 121)⟩,⟨⟨Z459,Z4143,Z459,Z459⟩,(R u57 Z1251 57),Z2329,Z3359⟩,⟨Z715,(R u85 Z1484 85),Z2592,Z3651⟩,⟨Z943,(R u101 (R u65 Z1703 65) 101),(R Z2827 u56 56),Z3942⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4060,(R u76 Z181 76),(R u76 Z181 76)⟩,(R u85 Z1109 85),(R u101 Z1999 101),Z3196⟩,⟨⟨(R u76 Z499 76),(R Z4166 u124 124),(R u76 Z499 76),(R u76 Z499 76)⟩,(R (R Z1313 u58 58) u154 154),Z2354,Z3449⟩,⟨(R u79 Z776 79),(R u32 Z1515 32),Z2643,Z3753⟩,⟨Z980,(R Z1788 u36 36),(R u120 Z2900 120),Z3981⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3986,(R u1 Z6 1),(R u1 Z6 1)⟩,Z985,(R u108 (R u100 Z1846 100) 108),(R u120 Z2908 120)⟩,⟨⟨(R u100 Z186 100),(R Z4082 u106 106),(R u100 Z186 100),(R u100 Z186 100)⟩,Z1129,Z2026,Z3201⟩,⟨(R (R Z533 u12 12) u15 15),Z1331,(R (R Z2378 u106 106) u112 112),Z3473⟩,⟨(R u32 Z797 32),Z1525,Z2649,Z3765⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4006,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1026,(R u101 Z1892 101),(R u121 Z2935 121)⟩,⟨⟨(R u79 Z343 79),Z4102,(R u79 Z343 79),(R u79 Z343 79)⟩,(R u85 Z1168 85),(R (R Z2112 u106 106) u107 107),(R (R Z3237 u59 59) u191 191)⟩,⟨(R u76 Z612 76),(R (R Z1367 u59 59) u155 155),Z2444,Z3521⟩,⟨Z894,Z1566,(R u120 (R u100 Z2692 100) 120),Z3823⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4026,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1052 21),(R u101 Z1932 101),(R u121 Z3040 121)⟩,⟨⟨(R u1 Z408 1),(R Z4131 u107 107),(R u1 Z408 1),(R u1 Z408 1)⟩,(R u120 Z1218 120),(R u37 Z2287 37),Z3321⟩,⟨Z683,Z1447,Z2560,Z3632⟩,⟨Z924,(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),(R u120 Z2791 120),Z3905⟩⟩,⟨⟨⟨Z147,Z4045,Z147,Z147⟩,(R u21 Z1080 21),(R u37 Z1972 37),Z3166⟩,⟨⟨Z477,Z4149,Z477,Z477⟩,(R u121 Z1271 121),Z2336,Z3418⟩,⟨Z721,Z1496,Z2606,Z3668⟩,⟨Z956,(R Z1734 u36 36),(R u120 Z2839 120),Z3948⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3992,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z995,(R u108 (R u100 Z1861 100) 108),(R u57 Z2923 57)⟩,⟨⟨Z284,(R Z4086 u112 112),Z284,Z284⟩,(R u21 Z1140 21),(R u120 Z2047 120),Z3207⟩,⟨(R u79 (R u76 Z543 76) 79),Z1338,Z2385,Z3491⟩,⟨(R u79 (R u76 Z808 76) 79),Z1543,(R (R Z2668 u36 36) u56 56),Z3774⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4012 u124 124),(R u1 Z44 1),(R u1 Z44 1)⟩,Z1033,(R u101 Z1901 101),(R u121 Z2939 121)⟩,⟨⟨Z353,(R Z4117 u106 106),Z353,Z353⟩,Z1180,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3258⟩,⟨(R (R Z644 u5 5) u15 15),Z1384,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3546⟩,⟨Z899,Z1592,(R u37 (R u21 Z2719 21) 37),Z3866⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4031 u124 124),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1060 85),(R u101 Z1937 101),(R u57 Z3112 57)⟩,⟨⟨(R u1 Z420 1),(R Z4135 u112 112),(R u1 Z420 1),(R u1 Z420 1)⟩,(R u120 Z1227 120),(R u101 Z2310 101),Z3326⟩,⟨(R Z695 u142 142),(R u21 Z1458 21),(R (R Z2566 u58 58) u178 178),Z3639⟩,⟨Z929,(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),(R u120 Z2795 120),Z3910⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4052,(R u76 Z172 76),(R u76 Z172 76)⟩,(R u21 Z1085 21),(R u101 Z1985 101),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨⟨(R Z481 u12 12),(R Z4156 u124 124),(R Z481 u12 12),(R Z481 u12 12)⟩,Z1288,Z2343,Z3427⟩,⟨(R u79 Z765 79),(R u32 Z1504 32),(R (R Z2616 u59 59) u179 179),Z3696⟩,⟨Z967,(R u100 Z1754 100),Z2849,Z3953⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3998 u107 107),(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R Z1013 u28 28) u148 148),(R u37 Z1875 37),(R u57 Z2927 57)⟩,⟨⟨Z291,Z4091,Z291,Z291⟩,(R u21 Z1144 21),(R u120 (R u100 Z2056 100) 120),Z3211⟩,⟨(R u79 Z555 79),Z1352,Z2394,Z3498⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z1548 u96 96),(R u100 Z2676 100),Z3810⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4016,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1039,(R u37 Z1907 37),(R u121 Z2943 121)⟩,⟨⟨Z395,(R Z4122 u106 106),Z395,Z395⟩,(R u32 Z1190 32),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3262⟩,⟨Z651,Z1391,(R u121 Z2516 121),Z3599⟩,⟨Z903,(R u79 Z1598 79),(R u101 (R u85 Z2745 85) 101),Z3871⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4036,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1066 85),Z1957,Z3129⟩,⟨⟨(R u65 Z447 65),(R Z4140 u112 112),(R u65 Z447 65),(R u65 Z447 65)⟩,(R u57 Z1242 57),(R u101 Z2320 101),Z3352⟩,⟨Z706,(R u85 Z1475 85),Z2589,Z3645⟩,⟨Z936,(R u37 (R u1 Z1678 1) 37),Z2806,Z3916⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4057,(R u100 Z177 100),(R u100 Z177 100)⟩,(R u85 Z1106 85),(R u101 Z1996 101),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨⟨Z491,Z4160,Z491,Z491⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2347,Z3443⟩,⟨(R u79 Z773 79),(R u32 Z1512 32),Z2632,Z3747⟩,⟨Z971,Z1784,(R u120 Z2892 120),(R Z3958 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4002,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1017,(R u37 Z1885 37),(R u121 Z2931 121)⟩,⟨⟨(R (R Z326 u5 5) u15 15),(R Z4098 u124 124),(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,(R u85 Z1158 85),(R u57 Z2074 57),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u108 (R u76 Z604 76) 108),(R (R (R Z1363 u28 28) u59 59) u155 155),(R u79 Z2424 79),Z3505⟩,⟨(R u85 (R u65 Z868 65) 85),(R u32 Z1557 32),(R u100 Z2683 100),Z3817⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4021,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1045 21),(R u37 Z1912 37),(R u121 Z2981 121)⟩,⟨⟨Z403,(R Z4126 u107 107),Z403,Z403⟩,(R u32 Z1199 32),Z2276,Z3317⟩,⟨Z671,(R u76 Z1423 76),Z2548,Z3608⟩,⟨Z920,(R u32 Z1609 32),Z2771,Z3899⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4041 u112 112),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u37 Z1961 37),(R u121 Z3143 121)⟩,⟨⟨Z465,(R Z4145 u124 124),Z465,Z465⟩,(R u57 Z1254 57),Z2330,Z3385⟩,⟨Z717,(R u85 Z1487 85),Z2593,Z3661⟩,⟨Z944,(R u101 (R u65 Z1704 65) 101),(R Z2829 u56 56),Z3943⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),(R Z4062 u124 124),(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,(R u85 Z1110 85),(R u101 Z2000 101),Z3197⟩,⟨⟨Z502,Z4167,Z502,Z502⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2365,Z3469⟩,⟨Z777,(R u32 Z1516 32),Z2644,Z3754⟩,⟨Z981,(R u100 Z1797 100),(R u120 Z2903 120),Z3982⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3989,(R u1 Z9 1),(R u1 Z9 1)⟩,Z988,(R u108 (R u100 Z1849 100) 108),(R u120 Z2909 120)⟩,⟨⟨(R u100 (R u76 Z187 76) 100),(R Z4083 u107 107),(R u100 (R u76 Z187 76) 100),(R u100 (R u76 Z187 76) 100)⟩,(R u21 Z1130 21),(R (R Z2034 u36 36) u56 56),Z3202⟩,⟨(R (R Z534 u12 12) u15 15),Z1335,(R (R Z2381 u106 106) u112 112),Z3475⟩,⟨(R (R Z799 u12 12) u15 15),Z1532,Z2651,Z3767⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4007,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1028,(R u101 Z1894 101),(R u121 Z2936 121)⟩,⟨⟨(R u79 Z344 79),(R (R Z4114 u106 106) u107 107),(R u79 Z344 79),(R u79 Z344 79)⟩,(R u85 Z1169 85),Z2135,Z3241⟩,⟨(R (R Z639 u5 5) u15 15),Z1369,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3522⟩,⟨Z896,Z1571,Z2700,Z3824⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4027,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1053 21),(R u101 Z1933 101),Z3105⟩,⟨⟨(R u1 Z414 1),(R Z4132 u107 107),(R u1 Z414 1),(R u1 Z414 1)⟩,Z1220,(R u37 Z2290 37),Z3322⟩,⟨Z684,(R u21 Z1449 21),(R (R Z2562 u58 58) u178 178),Z3633⟩,⟨Z925,(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),(R u120 Z2792 120),(R Z3907 u106 106)⟩⟩,⟨⟨⟨Z153,(R Z4047 u124 124),Z153,Z153⟩,(R u21 Z1081 21),(R u37 Z1973 37),Z3167⟩,⟨⟨Z478,(R Z4151 u124 124),Z478,Z478⟩,(R u121 Z1274 121),Z2340,Z3420⟩,⟨Z722,Z1500,Z2610,Z3670⟩,⟨Z957,(R Z1735 u36 36),(R u120 Z2840 120),(R Z3950 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3995 u106 106),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1002,(R u108 (R u100 Z1864 100) 108),(R u57 Z2924 57)⟩,⟨⟨Z287,Z4087,Z287,Z287⟩,(R u21 Z1141 21),(R u120 (R u100 Z2049 100) 120),Z3208⟩,⟨(R u79 (R u76 Z544 76) 79),Z1339,Z2387,Z3493⟩,⟨(R u76 Z814 76),Z1544,(R (R Z2672 u36 36) u56 56),Z3793⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4013,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1036,(R u101 (R Z1904 u69 69) 101),(R u121 Z2940 121)⟩,⟨⟨Z370,(R Z4118 u106 106),Z370,Z370⟩,Z1182,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3259⟩,⟨(R u79 Z645 79),Z1388,Z2488,Z3557⟩,⟨Z900,(R u79 Z1595 79),(R u37 (R u21 Z2720 21) 37),Z3867⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4032,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1061 85),(R u101 Z1938 101),(R u57 Z3117 57)⟩,⟨⟨(R Z429 u137 137),(R Z4136 u112 112),(R Z429 u137 137),(R Z429 u137 137)⟩,(R Z1229 u96 96),(R u101 Z2311 101),Z3327⟩,⟨(R Z697 u142 142),(R u21 Z1461 21),(R (R Z2567 u58 58) u178 178),Z3641⟩,⟨Z930,(R u37 (R u1 Z1666 1) 37),Z2796,Z3911⟩⟩,⟨⟨⟨(R u100 Z174 100),(R Z4054 u106 106),(R u100 Z174 100),(R u100 Z174 100)⟩,(R u85 Z1103 85),(R u101 Z1986 101),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨⟨(R Z482 u12 12),(R Z4157 u124 124),(R Z482 u12 12),(R Z482 u12 12)⟩,Z1294,Z2344,Z3428⟩,⟨(R u79 Z767 79),Z1507,(R (R Z2618 u59 59) u179 179),Z3742⟩,⟨Z968,(R Z1763 u106 106),Z2850,Z3954⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3999 u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z1014 u28 28) u148 148),(R u37 Z1876 37),(R u57 Z2928 57)⟩,⟨⟨Z293,Z4092,Z293,Z293⟩,(R Z1154 u151 151),Z2064,Z3226⟩,⟨(R u108 (R u76 Z595 76) 108),Z1353,Z2399,Z3500⟩,⟨(R u21 (R u1 Z847 1) 21),(R Z1550 u96 96),Z2677,Z3811⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4017,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1040,(R u37 Z1908 37),(R u121 Z2945 121)⟩,⟨⟨Z400,(R Z4123 u106 106),Z400,Z400⟩,(R u32 Z1193 32),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3263⟩,⟨Z654,Z1392,Z2537,Z3602⟩,⟨Z904,(R u79 Z1599 79),(R u101 (R u85 Z2746 85) 101),Z3872⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4037,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1068 85),Z1958,(R u121 Z3132 121)⟩,⟨⟨(R u65 Z450 65),Z4141,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u57 Z1245 57),(R u101 Z2322 101),Z3353⟩,⟨Z707,(R u85 Z1481 85),Z2590,Z3647⟩,⟨Z941,(R u101 (R u65 Z1692 65) 101),Z2823,Z3917⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4058,(R u76 Z178 76),(R u76 Z178 76)⟩,(R u85 Z1107 85),(R u101 Z1997 101),Z3187⟩,⟨⟨(R u76 Z496 76),Z4161,(R u76 Z496 76),(R u76 Z496 76)⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2348,Z3445⟩,⟨(R u79 Z774 79),(R u32 Z1513 32),Z2641,Z3749⟩,⟨Z972,Z1785,(R u120 Z2893 120),Z3959⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4003,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1020,(R u37 (R Z1888 u5 5) 37),(R u121 Z2932 121)⟩,⟨⟨(R u79 Z331 79),Z4099,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u85 Z1159 85),(R u57 Z2076 57),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u108 (R u76 Z607 76) 108),(R (R (R Z1364 u28 28) u59 59) u155 155),(R u79 Z2428 79),Z3506⟩,⟨(R u85 (R u65 Z873 65) 85),(R u32 Z1558 32),(R u120 (R u100 Z2685 100) 120),Z3818⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4023 u106 106),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1046 21),(R u37 Z1913 37),(R (R Z2998 u106 106) u124 124)⟩,⟨⟨Z404,(R Z4127 u107 107),Z404,Z404⟩,(R Z1205 u56 56),(R u37 Z2278 37),Z3318⟩,⟨Z672,(R u76 Z1428 76),Z2551,Z3610⟩,⟨Z921,(R u32 Z1614 32),(R Z2776 u56 56),Z3900⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4042,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1076,(R u37 Z1969 37),(R u121 Z3144 121)⟩,⟨⟨Z466,Z4146,Z466,Z466⟩,Z1256,Z2332,Z3412⟩,⟨Z718,(R u85 Z1488 85),Z2594,Z3663⟩,⟨Z945,Z1712,(R Z2830 u56 56),Z3944⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4063,(R u100 Z183 100),(R u100 Z183 100)⟩,(R u85 Z1111 85),Z2009,Z3198⟩,⟨Z512,Z1322,Z2375,Z3470⟩,⟨(R u32 Z791 32),Z1518,Z2645,Z3755⟩,⟨Z982,(R u100 Z1801 100),(R u120 Z2905 120),Z3983⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
