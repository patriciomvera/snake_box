import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2448896 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 117111478853765) (lf 1135039063399170220) (lf 141838207991812)) (node (lf 10537312403) (lf 62128917192721) (lf 17114833147) (lf 10537312403)) (node (lf 96218610196615) (lf 14698569883) (lf 3293515) (lf 96218610196615)) (node (lf 8855234388183685070992) (lf 13134568226422339960868) (lf 123155906297886) (lf 8855234388183685070992))) (node (node (lf 11208302727) (lf 127008023044231) (lf 13577312605488242360368) (lf 11208302727)) (node (lf 14429642899) (lf 8855446076609772716176) (lf 9445872510601273245884) (lf 14429642899)) (node (lf 128104984289445) (lf 139103322218701) (lf 3424613) (lf 128104984289445)) (node (lf 1098981675319574692) (lf 1044962122311188646) (lf 1753174) (lf 1098981675319574692))) (node (node (lf 11342520453) (lf 181425459019852) (lf 2007219) (lf 11342520453)) (node (lf 837756402579759250) (lf 9003002018649834291348) (lf 141304358904033) (lf 837756402579759250)) (node (lf 15906218149) (lf 53332690001951) (lf 3416479) (lf 15906218149)) (node (lf 16980091067) (lf 128108608659657) (lf 126458065109076) (lf 16980091067))) (node (node (lf 96217938927759) (lf 6376005711) (lf 16443547829) (lf 96217938927759)) (node (lf 18144022470673) (lf 136904298930391) (lf 3547567) (lf 18144022470673)) (node (lf 1450033) (lf 1843297) (lf 86871887822876) (lf 1450033)) (node (lf 1144019321196232862) (lf 9150666052579048063176) (lf 138553766936676) (lf 1144019321196232862)))) (node (node (node (lf 9798992004) (lf 1026932878649892996) (lf 62129856897071) (lf 9798992004)) (node (lf 10537312389) (lf 132506252353743) (lf 1144052860663316666) (lf 10537312389)) (node (lf 126455515512999) (lf 68725987057749) (lf 3490133) (lf 126455515512999)) (node (lf 1482805) (lf 8707908163813707907236) (lf 139648580960286) (lf 1482805))) (node (node (lf 11208417415) (lf 1646665) (lf 132507192074417) (lf 11208417415)) (node (lf 963857191810515078) (lf 14698602707) (lf 141304358756543) (lf 963857191810515078)) (node (lf 1044931881915957384) (lf 121510330736797) (lf 3342703) (lf 1044931881915957384)) (node (lf 66524279119913) (lf 66527500754985) (lf 1966192) (lf 66524279119913))) (node (node (lf 13490266249) (lf 14631420108) (lf 1859795) (lf 13490266249)) (node (lf 981886983952621714) (lf 122610110881991) (lf 17249050873) (lf 981886983952621714)) (node (lf 7449468967) (lf 140202833862875) (lf 3383707) (lf 7449468967)) (node (lf 12684992669) (lf 132506789404841) (lf 139652204838996) (lf 12684992669))) (node (node (lf 936845489248256140) (lf 16040730831) (lf 991319) (lf 936845489248256140)) (node (lf 1297054836638056464) (lf 16711885015) (lf 3309867) (lf 1297054836638056464)) (node (lf 11879702697) (lf 12986944728738600452128) (lf 116558702215196) (lf 11879702697)) (node (lf 12752224432) (lf 68727060930661) (lf 136355548954736) (lf 12752224432)))) (node (node (node (lf 11074117765) (lf 118211393167559) (lf 140203907735727) (lf 11074117765)) (node (lf 14295408773) (lf 114912724066449) (lf 208915598639164) (lf 14295408773)) (node (lf 31339370061833) (lf 68725718556701) (lf 3375457) (lf 31339370061833)) (node (lf 1387141674337476644) (lf 1892455) (lf 136350717116456) (lf 1387141674337476644))) (node (node (lf 1122313) (lf 12101532530700077006856) (lf 9445818464107210014928) (lf 1122313)) (node (lf 118757323341960) (lf 186923151433748) (lf 1153061709118423230) (lf 118757323341960)) (node (lf 1532077) (lf 8265136760400524181660) (lf 3482023) (lf 1532077)) (node (lf 12819325083) (lf 66527500738601) (lf 116561655005256) (lf 12819325083))) (node (node (lf 95117487743109) (lf 14832738501) (lf 16980582645) (lf 95117487743109)) (node (lf 121508719730837) (lf 999917878962176150) (lf 17249018097) (lf 121508719730837)) (node (lf 16040468655) (lf 140202833862863) (lf 109960827043856) (lf 16040468655)) (node (lf 139100905971869) (lf 136905372803301) (lf 136353804124246) (lf 139100905971869))) (node (node (lf 12013707411) (lf 13893165199) (lf 2039929) (lf 12013707411)) (node (lf 125905692598437) (lf 14564368585) (lf 3473717) (lf 125905692598437)) (node (lf 132503030849681) (lf 1153045214564909264) (lf 126454307012636) (lf 132503030849681)) (node (lf 17181425840) (lf 132507057823949) (lf 139654620758136) (lf 17181425840)))) (node (node (node (lf 13221798021) (lf 118210990497927) (lf 1080995317645164718) (lf 13221798021)) (node (lf 117110136283269) (lf 132506252353681) (lf 9445872513900345131196) (lf 117110136283269)) (node (lf 97318121824421) (lf 139103053766869) (lf 3490145) (lf 97318121824421)) (node (lf 103915996995749) (lf 127008828350631) (lf 117659824472116) (lf 103915996995749))) (node (node (lf 11342520455) (lf 8560226109437932765320) (lf 9445818464106941382832) (lf 11342520455)) (node (lf 14496727176) (lf 8117540287063797563540) (lf 141304359002353) (lf 14496727176)) (node (lf 12685025453) (lf 9298167940976408625308) (lf 3473785) (lf 12685025453)) (node (lf 68723570860085) (lf 62129453998121) (lf 136352864600136) (lf 68723570860085))) (node (node (lf 112710479093893) (lf 14832738445) (lf 16980549861) (lf 112710479093893)) (node (lf 105014031999119) (lf 119311441764553) (lf 3252619) (lf 105014031999119)) (node (lf 12819226767) (lf 140202699579551) (lf 131951059927056) (lf 12819226767)) (node (lf 12819226783) (lf 128108474212521) (lf 139653010145376) (lf 12819226783))) (node (node (lf 1220629) (lf 53331750412361) (lf 140754200461544) (lf 1220629)) (node (lf 125906229502117) (lf 16711885001) (lf 3408201) (lf 125906229502117)) (node (lf 16174686381) (lf 1876069) (lf 139648446742556) (lf 16174686381)) (node (lf 117111747322053) (lf 139104127590605) (lf 117111747322053) (lf 117111747322053))))) (node (node (node (node (lf 1106053) (lf 125908377247941) (lf 1135037413527748780) (lf 1106053)) (node (lf 12147925139) (lf 123709085573321) (lf 16980598971) (lf 12147925139)) (node (lf 127005338443943) (lf 16846119067) (lf 3391829) (lf 127005338443943)) (node (lf 12550840499) (lf 130307766132901) (lf 131951999451166) (lf 12550840499))) (node (node (lf 13355786375) (lf 963883583378350214) (lf 13577312604388730732592) (lf 13355786375)) (node (lf 10671546503) (lf 14430150867) (lf 2089087) (lf 10671546503)) (node (lf 128104447385737) (lf 123709890863261) (lf 3457381) (lf 128104447385737)) (node (lf 1098981675319574676) (lf 1071983720075411622) (lf 1835104) (lf 1098981675319574676))) (node (node (lf 13490004101) (lf 1695949) (lf 2056419) (lf 13490004101)) (node (lf 981871590655615122) (lf 1761367) (lf 17249067249) (lf 981871590655615122)) (node (lf 12684992653) (lf 53332689936415) (lf 3441021) (lf 12684992653)) (node (lf 12685058221) (lf 128108608659625) (lf 131955623329876) (lf 12685058221))) (node (node (lf 927837191354310790) (lf 7449862223) (lf 16443416757) (lf 927837191354310790)) (node (lf 53328528793629) (lf 15101272279) (lf 3522845) (lf 53328528793629)) (node (lf 62125695688745) (lf 1585320401457348688) (lf 92369446043676) (lf 62125695688745)) (node (lf 17248542909) (lf 8855486620552901755048) (lf 139653278580836) (lf 17248542909)))) (node (node (node (lf 10000343173) (lf 1026937276696404100) (lf 13503584176538181550126) (lf 10000343173)) (node (lf 12147990677) (lf 123709085573265) (lf 2072701) (lf 12147990677)) (node (lf 126455515504774) (lf 53332555767837) (lf 3539285) (lf 126455515504774)) (node (lf 33538930286629) (lf 9003056068993060733092) (lf 1376296) (lf 33538930286629))) (node (node (lf 13355901063) (lf 12101532530700077023300) (lf 132507057856721) (lf 13355901063)) (node (lf 10134659209) (lf 14430134419) (lf 140203773386943) (lf 10134659209)) (node (lf 1044931881915941000) (lf 139103053717661) (lf 3408241) (lf 1044931881915941000)) (node (lf 12819341499) (lf 62129454227529) (lf 2031736) (lf 12819341499))) (node (node (lf 7379454313395251101828) (lf 14027432133) (lf 1859763) (lf 7379454313395251101828)) (node (lf 1286173) (lf 122610110881943) (lf 17249050865) (lf 1286173)) (node (lf 11879702695) (lf 123710025162959) (lf 85771570872336) (lf 11879702695)) (node (lf 16980091053) (lf 136904835915977) (lf 125358687682646) (lf 16980091053))) (node (node (lf 936845489248256136) (lf 14027448463) (lf 1040487) (lf 936845489248256136)) (node (lf 1351717) (lf 123709622493385) (lf 3326251) (lf 1351717)) (node (lf 132503030849705) (lf 1585320401457250336) (lf 117658213859356) (lf 132503030849705)) (node (lf 140750240579760) (lf 68727060930637) (lf 138554572243056) (lf 140750240579760)))) (node (node (node (lf 13221601413) (lf 127007486189767) (lf 140203773452495) (lf 13221601413)) (node (lf 14295670933) (lf 132506252353741) (lf 1711436585126035516) (lf 14295670933)) (node (lf 57728186064937) (lf 123709890978005) (lf 3408225) (lf 57728186064937)) (node (lf 1387141674337476628) (lf 131407277777123) (lf 139649252048936) (lf 1387141674337476628))) (node (node (lf 40134925950983) (lf 128107132035271) (lf 9445818464107210014896) (lf 40134925950983)) (node (lf 14496743572) (lf 186922681532436) (lf 1153061708313116862) (lf 14496743572)) (node (lf 1532079) (lf 9298167940976811344028) (lf 3408249) (lf 1532079)) (node (lf 16845889723) (lf 57731139051561) (lf 117661166649416) (lf 16845889723))) (node (node (lf 112709673787525) (lf 15906480325) (lf 16712114405) (lf 112709673787525)) (node (lf 990878240020267148) (lf 972895731106496662) (lf 17249018081) (lf 990878240020267148)) (node (lf 12819226791) (lf 140202699612375) (lf 116557896908816) (lf 12819226791)) (node (lf 9298010295745849426076) (lf 132506789388489) (lf 138552827412566) (lf 9298010295745849426076))) (node (node (lf 10403111059) (lf 16040845519) (lf 206716307046456) (lf 10403111059)) (node (lf 99517145063557) (lf 16711885013) (lf 3506485) (lf 99517145063557)) (node (lf 11879686313) (lf 1153045214430691536) (lf 131951865233436) (lf 11879686313)) (node (lf 17181409456) (lf 139104396091597) (lf 139654889193596) (lf 17181409456)))) (node (node (node (lf 7231862348606289805445) (lf 127007083520135) (lf 1144046262788145326) (lf 7231862348606289805445)) (node (lf 7822230220957683957892) (lf 8855378520966094717072) (lf 9445872513900345000124) (lf 7822230220957683957892)) (node (lf 92919941079177) (lf 121510733455517) (lf 3514795) (lf 92919941079177)) (node (lf 103915996881045) (lf 131407143297191) (lf 139650057355316) (lf 103915996881045))) (node (node (lf 13490004103) (lf 8560262138234951729288) (lf 2056437) (lf 13490004103)) (node (lf 32437673631771) (lf 9003002018649834406036) (lf 17249067261) (lf 32437673631771)) (node (lf 15906250925) (lf 1826911) (lf 3506553) (lf 15906250925)) (node (lf 68723570810909) (lf 66527500509225) (lf 139651399532616) (lf 68723570810909))) (node (node (lf 774704907479523460) (lf 15906480269) (lf 16980549845) (lf 774704907479523460)) (node (lf 855771350710796430) (lf 136903762043093) (lf 3350935) (lf 855771350710796430)) (node (lf 16040583343) (lf 140202699514015) (lf 136349106503696) (lf 16040583343)) (node (lf 17114325167) (lf 136905372803273) (lf 126459138850916) (lf 17114325167))) (node (node (lf 46732801122323) (lf 62128917192777) (lf 140754200461528) (lf 46732801122323)) (node (lf 125906229436549) (lf 14967087323) (lf 3424585) (lf 125906229436549)) (node (lf 16174686377) (lf 1603340847951945796) (lf 1294366) (lf 16174686377)) (node (lf 125907840344261) (lf 139104127590573) (lf 125907840344261) (lf 125907840344261))))) (node (node (node (node (lf 1204357) (lf 117111747289221) (lf 1957999) (lf 1204357)) (node (lf 14295408787) (lf 132505178595529) (lf 17114816731) (lf 14295408787)) (node (lf 127004935774343) (lf 9224371956933029675162) (lf 3424597) (lf 127004935774343)) (node (lf 12148170899) (lf 9003074085041039229124) (lf 136350046027806) (lf 12148170899))) (node (node (lf 10134610055) (lf 1035941177416278150) (lf 132507192107241) (lf 10134610055)) (node (lf 14429708439) (lf 14698586323) (lf 141304358887647) (lf 14429708439)) (node (lf 792726454291169416) (lf 139103322218653) (lf 3506533) (lf 792726454291169416)) (node (lf 1098977826827436180) (lf 1908841) (lf 1867876) (lf 1098977826827436180))) (node (node (lf 11342585993) (lf 1794253) (lf 2056403) (lf 11342585993)) (node (lf 981886983952629915) (lf 1540282755446259734) (lf 17249067233) (lf 981886983952629915)) (node (lf 15906349229) (lf 69825498701855) (lf 3506557) (lf 15906349229)) (node (lf 12685058205) (lf 136905372803303) (lf 136353669906516) (lf 12685058205))) (node (node (lf 792713258540826760) (lf 14027448519) (lf 1040505) (lf 792713258540826760)) (node (lf 53328528793617) (lf 136903762043081) (lf 3293473) (lf 53328528793617)) (node (lf 62125695672361) (lf 12986944728738600452128) (lf 1277980) (lf 62125695672361)) (node (lf 17248542897) (lf 9150634525732254580904) (lf 136354877866086) (lf 17248542897)))) (node (node (node (lf 11074084997) (lf 1630279) (lf 140203907735783) (lf 11074084997)) (node (lf 14295474325) (lf 123709085556937) (lf 208915598770268) (lf 14295474325)) (node (lf 1384489) (lf 68725987057693) (lf 3359063) (lf 1384489)) (node (lf 33538930286613) (lf 9003074083391570215076) (lf 117659019165736) (lf 33538930286613))) (node (node (lf 13356032135) (lf 12101424440460528091144) (lf 132507057856689) (lf 13356032135)) (node (lf 14563860617) (lf 1744981) (lf 1153061709118554334) (lf 14563860617)) (node (lf 163831125229612) (lf 139103053652125) (lf 3441009) (lf 163831125229612)) (node (lf 12685107355) (lf 62129454227497) (lf 2064508) (lf 12685107355))) (node (node (lf 24740957921293) (lf 14832771277) (lf 1728691) (lf 24740957921293)) (node (lf 85837127663781805736280084) (lf 122609976533143) (lf 17249050849) (lf 85837127663781805736280084)) (node (lf 12819243183) (lf 140202833862871) (lf 86871082516496) (lf 12819243183)) (node (lf 16980091037) (lf 136904835915945) (lf 126458199326806) (lf 16980091037))) (node (node (lf 936845489248239752) (lf 14966972615) (lf 1040471) (lf 936845489248239752)) (node (lf 55528894308389) (lf 136904298930389) (lf 3391797) (lf 55528894308389)) (node (lf 11879702673) (lf 1585320401323032608) (lf 123155772080156) (lf 11879702673)) (node (lf 17181425852) (lf 68727060930605) (lf 139654083887216) (lf 17181425852)))) (node (node (node (lf 11074183301) (lf 113812943986823) (lf 140203773452463) (lf 11074183301)) (node (lf 99516339626117) (lf 132506252353737) (lf 1711436585126035516) (lf 99516339626117)) (node (lf 89464347826477860678582308) (lf 139103322218715) (lf 3440993) (lf 89464347826477860678582308)) (node (lf 1387139475112755220) (lf 128108608413863) (lf 1474612) (lf 1387139475112755220))) (node (node (lf 40134926016521) (lf 128106595147913) (lf 8892402629997261095088) (lf 40134926016521)) (node (lf 118757323341960) (lf 1531274456545656852) (lf 1148555359906676926) (lf 118757323341960)) (node (lf 12483674284) (lf 9298167940976811278492) (lf 3424633) (lf 12483674284)) (node (lf 9224227824150620029082) (lf 66528037642313) (lf 126457259802696) (lf 9224227824150620029082))) (node (node (lf 95118293082253) (lf 13758931085) (lf 16712114389) (lf 95118293082253)) (node (lf 990895282651873428) (lf 999917878962077846) (lf 9482770506747171700960) (lf 990895282651873428)) (node (lf 11745419407) (lf 140202699612319) (lf 123154966773776) (lf 11745419407)) (node (lf 12819325087) (lf 136904835899593) (lf 139652339056726) (lf 12819325087))) (node (node (lf 14161240211) (lf 16040714383) (lf 141303956283609) (lf 14161240211)) (node (lf 125906229469349) (lf 136904298930377) (lf 3522869) (lf 125906229469349)) (node (lf 97318390276241) (lf 15504023779) (lf 136349911810076) (lf 97318390276241)) (node (lf 1613893) (lf 139104396091565) (lf 1613893) (lf 1613893)))) (node (node (node (lf 9597689991) (lf 127008023109831) (lf 1974385) (lf 9597689991)) (node (lf 1237015) (lf 8855446076609906966672) (lf 9445872513899808129212) (lf 1237015)) (node (lf 97318121824393) (lf 139103053766813) (lf 3539297) (lf 97318121824393)) (node (lf 134702859460757) (lf 1071984270166999238) (lf 1638472) (lf 134702859460757))) (node (node (lf 9731907717) (lf 8560262142083443769480) (lf 2007267) (lf 9731907717)) (node (lf 50029859676187) (lf 9002984002601856041108) (lf 141304358969585) (lf 50029859676187)) (node (lf 12684992677) (lf 53332690034719) (lf 3539321) (lf 12684992677)) (node (lf 12685107381) (lf 132506789404901) (lf 117661971955796) (lf 12685107381))) (node (node (lf 918828891648401540) (lf 8707854109071898083468) (lf 16980549813) (lf 918828891648401540)) (node (lf 999903581552459918) (lf 14564384981) (lf 3416479) (lf 999903581552459918)) (node (lf 16040452239) (lf 9371954918371161194702) (lf 138548129792016) (lf 16040452239)) (node (lf 17114325151) (lf 136905372803241) (lf 131956697071716) (lf 17114325151))) (node (node (lf 46732801187861) (lf 53331750363153) (lf 136905574121688) (lf 46732801187861)) (node (lf 810742502202318980) (lf 16846135515) (lf 3490121) (lf 810742502202318980)) (node (lf 132503030800529) (lf 1603340847951945764) (lf 116558836432926) (lf 132503030800529)) (node (lf 112713432342661) (lf 1135039063399366828) (lf 112713432342661) (lf 112713432342661))))) (node (node (node (node (lf 1204359) (lf 125908377182341) (lf 69826572574823) (lf 1204359)) (node (lf 117110136283283) (lf 114912858284177) (lf 17114816699) (lf 117110136283283)) (node (lf 95668787273862) (lf 1810525) (lf 3473749) (lf 95668787273862)) (node (lf 102266662445202) (lf 9003074085041039229092) (lf 138549069316126) (lf 102266662445202))) (node (node (lf 11208351879) (lf 1035945575865442438) (lf 132507192107185) (lf 11208351879)) (node (lf 14429642887) (lf 14295916691) (lf 141304358887615) (lf 14429642887)) (node (lf 1044928033423917192) (lf 139103053717709) (lf 3539301) (lf 1044928033423917192)) (node (lf 1098981675319459988) (lf 62129454243941) (lf 1884262) (lf 1098981675319459988))) (node (node (lf 13490069641) (lf 1794255) (lf 2056371) (lf 13490069641)) (node (lf 981886983818403986) (lf 119311441748167) (lf 141304224751841) (lf 981886983818403986)) (node (lf 15906218125) (lf 123710025195735) (lf 3539325) (lf 15906218125)) (node (lf 16980091061) (lf 132506789404873) (lf 138552693194836) (lf 16980091061))) (node (node (lf 936828446616682632) (lf 14966989007) (lf 991335) (lf 936828446616682632)) (node (lf 53328528777233) (lf 14564384969) (lf 3522857) (lf 53328528777233)) (node (lf 62125695639569) (lf 1585320401457348640) (lf 109961632350236) (lf 62125695639569)) (node (lf 17248526513) (lf 1941613) (lf 138553901154406) (lf 17248526513)))) (node (node (node (lf 13221568645) (lf 56630687899719) (lf 140203907735759) (lf 13221568645)) (node (lf 12147925125) (lf 132505178579145) (lf 208915598770236) (lf 12147925125)) (node (lf 31339370061861) (lf 68725718556749) (lf 3318163) (lf 31339370061861)) (node (lf 33538661720085) (lf 9003074085041038983332) (lf 126455112319016) (lf 33538661720085))) (node (node (lf 7305658333200028598407) (lf 12101532530700077023240) (lf 141303419314385) (lf 7305658333200028598407)) (node (lf 10067542152) (lf 186923151433796) (lf 1153061709118554302) (lf 10067542152)) (node (lf 1433773) (lf 9298167940976811344076) (lf 3457393) (lf 1433773)) (node (lf 16845873339) (lf 66527500738633) (lf 2080894) (lf 16845873339))) (node (node (lf 42333143965709) (lf 15906513101) (lf 1126034062429536434) (lf 42333143965709)) (node (lf 85837127663781805736230924) (lf 999917878962176198) (lf 141303956250849) (lf 85837127663781805736230924)) (node (lf 11879702671) (lf 123710025162911) (lf 1179664) (lf 11879702671)) (node (lf 139100905971885) (lf 128108608430249) (lf 131955757547606) (lf 139100905971885))) (node (node (lf 10134659219) (lf 16040714439) (lf 843863) (lf 10134659219)) (node (lf 99517413531813) (lf 136903762026697) (lf 3424565) (lf 99517413531813)) (node (lf 16174686383) (lf 1153045214564942040) (lf 125354795368476) (lf 16174686383)) (node (lf 140750240579760) (lf 139104396091621) (lf 138555109113976) (lf 140750240579760)))) (node (node (node (lf 13221666949) (lf 127008023060679) (lf 140203773255855) (lf 13221666949)) (node (lf 117108525670533) (lf 123709085524113) (lf 9445872513900345131228) (lf 117108525670533)) (node (lf 89464347826477860678565896) (lf 123709890977949) (lf 3473761) (lf 89464347826477860678565896)) (node (lf 1387141674136010772) (lf 131407143526599) (lf 116560312827956) (lf 1387141674136010772))) (node (node (lf 9731907719) (lf 7969930299079227113608) (lf 9445818464107209818288) (lf 9731907719)) (node (lf 14496743560) (lf 9003002018649834406084) (lf 141304359002361) (lf 14496743560)) (node (lf 11879686309) (lf 9298154428528259072156) (lf 3449251) (lf 11879686309)) (node (lf 1548349) (lf 66528037642281) (lf 131954818023496) (lf 1548349))) (node (node (lf 112710479126669) (lf 15906611405) (lf 16712114357) (lf 112710479126669)) (node (lf 990895282651824268) (lf 999917328870719638) (lf 3227907) (lf 990895282651824268)) (node (lf 16040452263) (lf 140202699579599) (lf 125353990062096) (lf 16040452263)) (node (lf 17114325179) (lf 136904835899561) (lf 136354475212896) (lf 17114325179))) (node (node (lf 7748434236364146507923) (lf 1712209) (lf 1153058410180968664) (lf 7748434236364146507923)) (node (lf 99517413499013) (lf 16711950553) (lf 3547567) (lf 99517413499013)) (node (lf 11879686289) (lf 15436906723) (lf 138548935098396) (lf 11879686289)) (node (lf 55531042054213) (lf 132507057627309) (lf 55531042054213) (lf 55531042054213)))) (node (node (node (lf 10134560903) (lf 118211393151111) (lf 13577312605488510992464) (lf 10134560903)) (node (lf 10671546515) (lf 8855446076609906933904) (lf 9335178535360133824700) (lf 10671546515)) (node (lf 97318121808009) (lf 123709890928845) (lf 3391845) (lf 97318121808009)) (node (lf 846776247694688404) (lf 1071984270166999206) (lf 1736788) (lf 846776247694688404))) (node (node (lf 110510650499205) (lf 8560262142083443753096) (lf 2007251) (lf 110510650499205)) (node (lf 120407194820755) (lf 9003002017000365523092) (lf 17249067257) (lf 120407194820755)) (node (lf 11611185293) (lf 69825498701911) (lf 3391869) (lf 11611185293)) (node (lf 12685107357) (lf 136904835916005) (lf 125358553464916) (lf 12685107357))) (node (node (lf 918828892453707908) (lf 1695823) (lf 16443547861) (lf 918828892453707908)) (node (lf 999903581552427150) (lf 123709622509769) (lf 3449251) (lf 999903581552427150)) (node (lf 8781505959783715618958) (lf 9371954918371161129118) (lf 139647641436176) (lf 8781505959783715618958)) (node (lf 140200551768223) (lf 136904835670185) (lf 136354743648356) (lf 140200551768223))) (node (node (lf 46732801122309) (lf 62127843385361) (lf 140754200363224) (lf 46732801122309)) (node (lf 1026915284316102788) (lf 14832853147) (lf 3244363) (lf 1026915284316102788)) (node (lf 16174686353) (lf 1603338648727093284) (lf 117658348077086) (lf 16174686353)) (node (lf 125908377215173) (lf 1080994217999302828) (lf 125908377215173) (lf 125908377215173))))))
set_option maxRecDepth 65536 in
private def p2448896 : Prog := (q (q (q (q (q (q (q (q (q (w 0xdc2fac03d0011 0x67c22081a68bef 0x25604a80f3033f 0x110626f85430919) (w 0x7dc1d583810a42 0x76c09a45f987d2 0x10c00441d783ae 0x150428f45fb8076)) (q (w 0x128421d849c8bfb 0x12860e281a2893b 0x14fa2ffc357059d 0x180e28986018a82) (w 0x10f41c74605891a 0x111425643898712 0x35c0d680c8871f 0xd2412440c981a6))) (q (q (w 0x10fc15c40d386a2 0x120424b42b98582 0x23c00442c188b6 0x28c00443518106) (w 0x18042954607813e 0x4d220fc41f091a 0x16c20eac1d503b2 0x1712304c2f305f2)) (q (w 0x182630485b905e2 0x182e24084bb0935 0x183625f84c90be5 0x183e0e3845d0c15) (w 0x11da288c5490a21 0x13141b7454988aa 0x17bc25d85f08c23 0xf7c23f460d8c1a)))) (q (q (q (w 0x162c2d5859d07bf 0x18562a085028c27 0xf641c246178a26 0x1436288850c8c33) (w 0xda4288c51b0a31 0x186e10b82d28a33 0x141230ec45108f5 0x7e415b461f8a6e)) (q (w 0x188e24084988c43 0x4d2312c0ef0269 0x7e415c462782e6 0x18ae0bd81f28c53) (w 0x167a316c25b093d 0x1402317c5950126 0x4b412084e90a1e 0x72c20881348a03))) (q (q (w 0x136c27546318382 0xa8c15d44db825a 0x74422e849a89d7 0xc6c19482488c67) (w 0x8ec125823c8637 0x18de09b81348c6b 0x1272276c54109d9 0x13ca31cc32d07e6)) (q (w 0x18ee0ca85090a36 0x18f617382f90ba1 0x18f42dc82e90b65 0x148c29885068c7b) (w 0xad430b836c8c7f 0x142628d85088c83 0x14d2321c4b708f1 0x13a409645358a6e))))) (q (q (q (q (w 0x13a61838372825b 0x922192c3250c65 0x56c20c463384a2 0x1214322c4ad0962) (w 0xa3412480d30c8f 0x3bc09546498506 0x284004464b82e6 0x2e2327c0a70c9b)) (q (w 0x7340f946518116 0x87410985b28ca7 0x195e29b85428cab 0x22314c3290c51) (w 0x196e0488659810a 0x11f232ec047016d 0x52c0f4465f88aa 0x204004466182a6))) (q (q (w 0x12fc2e440818112 0x199604480b88cc7 0x13ea333c1ff0715 0x120425646698a6e) (w 0xe2c0a084008cd7 0x18141b1466d870a 0x137429f84908cdf 0x19ce30184908ce3)) (q (w 0x18940d2467586da 0x140c2a084f88c4b 0xe1233cc22b0cef 0x61403b467b87f2) (w 0x137428182ae8cfb 0xc2c03e82b089bb 0x180e301836c8cff 0xdfe07683b306fd)))) (q (q (q (w 0x16a230bc61706cd 0xd9a340c5a507d2 0x4ec21846738ce6 0xb2425646838872) (w 0x1a1623c847f0876 0x12bc164843b08ed 0x1a0c20146878966 0x121c09a44318862)) (q (w 0x13f628d84fc8d07 0x4d40ea81bf03d9 0x85c2ce451b82e6 0x1a2e0fb82ae8d13) (w 0x150a346c45708f1 0x123415a861f8c3e 0xe1c1c583e703ea 0x137c2a18490870f))) (q (q (w 0x135c00044df89de 0x114c1c3400189b2 0xad433b822c870f 0x3b41c385ca845b) (w 0x6dc24840eb81d6 0x135e26d8528870f 0x13662d281f70b39 0x2226dc4e109cd)) (q (w 0xee411744e7830a 0x138427a422f84f6 0x1414340844089c3 0x64a220c2b109a2) (w 0x19e415a44df89be 0x178c1d5827b03ee 0xac2277c5bb0bda 0x141624684f58c3e)))))) (q (q (q (q (q (w 0x4d2120c4ff0481 0x6bc31244ff837a 0x14c429741af888e 0x8aa297c5170a53) (w 0x68a115c1f70756 0xa042a843ab827a 0x1204257455184f6 0x173c23685ec8c4b)) (q (w 0x1a3e18585648cf3 0x11f2348c27b0b9d 0x3c00442ef85de 0x6600c80088d27) (w 0x195610e86910ca9 0xb16162850d06d5 0x11e20c9c4f30325 0xbcc32f44f38992))) (q (q (w 0x197e022806a8a1b 0x1a462d6839509e5 0x1a4434ac4510b59 0x6ec03e84de8d23) (w 0x168413d868889bf 0x1504289846d06c6 0x1a042d4848d0a7e 0x1a5e184834509a2)) (q (w 0x2cc052846d0b41 0x11d4229844100f2 0x15ec22a859f0612 0x1a442cf85af0d2e) (w 0x19ca220c45508a6 0x168223ac1bb01c6 0x1a6623e869785d2 0x1a6234dc2f90445)))) (q (q (q (w 0x1106220839508da 0x11f234cc50d0b3d 0x11042d7469d85f2 0x115c23e4441897e) (w 0x1a86236859a8d3f 0x13fa351c46d0b5d 0x17e42e544ff8386 0x197a352c63d0b9e)) (q (w 0x3742be417d82fa 0x15a419f830d08ea 0x11d62cb85bd0b92 0x18f432a822b0b95) (w 0x150427c867908da 0xc2410684910a7e 0x15e403e84ee8a7f 0x13be184853f0b36))) (q (q (w 0x6fc0d581ad08ea 0x6dc138826d041a 0x13be10684ee88eb 0xcfc18680e70ce5) (w 0x16f42e485690aa6 0x4e4095804509de 0x11d409a81c9027a 0x146c0f04139836e)) (q (w 0x3540f981ed0362 0xc3433740818102 0x15a419f827b07d2 0x16c42df85c90b86) (w 0x1a842cc413d8b7a 0x11b42b541e18376 0x4f427781e10af2 0x12b421881390102))))) (q (q (q (q (w 0x91c1368265065e 0xba417c82230486 0x11e423f843b08a6 0x11c4083868d0a1a) (w 0xd841cd8395005a 0x20622086910916 0x1a942c6818f01d5 0x11c429f846d0b32)) (q (w 0x17e2075c30905d2 0x178c2f6859301da 0xc24075859b0b76 0xbcc2a440eb85f2) (w 0x1a6c23b41398b3e 0x12bc259843b04da 0x115c075413d8d0e 0x99421c847908a6))) (q (q (w 0x11fc17482f90446 0xb40a9813d0272 0x1104040814b0206 0x1a441ca83990736) (w 0x3ae17b847e8103 0x9b411141398bb2 0x1a1421d82f9095a 0xb409c847908fe)) (q (w 0x4e6040839b072a 0x4e404084d30bb1 0x4f615182bc8103 0x2020a5c31109bd) (w 0xbba040c139097e 0x93c219413988aa 0x55403141e18872 0x12641c181a08447)))) (q (q (q (w 0x7b41fd81d685df 0x7cc0bb81d6865f 0xb8423d438383da 0x111c09b81a0872b) (w 0x14021ccc13b0932 0x11ea05dc0bb017a 0x2f6269845505da 0xbb61e284cf08f1)) (q (w 0x8c21cdc4570b29 0x134c1ca44318cee 0x1482220c4570867 0x11d61c0848f0cae) (w 0xb3a26fc34b059d 0x67a277c2a9068e 0x4d2286c1f3026e 0x124228dc1bf0392))) (q (q (w 0x3fc0d044f589ea 0x11f229fc1310306 0x14dc29645498796 0x2e400681a48a5b) (w 0x5bc0f84553811e 0x3ae26980ea8afb 0x163603e81bb032d 0x11ea1bdc63f06f5)) (q (w 0x164e17b84d30736 0x924144834b06e1 0xa4c19183728697 0xd1c18b836e8527) (w 0x1684149834b062f 0x13c42c6846f0aca 0x3b41bf85230a62 0x9dc274429383ee))))))) (q (q (q (q (q (q (w 0xf8c14985a4868f 0x164c2d6810d0452 0x134c23d845308a2 0x3ac2cf829385ee) (w 0xbdc269847b08aa 0x16a41ed859c8697 0x8dc166822686df 0x26c12181fd0006)) (q (w 0xbec03780d1066e 0xdc41b980b70172 0x1992068c297008e 0x6ec249437f8086) (w 0x14dc19185430aca 0xdcc29080d3060e 0x3b4324837d06e2 0xfa423585af0b2a))) (q (q (w 0x115c22986950b4a 0xbdc20e84d308f6 0xd2c1b7841d07c6 0xe9417b847b08a6) (w 0x169c269810d01d6 0x12341a3842281a7 0x150429b852b0a86 0x1a041c0851f0a42)) (q (w 0x3b42cf85a909b2 0xe9434a85950b4a 0x11fc1e583bf078a 0x134c23d845708aa) (w 0xfa423a434785ee 0x2c059434b83ee 0x114c23e436f816e 0x11fa249c3bf08eb)))) (q (q (q (w 0x133e26784e9878a 0x17da278c02b0745 0x147e05b80b30106 0x13ea069c34701a5) (w 0x9fc11884230a5a 0x4ec0f94347806a 0x67a290c3ff09f7 0x16ba005c00b001a)) (q (w 0x14b62d5852388ca 0x11340c286930579 0x14de26285228a63 0x150e0a98029020d) (w 0x16822c6c3ef0931 0x165e171859388d2 0x18da192c4cd0649 0x4dc0d34599829a))) (q (q (w 0x166209bc1c303e6 0x7cc0d181a70306 0x166e23485aa834f 0x16822d8c1c70b59) (w 0x16fe17185bd8b36 0x19a2e4c0930579 0x941f781810516 0xd4407f824900be)) (q (w 0xc540a6813b0156 0x7b40d381a10642 0xc9424d849903e6 0x602145c4cd038e) (w 0xa2c24c83ef0a3e 0x4d40c181b30a7e 0x7cc047814d0732 0x16b40e381ed034e))))) (q (q (q (q (w 0x6ce06985bf021a 0x6ce0d984cd0b59 0x7c0d1800b09cd 0xa2e0e2808b0ca2) (w 0x3fa18ac0d30b55 0xc8629881a50aa6 0xc9626285230629 0xfbe21e844b0349)) (q (w 0x12cc0a8c15103e1 0x1722266c34d03ae 0x100a31bc4630546 0x100e21b837304ae) (w 0x100c14c82950095 0x18f60b781f102b6 0xdc41b982fb066d 0xdca1f8c3f10856))) (q (q (w 0xfc42008257049e 0xfbc1c6838b0a62 0x1184006800f0aa6 0xf4c14a843887e3) (w 0x10dc12d805e8857 0x10ac025829900d2 0x5bc0f8815902b6 0x33c02680ba8097)) (q (w 0x10da026c0e1019a 0x17e0b781f102b6 0xe8205dc34d05a9 0x8c2066c375077a) (w 0xa6626c8035806a 0x23c215c64f0b25 0x16ba298c0b70172 0x70c27f8465099a)))) (q (q (q (w 0x2cc2c9864f0016 0x11940eb85ae899b 0x13fc0f681f302f2 0xbec19b825700be) (w 0x9fc1b883730b52 0x150427c823104ee 0x13642a782b50a06 0x17ec2fb83110b3a)) (q (w 0x1e404580830aca 0xc424582ad099a 0x4dc00f832080bf 0x167c31784630166) (w 0x4342d283b100be 0x10aa02fc5310312 0x4dc00f828b07e2 0x1184298848b0166))) (q (q (w 0x2ec291405f80be 0xd4405580230b26 0x16fc02fc53100be 0x2ae0698325062a) (w 0x2ac0d9845d0b59 0x2ee22b85aa8157 0x18f209bc3950b55 0x75405480050096)) (q (w 0x70c0e281c709fe 0x7cc0f88137003e 0x156a025c0bb0172 0x17a401e813782ce) (w 0x7c05083950012 0x17c423685d08367 0x12c05d81b308f6 0x2ac05c810d02c2)))))) (q (q (q (q (q (w 0x7cc0e181f103ae 0x16aa025c0ab02c2 0x7cc025819d08f6 0x8b2025c0ab02c2) (w 0x13642ce8311041e 0xf441ed85a10aca 0x56c20182770b3e 0x7140e381f109fe)) (q (w 0xe5404980790386 0x7cc0ce847f07a2 0x16ac17685a702c2 0x12c059819d0222) (w 0x2ee055816103e6 0x11ec2f4851f026d 0x12c059819d0176 0x16b4055816103e6))) (q (q (w 0x2ac0b081f3038e 0x12c26985aa8097 0x12c17b85aa8097 0x7cc02f85b08097) (w 0x12c2cb81610a6e 0xeac0d2404b8156 0x1400180a880bf 0x2ee20284b48157)) (q (w 0x4d2088c683095d 0x74a09bc1cb0382 0xe720cec12f0266 0x3c15e41b386ea) (w 0x8b604881d38172 0x165413fc1a90b55 0x1ac0ac81368517 0xf2c023829701a2)))) (q (q (q (w 0x134c23f81f303e2 0x11bc2d3406b85ee 0x12c14584cf01a3 0xa4c22a859e852f) (w 0x167414b85a1072a 0x11fc26783db0b4e 0x12c14582f709a6 0xa5e0e481d68527)) (q (w 0x1a54229834b0b49 0x167423d81b70516 0x43c17b82ad00d6 0x134c0b081f30226) (w 0xa4c2d481670a9e 0x1ae025828b01a6 0x1ac2cf845508f5 0x12c14584d305ee))) (q (q (w 0x12c420886828097 0xedc2db406b8966 0x5e40f940d38776 0x69c0f6410f8386) (w 0x4fc07f4113838e 0x9c11140118022 0x69e16e8636804f 0x199a111c08b0941)) (q (w 0x118c2e4428b88be 0xbb60e783988527 0xd1a0d7c43b035d 0x13dc271431582ce) (w 0xc9628784e48643 0xc52176c45d05d9 0x3b40ca43158772 0xcde0768380832b))))) (q (q (q (q (w 0xd1e27680ed0321 0x123c2a384e10321 0x126a0c8c0ed07d2 0x6920a2c3ff028a) (w 0x6921a5c0f5030a 0x51424b438181e6 0xe5615b8253028b 0x60c1ccc0150341)) (q (w 0xbb40a681350a7e 0x44e08981f303da 0xb5a1d5c5fd06f9 0x120425843f18676) (w 0x71c22e81128807 0x5dc0b681348227 0x16bc0ee857a82db 0x144c30a82b08857))) (q (q (w 0x100a250c367091f 0x133625d835903ba 0x1882267c2570935 0x4c10444e3864e) (w 0x12ec311425584aa 0xfd40eb840289cb 0xb3a27bc4cb09ca 0x12e43354503842e)) (q (w 0x16bc27b85a88a1f 0x147e25c840289ef 0x14c62f983590b0d 0x92229bc40d0871) (w 0x13dc17d825706ae 0x11740e3860b0c46 0x16a227bc5ad0b5e 0x12ca29fc5ad0996)))) (q (q (q (w 0xa8c15f44b3881a 0x16bc1ac857a8a83 0x73c1fa86228a8f 0xc7412441cf88ba) (w 0x75c035431d865a 0x75c088406b8986 0x446261817902de 0x4441e3840d03c1)) (q (w 0x140a0b7c4c3081a 0x92216cc2d90546 0x822147c285051e 0xcb615d82bd04a2) (w 0x19ca1e3c005010e 0x18cc15e4503868a 0x12dc31145878576 0x16c619382488b2f))) (q (q (w 0x6920e7c1cf03ad 0xc242d645bf888e 0x17ce18484dc8b93 0xda22fbc2110491) (w 0x188621185fd8a5e 0xe841ce8157020d 0xe661cc81a28c67 0x8da31bc4cf0b2d)) (q (w 0xfe01f81fd0522 0x35a0fec2ab0011 0xc9c160463d80ae 0x18403443f387e6) (w 0xc242fc406182e2 0x5c61a982ce80d3 0x128c1ce8081073d 0x17e6174847a8103)))))))) (q (q (q (q (q (q (q (w 0xcce19c82450665 0x107a19cc5110a75 0x131c30e441f880e 0x187622a82bc898f) (w 0x1926021808f0171 0x13140eb81c30a19 0x15162a284908a1b 0x103408845098a12)) (q (w 0x195e01182248cab 0x11ea1c4c3e70711 0x6ec339465f897e 0xce41b54665861a) (w 0x7ac21384e48ccf 0x109e3128411026e 0x2e2312c4bb0c49 0x19e60448677807a))) (q (q (w 0x1a1622884c908f5 0xb4c168826d0449 0x14bc1b646878556 0x75c0f6452f8842) (w 0x2da349c10f0d23 0x1a6e01b8695814e 0x1a96059801f0171 0x1252353c00f0171)) (q (w 0x17c07f44958c06 0x9cc20c405f834a 0x73e0e7842681ff 0x1522301c3bf08f1) (w 0x12fc258454985ca 0xbac0ff82b68d53 0xad60fb82b485d7 0xdc21bec3a706f9)))) (q (q (q (w 0x166214ac2df052a 0x6c60f981ed0362 0xe9e15b80170575 0x67c0d181850031) (w 0x16660ae80de8033 0x84e20982130739 0x12b2355c0f5033d 0x16406446ad881a)) (q (w 0x326230834a80b3 0x6b60d681c5018d 0x67a1a5c14101f9 0x7fc15e41b18362) (w 0x12040e584988d5f 0xb4a1fdc3fb08b2 0x2ca358c2d104da 0x94415e46b385ee))) (q (q (w 0x8742ff42518576 0x1ade22b81a28d6b 0x1ae6167802b05a1 0xb5413382a90491) (w 0xb9411e863505a6 0x4a211ec0210052 0x117c35742e58072 0x138e22d84e28d5f)) (q (w 0x8ea35dc1d503d1 0x7fc15c421b8436 0xaac03b46bd8126 0x1de0508083030a) (w 0x1aba35fc14d086d 0x11642c646c1854e 0x1b0e02182368b1b 0x186a362c2a90d71))))) (q (q (q (q (w 0x8f41d0461b8556 0x8f61e582170c66 0x8da1f2c10d07c9 0x29c16a803b04ce) (w 0x35604580d48c67 0x13aa35ec2f10d79 0xe12275c09305ba 0x10fc224838b0696)) (q (w 0xe2e04286c08697 0x2d2360c03b016d 0xd7a363c00f002e 0x20c0d2435f848a) (w 0x7f2364c46101ea 0x7f616a82d10442 0x1b2e07a81830341 0x4a2313c1690c4d))) (q (q (w 0x11f20b5c10302d6 0x185a366c2f908a2 0x185e185867f01c6 0x21e15380870cf9) (w 0xa0e141828d0491 0xdaa0b8c2a902e1 0x1062146c27d01ca 0xd9a0aec15d04ea)) (q (w 0x2641c0467d868a 0xe5c16b409988c6 0x115c2fc4381889e 0x12d422282d6872f) (w 0x11840de86ca8d9f 0x13fc0eb857c8d97 0x2ba087c693021e 0x51c1ff457d8072)))) (q (q (q (w 0x18fc345414784b6 0x11e421e808084b7 0x20625e83c5081a 0x186a25ec0410171) (w 0x73431c461b8142 0xae422f82548c73 0x165a12ac2bb01ae 0x12ec1fd42bb88a2)) (q (w 0xe2e178838a87f7 0x186a275c46309d5 0x132c31c459785ce 0xbae22f82ea8c37) (w 0x5aa1ccc4570731 0x71406a416b8792 0x18e61e586cc81ab 0x1a1a1e3c463078d))) (q (q (w 0x120431b463f800e 0x13de29f84f68c6f 0x43a00bc0170d4d 0x130c0e7410f8986) (w 0x109e25d8426839f 0xa7e1508243053d 0xf1a150c1850d91 0x12dc31b43c7854e)) (q (w 0x73e22e81ce896f 0x51e24e814701ad 0x113a218c431055d 0xfa424a453f86ee) (w 0xe4004449584f6 0x1c001809a8c6f 0x26e0478676800f 0x19de05080830165)))))) (q (q (q (q (q (w 0x7c2343c0930979 0xcfc2e846938c4e 0x15c2353c4650ce6 0x1a9a364c56b08de) (w 0x11bc2f346a7861a 0x1a9c36445d38ba6 0x39c232855a8bcf 0x16bc2e986c90bce)) (q (w 0xf24217810b00c2 0xd54124406189aa 0x4ac03084b506b6 0xc34981e7024a) (w 0x7140e381b701e6 0x55c09240618156 0x179e27f862706ab 0x111c00d820500c1))) (q (q (w 0x2ac0ea81830bce 0x3cc0cf81c30132 0x13fc0aa80dc8037 0x96419a82fb05fe) (w 0x49400d8013057e 0x1134231869303ce 0x26405581d50306 0x67c0e181c7038a)) (q (w 0xbcc2d180af01e6 0x24c020868705ba 0x6e19a82be8027 0x494093817b07c1) (w 0x24014802b0746 0x6941f781850bce 0xafa030c1bd08c6 0x91417e80998412)))) (q (q (q (w 0x71c231810f0912 0x118c22780ab837a 0xd141a085d481bb 0x15fc19f8588824f) (w 0x13540f84155824e 0xe8c0d7815b082a 0x48406e83e1089e 0x3760cc81c708c6)) (q (w 0x14b20d7c1bd0c4d 0x13fc1c9815f03ae 0x6bc17280dd06ee 0x70c01480250056) (w 0xbc417980ad00c2 0x16ca012c0930026 0xd042e585cf092a 0x1594071830d0ce6))) (q (q (w 0x49a06ec5ad0af6 0x5ac2b84127821e 0x7142b584ff08de 0x38c186867282bf) (w 0x49e0db812702be 0x49c08784650b11 0x13fc0b5853e824f 0xc3428185f082bf)) (q (w 0x9662ba810f01c6 0x27c06e80ab02bd 0xb7423180250012 0x6640e281c7036e) (w 0xbc417980ad00c2 0x17ba012c0930026 0x71c0db858504b2 0x49c2e94061838a))))) (q (q (q (q (w 0x6bc17283c900c2 0x24051802901ba 0xbc40098025054e 0x71c0db82f305ba) (w 0x492012c0ad038a 0x3d400480290c4e 0x4c05680250542 0x15f40044025837a)) (q (w 0x4c04982a10053 0x6140144061804a 0x4c0498463034a 0x91417f80988053) (w 0x2661538087018a 0x27e0128093015d 0x6a04cc4630131 0x1254304401b8412))) (q (q (w 0x164c2f485ef0bbe 0x15d4073855a8147 0x71c0db80a30b26 0xd742cc40a3838a) (w 0x28c055c4c3086a 0x7c41838257049a 0x164c2f740ad8486 0x2ac0518565061a)) (q (w 0x2b415f82530496 0x7540f8801b0486 0xa9c0438099017e 0x48c02280390012) (w 0xa427f8627013e 0x6f40e2802500c2 0x118c15681c3038e 0xb7417880130126)))) (q (q (q (w 0xb94004401b85e6 0x118c0d18185004b 0x22014c1690126 0x24c0d181850202) (w 0x105425a406188c6 0x2a40ad84f0810f 0xf8435d80af03d2 0x5a403080290246)) (q (w 0xbcc16e82f10026 0x68c0c2844b0d56 0x6c0cf80ef08c6 0x68c0c181350126) (w 0x24c00d819f01de 0xc642d8402988c6 0x5f4217812880c3 0x3941624099808a))) (q (q (w 0x17942ad820f04fa 0x148c2c286090ba2 0xe40b580af013a 0x19840ac80990012) (w 0x68c0c282ad03d2 0x5ec17984630126 0x4c16e84c302aa 0x1aec0d18183026a)) (q (w 0x67c077802902f6 0x18ac00d84630126 0x6e2d1801b0052 0x2e2014c1010249) (w 0x26600d80930246 0x2e2012c0130049 0x1241e3409d823e 0x27407a8129004a))))))) (q (q (q (q (q (q (w 0x2e2012c0930036 0x9604c80250236 0xe431380290269 0x70c0de81850012) (w 0x24c231819f034a 0x1a9400440138026 0x6c01280128053 0x39c2b040138126)) (q (w 0x3942a5401b8a9a 0x16da00dc01b01c6 0xb52012c28104fa 0x13ba00fc01f0046) (w 0xed42394099842e 0x27e26e8532813b 0x1082051c2e1098d 0x146c0f940a984f6))) (q (q (w 0x2b631886248157 0x1d603a8301018d 0xf40b6805100c9 0x41411083a0817f) (w 0x37617882b8818f 0xe7a08dc2010122 0x1bc05c4123877a 0x12fc257406f816e)) (q (w 0x12e025858a824f 0x21605080850169 0xd8a0aac0a505a9 0x234059415b867e) (w 0x123430f868a82bf 0x2941b781fc82d7 0x5f601b80b682db 0x20d2c27b06c5)))) (q (q (q (w 0x984210400180fe 0x10340d9407f84c6 0x13fc0cf41af877a 0x82614482488367) (w 0x48a107c40d095d 0x88a091c375081a 0x67c2ca422388c2 0x7cc0e181d684b3)) (q (w 0x13fc348426183e2 0x986130816902e6 0x98e0f8829703e5 0x1654144c07d0ac9) (w 0x7cc0b981d6852f 0x75c34942a183da 0xa840e581c1058b 0x15c1ff42e18976))) (q (q (w 0x15606b849f00aa 0xa840df81c90589 0x111c07a805480af 0x11740e881a3033e) (w 0x3d613784ac80ab 0x10820dfc2770461 0x111c31641c98812 0x68c02a80ef00ba)) (q (w 0x25422e819f01ae 0x40401c812480ab 0x25619d80ba80bb 0x11ea06bc3cd08f1) (w 0x131a080c2f709a6 0xf34279423185ee 0x12dc1ff82ba84df 0xaee23585a68543))))) (q (q (q (q (w 0xb161f4837b055d 0x190a172c1dd0d51 0xbec19842fd88a2 0xd1617c83de8603) (w 0x89a10ac2150491 0x89e11d823f04ca 0x11d2115c4f90455 0x7dc162435d87ae)) (q (w 0x3a4192812c858b 0x4b625f86a281d3 0xf3423f43258b36 0xf5c229847886f7) (w 0x168c1e680ea8727 0x3ae2cd846f0b4e 0x16ba162c3090589 0x11b41dec5a70102))) (q (q (w 0x3ac162859b0b52 0xd142ce40eb88de 0x49c07f86a8858b 0x3fe0b9816903ae) (w 0x166c19280eb0589 0x35e06b80d081d7 0xc941c980eb0b49 0x166a075c5ad0b36)) (q (w 0x35a075c0eb0992 0x15ba06bc0eb08a2 0xac2075c5710c06 0x15c2093c0ed0c76) (w 0x11da162c5670c72 0x169c2ce83cb05f2 0x9f401a432588a2 0xf141e885da806b)))) (q (q (q (w 0xf1617c859c868b 0x75a1e3c3d50b39 0xf7e25883d787f6 0x16ec0eb813b0c45) (w 0x73432982f903da 0xb1622882c50d0a 0x194c1f7c4290221 0xbe42dd856707c6)) (q (w 0xe44228868508f2 0x73434842c5858a 0xbe42dd856707f6 0xcda162c685058a) (w 0x182c1f3830704b6 0x12ba12dc1f70c46 0x15c409b81d7082a 0xffe24081cb039a))) (q (q (w 0x1026329813b0541 0x188c2c785630102 0x1024075442988a2 0x188c214825b068a) (w 0xffc311832f08a2 0x194a075c45108f2 0xcbe1f1856f085a 0x188c19783fb0d21)) (q (w 0x12ba197c45108f2 0x54609b81d702a2 0x109432243458396 0xcc412382fb095a) (w 0x114431184b70c16 0xf1c1f143fb8902 0xfec0e581d7084e 0xbe42dd83250722)))))) (q (q (q (q (q (w 0xab434284790462 0xb1616280cb08a2 0xefc2c5825b0b49 0x96e22882ad07f6) (w 0x5460e5848102a1 0x11e407580cb04b6 0xf8a075c23108a2 0x194c197842d06f2)) (q (w 0x11e431183fb0196 0x544118c23108a2 0x3ac15682290722 0x11b406b82c50b5e) (w 0x12bc139840281d7 0x71c2ca41518902 0xbe41ea847e84b7 0x71e0e386a0858b))) (q (q (w 0xbba089c1130d41 0xbb409a84830306 0x7cc0a681130d42 0x71c228847903da) (w 0xa82075c0eb01ae 0x8c41df808109f6 0x1a1417c84510c46 0x12041a282ad05fa)) (q (w 0x20626480d701d6 0x142c06bc4e10329 0x7b409d81d681d7 0x44e0e686530c46) (w 0x2041d2845109e5 0x6a42c540818b36 0x53620a86248277 0x1320e3c51306c5)))) (q (q (q (w 0x532026c0cf009e 0x13e09b81cb03ae 0xdca067c1fb0cf5 0xb7c04c413785ee) (w 0x21616e80848133 0x44a0a6c34f02d9 0x5ec07f41138976 0x1560e8805481ff)) (q (w 0xaca0a6c2e30299 0xbe423f416d83ee 0x148424c41d187b6 0x7ee267862283db) (w 0x102a0efc1df01bd 0x13b40ca423189ae 0xa86027860a832b 0xace1ba83c10515))) (q (q (w 0x92209cc3cb0271 0x9ec33342038406 0xbcc342409d813a 0xc6415282b685db) (w 0x1e40ca42ef88b6 0x72c0eb80ac832b 0xafc0388186815b 0xd243564071889e)) (q (w 0xafe17884e2830f 0xada17ec0e30af5 0x8da18cc1ff05e2 0xbc43574215842a) (w 0x24e0498594864b 0x165206ec1ff01b9 0xf6411f40138026 0xcbe0ff82f10092))))) (q (q (q (q (w 0x33a19cc33908e5 0xf6414543458892 0x16a41da859c8517 0x9241a282be869f) (w 0xcbc177823b04ca 0x7fc22d82f10092 0xbbe048834a857f 0x17ca176c2ed0b35)) (q (w 0x10fc167434583ee 0xae417782b686e7 0xde61dc80a885df 0x12721dac6b90449) (w 0xe8a0e5c3f50396 0x221dfc2cf0892 0x99412443c7814e 0xfd622885f887b7))) (q (q (w 0xfee209821d0739 0x4ce09881330301 0x6060d7802d0245 0xdc21ffc44d059d) (w 0x12e42c6440385c6 0x9d436744098902 0x2138c0df04e2 0x13440e8400180f6)) (q (w 0x7461a1836280f7 0x9d6262834d0805 0x9ec1848345038d 0xd0e1f5848c838f) (w 0xd0a09dc13b0321 0x55c20d4191861e 0x18720abc3a1073a 0xc241b142db85b6)))) (q (q (q (w 0x9ec1a2822a861f 0x3f400682388457 0x19b41c28141049e 0x50604882bc81fb) (w 0x19211cc1ff0695 0x1aba15ec06d04d6 0xa8c16d42398472 0xe7413982ce85b7)) (q (w 0xd0e10e84de84e7 0x65a1a2c2e90d3d 0xfa41be852709c2 0x5061008140832f) (w 0x80612182470669 0x1621bec2670539 0x11da02cc2450646 0x108a122c4d107a2))) (q (q (w 0x180a0b2c3b902ca 0xf2c23f432388a6 0x1b1411242f585ea 0xce41b6438582e2) (w 0xa8c16e82ce8673 0xd0e1a182488743 0x17fa1dcc4c30d59 0xe3e1348265071e)) (q (w 0xf7a0a8c3d702a1 0x12ec0a843d18976 0xf7e01d823682a3 0xd7a1d3c061074d) (w 0xd5c287435f8486 0x88416943eb881e 0x102e0bf806c8807 0xfca20dc4c30965))))))))) (q (q (q (q (q (q (q (q (w 0x56403143f38972 0xb2616484b482b3 0x166002808900b1 0x195a044c0a5016d) (w 0x8d635882d3046a 0x11ca169c3bb08e5 0x68a04fc1f7013e 0x67c23080fb09ce)) (q (w 0x9be228826e8347 0x2fa1fac4c907e9 0x116406740bf8262 0x4c622f8318819f) (w 0xe3a122c4530489 0xd6c138431986ae 0x87610e827284e3 0x137209dc10d0275))) (q (q (w 0x117c177427383ee 0x136070804c85df 0x1b4033814f00c5 0x53e04085ac80cf) (w 0x61e2608485030d 0x1a321adc3bb0b39 0x67a1c7c3dd09a2 0xed41b94423811e)) (q (w 0xa9418982ea876b 0xc4e1e5869c85d7 0x3f2212c4c30a6d 0x117c1ba82b303fe) (w 0xace21d85be81fb 0x1b02085c10b0249 0x22213c0a705ce 0xb9c32484270cee)))) (q (q (q (w 0xa04072836c8853 0xd8c04a84208503 0x14e4294853b0a22 0x81610282b8812b) (w 0xed2216c43b0959 0x8341b943b5887e 0x71e0e3822b0676 0x592115c40506f1)) (q (w 0xf0407e416587da 0x2940ee827081fb 0x92e12582b884e3 0xf6a1f6c2470c8d) (w 0xf6430c823b049e 0x43e0878594885f 0x165221ac4ff0b29 0x3e40cf44518d96))) (q (q (w 0x67e0ec81d509fe 0x171a0ecc4850961 0x29c20144758616 0x144c30a867e88ef) (w 0x16a21b6c30906da 0xac223cc59d00f6 0xd6417244838612 0x8f621e823c85cb)) (q (w 0x165c10b83df0011 0x6409e43df85ce 0x119c2e6448988c6 0x6ec27a448d88d2) (w 0x126622f8540892b 0x15a207bc0f70845 0xc8a24ec309061a 0x124c34b86a3097e))))) (q (q (q (q (w 0xd261a481d88647 0xf140b5c3e902d5 0xc8c2d283cd0d32 0xf141848698878b) (w 0x16a42d185ad079a 0x55a1e2c2f704de 0x168410e81c70d12 0x16bc2d1859f08da)) (q (w 0x134c21e843f08aa 0xdec23e85ad097e 0xc8c2d283cd04de 0xeaa0abc3c50b52) (w 0xc240b541c781da 0x9be26982f4843b 0x11fa11ec23d0a91 0x16741e582f9025a))) (q (q (w 0x2042d6830902d6 0x6fa096c3230b4a 0xc1c292813709fa 0x167426c816b066e) (w 0x2e4269826f0062 0x16b41f483ad0b2a 0xbdc19185a50102 0x4de03c812d0b46)) (q (w 0x1a94004818500bd 0x136418a854f0136 0x4dc22b83130b3a 0x2042d683e900f2) (w 0x168c17b83230b4a 0x16a40ab858b025a 0x4b408085a280bf 0x5b4137859c8103)))) (q (q (q (w 0x20422b859501d6 0x4b42d1804b00be 0x16942d481570b16 0x35c293405f8646) (w 0x2061f483ad066e 0x20406bc4410b29 0x28c2d6804b0b16 0x1641a1404b8b4a)) (q (w 0x10cc0048317087e 0x1acc35280a109a6 0x12c03c8441052e 0x136417485a9029a) (w 0x55c02f85a1047a 0xfd42d6404b8646 0x12c2d1821d00b3 0x17c2d0823d0b3a))) (q (q (w 0xc8c2d285a902ae 0x28411680088097 0xa8c1798455014e 0xcb202fc04b0b3e) (w 0xb6a040c2a30cb2 0x100c04086c70122 0xbcc09c84550646 0x12c2cf805f0546)) (q (w 0x2060e9832c80bf 0xeac2d7851302b5 0x3b42b2830d0cbe 0x11541d6862f011a) (w 0x28e1f4859f05e6 0x2e435285f50a9d 0xc1c15c81f5062a 0x197c2d7833f0cde)))))) (q (q (q (q (q (w 0xa9c179827b08aa 0x16b41f480a30102 0xbcc02f85a105da 0x55c2c583230b4a) (w 0x16a42d1827b08aa 0x12c2cf81390b3a 0x12e025859f017a 0x11b434b405f89d2)) (q (w 0xef402584d100be 0x812025c04b0722 0x2202fc2490636 0xf1c0fe40818d36) (w 0x2f624485948147 0x28e05180a103f9 0xd601a827309f1 0x6b4004801d01b5))) (q (q (w 0x2941b780890cee 0x19dc005802881d7 0xa6328808b038a 0x19aa080c6b70b29) (w 0x1562096c41306ae 0x1841504025804a 0xdcc07a83b4826f 0x4e61a680f58876)) (q (w 0x11fc23d845307c5 0xc11c414d8096 0x12c2fd869f044e 0xe2c0ff83d505f2) (w 0x56e0e2859482af 0x6820b6c203056d 0xe0a07cc0f90386 0x93408d4185897e)))) (q (q (q (w 0x2ce05280b28237 0x18ca0d6c08d0c51 0x7fc17741bf8422 0x1afc25741c585e2) (w 0x22c2ca41d38822 0x91c1a983848117 0x72e26581ca83fb 0x81613a84c50631)) (q (w 0x1652077c0ef0b29 0x6f42ca41a18342 0x70e0e18594837b 0x1652041c0830b29) (w 0x11742ca408f811e 0x89e23185948423 0x1652116c4610b29 0x6642ca40f381e6))) (q (q (w 0x60e0c185948333 0x165207dc0fb0b29 0x19442ca419b8336 0x8f632585948473) (w 0x1652005c00b0b29 0x69c2ca42478526 0x9be2a98594834f 0x16520cec1890339)) (q (w 0x13dc2ca40c98192 0xa4e307859484e7 0x165214bc50d0b29 0x19242ca41cf839e) (w 0xade35e8594854f 0x165216dc3990b29 0x6c42ca40198032 0x1de03b85948363))))) (q (q (q (q (w 0x1652176c3970b29 0x3542ca42ef86a2 0xbd60c4834a81ab 0x165217bc4eb0b29) (w 0x26c2ca42f98cee 0x1e0c480068137 0x1652111c2230b29 0x9842ca41b38366)) (q (w 0x15602a859484c3 0x1652038c18900e1 0xe3c2ca4313868a 0x68e0d18594862b) (w 0x3f2159c2b30b29 0x108c2ca40fd8312 0xc8e2148594862f 0x16520cfc19f0b29))) (q (q (w 0x3ac2ca40f781ee 0xa6014859481d7 0x71207cc0f90b29 0xb8c0fe41898312) (w 0x36606c8158838b 0x1252003c0070d49 0x60c22741598622 0xbfc06241fd890e)) (q (w 0xa0c04c83ec85ff 0x2661a68371052a 0xf7a0b6c45f02d9 0x55214ac2170d86) (w 0x150c25a415586b2 0x84c20983cf077e 0xb3c224844505aa 0xd4c2564213842e)))) (q (q (q (w 0x38c33e42cf890a 0x9d412686108623 0xf7423f432d869a 0x185415a433789a2) (w 0xc960468324856b 0x8fc1ea82a30b79 0x7fc1c585fb05e2 0xd2e1ea85aa868b)) (q (w 0xbd60ff809105ea 0x64a19ac24d0669 0x9fc07183410a32 0xc340dd86070b0a) (w 0xcd417a80dc8327 0x37615283450506 0x3c4147824f0801 0x7fc22f828b0c32))) (q (q (w 0x93e1a282a50892 0x37404681570b55 0x123206ec24f0546 0x924142826501fa) (w 0xa8c1a282a5049a 0x58c0e440fd81ba 0x6241e0848c8393 0x37606e82a301fa)) (q (w 0xbc40ff845f085d 0xe2c2fd82a50892 0x33c1ed40fd868a 0x1082067c4490476) (w 0x59c203833f0bfa 0x17942ad857501ce 0x16842c885d70bd2 0x17c4306866a8313))))))) (q (q (q (q (q (q (w 0x33c1ea85bc849f 0xa8c17881ff01ba 0xe2c15283450bf6 0x62412740cf81fa) (w 0x376183848b0656 0x9dc06e82230669 0x8ec1d283c10b26 0x9a4143826504ce)) (q (w 0x9340ab8249050a 0x3f406782b70126 0xa8c2fd83450506 0xe2c0ff844d054a) (w 0xa0c10a40cf85e2 0x4c40ff82eb063e 0x5041c580090076 0x37622f82f1019e))) (q (q (w 0xcd207ec3c10435 0xb5411b806105f6 0xbc40538219037e 0x6fe24681578076) (w 0xae015865d0539 0xcbc11d8201049a 0x6fa10ac3d9057e 0x2406e803b01fa)) (q (w 0x117c17881410716 0x7fc06783250262 0x37401d8214837f 0xbc40a0838b0012) (w 0x33c192813108be 0x994015421583fe 0x5041c5800901ba 0x4c4126845f05e2)))) (q (q (q (w 0x64c32e402b819e 0xbc4030829d0bde 0x15d42eb824d04ee 0x77c08441938b22) (w 0x1340db84e48213 0xf9c19085290392 0xda4310851d0a2e 0x13607381670682)) (q (w 0x16143038109005d 0x156c0c485f1009a 0xa1c133820104d6 0x15d42c8819304be) (w 0xf542eb85e90bca 0x9dc015823b074a 0xc1c3578079048e 0x6fc2d0803b01fa))) (q (q (w 0xe2c00480dd02ae 0x4c422f82f10282 0x8540ff80cf064a 0xac1a5823e8057) (w 0xe2c004803b037e 0xbc422f814103fe 0x16ac03d802b819e 0x8ec10c848c809b)) (q (w 0xac1e9803b01fa 0x240ff82f1009a 0xe2c17880cf0282 0x9ec187402b88be) (w 0x8cc12e85f6809b 0x600082b080f7 0x922067c0f304b1 0x1a0c04a40dd87f2))))) (q (q (q (q (w 0x3f62e4859e812b 0x42624e84750aed 0xdb2098c68f0b3d 0xbfc03b414181ce) (w 0x64004815b037a 0x2cc0d382f7044e 0x1a9200cc09305ba 0xbb20abc2dd0126)) (q (w 0x4ac2c54189897e 0x131414b84b08257 0x35c2964193869a 0x34159819301af) (w 0x23c2d182e30172 0xbe400441938b42 0x64c2d182e3037f 0x95c27241938b42))) (q (q (w 0x726108825b0526 0x2dc00f834d01ad 0x64c05385a305c6 0xaac1f840d78b42) (w 0x241b1820d0142 0x144427e827b045e 0x22c0ad82588327 0x7fe087852283bf)) (q (w 0x159413e80e70ce9 0x6dc0d3854f093a 0x2c007803d03be 0x64c2a2400d801a) (w 0x8742d281a3036e 0x3f42cf80830b52 0x3400c800903fe 0x162c018848b0b3a)))) (q (q (q (w 0x167426c8430801b 0x67c2a380de801f 0x15942bd84650116 0x59c29780e701ca) (w 0x3341d185a9080a 0x169a066c27d06ea 0x3c06680df88ce 0x3f42cf854f04fa)) (q (w 0x8400e80230b3a 0x340538157006e 0xc4245858b06b6 0x10c17381be801b) (w 0x35c2d0800d0076 0x3e1d485a6801b 0x86416a833b0941 0x23c041862f0012))) (q (q (w 0x8617380b500f2 0x22011c1c301ed 0x8405080a7054e 0x15942bd830d01c6) (w 0x168417380890472 0x151a010c00d01ae 0x1194018c56501c6 0xcec317848f06ce)) (q (w 0x24c24e80790b42 0x8aa01bc0d70116 0x75c0f484b502c2 0x11342d4868101f2) (w 0x14a40878445087e 0x120c110850705ae 0x29c06f85050a46 0x1e427a81b70b42)))))) (q (q (q (q (q (w 0x35c0458093093a 0xdc2cf82ef0b3a 0xde010858b0126 0xee2cf82dd0171) (w 0x21a012c5510049 0x75c07d81b30566 0x169c10e80230b4a 0xb2c2ce85a90012)) (q (w 0x2bc05c80a1014e 0x148c01d8467021e 0x16840068021006e 0x3ec18b400d81ae) (w 0xb740ab80bc8043 0xf440f640378126 0x12040e481130602 0x148c0e784bb0526))) (q (q (w 0x16b4108825b006e 0x35c1b085a1001a 0x2bc03983c6801b 0x47c0c18487036a) (w 0x3bc0eb81e90c4e 0x22c0ad81df019e 0x79c1aa84b4806f 0x75c15982cb086a)) (q (w 0x3cc02084bd019e 0x28405380090046 0x105c112403b84c2 0x10e25a82d7082a) (w 0xcec1ac801b0ce5 0x314138824880e7 0x97403980430606 0x10d40f1805b07fa)))) (q (q (q (w 0x16b40db81c3037a 0x1dc1558361053e 0x7a2021c3230012 0x964077811f03ae) (w 0x24064820b0086 0x2bc01c8041008a 0xdc24e83330076 0xc8c13082e10b5a)) (q (w 0xdda01dc3610026 0x121c0c181fd0702 0x31c0ae802e8087 0x12d40218449058e) (w 0xd4c061402f890e 0x484017404386b2 0xbe0c181a10232 0xb5c10f82210831))) (q (q (w 0x10c25a802f087e 0x11440c18487036a 0xbe0f4862702d2 0xb5c116844d01f1) (w 0x494082802d07c2 0x12a40f280ef047a 0x172016c47103ae 0xbc21a819b03ce)) (q (w 0x29c01c80b7005a 0xec04780830012 0xb601b832304c2 0xb2017c2b10b3d) (w 0x35c00685a1021e 0x6c406a400d8a46 0x1354084808b02b6 0x152016c30706c2))))) (q (q (q (q (w 0x11ac2da40378116 0xee2dc85bb0096 0xfa410e841f0b81 0xdbc31b404384f6) (w 0x156052808905f2 0x4c021846b0bb5 0xc4c1d2804b06c2 0x198c10e85e28087)) (q (w 0xd8400982ed0086 0x17140b585de8087 0xd84009803b0086 0x168406b800d0646) (w 0xc4402a85828077 0xa42f985730a26 0x17742f682e903ee 0xec2f484790b86))) (q (q (w 0xd84009800d0b42 0xba41ae403b81ae 0x1684006803b0b56 0x16b41fa85aa8077) (w 0xee2d0800d0076 0x171418580370ae9 0xc1c1b0801307ea 0x4241748028806f)) (q (w 0x168401d8037005a 0x35c1b08013001a 0x4c18a85aa8027 0x342d54013801a) (w 0x660ab8018805b 0xd61d981f70069 0xba417c809b0101 0x6c250859e806f)))) (q (q (q (w 0x4cc03a403b8212 0x75407580db0d76 0xaa419d80f90076 0x7411a801f089a) (w 0x29c35280b700f2 0xc8c17c83e30012 0x8d200cc0190052 0x12c08080b5089a)) (q (w 0x6200ec31305d2 0xe6c18983f505d2 0xdc17684d10096 0xd7c1be82368033) (w 0xc1403d401f859a 0x44060801f07fe 0x11340c183e307fa 0xc5c005801d088e))) (q (q (w 0x12c18982db0042 0x2cc0118005006e 0x5c0d38333011e 0xbb4268802907ea) (w 0x8941ff400585d2 0xe34200824306be 0x9bc1f1844b0332 0x5c05980050646)) (q (w 0x64001808f0046 0xbb4189839b09a2 0xb402582e907ea 0x35c1b085a10026) (w 0x140c485aa800b 0x153a002c00d0b42 0x2e2d1857b0502 0x164a006c04b0b4d)))))))) (q (q (q (q (q (q (q (w 0x166c00240118586 0x5e02580d08027 0x16042b680e10aa9 0x11bc00240198036) (w 0x7601c858a800b 0x16002800d0025 0x12fc1c980570add 0x4e1318564801b)) (q (w 0x7e02582bb0b5d 0x1ba010c07d02b1 0x65a011c0a1046a 0x169407681bb00fa) (w 0x16743098565058a 0x12fc23c80050b4e 0x11c400b85a105d2 0xdfc00440298096))) (q (q (w 0xa402b814d084e 0x197c23f843f0046 0x1684174804b097e 0xa623c841d002e) (w 0x7a016c04b0575 0x5042b740298052 0x5042af40378aae 0xdc229865f0af2)) (q (w 0x12fc006814c806f 0xdc06585af001b 0x1420e821d04f6 0x8a400b85a105d2) (w 0xd42f140378052 0x17b419b82450b16 0xa400b85a105d2 0x19a414c40358612)))) (q (q (q (w 0x162c00c83650a2a 0xd841f7833704c6 0xe94229827d0612 0xcec21d82e508fe) (w 0x12c25f865f01ea 0x8a400b85a105d2 0x1f415a40198052 0x15c1b285730a26)) (q (w 0x160c0a685dd01ca 0x3d4172833b0032 0x12fc32f843b08a6 0x12c002827d006a) (w 0x8a400b85a105d2 0x153c01b83090052 0x12fc0bf80128033 0x53402b85728027))) (q (q (w 0x168417484bf0026 0x16bc0148229002e 0xdbc0be80088027 0xd6174804b0c7e) (w 0x15e401a86790c9d 0x4c20e821d001a 0x8a400b85a105d2 0xdb2006c0190052)) (q (w 0x4e052827b05fa 0x10ec0ce80ff0215 0x12fc32f8185029a 0x2e400a80130bda) (w 0xd40508009007a 0xa4114848b0096 0xab400680cb000e 0x5c2d082e90032))))) (q (q (q (q (w 0x9ac06c4013800a 0xdbc01e80bf0816 0x8c09a81430012 0x7c421f819d0356) (w 0x5fc2fc847f03e6 0x32c003801309a2 0x12c0028019001a 0x1684174848b055a)) (q (w 0x9ac0314007802e 0x4bc0bb80bf00da 0x12fc2ec400d807a 0x4e42d1401389a6) (w 0x17e402580290452 0x168417480070026 0x1e01685af002e 0x1c0a780590b41))) (q (q (w 0x4e1ca8496800f 0x7a003c0070b3d 0x1c22a82f30cbe 0x561f985ac800f) (w 0x5e04286950011 0xd5c1fd84430771 0x18d412440198492 0x8e1718204803f)) (q (w 0x17a014c48103f5 0xd5c109402d812e 0xde16f8098806b 0xf4201cc2e30659) (w 0xb9c14a403b8902 0x36001800c807b 0x762021c3af013d 0x1c2d5404b83ae)))) (q (q (q (w 0x4e22d8012800f 0x162a02ac1730b15 0x5a42c5405782ea 0x16e0bd858a80b3) (w 0x162a02ec3c30b15 0xf3c2c5405f8792 0x1b608e858a80c7 0x162a022c0450b15)) (q (w 0x1042c540498092 0x1be081858a8083 0x162a039c0f10b15 0x43408340758252) (w 0x1e60d4800480ef 0xaba03bc15300ed 0xfa40e3407b8a12 0x20e00e80168103))) (q (q (w 0x7a042c0810a65 0x4f200fc03502e2 0xc0414087840e 0x36028800c8007) (w 0x1022028c12d026d 0xc2c0934083815a 0x159203ec1a900fa 0xc6421c40898c36)) (q (w 0x374160408b881e 0x54401d806106a6 0x94c0e0807080c3 0xa4c0a282c10936) (w 0x142038c45b0902 0x774006405188b6 0x92414d83490096 0xb8c13a80390146)))))) (q (q (q (q (q (w 0x922006c34d0046 0x922011c023038a 0x784104404b890a 0x61c02f805b084a) (w 0xfdc21b408f881a 0x740208008812f 0xaf40138064803b 0x15c0958075027e)) (q (w 0x19c42954027808a 0x15e0fa85f28083 0x1a42032c27903a1 0x98c0e6807580aa) (w 0x16404a40998976 0x2560f4816100aa 0x16405486830175 0x1660f4816100aa))) (q (q (w 0x18c02482e7003d 0x3f403d401f842e 0x12624585a309b2 0x4c42bd80e30c81) (w 0x26426682890aca 0x167426c85ad04f6 0x38c29740638b52 0x4c42bd840502c2)) (q (w 0x13c31281eb0aca 0x12ec04c84cd07ae 0xd3c2d6806304f6 0x168c06f85a90b3a) (w 0x10c0c5806880c7 0x16a418485a50092 0x63401740438b3a 0x16429580410c2a)))) (q (q (q (w 0x98a020c4a5094e 0x105428d804100ea 0xb3405b404181be 0x1b434184b50592) (w 0xe22024c1e900aa 0x2c289860500ae 0x75c0ee8073004e 0x9e06f805d0612)) (q (w 0xe74037851b0091 0x2542394049873e 0x12420a80410a36 0x10c1ba805d004e) (w 0xd3c13d80210aca 0xc2406f85a90b3a 0xcc2010c5a300c6 0xa840148353063a))) (q (q (w 0x4b402784590076 0x7c01040278976 0x62010c59301be 0x164c20684c3059e) (w 0x17c20684c303c2 0x6606f802100b6 0x1314047801f0019 0x1406f80190b26)) (q (w 0x6540a340198b3e 0x4b403e8565063a 0x13c01384bb0b4a 0xedc239853301be) (w 0x7e2d180190352 0x554124803f0015 0xb9c0b880350146 0x58c08b400b842e))))) (q (q (q (q (w 0x90400085010066 0x8c2000c065067a 0xde403f81150292 0x58c0b380e88043) (w 0x6e40c780010042 0xbc0b283390922 0x167413d8191009a 0x136c1c884a30016)) (q (w 0x14cc30086150a7a 0x14e4294853b0a22 0x16b40a583b708e6 0x7c2d180fd0352) (w 0xf2000c01901be 0xd8c2ce827700ae 0x3f4000833b009a 0x37c2d1801f0b5a))) (q (q (w 0x11cc29d85110a66 0x16a400c81a9076e 0x131401b800c8003 0x11a42d0800101be) (w 0x12141a14001800a 0x42cf400b888a 0x185c04482488003 0x147c1f5833b06a6)) (q (w 0x16b40a780010b42 0x9cc2d0400d8b46 0x420e84a3029e 0x19541c381ee803f) (w 0x128c00685468043 0x42d6851f003e 0x180401080de801b 0x640d484730a66)))) (q (q (q (w 0x1418480010986 0x72a006c00d0b46 0x1f40358565063a 0x641f580830b4a) (w 0x1592010c01f0002 0x924215861b0c2e 0x128c010833b06a6 0x42d683eb003e)) (q (w 0x2aa00fc00d0b46 0x1ac0ed856502f2 0x640d4814b0986 0x25a010c0050002) (w 0xd8c13b81d70222 0x12ac254833b0002 0x9e1a983570492 0x145429a807908e5))) (q (q (w 0x641848021004e 0x36006801f0b46 0x7e091818100ed 0x36234800d0b41) (w 0x130401c80370045 0xe400540218002 0x13041a686ad05c6 0x11a42d080010042)) (q (w 0x3c00c400b801a 0x83c136804a801b 0x130c20d816f035e 0x1692007c59d0b4a) (w 0x4006800f003e 0x6400583b10776 0x7405c40018b3e 0xc168865b0142))))))) (q (q (q (q (q (w 0x2e00082a305ba 0xb7405186b5074d 0x142006c45b0546 0x117c043400f8976) (w 0x169404282d28033 0x34c0d485a90b3a 0x6400685ad003b 0x2c16e80a30122)) (q (w 0x3600080df05b2 0x7e11283e50115 0x1ad421682cf0b0d 0x1ac0bc801f081a) (w 0x2404880190986 0xe8416886b90142 0x4151847105ba 0x37a005c00d0016))) (q (q (w 0x14000800b05b2 0x2e0308012800b 0x18f2006c2dd0001 0x12ec0054013811a) (w 0xa8c24083f3064e 0x400685ad0017 0x141ab83530492 0x1841bb8070801b)) (q (w 0xfcc19384bb001e 0x80c24c400f8546 0x57c016864c8033 0xd5c19d86650aca) (w 0x141a685a306a6 0x5a00fc00105ba 0x153c2b28045005a 0xc00f80e501c6)))) (q (q (q (w 0x128c2d1854705ba 0xd4c1ab834d0002 0x168a001c00d000a 0x94200bc005069a) (w 0x89c15182dd0126 0xd5c1a98249003f 0xe0018001000a 0x404e800f0bd5)) (q (w 0xd5c1a982490676 0xd1c2f0400f800a 0x2340098019036e 0x38c2ae85770636) (w 0xb740058531051a 0xd4c124833b0946 0x14000800f06ae 0x11cc29d85110a66))) (q (q (w 0x2e00183bb0352 0x640db83470bb9 0xc1c2b9808d0026 0xdac1b38665004a) (w 0x92419d8001013a 0x8a4002835706a6 0x11cc29d85110a66 0x2c00183bb0352)) (q (w 0x23400c801c801f 0x141a983570636 0x400580030452 0x15bc183816c8027) (w 0x15cc13d808106c6 0xc340d285828033 0x4c00c401d81c6 0xd5c00082a305ba))))) (q (q (q (q (w 0x3c00e853306a6 0x11cc29d85110016 0xd6400183bb0352 0x400f80050676) (w 0x141ab83530492 0xd4c00a82488017 0x2c000800506ae 0x10ec0e9851a801f)) (q (w 0xae4128825504a6 0x1594009c4c3011a 0x92400082a305ba 0x1994114835706a6) (w 0xd9c183836b04ee 0x6a4239853b0a22 0x1419d80030776 0x4a007c00f0016))) (q (q (w 0x4e194808d0496 0xa8c25182dd0062 0xd5c1a982490002 0x3c0058229000a) (w 0xd4c1248001003e 0xd342d1800506ae 0x3e2ce800b800a 0x165c01e811b0011)) (q (w 0x7e416e82a308ee 0x4ec332856e8013 0x92416e81ad0676 0xac002835706a6) (w 0x119c2b840158002 0x6b400480150376 0x92416e85a9001e 0x4002835706a6)))) (q (q (q (w 0x4c33285668013 0xd4c124833b0546 0xb74005800506ae 0x37a005c0090002) (w 0x34004800b02de 0xd5c1a982490006 0x14c32c4003800a 0x86416680670162)) (q (w 0x6c0238291046e 0xb7400781f9035a 0xd4c12483590002 0x7c001800506ae) (w 0xd5c1a982490002 0x62d78017000a 0x1682001c465000d 0x4400380030002))) (w 0xe 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2448896 : (runProg 5 (evenMask 217) (s2448896,get4 s2448896 0) p2448896).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z883 := (m.sepC 17 (by decide))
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
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h27 h32 h44 h58 h59 h64 h80 h91 h92
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u5 := Z3893
  have u69 := Z3894
  have u76 := (R (R (R Z3924 u12 12) u27 27) u91 91)
  have u17 := (R (R Z3985 u27 27) u91 91)
  have u81 := (R (R Z3986 u27 27) u91 91)
  have u96 := (R (R (R Z4050 u27 27) u32 32) u91 91)
  have u33 := (R (R Z4051 u27 27) u91 91)
  have u97 := (R (R Z4052 u27 27) u91 91)
  have u53 := (R (R Z4059 u27 27) u91 91)
  have u117 := (R (R Z4060 u27 27) u91 91)
  have good : Claims4 f s2448896 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1753,(R Z2803 u117 117),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨(R u76 Z486 76),Z2031,(R u121 Z3132 121),(R u76 Z486 76)⟩,⟨Z968,(R u101 Z2320 101),Z3668,Z968⟩,⟨Z1231,(R Z2567 u58 58),Z3972,Z1231⟩⟩,⟨⟨(R u65 Z117 65),Z1811,(R Z2884 u64 64),(R u65 Z117 65)⟩,⟨(R u76 Z542 76),Z2063,Z3210,(R u76 Z542 76)⟩,⟨Z1028,Z2369,Z3778,Z1028⟩,⟨(R Z1336 u92 92),(R Z2644 u123 123),(R (R Z4055 u27 27) u91 91),(R Z1336 u92 92)⟩⟩,⟨⟨(R u76 Z181 76),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u121 Z2934 121),(R u76 Z181 76)⟩,⟨(R Z665 u69 69),Z2169,Z3298,(R Z665 u69 69)⟩,⟨(R u85 Z1109 85),Z2389,Z3875,(R u85 Z1109 85)⟩,⟨(R u96 Z1530 96),Z2676,Z4117,(R u96 Z1530 96)⟩⟩,⟨⟨Z334,(R u37 Z1960 37),(R u121 Z2981 121),Z334⟩,⟨Z779,Z2255,Z3339,Z779⟩,⟨Z1182,Z2435,Z3940,Z1182⟩,⟨(R Z1605 u91 91),Z2694,Z4146,(R Z1605 u91 91)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R Z1761 u97 97),Z2813,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨(R u76 Z496 76),Z2045,(R Z3155 u117 117),(R u76 Z496 76)⟩,⟨(R (R Z984 u81 81) u91 91),Z2341,Z3713,(R (R Z984 u81 81) u91 91)⟩,⟨Z1288,Z2590,Z3980,Z1288⟩⟩,⟨⟨(R u65 Z128 65),Z1818,Z2892,(R u65 Z128 65)⟩,⟨(R Z564 u91 91),(R u121 Z2102 121),Z3247,(R Z564 u91 91)⟩,⟨(R Z1040 u92 92),Z2373,Z3825,(R Z1040 u92 92)⟩,⟨Z1409,Z2656,(R (R Z4061 u27 27) u91 91),Z1409⟩⟩,⟨⟨(R u76 Z187 76),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u121 Z2942 121),(R u76 Z187 76)⟩,⟨(R Z670 u69 69),Z2201,(R u96 Z3303 96),(R Z670 u69 69)⟩,⟨(R u21 Z1142 21),Z2411,Z3881,(R u21 Z1142 21)⟩,⟨(R u96 Z1540 96),Z2680,Z4123,(R u96 Z1540 96)⟩⟩,⟨⟨(R Z403 u80 80),(R u101 Z1987 101),(R u59 (R u57 Z3002 57) 59),(R Z403 u80 80)⟩,⟨(R (R Z798 u12 12) u32 32),(R u76 Z2259 76),Z3524,(R (R Z798 u12 12) u32 32)⟩,⟨(R u96 Z1213 96),(R Z2459 u64 64),Z3950,(R u96 Z1213 96)⟩,⟨(R u96 (R (R Z1653 u80 80) u92 92) 96),Z2764,Z4162,(R u96 (R (R Z1653 u80 80) u92 92) 96)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1796,Z2841,(R u65 Z67 65)⟩,⟨(R u76 Z500 76),Z2050,(R (R (R Z3181 u58 58) u61 61) u64 64),(R u76 Z500 76)⟩,⟨Z1006,Z2348,Z3758,Z1006⟩,⟨(R (R Z1310 u25 25) u58 58),Z2594,Z4031,(R (R Z1310 u25 25) u58 58)⟩⟩,⟨⟨Z141,(R Z1844 u44 44),Z2906,Z141⟩,⟨(R (R u76 Z613 76) u80 80),(R (R (R Z2140 u41 41) u44 44) u58 58),(R Z3260 u123 123),(R (R u76 Z613 76) u80 80)⟩,⟨(R u85 Z1062 85),Z2377,Z3830,(R u85 Z1062 85)⟩,⟨(R u85 Z1487 85),Z2662,Z4103,(R u85 Z1487 85)⟩⟩,⟨⟨Z285,(R u101 Z1936 101),(R u121 Z2973 121),Z285⟩,⟨Z716,(R Z2219 u123 123),(R u96 Z3308 96),Z716⟩,⟨(R u85 Z1159 85),Z2416,Z3906,(R u85 Z1159 85)⟩,⟨Z1545,Z2684,Z4130,Z1545⟩⟩,⟨⟨(R u65 Z440 65),(R u101 Z1997 101),Z3052,(R u65 Z440 65)⟩,⟨Z922,(R u76 Z2264 76),Z3568,Z922⟩,⟨Z1218,(R Z2486 u80 80),Z3954,Z1218⟩,⟨(R u96 (R (R Z1657 u80 80) u92 92) 96),Z2791,Z4166,(R u96 (R (R Z1657 u80 80) u92 92) 96)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z1800,(R Z2855 u117 117),(R u65 Z71 65)⟩,⟨Z505,Z2057,Z3206,Z505⟩,⟨Z1016,Z2361,Z3762,Z1016⟩,⟨Z1319,Z2636,Z4040,Z1319⟩⟩,⟨⟨(R u76 Z175 76),Z1867,Z2910,(R u76 Z175 76)⟩,⟨(R (R (R u76 Z617 76) u80 80) u92 92),Z2165,Z3292,(R (R (R u76 Z617 76) u80 80) u92 92)⟩,⟨(R u85 Z1104 85),Z2381,Z3862,(R u85 Z1104 85)⟩,⟨Z1507,Z2666,Z4111,Z1507⟩⟩,⟨⟨Z291,(R u101 Z1940 101),(R u121 Z2977 121),Z291⟩,⟨Z767,Z2251,Z3322,Z767⟩,⟨(R u85 Z1169 85),Z2427,Z3914,(R u85 Z1169 85)⟩,⟨(R u96 Z1587 96),Z2689,Z4140,(R u96 Z1587 96)⟩⟩,⟨⟨Z459,Z2016,(R (R Z3100 u92 92) u123 123),Z459⟩,⟨Z927,(R u76 Z2269 76),Z3653,Z927⟩,⟨(R u96 Z1223 96),Z2541,Z3960,(R u96 Z1223 96)⟩,⟨Z1749,Z2796,Z1749,Z1749⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1755,(R Z2804 u117 117),(R u65 Z19 65)⟩,⟨(R u76 Z488 76),Z2042,(R u121 Z3138 121),(R u76 Z488 76)⟩,⟨Z969,(R u101 Z2322 101),Z3708,Z969⟩,⟨(R u121 Z1268 121),Z2580,Z3977,(R u121 Z1268 121)⟩⟩,⟨⟨(R u65 Z118 65),(R Z1813 u97 97),(R Z2885 u64 64),(R u65 Z118 65)⟩,⟨(R u76 Z543 76),(R u121 Z2093 121),Z3211,(R u76 Z543 76)⟩,⟨Z1031,Z2370,Z3780,Z1031⟩,⟨(R Z1337 u92 92),(R Z2646 u123 123),(R (R Z4056 u27 27) u91 91),(R Z1337 u92 92)⟩⟩,⟨⟨(R u76 Z182 76),(R u101 Z1889 101),(R u121 Z2939 121),(R u76 Z182 76)⟩,⟨(R Z666 u69 69),Z2170,(R u96 Z3299 96),(R Z666 u69 69)⟩,⟨(R u85 Z1110 85),Z2391,Z3876,(R u85 Z1110 85)⟩,⟨(R u96 Z1537 96),Z2677,Z4120,(R u96 Z1537 96)⟩⟩,⟨⟨(R Z352 u69 69),(R u37 Z1972 37),(R u121 Z2982 121),(R Z352 u69 69)⟩,⟨Z781,(R u76 Z2256 76),Z3458,Z781⟩,⟨Z1189,(R (R Z2456 u44 44) u64 64),Z3943,Z1189⟩,⟨(R u96 Z1636 96),Z2696,Z4147,(R u96 Z1636 96)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z1762 u97 97),(R Z2832 u53 53),(R u65 Z63 65)⟩,⟨(R u76 Z497 76),Z2046,Z3158,(R u76 Z497 76)⟩,⟨(R (R Z988 u81 81) u91 91),Z2342,Z3715,(R (R Z988 u81 81) u91 91)⟩,⟨Z1299,Z2591,(R (R Z4018 u27 27) u91 91),Z1299⟩⟩,⟨⟨(R u65 Z129 65),(R Z1839 u44 44),Z2897,(R u65 Z129 65)⟩,⟨(R u76 Z593 76),(R u121 Z2106 121),Z3257,(R u76 Z593 76)⟩,⟨(R Z1041 u92 92),Z2374,Z3827,(R Z1041 u92 92)⟩,⟨(R u85 Z1475 85),Z2659,(R (R Z4062 u27 27) u91 91),(R u85 Z1475 85)⟩⟩,⟨⟨Z190,(R u101 Z1932 101),(R u121 Z2943 121),Z190⟩,⟨Z671,Z2203,(R u96 Z3305 96),Z671⟩,⟨(R u85 Z1156 85),Z2413,Z3896,(R u85 Z1156 85)⟩,⟨(R u96 Z1541 96),Z2681,Z4125,(R u96 Z1541 96)⟩⟩,⟨⟨(R Z404 u80 80),(R u101 Z1988 101),(R u59 (R u57 Z3010 57) 59),(R Z404 u80 80)⟩,⟨Z883,Z2260,Z3525,Z883⟩,⟨Z1215,(R (R Z2460 u44 44) u64 64),Z3951,Z1215⟩,⟨(R u96 (R Z1654 u92 92) 96),Z2767,Z4163,(R u96 (R Z1654 u92 92) 96)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1797,Z2849,(R u65 Z68 65)⟩,⟨(R u76 Z501 76),Z2051,(R (R Z3183 u58 58) u61 61),(R u76 Z501 76)⟩,⟨Z1007,Z2356,Z3759,Z1007⟩,⟨(R (R Z1311 u25 25) u58 58),Z2621,Z4033,(R (R Z1311 u25 25) u58 58)⟩⟩,⟨⟨Z151,Z1850,Z2907,Z151⟩,⟨(R (R (R u76 Z614 76) u80 80) u92 92),(R (R (R Z2141 u41 41) u44 44) u58 58),(R Z3262 u123 123),(R (R (R u76 Z614 76) u80 80) u92 92)⟩,⟨(R u85 Z1066 85),Z2378,Z3859,(R u85 Z1066 85)⟩,⟨(R u85 Z1488 85),Z2663,Z4104,(R u85 Z1488 85)⟩⟩,⟨⟨Z286,(R u101 Z1937 101),(R u121 Z2974 121),Z286⟩,⟨(R Z719 u80 80),(R Z2220 u123 123),(R u96 Z3309 96),(R Z719 u80 80)⟩,⟨(R u85 Z1166 85),Z2420,Z3907,(R u85 Z1166 85)⟩,⟨Z1551,Z2685,Z4131,Z1551⟩⟩,⟨⟨(R u65 Z443 65),(R u101 Z1998 101),(R (R (R Z3078 u44 44) u58 58) u64 64),(R u65 Z443 65)⟩,⟨Z923,(R u76 Z2265 76),Z3569,Z923⟩,⟨(R u96 Z1219 96),(R Z2487 u80 80),Z3957,(R u96 Z1219 96)⟩,⟨(R u96 (R (R Z1658 u80 80) u92 92) 96),Z2793,Z4167,(R u96 (R (R Z1658 u80 80) u92 92) 96)⟩⟩⟩,⟨⟨⟨Z87,Z1801,(R Z2856 u117 117),Z87⟩,⟨Z510,Z2060,Z3207,Z510⟩,⟨Z1018,Z2362,Z3763,Z1018⟩,⟨Z1331,Z2639,Z4049,Z1331⟩⟩,⟨⟨(R u76 Z176 76),Z1868,(R u121 Z2931 121),(R u76 Z176 76)⟩,⟨Z621,Z2166,(R u96 Z3294 96),Z621⟩,⟨(R u85 Z1106 85),Z2382,Z3863,(R u85 Z1106 85)⟩,⟨Z1519,Z2667,Z4113,Z1519⟩⟩,⟨⟨(R Z294 u69 69),(R u101 Z1941 101),(R u121 Z2978 121),(R Z294 u69 69)⟩,⟨(R Z771 u80 80),Z2252,Z3328,(R Z771 u80 80)⟩,⟨(R u85 Z1170 85),Z2428,Z3915,(R u85 Z1170 85)⟩,⟨(R u96 Z1588 96),Z2690,Z4141,(R u96 Z1588 96)⟩⟩,⟨⟨Z469,Z2028,(R (R Z3101 u92 92) u123 123),Z469⟩,⟨Z929,(R u101 Z2304 101),Z3654,Z929⟩,⟨(R u96 Z1226 96),(R (R Z2562 u49 49) u58 58),(R (R Z3965 u27 27) u91 91),(R u96 Z1226 96)⟩,⟨Z1750,Z2797,Z1750,Z1750⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1756,Z2806,(R u65 Z21 65)⟩,⟨(R u76 Z489 76),Z2043,(R u121 Z3143 121),(R u76 Z489 76)⟩,⟨Z972,Z2325,Z3710,Z972⟩,⟨(R u121 Z1271 121),Z2588,Z3978,(R u121 Z1271 121)⟩⟩,⟨⟨(R u65 Z125 65),(R Z1814 u97 97),Z2886,(R u65 Z125 65)⟩,⟨(R u76 Z545 76),(R u121 Z2096 121),Z3245,(R u76 Z545 76)⟩,⟨(R Z1036 u92 92),Z2371,Z3782,(R Z1036 u92 92)⟩,⟨(R Z1338 u92 92),Z2647,(R (R Z4057 u27 27) u91 91),(R Z1338 u92 92)⟩⟩,⟨⟨(R u76 Z184 76),(R u101 Z1891 101),(R u121 Z2940 121),(R u76 Z184 76)⟩,⟨(R Z668 u69 69),(R (R Z2192 u41 41) u44 44),(R u96 Z3300 96),(R Z668 u69 69)⟩,⟨(R u85 Z1111 85),Z2392,Z3878,(R u85 Z1111 85)⟩,⟨(R u96 Z1538 96),Z2678,Z4121,(R u96 Z1538 96)⟩⟩,⟨⟨(R Z400 u80 80),(R u101 Z1985 101),(R u59 (R u57 Z3000 57) 59),(R Z400 u80 80)⟩,⟨Z786,Z2257,Z3473,Z786⟩,⟨Z1195,(R Z2457 u44 44),(R (R Z3945 u27 27) u91 91),Z1195⟩,⟨(R u96 Z1641 96),Z2697,Z4151,(R u96 Z1641 96)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1765,Z2837,(R u65 Z64 65)⟩,⟨(R u76 Z498 76),Z2048,(R (R (R Z3179 u58 58) u61 61) u64 64),(R u76 Z498 76)⟩,⟨Z989,Z2345,Z3716,Z989⟩,⟨Z1300,Z2592,Z4024,Z1300⟩⟩,⟨⟨(R u65 Z130 65),(R Z1840 u44 44),Z2898,(R u65 Z130 65)⟩,⟨(R u76 Z600 76),Z2117,(R Z3258 u123 123),(R u76 Z600 76)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2375,Z3828,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R u85 Z1481 85),Z2660,(R (R Z4063 u27 27) u91 91),(R u85 Z1481 85)⟩⟩,⟨⟨Z261,(R u101 Z1933 101),(R u121 Z2944 121),Z261⟩,⟨Z694,Z2214,(R u96 Z3306 96),Z694⟩,⟨(R u85 Z1157 85),Z2414,Z3897,(R u85 Z1157 85)⟩,⟨(R u96 Z1542 96),Z2682,Z4126,(R u96 Z1542 96)⟩⟩,⟨⟨(R Z405 u80 80),(R u101 Z1995 101),(R u59 (R u57 Z3011 57) 59),(R Z405 u80 80)⟩,⟨Z898,Z2261,Z3564,Z898⟩,⟨(R u96 Z1216 96),(R (R Z2461 u44 44) u64 64),Z3952,(R u96 Z1216 96)⟩,⟨(R u96 (R (R Z1655 u80 80) u92 92) 96),Z2768,Z4164,(R u96 (R (R Z1655 u80 80) u92 92) 96)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1798,Z2850,(R u65 Z69 65)⟩,⟨Z502,Z2054,(R (R Z3184 u58 58) u64 64),Z502⟩,⟨Z1011,Z2358,Z3760,Z1011⟩,⟨(R (R Z1312 u25 25) u58 58),Z2630,(R (R Z4034 u27 27) u91 91),(R (R Z1312 u25 25) u58 58)⟩⟩,⟨⟨Z160,Z1854,Z2908,Z160⟩,⟨(R (R u76 Z615 76) u92 92),(R (R Z2143 u44 44) u58 58),(R Z3263 u123 123),(R (R u76 Z615 76) u92 92)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2379,Z3860,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨Z1496,Z2664,Z4107,Z1496⟩⟩,⟨⟨Z287,(R u101 Z1938 101),(R u121 Z2975 121),Z287⟩,⟨(R Z720 u80 80),(R Z2221 u123 123),Z3311,(R Z720 u80 80)⟩,⟨(R u85 Z1167 85),Z2424,Z3909,(R u85 Z1167 85)⟩,⟨(R u96 Z1582 96),Z2687,Z4132,(R u96 Z1582 96)⟩⟩,⟨⟨(R u65 Z450 65),(R u101 Z2000 101),Z3090,(R u65 Z450 65)⟩,⟨Z924,Z2266,Z3570,Z924⟩,⟨Z1220,(R u121 Z2516 121),Z3958,Z1220⟩,⟨Z1712,Z2794,Z1712,Z1712⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1808,Z2859,(R u65 Z115 65)⟩,⟨Z512,Z2061,Z3208,Z512⟩,⟨Z1021,Z2365,Z3764,Z1021⟩,⟨Z1333,(R Z2641 u123 123),(R (R Z4053 u27 27) u91 91),Z1333⟩⟩,⟨⟨(R u76 Z178 76),Z1869,(R u121 Z2932 121),(R u76 Z178 76)⟩,⟨Z622,Z2167,Z3295,Z622⟩,⟨(R u85 Z1107 85),Z2386,Z3864,(R u85 Z1107 85)⟩,⟨(R u96 Z1527 96),Z2674,Z4114,(R u96 Z1527 96)⟩⟩,⟨⟨(R Z296 u69 69),Z1957,(R u121 Z2979 121),(R Z296 u69 69)⟩,⟨(R Z774 u80 80),(R u76 Z2253 76),Z3331,(R Z774 u80 80)⟩,⟨(R u85 Z1171 85),Z2429,Z3916,(R u85 Z1171 85)⟩,⟨(R u96 Z1589 96),Z2691,Z4144,(R u96 Z1589 96)⟩⟩,⟨⟨Z478,Z2029,(R (R Z3102 u92 92) u123 123),Z478⟩,⟨(R Z930 u81 81),(R u101 Z2310 101),Z3658,(R Z930 u81 81)⟩,⟨Z1227,(R (R Z2563 u49 49) u58 58),Z3970,Z1227⟩,⟨Z1751,(R Z2801 u117 117),Z1751,Z1751⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1758,Z2811,(R u65 Z25 65)⟩,⟨Z495,Z2044,(R u121 Z3144 121),Z495⟩,⟨(R (R Z983 u81 81) u91 91),Z2329,Z3712,(R (R Z983 u81 81) u91 91)⟩,⟨(R (R Z1282 u81 81) u91 91),Z2589,Z3979,(R (R Z1282 u81 81) u91 91)⟩⟩,⟨⟨(R u65 Z126 65),(R Z1817 u97 97),Z2889,(R u65 Z126 65)⟩,⟨(R u76 Z547 76),(R u121 Z2100 121),Z3246,(R u76 Z547 76)⟩,⟨(R Z1039 u92 92),Z2372,Z3783,(R Z1039 u92 92)⟩,⟨(R Z1340 u92 92),Z2648,(R (R Z4058 u27 27) u91 91),(R Z1340 u92 92)⟩⟩,⟨⟨(R u76 Z185 76),(R u101 Z1895 101),(R u121 Z2941 121),(R u76 Z185 76)⟩,⟨(R Z669 u69 69),Z2198,Z3302,(R Z669 u69 69)⟩,⟨(R u85 Z1112 85),Z2409,Z3879,(R u85 Z1112 85)⟩,⟨(R u96 Z1539 96),Z2679,Z4122,(R u96 Z1539 96)⟩⟩,⟨⟨(R Z401 u80 80),(R u101 Z1986 101),(R u59 (R u57 Z3001 57) 59),(R Z401 u80 80)⟩,⟨Z792,(R u76 Z2258 76),Z3515,Z792⟩,⟨Z1201,(R (R Z2458 u44 44) u64 64),Z3949,Z1201⟩,⟨(R u96 Z1647 96),Z2753,Z4152,(R u96 Z1647 96)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1773,Z2840,(R u65 Z65 65)⟩,⟨(R u76 Z499 76),Z2049,(R (R (R Z3180 u58 58) u61 61) u64 64),(R u76 Z499 76)⟩,⟨Z1000,Z2346,Z3756,Z1000⟩,⟨Z1305,Z2593,Z4027,Z1305⟩⟩,⟨⟨Z139,(R Z1843 u44 44),Z2902,Z139⟩,⟨(R (R (R u76 Z612 76) u80 80) u92 92),(R (R (R Z2138 u41 41) u44 44) u58 58),(R Z3259 u123 123),(R (R (R u76 Z612 76) u80 80) u92 92)⟩,⟨(R u85 Z1060 85),Z2376,Z3829,(R u85 Z1060 85)⟩,⟨(R u85 Z1482 85),Z2661,(R (R Z4064 u27 27) u91 91),(R u85 Z1482 85)⟩⟩,⟨⟨Z262,(R u101 Z1934 101),(R (R u121 Z2945 121) u123 123),Z262⟩,⟨Z697,(R Z2217 u123 123),Z3307,Z697⟩,⟨(R u85 Z1158 85),Z2415,(R (R Z3902 u27 27) u91 91),(R u85 Z1158 85)⟩,⟨Z1544,Z2683,Z4129,Z1544⟩⟩,⟨⟨(R u65 Z434 65),(R u101 Z1996 101),(R u59 (R u57 Z3013 57) 59),(R u65 Z434 65)⟩,⟨Z920,Z2263,Z3566,Z920⟩,⟨(R u96 Z1217 96),(R Z2484 u80 80),Z3953,(R u96 Z1217 96)⟩,⟨(R u96 (R Z1656 u80 80) 96),Z2790,Z4165,(R u96 (R Z1656 u80 80) 96)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z1799,Z2852,(R u65 Z70 65)⟩,⟨Z503,Z2055,Z3205,Z503⟩,⟨Z1015,Z2359,Z3761,Z1015⟩,⟨(R (R Z1313 u25 25) u58 58),Z2632,Z4039,(R (R Z1313 u25 25) u58 58)⟩⟩,⟨⟨(R u76 Z172 76),Z1866,Z2909,(R u76 Z172 76)⟩,⟨(R (R (R u76 Z616 76) u80 80) u92 92),Z2164,Z3291,(R (R (R u76 Z616 76) u80 80) u92 92)⟩,⟨(R u85 Z1103 85),Z2380,Z3861,(R u85 Z1103 85)⟩,⟨Z1500,Z2665,Z4110,Z1500⟩⟩,⟨⟨Z288,(R u101 Z1939 101),(R u121 Z2976 121),Z288⟩,⟨(R Z723 u80 80),(R Z2222 u123 123),Z3321,(R Z723 u80 80)⟩,⟨(R u85 Z1168 85),Z2425,Z3910,(R u85 Z1168 85)⟩,⟨(R u96 Z1583 96),Z2688,Z4138,(R u96 Z1583 96)⟩⟩,⟨⟨Z455,Z2011,(R Z3099 u123 123),Z455⟩,⟨Z926,(R u76 Z2268 76),Z3620,Z926⟩,⟨(R u96 Z1222 96),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3959,(R u96 Z1222 96)⟩,⟨Z1726,Z2795,Z1726,Z1726⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1809,(R Z2880 u64 64),(R u65 Z116 65)⟩,⟨(R u76 Z539 76),Z2062,Z3209,(R u76 Z539 76)⟩,⟨Z1027,Z2366,Z3776,Z1027⟩,⟨(R Z1335 u92 92),(R Z2642 u123 123),(R (R Z4054 u27 27) u91 91),(R Z1335 u92 92)⟩⟩,⟨⟨Z180,Z1870,(R u121 Z2933 121),Z180⟩,⟨Z657,Z2168,(R u96 Z3297 96),Z657⟩,⟨(R u85 Z1108 85),Z2388,Z3874,(R u85 Z1108 85)⟩,⟨(R u96 Z1529 96),Z2675,Z4116,(R u96 Z1529 96)⟩⟩,⟨⟨(R Z298 u69 69),Z1958,(R u121 Z2980 121),(R Z298 u69 69)⟩,⟨(R Z775 u80 80),Z2254,Z3333,(R Z775 u80 80)⟩,⟨Z1180,Z2432,Z3917,Z1180⟩,⟨Z1599,Z2693,Z4145,Z1599⟩⟩,⟨⟨Z479,Z2030,(R (R Z3103 u92 92) u123 123),Z479⟩,⟨(R Z932 u81 81),(R u101 Z2311 101),Z3665,(R Z932 u81 81)⟩,⟨(R u96 Z1228 96),(R (R Z2565 u49 49) u58 58),Z3971,(R u96 Z1228 96)⟩,⟨Z1752,(R Z2802 u117 117),Z1752,Z1752⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2448896 ok2448896)
