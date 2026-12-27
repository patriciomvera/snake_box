import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1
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
private def s2728372 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195211) (lf 57349) (lf 57349)) (lf 1026919682631049348) (lf 11732696719070832541742) (lf 16712016103)) (node (node (lf 42333143965709) (lf 136349643374616) (lf 42333143965709) (lf 42333143965709)) (lf 11611185293) (lf 1695949) (lf 811091)) (node (lf 30238247673863) (lf 1482805) (lf 119861130453138) (lf 68726792364093)) (node (lf 14966595739) (lf 8254890043) (lf 15101321423) (lf 3195157))) (node (node (node (lf 2508919334607006007301) (lf 3178845) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 100616656707719) (lf 17114325167) (lf 68726792429613)) (node (node (lf 13892706439) (lf 126455112319016) (lf 13892706439) (lf 13892706439)) (lf 11879702695) (lf 15906611405) (lf 1859795)) (node (lf 118209782145171) (lf 9002857885867424645268) (lf 1794139) (lf 69827176546398)) (node (lf 53328528777241) (lf 68723839311931) (lf 53332622835744) (lf 3227941))) (node (node (node (lf 4765048839) (lf 3260781) (lf 4765048839) (lf 4765048839)) (lf 468396903785332744) (lf 9445602264933327044768) (lf 69826438291535)) (node (node (lf 5570207763) (lf 1572928) (lf 5570207763) (lf 5570207763)) (lf 35737416572945) (lf 14966972615) (lf 16443547829)) (node (lf 10805780631) (lf 135802505322663) (lf 68725987057755) (lf 17249067233)) (node (lf 12953329809) (lf 95509714816837451367415836) (lf 9003074085041039229092) (lf 3244337))) (node (node (node (lf 9740061023700435124228) (lf 100065222246416) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 163831125229612) (lf 15503909063) (lf 16040960209)) (node (node (lf 29139004497941) (lf 136353804124246) (lf 29139004497941) (lf 29139004497941)) (lf 12953460905) (lf 1712333) (lf 8389615707)) (node (lf 51131384569877) (lf 136901614297241) (lf 1135030266232520908) (lf 3252619)) (node (lf 55528357404677) (lf 139100905971869) (lf 131407143297191) (lf 3277119)))) (node (node (node (node (lf 1106053) (lf 3342667) (lf 1106053) (lf 1106053)) (lf 30239321546759) (lf 106115691372719) (lf 136904835915945)) (node (node (lf 86321394720901) (lf 1277980) (lf 86321394720901) (lf 86321394720901)) (lf 8707709976289488437388) (lf 6241787981) (lf 2023669)) (node (lf 47832446984199) (lf 522450545680990244) (lf 51682885648406) (lf 563017030879117372)) (node (lf 12819062927) (lf 4501284810151336230938) (lf 17114587355) (lf 3162391))) (node (node (node (lf 11074117765) (lf 3293533) (lf 11074117765) (lf 11074117765)) (lf 127005875364007) (lf 35738356162593) (lf 1639378441399271468)) (node (node (lf 1771031555610981269512) (lf 1474612) (lf 1771031555610981269512) (lf 1771031555610981269512)) (lf 11745419407) (lf 5436465223) (lf 2007157)) (node (lf 118209782145159) (lf 34638307581975) (lf 6241869851) (lf 9445881521099734106334)) (node (lf 35736342700049) (lf 35738221977645) (lf 1859683) (lf 3227943))) (node (node (node (lf 11208417415) (lf 3211631) (lf 11208417415) (lf 11208417415)) (lf 101716168335525) (lf 15369609413) (lf 1648378493358686254)) (node (node (lf 3025491222364862709779) (lf 138551351017536) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 106114751783081) (lf 14966972559) (lf 17114783975)) (node (lf 1270064576834273307) (lf 9076626847213796245654) (lf 53332555702301) (lf 141304224751809)) (node (lf 106113677893785) (lf 139101174472891) (lf 1892455) (lf 3162419))) (node (node (node (lf 92919001325703) (lf 123154966773776) (lf 92919001325703) (lf 92919001325703)) (lf 12483674284) (lf 1035945575865442438) (lf 1153052362330144976)) (node (node (lf 10182836931262867980292) (lf 136354475212896) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 1466419) (lf 14027432081) (lf 13946306041455445753914)) (node (lf 3394471143134332141580) (lf 101716973658265) (lf 69825498701915) (lf 3326211)) (node (lf 10773348927599370608644) (lf 1564735) (lf 9076843046387410583718) (lf 3178821)))) (node (node (node (node (lf 1089541) (lf 3260753) (lf 1089541) (lf 1089541)) (lf 56628540203047) (lf 140200686117039) (lf 15638241449)) (node (node (lf 112711552966797) (lf 126454307012636) (lf 112711552966797) (lf 112711552966797)) (lf 3288719375) (lf 7315497029) (lf 2007219)) (node (lf 100615582834835) (lf 103916265447589) (lf 1843415) (lf 9445872513900345131196)) (node (lf 999887088542466190) (lf 16845873339) (lf 17114587343) (lf 3293463))) (node (node (node (lf 1105927) (lf 3293535) (lf 1105927) (lf 1105927)) (lf 1035927981531652230) (lf 35738289045536) (lf 16980484301)) (node (node (lf 7674566190327676371080) (lf 105565330604086) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 8781505959783715618958) (lf 7449731143) (lf 8389566565)) (node (lf 13745439023113) (lf 34088551759894) (lf 4501428942933745877018) (lf 9445881518900173848766)) (node (lf 10625756967207516209168) (lf 68723839311917) (lf 1876069) (lf 3162411))) (node (node (node (lf 1122313) (lf 3342703) (lf 1122313) (lf 1122313)) (lf 8560118009301034123428) (lf 1630279) (lf 16040911023)) (node (node (lf 14161207443) (lf 1867876) (lf 14161207443) (lf 14161207443)) (lf 11879702673) (lf 53331750412305) (lf 16577781943)) (node (lf 14698127515) (lf 101717107974313) (lf 12839492372788972978204) (lf 17249018081)) (node (lf 123708011454617) (lf 106115557138605) (lf 61029808136231) (lf 3178813))) (node (node (node (lf 9731907717) (lf 139647641436176) (lf 9731907717) (lf 9731907717)) (lf 7315267629) (lf 1630345) (lf 1153052362061512880)) (node (node (lf 86321931657349) (lf 138553901154406) (lf 86321931657349) (lf 86321931657349)) (lf 3959873587) (lf 15101206673) (lf 17114816731)) (node (lf 88521223348365) (lf 7084382990303170461848) (lf 69825364451415) (lf 3178765)) (node (lf 99517145063557) (lf 69823350956087) (lf 66527500755045) (lf 3293509)))) (node (node (node (node (lf 1409392645) (lf 3227987) (lf 1409392645) (lf 1409392645)) (lf 10847144912193109417990) (lf 17114325179) (lf 16712016041)) (node (node (lf 9731956871) (lf 1376296) (lf 9731956871) (lf 9731956871)) (lf 7449468967) (lf 15906513101) (lf 2023603)) (node (lf 100615582834823) (lf 9002857885867424759972) (lf 2040033) (lf 9445872510601273245884)) (node (lf 999903581216882830) (lf 9224227824150620029082) (lf 53332690051105) (lf 3293467))) (node (node (node (lf 1543626759) (lf 3342691) (lf 1543626759) (lf 1543626759)) (lf 26940786663433) (lf 7121298999747529801888) (lf 139104127590573)) (node (node (lf 7674638256168252833928) (lf 126456051843126) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 35737416622097) (lf 4058707078566841466894) (lf 16712114405)) (node (lf 17593863946260) (lf 135802505339063) (lf 14967070875) (lf 141304359002337)) (node (lf 15100813469) (lf 68723570810909) (lf 4280131071041755430948) (lf 3309867))) (node (node (node (lf 13745036271621) (lf 3342715) (lf 13745036271621) (lf 13745036271621)) (lf 8560118009301034107016) (lf 1468229558850871302) (lf 140203773452495)) (node (node (lf 15944596496403) (lf 2080894) (lf 15944596496403) (lf 15944596496403)) (lf 106114751766673) (lf 14027448465) (lf 17249018041)) (node (lf 33537319477275) (lf 106115288719513) (lf 139103322218701) (lf 3162371)) (node (lf 29139809902597) (lf 139101174472877) (lf 495453140528185382) (lf 3309885))) (node (node (node (lf 92919001391241) (lf 117657945423896) (lf 92919001391241) (lf 92919001391241)) (lf 11879686309) (lf 647245) (lf 958515)) (node (lf 702645114753925252) (lf 12550840499) (lf 1522266157846519826) (lf 68727732019293)) (node (lf 8117414157133615939732) (lf 9150449853405299277976) (lf 140202833862875) (lf 3162383)) (node (lf 125906229502117) (lf 11732417495893935570990) (lf 15638257893) (lf 3227975))))) (node (node (node (node (node (lf 155653) (lf 3244363) (lf 155653) (lf 155653)) (lf 1368103) (lf 106115691405495) (lf 1908967)) (node (node (lf 9887797121270329483268) (lf 92369446043676) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 15906218149) (lf 14631420108) (lf 811059)) (node (lf 47830433718279) (lf 33538661834773) (lf 1761367) (lf 563017031416119388)) (node (lf 10805764239) (lf 4228341811) (lf 17114603743) (lf 3227925))) (node (node (node (lf 9463472261) (lf 3195229) (lf 9463472261) (lf 9463472261)) (lf 127005875314855) (lf 1581121) (lf 59930162339885)) (node (node (lf 13892968591) (lf 139649252048936) (lf 13892968591) (lf 13892968591)) (lf 12819243183) (lf 15906480269) (lf 1859763)) (node (lf 12282159239) (lf 1499191) (lf 6376104027) (lf 69827176546366)) (node (lf 35736342732817) (lf 33539064504349) (lf 53332488618016) (lf 3309861))) (node (node (node (lf 10134560903) (lf 3309933) (lf 10134560903) (lf 10134560903)) (lf 468400752277372936) (lf 9445602263833815416992) (lf 69826438291503)) (node (node (lf 1812127763) (lf 123158187999296) (lf 1812127763) (lf 1812127763)) (lf 11215908654132681343016) (lf 16040714439) (lf 17114800375)) (node (lf 10805780629) (lf 7010591510958326464662) (lf 53332555816989) (lf 17249067201)) (node (lf 15100813457) (lf 95509714830349899516968988) (lf 8707908163813707907236) (lf 3260721))) (node (node (node (lf 84122371432583) (lf 105562780467216) (lf 84122371432583) (lf 84122371432583)) (lf 1433773) (lf 14430036103) (lf 16040960177)) (node (node (lf 29138736029701) (lf 138552827412566) (lf 29138736029701) (lf 29138736029701)) (lf 11879653521) (lf 14027432081) (lf 8389615675)) (node (lf 51131384569869) (lf 106115288703145) (lf 1008927827197264028) (lf 3260675)) (node (lf 55528894275589) (lf 139100905906333) (lf 9076870068535266394310) (lf 3309887)))) (node (node (node (node (lf 1204357) (lf 3178833) (lf 1204357) (lf 1204357)) (lf 56628540153895) (lf 12953575607) (lf 15638257833)) (node (node (lf 95118293082253) (lf 117658213859356) (lf 95118293082253) (lf 95118293082253)) (lf 1433647) (lf 7315529805) (lf 2056437)) (node (lf 10256632912558071889926) (lf 522450545680990228) (lf 47834259308566) (lf 563013732344234044)) (node (lf 14966546575) (lf 12819341499) (lf 140202699579599) (lf 3211543))) (node (node (node (lf 11074183301) (lf 3342685) (lf 11074183301) (lf 11074183301)) (lf 127005875298439) (lf 292768064666468384) (lf 16980484325)) (node (node (lf 2951623176328392572936) (lf 117659824472116) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 16040452263) (lf 6376005711) (lf 8389599349)) (node (lf 7896026202252887867526) (lf 34088551858214) (lf 6376087635) (lf 9445881521099734106302)) (node (lf 53328528744465) (lf 35738221977629) (lf 6913040483) (lf 3260711))) (node (node (node (lf 13355901063) (lf 3244399) (lf 13355901063) (lf 13355901063)) (lf 101716705222823) (lf 13758931077) (lf 1648386740299874350)) (node (node (lf 10134659219) (lf 139650862661696) (lf 10134659219) (lf 10134659219)) (lf 11879702697) (lf 16040714383) (lf 17114783959)) (node (lf 1270064576834265106) (lf 9076653869361651826838) (lf 68725987057693) (lf 17249050849)) (node (lf 106113677893777) (lf 103916399665309) (lf 57731273252903) (lf 3195187))) (node (node (node (lf 10268778631) (lf 125353990062096) (lf 10268778631) (lf 10268778631)) (lf 1417261) (lf 14027382981) (lf 1153052362330144944)) (node (node (lf 86321931657363) (lf 138553498501216) (lf 86321931657363) (lf 86321931657363)) (lf 3691421747) (lf 1843409) (lf 17114833147)) (node (lf 86322065875085) (lf 136901614280873) (lf 53332690001999) (lf 3350935)) (node (lf 99517413531813) (lf 35738356244535) (lf 9076870068535266164902) (lf 3195205)))) (node (node (node (node (lf 1409359877) (lf 3293521) (lf 1409359877) (lf 1409359877)) (lf 56628540137479) (lf 17114341567) (lf 136904835899561)) (node (node (lf 918828891648401540) (lf 138548935098396) (lf 918828891648401540) (lf 918828891648401540)) (lf 7449485359) (lf 7315628109) (lf 2056439)) (node (lf 10268893319) (lf 103916265447573) (lf 15101255833) (lf 9445872513900345000124)) (node (lf 999903581619568790) (lf 16845889723) (lf 9371954918371161194702) (lf 3326231))) (node (node (node (lf 1543577607) (lf 3318163) (lf 1543577607) (lf 1543577607)) (lf 1384489) (lf 35738154827808) (lf 16980484269)) (node (node (lf 7674638247921714299016) (lf 1490998) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1450033) (lf 5302181903) (lf 8389566517)) (node (lf 18143619768329) (lf 101717107957927) (lf 14967087323) (lf 9408965512754617893054)) (node (lf 10805813401) (lf 68723839311901) (lf 59930162520133) (lf 3195179))) (node (node (node (lf 13745036271623) (lf 3252619) (lf 13745036271623) (lf 13745036271623)) (lf 8560081976655523119240) (lf 56630687948871) (lf 17114718415)) (node (node (lf 14161240211) (lf 1884262) (lf 14161240211) (lf 14161240211)) (lf 106114751766697) (lf 53331750395921) (lf 16577650871)) (node (lf 14698373275) (lf 101717107974297) (lf 139103322218715) (lf 17249018049)) (node (lf 1351717) (lf 106115557138589) (lf 495453140528414790) (lf 3195197))) (node (node (node (lf 92919001325701) (lf 85772107743256) (lf 92919001325701) (lf 92919001325701)) (lf 4094009381) (lf 1712325) (lf 1153051262549885104)) (node (node (lf 99516339658901) (lf 139653412798566) (lf 99516339658901) (lf 99516339658901)) (lf 3691405331) (lf 1728595) (lf 17114816699)) (node (lf 121506840682645) (lf 9150449853405433594008) (lf 69825364418639) (lf 3195149)) (node (lf 125906229469349) (lf 69823350956079) (lf 57731273498665) (lf 3342661)))) (node (node (node (node (lf 2483200005) (lf 3277139) (lf 2483200005) (lf 2483200005)) (lf 100617059377319) (lf 12819292335) (lf 1908905)) (node (node (lf 11745239183) (lf 117659019165736) (lf 11745239183) (lf 11745239183)) (lf 4228243471) (lf 14832738501) (lf 2056419)) (node (lf 118209782161559) (lf 9002857885867424759956) (lf 1843353) (lf 2089087)) (node (lf 1318945) (lf 1548349) (lf 53332555735073) (lf 3326241))) (node (node (node (lf 2617368583) (lf 3178861) (lf 2617368583) (lf 2617368583)) (lf 26940786647049) (lf 9445602264933595545776) (lf 139104127393965)) (node (node (lf 1204243) (lf 136351656640566) (lf 1204243) (lf 1204243)) (lf 35737416605737) (lf 14027448519) (lf 16712114357)) (node (lf 13745371906056) (lf 101717107859607) (lf 14698569883) (lf 141304359002305)) (node (lf 10805780625) (lf 68723570745373) (lf 4280113054993776934948) (lf 3326251))) (node (node (node (lf 22541129293829) (lf 83572547584016) (lf 22541129293829) (lf 22541129293829)) (lf 385069) (lf 1468229559387742214) (lf 140203773452463)) (node (node (lf 29138736029715) (lf 123159664394326) (lf 29138736029715) (lf 29138736029715)) (lf 12953460909) (lf 15101206735) (lf 9445854497302812360888)) (node (lf 51131384569883) (lf 136902151184567) (lf 123709890863261) (lf 3187075)) (node (lf 55528894308389) (lf 139101174472861) (lf 131407277777063) (lf 3326269))) (node (node (node (lf 10268844169) (lf 123155503644696) (lf 10268844169) (lf 10268844169)) (lf 12685025453) (lf 745549) (lf 1007715)) (node (lf 1237015) (lf 12148170899) (lf 14698602707) (lf 68727732019261)) (node (lf 8117414157133615939724) (lf 1531963) (lf 15101321435) (lf 3211535)) (node (lf 125906229436549) (lf 11732696719620923932726) (lf 136904835916005) (lf 3293511))))) (node (node (node (node (node (lf 155655) (lf 3260747) (lf 155655) (lf 155655)) (lf 30239724216359) (lf 12953575611) (lf 15638257833)) (node (node (lf 9887797121271134814221) (lf 100066027552796) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 15906349229) (lf 1679437) (lf 679987)) (node (lf 47832447000599) (lf 33538661720085) (lf 52232641372183) (lf 563017031416119356)) (node (lf 14966595735) (lf 4228341787) (lf 140202699612375) (lf 3277077))) (node (node (node (lf 10000343173) (lf 3244381) (lf 10000343173) (lf 10000343173)) (lf 127004935774343) (lf 35738356260913) (lf 68726792233005)) (node (node (lf 927837190414786694) (lf 100067638165556) (lf 927837190414786694) (lf 927837190414786694)) (lf 16040468655) (lf 8707854109071898083468) (lf 1728691)) (node (lf 14429642887) (lf 34638307680279) (lf 6241869907) (lf 69827176415294)) (node (lf 53328528777233) (lf 68723570860085) (lf 15101305041) (lf 3162407))) (node (node (node (lf 11208302727) (lf 3342701) (lf 11208302727) (lf 11208302727)) (lf 468400752277356552) (lf 1613893) (lf 69826438094895)) (node (node (lf 3422740499) (lf 125357211287616) (lf 3422740499) (lf 3422740499)) (lf 11215841098488869093392) (lf 13893165199) (lf 16712130791)) (node (lf 6789122479188201341064) (lf 9076653869361651925158) (lf 68725718605853) (lf 141304358772929)) (node (lf 15101075617) (lf 106115557187765) (lf 9003056068993060733092) (lf 3309873))) (node (node (node (lf 92918464454791) (lf 1179664) (lf 92918464454791) (lf 92918464454791)) (lf 1532077) (lf 15503777927) (lf 17248936113)) (node (node (lf 29139004465157) (lf 125359358771296) (lf 29139004465157) (lf 29139004465157)) (lf 12953460881) (lf 15101206733) (lf 8523833435)) (node (lf 2213753419977885646860) (lf 106115288703129) (lf 1826911) (lf 3293443)) (node (lf 10773132750418941878276) (lf 9298023808194401697964) (lf 9076870068535266394278) (lf 3326271)))) (node (node (node (node (lf 1204359) (lf 3211601) (lf 1204359) (lf 1204359)) (lf 56627600613383) (lf 140200686117047) (lf 16712016101)) (node (node (lf 112710479126669) (lf 123155772080156) (lf 112710479126669) (lf 112710479126669)) (lf 3288719399) (lf 5436448781) (lf 2007267)) (node (lf 10256777044238822162438) (lf 522446697188851732) (lf 51682885550102) (lf 141304224768189)) (node (lf 14966513807) (lf 12685107379) (lf 14967038159) (lf 3227927))) (node (node (node (lf 13221666949) (lf 3162463) (lf 13221666949) (lf 13221666949)) (lf 819750800968704134) (lf 35738289143856) (lf 15906676941)) (node (node (lf 2951695233922430500872) (lf 123157382692916) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 16040583343) (lf 7449747535) (lf 8121131109)) (node (lf 1253401) (lf 34088551858198) (lf 8255168603) (lf 9445881521099733975230)) (node (lf 53330676293657) (lf 68723839311925) (lf 194620404039779) (lf 3309863))) (node (node (node (lf 13356032135) (lf 3285391) (lf 13356032135) (lf 13356032135)) (lf 101716705222821) (lf 15369543813) (lf 17114718439)) (node (node (lf 12013707411) (lf 1753174) (lf 12013707411) (lf 12013707411)) (lf 106114751783057) (lf 8781650092566125265038) (lf 17114783927)) (node (lf 10537361555) (lf 9076653868811560468630) (lf 68725718491165) (lf 17249050817)) (node (lf 123705863938193) (lf 139100906021045) (lf 61029808365639) (lf 3227955))) (node (node (node (lf 11342520455) (lf 136349106503696) (lf 11342520455) (lf 11342520455)) (lf 3288703013) (lf 1630405) (lf 1071986469257216176)) (node (node (lf 99516071190675) (lf 139653010145376) (lf 99516071190675) (lf 99516071190675)) (lf 3959857203) (lf 15101206673) (lf 16980599003)) (node (lf 103914386186381) (lf 106115288604825) (lf 69825498701911) (lf 3178761)) (node (lf 95119098552453) (lf 69823350956091) (lf 9076870067985174806694) (lf 3227973)))) (node (node (node (node (lf 2483101701) (lf 3342673) (lf 2483101701) (lf 2483101701)) (lf 10846928735012546469894) (lf 12819325111) (lf 15638241449)) (node (node (lf 1216014781417381894) (lf 139648446742556) (lf 1216014781417381894) (lf 1216014781417381894)) (lf 4228243495) (lf 6241755149) (lf 2023651)) (node (lf 12282175639) (lf 101716973625493) (lf 2040023) (lf 9445872513899808129212)) (node (lf 999903581619568782) (lf 12550824091) (lf 1843297) (lf 3244315))) (node (node (node (lf 2617319431) (lf 3195235) (lf 2617319431) (lf 2617319431)) (lf 26940786663461) (lf 106115691323553) (lf 15906480301)) (node (node (lf 7674638256168252850316) (lf 117659958689846) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 35737416622121) (lf 7449862223) (lf 7852564533)) (node (lf 18143619751945) (lf 105015777091751) (lf 16846135515) (lf 141304359002361)) (node (lf 10805813393) (lf 33538661785629) (lf 59930162520101) (lf 3244331))) (node (node (node (lf 22541129293831) (lf 3187075) (lf 22541129293831) (lf 22541129293831)) (lf 8560118005452542083208) (lf 56630687883271) (lf 17114718383)) (node (node (lf 7748434236364146507923) (lf 2031736) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 97318390276241) (lf 1513254010252525584) (lf 2039929)) (node (lf 1286173) (lf 136901614297269) (lf 123709890977949) (lf 17248821441)) (node (lf 29140078370853) (lf 139101174472885) (lf 495453140528414758) (lf 3244349))) (node (node (node (lf 10268778629) (lf 92369177608216) (lf 10268778629) (lf 10268778629)) (lf 7315234853) (lf 1712265) (lf 1007733)) (node (node (lf 99516071190661) (lf 139654889193596) (lf 99516071190661) (lf 99516071190661)) (lf 11289668611578937106450) (lf 6107619411) (lf 16846119099)) (node (lf 6936696433977169445004) (lf 9150418326558640242840) (lf 12913288357932669026382) (lf 3260685)) (node (lf 125905424130181) (lf 69823216705591) (lf 66527500754985) (lf 3162439)))) (node (node (node (node (lf 4630683653) (lf 3293523) (lf 4630683653) (lf 4630683653)) (lf 96218610196615) (lf 140200551833775) (lf 1941613)) (node (node (lf 13892722831) (lf 123156577386536) (lf 13892722831) (lf 13892722831)) (lf 7449600047) (lf 15906480325) (lf 2056403)) (node (lf 12282159251) (lf 9002839869819446395028) (lf 2039961) (lf 69827243532351)) (node (lf 18143888220177) (lf 35738222026805) (lf 53332622934096) (lf 3178789))) (node (node (node (lf 2617434119) (lf 3195245) (lf 2617434119) (lf 2617434119)) (lf 216195324652584968) (lf 9445602264933595545760) (lf 1135037413527748780)) (node (node (lf 1543675923) (lf 138550679928886) (lf 1543675923) (lf 1543675923)) (lf 26941055115281) (lf 14966989007) (lf 16980549861)) (node (lf 17593863946248) (lf 135802102669463) (lf 9224371956933029675162) (lf 17249067257)) (node (lf 12953329817) (lf 95507501207548606221221916) (lf 4280131071041755185188) (lf 3178801))) (node (node (node (lf 22541666164741) (lf 85771570872336) (lf 22541666164741) (lf 22541666164741)) (lf 483373) (lf 14430101703) (lf 1144045712428351662)) (node (node (lf 29139004465171) (lf 125358687682646) (lf 29139004465171) (lf 29139004465171)) (lf 11879686289) (lf 123709085573265) (lf 2056315)) (node (lf 33537050976269) (lf 101717107875993) (lf 139103322218653) (lf 3195139)) (node (lf 55528088969221) (lf 103915996946589) (lf 128108608413863) (lf 3162431))) (node (node (node (lf 11342585993) (lf 125354526933016) (lf 11342585993) (lf 11342585993)) (lf 15906250925) (lf 745551) (lf 1007699)) (node (lf 30238247673875) (lf 12550856883) (lf 14430134419) (lf 68727731888189)) (node (lf 8117414157133615890572) (lf 4228358203) (lf 140202833862871) (lf 3326223)) (node (lf 810742502202318980) (lf 11732696719620923932718) (lf 15638257893) (lf 3342663))))) (node (node (node (node (node (lf 141838207991812) (lf 3293515) (lf 141838207991812) (lf 141838207991812)) (lf 56628003282983) (lf 140200686117051) (lf 16712016103)) (node (node (lf 9887797121271134789636) (lf 105563585773596) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 15906218125) (lf 5436448837) (lf 549502932790951986)) (node (lf 47832446984211) (lf 270245118056103956) (lf 51682885648454) (lf 563017031415988284)) (node (lf 10403111055) (lf 8254906427) (lf 14967070935) (lf 3293461))) (node (node (node (lf 11074084997) (lf 3277149) (lf 11074084997) (lf 11074084997)) (lf 100617059360903) (lf 35738356260897) (lf 1639370194458083372)) (node (node (lf 44533509398541) (lf 105565196386356) (lf 44533509398541) (lf 44533509398541)) (lf 12819226791) (lf 1695823) (lf 9224480056518695862450)) (node (lf 14429905047) (lf 30239992635415) (lf 8255152219) (lf 69826371108926)) (node (lf 53330676293661) (lf 68723570860061) (lf 9445746397716005126304) (lf 3211559))) (node (node (node (lf 11208351879) (lf 3162479) (lf 11208351879) (lf 11208351879)) (lf 97318121824421) (lf 178125984538628) (lf 1648386740300070990)) (node (node (lf 5570224147) (lf 126456722931776) (lf 5570224147) (lf 5570224147)) (lf 11215908654132681342992) (lf 16040845519) (lf 16712130743)) (node (lf 1270064574820999186) (lf 9076653869361651925142) (lf 68725987057741) (lf 17249050873)) (node (lf 88521223381137) (lf 106115557187741) (lf 9003074085041038983332) (lf 3326257))) (node (node (node (lf 9731907719) (lf 117657408552976) (lf 9731907719) (lf 9731907719)) (lf 1532079) (lf 127008023109831) (lf 16040730801)) (node (node (lf 10182728842672787832836) (lf 126458870415456) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 7084346957107568115856) (lf 123709085556881) (lf 8523833403)) (node (lf 3394345040695296950284) (lf 136902151184565) (lf 53332690034775) (lf 3318163)) (node (lf 10773348923201055662084) (lf 9298023808194401632412) (lf 8781695141208057757862) (lf 3350935)))) (node (node (node (node (lf 9798992004) (lf 3244369) (lf 9798992004) (lf 9798992004)) (lf 30239724199943) (lf 12953575599) (lf 1908965)) (node (node (lf 112710479093893) (lf 125354795368476) (lf 112710479093893) (lf 112710479093893)) (lf 4228259887) (lf 6241755205) (lf 2007251)) (node (lf 10268893331) (lf 522450545680875540) (lf 9076798001593970114710) (lf 9445872513900345131228)) (node (lf 855771900466610318) (lf 12685107355) (lf 17114587351) (lf 3277079))) (node (node (node (lf 13221798021) (lf 3211615) (lf 13221798021) (lf 13221798021)) (lf 1035923583082487942) (lf 35738289143840) (lf 15906676909)) (node (node (lf 6493974569610265067656) (lf 139650057355316) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 16040452239) (lf 6375989319) (lf 8121131061)) (node (lf 18143619768341) (lf 30239925518358) (lf 6376087579) (lf 9445881521099197104318)) (node (lf 53330676293649) (lf 35738221912093) (lf 15504023779) (lf 3326247))) (node (node (node (lf 7305658333200028598407) (lf 3309935) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 101716168319113) (lf 125358017388676) (lf 16040911055)) (node (node (lf 14161191059) (lf 1835104) (lf 14161191059) (lf 14161191059)) (lf 12953460911) (lf 1712209) (lf 16577781975)) (node (lf 12550643867) (lf 106115288719541) (lf 12839366271999406604316) (lf 141304224555201)) (node (lf 123708011454621) (lf 139100906021021) (lf 56631493189671) (lf 3277107))) (node (node (node (lf 84122371432581) (lf 138548129792016) (lf 84122371432581) (lf 84122371432581)) (lf 4094042157) (lf 1712327) (lf 1153052362329948336)) (node (node (lf 99516339626131) (lf 126459138850916) (lf 99516339626131) (lf 99516339626131)) (lf 3557187603) (lf 1712273) (lf 16980598971)) (node (lf 121506572230797) (lf 136902151184553) (lf 69825498701903) (lf 3293449)) (node (lf 125905692598437) (lf 35738356211759) (lf 1908841) (lf 3260741)))) (node (node (node (node (lf 4630585349) (lf 3162451) (lf 4630585349) (lf 4630585349)) (lf 10847144907794660253702) (lf 140200551866551) (lf 2040041)) (node (node (lf 1216014783430647814) (lf 100066832859176) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 3154436111) (lf 14832771277) (lf 2023635)) (node (lf 14429659287) (lf 6936804533563976614036) (lf 1761433) (lf 9335178535360133824700)) (node (lf 999903581619536014) (lf 16845856923) (lf 53332690051153) (lf 3277083))) (node (node (node (lf 4764803079) (lf 3228003) (lf 4764803079) (lf 4764803079)) (lf 22542605918217) (lf 106115557171377) (lf 139104127590605)) (node (node (lf 7674638256168252850312) (lf 123157516910646) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 26941189333009) (lf 7449731087) (lf 16980582645)) (node (lf 144128933447761928) (lf 105015777091735) (lf 14832853147) (lf 17249067261)) (node (lf 12953329821) (lf 68723570810925) (lf 4280131071041755430980) (lf 3260715))) (node (node (node (lf 22541666164743) (lf 3219847) (lf 22541666164743) (lf 22541666164743)) (lf 8560118009301034123400) (lf 1468220762757849094) (lf 16040714415)) (node (node (lf 1220629) (lf 2064508) (lf 1220629) (lf 1220629)) (lf 11879686313) (lf 1712335) (lf 17249018101)) (node (lf 18143888236565) (lf 106115288719529) (lf 139103053766813) (lf 9482770506747171569856)) (node (lf 55528357437477) (lf 106115557073053) (lf 468430992672604198) (lf 3277117))) (node (node (node (lf 11342520453) (lf 1245208) (lf 11342520453) (lf 11342520453)) (lf 7315365933) (lf 1044949476048404616) (lf 958547)) (node (lf 99516339626117) (lf 12282405043) (lf 5839151123) (lf 2072701)) (node (lf 8117288054694580748428) (lf 9150449853405433495704) (lf 12913288357382577635406) (lf 3326221)) (node (lf 99517413499013) (lf 69823216672815) (lf 66527500738601) (lf 3211591)))) (node (node (node (node (lf 4630814725) (lf 3342675) (lf 4630814725) (lf 4630814725)) (lf 127005338443943) (lf 17114325175) (lf 68726792429645)) (node (node (lf 11745222791) (lf 125355600674856) (lf 11745222791) (lf 11745222791)) (lf 4058562945784431820814) (lf 13758931085) (lf 2056371)) (node (lf 14429642899) (lf 9002857884217955877012) (lf 136354475983000) (lf 69826438225983)) (node (lf 35736342732825) (lf 35738222026781) (lf 53332622934048) (lf 3195173))) (node (node (node (lf 4764917767) (lf 3244397) (lf 4764917767) (lf 4764917767)) (lf 468400752277372964) (lf 9445602264933595480224) (lf 1957999)) (node (node (lf 3422724115) (lf 139650191573046) (lf 3422724115) (lf 3422724115)) (lf 35737416605713) (lf 16040730831) (lf 16980549813)) (node (lf 17593863929864) (lf 100617327796375) (lf 1810525) (lf 141304358969537)) (node (lf 15100813465) (lf 95509714830349899919622172) (lf 9003074085041039229124) (lf 3211569))) (node (node (node (lf 22541666230281) (lf 98965710602256) (lf 22541666230281) (lf 22541666230281)) (lf 483375) (lf 15503843527) (lf 17248936173)) (node (node (lf 15944596496389) (lf 126458199326806) (lf 15944596496389) (lf 15944596496389)) (lf 106114751733905) (lf 14027448465) (lf 8523849851)) (node (lf 51129237020685) (lf 136901614297257) (lf 139103053652125) (lf 3227907)) (node (lf 55528894341157) (lf 139100905971885) (lf 127008828350631) (lf 3211583))) (node (node (node (lf 11342651529) (lf 126454038577176) (lf 11342651529) (lf 11342651529)) (lf 12684992677) (lf 181425459019852) (lf 1007667)) (node (lf 47830433718291) (lf 12282388627) (lf 14698569875) (lf 68727329366109)) (node (lf 10805797015) (lf 4094124083) (lf 140202833862863) (lf 3178773)) (node (lf 1026915284316102788) (lf 11732696719620923899950) (lf 128108608659625) (lf 3162443))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xd0e1a186990695 0xc5e18b86910641 0xd2e07b81f707ba 0xc5a47bc2f7068d) (w 0x1c9247cc0f703e2 0x104413448fb8dbe 0x19f43924407880e 0x1c64345871491fb)) (q (w 0xf4c1b2831a8e2b 0x175c341832e8e33 0x24062a3859e91ff 0x240e02b805d000d) (w 0x170e2e1868d0b8d 0x9841fb82050655 0x1d843ce87b503ce 0x1c3ac875f0eb6))) (q (q (w 0x241615780a48b8f 0x241e34c86a30bc9 0x242634b869d0e51 0x1422485c67f0659) (w 0xbac196490d8d0a 0x244636f8706921f 0x244e0a680ef02e9 0x43e0878113001d)) (q (w 0x1eaa48ac0e10615 0x18ac46847ab909a 0x1a4c387491791ae 0x101420782689233) (w 0x24762d585d29237 0x21dc48fc51d11a9 0x1bac39d87129243 0x249642b88009247)))) (q (q (q (w 0x2106413884d1081 0x248a493c6eb0e25 0x9a2494c3d50d7e 0x146c467492b8842) (w 0x24be231804e925b 0xd0a498c4130e59 0x107c1a34933883e 0x18ac2df49358d9a)) (q (w 0x24e633e8720926f 0x1bac388493b8a0e 0x24fe1f88724927b 0x42a4a0c739124d) (w 0x6cc0c749438f16 0x251e34c831a928b 0xa5e14d82970655 0xc3214dc2e10885))) (q (q (w 0x19e4183494985d6 0x18ac38a4307861e 0x19e63b38790861f 0x22a23b3c6b711a9) (w 0x20cc40347918d7e 0x252e130847f0f72 0x24ea4a6c2fb0635 0x10ea259c4b3096e)) (q (w 0x118c00744b785c2 0x24ee1ea871288c7 0x104c220494f8d7e 0xe6c3894951837a) (w 0x59c0b289538a7e 0x9843b587ba92ab 0x255e36683468f77 0x1c4a4acc6830b75))))) (q (q (q (q (w 0x9a24adc3e10d7e 0xfa4218495d8dde 0x1e36429878c92bf 0x22a24a4c6af1291) (w 0x258e444896181e6 0x42c3c9c76b0f25 0x259e13c826892cb 0x157c4b4c6310e29)) (q (w 0x25b617f800e92d7 0xd0a4b7c3e10635 0x105c13449718436 0x1b0c39a86da92e7) (w 0x25de170825892eb 0x1c924bcc61d0e29 0x18ac334497b8dca 0x1ee63dc826092fb))) (q (q (w 0xd224bfc55d12b5 0x88c368846512da 0x2606348870e92db 0x14224c1c2e10881) (w 0x1b4c1a4498591fa 0x964141866a930f 0x1afc4b749898c36 0xb8412b496f85ee)) (q (w 0x1c1a4c6c61b1317 0x1acc4c7c54b0772 0x14d629a86a69323 0x23024c9c3f10655) (w 0x1cf446c49958ea6 0x26661608864932f 0x1a9a2c9c5390b25 0x2494424499b8dea)))) (q (q (q (w 0xfcc4cec64908fe 0x264c33f893e933f 0x1bac39449a18ada 0x2696429875e9347) (w 0x9a24d3c0070f6a 0x200a4d4c3cd07be 0x269623f8007134a 0xc224d5c48f0b39)) (q (w 0x15b428349ad85d6 0x5442ab853c935f 0x26ce31b85be9363 0x9a24dac2eb0655) (w 0x1da21e7c3cf07c6 0xbec06a47698ed6 0x1dc442a87fe8ed7 0x9a24dbc08708fe))) (q (q (w 0xc6c20a89b984fe 0x26ee17b88f7063a 0x1a9a4dec0ef001d 0x3bc4a649bf85fa) (w 0x27060ed823e929b 0x25ba4e1c2fd04d1 0xfc44da49c581ee 0x2726201843c938f)) (q (w 0x19ac25d86350905 0x18d433444bb8ce2 0x19c413e86689397 0x273e1d6842e939b) (w 0x274633489cd0c79 0x12ea4e9c1ad139d 0x1bc413486db0496 0x2756026822d0d16)))))) (q (q (q (q (q (w 0x120a4ebc46f0ce1 0x162423782691396 0x10644ea87290982 0x92c11649cb854e) (w 0x1a2c36d89d70542 0x272e02689cb0e56 0x275c13e846f0cd1 0x1cac37989d584d2)) (q (w 0x276420b89d493b3 0x177436289cb0452 0x1bcc13449cb8bc2 0x27661d6843293ab) (w 0x15b44edc1050a19 0x277e15089d693bb 0x1341ad89e1845a 0x278602689e093c7))) (q (q (w 0x275c4f2c2b30865 0x177445489e7875a 0xd5446081ad0bc2 0x17742f089e313c2) (w 0x278e12589d693c3 0x21dc2ee85e113c2 0x17740d689e693c3 0xf5c48d49e78bc2)) (q (w 0x27a60db84430882 0x9a448d83c70879 0x22240db89e905a6 0x264636f821f1322) (w 0x8f402f82e510c9 0x4f211ec2b303b6 0x80c11e49eb81f6 0x17844c889d71132)))) (q (q (q (w 0x1ae446889e71182 0x1b1436d86bb1152 0x21dc4f088d90bba 0x1d7c003423d9396) (w 0x1ae42df49918ec2 0xa9c150843a9397 0xa9c150843e93af 0x19c424c863c93c3)) (q (w 0x53c0c949e78cd6 0x27be02f813c93db 0x1c0a4f8c7bb10a1 0x270c1a349f38922) (w 0xc624fbc22913eb 0x269c13049f985ee 0x27ee0fc89f8934f 0xcaa3dac7b504c1))) (q (q (w 0x19ec2db49fd8d06 0x200e401847e93ff 0x9a21e2c3c504d1 0x26fa500c3dd0796) (w 0x92c134822d0dde 0x92e33889cd0542 0x27e2501c27f0635 0x1d7c4814a0586aa)) (q (w 0xd5447b475f8ec2 0x240e31c85c08ec3 0x281e0d681a1110d 0x1a504c67f0e49) (w 0x26f23acc75b0eb2 0x2804502831b0056 0x167a3adc2f706aa 0x3ec28649bd8342))))) (q (q (q (q (w 0x1bc42c487329417 0x1d6e114875a941b 0xe62507c1010279 0x1bac3954a1185fa) (w 0x285623088cc9427 0x277e2ee85e113bd 0xa7432483ed13e1 0x26ba50bc7210e4a)) (q (w 0x11bc46c824b09e6 0xcd450985df08a2 0x1b6c02689df045a 0x1b142f086b70bba) (w 0x1b1436d85e113c6 0x92e50a86b70bba 0x92a279c2eb065d 0x1a14197424b8e8e))) (q (q (w 0x1a1428545dd8a16 0x277e2b6859e8bbf 0x152c0d6873d11b2 0x235c43b823d142a) (w 0x268450a49e38496 0x8f4101873d11b2 0x1d6c459824b11ae 0x13435d89e31112)) (q (w 0x92c46b823d132a 0x265e4ee89968eb7 0x4fa4d0c41f0e65 0x12b42d049e381c6) (w 0x1c844ec82bb142e 0x1d4c46081ad0b92 0x15b439e88d90dbe 0x88c44c873d11b2)))) (q (q (q (w 0x21dc22889971166 0x235c11e875b1152 0x2d211eca150496 0x19fc383424b8116) (w 0xb7405a475b8616 0x226c2b688a2932f 0x28660a680d4942b 0x8f250dc4190e65)) (q (w 0x1d1c338423d8a3a 0x20cc40984d4943b 0xe5c1ca86a6943f 0x11fc492882e872b) (w 0xe3c1f249258aee 0x286e3798a1a87cb 0x10ca510c2a90149 0x19f42834a238582))) (q (q (w 0xf161e883c4944b 0x169a513c519119d 0x289a514c53f0336 0xd5436d4a2b847a) (w 0x1a0c2dc4a2d8d76 0x12643354a2f861a 0x1a042e944998ce2 0x32c07c4a318a16)) (q (w 0x1a7c13c83189467 0x2da51ac27d0e22 0x16bc2f44a378136 0x5f251cc6c50bf6) (w 0x1aec4544a3b8116 0x19bc2ed8672947b 0xf1c1eb82688bb7 0x29062c1872c947f))))))) (q (q (q (q (q (q (w 0x20343f5c8570fd5 0xbe40ff83189487 0x1341a44a4584ca 0x190c4a54a478096) (w 0x1a042eb4a498c82 0x29362d785e49497 0x28fa527c2cf0881 0x294622084430812)) (q (w 0xb3c1348a3f1391 0x246a4e4ca5105b6 0x294621e844305b6 0x294e31f84510bd9) (w 0x10f422182d91235 0x295e04d82b094ab 0x100c20482db04d1 0xd1252cc43d0886))) (q (q (w 0x1aac4884a5b8452 0x292e525850a94bb 0xd1252fc14f0731 0xc5a530c6cd081a) (w 0x235a531c025004e 0x18ac3884a658d56 0x259e151896694cf 0x110c18d832105f2)) (q (w 0x29a634d872a8643 0x29ae34686a30631 0x1da40034a6d8b82 0x29be36785e88ed3) (w 0xd22538c2cf0789 0x8ac1a44a73808a 0x110420483c494eb 0x26c0cb4a778886)))) (q (q (q (w 0x29ee04c80b694f3 0xc724b9c41d12e5 0x1caa53ec6c103f6 0xaac1a24a7f8c7e) (w 0x1bac20e872b1503 0xa9c1a44a838d9a 0x9a4542c2f711ee 0x1752543c6930dde)) (q (w 0x1b4452d4a898b56 0x2a3636888f69517 0xd0a501ca030639 0x65a547c20307d2) (w 0xaa620d83430552 0x23da548c2a10685 0x13c405c4a9392e6 0x2a5e2d585d6952b))) (q (q (w 0x2a4a4ddca851375 0x1b3447b4a938d9a 0x2742664a99881a 0xbdc54189a89537) (w 0x2a764ea872a9507 0x2a7e0228047015d 0x2a860e2891b0881 0x36006800901f1)) (q (w 0x16fa551c0490689 0x9a2552c62d0892 0x1caa553c3d90792 0x16bc2f14aa98d3e) (w 0x102454884409557 0x2ab620583429523 0x2752557c6df0e45 0x2ac6398872d0caa))))) (q (q (q (q (w 0x2ace17b81151269 0x193450d892b1561 0x29c452c4ab58d92 0xb6c2214a7794ee) (w 0x10643964ab787a2 0x10f255cc9d504d2 0x1cc2190c3d50642 0x7fa397c72f0d26)) (q (w 0x2412398c0290502 0x11c51049058996 0x281635d8a049443 0x28b23b0c6c70ec1) (w 0xd3c54c4a2d8d8e 0x2ace1a98ab29533 0x240a38cc0f30e31 0xf7c51a49038d7a))) (q (q (w 0x262616b8988946b 0x29524fbc6d113ed 0x15cc2594a558382 0x1d963b280068967) (w 0x1a3aec75d000d 0x1ec413040078ec6 0x1ec63d982608ec7 0xbd2130c7b704c1)) (q (w 0x1f3c17a47b38f9a 0x1f2e3e582f48f6f 0x11fa17ac7c905e9 0x200423f47c98ffe) (w 0x1f3e402847e8f9b 0x11fa3ffc80708fd 0x207427c447f9012 0x201640c84f89003)))) (q (q (q (w 0x13e2403c81b09f1 0x205c27c4809903e 0x205e41b85ac89f3 0x16b240cc8390b59) (w 0x216437445ad906a 0x1f7642a87dc8dd3 0x1e223bcc8550ef1 0x21543d2478990aa)) (q (w 0x1fd642a87f48f4b 0x211a40dc8551059 0x21543b1481d90aa 0xbd642a82f48ec7) (w 0x13e23e4c8550f91 0x215c3b944f990aa 0x1e0642b87808ee7 0x1f4a3cfc8570f3d))) (q (q (w 0x215c41147d390ae 0x208e42b883c903f 0x1ec23aec8570eb9 0x215c3e547b190ae) (w 0x1f3642b87cc8f97 0x1e0a2d6c8570b59 0x214c3d0478390a6 0x1ea642987a88f43)) (q (w 0x1fe23f6c8530fd9 0x214c3d947f990a6 0x201642988048f67 0x1fba40bc853102d) (w 0x21343ba47ef909a 0x1f0e42687c28eeb 0x1a408c84d1021 0x21341304007909a)))))) (q (q (q (q (q (w 0x1f3e42687ce84c3 0x1e1a3b7c8330edd 0x20cc3cc47879066 0x1fc641987f08f33) (w 0x204a3fdc8330ff5 0x20cc41448139066 0x20b641988309053 0x1ffa3b2c8330ec9)) (q (w 0x20cc40047ff9066 0x1f963f387e49003 0x1eba3bec7e70ef9 0x1f9c3ed47af8fce) (w 0x1dde3f387768fb7 0x1f1a3cdc7e70f35 0x1afc51a47c78fce 0x20c64fb83428fcf))) (q (q (w 0xc22419c1db145d 0x269a41ac1db12b2 0x76441bc2ef05da 0x7fa41cc3070616) (w 0x20f618e8a03004e 0x17a241ac6b51069 0x213611188478da2 0x214e31684e50cd1)) (q (w 0x1bcc50183e70635 0xbac18548558d3e 0x21664b9895690af 0x23424acc3ab0865) (w 0x12444a549f78d5a 0x16e42dd8271145f 0x2aee0f8831c946b 0x110242ac68b10a9)))) (q (q (q (w 0x10242204abd8822 0x2b0631f8722957f 0xbe4561c02b0631 0xa8c1348a45948a) (w 0xc84221843d0fce 0xc5c398817c8643 0x16e433d87028fcf 0x9f44ae4ac58d62)) (q (w 0x269a13ec7150e26 0x1cb24aec207041a 0x1afc1904ac78dd6 0xa0c0ff432187aa) (w 0x1a7c18c831b0056 0x8fa015c7150e26 0xc6a564c1d30406 0x9a2522c2f9148a))) (q (q (w 0x2642166c2d9059a 0xfa421c42d981fa 0x8fc0eb87b89597 0x2b361fb832907ea) (w 0x4fa4bdc56912f5 0x82c5444acf81be 0x2b4e17c8a5e95a3 0x10fc1668ad58dde)) (q (w 0x4f4194824295af 0x2b6e07e89a495b3 0x1c9429f86dd0e25 0x13ec4d84add8b3a) (w 0x3524d8c6ed0b0e 0x53417d84fd023e 0xb34430411f81de 0x3f43b28acc859b))))) (q (q (q (q (w 0x2b6409c805d00ae 0x434003878e959b 0x21840e5888495bf 0x2b8e080876895c3) (w 0x3f4572c2f30659 0x2ba6205834695cf 0x1b4c17b834f024e 0x2bb610287b495d7)) (q (w 0xd3c1668ad51109 0x6840d5843d087e 0x15a42cf4ad58336 0x1b2c2c78ac695df) (w 0x2bce3658ac695e3 0xfee1fd825f07fd 0xffe2058413117d 0xcb257ac34f13f1))) (q (q (w 0x1bbc3894af78d0a 0x2bee13087d695f3 0x2640cb4afd8782 0x2c062098af295ff) (w 0x2bba581c0070f09 0x9e40ff4aef8a86 0x16e40ee8446960b 0x19ec583c6ad0b6e)) (q (w 0x2c2e06c81669613 0x2c3607e80d90271 0xfbc56c875f0f69 0x10cc1d7843107d6) (w 0x9dc57e475f961a 0x2c4610585d6961f 0x1d92589c4a10e25 0x19fc1954b1581b2)))) (q (q (q (w 0x2c66104832e962f 0x2e258dc18b0169 0x10fa58ec08900e2 0x1cec5634b1f8e76) (w 0x281c58f88949643 0x29ea58fc1a10336 0x104c58f4b2380ce 0x2c7e0d08a07112a)) (q (w 0x1cec592c413087d 0x2ca61a78438964f 0x264595c08b015d 0x2cbe1a78346965b) (w 0x6845038aeb1109 0x2ca62058b28940f 0x2cc60e08aeb10c1 0xcbc16cc10105b1))) (q (q (w 0xbcc074813a9667 0x9040ee8b33064a 0x37c57143258f06 0x2b8e09f8b0d027a) (w 0x2cd63b187d10779 0xc941954b378702 0x16e411d82350f6a 0x2ce633f867b0dc6)) (q (w 0x2cee1fe82610fc1 0x2cdc3814b3d86fa 0x1b844924b378e16 0x1c8a59fca5d0e0e) (w 0x1ffc49287b906fa 0x16f402e84469683 0x1b8c3834b43848a 0x1cca5a3c3a7168b)))))))) (q (q (q (q (q (q (q (w 0xa4c3914b498d96 0xa4c3934b4b851e 0x22c54f4b4d851e 0x19c04c8125125e) (w 0x2c7456b800f1236 0xf84438874d09de 0x1cec49e492f823e 0x2d3e36e8ac095af)) (q (w 0x2c8c0074b5187d2 0x2d4e08f84ef163a 0x19bc5aac6331235 0x24ba5abc4ef0e9a) (w 0x19ba497c3e1164e 0x101c5794b278c7e 0x2d663a68ad70c66 0xc5c18f82f706ed))) (q (q (w 0x4f401e824096b7 0x2d4c4374b5d80ae 0x66c0d081ab1126 0x18a441187be96bf) (w 0x9c42458b61858e 0x1f2441d862896c7 0x2d9e02e824096cb 0x21941f48b4f16ad)) (q (w 0x1afc3a6843f0e22 0x19ba497c92f07aa 0x13bc21f871116a2 0x24bc58f885d0e9a) (w 0x1afc0d581a10336 0x246c21f492f87aa 0x2d463a68b1f8c66 0x2d444974b5787aa)))) (q (q (q (w 0x2302497c19b07aa 0x2d7c4978b51835a 0x2d7e1388b64925f 0xa3c1468b171695) (w 0x2c963a18b24962f 0x16ac5b4c6490e41 0x1d8c3de4b6b8cf6 0x16f25b7c2c716db)) (q (w 0xacc4974b71803a 0x1c445a7866e925f 0x10fc1f4891b0c66 0x1f244054b4f8e9a) (w 0xfd41954b7389aa 0x1a0c136823516de 0x2dd624385b70b7a 0x16f434182350655))) (q (q (w 0xacc5a74b778b6e 0xfd45b74b79899e 0x2d8c5ba8b7296f7 0x1ab45bc8b31162e) (w 0x15a41ea84230d7e 0x9c43144b758956 0xf5459288d896f3 0x1d345804b7d8566)) (q (w 0x15945be81c110e2 0x1da43f94b7596ea 0x745bfc44716fb 0x16f40ee89a49703) (w 0x2f40808b651702 0xbdc1a7831a9707 0x2e0e2b48b82970b 0x1afc30e8ad711b1))))) (q (q (q (q (w 0x5a40744ad787aa 0x24943ac852f0efe 0x16f45bb81dd167a 0x4045c18ad71702) (w 0x35c05e8b851166 0xadc269813f027a 0x2dd402f80a7057a 0x1ab4180842307aa)) (q (w 0x1afc2d1859f0956 0x8a420d8a56814f 0x234c134865102d3 0x2dec5bb4a5790ca) (w 0xf3452b88b31326 0x4fc06b8b5b07be 0x9b411d82351696 0x1a0c33d85ab03a6))) (q (q (w 0x121c24585b70b7a 0xacc119812d16e6 0x230256bc6bf0d5a 0x15a456b8b758582) (w 0x1cdc4d14ad78956 0x22fc367864d16ef 0x107c5634b7b9172 0x1b4c46c87371707)) (q (w 0x2e262d58b7b170f 0x1fac4118b79160e 0x12ac2b284d5101a 0x122c5c485b69717) (w 0x15943568b8b090e 0x4f411c832e9713 0x2e3600e813e9717 0x1d740ee805d0b7a)))) (q (q (q (w 0x1a0c5c580fd0202 0x1fac4118b79160e 0x2e3e35684d5101a 0x2e463ae882f0aed) (w 0x7745c580fd0202 0x122c2db85bd0d06 0x2e245c7847b090e 0x2b5c5ba84ab0d5a)) (q (w 0x24bc2cf85a3014e 0x1afc5988b4e814f 0x2d6445f492f87aa 0x4343c9847e95af) (w 0x8a44d4479396ba 0x2d6639b8af2969f 0x2e261c187b30f69 0x26a25a7cb4f11e5))) (q (q (w 0x2b444634b938556 0x1b2c4d1863f0c9a 0x1c8a5cac8cb0e6e 0x2e663738b978c92) (w 0x103421d83d11561 0x175a5cdc743069e 0x29c46b4b9d8d06 0xb1c3e3847e814f)) (q (w 0x1c0c5a5826f0c3e 0x1b7c52e85690ade 0x2c9445f4b9f8d5a 0xffc1e98439069e) (w 0x2e8e04c800e9743 0x47c0cb84ef163a 0x232c4588127083e 0x66c5038ba110c6)))))) (q (q (q (q (q (w 0xcc25d2c1ab035a 0x26425d3c28f051a 0x4cc09781010042 0xcb404285b30b6a) (w 0x1f041bf87730d0e 0xb1c5b78ae70f7e 0x902010c271167a 0x4cc080800703ba)) (q (w 0xef457383310fae 0x8412f828f051a 0x249459f86e10a56 0x21635682710c3e) (w 0x8d42d9c28f0655 0x2b14137867f1672 0x13e259cc70b0e06 0x1c1c0108b3d15ce))) (q (q (w 0xb1c5b787bd0dc6 0x1f52010c61f04e2 0x1c1c0ee83bd1322 0x4cc080867f0482) (w 0xa3457383310656 0x845d4c25f051e 0x2ce4138808508fa 0x6ac5cf8ba50d5a)) (q (w 0xacc18081a1035a 0x12ac5b940858aca 0x1c0c30f85690b46 0x3a259cc6ad0dbe) (w 0x434000894b074e 0x1f243e7877f0f1e 0x17c09f813d017a 0x168c25583011672)))) (q (q (q (w 0x29741378b4b0ad2 0x1ab436f87030c3e 0x1d5c59387228003 0x1bdc1598423084a) (w 0x1a1a3c7c6df0e36 0x2ce63248b278b56 0x213c4a58b4105e2 0x2f43e788070ffe)) (q (w 0x2e7c02f813f027a 0x187430f80010f1e 0x15a43818b4b04de 0x1ab42ca86df14ba) (w 0x62d184ab099e 0x18843c7c26f0e15 0x2e7e1d08b449683 0x204c381861f09a9))) (q (q (w 0xb1c5b787c50dc6 0x168c25586ad1682 0x20343e586869757 0x90405e85b509aa) (w 0x1f2e180813f027a 0x1d740418b0b0779 0x135440687730fa6 0x13523b9c05d00ae)) (q (w 0x7740808991101e 0x4f412087cb01fa 0x14ac29787030ee6 0xc044928b3f0dc2) (w 0x2c923b9c4ab0d5a 0x1dcc2d147cb8382 0x121c4ff87028ee7 0xa343b94b0b8c3e))))) (q (q (q (q (w 0x2c2c5a08bab04be 0x1dce35680850b46 0x2c2c2558a1f0f71 0x287e3568b9f0b46) (w 0x287a521ca4309a9 0x2145a08773056a 0x16d434347738d5a 0x2c0e58180e8943f)) (q (w 0x2364592c1b71649 0x1c1c1cd8bab9112 0x2eb635686e3168e 0x4045ae87b7143d) (w 0x1c0c1de80df1322 0x15dc370852b167e 0x9843da882d0fa2 0xc045d687b90ec6))) (q (q (w 0x4f45ba80bd0d5a 0x17c16082b7027e 0x12ac0008b0b0ee6 0x2d0415980850b46) (w 0x2dba000c6ad014e 0x297447d8b4d06fa 0xade2c788ca810b 0x66c5038ba51742)) (q (w 0x74c5ad4773835a 0x135423e80208f6f 0xb1c59b87c51026 0x2d045d440219682) (w 0x6ac0d681a10042 0x6ac04287731616 0x42cf859d035a 0xacc18080a71682)))) (q (q (q (w 0x2dec45e40018d5a 0x21601f85d68043 0x29e149828d1511 0xbc43ae81011715) (w 0x1f161638b6f0f7e 0x16e2416cb951191 0x2d063568b378b56 0x2dd61a783c5062d)) (q (w 0x2dee25784b50ba5 0x1da25c6c05d1719 0x77409f813d017a 0xf4c4494b958476) (w 0xf545c2489387aa 0xf40424ba58d7e 0x1b2c2c7872c810b 0x232c45886eb083e))) (q (q (w 0x224c5d54ba99192 0x16e25d6c1a11182 0x2e9c11d868316c6 0x111a5d7c13d1716) (w 0x122c5bc4bb1890e 0x1fcc5d885bd1767 0x2ed64c88769107e 0x29ba5dbc58f11e9)) (q (w 0x29be479860308c2 0x16da5dcc64d0ce1 0x7745b84bbb8b56 0x1d645ca8b6696e3) (w 0xc7a5b3c83b108a 0x2dd446486bf1352 0x1fac5d84b7585ee 0x1afc1ea89f8977b))))))) (q (q (q (q (q (q (w 0x35c5ba4bbf869e 0x2a6447a4bc1827e 0x11ec26a4bc3977e 0x10745094bc588fa) (w 0x2f0c46488cb0caa 0x162c241441d96ea 0x24f456b85330942 0x22fc35f83d51246)) (q (w 0x10ea250c8bd1162 0x1d344584b75881a 0x15240744bc7917a 0xb1c3df87810f9a) (w 0x4f409f828b017a 0x9b411d81dd1782 0x2d923c0c30103a6 0x28d42dc825d0926))) (q (q (w 0x123c24985bc9793 0x2f3606c85509797 0x192412e83f90e45 0x1f1c4278b4b058e) (w 0x11fc3ff867b0fc2 0x2d7c5a085b90f9e 0x166435687811796 0x26da3c0c56f0a46)) (q (w 0xe4055849502be 0x1f1e05e81dd15be 0x2f43e38bcb0f25 0x17c15e813d027e) (w 0x165c291856f0f02 0x13e215ec6ad0b32 0x15423c0c5250182 0x16ac324847908fa)))) (q (q (q (w 0x207409d87810d0e 0x2a7c04582688f27 0x2d6c07b800f044e 0x218c35f83e1023e) (w 0x23dc1a6834f1192 0xfa41c1879301f6 0x1b9c40f87250e42 0x2dbc3df87bd06f6)) (q (w 0x74c136823b058e 0x1b4c1598233025a 0x2d82113cb4d05ee 0x49c1a6479384e2) (w 0x207e17b87c78da6 0x1efc1c280c90eb9 0x111a1c2c2c716de 0xfe43ef88638fd6))) (q (q (w 0x4d4099838504ba 0x80c120805d00ae 0x1a0439283e9103e 0x16e42de86830cf6) (w 0x281c1138bcb0f26 0x2d340cd81a10356 0x2e242568b38826b 0x20743c087250e42)) (q (w 0x4fc3de86e7017a 0x8ec1638b6f027a 0x89e5a6830104da 0x12b43248bbd1091) (w 0x16f433d8b8d0e42 0x2d8c1138b410b72 0x89e2d08b4d0d5a 0x2f04542834f1181))))) (q (q (q (q (w 0x17c09e80fb0da6 0x1c9433d8bc8870b 0x80c1a683e912f6 0x3ec1c281d30482) (w 0x89c02f84d1027a 0xaf45a681350b42 0x1ab45e386d305ee 0x3f43ae481f8002)) (q (w 0x4f43df89b78202 0x9b411d81dd058e 0x2e3456d8b8a9673 0x2d7c2dc85bd0d06) (w 0x21a56dcb5d1796 0x25c055849502be 0x1d743ac877b0ee2 0x4f409f810101fa))) (q (q (w 0x9b411d81dd1672 0x165c291856f15b6 0xc94198415f8b32 0xb1c3e082350476) (w 0xb1c3df89b704da 0x2122192c26d03ba 0x111a24ac64910c6 0x11f42a888270fde)) (q (w 0x8e409d8b71092a 0xca41204495865e 0x1c9439084950266 0x16e42de86830cf6) (w 0xc945e587931682 0x2c5c35681a10356 0x212c25686488267 0x19ec5c689910e42)))) (q (q (q (w 0x16e42de8b5d01fa 0x2d8c59c8baf1682 0x2c1a192cb170d5a 0x1fcc4288bb316d6) (w 0x122411a8b9516ce 0x2b6c194897a892b 0x3f424ac4950482 0x17c268813d0202)) (q (w 0x57c09985a1064a 0x1ab4180881f162e 0xfa456a47718002 0x22c435f83d515ba) (w 0xc040998135117a 0x16642cd87710d5a 0x2c7c38a41338002 0x22f445883d51662))) (q (q (w 0x4d629f82b3057a 0x2d720afcb1702bd 0x2dc418f8adf03a6 0x35c05e861d0d3e) (w 0x4f409f87150e26 0x22c402f86bf07aa 0x57c15e8135117a 0x89a09ac53f0d5a)) (q (w 0x1c4a0afc5a1064a 0xaf618f82278d3e 0x22c4192c6bf07aa 0x4fc06b8385117a) (w 0x2dc45da438580be 0x20ec3c4810c8f27 0x74c5ae87931766 0x4fc05e853f070a)))))) (q (q (q (q (q (w 0x12521c2c05f027a 0x4fc05e83850202 0x57c02f84d1027a 0x1ab409a8b4d0b42) (w 0x4ce09987710002 0x3a209ac49316bd 0x252c13085490f0a 0x2d6c1cd842f07da)) (q (w 0x4f409f80d7017a 0x4b40e9823b03ba 0x6b421182330602 0x148c35f82bb056a) (w 0x21245cb415f8ade 0x19ec4a587cd07da 0x1ab45e585b91682 0x15bc09a815f070b))) (q (q (w 0xaec15a80010a46 0x1eec422415f8266 0x3a23b8cb79092b 0x19ec39047938a86) (w 0x1e4c4a584ad160e 0x9843dd87850fe6 0xe6c21783ed0ee2 0x4fc06b80bd16b6)) (q (w 0x74c11d81dd027a 0x108c1198301025a 0x168424482bb056a 0xfb44bd47c1835a) (w 0x285a09ac771026a 0x4d42dc8b410cf6 0x1dc42dc41358d5a 0x1c9c39083ed0cf6)))) (q (q (q (w 0x12243568135095a 0x1afc0af85a10f82 0xaec15a81ad0002 0x1b9c39241338266) (w 0x235a0afc3ed026b 0x1d3446541338266 0x148c49247c18e6e 0x1efc4db832e903f)) (q (w 0x218e5b782c705e2 0x23d222dc45b0971 0x26de3e088c90e86 0x285e09982b31759) (w 0x1bac38983131505 0x2f0c46488cb0d7e 0x26dc25086d3083a 0x11fc2a48b028627))) (q (q (w 0x1da400387850f26 0x4f409f80fd0202 0x14fc4f58312883b 0xaf635f82bc8627) (w 0x23c45db864d0e5d 0xadc416479391ea 0x1cbc31f8ad0856f 0x23d45db84130f26)) (q (w 0x4fc06b82b7064a 0x14fc0e9823b0626 0x20942a842b7936e 0x2e0422380d90fda) (w 0x235c5d288c08627 0x26dc250813901ae 0x2ea41ff8b2e864b 0x128407d82f70da6))))) (q (q (q (q (w 0x16ea192c325136e 0x4e434182f31702 0xffe5e58b5d1716 0x21141c487db0785) (w 0x149c1388b790ee2 0x2b6c5b880df0a52 0xa3409f8bcb083a 0xffc12083270652)) (q (w 0x2e042de43278d5a 0x2d744c8883f16f2 0x4fc1ff80fd1796 0x2de442085508787) (w 0x11f41e18b7101be 0x2f2c180813f064e 0x9743e243278d5a 0x1a0c195828f07fa))) (q (q (w 0x2d9c3f08b790b72 0x17402f8239000e 0x2f2c1ff80fd064e 0x285c15b832516ba) (w 0xade00081330d5a 0x180c192c4ef0cd9 0x23d443788f10c9a 0xf0e23085e2864f)) (q (w 0x235a20ec64d0c06 0x212294c021170e 0x107c3c947c58b56 0x1cdc45f47db91ea) (w 0x2e4c2c78732904b 0x1b4c17b834d169e 0x1c3421783e9104a 0x108c35f8b5b0736)))) (q (q (q (w 0x22fc2c78020904b 0x2d3c5c98a12905b 0xe6c21783e9069a 0x1b4c3ed82f7057a) (w 0x3ec56f87c5105a 0x20945db8528857b 0x35c07d8adf0f8a 0x8cc09682bd017a)) (q (w 0x74c09980010a7e 0x4fc05e80d703ba 0xadc0d6823b027a 0x14a65e5881e857b) (w 0x208c2238b790b79 0x168426a880d0fd6 0x1ab4294cbcb0a52 0x2f323edc13d00ba))) (q (q (w 0x2de44218b671052 0x1f6c23e83130b7a 0x4f409c805d0472 0x1f6e3568bcb16ba) (w 0x2de440fcb410431 0x1da43ae88450f4e 0x208e120813f017a 0x180c23084ef08ed)) (q (w 0x592412c8f310e2 0x20a40418551073e 0x1dc442288430eee 0x16a42dc416596f2) (w 0x180c230861d0bc6 0x23d447883270c9a 0xacc01086d3170e 0x15942578a970043))))))))) (q (q (q (q (q (q (q (q (w 0x163c41243278d5a 0x840b285bd088a 0x2a5c56f80c31796 0x11f419385a10952) (w 0x14411c81310a52 0x2f2c5ae82bb1046 0xb0415a87db0d5a 0x1e9410c4021835a)) (q (w 0x16ec5bc85ab1076 0x1745c682410b7a 0xaf45ae8bcb0042 0x6b409980010d5a) (w 0x1ed2010c2b7056a 0xe6c217816587d6 0x40406b8991062e 0x77409e813f01fa))) (q (q (w 0xaec15a81d30476 0x2de45bf85bc857b 0xc9e5e58769108a 0x11f42918b8f0b41) (w 0x2de442188290aa2 0x2e3409f85bd01be 0x1f6c07e832700ba 0xddc15e8b5d1796)) (q (w 0x8cc09680210646 0x108c09980010d5a 0x8615b82c1035a 0x13e43c080c70275) (w 0xdf438285b50d0e 0x23ec3de8b6f0706 0x1ab40d58599058e 0x9b436f8b4b0a82)))) (q (q (q (w 0x165c2688b688267 0x1f0c04382c70156 0x1dfc3c2881d0eea 0x2c0c07480390f8a) (w 0x4cc09e813f017a 0x151c136823b03ba 0x4ce36f8b4b0a96 0xf4c21c834f1165)) (q (w 0x281c47d83e91182 0xade159819b0b32 0x8643d686790219 0x2e3415ec5bb0b56) (w 0x4f409f80bd1606 0x1b7c5a586ad0482 0x12b4390432796ba 0x1c12294c56f0b42))) (q (q (w 0x23ea2cbc62104de 0x166415b8b6f07ea 0xade36f8b4b0356 0xc9c1058329172d) (w 0xb1c02f8241027a 0x1f243e687bd1092 0xc0409982b70a52 0x2d2c2a585410a8e)) (q (w 0x4ce35686df0b2e 0x2f407487c90efd 0x8ec0ee813d027e 0xc9e1f6842e856f) (w 0xadc1c2894b0e02 0xc0409981ad0a52 0x2d2c2a585410a8e 0x4ce35686df0b2e))))) (q (q (q (q (w 0x1da43fe845b08fd 0x2e9c0538ae70202 0x218c14782930522 0x6ac2cd85990ee6) (w 0x4cc2a085470566 0xa460ee823504da 0xade05584d10f91 0x1c121c2c6f9143d)) (q (w 0x163c45f445b93fe 0x16d617b8b2e8b37 0xef4223838508b5 0xadc163825f05ea) (w 0x1dd43e187d5010e 0x40401c84f90fde 0x2c0c3bf87850f06 0x4f409f80bd01d2))) (q (q (w 0x15042a383010522 0x8ec136854b0d5a 0xf7452b403983ba 0x143c2f088d28523) (w 0x2d6c345868f0e66 0xbdc1a688890522 0xe1215bc8d91166 0xe84217845b0706)) (q (w 0x1fbc2a384470ec6 0x3a43bf878509f2 0xad409e813f017a 0x8ec0ee8039035a) (w 0x1ab42a0830104da 0x2f458140398a96 0x5f40da886481d3 0x22cc14882b70e62)))) (q (q (q (w 0xa4646c86cb1112 0x3a15bc22b11a5 0x3dc00742c7805e 0xd3415b829105eb) (w 0xdec1d0842f07d2 0x22cc17b88890846 0x16f2148c8d90d96 0x1004223842f0e02)) (q (w 0x1ec43b187df0fd2 0x133c2ed834c8707 0x1b4c17b88f30eae 0x15942cd858f0b42) (w 0x108c37b85950522 0xa461d0842f07d2 0x1b8c382861d164e 0x31c06283830742))) (q (q (w 0x8cc0968adf0176 0x1ab429f854b0a8e 0x31607d81ad16ba 0x1745c682bd0481) (w 0x2d7435680c50006 0x187414840c5835a 0xe8437181270e0a 0x14fc2a585470706)) (q (w 0xa443718b268523 0x30405f88b30706 0x4e402e8b030176 0xc0409680c5027a) (w 0x1ab42a585470466 0xcaa062c1ad16ba 0x1ee411c868307d6 0x2dfc3b2813f0b76)))))) (q (q (q (q (q (w 0x3f415d82b501d2 0xca4380842e8473 0x1745c682410b7a 0x2d7406283ff0472) (w 0x6b416082b50576 0x4cc2a382b30602 0x8401c854b0d5a 0xf4c44440398002)) (q (w 0x152c15988c11756 0x401081330072 0x15c507400191a2 0xe636e85288043) (w 0x1e3a062c01b0481 0x14a4200413384e2 0x8e64a587b10fbe 0xa46219843106fa))) (q (q (w 0x1b2c34e84610a1d 0xe0e3268732857b 0xd3415b822f057a 0x1b2c15bc8b305ee) (w 0x24942578a9711b2 0x163c15b42bd8aca 0x2a5c46c82b78d96 0xaf42d08b730952)) (q (w 0xa54121805f057b 0x3ec148828b07e6 0xa4621883e90466 0xfcc14a81270579) (w 0x17c45982390516 0xfa41198291027a 0x10cc1d8843106fa 0x10cc2a385410dfa)))) (q (q (q (w 0x8fc5ae881e8473 0x1ec43d581d704ee 0x14a2148c7df0fc2 0x15243ff86291612) (w 0x1fa441d83c10a86 0x10043b187b90fa2 0x10c4219837d0522 0x8643d787f28523)) (q (w 0x2f2c5ae8b411686 0xa440eb8277047e 0x912148c4330d5a 0x168215ec1dd00ba) (w 0x16821ffc523178a 0x154423c84890aee 0x206c408882907fe 0xf043e887d70fb2))) (q (q (w 0x1bac39b895488b7 0x56c46b86bf11b2 0x17c22d816302c2 0x96c1f982950486) (w 0x10cc218837d0602 0x56e18082390522 0x3f40b0c237065d 0x1fa43b28b4305e6)) (q (w 0xec415e87630f72 0xc4a0b1c5470e02 0x1fac09c880d07fe 0x16f45e58b430652) (w 0xaf40eb8277047e 0x1d7c22d42398042 0xfc402f81630472 0x56c0108ad907de))))) (q (q (q (q (w 0x10c41be86ad0602 0x3a20adc0010866 0x90c09e813f007a 0x230457588b281d3) (w 0x8e635f88d682c7 0x17aa0b1c15b02c5 0x113a12dc6cb0c9a 0x5f458e8477093e)) (q (w 0x13bc172860308c2 0x82c43288d30396 0x35c58182f3065e 0xf4c01083010272) (w 0x200c25384828523 0x5f44328151011a 0xc4e0db83d302f2 0x3c27782e514f5))) (q (q (w 0x47c18980f710ca 0xa4407e8991036e 0x17c02888890042 0xc0415e80e91182) (w 0x47c5d142918a7e 0x15042a582908627 0x2d5c38a42918a8e 0x219446b874d05ca)) (q (w 0x23044448893036e 0xaf418080e900be 0x1c4c01c88d887ff 0x200c3a683d51246) (w 0x23044c8823911ae 0xffc2a18549161a 0x58c01082bd0522 0xe60ad853f0002)))) (q (q (q (w 0x4fc12280d70f6d 0x2c7418980b682b7 0x222443284ef05ca 0x19c038800e82c7) (w 0x58c444811f10ca 0x6ac0d0819b16a2 0xfa439240398072 0x8cc096815a82c7)) (q (w 0x1d7407e88b282b7 0x90c1dd8aec8523 0x203c26a805f167e 0x12ac0108b0d1322) (w 0xc4e5a385a30b3e 0x24c2054c0970151 0x1c921ffc8f5176e 0x49c1bb445b8ade))) (q (q (w 0x3ec09c80d7062e 0x8fc0e988d9056e 0xfcc1f782951512 0xfa43d8828b053a) (w 0x10c45cf839b0762 0x1ab4119812d0866 0x135440680011182 0x167c25586ad1616)) (q (w 0xade02f80390b46 0xa543da878d0219 0xf42188b9f15b2 0x4f409f80bd0486) (w 0x1ab412281d71182 0xade01c8001056e 0x11e65d884871485 0x8fc2de8295161d))))))) (q (q (q (q (q (q (w 0xfcc57e449f86fa 0x206c4088bc50aee 0x75c1e087d10fae 0xf061be84ab093e) (w 0x16ac3d4875f0431 0x8fc2dd82950f6a 0x1ddc40a449f8862 0x20e246808309aa)) (q (w 0x14bc0a580070f2d 0x4e404181670186 0x127c0e98b5b01ae 0x17c23c83c1075e) (w 0xe6c1be815b00ae 0xc0409684330862 0x12ac15e86ad0466 0x230411c85a30b3e))) (q (q (w 0x1e15b80390002 0x297438386e10aed 0xdf457382188107 0x16ac1de875d04be) (w 0x8fc56285bb0c42 0x2e82061c7d3057a 0xcc444282cd15c2 0xdf43e682910ad2)) (q (w 0x75c11b83bd06f6 0x108c15e83010186 0x1f4c02f80570d5a 0x180c230825a8187) (w 0x16a445c872314de 0x81c14c82050df6 0x2b142dd8203052a 0x2bbc3e6415b847e)))) (q (q (q (w 0x168c255831307f6 0x2bbc3e4425b8b3e 0x2a5c12d829f0c8e 0xeec3d8815b046e) (w 0x20c57580c3168e 0x206c40e809508ae 0x1f743bc87a50fea 0x11e426a880d1016)) (q (w 0x12ac15e805700be 0x168c58584230b3e 0xc0407440838d5a 0x135410280a8812b) (w 0x1dec3c5880d021a 0x25459f815d0eba 0x4fc121803d017a 0x12ac15e8083027a))) (q (q (w 0x1ab42d18b0b0b3e 0x29bc57987928107 0xfa42d485ab0406 0x12841968687065e) (w 0x14b409c89b7017e 0x1f3414885690a56 0x20342b286ad0eba 0x2e42054c4ab09aa)) (q (w 0xcac09880fd159a 0x16f43418237065e 0x2a423d848b0b6e 0x17c23c80570d5a) (w 0x24ba054c2bd0956 0x22f44308ad705ca 0x108c2b284cf0152 0x2a6575805f0472))))) (q (q (q (q (w 0x2a4061c3d511ad 0x3a637387228153 0x26dc46c8b0107fd 0x2e643da415b8846) (w 0x2f4571899110a2 0x8140ad813d027e 0x1a7c4598ad90416 0x8e4575831f0d32)) (q (w 0x4f401e82bd012a 0x74c09f80d70486 0x2a4061824503ae 0x167c04184ab0aca) (w 0xe400080070b46 0x1e32989a28003 0x1afc1ef86331279 0x20e5a880008073))) (q (q (w 0x25604e84df0169 0x2a60cd82e516a5 0x2222061c1ab10c9 0x20c0d080c30152) (w 0x1cdc49340018002 0x446840838d7e 0x2ac416d843e8003 0x2a63a18413036e)) (q (w 0x30e3ff88430c4d 0xa220adc8510c91 0x23420aec08b0c66 0x19ca000c0010bee) (w 0xc9a12dc43f16aa 0xaec3dc42898742 0xfcc2184291856a 0x194411485e4856f)))) (q (q (q (w 0x600088cc859b 0x2ac2189c7370071 0x1b342068b9b05b6 0x446a43278e86) (w 0xdee3f084008003 0x1cb21dec69b0e65 0x1bac39b803912e6 0xfee0af894a8783)) (q (w 0x2ac21ffc6ef0e2d 0x2a72200c743080e 0x1d0c16d82cf080e 0x1ac430f870288f3) (w 0xb940e0843e88f7 0x13bc0e0825a891b 0x175a12dc74d05ca 0x16ac2f98ad10962))) (q (q (w 0x193424c449f8416 0x1d0c32684790c06 0x14be31f87208943 0x29122bbc7fd08ad) (w 0x1bbc388459b8722 0x268c1568ab88b7b 0x1c422edc03915e6 0x178613489a90c66)) (q (w 0x191e394869b0bc5 0x200a37cc4211561 0x17aa37ec56f0ad2 0x2362380c64f08be) (w 0x18fc39347318b1e 0x1dce09389348ebf 0x168a3bbc53f0b3d 0x152c2cf477989a6)))))) (q (q (q (q (q (w 0xb6c16782688ef7 0xe601c84068f03 0x1e0e28786a10bd1 0x2d222ec45d0905) (w 0xaac116478585a2 0x10c23c5c5e90bc6 0x2b0c18d478d87e2 0x1e4e36f87208f1f)) (q (w 0x1dca000c5150001 0x1064395479785ee 0xb7416889d504d2 0x1eae32989d08f4b) (w 0x2d23dbc6550e55 0x1caa3e9c2d10136 0x296a3eac6550842 0x446647d78836))) (q (q (w 0x1e963d286708003 0x16823ecc0a70861 0x10422b47db96f6 0x1f8602882528fbb) (w 0x1fa61f782110655 0x1d9416c8213065d 0x174a3f5c7b90f6a 0x1f6c3f7c4ad0952)) (q (w 0x2dc01180b48fb7 0x1fd615f84328047 0x1072405c27503c9 0x18fc2ea441d8d96) (w 0x1c1c36e867b0e66 0x204633e8706901f 0x1b0c2f18a2b0bc9 0x206e1d68704902b)))) (q (q (q (w 0x11a240ec83b0c4d 0x1b3450944c18982 0x208e315870e903f 0xf245538781157d) (w 0x1b4453a482594b2 0x1b243268478905b 0x218e31686729083 0x2092437c73b1425)) (q (w 0x101c21e48258e9a 0x22c05c4893956e 0x18bc0fc85c09173 0x232636286da917f) (w 0x23c636286010db5 0x8f62f1823d0bc9 0x1b6a492c5af0b81 0x24be39e89278c1a))) (q (q (w 0x24c62fd85af1395 0x2be04d82a1015d 0x28e24aac2ad1501 0x2a8c3b049b78456) (w 0x249a4e8c2f70d8e 0x12411749278e8e 0x17ec2d7823c93d7 0x12cc25c49ff8d8a)) (q (w 0x12e65758a148967 0x19ca503c2a1045d 0xf744fd4a0f89d6 0x285607b8a7c93f7) (w 0x285e2a085670b3d 0x4ce1d881330865 0xa6a50fc1050a15 0x6842d14a2b86c6))))) (q (q (q (q (w 0x295e07081389487 0x6b409c4a598342 0x29be32a872e94b7 0xabe39782af032d) (w 0x178a53ac4f10b4d 0x28c0cb4a7b88be 0x1b2432687288147 0x2a0e36783c29503)) (q (w 0x2a76329857f0e5d 0xc5a551c3db0e29 0x28a561c1f306c6 0x160c39740a38b02) (w 0x194c2c8872e958b 0x2b5637587d4959b 0x24ba56bc2c10861 0x1b7c49f492f8d72))) (q (q (w 0x2b660e785a6927f 0x24fa56dc62b0b81 0x1acc185493f8ada 0xeac1854add85d6) (w 0x2b8e48d843895c3 0x16f2411c6bd1045 0xa8c33745bd8c56 0x24ee3a7893a95db)) (q (w 0x10b2533c6bd14cd 0x11842f54af387e2 0xfc41964b018d9e 0xc22584c2eb160f) (w 0x23405c4b0b875a 0xd9c36d4b0d89d2 0xf8418746bb8d76 0x1bac1f08a66961f)))) (q (q (q (w 0x2c9e26b8670963f 0x2cbe17586af1229 0x176a56ac73715a9 0x15942d045db8e6e) (w 0x2ce60d3842e9663 0x10ba493c6b9124d 0x88c12a4b3f8756 0x18ac39b870e9687)) (q (w 0x192a5a6c6bd0dd6 0x1d1c36d4b4f8532 0x10341a14b538d6e 0x2d6e111834896af) (w 0x2d4a5aec2e90615 0x1b0418e4b5f8c02 0x15fc0034b6185ee 0x8663d48218800f))) (q (q (w 0x2682140c28103f9 0x107c1a649a18d9a 0x183c4be4b638d9a 0x1eaa5b3c4eb0e96) (w 0x1eae3a0848109b6 0x2b4a5b4c90d065d 0x9a44ea8a010832 0x2dae16e82d115a7)) (q (w 0x2dbe07680f5001d 0x3ae07580f1001d 0xf3c32882cb0cd5 0x1b441a24b718e2a) (w 0x2dee36485e296f3 0x2dfe249852308fd 0x17aa4dfc6d1137d 0x252a5c3c64d0d92)))))))) (q (q (q (q (q (q (q (w 0x7f25c5c3f507ee 0xa6410a4b8d805e 0x2a6a10ac5d30bae 0x1d3438a4a9b89b2) (w 0xf3c1ff4b8f87b6 0x25cc40f43ff84d2 0x2e46486832c903f 0xe2c1344b93820a)) (q (w 0x2e56389870f050a 0x1c1400d876916fd 0x2dfe18487070616 0x263a41bc8370615) (w 0xedc383498f8dbe 0x42458c81e6972f 0x1ee43da87650f42 0x1ba629686e89733))) (q (q (w 0xedc18482750e15 0xcbc020850a9737 0x12a422c4ba18212 0xfc42b689849747) (w 0x2dc0b880b2930b 0x5c629f8a5c8167 0xd0a06ac68f01a9 0x29325d4c21b0836)) (q (w 0x1b443eb4a4d8452 0x24e649c85088faf 0x4fa5d5c5af0839 0x6f421e4bad80be) (w 0x19343648a12975f 0x7cc30a8a6c9767 0xf0e2d783c294db 0x9425dac7cf100d)))) (q (q (q (w 0x15943974bb783d6 0x1cf436d4bbd8c7e 0x143a5e1c6191783 0x1cce3998bc58d3a) (w 0x2f1e36f856d0e41 0x1c1239fc73f0d75 0x6f45714bc98c4e 0x2f360ce813e9797)) (q (w 0x2adc1e28407149d 0x4bc28648939126 0x2c9e3298b26979f 0x20525e8c1ed04b1) (w 0xbf41a24bd38c9a 0x25e61cd897897ab 0x1c4a5ebc07f0289 0xdb45d74bd98aba))) (q (q (w 0x2f6e32a8aa6975f 0x167a5eec4890aa1 0x2f862b68bdf835a 0x14a4254867d135d) (w 0x29363688a4c97c7 0x193436d868d1029 0x10ca40ac73d0c02 0x18045e94be5835a)) (q (w 0x19cc25f865c97a7 0x18cc38a44bf8cd6 0x2fa61ed896a97cf 0x2c725f5c2b30cd5) (w 0x27425f6c1cd09da 0x1cdc5d949d186aa 0x1cfe361873e9767 0x2fa240ac6c91029))))) (q (q (q (q (w 0x17c454b4be98e9a 0x2fbe2f88a88952f 0x1f2a3e2c5f10f89 0x1b1411e47cb85ca) (w 0x27ee36089fa847b 0x24ea2dec6bd0b79 0x1cdc58f493b8d7e 0x21563758854963f)) (q (w 0x165a5a0c5f11681 0x1b0453645978d62 0x263e359898e94db 0xf0253bc34f14ed) (w 0x1b2425043c18d9a 0x11ee244847a8943 0xaa408c6771021 0x1d0c449402b8d7e))) (q (q (w 0xe63a180389127 0x20ca5f8c1a915ad 0x1afc2f048338d6a 0xe1637f83848bc3) (w 0x2dc21c1c6c90705 0x1aac40746ff8c0a 0x179c34a85ea901f 0x17ae361892e8bcf)) (q (w 0x215a497c5f315a1 0x1b2c2ed48578d5e 0x17d42fb88ee8bb7 0x2b460ed894891df) (w 0x16ea5b8c1eb177d 0x2fce2d581db0d6a 0x2c3a58ac0df1629 0x17c45f94b0f8aba)))) (q (q (q (w 0x2fde357830a97eb 0xdf405e8085134d 0x8fc1868309051e 0x82c17589b5065e) (w 0x8fc137830897f3 0x2fe610582eb17f2 0xbac5fc80130619 0x5c248844697f3)) (q (w 0x200c3f6844697f7 0x2ffe0f1830c97fb 0x300610680570481 0x29d2601c7391345) (w 0xd7c36d4c058e82 0xb743394c078d8e 0xcba605c6331813 0x155c4ad4c0d8416))) (q (q (w 0x18645a9495b8dda 0x30464098842981f 0x142a609c49d0e29 0x301a60ac4f701fe) (w 0x13ac2d34c178c32 0x2e0e3668b829833 0x306e1be837f0655 0x4ea4fec9fd0ba9)) (q (w 0xf7c38a4c1d820a 0x2f45c04c1f8c66 0x1422610c13f027a 0x13ec2874c2381fe) (w 0xbcc1974c258d96 0xda45eb4c27820e 0x30a613681e897af 0x2da2615c79d03d1)))))) (q (q (q (q (q (w 0x1cd44d14c2d820a 0x1b2c2be850e8e6b 0x13942ad85a6985f 0x30ce2098a409863) (w 0x1fd2295c52b100d 0x15c439047f58352 0x242c39148078dca 0x30d63fe84589217)) (q (w 0x30de2b885731295 0x137627384dd0905 0x167a61cc7391705 0x19ca61dc5a10912) (w 0x135261ec2b3099e 0x1f344a5880d057e 0x20363a388d6857f 0x85a60bc747182d))) (q (q (w 0x209a61fc7650f5a 0x310e5ee8c418f9e 0xd221e1c5fd0785 0x76c44d4c45920e) (w 0x12443144c4791ba 0x1843ac876c9893 0x79c3b287a28edb 0x1cd636187349897)) (q (w 0x1c9a60bc6b7182d 0x13843344c4d8ada 0xfac1484c4f8c62 0x1dea628c42f0866) (w 0x72c21f4c53834e 0xcbc34185d498ab 0x8441fb89b498af 0x304e24d8c1298b3)))) (q (q (q (w 0x1c4438a86ed0ac5 0x31760ed830c98b7 0x9425edcbdb10dd 0x260262fc257004e) (w 0x38444449818d3e 0x318e1a98a8498c3 0x20863e488210a9d 0xc24185801b1895)) (q (w 0x1b7c18588ae98cb 0x250a633c7070cfe 0xd444fc49438eba 0x15ac2b3880298d3) (w 0x31b6149864898d7 0xd1c637c21b1385 0x31c61af86c70686 0x31be1a18c6f10b1))) (q (q (w 0x31ce07a835314f9 0xcb25adc6d116b5 0x23ea63ac2eb020a 0x17e42f24c778ada) (w 0x200c3fc845898f3 0x31f610589b498f7 0x30b263fc20b0485 0x36c5c04c818416)) (q (w 0x321610589c09907 0x321e1a289eb068d 0xd12644c05f0485 0x27ae17b85b513d6) (w 0x24bc645c71f0661 0x32361058c81020a 0x179a647c6c90e55 0x1da461a4c9188a2))))) (q (q (q (q (w 0x324e36f8702986b 0x282e1a684511415 0x287a64ac6d10bda 0x41464bc32f0d0a) (w 0x17045c685be9933 0x326e27b8686971b 0x51240bc8170d0d 0x41c28440f181e2)) (q (w 0x327e364886e993b 0x287a650ca090655 0xd1257bc10515ee 0x14141984ca385ee) (w 0x9cc13b85b88a0b 0xe741d487ba994b 0x32a63488344994f 0x2572642c5f31909))) (q (q (w 0x264a4aec2ed05de 0xd325cec20b173a 0x292a655c3e901f6 0x10c2525c4550212) (w 0x1e843da4cad835a 0x107c5204caf83ca 0x1a6418c4a418d9a 0x14146504cb18d12)) (q (w 0x141610583f1173a 0x2922659c6df0e09 0x74c1834cb58a82 0x76c35a8308996f) (w 0x32ee1f48c749973 0x32f607180db0fd5 0x2fba65fc2d90f69 0xd3c4f54cc18406)))) (q (q (q (w 0x330e3b4880893d7 0x16de2dd880b0b6d 0xcaa405c2ed0611 0x19043904cc585e2) (w 0x1f143b24cc78ade 0x75c15d82449993 0x83422a8a969997 0x333e1f680e8999b)) (q (w 0x2642668c2990f75 0x1da2104c7b50412 0x1c12669c0ff0206 0x23da66ac6e3074a) (w 0x152c4de4cd786a2 0x336e1ab844099b3 0x41401b8035192d 0x337e3d887a699bb))) (q (q (w 0x85a670c3e9085d 0xfb43dc4cdf99be 0x102c66d4ce387e6 0x3396049817c99b7) (w 0x2a8e3a7855d1545 0x1752673c2030661 0x151c3bc4ce98cf6 0x33ae08489908ef3)) (q (w 0x33b621682351369 0x1752525c2131495 0xc22677c295053a 0x8d621689b5046a) (w 0x76c2d58bf90481 0x286617f8a1897f3 0x170256bc1af15ad 0x40c09d4cf18d7a))))))) (q (q (q (q (q (q (w 0xebc6714cf380ae 0x30e62c18c3899eb 0x2f663a583e117b1 0x1e4a293c5270d0d) (w 0x15cc2838cf78962 0x30162c18c0499f3 0x1c1267dc41f1765 0x1041204cfd8c42)) (q (w 0x1d3c2ae8c1899ff 0x1b743904d01839e 0x1d2c5874d038e2e 0x34163718704961f) (w 0x232e4588b831195 0x30a61208c290485 0xefa683c5d10661 0x34261378afb95f6))) (q (q (w 0x2a605483d71561 0x342e1d481df060d 0x1a4c13e89e10699 0x1af43a78713087e) (w 0x27861d88cfc84fb 0x2a4a67ec3531519 0x183c3394d0d86a6 0xd4c4b74d0f8c56)) (q (w 0x1d7c2f34d1181e6 0x34161d08d048ebf 0x2d5a689c74d061d 0x1d3c2214b5786b2) (w 0x8643da4d1587aa 0x345e1c086868433 0x34661ac840d068d 0x9a268dc22b0bd1)))) (q (q (q (w 0xd1c68ec4030812 0x31600980c49a3f 0x3486009801b0489 0x3452691c603170d) (w 0xc1a68ac36503a2 0x11fa692c1d50752 0x1af41134d278dca 0x7542e3422784fa)) (q (w 0x13a13ec1db05d6 0xdf4392404f8132 0x16bc5bd4d298dce 0x3462695c5f90c9a) (w 0xf6c4584d198d9a 0x183c2e14d2d910a 0xe944054d2f8c56 0x34c61ed843e9017))) (q (q (w 0x2e0a699c365062d 0xdc67f4d358e6e 0xf4019824099ff 0xa0267fccff0a16) (w 0x103459040298052 0xed418342818d9a 0x41c0644b2183aa 0x16bc3268c788193)) (q (w 0x10343964c798d92 0x82c2ec4d378d9a 0x1b2432d8c029a73 0x34f62fc85be9a77) (w 0x34f2572c10715c9 0xbc468b4d3d8b5e 0x250e05e89429a2f 0x34fe0e982b3047d))))) (q (q (q (q (w 0xd0a6a0c75514ed 0x1b0438c4d438246 0x35161f787b88e33 0x2a8266dc2e119b5) (w 0x351e3aa82e1156e 0x35260db81c51119 0x17026a5c21b0789 0x1a7c3964d4d8c5e)) (q (w 0x1b3408a841f126a 0x1b344b98ab09a9f 0x28ae1ea8a2a9aa3 0xa6c55382e1157d) (w 0x354e3ea8ab8957f 0x26a46aac42114dd 0x251e34489469aaf 0x9a417e817f0731))) (q (q (w 0x21410a4d5998de 0x35761d6870a9ab7 0x1ee26afc67f0611 0x16ea6b0c39d0752) (w 0x10841574d638b56 0x359631f872e855f 0x252a6b3c61b141d 0x355c0414d698752)) (q (w 0xe8421740838e6e 0x14e029813c9aaf 0x31a26b5c79d03cd 0x9a2634c6c103e6) (w 0x35626b6c41b082a 0x103421d82c905a6 0x35be3488a5e9ab3 0x26a2637c97318dd)))) (q (q (q (w 0x313c3888673054a 0xa9635f863109c2 0xbd26b8c27f0e29 0x35ce43982f581de) (w 0x35d6275861b0ce1 0x35de1d481df0611 0x21326bcc09b0161 0x35ee3058b5b0d46)) (q (w 0x2de26bec295042d 0x1d3c5154d7f8446 0x36061108d429457 0x18560f9861512ed) (w 0x110c6c1c2d31235 0xb845504d85975e 0x1d3c6c28aa187b2 0x3626091800e9b0f))) (q (q (w 0x6fc6c34d8b823a 0x363613a83089b0f 0x363e3a584db0b4d 0x9a24e4c7551391) (w 0x10b26c8cd6d13da 0x8041284d939696 0x25b46bd4d9598be 0x35ee20a896692db)) (q (w 0x2d8a6cbc781087d 0x4740074d9981f6 0xa7413b8b349b37 0x3676135894a966b) (w 0x11da6cfc6091191 0x19442f24da188d2 0x53406a831a9b47 0x4e206ac2fb01de)))))) (q (q (q (q (q (w 0x16042414da5820a 0x363e2c08d8e9b4f 0x208a032c0651659 0x18e41344b2d8e96) (w 0x3cc50083169b53 0x19616a806481e7 0x36ae2aa855b0905 0x1c8a4bac6b712e9)) (q (w 0x1be455c4dad8532 0x19643648c028df3 0x18b422485c29573 0x36be29985629807) (w 0x364a5e1c6c31785 0x18fc2f34d9387e6 0x36ce0a6800e9b63 0x8c26dac1af09a9))) (q (q (w 0xe6c5654db78542 0xcbc14a8b3c9597 0x12543134db998ea 0x27b620c89ec892b) (w 0x19ca6ddc41b0699 0x1ae46034dbd89c2 0x1ae436d46138c26 0x72451f84429b7f)) (q (w 0x213423882569b83 0x114c4d24dc38446 0x84c4d349a588aa 0x36c62288db09b8b) (w 0xc2c18683a903cd 0xfac1f789a69b8f 0x35161f58d449b93 0x1b2432d84211425)))) (q (q (q (w 0xf6448d89829b97 0x9a24c1c1bd1b0a 0x1a8c17e8d859b46 0x368e3688d6d069a) (w 0x2bea6e6c015060d 0x37461be8dcf84e6 0xd5c55f86eb1ab1 0x254e4a9830a9ab3)) (q (w 0x6dc4f48d830879 0x360e297823c93d3 0xa6e0e28aa10535 0x248a13ec1d904f9) (w 0x131c5634aa187b6 0x27ba263c6eb0e56 0x6ac5d649ef8356 0xd144eb8c86975b))) (q (q (w 0x375659088389ba7 0x25e618389791065 0x11da6ebc64f0bcd 0x101a227c045089e) (w 0x297c1344dd98c66 0x1c445aa843a9bb7 0x377e32786709bbb 0x378621f8a5f0f01)) (q (w 0x3c26f1c5330905 0x1ac0a2407580ea 0x2ecc6ec866a80d7 0x1712078c8410c9a) (w 0x17a26ecc44d03f6 0x135c3394de58092 0x1bb43c084490906 0x1af456d4de78b7e))))) (q (q (q (q (w 0x16f434d8de695b7 0x379e31586bd14ce 0x2a4232dc65b193d 0x2842548c1bd022a) (w 0x196a64fc14f0dde 0x196e55383d9080e 0x1b441a682291bb5 0x379e3078de69bd3)) (q (w 0x343a5b8cb711a39 0x86c6ca4d0f89d6 0xa2c6ea4d9586ae 0x37b62de87809bd7) (w 0x19ac376864f0905 0x9fc13c8c1314ce 0x16bc2e08b8d0b7e 0x231446386bd0c56))) (q (q (w 0x17bc11985f70bea 0x375e22f8dd6918f 0x377a4d9c4491365 0x35b46f44ddf89ae) (w 0x37be31982689bd3 0x1a6c37782cd0e2a 0x10641344df18e26 0xcd42378d229be7)) (q (w 0x9ec335446f939a 0xb4451b4d238c66 0x31163688c44946f 0x19aa53dc64f14f5) (w 0x195440f4df58542 0x2cda6fbc3cf07c6 0xaac6fa4b378be6 0x194c6f1872c9beb)))) (q (q (q (w 0x18cc318881f12e6 0x1cdc375893d0e26 0x9e4339481f8d9a 0x272c5c685c108e6) (w 0x67c4464de38c1a 0x1bb42ab87169bf3 0x36c61018db09bf7 0x1c9439083ed1491)) (q (w 0x24ae20c892a9bfb 0x1a6c37782cd04d1 0x24962fc89249bff 0x360a26cc4d90161) (w 0x20c26c1c69b0dba 0x13442d04e019ada 0x17c0d4813e89a3 0x38163b28d609c07))) (q (q (w 0xc226d4c6ef1b51 0x15c09e4e0784fa 0x1c4c6d487149c13 0x18ec38a4da9879e) (w 0x36ea31dc3cf04d2 0x35c44814dbb8452 0x15746d449038c72 0x138c04684a49ae3)) (q (w 0x18de31b84490abe 0x36ea705c1d50611 0x14ec2804dbb8da2 0xbf44df839901a6) (w 0x14062c28c2481a7 0x31ca1e1c6cf0785 0x183c601453b85ee 0x30963018dd69807)))))))))) (q (q (q (q (q (w 0x2fca003c739000d 0x1d146194bf38be6 0x30ce3558c928e8b 0x30125ecc6bf17b1) (w 0x1b046ec4c058386 0x324e3a58d0e98e7 0x29ea166c6d10599 0x163c2ed4a7b8c06)) (q (w 0x1dc613887708bb7 0x2ffa5cbc6b3172d 0x17d463f4bff8d6a 0x1e0e367878298ff) (w 0x35da064c2f30191 0xd8c30a4d0f8d6a 0x27260e789c88c2b 0x357240dc6b31035))) (q (q (w 0xdb44c14d5d8d66 0x2afe1ab8abe9307 0x37da078c74301e1 0x1af46d44d778e6e) (w 0x35c635e8d709b53 0x351a5cdc6b31735 0x182c6e14d4786c6 0x375e35587069b87)) (q (w 0x3562054c4130151 0x1ae46f1473b8e76 0x2dfe3598b7e9ab3 0x376635f83e11299) (w 0x192064c4f70191 0xdb46c34065836a 0x351e0e28d469b0f 0x2a214dc74f0535)))) (q (q (q (w 0x1b145af40a98e86 0x291e52389b696bf 0x2b1e5638d3b1729 0x37ba69dc4190bc1) (w 0x378e38987150dde 0x195c3384def879e 0x15ec6d34df789ae 0x24de30789369b4f)) (q (w 0x29e66b68a791b21 0x2eca041c5830105 0x1cdc3758dcb1a76 0x24f6589893c9a77) (w 0x4e2589c1530731 0x5440c94e0d833e 0x38460ec830c9c1f 0x30946ef82a10459))) (q (q (w 0xd644124e138c06 0x69c0d688729c2b 0x24709848290e7 0x17c0d4813c9c2f) (w 0x386e31f892e9c33 0x158c15185330e5d 0x18ac30782a50cd6 0x26a432a8b1f1046)) (q (w 0xa9639b86eb14ce 0x169a26cc09d09b1 0x17c445045338372 0x23ca477c8ef113e) (w 0x1c9a451c8a30bea 0x15b44d78ca11b62 0x26a432a8668963f 0x1cdc1528a6709d6))))) (q (q (q (w 0xd1a152c62b0dd6 0x2e3270ec6950d46 0x387e2d7892504fe 0x18fc1a683e90e4d) (w 0x3ec2f485e70d46 0x1b444d7850908a2 0x2be41344e218ada 0x1c4a57cc6bf1352)) (q (w 0x37a2711c69b0d1a 0xc1a712c7110c66 0x234444c8e2783b6 0x38a644488a90756) (w 0x22a44688c5d1131 0x25cc691881e9c57 0x207e39b8bb30c9a 0x23642b687771be1))) (q (q (w 0x3882691c6d1103e 0x6b469183cf0452 0x235240fc81f11b2 0x37c64678d238a32) (w 0x1d9c490881f1c51 0x19dc715481f8c06 0x19de6f8881f0d0a 0x19de33b874711a9)) (q (w 0x23f43908529133d 0x25e60ed8978903f 0x19dc45d837116bd 0xbbc18646778846) (w 0x267e07f81389177 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,8412530502476195242009),(3,1148557009711014095),(6,85772108734599),(16,247720521641435143),(17,7674638256168252850309),(20,98967322140813),(21,633901773084911518939671339176),(28,1148557006153965749),(39,7305658333200229924999),(41,144128933447737351),(50,779215654804922503),(53,6789122479188201341063),(58,6789122481387425939589),(65,1148557008301686965),(66,468430992672219143),(74,932341890627543180),(81,8301967182757513920662),(83,468430992873758767),(84,1148553159809441949),(87,6457112614906776092808),(89,62870636581021727692275848),(97,4021840617514677665836),(98,468396903785209861),(100,391843405895991315),(105,5071206585475893846501901630660791),(106,6936804533562567213203),(116,69826370846779),(117,86321931657350),(120,1148557008771539137),(121,6789217066326187810969),(135,10268893316),(143,118209647976595),(153,4612208486566060204064),(154,69825297104955),(173,1837529677708247086),(174,76471494859125663271723153),(175,69825297129531),(176,2029367050631890780169),(177,105011884277854),(178,14610114074992051601452),(180,8781690611216795689105),(184,995365345026842684),(260,143617668984422448746939432964),(266,727940178971584252433408524294),(268,30829748465705265861550086),(275,348491185207636623302928506920389236228246),(282,287221736446443472858439368745),(284,16443154556),(286,9187550532977523703905),(293,62870636653085369849487502),(301,1139538262027108497),(304,220455974060076),(318,314454301432251563378183651334),(320,1148557008100139191),(324,572025876515348512),(328,1819489987478298665),(331,30239925592079),(333,1139534413736378537),(338,1148557008771522741),(340,8191183131675536392342),(343,9445881505701805949078),(347,571992890025566240),(350,3837377657284981891077),(351,222853690697250030531020988462),(355,108312969494662),(358,1044962122311065775),(364,1787959290313760772),(378,99516339626118),(387,32988905898004),(391,1153060608197492924),(393,140204712566957),(395,846777897163456660),(400,633901773084789919550507647136),(402,1071986469256954001),(403,1148539963723669685),(417,855785096552431766),(421,828761848849604741),(445,14757962747159199006766),(449,1148555359436914878),(450,37782953708079925550268453),(458,9076897086833086128283),(478,9408947493957323702462),(480,1148557008100057269),(481,130857387729111),(482,106115557138606),(487,139100905914525),(498,9298023808193998979227),(509,314465183056012789434441646124),(511,76473561164703735578198173),(512,1148553159809441964),(515,140200686117036),(526,140203236540631),(551,574473094674898859266168381572),(557,572024229395554366),(558,119861197504711),(561,118210855846020),(567,5192928279894509769227861709217965),(572,1148553160883183793),(573,563017030409265229),(575,224306412503116),(582,1153027620231151761),(586,4021840609816753848364),(588,1153052362061488304),(591,463926292258414633),(592,140203236368577),(601,38387453479846891496267846),(603,9445602264933595545769),(604,628931877380093160382171701288),(605,77380034150470326601253037),(607,77380624464302782478155950),(608,1035950524204638342),(611,9445881522749001294014),(616,436900846203306001),(620,932333093527847048),(622,123709689569425),(633,30240126844950),(636,1751949738842415122),(640,1148538315932745878),(642,38387232159450402621153321),(659,4280086028997496553522),(660,572024229395554336),(661,1801492083522560018),(663,131400163344478),(665,9445746397716005126301),(666,74357940935342691024781490),(669,1031424932129742981),(699,1837515932202229766),(713,9371954918370892693659),(715,563017030409003053),(717,75869098218849482701185192),(726,216060880781411),(729,247725470584791078),(730,9076667383459068944534),(731,5922750837791199965689772211765252),(734,1153060608197230779),(737,1062977070777794724),(739,21103522817663573781386730943262277636),(749,140204712845493),(750,391851654179504150),(751,47833453846550),(752,9445872513896452366510),(755,1071984270166769830),(757,140204444524728),(777,1153058409173934249),(778,1031430429688012936),(795,1139536613564719249),(797,77380587498742194661343389),(803,633902378211985201893505482950),(813,1148557008704118973),(827,344404141407203113297981568201373447012372),(828,3318039),(861,9445854497302006735029),(884,15053110685878018891834),(892,1153061708849987756),(894,1783495277937418316),(895,77380587570814084632092829),(896,1108013067185807526),(906,1153060608667254972),(908,8449478080004806123673),(919,1153061708313116862),(920,14967038078),(921,631423777755100336306609701014),(922,1148557009912447198),(925,9408978994413086105769),(927,1148554809747972277),(930,1148555360443572417),(940,213856219611140),(941,4612208486565724725268),(942,216055242866692),(943,70126220825214540153864254),(944,1121500773102297238),(945,213858904293420),(946,222652312633348),(947,16980549752),(948,224851335888900),(949,7748447747163028619411),(950,1475820599486753849348),(951,3318025),(952,4575283464424686755886),(953,1148536114828992690),(954,3285261),(955,121502545199136),(956,563003284902903825),(957,563003286043754525),(958,3350799),(960,12953534641),(961,70126220933327874010955926),(962,7674633752568625479820),(963,3318037),(964,3186967),(965,609136625549358428175966994566),(966,571992890495336480),(967,9002857885867424759941),(968,16980549684),(969,69827377872990),(971,1148536114828992693),(972,3318043),(973,3350817),(975,3219749),(976,3252517),(978,77380661402830224840327313),(980,3252519),(981,9408974512256620175567),(983,3350823),(984,216057927548972),(985,14646976032994075500562),(986,217707194990636),(987,9445881521099733713071),(988,222105241501740),(989,224854020571180),(992,141304223744064),(993,3285297),(994,544992186538844167),(995,968378385771675814),(996,213861052039244),(997,140200686092433),(998,216060075294796),(999,220458121805900),(1001,936844940499099788),(1002,1153061709118619823),(1003,1040432681274720431),(1004,31435871794158843363450912),(1005,3837386691975785865248),(1006,1468220762757849127),(1008,8560081976655523119113),(1010,3350847),(1011,4624934140076169162931527503552660),(1012,463906499438460975),(1013,2089231806845254059076751080964100),(1014,3252549),(1015,468430992672694351),(1016,3318085),(1018,292766964148019217),(1020,3252551),(1021,3318087),(1023,222657145061452),(1024,1824007332880343058),(1025,217709342736460),(1026,1787978535861379090),(1027,69826371084375),(1028,1837518131762454546),(1029,563013729055580196),(1030,17249017980),(1031,347128892523393005904729613722250339909670),(1032,68725651431484),(1033,3318097),(1034,140204444541112),(1035,119990389124779569299734578),(1036,224307217989731),(1037,563017030878896181),(1038,1747456585514975276),(1039,21103969139626272919876144942207737888),(1040,3542193746400837730332),(1041,1153060609606852828),(1042,1139516820946346144),(1044,3318109),(1046,8523224525002509566087),(1048,8523251547150365327510),(1049,3984965149811403989012),(1050,3837377668281373466665),(1051,287220224957064504800886964228),(1052,287220224957064504802296365062),(1054,604183654732200676539210301577),(1056,140203236270257),(1059,8560329705973257527462),(1062,8560329705973257527465),(1065,9445804950009323200717),(1066,77078282130749907755303060),(1067,544968543952085012),(1068,9408668240540568223894),(1073,9445777926760882086064),(1079,9408979023553499766974),(1081,702645111263600673),(1097,1148524020201070752),(1105,9371981909726180876393),(1116,62870636653085369849487496),(1117,522446696249196563),(1119,9003056068993060610221),(1123,633901771756565764808546713641),(1124,9445854496202495418552),(1125,77380587507742243063070774),(1143,1035953269896061033),(1144,1153058410180960440),(1147,9076653869361651949718),(1148,6936804533563372576901),(1149,69827377741886),(1150,69825297276990),(1151,3837386676579804168214),(1152,563003286044123168),(1153,77380587552798587014054061),(1154,131401304367238),(1155,1071984270166614182),(1156,1153061708313116883),(1157,572017629976780822),(1158,51682885394454),(1159,34088551882774),(1160,572025879938170940),(1161,6936791011218812985484),(1162,4279914870218672021529),(1163,15905816676),(1164,9445872512251077689564),(1165,12953575596),(1166,495453140528439366),(1167,1253496),(1168,983064),(1169,9408979022452780179644),(1170,1099008066954502308),(1171,1139547611433050296),(1172,1148557007965921461),(1173,17114325164),(1174,1253472),(1175,495452590638030889),(1176,1121526065091354820),(1177,1148519072331514006),(1178,1148519072331612310),(1179,1139544861513105604),(1180,572017632124526614),(1181,9335178524913699397813),(1182,77380661434362020106969276),(1183,4686035998007800373303),(1184,9408979022453115945148),(1185,1992356458997481521156),(1186,7010469897823791005838),(1187,1112492474403037332),(1188,544965795038658580),(1189,3320765255823988736044),(1190,9002857885867424587923),(1191,9445872513898734166197),(1192,9445881489759491457177),(1193,5192923331761572290440576589250580),(1194,9076874545743393079471),(1195,9408695262688423854230),(1196,292763116058705949),(1197,1153060607526084765),(1198,31131795439656287464644612),(1199,105007722922016),(1200,86321931657268),(1201,84122639171612),(1202,15089679859869974413318),(1203,105015844151461),(1204,1153060607593390268),(1205,1153060606586618013),(1206,8523224525001905586308),(1207,9334881264245931221140),(1208,7010591510958125162646),(1209,140200551833772),(1210,1148557009912398008),(1211,8560158546095726952584),(1212,633901772789241148365995319316),(1213,69825498669118),(1214,9445872507302470000848),(1215,9445872513899069612189),(1216,1153060608667254963),(1217,1153060605781155993),(1218,4685909891719199383574),(1219,7932928714643804045462),(1220,9445804923617285578888),(1221,8560158546095726968968),(1222,869295894495019144),(1223,572025878662783005),(1224,218254266122244),(1225,571992890495352870),(1226,17249017920),(1227,7674624745369370738828),(1228,79169199677481),(1229,74357940935341590908985522),(1230,4095636601008770613294),(1231,391830761445163027),(1232,1148555359906676919),(1233,9445881522749001547998),(1234,31133160660864922755940356),(1235,2140029502323630850052),(1236,139100905971886),(1237,436900846270783557),(1238,522450545815232548),(1239,572010484829143110),(1240,139102919516317),(1241,9335151507164830122189),(1242,34088551882790),(1243,9187519006128649724039),(1244,103916332499109),(1245,74357940746170613403664532),(1246,436900847075696665),(1247,75566866777478066511241399),(1248,3837377660034230853670),(1249,100617327853740),(1250,9334881264245931221125),(1251,571992890495377446),(1252,1013416031379972253),(1253,9187541525778134745284),(1254,1153052362061512877),(1255,562985691710398496),(1256,1121500773102297223),(1257,4612122903329531928601),(1258,140204578291884),(1259,9445602263833815408807),(1260,562985691106377760),(1261,423386198426705945),(1262,4685909891719534927897),(1263,572010485164728352),(1264,4612235521360380043309),(1265,238708374114467845),(1266,97311141625888),(1267,77380550686333686760472748),(1268,9445602263833815359645),(1269,609136019684333933426464112808),(1270,9408839379524223475862),(1271,436871705521209361),(1272,201764276387884),(1273,4612235521359776161861),(1274,74355948497810652302508182),(1275,15301812341),(1276,9002857885867559002276),(1277,8449437548707872874653),(1278,4058752127206357917734),(1279,1121527164602982497),(1280,103915996954781),(1281,9002839869819446468756),(1282,1121499673590669476),(1283,1035925232349929606),(1284,69825297104947),(1285,609126650398519927660924878935),(1286,1148553160883396798),(1287,1153051262550024368),(1288,9224227824150620070042),(1289,9445881522749001547966),(1290,8449437547608159789189),(1291,563003285842878496),(1292,7748456756011550802067),(1293,1148553160883421371),(1294,9335174028461703037104),(1295,391858252256043033),(1296,113260906021007),(1297,292766963879641105),(1298,67626274054214),(1299,2039904),(1300,9445746397715198877729),(1301,9335065917328211648672),(1302,1153058409375260853),(1303,32946549349750620708782124),(1304,4058752127208035762198),(1305,702645114888167556),(1306,19275915559573569869821912760382242852),(1307,936844940499099784),(1308,1121523316177813670),(1309,66497856833787026402869393),(1310,16712114228),(1311,106115557081245),(1312,1153061709118447799),(1313,436899746758762521),(1314,73752887558569537844977832),(1315,616568497025452864129841119367),(1316,38387490413869084560539692),(1317,468430991934283783),(1318,8781695141208258961583),(1319,9445602264933327036576),(1320,1153027620096901280),(1321,9076838540034976899143),(1322,1153027620096901265),(1323,238708374383042582),(1324,436878302859436054),(1325,436884899660742676),(1326,572025880273715260),(1327,9224227824150620029085),(1328,9408708773487305965734),(1329,846777897163235461),(1330,16912425077),(1331,1153060609606852796),(1332,9445881518900173889726),(1333,1022420481855627428),(1334,8707894630472018731177),(1335,1153061707239112879),(1336,106115557138609),(1337,74355727132375417770549383),(1338,9445746397716004733073),(1339,1153027619761332384),(1340,67102135271650004267352209),(1341,135255434215631),(1342,8449437547608159715461),(1343,9445881521099733713007),(1344,1153061709118496990),(1345,1071984270166999255),(1346,9076626847213997645974),(1347,76473819184913246393303190),(1348,495453140528439334),(1349,8523251547150365376687),(1350,8523251547150365401238),(1351,828762946816958503),(1352,9445602261634725044377),(1353,9408668240540769550486),(1354,8301827554674377588872),(1355,544992186539229222),(1356,1148524020133961878),(1357,1071978770998018193),(1358,1153061707440578750),(1359,6494006103054195196039),(1360,9408979022452780179613),(1361,1139540463197888669),(1362,1099005867797004493),(1363,139101174472878),(1364,9445881518900173586611),(1365,9076870068535266418886),(1366,869295895434543254),(1367,69827377872958),(1368,9445881518899099844780),(1369,140200014946457),(1370,1153061707843354796),(1371,9445602261634590810272),(1372,9408979015306290381007),(1373,73751264213560905203613829),(1374,77380661164109754017374368),(1375,9445872482560169549984),(1376,131400163344446),(1377,8449478083853298245780),(1378,1153061708313141438),(1379,42540468506039465927905355483297071324),(1380,752191854459879465),(1381,7121271971551084273725),(1382,140754602811582),(1383,144131132672245765),(1384,4464566959640202780692),(1385,1148517422460141725),(1386,140204713099439),(1387,436884902143926289),(1388,77379554490089513994952861),(1389,1139538264443338916),(1390,562982942461566996),(1391,3173083187703512612868),(1392,4279937388216808874004),(1393,7121289990348714901664),(1394,47832917008403),(1395,34088551653395),(1396,9076667380160534036630),(1397,118210453495989),(1398,9445804952206936891567),(1399,572010485097168925),(1400,1153061709319692478),(1401,571992890830938160),(1402,9002880406064719110308),(1403,391851654649405465),(1404,9445872497403442348204),(1405,37479061866046405432672284),(1406,37478951172067865758367772),(1407,8191210140627239051399),(1408,1071984270166909094),(1409,1918587496001439842308),(1410,1026918033095172228),(1411,571992890495352854),(1412,571992890495377430),(1413,4612208471721847963684),(1414,7563957791726800871560),(1415,1139536614907093149),(1416,3837386691973973729321),(1417,9224358429639392583858),(1418,1823973793681547270),(1419,69822679752751),(1420,247725470047715335),(1421,67405289081771745413832844),(1422,7674638256169058181253),(1423,574473998380409084108373213239),(1424,238715522013962260),(1425,936845490254913671),(1426,1148524020469465245),(1427,1153061707910340784),(1428,7121289989799294664864),(1429,53199119357155448965939336),(1430,1139548160047980764),(1431,4464382312055480492057),(1432,122602056712224),(1433,14646962519995230396420),(1434,274855634311405921422960656412),(1435,4280131070491999150116),(1436,436884902144081949),(1437,4648867771589467684908),(1438,4648867771589669011500),(1439,292768064196575261),(1440,544994935452770340),(1441,70126220762173494038659208),(1442,563013731270230075),(1443,563013731270221853),(1444,9408965508355497582782),(1445,69827176046639),(1446,140204712960220),(1447,1648386740299874343),(1448,105559626096665),(1449,1139547611433074872),(1450,139104127295679),(1451,9408708772936409096342),(1452,1148557008100319422),(1453,8523224525002509721750),(1454,806208109000695828),(1455,139104932913336),(1456,8449437548707872800916),(1457,1148518522240155798),(1458,4575283472122610548780),(1459,139104194699489),(1460,423386197419933718),(1461,1148517422661345425),(1462,167679415926828),(1463,99516071190662),(1464,9334921801040758481065),(1465,405368501919383568),(1466,77380661164111953577566384),(1467,1148557009711120606),(1468,8523251547150365376678),(1469,9408911461862038323398),(1470,178671847522308),(1471,2535603286540910613948541442342918),(1472,342311506240749574),(1473,1153061709319749815),(1474,9002880406064719110292),(1475,1148545463832068262),(1476,19042574141505591390339090),(1477,38386715538020300621275180),(1478,604186074354943536044875022504),(1479,1139540462862344349),(1480,423386197889835030),(1481,423386197889835033),(1482,77380587633871626241040558),(1483,563017029805056045),(1484,16617114660564635238629881849370001412),(1485,563000534513369133),(1486,38387232159441056772317225),(1487,563013731270271035),(1488,391858251249369095),(1489,1468229559052197894),(1490,1139516820879220884),(1491,30239858483222),(1492,828762948495548566),(1493,140203236565207),(1494,436871705521192977),(1495,9445602264933595422873),(1496,178126320082948),(1497,140204712976574),(1498,3320801288470640820242),(1499,70124486754715918436475046),(1500,9445881511203122577584),(1501,4280131071041889673284),(1502,1153061705090981983),(1503,1139516820879220900),(1504,9408961009155393257656),(1505,1148554810553204905),(1506,9261373532570748764310),(1507,572025879535558743),(1508,901258132033147823810859728940),(1509,7121289990348714901657),(1510,130618134431408136),(1511,3468379737510098706453),(1512,70124486732196270763475077),(1513,140204444541154),(1514,9076653871010986516646),(1515,6678482550991082406036),(1516,1139548159779184797),(1517,9408979023550479843517),(1518,12839492372788973019164),(1519,436900847075991577),(1520,4685909894469454929945),(1521,4685909891720273322016),(1522,436884902009765913),(1523,1153060607593250989),(1524,139101979811997),(1525,1153052362330144817),(1526,1013406683718885509),(1527,544996034964398118),(1528,292768063391211537),(1529,463926291520200745),(1530,4464575992129231691817),(1531,544968543817842708),(1532,287233524986002377121798103078),(1533,178128199131145),(1534,405366852517666820),(1535,454892702778163205),(1536,3837386660635610390535),(1537,15369609380),(1538,140202833838225),(1539,9445854496202495025321),(1540,9445795942808658747537),(1541,9445872504002324045969),(1542,463901001544704022),(1543,1139547611432681641),(1544,2990417),(1545,1153060606586691772),(1546,47833453633555),(1547,139104932520105),(1548,1153045214564941984),(1549,33539064520742),(1550,391843405828882440),(1551,1153060607593193645),(1552,2804215865172004241414),(1553,423386199231766547),(1554,15503843494),(1555,47832447107091),(1556,722988418703555085364703068164),(1557,14315123789751604518916),(1558,423386197419933721),(1559,9408852905719624155286),(1560,9445746397714998100125),(1561,572025880273846364),(1562,3763487110841554223108),(1563,38386900045993434027507756),(1564,140204712927415),(1565,53332622811168),(1566,1153051262548844593),(1567,30829305680793252013326340),(1568,191870819483724),(1569,37480131907819716311875612),(1570,71939646596753318401589398),(1571,8412679160296561352741),(1572,1639378441399214124),(1573,30224768984008543076139012),(1574,572017632325853246),(1575,1153060608801571021),(1576,14905261978522136944672),(1577,563003286044024861),(1578,77378373754336014173970577),(1579,4058752127205888016406),(1580,572013781216305199),(1581,633901773675279406684966453404),(1582,4280099517803394310164),(1583,8560118009301034123397),(1584,85765463941141),(1585,9076622342514455814294),(1586,2353007120167293719528285115924486),(1587,76773430936409219302653972),(1588,1031427681043259561),(1589,1783478785128718412),(1590,1648378493358686257),(1591,9408668240540165546134),(1592,9187334333253415149718),(1593,1044961022799421573),(1594,391847256133115929),(1595,572025878663061566),(1596,140203236565158),(1597,3763541157889266212870),(1598,463904850171043881),(1599,4464575966839121977352),(1600,3800452665381587591193),(1601,2804215876716876439558),(1602,3800484172986658979881),(1603,609136019573626447386241253544),(1604,3837138962656239230993),(1605,4685972946511357853718),(1606,38387195256955055276105753),(1607,9445881521099197178046),(1608,1071984270166507591),(1609,139103590686896),(1610,4827785482278566801817606686490711),(1611,3210048751038498021398),(1612,391851654179504153),(1613,4501528025423814213651),(1614,423386199232012307),(1615,9334908288592877379741),(1616,572008833883758630),(1617,9076653869361651949734),(1618,4280113054993776877613),(1619,1842007985816510510),(1620,9076901570639759335590),(1621,9076622340864583655447),(1622,436884902143983641),(1623,17531343052985563626119172),(1624,1112492474403037348),(1625,572025879938302012),(1626,2576175538225075449395465706487852),(1627,90713736257556),(1628,454896551270432809),(1629,860235361274994713),(1630,2089231806845364757556692634509333),(1631,17531453733450004876681220),(1632,752167665607172197),(1633,3320801288466613714948),(1634,34088820334630),(1635,572024229798355023),(1636,122408203811973330150506500),(1637,3837377666631099293704),(1638,4464575992130506661895),(1639,69826370871355),(1640,1842033274382549031),(1641,1842020078028251140),(1642,563013732343963701),(1643,9076653868811761819798),(1644,563003286043729945),(1645,1153027619761234080),(1646,391843405828792327),(1647,30829748429675369062522886),(1648,105007723020320),(1649,1819524072808636460),(1650,4462635249165255850931743397904516),(1651,91813382119446),(1652,554003234286264358),(1653,14647106637931078631428),(1654,19647332235249081842475045),(1655,468430992672546863),(1656,9335115478367811158180),(1657,391835709247488007),(1658,14905541204448350019613),(1659,572025878461669447),(1660,572025877991931983),(1661,140204712976567),(1662,8523251546600475140246),(1663,3837314625581896466439),(1664,1139534415682609309),(1665,626471413061253009550160543838),(1666,563013732344012859),(1667,4095641094161963606038),(1668,37479061866046405634015260),(1669,454899300049461268),(1670,9408663735841026416790),(1671,454899300049502253),(1672,1139511323186667673),(1673,1139536614571647164),(1674,9335065917328211706009),(1675,4280086022948169146423),(1676,9408708772937214402710),(1677,74357498236005667501957255),(1678,106115691372716),(1679,74356059178275094828253334),(1680,468400752277233669),(1681,1843320),(1682,292763115857453076),(1683,1837538475210555468),(1684,69825297096763),(1685,140203236565190),(1686,9334903781686459678748),(1687,139103590449316),(1688,77380587377136757713928349),(1689,7121289988698641997972),(1690,140204712902839),(1691,9445881521098123124919),(1692,4058752127206894788649),(1693,140204712976565),(1694,1099008066954502340),(1695,797227850733527078),(1696,1013416031312847008),(1697,855785096552431751),(1698,1819489987813892140),(1699,123708011618473),(1700,106113677393948),(1701,7121294493398921978023),(1702,9003056068993060544676),(1703,9445881505702410117273),(1704,1153061707239055532),(1705,9445881521099733975212),(1706,140754602934447),(1707,562985691710447648),(1708,77380439996860395846795432),(1709,727940178971584252433408524311),(1710,563009333223759925),(1711,554006529867948068),(1712,1819489987679658030),(1713,4280113056093489889316),(1714,1153061707239112815),(1715,1153051262079860905),(1716,222852783929048801469377454126),(1717,14315123785353289572356),(1718,12819292332),(1719,9224475523229704216733),(1720,9445872502354197463197),(1721,6678405983748827086872),(1722,1153052361591488681),(1723,1148557005885464733),(1724,7674633752568625463432),(1725,105015642824869),(1726,10847144917140509089798),(1727,8523251547150365376681),(1728,855785096552456327),(1729,75869282704328803736100958),(1730,74357498236005666696560806),(1731,1139534413736255641),(1732,100615448576132),(1733,12282159236),(1734,4280135550448905371693),(1735,1139534415548506272),(1736,67102135280663800793243798),(1737,572024227247915055),(1738,4706083587042524787242653369860265),(1739,9445602264933595562144),(1740,1148518522240155671),(1741,100615448477828),(1742,6382978816356022435886),(1743,9445854496202427924649),(1744,574473699359187614263772512390),(1745,8560329682332012560534),(1746,391843406298685460),(1747,15101321420),(1748,9445872502353861918877),(1749,123709890871453),(1750,572024227046481959),(1751,1008928926910218396),(1752,1044962114592628775),(1753,86322065752196),(1754,101553347880813606199631905),(1755,1035927981732978822),(1756,20937105661722705870220209271324483606),(1757,1040432131183337622),(1758,1153051262549860528),(1759,9445854497302007029944),(1760,77378373727307819205763225),(1761,8523413676736950698153),(1762,255033179546521786635035754500),(1763,5922750836580945777829956307550212),(1764,19647369106213181461676036),(1765,1153061709319823535),(1766,270245116042616837),(1767,37479061866046405432614940),(1768,37479061875055253954797596),(1769,42540285907390561996526975170991505576),(1770,287220224957064503152223617030),(1771,563017031751532604),(1772,1139511872942481555),(1773,75564874335436931207626909),(1774,633901773896676347322996031664),(1775,1153049063459512496),(1776,633900865099139614818897756317),(1777,9445872510600199241902),(1778,74357498236005667501695111),(1779,1153060608197271740),(1780,619039842045572910599080485014),(1781,433314074812499922628091478022),(1782,9445872502352050094257),(1783,9445872510600199127197),(1784,983136),(1785,140200551760044),(1786,1153051262549614759),(1787,1153049061848645807),(1788,8264843959344669401113),(1789,9335151509363181977757),(1790,314473646016437503046470606892),(1791,76473819464163364680687788),(1792,1040432681274671254),(1793,292756517445337105),(1794,19647295310230786880356356),(1795,21103847341169899244127726452871413766),(1796,184665178586136583),(1797,4279914870218672152617),(1798,292749920375586836),(1799,8191340761509778399382),(1800,4279883343371408932869),(1801,9445773411064881676422),(1802,1139516820879048857),(1803,77379775832995202162032773),(1804,292756517445353489),(1805,1076416942568824873),(1806,1022421581367271574),(1807,604186074354952544894001250472),(1808,574474000446755190729370951762),(1809,1153060608063275196),(1810,42540427933790804446468253813784682646),(1811,454896551270359060)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2728372,get4 s2728372 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2728372 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x342c18381e3106d 0x40c2844d0b8d6a 0x38ae671842e9c53 0x16bc3a3862b1ab1) (w 0x19de46a86771c5b 0x23043a4835b1191 0x19c02748c99166 0x13e11584650246)) (q (w 0x19dc3b386071191 0x15942b688ca8cef 0x232e32d89229193 0x19c2491c4ef0ce1) (w 0x96c1728aa70ca2 0x34c61728d309c5f 0x236233bc67711a9 0x338c2184e3199f6))) (q (q (w 0x1d942b6815f0522 0x8ec1834e339c62 0x3fc7194e358866 0x4fc09c8d2500ba) (w 0x302c7004e3799e6 0x4e442f80fb09de 0x22cc71b8603175a 0x1b5421183791132)) (q (w 0x23242cf485f8cee 0x21c43018e2e9193 0x15942b684cf0502 0x23245d6859f0b46) (w 0x16bc2fe89028503 0x3ec4bc88c51c02 0x229c1bc88c70272 0x38bc43248718daa)))) (q (q (q (w 0x168426788c78c06 0x21c45d68e310ada 0x19dc42f82810a7e 0x37ac55342819132) (w 0x218452a839b1a5a 0xdd43578bad19e6 0xa044588897114a 0xa0633b86d510be)) (q (w 0x102c4328d311111 0x37bc167843e90bf 0x217c5a8487187b6 0x225e0d081ab0336) (w 0xdd44308d2d14a9 0x6ac0d088971162 0x19dc36a8281035a 0x23046928e328503))) (q (q (w 0x4fc02e8cf31152 0x218644c813901fe 0x218244bcbe30b41 0x218645982810e9a) (w 0x30d2452c2e90699 0x1d345a848c98962 0x2292140c8610502 0x2a9c1858d1d0452)) (q (w 0x2186368839b07b2 0xada140c28110ed 0x358446c88a5856a 0x23043b28e351872) (w 0x40c07f805d119e 0x22a41408899027e 0x20ca481c1391166 0x234430e88338bee))))) (q (q (q (q (w 0x15741f18da90e2a 0x67c700888904c6 0x1b541bc88cf1182 0x2d463a588ce94ab) (w 0x3ec481828114aa 0x2c2605c8a90cee 0x3c53a8089031a 0x2224091811d0aba)) (q (w 0x21940cf84ed14aa 0x66c14088cf1182 0x4ec02f80511206 0xf3a0c6c6771816) (w 0x12bc61a49038fae 0x1a14177890d0a16 0xa045a8818c94ab 0x1374058418d9152))) (q (q (w 0x22620c3c151030e 0x65a0c6c8b3031a 0x34962c08c0b813a 0x34b62a985590905) (w 0x17c43284ed118d 0x231e3a78899027e 0x15ec241886112d1 0x1abc6928d2d14ea)) (q (w 0x2342698c40b0e9e 0x2a8c30e8833044e 0x674444855d07b6 0x3ec2058d3110ca) (w 0x66c3a788991152 0x17f448b85c0844f 0x76c46886bd0b5e 0x17452a830d03a6)))) (q (q (q (w 0x33cc46382270276 0x22a444c88cf0d5e 0x2da113c5c90dee 0x12f604e8197097a) (w 0x89a463c0371869 0x22cc0c686770502 0x305c46a418d90ee 0xa063048c06844f)) (q (w 0x94462f82830401 0xdee130837a8cef 0x9a252acce10699 0x89c0c642a38546) (w 0x301e31f8938844f 0x942113c2271165 0x10d468e87110506 0xd5c5ad83430d3e))) (q (q (w 0x367a21acabf0446 0x35a261ac36f0e92 0x23f4185852907e6 0x30ec342867d09ea) (w 0x1abc2b68e2102be 0xba44a9859e98bf 0x1bac5c18b630aca 0x4e407d8c5f11b2)) (q (w 0x233c46086af035a 0x32ac21749539152 0x1f82655c19f1c1a 0x1f86219813f0566) (w 0x317a4a9c22312a5 0x88c4678e31035a 0x1f8665b87e09a63 0x2d761d58b5d1955)))))) (q (q (q (q (q (w 0x388433e84f5103d 0x22bc0d6856d1876 0x172439b8d31115a 0x63411389530446) (w 0x179c4838a0a903f 0x23f439083e90c7e 0x1b442b68e210cfa 0x230c11187c11417)) (q (w 0x6341138953103e 0x4e46cc88d88f83 0x233c46081ad18be 0x89c3e086910f22) (w 0x120a3e0c18d0446 0x25ac3898d8f0dda 0x207e444855d0372 0x207a4a9c55d1111))) (q (q (w 0x2d743f0839b0e96 0x1f8636882230d5e 0x317e241857b1831 0x23625cac69b1729) (w 0x2e542f2863f0e46 0x1b441a68dbb07d2 0x199c2f34b958446 0x159422882530b4e)) (q (w 0x4ec486850b00a2 0x3ec5ca46678d0a 0xba433f81d30cce 0x207c1cd830b060e) (w 0x1b441118b5d12a6 0x35b40f68b428ccf 0x48c08e800f066e 0x66c3a5866683db)))) (q (q (q (w 0x22a461c86af0fc2 0x1f040c682271182 0x1bfc3188c5e8ccf 0x1bfe0dc8d2d0e96) (w 0x23042618b5d1112 0x1aa43c885e5109a 0x1b443e086670d1a 0x61a333c18d0446)) (q (w 0x6320c3c0890372 0xebc3dc46a98c16 0x1aa433347c1873e 0x13d437285308ccf) (w 0xed43dc45318ae2 0x77c41b46a98746 0x1a4421a47e1860e 0x4e407d8b5b10c2))) (q (q (w 0x2afc0cd83570d5e 0xa6e1ab829a886b 0x1cea21ac74d0869 0x282c457473b8cb6) (w 0xa6c1118435115a 0x634333860b0e76 0x5c2dd418d844e 0x1ce42c18ac6844f)) (q (w 0x22ca14dc6eb0d92 0x282a0c6c877031a 0xc2a21ac2230c0a 0x1a8c5bc466785da) (w 0x114431f83e90bda 0x1424286893911fa 0x324457b473b8da2 0x339c082890b0c7e))))) (q (q (q (q (w 0x13dc61f481f820a 0x9cc1be8cde909b 0x307442b829519ba 0xbac4a48c75065e) (w 0x36c449c4861820a 0x22be4ee8b69115b 0xbac4a4816110c1 0x172460e88a9020a)) (q (w 0x4145844161831a 0x14241fb884c958f 0x21360828b9316d2 0x38344a9829b11b1) (w 0xa6e08288c10ece 0x2d760828a5b119d 0xea4183826d0865 0x3246563818c972b))) (q (q (w 0x584648829b16b9 0x414457429b831a 0xa6c46048af8ada 0xa6c61a88d48537) (w 0xa6e45481610ece 0x23525aec6b518b9 0x634191837116be 0x235214dc29b02c2)) (q (w 0x181c457437182c2 0x155c26384828c0f 0x222446584130abe 0x1b1409c81a111b2) (w 0x4146f886070e92 0xdc40c681610ece 0x2c7a0b0c8770536 0x14320c6c56d11fa)))) (q (q (q (w 0x424197829b8082 0x1b742978c9486e3 0x1b740b1869b0d3e 0x14be1148dee82c7) (w 0x181e0dc8d8f0dfd 0x18c44b589811205 0x181c1bc8d8f18be 0x233c44489530372)) (q (w 0x181e0b080e11166 0x1c4c07d83e31c01 0x10ba0b1c1630e76 0x14bc0b146ff835a) (w 0x35b452f41638ada 0xf3c38a863304d2 0x58c34586910fae 0x167c29f843506f2))) (q (q (w 0x22cc4608889035a 0x58407086070ada 0x12c4463416396a2 0x38c098850d1272) (w 0x26ba297c56d01b6 0x20ac5d18bdd09ea 0x4f40818cd30ffa 0x6b42d08be10a5e)) (q (w 0x172437b84351162 0x10d62b680e301c2 0x40c700826b1c65 0x6b4297813d01f6) (w 0xde445988c11132 0x38c2e48163086a 0x120a0b1c16101b6 0x14e4251843594f6))))))) (q (q (q (q (q (q (w 0x3404711817902fa 0xf6c4a981cf1546 0xd5c4f4452f9112 0x26bc67f88c88a73) (w 0x16e433d86810e42 0x187448b81db0bee 0x181e2b686af0dee 0x167c0cd81ab10bd)) (q (w 0x22643038b8f0a7e 0x14bc467856d0a72 0x22cc44486d107b6 0x38c07080d70b92) (w 0x23540b1816101b6 0x2a3a0b1c1630e9a 0x40c704452f81f6 0x58e0b188a88a73))) (q (q (w 0x181e0828b091181 0x207a3a4c1051309 0x229c3b3c3f10c06 0x2222303c1630c0e) (w 0x14342b288cf1a02 0x8cc61f804113ba 0xfdc1758105065e 0x7545cc47d798ea)) (q (w 0xc24441885f83b6 0x229e175839b07b6 0x3524458c603115d 0xfdc1fa88a7087a) (w 0x1f5c1ba8c7507d2 0x58c19185c90d5e 0x58406d80e301c2 0x58e46a86070e9a)))) (q (q (q (w 0x4145b4829b1099 0x58e0b188a88537 0xccc19d83cf1c49 0x1adc5058d830452) (w 0x58c300874716be 0x22cc4448df10ada 0x58407081630daa 0x18044578df082c3)) (q (w 0x5860b081630daa 0x10bc0b1c3ed0521 0x58445443338866 0x181e175885e82c3) (w 0x30fa3ebcd7712d5 0x38c4459484d852a 0x2a041f485651726 0x236437587371766))) (q (q (w 0x164439a416182c2 0x217e27a85088e6b 0x1dfc07348a78ae2 0x13dc64e48c78eb2) (w 0x232e0b088769193 0x231c4a184f70a11 0xfdc10289b49207 0x261636a89209287)) (q (w 0x141a4f4c5491295 0x3743b24a0b94a6 0x23f4505872694a7 0x2a3e04c80b09417) (w 0x56a084c1091631 0xb04690415b8f76 0x37407287649633 0x1af449246a98d52))))) (q (q (q (q (w 0x2d460728bfe963f 0x2d7e18382ef1701 0x369259ec3b51679 0x41452c4b9981c2) (w 0x31761758c0c9747 0x387a62fc1bd1c29 0xd12648c62b0bf2 0x317264ac6970d4a)) (q (w 0x164c0cb4c9d820a 0x12f604d84bd031e 0x164e17083630875 0xc62655c3e91721) (w 0x246c34f836303d6 0xb841b185931bba 0x101c5ed4cb787aa 0x194c39a4bdb87b2))) (q (q (w 0x19bc32b8aa68e6b 0x195e1e4878109b6 0x355266ec5791501 0x2a9c6f14ce78b22) (w 0x34c62098acc9a03 0x2dd26a4c65d0cdd 0x74470a4b7586ae 0x15fe2bf8ab89ad3)) (q (w 0x2be255cc1050279 0x19446968af9983e 0x15942864c1f8c9e 0x2fe61058bf89b07) (w 0x13326ccc6310905 0xb3c55340a18142 0x2b346738df2899b 0x367e1f48bbc99cf)))) (q (q (q (w 0x34264638d091a41 0x10c2628c7c118a1 0x314662883ef056a 0xa442188cf50865) (w 0x16845f18aef0ffe 0x24bc24f864a97c7 0x180c166449f9092 0x36a61d787f499eb)) (q (w 0x377a665c05d1995 0xfd47034db18c06 0x36ee17581091192 0xc24084813504f9) (w 0x4d617588c91b76 0x9a21c7c38f031d 0xd645484dbb85a2 0x377646488c69523))) (q (q (w 0x315a556c1151559 0x31042a84ddf8416 0x32e45af88348aa3 0x1746694b5f83b6) (w 0x2b3e02e8ace9883 0x2f8a669c05d13c5 0x36d42ce4be382be 0x15b45f14db58b3e)) (q (w 0x15b444b4be3834e 0xebc15d8432912f 0x15b40d38c3a9bc7 0x1c8414e86489bd7) (w 0x381e33e88fd1be7 0x141c284803f18f5 0x159c2a1859e98f7 0xb4616884bc9c13)))))) (q (q (q (q (q (w 0x33aa25ecdeb17c5 0x30f42194be3820e 0x299c29f839b0b46 0x33ae1f587b0987b) (w 0x37ae07180db0ed1 0x89a70fc74d196d 0x164a113c9e303c6 0x2dc61ea8b710e9a)) (q (w 0x2d326facdf51319 0x30f6375862b187a 0x172e5b485cb0a19 0xc1c17781031895) (w 0x3841858139172a 0x4fa625c6af0756 0x3846258dcd9b9a 0x2c540b14c4b8756))) (q (q (w 0x67c09f842f0866 0x2c544cf876482c7 0x10cc1f682911c43 0x1f02712c19f085e) (w 0x1f02710ce251c42 0x48c1a64e2f962a 0x38ce06d899e9c63 0x135e26b84e10905)) (q (w 0x143259fc19f167d 0x308a71bc10308aa 0x67c6254c2389ee 0x28c438f850c9897) (w 0x342a38fc10515ee 0xeac52b83f30206 0x28c60cf8b3f01c2 0x207a508c4031421)))) (q (q (q (w 0xfcc2164b3f87e2 0x58c081813c9c73 0x8ac7184163833e 0xd443688ca29c63) (w 0x2f44634ca38446 0x2d743548cb89c77 0x38fe5b682c49c7b 0x39060d381af10b9)) (q (w 0x390e37383f50e49 0x125c2d285370ac1 0x158605c817d02ea 0xb342f184bb04d1) (w 0x323c34d86f10de6 0x10343a1864d1082 0x1bce3278aaa8b4b 0x2ba2555c75515b1))) (q (q (w 0x5411f4ad986b6 0x826102820895d3 0x391617586070611 0x1fbc25586810a0d) (w 0x336e3aa8cda8fdf 0x36c07182091665 0x1a2c6b74b3385d6 0x178c026822c9adf)) (q (w 0x1a6452f4e478bca 0x6e460c4e498d26 0x2332726c5531c97 0xd5c4b84e4f8a22) (w 0x67453a88649ca3 0x306253ac8770336 0x38d46254e538aa6 0x7144608a310756))))) (q (q (q (q (w 0x22cc61c88d91ca6 0x38453a813f1732 0x233443b88a91112 0x14f2518ce4d0aa6) (w 0x25c41a2817f0d2e 0xd4417b8d6d0436 0x394e1f8842e9c6b 0x22cc7298d5511b1)) (q (w 0xe6c02f88991c6a 0x8e438989a907be 0x219437685530dee 0x58c44c4e538386) (w 0x22cc61c8e3511b2 0xf7c1cd8e531572 0x1bdc11c87131352 0x29d460c86ed0aa6))) (q (q (w 0x230472688771112 0x1bb42a98a311276 0x16544968511119a 0x18cc1ec871482c7) (w 0x28c63448ca89277 0x222253ac5791a6d 0x2d04070861d1546 0x22a446981db12f2)) (q (w 0x17dc3a7894f1196 0x25744e04ab990ee 0xe6c21f82b3057a 0xc3459088d30816) (w 0x76c07088cb060e 0x21dc44c85f70602 0x2afc1a7832092bb 0x2ae44ae89528643)))) (q (q (q (w 0x226446886b51a46 0x1d3c55f83211152 0x299c31586569573 0x208c55c8d2d0e9e) (w 0x324a32bc74f1572 0x195e32b86ef0f02 0x1874551895d1111 0x348c35a81db1682)) (q (w 0x2afc44c88d111a6 0x195c19088a91196 0xc8672781c50e9e 0xc8232bcce90e45) (w 0x1a2448c43219ad2 0x246635788a89047 0x19d638486750e15 0x196632c846716f5))) (q (q (w 0x4e2384c3b9165d 0x32624aec13d0026 0x16e2109c21308aa 0x1de423f4aa383c2) (w 0xae43dd8b930ad6 0x10bc21883b10742 0x2e7c3da4ab9942e 0xb7405c4b2f8266)) (q (w 0xf6448d4b9389de 0x34ac0268c789933 0x32a61db8e0a809b 0x11fa481cddd1205) (w 0xdc2eb4d698a82 0x1f163e2813d006a 0x10c215cc2b916e5 0xd44d34ba7974e)))))))) (q (q (q (q (q (q (q (w 0xcc44ae813d05e2 0x37765738ba7065a 0x33f20b1c57b02c5 0x258c18d4cfd822a) (w 0x382e180839b0766 0x1e0271ac5fb0b89 0x17ac46c4e4d85fa 0x39560d48a229ca7)) (q (w 0x18261af86091685 0x2c2a5a1c1c519b5 0x18644bb4cdb8d56 0x36fe3068dbe92ef) (w 0x75c59b8271047d 0x2c7e3158b1e83af 0x242a410c4931041 0x14fc33a4e5787e2))) (q (q (w 0x1bac39b8a669cb3 0x131426587329cb7 0x3a2262c1970d96 0x1f742e940e987ea) (w 0xfa44e944cb8baa 0x1f7630e8c328ba7 0x1d9427a85711c51 0x38c07080db0a9e)) (q (w 0x102c1a64e299052 0x29e272ec6d3024e 0x163c2874e5f824e 0x132e3fc84ca9cc3) (w 0x375a731c08b02e9 0x10441f34e658cfe 0x10c21f3c38b04c6 0x1245304e679a8a)))) (q (q (q (w 0x39a617b834f1532 0x39ae0888119001d 0x10aa736c0db0eb9 0x29e2d58cef014e) (w 0x28d411d826d195d 0x29c219842f070e 0x29e35685ab0006 0x79411b864b1511)) (q (w 0x1d8c36f88510f3a 0xe040018afd0f76 0x16ac67787d883cb 0x79437d85b88857) (w 0xe04652842b15fa 0x2fc343852d014e 0x16ac09e813901b6 0x19c54740a78d5a))) (q (q (w 0x7960d78a22817f 0x1afc34f870d0635 0x1bce23386f28a5b 0x1b1c1ad87531b7d) (w 0x1c363598b0a8df7 0x1e2a3ecc9c31a3d 0x9c4219478b9bca 0x16bc42349c384ee)) (q (w 0x3841dc83069447 0x8261d282089513 0x2c2e16283eb16d9 0xb125b6c2eb19b5) (w 0x1d943df810300a6 0x10bc14787b90f62 0xf940be4caf8866 0x68c21943e582ee))))) (q (q (q (q (w 0x16bc71a4de58766 0xb841284e358d72 0x39c63a08bb89cdf 0x9a26dec6351b79) (w 0x19cc3388285055a 0x5c42d34e738716 0x1b0c534823c82e3 0x39d651f843e94d3)) (q (w 0x3702726ce4d0875 0x279a55ec1c9157a 0xf5e51f83d70ca2 0x37b2431c4e110c5) (w 0x1bca4f3c2cf154e 0x18b469e46f38d9e 0x49c369850e9b83 0x49c0db81929bdb))) (q (q (w 0x39e61cd8dd69cef 0x2ae273dc7431501 0xfc43914ab9835a 0x2ac00c813e9cfb) (w 0x197c389401980b2 0x1d344f340ab8e2e 0x1a9419f850e8e27 0x112c04784a4867f)) (q (w 0x2dde3658b7693cf 0x376a62ac2e518a9 0x18cc34586911236 0xf3c3a68b8f1a02) (w 0x194c2c58b76971f 0x1bce2fc86f29bb7 0x2a3a6f9cdf30e49 0x6d472f4e7f80c6)))) (q (q (q (w 0x1c0c59a87929cbf 0x1b7c47d8a5d06fa 0x3a063658400966b 0x1b7c12e8d291791) (w 0x34a60d08b349793 0x34a2741ccef0e45 0x34a6355859f035a 0x10c2742c3f10dfd)) (q (w 0xfc46ee8e8504de 0x28fc21c4e87835a 0x3a2e04c80b49d13 0x2b5a659c6ab1965) (w 0x38c7364e8d87e2 0x1fbe25487ee9cdb 0xa8e1c5827b0545 0x278c07180151291))) (q (q (w 0x2fe27180be93c7 0x53c1a68a21031d 0x38444544e385fa 0x111a455c8ab10f2) (w 0x1a046ad4017802e 0x346a6adc50d0a0e 0x14d268dc6d108ca 0x13fc4cd453589fe)) (q (w 0xc6c19d876a9337 0xab41a6476b85ee 0xab63688229149a 0x130e2618aa50905) (w 0x13fc36085af108e 0xe2c19a831a949b 0x127421a433585ee 0xc4421ac5c50b82)))))) (q (q (q (q (q (w 0x16bc36880d3151a 0x34427e869d0d82 0x29342f240d189fe 0x1b4406780d1066a) (w 0x1792067c6c10b5e 0x1a9c37a88470986 0x1b442d782f7019e 0xc5421a40d18d82)) (q (w 0x3443b580cb151a 0xe541c886f50726 0x16bc36880cf0d4e 0x2222067c6c105ee) (w 0x9a2068c8c10766 0x1b042d78229117e 0xc546a640d3819e 0x32c156834904d2))) (q (q (w 0x34c06786c105ee 0xc7a065c6d10b5e 0x1b040fc85c1050a 0x33c06980cb1b0a) (w 0x32e17b85af0da2 0x32c00785af1a35 0x22fa065c5af18e6 0x17f406540cf8d82)) (q (w 0x34e3688e308197 0x34741e281f915e9 0x46441642ad8d82 0xa601484a48233) (w 0x2672188c8cb1199 0x1c8c14984b50a46 0x206c249842d0e4a 0x1aac1d689110dbe)))) (q (q (q (w 0xcd617e8966862b 0x252a1c8c2c11bc9 0x10bc385828f0916 0x4ce0998b9f0866) (w 0xde01b80350bb9 0x37721c9c74b1831 0x67c1f8842f075e 0x363c4b58482872b)) (q (w 0x22244a983e10372 0x4143a5839502c6 0x10fa0b1c12d1196 0xe4c16785651956) (w 0xf54082874b15f2 0x309422f844e8727 0x384c3018de71c2e 0x1564696855309b6))) (q (q (w 0xf541918a2b0726 0x71409688cb0e96 0x15e46cc870e8727 0x1b242bf87291a5a) (w 0x23040b188d90dd6 0x232c60f82390726 0x58e3a586f7025a 0x264a1c9c0e11799)) (q (w 0x183c67843958cfe 0x2d3c48e44358c56 0x4bc217444f952e 0xcb46be832e8987) (w 0x31b458b89f089ff 0x10b413887048aa7 0xa743c9457f8762 0x53c0ca45dd91f6))))) (q (q (q (q (w 0x1c2e35b8c348d4f 0x3942392c7431a61 0x1af44d9476b8812 0x211e0e18d24905b) (w 0x335245fc6f114e9 0xdbc4bb49938d66 0x26ce3638ad892ef 0x166a431c60f10c5)) (q (w 0x1024156459b8d16 0x18ee2af863a855b 0x32424f8c74d1bcd 0x1d346804a4d8d7a) (w 0x169636685a494eb 0x32a2262c5910989 0xa8c7394aa58d66 0x2bd62058e7695b3))) (q (q (w 0x29e25a7c6931bfd 0x98c6ca4a79836a 0x307e35f8cb6979b 0x2cf2152c60f0549) (w 0x17cc0eb4b3d8756 0x22ee06d88ba83af 0x310a438c74d10e1 0xfbc5d344898912)) (q (w 0x2fe62f98bf8974f 0xafa113c6b5044d 0x17c43e242b98572 0x34741708bb6857f) (w 0x300a35ac2231946 0x3702014c62d0052 0xa8472347c58892 0x33725dbc66d0bca)))) (q (q (q (w 0x14ca612c7410de2 0x32ca299c5550af6 0x2f5261ac39b0c3a 0xec43fa4bd592e6) (w 0x32464208e709887 0x1a6c4ea82a10bc9 0x15c46f94ca38d92 0x32a6693885108fe)) (q (w 0xedc65982751359 0x17d444c4cab8d56 0x148c3834cb791a6 0x18d425245238dc2) (w 0x9b42dc44a58122 0x16ce2d9823e99ab 0x292414e84ad02b5 0x337647d87930b3a))) (q (q (w 0x245635983b91229 0xdf61bf837d0659 0x2fa1bfc0f51a65 0x2b0433640bf811a) (w 0x7cc2358bb69583 0x24942d786cf0bc6 0x11ae36085f91a7a 0x33da3c2c4f10f09)) (q (w 0x12ac3c94925895e 0x6cc70744ad895a 0xd7c6bf4bb78b12 0x2e005812b03da) (w 0x4ae17b83511575 0x7b62fa820b11fd 0x30457383870d0d 0x1e743b1875905e2))))))) (q (q (q (q (q (q (w 0x2eec00d82750b6e 0x14f247fc5ab1ac6 0x39ba55dc1510aaa 0x24e2678c36303e6) (w 0x1c7c2b68cf78ba2 0xe1c3744d01820a 0x9741f58ddc8dd3 0x349e3088cf09a4b)) (q (w 0x2e4a5e8c07717a1 0x80c6134b938116 0x7d60fa82589a63 0x11be326846f12e5) (w 0x29a639e864d14d1 0x34f637885890e59 0x252201bc033006d 0x35f635789ad0d52))) (q (q (w 0x1e2a5dcc7431771 0x1b3c2c3850f1bda 0xbdc4c344fb89f6 0x2c5407e81388f17) (w 0x67c5678c510eca 0x4fc02c82c4930f 0x1d9458a87bd18a3 0x1e3458b87c10ec6)) (q (w 0xe7c1d7810101fa 0xebe0d68e851d0e 0xeba6bfc9e31c09 0xebe7438101130e) (w 0x85c3d7885118d9 0x306c667845b0f5f 0x154a1c0cafd0702 0x2abc1d0855388b6)))) (q (q (q (w 0xe0413783f10dbe 0x3a1c0808d7f04de 0xfc4573878d162e 0xe061d781ad1d0a) (w 0x261e35685f11775 0x4fa4c5c2231315 0x10ca620c1391882 0x18f2636c2bb0762)) (q (w 0x32ca143c2870946 0x2cd2251c621194a 0x14c42cf8a5d02b2 0x17720acc56d0a82) (w 0x334442845318ada 0x31043f9801699a3 0x1fce29c8b811842 0x321a2efc5df0659))) (q (q (w 0xb746dd4c2192aa 0x361634587289aff 0x30226cac6b113c1 0x270c6594c098c5e) (w 0x265e04589969b77 0x290a6e0c3e911f5 0x27544df4a438a96 0x1a4438b49bf84d2)) (q (w 0x1f7629f87dc93ab 0x1c0a099c1330b45 0x37962a3859d0916 0x2c8a6cbc74d1b2d) (w 0x7d2591c2e509de 0xfbc3b141f580ee 0x172c6808b689bcf 0x384e316866c9bff))))) (q (q (q (q (w 0x30b270bc3290ba9 0x1102645c1051916 0x29c63a9843d14e2 0x38c63898a450f01) (w 0x1afc1ea8d151456 0x38c20e8c1d106ca 0x28ae17083d50d7e 0x25f2015c30f0055)) (q (w 0x8142d9430f8e96 0x16ce1b28892840b 0x22a24bec7131925 0x34fc43145b38b66) (w 0xf144544d159806 0x13ac3018c909a7f 0x38c61ea88a89923 0x1c8a247c48f13e5))) (q (q (w 0xe561f8820b072a 0x9024f9c7ef16e5 0x14444754e518262 0x39be07e87ea91d7) (w 0x16ec2dc84910fe5 0x1fce0628b028b77 0xe2200ec01d17f9 0x2ff637382f107ea)) (q (w 0x39ce444854b11ad 0xe1c38e87bb0dd1 0x6540b687d2870f 0x26ea0b6c09b036a) (w 0x1ba6347869706a6 0x39c57283ef02c9 0x79c3d187a10f0e 0xdc448141658036)))) (q (q (q (w 0x1e8e42a88a88f0f 0x110a42ac7fb08ad 0x29c2572c3d51456 0xd9c3a98ab71236) (w 0xa9c4dc43679152 0x2b6423a898d12ee 0xb8422084430716 0xe2e30b875306de)) (q (w 0x23324c6cba31111 0xfa439389b98ada 0x29c420988d894e3 0x246c142866b0c7e) (w 0x1d4c30b84410886 0x6ac3bd44438a2a 0x233443288890ada 0x234c64288b28ef7))) (q (q (w 0x17ac40a88d1190e 0x1dec46c88990d86 0xf241e3838d11ae 0x1e041728405087a) (w 0xe2c22182b3059e 0x234a1c6c5150ea6 0x4145b488af0416 0x234a1e3c8cd0ada)) (q (w 0x32ec0828a69181a 0xbac1c588990c2e 0x226445983c711b2 0xd6c1c58617119a) (w 0x37821b3c367071a 0xd9a1c5c6910d16 0x10dc1eb43678a2a 0x289c1b38984871b)))))) (q (q (q (q (q (w 0xf260e288ce86cf 0xf2445983c711b1 0x233a1e3c61706ce 0x234c46c8c9114d2) (w 0x1c6c1e343c98c2e 0xcbc1f4820b0792 0x2334175810518ea 0xf1e44c85151166)) (q (w 0x4e21e4c0fb1365 0x27bc43243d78336 0xf5c07088890396 0x1a4444c88cf0792) (w 0xd6c36385190db6 0xd9c30b8753078e 0xf1e4c788ce8397 0xf1e1e381b71111))) (q (q (w 0x11d433089890c79 0x14641e343c989c2 0x1b41008976878f 0x38418343d78012) (w 0x11d44bb81d31112 0xaac1cd83db0ce2 0x18cc1eb823113ae 0xb8430b83010cee)) (q (w 0xdbc60b87530e16 0x12fc23a8df4880b 0x101221bc2e10ce6 0x235c38584370c56) (w 0x185c1b3871b078e 0xf1e3a981cb06de 0x31c2202c97511b1 0x103469b8285030a)))) (q (q (q (w 0x110e036823116ea 0xf5c260849d08ed 0x25dc14184010c7a 0x19dc33882ab0886) (w 0x145430b82e10792 0x20542f586c30ea6 0xa0e1b78bc30d16 0xf262038d3d09ad)) (q (w 0xf2413f84130875 0xa0c339847512ee 0xf1c20288d90d86 0x185c0e5836f05c2) (w 0x21dc180875306ce 0x336444441cb8a3a 0x21dc467856d036e 0x1cfc46c88d70a32))) (q (q (w 0x277c46742838c2e 0xa0c4a7853f11b2 0x146439f86bb0d26 0x66c45487530c2e) (w 0x72e28e83670396 0x72c141c5151199 0x9f472889488397 0x31741fa80fd0202)) (q (w 0x2aea1b3c20b136a 0x37945c543c78af6 0x1b7c65586af11f6 0x15b46808c2c8793) (w 0x10064f182d887af 0x190c1088b17053d 0x2b7214bc3f7052e 0x1f8c07183fd074a))))) (q (q (q (q (w 0x114c6f287ff134a 0x308c286867d09ea 0x84463a86af0a12 0x8461758105065e) (w 0xcb41be82951b9d 0xa546e2429f865e 0xdf6175890f065e 0x39921fecd4b19e1)) (q (w 0x101648a83b90a96 0x110e23f8c6b09a1 0x63a23ac58d1bd9 0x207224ec1930992) (w 0x32cc0ed87590926 0x2a246798c671642 0x1aac45480e10772 0x13261778c9a8983))) (q (q (w 0x262a2bdc21b1461 0x374a305c3570c16 0x318443b46619c9a 0x1aee54488888cef) (w 0x2192385cc611151 0x1dee44c873f80be 0x1aea40ec2db1b79 0xee471346bb83a6)) (q (w 0x1c2c444889911a2 0x1aec601494f8602 0x180c1c646bb929e 0x2d0406b88d302fa) (w 0x226446881db1066 0x18741c6c1cf0eaa 0x156c04789e70052 0x112c27583570d76)))) (q (q (q (w 0xa6180832111ae 0x186c03b860b1b41 0x23e22584810012 0x23c01489c90d75) (w 0xc8428888d709d6 0x22a40e28d408053 0xa628d88770052 0x103445f8a9d0905)) (q (w 0x18f2305c755011f 0x186c6b38bd103ea 0x1d54190835705c2 0x1e0448286a683eb) (w 0xe6c5078669091a 0x14fc6198dd70c3a 0x14cc24185811556 0x1b7c00484eb0eaa))) (q (q (w 0xbbc260463d838a 0x2df2260c8a9122a 0x333424784470992 0x23444698bf30b56) (w 0x222431e860f0c06 0x22a446688990982 0x7d420581c514ee 0x146c43b88d90dbe)) (q (w 0xa430588d70d56 0x1d5419080110a22 0xb6c6c58d908053 0x375c1cd843f059e) (w 0x120c2c08aab0a7e 0x1d5429981c50816 0xc8446b88d90dbe 0x76426041f589d6))))))))) (q (q (q (q (q (q (q (q (w 0x233444c88891512 0x236419088d703ea 0x71453b88a91686 0x146c43b41f58eaa) (w 0x1d5404781f50983 0x1140218342811f 0x1444014808e8087 0x1e0431a8d48811f)) (q (w 0x12042018d1d0812 0x2074637865c83eb 0x186c4b6876b1aea 0x12043aa835705c2) (w 0x1874143838c8807 0x10fc51f86550cde 0x253c0e7855b1392 0x13ac2068a991152))) (q (q (w 0x1d54431832111ae 0x19bc31f8792850f 0x32cc0b8861d0aca 0xa1c21f88d90736) (w 0xc8446b84eb0eaa 0x28fc72484e282e3 0x1e040fe8c03129e 0x5c416782e505b6)) (q (w 0x29dc454851b10ee 0x235c201840b038a 0x362c24087550642 0x39e2014c029011e) (w 0xb6c21c408f8dbe 0xd6420581151c02 0xa1e2f088a882e3 0x17e431587130ce5)))) (q (q (q (w 0xf54015438d8e9a 0xae3a6834f16e2 0x1e4a201c357096d 0xc1a204c56f0c8a) (w 0xedc659827584ea 0xff61fe8c688903 0xe9c52484cb0df9 0x168c52e847b0776)) (q (w 0x237c46e85ab0be2 0x15bc2b4856d0dbe 0x186c35a83fd15d6 0x189a1fec1a1069e) (w 0x11ee24584d51822 0x35c61985a3175a 0x1b041cd83bb170a 0x12e40008dd70b62))) (q (q (w 0x26f42b6856f07fa 0x1b7c38d88a90342 0x27ac724885c87fb 0x10e416782e50f02) (w 0x9dc23d85a30336 0x35c1568c33175a 0x32c360839b170a 0x12e40008dd70b62)) (q (w 0x15b436f871b069e 0xf4c44542ad8ade 0x222a25bcaeb1652 0xb8457584b7036e) (w 0x2ca2156c56d055a 0x27aa25bc3d3036e 0x12dc16787811c92 0x2cd225cc40b07a6))))) (q (q (q (q (w 0x297a265c6ab0846 0xd3c25b87810b36 0x34a226ac40b05ee 0xab645483fd055a) (w 0xab41fec54b1111 0x138c1e984d489c7 0x12dc44444d59152 0x2f241fc44b785c2)) (q (w 0x331c3ff87e31086 0x222c44888fb0a62 0x13542d880cb0972 0x1b7c35583230846) (w 0x12dc57585410a8e 0x26e445482ad0a96 0xab646b88a915d6 0xe9c0ac8de519b9))) (q (q (w 0x1b7c3558a5d0776 0x7dc1bf41598a96 0xf4c5eb87e6874f 0x258c44481c90e32) (w 0xeee454853f0a96 0x12de47d8acb14b9 0x9dc25681a508f5 0x30cc2ce85b10996)) (q (w 0xe6c1708781148a 0x16d43448a5d096e 0x167c454834f0816 0xbdc43b83bb037a) (w 0x145c4dc88a9069e 0xff42cf43bb90ee 0x21dc08a83ba88f7 0xa446782ad11ae)))) (q (q (q (w 0x164c4208a06855b 0x61454c43bb8876 0x23b40c2c893064e 0xd3c0c24327869e) (w 0x1f3431287b0830b 0x175c258864b1092 0x2d1c33d86e10baa 0x1aac2a586750e0e)) (q (w 0x228c47a889511e6 0xa2c545821b030a 0xd3c10183c51a3a 0xf4c1cd832705ee) (w 0x298446c418587a2 0x6160c282f7069e 0x1d0c73483bb14c1 0xab40c288d9081a))) (q (q (w 0x22a417b834f0052 0x36f430181f4830b 0x18cc62d840d09c2 0x27c421d817303fe) (w 0x2b94515802b0f1e 0x2dc41ea8bbf174a 0xbdc0c2874d0d7e 0xae01488a9069e)) (q (w 0x5ce5a081db1131 0x320a0c2cc3b0aa1 0x300459b8bad0922 0x311c43c886717e6) (w 0x7d6357889b11ba 0x76c0d588bb0b75 0x226443b88650b56 0x234c46781f511a2)))))) (q (q (q (q (q (w 0x4ea0fac8ef0d5e 0x5c00180e3021a 0x210c3c487f1088e 0x2d7c65286291076) (w 0x2fcc6008b370922 0x226446885ab03b6 0x5e47786f70d5e 0x7fe0db8c9f1b2d)) (q (w 0x140c43b801711a5 0xa4191848d03ea 0x1d3420584030056 0x20c200bcc5f13e2) (w 0x385421d82db0282 0x28420fac74d06b2 0xb6c3c0883102fe 0x5fe3a688250876))) (q (q (w 0x180c3318a831199 0x143a156c3011196 0x11842f4833b0302 0x1a3c156843f119a) (w 0x1d3453a87151c46 0xc0446586d10c06 0x22220bfc1f502fe 0x60643b88650726)) (q (w 0x1384609847700a2 0x118424681ff0ac6 0x14dc0fa86030e9a 0x232c508817f119a) (w 0x23320bfc30103ea 0x36bc29b8199024e 0x155c24141998ac6 0x13bc68d80a50332)))) (q (q (q (w 0x1c5438886730d1a 0x9a46d88633103a 0x7d4465817f0f02 0x296301874d0602) (w 0x2d3c53d881d0905 0x1b44052869b0dda 0xac01480170c06 0xd3200bc74d0816)) (q (w 0x8a435182b10306 0x180c36882cd0ca2 0x23744558832814b 0x4fa0bfc3011136) (w 0x7fc43b870b0ef6 0x66c01583010382 0x99c6cb843b06b2 0x102c2018017059e))) (q (q (w 0xcc6ea40178e9a 0x6840708a57027e 0x1abc472889f111e 0x12446008b808307) (w 0xbbc07085b91122 0x32e441a83070d06 0x89c3f0419983b6 0x16ac0d080e1057e)) (q (w 0x1abc0cc88a11106 0x7d40cc889c83eb 0xe6c35788ef0306 0x60e553828b07b6) (w 0x179c30e846102fd 0x194411488cb0cd6 0xc0409681830c06 0x2a9c16783db0e9a))))) (q (q (q (q (w 0x1184465817e8307 0x19ac2f38e150c3a 0x180c3288229014a 0x5fe167874d0602) (w 0x5fc469817311a1 0x8fa0b9c3db154e 0xbb45af8771041a 0x76c41a8cb90922)) (q (w 0x23bc43a887d10fe 0x60c0bf81731522 0x102c3a686f70052 0x2a9c14583db0736) (w 0x21da0b9c02b002e 0xd640c088990e7e 0x1a5435184ef1842 0x29345c686730cd6))) (q (q (w 0x5cc30786bd0c56 0x102c3a6802b0602 0x2a9c16783db07b2 0x18ac21b4173802e) (w 0x186c55f8bcd014a 0x2a9c167817306ae 0x1d340158301002e 0x2fec6b140178816)) (q (w 0x151c65a40a59682 0x1ec43ef83f882e7 0x22946b0833282ff 0x184c3328dc28303) (w 0x1c320c1c5af06be 0x74c06588a905d2 0x7d63628a468333 0x3c08e85d3068d)))) (q (q (q (w 0x1704017819903ea 0x1b1432f86d91396 0x17ec2d7823d0d72 0x3562017c0cb1152) (w 0x16bc11e80cb0306 0x266c24141998bf6 0x7d4226800e83eb 0x664317862d04d2)) (q (w 0x193c16686b90d8a 0x6662fd85af047a 0x8ac4db804b14a9 0x6b41d686c50332) (w 0x66601780cb1152 0x187446c86df1035 0x16bc5e981991262 0x35620ccc0cb1152))) (q (q (w 0x66417e82690c5e 0x8f40c182cd005e 0x261406585fb0b5e 0x305c716402f91ae) (w 0xbe45980cb005e 0xbc45986fb1181 0x60e2c48e0e805f 0x289a0ccc67f1035)) (q (w 0xec43dd402f805e 0x6660cc830a83eb 0x22a20ffca010635 0x1ac446840018002) (w 0x193434d8c8e844f 0x314c442422b97a6 0x1824005820084cf 0x12c230847105ae))))))) (q (q (q (q (q (q (w 0x1a442f48dc316b6 0x88c140851d0d1a 0x28b401786c506be 0x2332005c6011166) (w 0x18fc5e988d9178e 0x235c513868d047a 0x12e28a86010d6e 0x8062ab855f0905)) (q (w 0x28b428a831111ad 0x12c47883610c02 0x14a40ad423d9166 0x76c5e38d951016) (w 0x1acc36f81ad114a 0x172446088d11152 0x8f41418985005e 0x28b402588f106b6))) (q (q (w 0x8f63008a271166 0x236411e800b1131 0x2c2378a688017 0x12c4788a270c02) (w 0x119c2f3400b9166 0x2654005404b8c9e 0x289c4dc8c52847b 0x2c3a388d7047a)) (q (w 0xab617a88888503 0xd544e88a8b03fe 0x15b46e0888905ee 0x145446b8281119a) (w 0x2c3a388b3144e 0x1d9429c8cae83ff 0x342a140c0e301b6 0xa0409f81390066)))) (q (q (q (w 0x274c1f983ed19c6 0x261446881ad13c2 0xeb411386df119a 0x289c017851511ae) (w 0x22a411e800b0e8e 0x236400586d703fe 0x217a005c00b0e7a 0xd409e402f8ace)) (q (w 0x31d41f7832f187e 0x36c17581ad020a 0x2c11988c101c6 0xeb456e41ff8b92) (w 0x4140ff8a5a844f 0x20520ffc8c10016 0x355a11ec8a906d6 0x7fc11e428187d6))) (q (q (w 0xdbc40a41ff91b2 0x1e0a0ffc8d903fe 0x2c244e380fb0406 0x8d61758234847b) (w 0xbd635982b1875a 0xbac10281091c79 0xedc104431183b6 0x6ec73f42098612)) (q (w 0xbd61f882f4864f 0xbac11a81091b91 0x26c21081948667 0x2b4c5008e628677) (w 0xd3e077814d0676 0xcec0ba808b15a5 0xfc411588d886b7 0x2332115c00b07d2))))) (q (q (q (q (w 0xdbe28a8361927e 0x205460788d911ae 0x22a400586c506d6 0xacc4914393944e) (w 0xfa455c8cad10ca 0x23643268a690e7a 0x26140058a27127e 0xeee28a88cd0c02)) (q (w 0x193450e82b31959 0xf163008a27130a 0x13bc1e288af11b1 0x20341158e1910ca) (w 0x233408283bb11ae 0x289c00588990a2a 0x23041c98601130a 0x584141422b8396))) (q (q (w 0x2614096822b0602 0xeee0e588c08727 0x1acc1758309075a 0x8ac0ed839311ae) (w 0x24fc1dd43c58016 0xa0c467889903fe 0x14644c2800b078a 0x2f1a1e2c39311ae)) (q (w 0x22644ff81ff0c7e 0x235c28c88cf11a2 0x23344c283c50726 0x80c19741ff8a2a) (w 0xbac201c46d1472 0x261414181050456 0x10de1e288d10016 0x10dc71a81d30619)))) (q (q (q (w 0xe4c46b86b305d6 0xf14468800b0456 0xbac104832e886f 0xe4c46b81d30d66) (w 0x2c141810503fe 0x8ac21b80e301b6 0x100c71a41ff930a 0xa0c08288d103fe)) (q (w 0x2614005822b05d6 0xb64487400b878a 0x8261018b8683ff 0x1c12115c0db0271) (w 0xe4e35983b71b1a 0x2a9456e8b330f69 0xdac45443c585d6 0x100e1f889ce86d7))) (q (q (w 0x8a21bc3eb1bcd 0xf4c454446f9afe 0x319430f880287a7 0x3740728ba11322) (w 0x215c33a867d0dc2 0xbac1dc8b9b1bae 0x12a451244718d56 0x12a61dc84711bae)) (q (w 0x302a25bc78f1151 0x180c58044b98b22 0x1104266843c8997 0x13566dd8ce2899b) (w 0x138e32a8aed0e55 0x1d6a29bc58f0df1 0x1d8445445518d66 0xbee17d88a88abf)))))) (q (q (q (q (q (w 0x2b322b3c5410b3d 0x107c69e45818e7a 0x166e3a6893a8b27 0x15b42e48e0718f5) (w 0x16e400f8bb08b6b 0x187448b85ab1776 0x200c3f683d51232 0x385a00fc8d30dee)) (q (w 0x24e439088b30cf6 0x19bc31f8955189a 0x234c00f89811046 0x133c3ff884f0b6a) (w 0x225c2d08c3b15de 0x1d342b684410336 0xf6c4448aa7059e 0x175419488b28b6b))) (q (q (w 0x1c8407d867b069a 0x18fc1558c4d1272 0x7c4c088230cde 0x30ec577853f099e) (w 0x1d3444b859f0b42 0xf6c4448aa7059e 0x234c2b683d91236 0x22cc09a8898803f)) (q (w 0x68443b8a911306 0x2224553839b0ada 0xf5448c88a907b6 0x22cc1888898826b) (w 0x16d41ac836d11a2 0x14fc26788cb071a 0x4d42cf85a1003e 0xf5444488a91236)))) (q (q (q (w 0x1d342b683db07b2 0x1ffc4278e06803f 0x225c61d8aef18f6 0x37dc24141358ada) (w 0x12245c78521059e 0x225c2cf85a10a7e 0x4d4301888912d6 0x7c3a6856d0dee)) (q (w 0x198c72341358b92 0x392452f87110d46 0x35bc5d782cf0dde 0xfa443b843f1b2e) (w 0xc8c301818d115e 0x4d40cd801f0e9a 0x29dc70a88ca871b 0x96c43243d98e9a))) (q (q (w 0xe344448603034a 0x4d40cd83d91166 0x160c1574135803e 0xcbc5fe80fb11b2) (w 0x361c44c820b1c8a 0x39443b82eb0516 0x215c385815701ba 0x2a9c1ea88a91232)) (q (w 0x10fa0d2c1550736 0x31f446883e90e26 0x361c45488990622 0x1c7a0e8c74d03a2) (w 0x23641f4890b1a0e 0x67443287cb091a 0x1d340e88877020a 0x7460b184c0833b))))) (q (q (q (q (w 0x22620cec19d11a6 0x23646ba8bfd1c8a 0x19440ab80dd01ca 0x246446988570cb6) (w 0x69414582cf1152 0x6741cd8aa707aa 0xb8421f40dd8e9a 0x32045c8889907d2)) (q (w 0x2aac43b8565020a 0x22241ed84eb0a36 0x254c0e888d30e9a 0x307c646889881cb) (w 0x234406e8b991152 0x7143a7897d01ca 0x37646983d7119e 0x395c072c5d11915))) (q (q (w 0x41438f80dd1182 0x18fc72b40dd91a6 0x233c3a584eb0cd2 0x172a0abc1050e92) (w 0x23044be88cf0ada 0x17c4468891702ae 0x1bdc46980dd0bde 0x58c46740dd820a)) (q (w 0x3742f788af02af 0x230409a815682c7 0x37606e81630ece 0x2fe40abc3651151) (w 0x23444fb81bd14a2 0x7c09a89f111a6 0x37443b874d125a 0x180c0c6401f9132)))) (q (q (q (w 0x24b41f8850511a6 0x21dc44c801f1182 0x374260401f81ba 0x23f42e889ae826b) (w 0x32844698163989a 0x4d4467856d031a 0x4d600f861b07e2 0x4d4460874d1305)) (q (w 0x7e06e8877003e 0x2e5209ac0fb1219 0x357a0cec19f01c2 0x270c219881b04da) (w 0x30120d2c3a90d5e 0x1f4c1e741d18a7e 0x14cc241896b011a 0x70c278874b1b1e))) (q (q (w 0x92a0e1c15512a6 0x92e44482ad0132 0x22a212dc3dd1151 0x7ac45441f783ee) (w 0xabe18c88a883d7 0x22a2188c31d1151 0x23dc45443198696 0xc6e18d88a8863b)) (q (w 0x22a21a5c3551151 0xc7c454435587a2 0xc5e18b88a8863f 0x22a21b2c9131151) (w 0x3dc454438d91f2 0x3be07788a881ef 0x22a2076c0ed1151 0x1b0445440f581ea)))))))) (q (q (q (q (q (q (q (w 0xd8e1b188a887a3 0x22a21b4c3691151 0xd4445441f183e2 0xd4e1a988a886a3) (w 0x22a217bc2f71151 0xf2c45442f985f2 0xf361e688a88797 0x22a20f9c1f31151)) (q (w 0x7ec45441f983f2 0xde6180837883f7 0xdca1bac30106e9 0xc040fe43738602) (w 0xf561f088a883fb 0x22a21ebc3df1151 0x27e445443d992de 0xf7e50288a887bb))) (q (q (w 0x22a21f0c9bb1151 0x28044544489938a 0x16d651688a8891b 0x22a22dcca631151) (w 0x280c45445bb9566 0x174e4d488a88b97 0x22a22eaca931151 0x29f445445d7950a)) (q (w 0x17ee53588a88bc3 0x22a208fc11f1151 0x20f44544601948a 0x8e611c88a88c13) (w 0x22a2305cba51151 0xc4c45443c18782 0x176e2ed88a88627 0x22a2309caeb1151)))) (q (q (q (w 0x25fc45446259252 0x18f64e888a88c67 0x22a2322c8931151 0x1e5c45440398072) (w 0x19764fd88a88cb7 0x22a2331cac31151 0x2dbc4544665942a 0x19d653688a88cd7)) (q (w 0x22a2347cb611151 0x2c3c45446b196d6 0x1aee4ad88a88d6b 0x22a235fccb11151) (w 0x14ec45446c198c6 0x1b1666b88a88a77 0x22a236bca871151 0x343445446d99a22))) (q (q (w 0x1c2e5ec88a88df3 0x22a2386ca8d1151 0x35cc45446158c2a 0x1c4e56988a88e23) (w 0x22a206ac0d51151 0x351c454471998d2 0x1cae4a388a88e3f 0x22a2079c0f31151)) (q (w 0x20c454474f929a 0x1d6e6ec88a88107 0x22a23b0cd3b1151 0xc040b0476798e6) (w 0xa9615288a882c3 0x22a23b5ce1f1151 0x382c454477195f2 0x1e2667e88a88ef7))))) (q (q (q (q (w 0x22a23c7c3011195 0xc041f247979a66 0xf9629688a88603 0x22a2067c0cf1151) (w 0x11ac45440cb8196 0x14b63c588a888d7 0x22a21bfc37f1151 0x2b94454412b8256)) (q (w 0x1ba637488a88f17 0x22a21d3c3a71151 0x349c45442ad855a 0xd3e1a788a88fbf) (w 0x22a21adc35b1151 0x2c469424b8496 0x4ea3f1c8d50fc3 0x250c65f47e785b2))) (q (q (w 0x9f23f6c2eb065e 0x38c708427d87ea 0x26d41fa87ec902b 0x120a3f6c1d903aa) (w 0x152c238481d8932 0x15ac254859c88e3 0x1c4a238c54b08e2 0xc7a254c48d1476)) (q (w 0x19d21e5c2f90796 0xe840fa459d86c6 0xd6c19d848c83eb 0x264458a899e8677) (w 0xfb467187b50a72 0x2ce46f188a5159e 0x30ec1fd435b834e 0x66635981988ceb)))) (q (q (q (w 0x208e3aa82e11acd 0x1c7e1f8871f1181 0x144446680e515ed 0x30c2072c71f155e) (w 0x174446948258372 0x2da4457850d1272 0x15b408288990c36 0x22c44694831919a)) (q (w 0x15b40828b690416 0x235a418c831119a 0x22b4286483381ba 0xbe4589483d96d2) (w 0xdd424284830dea 0x10f45c5864f0f02 0xe6c13b86690ce6 0x14fc61987070c3a))) (q (q (w 0x15942b985710b4e 0x23043aa81c5107a 0x180c40f8b3f07d2 0x1b540828323025a) (w 0x235c36f86ab09d6 0x322c62b443d81ba 0x4144698cb70416 0x2334119843d0466)) (q (w 0x120a21ec831119e 0x30c429985a79b62 0x1d540e282e11112 0x1c7c46085650e12) (w 0x41440f8b3f107a 0x186c46680dd11ae 0x193e41888cf09d6 0x1d5441187dd1831)))))) (q (q (q (q (q (w 0x1bd656380e48cd3 0x19a46ba8565180d 0x23043aa81c505c2 0x233c32788d30dea) (w 0x37446b81051062 0x71621e8899119a 0x193e19586831621 0x19a646889f71ac5)) (q (w 0x1daa37ac27119a9 0x1444467471f8f22 0x10f43b5c0010eab 0x27c446885f7003e) (w 0x30b4466401f9c62 0x21bc39786cb0aca 0x234c105892f0c7e 0x7c46c80391766))) (q (q (w 0x38c44f888d10e9a 0x55c0de878a803f 0x1c7c44c801f10ee 0x1cc4740401f8e9a) (w 0x1614394403991b2 0x2a221ec6cb0de2 0x32ca054c8d90e62 0x7541db823f04e2)) (q (w 0x1c7e71889f083ab 0x1d5c31f8beb1959 0xfc40728e7d119e 0x184436a859d1182) (w 0x167636f86f70e36 0x34141d88173119d 0x1aac38280e51cfa 0x3a072cc330dbe)))) (q (q (q (w 0x11401282af019a 0x1f7c30a83630cc6 0x167430e80e51182 0x15da012c1f307a2) (w 0x3a1474381f50202 0x2abc25788cf0c86 0x17d45ce851111f6 0x3361f881c50a06)) (q (w 0x11843e284fb0905 0x17e42d786f307a2 0x33417a876b11a6 0xbd60e285031132) (w 0x32b42cb82890aa5 0x144455788cf035a 0x23441f881c50dbe 0xf0c31f8aae89f7))) (q (q (w 0x7141f888d309f6 0x10bc1cd802489f7 0x233c44c81ad13a6 0xfc40e28511019a) (w 0x187c072402589f6 0x15a41d883ad1492 0x2abc47d842f1aae 0xbd446788d1035a)) (q (w 0xfc427d8511004a 0xc844604025838a 0xfdc46b88cf1166 0x32c00040cd87e6) (w 0x1a2434c831081cb 0x13ee105864e85eb 0x13ec1f48d651a71 0x18b430785be8aa7))))) (q (q (q (q (w 0x134c00c45978892 0x189a00cc2c5012e 0x1c1c40d80978926 0x252a269c3ad0d66) (w 0xb3c21d459d8a52 0x326452842cf8e86 0x35aa266c74d099a 0x126c1804615886e)) (q (w 0x18b404682dd0b86 0xa744da4301961a 0xbec18d449b8532 0x264c0ed80968c4f) (w 0x198204bc25d1016 0x32fa327c359175e 0x120a1dac3a3076a 0x19fc38246618b12))) (q (q (w 0xee42a585508cc7 0x150e2a189e88773 0x154631781f90b85 0x30b44ee8cf70535) (w 0xa6e071856d020a 0x1eda1dec6950779 0x35c52d472f8e86 0xae615c84328ed7)) (q (w 0x37aa0ccc3ad0331 0x5623c5cc410a72 0x135421741598ada 0x1ede3a08a9c89ab) (w 0x1f94284810507f1 0xfe64ce8ca909ea 0x7de12d81f7063d 0x337a3eec1f9063d)))) (q (q (q (w 0x13cc0d280db0fd6 0x1f7e5d38d2505d6 0x1f9635880890129 0x150413882890b39) (w 0x6b46c984330a8e 0x1b7c1d689111036 0x15a42b3459d8d56 0x208e3578ae0903f)) (q (w 0x5f2418c39d0ccd 0x26b2420c08901ee 0xa34674426d84da 0x484287428d9696) (w 0x26d2090c6d309fa 0x243a107c3f7041e 0x2e6a427c9b5007a 0x138c1e7485d8cfe))) (q (q (w 0x217e270863112d6 0x21be3a583d50e29 0x23522acc55912d1 0x318442b48758396) (w 0x25043128aa10736 0x215c14a8b3c8c4b 0x7c630890f09e6 0x2334082855d12a6)) (q (w 0x1d1243cc51110ea 0x21d443c86250d12 0x189626088d90dd6 0x130431280dd1199) (w 0x226206ec8750a22 0xfbc675436d86da 0x2f427f890f0f4e 0xdf2002c2eb000a))))))) (q (q (q (q (q (w 0x31d406d88d307d6 0x5860968161020a 0x13061fb8dad1369 0x13fe66987650301) (w 0x12343a784b7001d 0xbdc3628ba90d12 0x1232312c3511b02 0x3dc1c6812b0af6)) (q (w 0x4ae1a886251b16 0x12b432085730965 0x12b638c8898871b 0x208a259c3f10629) (w 0x1d622b9c2eb01c2 0x25122bdc0fd0202 0x18960d9849d1442 0x13fa362c05d027d))) (q (q (w 0xc03047199802 0x2d2c15b4061821a 0x1ffc23f84d503ea 0x1b7c0d78779103e) (w 0x96612c8898856f 0x13563c88e310635 0x1d1634686a30635 0x23320f9c1f31131)) (q (w 0xbec18847598a2e 0xd541d3487581da 0x3b417d84d4874f 0x7ec1bf42fb82ae) (w 0x3b6076862686ff 0x1c4a26ac11b0d81 0x189e51b86b11172 0x1aa43cc1bd0999)))) (q (q (q (w 0x6f4035c00f0226 0xb845e5411382ae 0x21f63cb815703d6 0xfa44678c7711b1) (w 0x235c1e88b050872 0x6f408982fb01da 0x21f40ab87970eb2 0x23640ac888881db)) (q (w 0x235c3c08d6f119e 0x44e3ac84230f22 0x55c08986010f01 0xe9c1bf891b1796) (w 0x235443e815701da 0x44e0de85b281db 0x146c089851d01d9 0x34fc48d8a4e81db))) (q (q (w 0x3b41aa8157037a 0xf4c1fe808e8227 0x23e0768e3111ae 0x23c46a87530225) (w 0x44c3a188d8811f 0x2352047c92d011e 0x2362076c51d0056 0x235c0de85b302b2)) (q (w 0x258c46788b3003e 0x108c28e80ed11aa 0x23e28d808f0eb2 0x462034c0691131) (w 0x95444c40ed85ee 0x196434d8e7a8227 0x80c64b41198b16 0x4142f185e508a2))))) (q (q (q (q (w 0xcc4228820882af 0x55c1de83e915ee 0x55e364864d020a 0x1ca20acc11b0df1) (w 0x82637586cb0b1e 0x10cc1f682bb0f75 0x9564528ca7085e 0x65c0c980991b65)) (q (w 0xdfe25a815a85f7 0xe9e33f8a091cfa 0x10bc0ce828f106d 0x4fc09c84330066) (w 0x67607083ab0d5e 0x213c25ac01b1c75 0x21da2d9c90f0b17 0x34f424146018b76))) (q (q (w 0x1d043db88250cff 0x233c366841f0b06 0x67c4448601035a 0x6b446746f98c02) (w 0x21cc6fc887a8e53 0x1ca639488768ea7 0x35b41a486890b95 0x1e5e17b8043008a)) (q (w 0x390443481a31119 0x9c17a86c101e6 0x66c07a814500de 0x3d608a851b06a6) (w 0x68e3cb8a19001d 0x1b0651e86c707c1 0x39023cbc1a712c5 0x1e5c0cd814500f6)))) (q (q (q (w 0x68c1a98115125a 0x24b43cb81450dd2 0x3d408a83530336 0x2240138d7881eb) (w 0x6a4007886509ba 0x48c07a819b10ee 0x10a411f41a3823a 0x159410185f511f6)) (q (w 0x25c415483431132 0x74c6b681a30336 0xbd42e588d7091a 0x1a2417b83d90e56) (w 0x234c34b8693078e 0x68e37c88d90da2 0x2a3a154c1230559 0x63c241816b09ce))) (w 0xf1c1a08045108e 0x5ae04c86970d26 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,8412152194057900466201),(2,252559415088166876883751968787),(3,1148557009711014095),(5,2040039),(6,85772108734599),(11,1144053406526529657),(12,27771541841931476980144017406425353823809196572677),(14,405366852517666837),(15,1139516816717439028),(16,247720521641435143),(17,7674638256168252850309),(18,4686036011200463429657),(20,123708011634809),(21,106115153993780),(23,53332421566486),(27,47832446869511),(28,118210453405822),(33,855785096552194183),(37,1044962121573064870),(38,140203236565127),(39,127005875118215),(41,144128933447737351),(48,5639163528149804608873601035214854),(50,779215654804922503),(52,84121834545192),(53,6789122479188067106948),(58,6789122481387425939589),(65,1148557008301686836),(66,468430992672219143),(71,12953264180),(74,932341890627543180),(75,110016861793418370311692329),(80,8781650092566125265031),(81,8301967182757513920662),(82,802221719743082816760656986121),(83,11053765911278395513224116004376012862477236879379),(84,1108003718786424958),(85,9335178535360335151292),(87,6457112614906776092808),(89,62870636581021727692275848),(95,923325895078453383),(97,4021840617514677665836),(98,468396903785209861),(100,391843405895991315),(101,127008962437172),(102,572025328839942191),(103,1044961022799355956),(104,105563586273341),(105,1040435979809603719),(106,6936804520367957893172),(110,139103321989175),(114,69822218027972258880102425),(116,69826370822199),(117,86321931657350),(118,8523224525000831721524),(119,86321663205428),(120,1148557008771539137),(121,6789185535630768283700),(122,824242848810827809),(123,86321663090740),(132,391843407506776071),(135,10268893316),(137,8560118003803140194344),(140,9408884439713444389057),(143,118208037281844),(144,999917328065290387),(149,855784545857019956),(153,2535588431865418743148354831089696),(154,83019436843059),(171,77077581330136376671658009),(172,9408807852128613900340),(173,4095636594410358423596),(174,76471494859125663271723153),(175,69825297129531),(176,5131665050937782222727290346971140),(177,38387195238944507204976679),(178,16617114677895795567237251366784270357),(180,8781690611216795689105),(181,41044478365156632136833773700744618119),(182,67103057689934427164221585),(184,8523265060148270596249),(185,314474553005990655443782287404),(191,2361467000100808409132),(192,14905541204447678767136),(193,9408825870374608806038),(194,307038449662306733038468595740),(195,68007870329103000978653317),(198,70126220505421030774784055),(204,563009331411722260),(206,36572404358780489159614468),(209,41044478367637347807961979979781537825),(210,4612230989719984775200),(225,139103321694353),(226,963840147366273049),(229,2040001),(232,140202833223773),(234,314474553374930016325123514406),(235,4280108551390592573478),(242,436884902009708561),(245,95119098552372),(246,4464575975085928947734),(248,92919806599220),(249,125905154768936),(250,1842040971433844782),(251,73751042816591677388529716),(252,125905692565556),(253,125905155432500),(254,774711505958502453),(255,14646994047942407692292),(256,139103053660317),(258,3837170492802037260324),(260,1153061709319880919),(263,571987392802971655),(264,171523084570013731905919339154145211228185),(265,463918594066161671),(266,727940178971584252433408524294),(268,30829748465705265861550086),(275,562985691240636436),(277,238708374114582547),(282,35061247124809994245414953),(284,16442687540),(286,4706091023448653364388929567383605),(293,515036255462075345408954368028),(298,15090008645184774283296),(300,8560118009300698333224),(301,103915459944500),(304,220455974060076),(307,55011880739619910873260086),(310,4279914871318385139757),(314,490925348289355796),(318,314455812589526081664652034054),(320,562985691509088288),(321,2039894),(323,9445872513896452309044),(324,572025876515348512),(326,4685968447862754123823),(328,1819489987478298665),(331,572013781216280623),(333,314466089639593440526574231573),(335,307028474806638644704122732566),(337,12819341489),(338,140204712960052),(340,824241754936344604),(342,81922609283100),(343,9002857885867223318580),(344,37783211800350326656507945),(347,38388007003771790145626129),(348,222853690697250030531155279904),(350,3837377657284981891077),(351,36573806527539157284364295),(355,108312969494662),(358,1044962122311065775),(359,9408708776786176442543),(360,5152286701149666038394332898271368),(364,1787959290313760772),(379,12282388532),(380,12550823988),(381,67102393472022190935384196),(384,2810209715104670895458106916153251977264955445),(387,32988905898004),(391,9335124485567065891024),(392,9002839868169239298100),(393,140204712501300),(394,38388007003774538052255797),(395,846777896022474804),(396,828757449729155124),(397,9002857885867223187508),(398,9076653869361651695668),(399,9002857882567748780084),(400,139103321989303),(402,1071986469256954001),(403,936832844864520327),(409,19275570669467138876206304039742357508),(410,860288146155643045),(413,631416521322197805518631870516),(415,74357129229051205103542439),(417,855785096552431766),(421,136901614297140),(423,77077212075463598836686900),(424,101717107875892),(425,101717107744820),(426,106115557072948),(429,314466089639638480371205775385),(432,7895778489426350972983),(433,106115288604724),(434,6936696433976699617332),(435,314473343821916600690245181465),(436,101716168220724),(437,136901614182452),(438,106115288473640),(439,9187050574586019586103),(440,423386197420032007),(441,9150449853405433364533),(442,9150418326557834805301),(444,9150449853404493840437),(445,4648863265240792809516),(446,255033179546553311831286497284),(447,4095636603756207259692),(448,314473343748102608295335100441),(449,1148555359436914878),(450,37782953708079925550268453),(451,4575346525265165926444),(453,77380292229231579166408861),(454,4686036001306335371334),(455,7010614031154278482062),(456,562985690300915729),(457,563017027187785773),(458,4685968447310448222249),(467,2576118579079108587659262788223020),(471,4685909879623900176409),(474,151045309478398148029513392132),(476,563003283292266516),(477,2039872),(478,1148548762098712766),(480,1148557008100057140),(481,130857387729111),(482,309503145848709327832360493081),(483,1126023616599310493),(484,2576175541247168623990706113273909),(485,9002853371271070253108),(486,139100906020916),(487,139100905914525),(488,16443547700),(489,106115556941876),(490,139100905775156),(491,139100905906228),(494,9002857885867558862900),(495,1121499673590530100),(496,74357940746170611323273268),(498,9482766002593492795444),(499,9408974489714014150812),(508,1416248422427171174350860178514279040777830425),(509,314465183056012789434441646124),(510,85770296369245),(511,76473561164703735578198173),(512,119990351956544902012280855),(513,4686035980413466746912),(514,4612231007312170688537),(515,140200686117036),(516,572025878662996015),(526,140203236540631),(533,3837386693622905561120),(538,139103590695076),(539,1751935993403334700),(542,1153061708313092311),(545,1010278759292085874705953980433),(551,906210194384796718875747663942),(557,572024229395554366),(558,119861197504711),(561,118210855846020),(565,71939794170730649237241908),(567,7674683292164526555269),(568,309521583406448604964677025821),(570,968389382498730167),(572,1148553160883183793),(573,702630267856863264),(575,224306412503116),(576,4686036011199658041364),(580,9334881264244320411700),(582,103915527053364),(583,563017031415865413),(586,4021840609816753848364),(588,1153052362061488304),(589,61026586763311),(590,932349587209011350),(591,118479379365666524575940649),(592,140203236368577),(593,314474553374984087561957031981),(594,8117504253867792375965),(596,631415917375810344716061515828),(598,1031427681042202664),(601,38388007003774538052198453),(602,1365185175439756402694),(603,9002857885867223064628),(604,9408771827179080302737),(605,77380034150470326601253037),(606,4685909891719199268893),(607,77380624464302782478155950),(608,572024226576769071),(609,2398355985746165424149),(610,9408807865323961450646),(611,9445881522749001294014),(612,4501528025423814238227),(613,130857387614374),(614,139101174431904),(616,436900846203306001),(617,110016861820443816769265708),(618,9076766458802043297844),(619,1786065),(620,932333093527847048),(622,123709689569425),(625,77380661420849021664755887),(633,30240126844950),(636,1751949738842415122),(637,3837386676580274069545),(639,314456416978594864540265103366),(640,1148538315932745878),(642,38387232159450402621153321),(657,563013731471810620),(659,4280086028997496553522),(660,572024229395554336),(661,1801492083522560018),(662,7932928714642998607924),(663,828762940978290711),(664,572025878663061551),(665,1153045214363517085),(666,74357940935342691024519315),(667,1153061708849930412),(668,391835709717291015),(669,1031424930250530868),(673,29319882571365127322697757),(680,1044961020786090036),(681,633902377325937933076073472041),(684,1153060607928934588),(687,1121500773102043188),(688,5111632738773631978111855227928712),(691,563003286044237856),(697,4464404830053617344537),(699,1837515932202229766),(701,1751930493294796804),(703,4612235521357964099629),(704,140204444344510),(709,153521189556928375632842383381),(713,1153061708849963191),(715,134155788370125),(717,139102986444973),(718,38388007003771789273112601),(722,1148545463832027319),(723,1153048512831258800),(726,216060880781411),(729,18740379584585983353618453),(730,1153058409375260724),(731,5922750837791199965689772211765252),(732,846777894210412596),(733,140200014716980),(734,1153060608197230779),(737,1062977070777794724),(739,21103522817663573781386730943262277636),(741,9002839868169843277876),(745,139100905914420),(746,9408668240540165390388),(747,9076626847213594787892),(749,140204712845364),(750,69827377741871),(751,391851654649405462),(752,8449437545956878884916),(755,1071984270166769830),(757,140204444524728),(765,1022420481855488052),(768,140200013889560),(771,1764713253186938012756388855562244),(772,604183654732187160241427783732),(773,1139516820878950452),(777,118210453495860),(778,247607655226182268162763169796),(786,57430138351365318950174864),(787,77076695566629534834950196),(793,9445872513899069415476),(795,1139536613564719249),(797,9445872489157440684189),(798,1121500773101920308),(802,1148524020200898612),(803,633902378211985201893505482950),(807,633899657538392573543294886041),(811,4685968447862754230310),(812,9408884439714182652111),(813,1148536114828992564),(814,8449437548707335872564),(816,140202699505868),(817,563013732343971891),(818,8449437545957482864692),(819,522450546083667988),(820,8412260290347984781348),(821,84122639843380),(826,2576106208444461033808192818479136),(827,85772107948053),(828,3318039),(831,9445881518898026217662),(839,8449437548706731819060),(851,8191210155471317213326),(852,2250741493063529701382),(856,1148515222295814196),(858,1139536614906896436),(861,1153060607525888052),(863,1112492474402897972),(864,9187307311654174359604),(866,184665178586120197),(875,76473819184913245789143092),(876,1139511321576022068),(889,127008962699471),(890,4280113054993776779309),(892,1148518514655920161),(893,136904567169207),(894,1783495277937418316),(895,436884902144081945),(896,1108013067185807526),(900,4612230984222426505241),(901,1139548159778988084),(902,8523251547150365147188),(904,5608481308422950846488),(905,1148513574035103796),(906,1153060608667254972),(908,21103604058719614348968641140684431378),(911,139103590424628),(914,17114456257),(916,123155503390753),(919,9408965512751597732015),(920,14967038078),(921,631423777755100336306609701014),(922,140204713124047),(925,571983915489803958286568579094),(927,79167588868105),(930,1022420481855356980),(932,4685909891719199383577),(935,9002857885865813893172),(937,1008892088639037473),(938,1761376),(940,1253462),(941,1139511871331786804),(942,216055242866692),(943,70126220825214540153864254),(944,140204712976436),(945,213858904293420),(946,222652312633348),(947,1044961022799028276),(948,224851335888900),(949,671089675154432022),(950,1475820599486753849348),(951,3318025),(952,1153060607593136180),(953,1148536114828992690),(954,3285261),(955,121502545199136),(956,563003284902903825),(957,604170356326697856800236478516),(958,3350799),(960,12953534641),(961,70126220933327874010955926),(962,8301823051074750234764),(963,232759023551595153349777989636),(964,1040435979809398836),(965,15089828494601804316697),(966,571992890495336480),(967,1139537709519003701),(968,16980549684),(969,69827377872990),(972,3318043),(973,3350817),(975,3219749),(976,3252517),(977,77078282130749906077515828),(978,77380661402830224840327313),(980,3252519),(981,9408974512256620175567),(983,274853519207667371243443904518),(984,216057927548972),(985,14646976032994075500562),(986,217707194990636),(987,140202833731774),(988,222105241501740),(989,224854020571180),(992,1819489987679600669),(993,3285297),(994,134155922612429),(995,968378385771675814),(996,213861052039244),(997,140200686092433),(998,216060075294796),(999,220458121805900),(1001,936844940499099788),(1002,1153061709118619823),(1003,9445881522746249633949),(1004,74356059178275094559817878),(1005,3837386691975785865248),(1006,73752924452052736723288116),(1007,1393961282374846810076675577717947268723687428),(1008,2039910),(1009,983142),(1010,77076658673141387415822388),(1011,14646962506250126950404),(1012,463906499438460975),(1013,2089231806845254059076751080964100),(1014,38385424153325907137044505),(1015,468430991934496847),(1016,3318085),(1017,257507245719818253582884552710),(1018,292766964148019217),(1020,3252551),(1021,3318087),(1023,222657145061452),(1024,1824007332880343058),(1025,217709342736460),(1026,1787978535861379090),(1027,69826371084375),(1028,1837518131762454546),(1029,563013729055580196),(1030,17249017980),(1031,347128892523393005904729613722250339909670),(1032,68725651431484),(1033,3318097),(1034,4279883343371408973829),(1035,119990389124779569299734578),(1036,224307217989731),(1037,563017030878896181),(1038,9445804950008584847536),(1039,572025878663094304),(1040,4021822604766240948252),(1041,4464404828953904390164),(1042,1153045214564819101),(1044,3318109),(1046,1139538264443338957),(1048,522453294862737428),(1049,4686031507602312454169),(1050,3837377668281373466665),(1051,287220224957064504800886964228),(1052,287220224957064504802296365062),(1054,70126220505419381507285014),(1056,66497856775238581174181940),(1059,1013423728363749521),(1062,30829932870091758138081284),(1063,34088551882759),(1065,9445804950009323200717),(1066,1824005133320118278),(1067,544968543952085012),(1068,9408668240540568223894),(1070,563017579560869933),(1071,77380661434362020241186973),(1072,299612320325443395514253123604),(1073,140752857964720),(1079,9335115474518915915828),(1080,76473561092631299206938781),(1082,9002839860471919697972),(1084,139101174431897),(1099,572010484829118496),(1106,571992889958408224),(1107,69825095983126),(1116,62870636653085369849487496),(1117,522446696249237523),(1123,1033125766064871882756),(1124,51682885427219),(1141,138552894521440),(1149,69827377741886),(1150,69825297276990),(1151,1293584796095274390087103097499620934408118278),(1152,563003286044123168),(1153,28412966620526596182818820),(1154,131401304367238),(1155,1071984270166614182),(1156,1153061708313116883),(1157,572017629976780822),(1158,51682885394454),(1159,34088551882774),(1160,572025879938170940),(1162,562979093835128857),(1163,15905816676),(1165,12953575596),(1166,495453140528439366),(1167,1253496),(1168,983064),(1170,69827377619015),(1171,1139547611433050296),(1173,17114325164),(1174,1253472),(1177,1148519072331514006),(1178,1148519072331612310),(1179,1139544861513105604),(1182,77380661434362020106969276),(1183,4686035998007800373303),(1185,571987392802971689),(1188,544965795038658580),(1189,3320765255823988736044),(1192,9445881489759491457177),(1193,139103322218524),(1195,9408695262688423854230),(1196,292763116058705949),(1198,17593863946245),(1199,105007722922016),(1200,86321931657268),(1202,15089679859869974413318),(1203,105015844151461),(1205,1153060606586618013),(1209,140200551833772),(1212,633901772789241148365995319316),(1213,69825498669118),(1218,2039832),(1219,544994935452770372),(1222,5755821047993682272281),(1223,572025878662783005),(1224,218254266122244),(1225,68726724976693),(1227,7674624745370176069774),(1228,79169199677481),(1230,4095636601008770613294),(1232,1148555359906676919),(1233,9445881522749001547998),(1234,31133160660864922755940356),(1235,2140029502323630850052),(1237,436900846270783557),(1238,522450545815232548),(1239,572010484829143110),(1240,139102919516317),(1242,34088551882790),(1247,631423173033954123608812273836),(1248,3837377660034230853670),(1249,59927746158624),(1251,571992890495377446),(1252,1013416031379972253),(1254,1153052362061512877),(1255,562985691710398496),(1257,4612122903329531928601),(1258,9335178530961013309619),(1260,562985691106377760),(1261,423386198426705945),(1262,4685909891719534927897),(1263,572010485164728352),(1265,4464359792956422692869),(1266,97311141625888),(1267,8707854109071897763973),(1270,9408839379524223475862),(1271,436871705521209361),(1273,31435871744631343365586960),(1274,74355948497810652302508182),(1275,15301812341),(1278,4058752127206357917734),(1285,609136323133165828765366542398),(1286,1148553160883396798),(1289,9445881522749001547966),(1291,563003285842878496),(1292,7748456756011550802067),(1293,1148553160883421371),(1295,391858252256043033),(1296,113260906021007),(1297,8560329707622524969126),(1300,9445746397715198877729),(1303,32946549349750620708782124),(1304,1103486374659940518),(1305,702645114888167556),(1306,19275915559573569869821912760382242852),(1307,936844940499099784),(1309,66497856833787026402869393),(1310,16712114228),(1311,106115557081245),(1312,1153061709118447799),(1313,563003285104205849),(1317,468430991934283783),(1321,14942101406429315383300),(1323,238708374383042582),(1324,436878302859436054),(1325,436884899660742676),(1326,572025880273715260),(1330,16912425077),(1331,1153060609606852796),(1335,1153061707239112879),(1337,74355727132375417770549383),(1340,8191178622027387027601),(1341,135255434215631),(1343,9445881521099733713007),(1344,1153061709118496990),(1345,1071984270166999255),(1351,7674566190327542120583),(1354,8301827554674377588872),(1355,544992186539229222),(1357,1071978770998018193),(1359,6494006103054195196039),(1361,35062833733974060490399749),(1362,562979093835259945),(1364,9445881518900173586611),(1366,869295895434543257),(1367,69827377872958),(1368,9445881518899099844780),(1370,1153061707843354796),(1374,77380661164109754017226905),(1376,71335183583358810579746878),(1378,1153061708313141438),(1379,4685864843627626668057),(1380,752191854459879465),(1382,140754602811582),(1383,184665178854596613),(1384,4464566959640202780692),(1386,140204713099439),(1387,436884902143926289),(1389,1139538264443338916),(1390,562982942461566996),(1391,3173083187703512612868),(1393,7121289990348714901664),(1395,34088551653395),(1396,3837138962656239099909),(1399,572010485097168925),(1400,1153061709319692478),(1401,571992890830938160),(1402,8191322748762079862938),(1403,391851654649405465),(1405,37479061866046405432672284),(1406,37478951172067865758367772),(1407,8191210140627239051399),(1409,1918587496001439842308),(1410,1026918033095172228),(1411,571992890495352854),(1412,571992890495377430),(1413,160951247718120915927900160016),(1414,7563957791726800871560),(1416,3837386691973973729321),(1418,1823973793681547270),(1419,69822679752751),(1420,3837215523848763613189),(1421,67405289081771745413832844),(1422,7674638256169058181253),(1423,139103724937380),(1425,106113610686599),(1426,1148524020469465245),(1427,1153061707910340784),(1429,53199119357155448965939336),(1430,1139548160047980764),(1431,119688268350334854356123680),(1432,122602056712224),(1433,982941922646356913473246666773),(1435,4280131070491999150116),(1436,436884902144081949),(1437,4648867771589467684908),(1439,70126220505415531740192793),(1440,544994935452770340),(1442,563013731270230075),(1444,9408965508355497582782),(1445,69827176046639),(1446,140204712960220),(1448,454892702778236933),(1449,1139547611433074872),(1450,139104127295679),(1451,9408708772936409096342),(1452,1148557008100319422),(1454,454892702778335252),(1455,31435797894589808457883654),(1457,1148518522240155798),(1458,4575283472122610548780),(1459,139104194699489),(1462,4612230989720119058468),(1465,405368501919383568),(1467,1148557009174118615),(1468,8523251547150365376678),(1469,9408911461862038323398),(1471,2535603286540910613948541442342918),(1473,1153061709319749815),(1475,1148545463832068262),(1476,19042574141505591390339090),(1477,38386715538020300621275180),(1480,423386197889835030),(1481,779210707002597512),(1482,292763115857379348),(1483,563017029805056045),(1485,563000534513369133),(1486,38387232159441056772317225),(1487,563013731270271035),(1488,391858251249369095),(1491,292764215503224854),(1493,140203236565207),(1494,436871705521192977),(1497,140204712976574),(1498,3320801288470640820242),(1499,9408825870374407446678),(1500,9408884439712974512304),(1501,4280131071041889673284),(1502,1153061705090981983),(1504,9408961009155393257656),(1506,9261373532570748764310),(1507,572025879535558743),(1511,3468379737510098706453),(1514,77078097640791172657283238),(1517,1148557009710751933),(1518,12839492372788973019164),(1519,436900847075991577),(1520,4685909894469454929945),(1521,1787976884513071108),(1522,436884902009765913),(1523,1153060607593250989),(1524,139101979811997),(1526,1013406683718885509),(1527,544996034964398118),(1528,292768063391211537),(1529,463926291520200745),(1530,4464575992129231691817),(1531,544968543817842708),(1532,4280108551391263760425),(1535,454892702778163205),(1536,3837386660635610390535),(1537,15369609380),(1538,140202833838225),(1540,9445777926760881823889),(1546,47833453633555),(1549,33539064520742),(1550,391843405828882440),(1553,51682885181459),(1554,140203236532443),(1555,47832447107091),(1556,722988418703555085364703068164),(1557,14315123789751604518916),(1558,423386197419933721),(1559,9408852905719624155286),(1561,572025880273846364),(1562,1067457024059482233),(1563,38386900045993434027507756),(1564,140204712927415),(1565,53332622811168),(1566,633902378470212595669413666848),(1567,30829305680793252013326340),(1568,15089828488004130512916),(1569,562985690569318417),(1570,71939646596753318401589398),(1572,1639378441399214124),(1573,299611715862578624195939508249),(1575,1153060608801571021),(1576,6165973851538228195355205413535749),(1577,563003286044024861),(1578,9445602264933595324561),(1579,4058752127205888016406),(1580,572013781216305199),(1582,463901001746030614),(1584,85765463941141),(1590,562985690569449504),(1594,391847256133115929),(1595,572025878663061566),(1596,140203236565158),(1598,463904850171043881),(1599,4464575966839121977352),(1604,3837138962656239230993),(1607,9445881521099197178046),(1608,140203236532417),(1609,139103590686896),(1610,950363987329343654),(1614,3800421122591875735577),(1615,9334908288592877379741),(1616,572008833883758630),(1617,77078282337941882249027756),(1619,1842007985816510510),(1621,4686036011199792324653),(1622,436884902143983641),(1625,572025880273846332),(1628,454896551270432809),(1630,2089231806845364757556692634509333),(1632,752167665607172197),(1633,3320801288466613714948),(1634,34088820334630),(1635,572024229798355023),(1636,122408203811973330150506500),(1637,31435797845041965414162437),(1638,4464575992130506661895),(1639,69826370871355),(1640,1652882090032988199),(1641,238713322386694149),(1645,4612230989719984816164),(1647,30829748429675369062522886),(1648,105007723020320),(1649,1819524072808636460),(1650,4462635249165255850931743397904516),(1651,140754602811564),(1652,554003234286264358),(1654,19647332235249081842475045),(1655,468430992672546863),(1657,391835709247488007),(1658,127008761110703),(1660,572025877991931983),(1661,140204712976567),(1663,3837314625581896466439),(1665,626471413061253009550160543838),(1666,563013732344012859),(1667,4095641094161963606038),(1668,1382787770408599082056113748656015446624059398),(1669,30527775292244086690578438),(1671,454899300049502253),(1673,1139536614571647164),(1674,9445764402760879775782),(1675,4280086022948169146423),(1676,9408708772937214402710),(1677,1044962122311065735),(1679,74356059178275094828253334),(1680,468400752277233669),(1681,1843320),(1685,140203236565190),(1686,139103322218702),(1687,139103590449316),(1688,91815059841043),(1690,140204712902839),(1694,1153061708849963198),(1695,106115557081140),(1697,855785096552431751),(1698,1819489987813892140),(1702,9003056068993060544676),(1703,9445881505702410117273),(1704,1153061707239055532),(1705,9445881521099733975212),(1706,140754602934447),(1709,727940178971566247381821734952),(1710,563009333223759925),(1712,1819489987679658030),(1713,4280113056093489889316),(1716,15053106167432971141196),(1718,12819292332),(1720,9445872502354197463197),(1723,1148557005885464733),(1725,105015642824869),(1726,36572035423906712019771398),(1727,12483698833),(1729,122601385541654),(1730,9445881518900643741918),(1732,100615448576132),(1733,12282159236),(1735,1139534415548506272),(1737,572024227247915055),(1738,563017030409134125),(1740,139104127500494),(1741,100615448477828),(1742,6382978816356022435886),(1743,1153061699789250623),(1745,8560329682332012560534),(1746,391843406298685460),(1747,15101321420),(1748,292758716737069073),(1749,123709890871453),(1752,140752992198832),(1754,101553347939368098071150657),(1755,1035927981732978822),(1756,20937105661722705870220209271324483606),(1758,1153049061714428077),(1759,1153058410315161784),(1763,5922750836580945777829956307550212),(1765,1153061709319823535),(1766,2213847997219260760069),(1767,37479061866046405432614940),(1768,37479061875055253954797596),(1770,287220224957064503152223617030),(1771,563017031751532604),(1773,140204712845519),(1774,19647332212725034982252566),(1775,4058752127205888040982),(1777,292758717542432797),(1778,4612235521360111845453),(1780,619039842045572910599080485014),(1781,1842001386330562566),(1783,9445872510600199127197),(1784,983136),(1785,13503588686185123004494),(1789,9335151509363181977757),(1790,314473646016437503046470606892),(1791,314467903397433403022699077654),(1792,1040432681274671254),(1793,292756517445337105),(1794,19647295310230786880356356),(1795,13503588675189469765710),(1796,436899197472735261),(1798,292749920375586836),(1801,8781695140107338227888),(1805,1076416942568824873),(1806,1022421581367271574),(1808,21103259163667166444476969642063085572),(1810,2576081440877856162699231914672132),(1812,8214690355266556165292223898001429),(1813,14905541204448148553760),(1815,19647295278696244109811718),(1816,139101174472756),(1817,391842306787057683),(1819,463922444504342535),(1820,571992890830880815),(1823,2140043014223769698320),(1825,69825297080375),(1828,1112493574183149725),(1829,1153045214564941981),(1831,1843286),(1833,136904567095422),(1834,292766963879583761),(1835,572017630178107414),(1836,121504424362044),(1837,140204712960188),(1838,968380035039117478),(1839,8191322743263783526545),(1840,9408947481311798935702),(1843,14905261975772888137760),(1845,100615582834820),(1846,1769943792292634630),(1847,2089231806845254059076751081005060),(1848,9408884439714115485872),(1849,138548934877277),(1850,77378373754329416970010781),(1854,572024230267854903),(1857,38387896273771601955930159),(1858,4685909879624235933721),(1860,58337681387912967446855837),(1861,7674638256168252833927),(1862,4685909879623900274705)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2728372 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1afc4b384dd0495 0xd0c6b6841504b6 0x21dc0d4886502d6 0xf1c0d182a9055a) (w 0x3d40cd86930d2e 0x29cc547416b82aa 0x22c1b2800f0246 0x63e17b831904b6)) (q (w 0x2242dc818702e9 0x61c3e9848c830f 0x474156800f0112 0x63c6b6831d0246) (w 0x114547418f82aa 0x2194276818e8347 0x21dc0d4816b0336 0x6b4434416b81ea))) (q (q (w 0x6bc43d418f90b6 0x3d4394424b8352 0x259c54f416b82d6 0x1234045800f07be) (w 0x35b420a80f701de 0x157c36083490bae 0xaa617b88e90d8e 0x19454f8b0507bd)) (q (w 0x1c44246865d0116 0xd242eb8d6d01ee 0x2204363855f0d82 0x66c17b82a9035a) (w 0x92c0c7816b02aa 0x2bc1a2406581ea 0x2246b6848d004e 0x9e2e5831b0622)))) (q (q (q (w 0x1c440078a3d0d8e 0x2be0aa82f71102 0x28f436380f7004d 0x2bc0d688e91b16) (w 0x63c0328123023a 0x3d40cd82f70496 0x13b4011402782d6 0x8e1508d8b0136)) (q (w 0x178404486090161 0x362c26e812b01ee 0x28c464a8693078e 0x106c04d8023068a) (w 0x3dc0c3402385ee 0x474091848d001e 0x8e0cd80270046 0x21b2032c0f510ed))) (q (q (w 0x8c03281a90a32 0x2192011c02702d6 0x261444040af8352 0x2be0b580f5015e) (w 0x10c6d3808d151d 0x2644cb8d6d14f2 0x23424140b189e2 0x1a5c11783c70fa6)) (q (w 0xd0c423812b0d26 0x2c4278831d0e1a 0xc6406a800e8257 0x4ac20d8d6d091a) (w 0x9c01180af0162 0x67c44440238336 0x3d443b8023004f 0x187c24789868047))))) (q (q (q (q (w 0x9c43b40af8d56 0x70c432402781ea 0x363c3768d988163 0x15740cd870b10de) (w 0x96c42040d5804e 0x3a07ac2fb14f2 0x1f4c24688410346 0x36ac07a8da7011a)) (q (w 0x13c417b834d108e 0x6246d5817a81eb 0x22c16e8997012a 0x13c420d8d6d091a) (w 0x2343e98268812b 0x3d46d389971c92 0x3c6c582fb0132 0x3d604a84f11082))) (q (q (w 0x26c3c2808d1b4d 0x13c4246809b82da 0x362c353846e8257 0x36ac6d38847013a) (w 0x5e20b5c4f10ab6 0x3d607a814d01de 0x21b404a812b02d6 0x48c4238482812b)) (q (w 0x12346b6809a8257 0x64204dc4f104b6 0x3a0b5c195066e 0x5340a7812b08de) (w 0x2744cb816b1ada 0x109c47d85650906 0x235c46c86df1bae 0x3d429f85550ab6)))) (q (q (q (w 0x25406a84f10136 0xd2c01380650352 0x219437c819b0046 0x6b446780650352) (w 0x1d2c2ac402380ca 0x196375893c804f 0x159a04ac6bd126d 0x207c1fd409b8a46)) (q (w 0x186c44c40d58a52 0x1b2c08b8e6081eb 0x53e36685928257 0x63a076c35301d9) (w 0x1a6419f416b8496 0x5ee0e08b2282db 0x286205fc1b5017d 0x1acc4054187823a))) (q (q (w 0x64620882ce831f 0x5720cac4110e5d 0x6f40b8415d87c6 0x68e365853682e3) (w 0x128a0e1c3ad0ef5 0xa4c146424b8d5a 0xa4e2f8844e851b 0xe2a154c6df1b25)) (q (w 0x6d419d42cf836e 0xbee0da84a885eb 0x181a18ec4530719 0x9c4061433783b2) (w 0xafe2d582be84e3 0x226219dc6191131 0xb5444c42d385a6 0xb5e16b889885ab)))))) (q (q (q (q (q (w 0x22620f5c1eb1131 0xb7c44c42c98592 0xb86170889885bf 0x226219fc6111131) (w 0x181444c43418bfe 0xd7e1af889886cb 0x22621abc3571131 0xb8c44c436386c6)) (q (w 0x91e123889885c7 0x2262165c2cb1131 0x1f444c407980f2 0x1fe03f889880fb) (w 0x2262039c0731131 0x7c444c406d80da 0xd761ae889883e3 0x22621a8c3511131))) (q (q (w 0x87444c421b8436 0x87e10f8898843b 0x2262112c2251131 0x7bc44c42238446) (w 0x1de03b889883df 0x2262126c24d1131 0x93c44c42498492 0x8861108898849f)) (q (w 0x22621b4c3691131 0x94444c436b86d6 0x95e12b889884a3 0x8b2129c2531131) (w 0x8cc117422d8466 0x7f611981fc845f 0xdda173c23305cd 0x8cc1bc43778466)))) (q (q (q (w 0x8ce119837486f3 0x3772115c0fd0455 0xdd6218842f04de 0xe2e1e881f30b89) (w 0x17a2167c91b059d 0x190c741438d8446 0xf7e206864e87b3 0xfee3668aa90689)) (q (w 0x231a208c36d1579 0x30606088110a96 0xe32153c2a70459 0xd5c1a1438d8da2) (w 0x28fa20ac40b0446 0xd0c21c84278436 0x10a61ab81270816 0x113e0d48c431c55))) (q (q (w 0xc245af868519fd 0x11be240817e88a7 0x13fa247c6c31781 0x25c59744a38a72) (w 0x36c3b289910522 0x14e466988451072 0x12a61d686b30f16 0x2cbc16285470885)) (q (w 0x39b44c887690f7e 0x26c68580e301b6 0xa3c35981ad075a 0x2d2c71f444393a6) (w 0xbc414c83a689bb 0x4ca1d3c32d0662 0x4ce2d184ab0a46 0xfe2273cd9f0661))))) (q (q (q (q (w 0x27746f28e430962 0x24fc63b8531178e 0xe9a276c6df0ada 0x1b7c1f88e7d1b2a) (w 0xb8c0e68a94874f 0x5418640898112 0x44a00ac0e30276 0x67209dc35d00fe)) (q (w 0x67607083ab1b9a 0x8b41b241cd833e 0x193434d85e30bda 0x3dc0fb44f19502) (w 0x143a0fbc69f0d16 0xd8c21d446d88da 0xb5c16582688a1f 0x14de04281368a47))) (q (q (w 0x13ca2aac7370fad 0x1a040828a1f0b9e 0x156e0e288d88ab3 0x282a2c9c78f11a5) (w 0xd0c1a483e90d46 0x1b44111873b01f6 0xc2c00d81e68b73 0x1ec41d282ed031e)) (q (w 0x29fc5f745c58f3e 0x2d5c68c82030d3e 0x179a2e5c40d0d9a 0x3d2112c465044a) (w 0x1196339866f1c36 0x173e12c8db70225 0xd0c1a4833504ad 0x178610d8268866b)))) (q (q (q (w 0x21644b982fd0686 0x17fe16b82588bcf 0x24cc17f8221001d 0x50c1c74605926a) (w 0x9a417c8311055e 0x1a3a023c21d008e 0x76c229414383e6 0x88c1b28256871f)) (q (w 0x181e2fb89c088a7 0x252456e83a5066d 0x18461d286668c13 0x142e28584af0a11) (w 0x331230cc6cd17a9 0x186e15d82911a8a 0x288a327c4930929 0x1c121a0c2230682))) (q (q (w 0xcec5a946678cf6 0xcd619a81128cf7 0x123a340c22100da 0xa8c128448f8676) (w 0x190c557468f868a 0x15b471b469987e6 0x2562d780948d4f 0x66c4ae80210eb9)) (q (w 0x11e4325843f1092 0x12c414e82f307d2 0x377c19783310c7e 0x8ba0f6c20b03da) (w 0xb6c30c87d90092 0x10ec0c882e10f02 0x125c271429d881a 0x18c4032870f0ba6))))))) (q (q (q (q (q (q (w 0xa7216dc7910dd6 0x377c459429d86ae 0x7ac20342f391a6 0x3d43268224865f) (w 0x9a40f58258844b 0x32e2203c21d008a 0x94209ac5cb026a 0x86c1fd443b83d6)) (q (w 0x5042f343fb8caa 0x11e635789ac8283 0x22ca24bc20b13f9 0x37646080dd0642) (w 0x19ca190cbe71aa1 0x172e19f862f05ae 0x170e19f81f30b85 0xa4a2f3c6891b09))) (q (q (w 0xa4e54b891d19a2 0x328a325c5f910a5 0x1ace3268e71139a 0x9420e7c1cf1ce9) (w 0x136c2414407880e 0xd941708bb90932 0x30ba26dc64d184a 0x1b2427885ed0092)) (q (w 0x2a0434d864d1212 0x18d433740498afa 0x124233848309ca 0x13c610184f28093) (w 0x17022f6c0291165 0x18d635e863903de 0x1a431cc073001d 0x1afe0f583dc8cdf)))) (q (q (q (w 0xd4411081290a59 0xd441eb86be8253 0x163c6a7452d8f22 0x1b060f580f28d7f) (w 0x79e0f387a1107d 0x30f2374cb0d0905 0x120a385c737067e 0x120a0c1c4c50306)) (q (w 0xd4432d44c585b6 0x24ac32f8b488cb7 0x170c2a8869b0346 0xe2e19f858f0716) (w 0x962293c5250a4d 0xf2c16584070c72 0x21d419f896101e6 0x15460f9836907a2))) (q (q (w 0xff406881330b3d 0x1854664837c8b1f 0x69421783eb1a8a 0x134a1becb6d075a) (w 0x1edc33f41e783ce 0x27424146158e82 0x18e61568316813b 0x197e1b486c10e25)) (q (w 0x376c4d8885f0905 0x1b0636586eb0e6e 0xc82386c2d71b79 0x35dc24185850aae) (w 0xc8639b8ddb0aaa 0x2222200c4010271 0xeb41d588d70d82 0x18441bd45579182))))) (q (q (q (q (w 0xafc661470f8d5e 0x2e7c0c781e7070a 0xdec37182ed1a0a 0xa3c38780db01c6) (w 0x274c4ec81a50136 0x22cc19088d7075a 0x222435785030e36 0xdf2190c1ad033a)) (q (w 0x2fdc46b837d81b6 0xbac4f185570d82 0x6b40ce88890642 0xc86460851710ee) (w 0x66630884950331 0xdec37181e7031d 0xb143bc819901c6 0x10bc14785c50f7e))) (q (q (w 0x6b40d286af17ca 0xc844674199875a 0x120a0f3c51111a6 0x6ee0dd8bb70972) (w 0x22242778a37079d 0x66c0d781a710ca 0x234439b8a670e16 0xa3e46b86eb00fe)) (q (w 0x5141a1822101d5 0xd7408a841f0366 0x231c1c384c88643 0x11e400d85b31206) (w 0x5221c3c6af10ae 0x1d945f180c9005e 0x3263cc82eb17fe 0x33020a4c3211111)))) (q (q (q (w 0xacc50982570c7e 0xeac59c895907d2 0x1b341ae8149034e 0x2d020a4c8d70e6e) (w 0x32418286691892 0x358465387b5108a 0x16ac2d88387073a 0xbac6878a4b0fd2)) (q (w 0x2d445298d448193 0x3241d58b391046 0x22cc1758a4b1a1e 0x234c14780f50292) (w 0x32603f812d119e 0x52644481a70b1d 0x16645cd428f9182 0x187c6ae4387834a))) (q (q (w 0xe1c4a581650a8e 0x240c1f5802f0a16 0x6c2d984b50182 0x2db411387e91496) (w 0x55419088b305d6 0x1fc06483ad051e 0x1abc46688d3025a 0x30646781e71182)) (q (w 0x1cdc2aa8acd0cfd 0x222445986cd083e 0x1db2064c1ad033a 0x58406d83a90fea) (w 0x292c6d289e3027a 0x233446980c9020a 0xafc22140c9835a 0x6b44ec81a50332)))))) (q (q (q (q (q (w 0x292c4f187de82c3 0x235c0b08105044e 0x30443b81ad0192 0x2334469871b119e) (w 0x146c060c1e71182 0x254c2c18e4a8193 0x30e445985731112 0x1c346a841618e72)) (q (w 0x107c07a87410c2a 0x67645986cd0b06 0x1b84284850b0ae9 0x1fac41783930cfa) (w 0x541f580db1cda 0x31d411387e91496 0x235c0ce810505d6 0x1c6c064887702c2))) (q (q (w 0x230435788cd11a6 0x306060859503ce 0x22242b281a70b3d 0x32639b8d771706) (w 0x158c59c83e91a79 0x1a5456a83cf1112 0x26b40e98c0315b6 0xe6c29f80c91166)) (q (w 0x1abc39b8e5b169a 0x1fc19040c9919e 0x1c6c459819910ee 0x5941c3878682c3) (w 0x89c5b6801b05d6 0x5940d6837c82cb 0x5845b682270036 0x32446b828f02aa)))) (q (q (q (w 0x230446686af119e 0x194c696416191a2 0x18620cccb4d061e 0x300c291824d048e) (w 0x1edc2bc848310c6 0x1d042e589731aa2 0x14cc630419d89d6 0x146c67388770906)) (q (w 0x2db40e98c03044e 0x674459874109d6 0x1d042e5819911ae 0x17c4468816109d6) (w 0x230446980c10bde 0x115c10a40c183ce 0x17fa0b0c5ab057e 0x3ec2ea819983d6))) (q (q (w 0xd4409f813900a2 0x351442a8292833b 0x79e37f87f507d6 0x79e0f386f51615) (w 0x96210ac6eb0c65 0x10cc09f82b300a2 0x12b40a1839b01ae 0x173a123c35103e6)) (q (w 0xda40798113043a 0xb2c12c40f380fe 0x120c32980a0843b 0x118c092850108e6) (w 0xe2c601844d001e 0x79c21740a183e6 0x1f6c15f842b17ca 0xa4a092c1ad0b56))))) (q (q (q (q (w 0xec41d081f50aee 0x10ac15f87db024a 0x47c05088d10b56 0x6b4281871b0e62) (w 0x49432d88b2824b 0x234c460851710ee 0x3042ed88d714ca 0x176c46b8a65051e)) (q (w 0x47c05041258182 0x2344060871b0e62 0x52446981250be2 0x235c53288c1119e) (w 0x28628880c10bb6 0x2c0c27b80a71191 0xafc0828da512ba 0x4960d38e08814f))) (q (q (w 0x6cc0f8810f0289 0xda403f896101e6 0x299414788d681e7 0x270c2488b648293) (w 0x11a0f3cb410cd2 0x1fc1b48113021e 0x79c0e985cf0012 0x1c2c46885ab0fb6)) (q (w 0x4940a486f70f22 0x24ac0798889034e 0x1fc0cc88cd11a6 0x230406080f506d2) (w 0x522023c0a1119e 0x17c446882a50aa2 0x234c06088cf008e 0x11e06085bb0a36)))) (q (q (q (w 0x148c613820304a5 0x4c0aa83cb1606 0x52406b8051006e 0x7cc1e88139027a) (w 0x6b408280f5054a 0x121c2d140139182 0x1f6c00e80a70a92 0x16ac01b88ff005e)) (q (w 0x2e9c09c813d0be2 0x6b400989f711a2 0x3962009c1051182 0x1704068853d0c3a) (w 0x1a5c389826902a6 0x29bc24186930d2a 0x160c673892b1562 0xf442e588d71806))) (q (q (w 0x13ac07a82a503e6 0x120a00ec8cf0e82 0x14cc10a88250f56 0x1fd2053c5830e82) (w 0xdd43b68d450f82 0x37c58a8ba7027a 0x22240cf8e0d01b2 0x13ac00e8213014e)) (q (w 0x22cc0828013119e 0x4e46680f51182 0x7601180f5048d 0x290206cc6d50a3d) (w 0x13ac3a080a70f46 0x740ce80d701b2 0x21dc00983510046 0x234c05080f5008e)))))))) (q (q (q (q (q (q (q (w 0x16fa009c0c11182 0x1b4118401d867e 0x3d40c8825904a2 0x36f4241404785c2) (w 0x2c9c20981a31a7a 0x502036c6cb0e86 0x3d403f825904fe 0xb843a1840d0882)) (q (w 0xb8403640a186ae 0x2542036c01301ea 0x159410840a786da 0xf6c51f88d714de) (w 0x1d0c211871b164a 0x21dc4c68c7507d2 0x233c03688cd014e 0x234c009874305c2))) (q (q (w 0x73c444406d9166 0x21dc63a870907d2 0x235c46686550a36 0x13ac06e85110ce2) (w 0x3d421188b300da 0x1b6009874305c2 0x222420280a110ed 0xfec4678a3f11ae)) (q (w 0xd5c014829d17b6 0x1d0c03686cd081a 0xcbc023406d8026 0xd8c3a182e10a1e) (w 0x126433040478056 0x34fc1f3865514de 0xf4c7188743164e 0x1b407a82e1008e)))) (q (q (q (w 0x1a8409540138026 0xd32023c65908ce 0x1cdc104406d823a 0x19bc29184528143) (w 0x31145bc8111082e 0xd94111890706ba 0x139424140a78c9a 0x2a0434d86b30cb2)) (q (w 0x30661287410afa 0x1d0c21e81190905 0x10f424140df8c9a 0x3ce6ed873705b6) (w 0x6d404582d50171 0x46636486468223 0x2dec10f848d0e89 0x4ae1b2864d170e))) (q (q (w 0xd94165821f04ad 0xd9424c80de8283 0x37e17087430c9a 0x1e3a080070989) (w 0x39c2d984370efd 0x77c00280e78036 0x88c265400582ca 0x2c320b2c0130c9a)) (q (w 0x148c2f28a2100f2 0x286c1de8183032e 0xfa439881b3008e 0x1c6c09681170b66) (w 0x55446b822716da 0xd9432680a10292 0x233c0b288b30d92 0x11e00980df1182))))) (q (q (q (q (w 0x1ed412882d909e1 0x6941f783eb0566 0xdcc0d689d317ca 0x74c00d804710ee) (w 0x235c1d68b6d044e 0x23040b288b30142 0x193446786d501be 0x360a023c01306ca)) (q (w 0xfa422183bd0206 0x27641d6842f034a 0x234422881ad11ae 0x2e1c2f288770f1e) (w 0x88c05388c118f2 0x193446786c90b4a 0x11c466801306ca 0x162416b881c80f3))) (q (q (w 0x2ecc4d1892b0b22 0xd9432686c90e6e 0x2db400282268143 0x172405088d708e2) (w 0x11c46688cf0026 0x2222002c0791166 0x3c420888d708e2 0x1446082e10e86)) (q (w 0x4c1b288cf025a 0x1e44598047119a 0x13cc1b8884c800b 0x31d42b280e301b6) (w 0x21dc0ab8861020a 0x1e445982eb000a 0xd942e48047119a 0x1a1466d40058026)))) (q (q (q (w 0x148c25d404783a6 0x160c50d8ab50232 0x30941b2864d0d92 0x4c00280798e82) (w 0x1234124831e800b 0x87c34686a30256 0x132c230841d055a 0x233c1478155044a)) (q (w 0x3cc46b8a650182 0x141b2864d01be 0x10ea050c0130d92 0x2de420b89730a46) (w 0xd9417b83510446 0x1fc0a0865e814f 0x308c58140c186d2 0x25740ab80370aca))) (q (q (w 0x6b40828da5027a 0x5240aa80c110ee 0x23341b288cf0ec2 0x29c45984230142) (w 0x4c03c8013000a 0x233c5988156806f 0x2ee426d819b099e 0xb843a188770c8a)) (q (w 0xdc460808f06c6 0x22cc05088cd06ca 0x160098005014e 0x3ec2288bc50e59) (w 0x31f462e855307d2 0x8dc4a440378d96 0x16bc2fe882c80f3 0x46c4af89568143)))))) (q (q (q (q (q (w 0x29e17b83530046 0x3061e8825b0fb9 0x37e17582051af9 0x15ec098879d1851) (w 0x37944d240f1818a 0x1434008867d09ee 0x3ec735802f0a12 0x16240a882f4822f)) (q (w 0x2f8c57482428233 0x2bfc007411b8652 0xd6435f412b821e 0x127c21b8c2a8263) (w 0x5061f783eb0f62 0x5962198a290e0d 0x2c320c8c1f9055d 0x3ec399419980de))) (q (q (w 0x13ec198863f08a2 0x676365820b092e 0x68e63c804d054d 0x1c0a0e7c2eb1549) (w 0x2d120efcdd704ee 0x19542e941f5874a 0x3ce3658e5b01e6 0x25840e3848d1475)) (q (w 0xe0a0acc4d502b2 0x18b424186f10b0a 0x193437981a308d6 0x8263f387b4840b) (w 0x1d043268c250091 0x794432404984c6 0x5b458e84628423 0x1dcc49981b505fe)))) (q (q (q (w 0xacc43284ef024e 0xeb41bc89d903ca 0x34d446b84230daa 0x5b643b81ad000a) (w 0x348405e820d15bd 0x380c02f89ef0486 0x199c3ed40bd8582 0x300a106c94b092a)) (q (w 0x397c0da818303f2 0x52405e8865024e 0x44598d350846 0x5240b680050a06) (w 0x22cc69a88770846 0x234c4678517083e 0x2f638d87311166 0x2d6431f83e9092d))) (q (q (w 0xeb41e2416d96ee 0x5020c1c3ef07d6 0x82c63f823f00ba 0x8342a3880e8283) (w 0x16c40a084250136 0xfac1f781830002 0x31b4105871b07d2 0x6420a0c005035a)) (q (w 0x24ac1cd82e907a2 0x67437f832b0002 0x21dc1bb814113a6 0x5b453288d70a2e) (w 0x1b2c28184230daa 0x1cc4002820b0646 0x234c46780bd0e36 0x2e4037800e817b))))) (q (q (q (q (w 0x13a46bf8099029a 0x65c53c81930122 0x6d408a81bb13da 0x26615a84a88123) (w 0x21dc0d68be518da 0xeb40f288650122 0x34d40a488d7119a 0x108c00280bd119e)) (q (w 0x234430780ce8173 0x33bc21587130b52 0x19c00741418516 0x13bc1a78627163a) (w 0x21940b6c2b3036a 0xdec1d081e50866 0x2e437c8c6d0282 0x235c469871b07d2))) (q (q (w 0x233c4598d350292 0x2e20a0c423000a 0x5b421840b9883e 0x2b5c43280b90df2) (w 0x108c69a81490282 0x2e64598005119e 0x2d7c0f383030a4d 0x33342d581db12f2)) (q (w 0x14fc3f78b4d11a2 0x142cf85a11876 0x50635788d70e6e 0x19820b6c1150375) (w 0x5040d388890aaa 0x1cdc2b286cd098e 0x1ddc3b8414191ae 0x284c0a086550df2)))) (q (q (q (w 0x234c46b8737083e 0x27ca0a0c5650d9a 0xeb435585a10136 0x3c6bf81988137) (w 0x8bc5b182ff05fa 0x6b443b8117064e 0x13a404687d30136 0x219424181b5090a)) (q (w 0xeb40f285890b22 0x1aac147856511a6 0x233445980b90282 0x2f42118005119e) (w 0x1da458c8b728137 0x11fc29c8c231882 0x30ec2a086010fde 0x26c37c859f0b42))) (q (q (w 0x22cc05c85650282 0x2f446688d3119e 0x183c064409b800a 0x143578bf911a2) (w 0x1940a984828173 0x24ac67382f90732 0xc4c3c882870ba6 0x1bac39b8d550172)) (q (w 0x89a064c09b11a6 0x32745b681cf01ce 0xb0402d8c7e81cf 0x64c0a6812b10ca) (w 0x369443b81b3021e 0x43e1058011018a 0x22e20a0c61b1ccd 0x2194159807b09de))))))) (q (q (q (q (q (q (w 0x21dc56b84310366 0x43c6d283e91256 0x31b40a08765018a 0x14525820b184e) (w 0x1f9403786e8821f 0x6240318b2a80df 0x1bc095800f1256 0xd3c4b082f50232)) (q (w 0x6b443288770d62 0x39c087819b035e 0x32446b814902aa 0x234c1058c270846) (w 0x233400288cf0136 0x35fc10840c9817a 0x194232839b079a 0x2e4152879111a2))) (q (q (w 0x233c00287370c62 0x1fbc3ff406589c2 0x167c2d081410a82 0x189a05cc20b18da) (w 0x2e40d7886500f6 0x52462981b301ce 0x1214270806511ae 0x1644616848310ee)) (q (w 0x309c06485650b12 0x2f4466809b0416 0x233c002842311a6 0xfa41de841c80cb) (w 0x235c1d6864d085e 0x24204dc06519f6 0x2e60d68877083e 0xeb40f288650136)))) (q (q (q (w 0x19467d814911ae 0x26e2118005119e 0x39405ec51710ed 0x233c03288cd0136) (w 0x24443b409b800a 0x10bc15a84a907d2 0x108c0a481a513b2 0xeb40f288650136)) (q (w 0x233c0328cfb11ae 0x79443280b9000a 0x33ec0a488d7075a 0x108c00288cf00ca) (w 0x7dc67a89be8137 0x1a741568187001e 0x268406983bd0d16 0x193404d82f7083e))) (q (q (w 0x19467d814902aa 0x1cc204dc423119e 0x2c6c0bb40b98e36 0x5b4308808d01ae) (w 0x12a443b81c706f6 0x133c1f482b3056a 0x168421784330a7e 0x22cc38d81a50b3e)) (q (w 0xeb40f288650aca 0x2b2460140c9800a 0x23341c788d118f2 0x1ec58640e7890a) (w 0x107c0b680e70566 0x3240cd81ad10ee 0x79443280b9119a 0x52446b8a65075a))))) (q (q (q (q (w 0x14467806519f6 0x326459809b0846 0x21dc05381591331 0x1b2400288cd01ca) (w 0x380c15e8b02814f 0x1ac40b440e58582 0x308c072886505f6 0x34c43b82ad0a72)) (q (w 0x14fc053841f0f12 0xbdc01188d10b3e 0x26c2b280c90196 0x108c67d814902aa) (w 0x19432688cf000a 0x1cc44d1409b9166 0x1934364871b0e6e 0x20ec36e84d2814f))) (q (q (w 0x33b41f484370706 0x2db41d681cf03b6 0x19405388d70172 0x2222053c0050136) (w 0x8d424183ab0c76 0xfa420c85890b22 0x1cdc5d989a31b96 0x31e205cc64d0d92)) (q (w 0x76446883331a62 0x2db41d681cf03b6 0x29c46680b911ae 0x1404d80650d5e) (w 0x81400080bc814f 0x194466809b0646 0x2e600288cf014e 0xbc3ff856b09a1)))) (q (q (q (w 0xfbc6a287b50236 0x79456b87790742 0x158205ecc6d0582 0x24ac031848d0116) (w 0x1bc095800f0842 0x258408c86b1069e 0x6bc05e40638366 0x21dc301815680df)) (q (w 0x18e3b080630117 0x1234156818b02e9 0x2343e98e8b016a 0x16242c8848309d2) (w 0x21940da86b100c6 0x235c0a4815500de 0x108c05380b90ec2 0x26c03288cf000a))) (q (q (w 0x18c61c88d680c7 0x594602899880cb 0x185438384e50a7e 0x160c520841f0dba) (w 0x1d043578065075a 0x196366800500c6 0x1b3400385790781 0x1be2888062800f)) (q (w 0xe4438381d110c9 0x1854412888901a2 0x108c520841f0dba 0x299436680050e82) (w 0x18c032800711ae 0x1e45980630b06 0x23443db8d2d1699 0x1abc63e8bf907d2)))))) (q (q (q (q (q (w 0x339c6964065800a 0x1d0403283130106 0x160c540406591ae 0x235c375806511a6) (w 0x19600380630e82 0xcc431f83e91589 0x146c43b81051bbe 0x1d04105806f119a)) (q (w 0x1be003800500c6 0xddc13d8279055d 0x19342f385130092 0x1d042c18a810d3e) (w 0x233428d808a8093 0x2ad41f482b10092 0x234c3268583158a 0xc8c03286ab00de))) (q (q (w 0x1421186d5000e 0x141a003c0630e82 0x6ec2b28301008e 0x71c20f81150122) (w 0x1342f780eb00f6 0x108c0a48d2b08a2 0x235c1d681e510ca 0x2eac46680cb19f6)) (q (w 0x17d446985f711a2 0x262023c005000e 0x21dc0d68be5034a 0x33ec46b83ad008e) (w 0x23445d588cd0196 0x1c2fa88d30bee 0x13847094047800a 0x8b41508a0d0906)))) (q (q (q (w 0x1b242f780470346 0x117c0268c790c9a 0x234c2fb88d11a56 0x11e00280070bea) (w 0x1d04612864b0905 0x11c46740498c9a 0x2344695845f0092 0x1c2fa85f711a6)) (q (w 0x1d0c0984007800a 0x2bc2023c0071182 0x1c460840d0e86 0x1364f381fc8093) (w 0x235c20280a91111 0x2304467871b0092 0x21dc01586cd000e 0x11e00388c1008e))) (q (q (w 0x74c142860f0b81 0xbf4184819504d2 0x2344174869f0d22 0x45c09a8d191c3a) (w 0xd6420680050e86 0x235c1cd808f0d5e 0x1b3400388c117b6 0x1242b28d4e8093)) (q (w 0x23043a1835907be 0x1b3446988cf000e 0x11c28f8047119a 0x1cc401b40478daa) (w 0x17d43a1808f006f 0x1c46080050e36 0xde38d80368093 0x3c45d687cb10c9))))) (q (q (q (q (w 0x41aa85b103da 0xe40248877006e 0x1d0c38d85030d96 0x82c00388c10bea) (w 0x35341344037800a 0x1a5406f815303a6 0x222453781930d12 0x120c5db85891a7a)) (q (w 0x34543078725037a 0x31741f488d101f6 0x23c3578c7d17f2 0x17d400388c10e86) (w 0x2ef201cc0050416 0x4146168ddf0826 0x2334525803910ee 0x11c459820b006e))) (q (q (w 0x23043a188d30bea 0xde4678005000e 0x1bc439284a10905 0x23043a18413191e) (w 0xde01b864d000e 0xbac46681090071 0x14460808f0092 0x139c1794039800e)) (q (w 0x14444668105185a 0x22cc105803910ee 0x230446985f50e86 0xa40038037000a) (w 0x324400380371182 0x1600388c1006e 0x4ca003c2710e09 0x69c1d98c530a96)))) (q (q (q (w 0xde16c84f28053 0xe612e80c31325 0x11e4a48dcf10ad 0x12614482b709b9) (w 0x6d4586809d016d 0x1d341ed8c5480c7 0x1be1b6887880cb 0x2c3403184df0905)) (q (w 0x126c393406385c6 0x57448d408387ee 0x13340328063049e 0x10e2032c2df1362) (w 0x3812045c1c906da 0x1abc1f88235109e 0x32e424a408d9286 0x37441864091954a))) (q (q (w 0x80c72e40998616 0x26e55281d505d2 0xd0c13582fd0bc1 0x6d4031409d868e) (w 0x29e34f89d480c7 0x338a054c51511a9 0x27d204ec3e9013a 0x161c24140b59ada)) (q (w 0x136252804c816f 0x18ac3e28dfb0905 0x11240268c028173 0x2f610589c6809b) (w 0xd0c31a821b0169 0x246c43840c99c3a 0x10fa069c59b036e 0x34a06fc1b7081e))))))))) (q (q (q (q (q (q (q (q (w 0x34e2cd83db059e 0x2722072c1b70851 0xb2405a40e786ae 0x1b4c072812705a6) (w 0xedc3da40e586ae 0xb3451f40f1874a 0x43e2d785f902e2 0x3260938d6d0191)) (q (w 0x466103828d0485 0x46e47d85dd02fd 0x4ae08282eb1b71 0x3a22098c4c90fd5) (w 0x6ac0294133836e 0x28e20d80a2826b 0x1b7c48888210e09 0x5261118da28283))) (q (q (w 0x338a0a9c0590ec9 0x14320abc42f0fea 0xcdc1844159934a 0x41e17581071c86) (w 0xc320aec41b05a1 0x24520b2c3090d52 0x6142cf416985d2 0x5c62a081f482db)) (q (w 0x277400a802f1349 0x15b461182eb020a 0x48c6cd860482eb 0x2a446641778c0a) (w 0x6162b68dfe8307 0x8c20c3c3bb11a9 0x61a0c4c253146e 0x296a0c5c183158e)))) (q (q (q (w 0x37ba0c8c183020a 0x1adc39a8ad50402 0x64463081938d86 0x61c46b88cf11b2) (w 0x2ac20c8c8d50316 0x276c2b2856b1b3a 0x34f42418485134a 0x36c1f483ef0b02)) (q (w 0x273c1408a1701c6 0x23640d68a5b0d86 0x61c0c888d3119e 0x2c0c1818b020a) (w 0x62e69188b311aa 0x56607180db02b1 0xfa41a380fb0272 0x15b44e985671202))) (q (q (w 0x112c23b4191835a 0x2403b848308d2 0x107c0bb84d70b02 0xd7c19d800b029e) (w 0x1464467819111b2 0x1b6c34888d711a6 0x62c363835f0cf6 0xcec0c1800b0152)) (q (w 0x22ca004c18711aa 0x243a388d70806 0x22da03bc18711aa 0x61c03b81ad158e) (w 0x23540c180090ea2 0x2354004873d11b2 0x2354406800880ef 0x159c0ac8a5a82ef))))) (q (q (q (q (w 0x5662b689df0a8e 0x1d9417f8011001d 0x40c340809d068e 0xfa40ac80fb01fe) (w 0xd7c363833b13a6 0x1dc3f081770306 0x1d4446788d5030e 0x2d204ec8d50012)) (q (w 0x2c740888a371b16 0x5ac17184ef00fa 0x4b404e819b0ea6 0x1b1c0048751030e) (w 0x236446a807706be 0x2646a80090e7a 0x1f8c0048c9d0305 0xaa441c40779166))) (q (q (w 0x14e471984fe813b 0x240c38111835a 0x11da0accdf10306 0xb7423481fd00e2) (w 0x218c05f8c030892 0x107c2c0814f0906 0x1dc004800b0152 0x13bc46a873d0c2e)) (q (w 0x1c60ac88d88017 0x2d7a054c0e10771 0x19ca05fc5f30a72 0x138431883ab13ca) (w 0x64c39a84831112 0x61c0d68077029e 0x235430b80710e7a 0x1a6c27182e682b3)))) (q (q (q (w 0x300c2cb862d04f2 0x2435c800b10c6 0x13840c384230d8e 0x53c20f85810906) (w 0x2e03b88d50e7a 0x121400580bf11a1 0x107c0a785810906 0x1c439e80770fc2)) (q (w 0x22240d683ad11aa 0x61c0ac88d70152 0x24846f881830012 0x2414d88608013) (w 0x97c10b8c1a8017 0x1f443ae83bf0f4e 0x9cc14f857b01fa 0x1ed466f803680e3))) (q (q (w 0x1de4278cde806f 0x2435784c30615 0x51c16c87948153 0xfd41c48569121e) (w 0x26b400d86e71c86 0xbac18580db01c2 0x105205fc0090d5e 0x2cec0ff4147824e)) (q (w 0x1abc0fa8b9b0f6a 0x22220a7c2eb0012 0x3f404640b18162 0x2212046c0091612) (w 0x8220acc891028e 0x5ae00486af0c22 0xc2a06ec0dd11ad 0x5de00486af0cc6)))))) (q (q (q (q (q (w 0x2aba0c1c1cd0011 0x61e0bf88fb06fe 0x25c2498e291085 0x25e00486af1326) (w 0x240c5c00511b1 0x14ac23e8e068323 0x2ed41c24193900a 0xedc3108cb2832b)) (q (w 0x1bf46f941998012 0x18440c3419d9096 0x68e00486af0902 0x2234111816916f1) (w 0xa2c298813311ce 0x7d2099c40b06ae 0x2435789931042 0x242ce88ce82d3))) (q (q (w 0x6d61d280be834b 0xe20ddc2eb1979 0x264c0fa8541032a 0x2435782ed031e) (w 0x22cc07388888073 0xa341f98cac81cf 0x71e6c78482832b 0x73617587e91cdd)) (q (w 0x5de1db827502ed 0x20c20e8c3670011 0x2bca0eac0090d5e 0xea400486af04da) (w 0x63c2c5832c83b3 0x2aba0f2c2eb07ea 0x2d2c3038299052a 0x193a0f3c6df0012)))) (q (q (q (w 0x200468b41ed87da 0x85c3d387ad0b5a 0x15a457389b5109e 0x1abc72183f5017e) (w 0xed442b40bf8012 0x240708a5916a2 0x213c03841f785d6 0x252442b8bff0132)) (q (w 0x26617580090d5e 0x1abc17683a30615 0xcc09f41ff8012 0x8260708a57040b) (w 0x233a102c2050271 0x278c3b640dd81ba 0x182106c009027e 0x18609c813f040a))) (q (q (w 0x271a108c2231165 0x171a03bc3f100ee 0x7fc10489e30456 0x252417581a103ee) (w 0x2fc02341f78012 0x11e00481f70132 0x52c2a4808102cd 0x100410687950dfa)) (q (w 0x21aa040c0090342 0x231446e888f00ca 0x278c0f1819b0356 0x1b94573808100e2) (w 0x130404183f7041e 0x74c58f804704be 0x24175894910ae 0x19dc10080d2808f))))) (q (q (q (q (w 0x1d344598db1008e 0x233446082e1028e 0x18a023c8d711a6 0x11c06e406380fa) (w 0x2aa023c0090316 0x1a6c34683e30402 0x49c0a4804b0996 0x22cc4448223071a)) (q (w 0x2da032c46106ca 0x12c3c182d71b7a 0x22f411181270292 0x1b5423080650eae) (w 0x23341b285950012 0x1c6c211838111a6 0x21a2025c0090306 0x94417188670a22))) (q (q (w 0x6a4097894903a6 0xe7403b8b170862 0x2c241b980a90406 0xc8c17583f1138e) (w 0x1c621180090daa 0x1960c1806511d5 0x9c6278651079d 0x14cc24140278e96)) (q (w 0x13ac3a58701004e 0x22d446d82230da2 0x1c403288e31116 0x60c02588d306ca) (w 0x22ca013c191008e 0x26c42d340478682 0x2224170874d17d2 0x5c459404b9182)))) (q (q (q (w 0x11c46840659182 0x80c2b2875e808f 0x1c61f889c7047a 0x9e013859311ad) (w 0x244a4827310ad 0x2364038804a80ef 0x24002807701c2 0x2c2025c46106ca)) (q (w 0x12c46940718352 0x564443404b804e 0x20e6b687c68103 0x266004800500c9) (w 0x84468782e90105 0x9ac04c80471166 0x12c01388d308c2 0x1e3c466402791ae))) (q (q (w 0x235c013804791a6 0x1abc40a808c804f 0x2c7a025c2eb0012 0x2b444a488d103a6) (w 0x6dc266408d8012 0x8cc04686771182 0x234c00486d50646 0x644013804b004e)) (q (w 0x16845ee859e8097 0x32b434386e50e3a 0x31c5ae823b1032 0xcc27f82ef1176) (w 0x9540c18139027e 0x1abc0d681811052 0x1bcc05c40338012 0x17dc120408d8d7a))))))) (q (q (q (q (q (q (w 0xf404688d103b6 0x380402b83e3027a 0x36c33b84ff024e 0xde40d688b30066) (w 0x9c04c86d50846 0x1d54004804b11a6 0x235c004800511b2 0x1e460e4027808e)) (q (w 0xce004810509e6 0x269a013c02711ad 0x1dc08080fd13c6 0x38452c81a103fe) (w 0xbac14b88890012 0x2d5425f403d804e 0xf6c0db80df087e 0x230407a874d05c2))) (q (q (w 0x9c00285c9007a 0x2400288d90012 0x11e07288b2807b 0x236201ec03d0131) (w 0x2400285f503a2 0xf6013803d0132 0x764217839d0399 0x278c46c83f11612)) (q (w 0x12e0048005035a 0x371c2d587db02c1 0x184086805905de 0x19e43fd87a10f52) (w 0x8143dc87b50ede 0x7545ca8139027e 0x1660d680090d5e 0x11d2030cd6102ad)))) (q (q (q (w 0x120c22e82c709fa 0x16a400e859715b6 0x1d940188135010a 0x3d40ca81ad00c2) (w 0xafc46889170d7a 0x18c43280610eca 0x36c33b88b31362 0x6b40ca805901c6)) (q (w 0xf4004804b0a06 0x117423a4031804e 0x2b6c60186a10906 0x11b42c6848280b3) (w 0x1a8c352801d0b2e 0x7bc06482490106 0x1b4c09389b100b2 0x245c45988890d7a))) (q (q (w 0xc42f785f111a2 0x9c01e804b0306 0x2400288d90012 0x742ca80d8803b) (w 0x22ec38c401d8012 0xc600485f50d5e 0x234430789b100b1 0x74c0ed88b31112)) (q (w 0x2f40d681830062 0xc600e803d004e 0xf401881111199 0x195a00ec191003a) (w 0x17d43218207019a 0xf600e87548063 0x4fc10280ff02a5 0x40c029404b8272))))) (q (q (q (q (w 0x12c07180db0eca 0x60c058807100c2 0x14e46780dd119a 0x10b421883ab00e1) (w 0x374029828d07e6 0x9c00e803d119e 0x324c1658d7080a7 0x233462588890e96)) (q (w 0x17c401e88cf11a2 0x7406e800900a6 0x15c29b403d804e 0x67c4118dd50d06) (w 0x1abc2fa80e10756 0x2c446740538012 0x90c297843080c3 0x17c0d482c1026e))) (q (q (w 0x22cc018805300c2 0x2406e85f5017a 0x233403884a280bf 0xc4029805f01b6) (w 0x243aa88cf01ba 0x108c36a803d06f2 0x24013801d01ba 0x2c74007401d8322)) (q (w 0x7600e88d6804f 0x190c1038ce90e41 0xb940bd80268063 0xd427940278382) (w 0x184401b816b05b2 0x2442b80f10d5e 0x2ffc0c98816807b 0x984424803d0006)))) (q (q (q (w 0x1abc30880f10f62 0x130442b82eb0902 0xe00e80090dbe 0x233201ec0811115) (w 0xf4023c8c1008e 0x742028003007b 0x64c34340038012 0x13cc10185e90b52)) (q (w 0x1b3c23081011092 0x1ec413087b506ca 0x130446988cd006e 0x1abc1758cab036a) (w 0x38c004801d0dbe 0x101401e800301b6 0x11ba001c01d0012 0xf600486af0c22))) (q (q (w 0x15b44928bcf112d 0x26740b883f880a7 0x23ec6f2803d00a6 0x2c2b68531178e) (w 0x7436f86af0006 0x2400e859d0012 0x213c01b40038322 0x1004004400b9676)) (q (w 0x9e2778026806f 0x1f40bd84ef0311 0x3d4460886505c2 0xdc0e9819b0356) (w 0x17240dd87b51292 0x32ac17582970646 0x240c58009036a 0x7d42a38038806f)))))) (q (q (q (q (q (w 0x2420288888073 0xc00e8037008e 0x6442ce8008806f 0x297201bc01d006e) (w 0x264423f80f10a82 0x5d401e80e31bd6 0x167461188fb1bca 0x1a9c66385310ada)) (q (w 0x11e00486af0dbe 0x168202fc5471ad1 0x2e5a030c56b0fde 0x11c0c5407190ba) (w 0x7400180370012 0xc3aa88cc8007 0x22dc1708132806f 0x17b446040779186))) (q (q (w 0x21840d1807700f3 0x1de004818b0012 0x20600485030389 0x21646780e71181) (w 0x21c16180ad0361 0x20ac3ba87c30f36 0x124c255854f104e 0x4ac005870502d2)) (q (w 0x149433e850d0726 0x53c5d08041027a 0xa5461f80350076 0x31d4082808109e6) (w 0x38406d808505d6 0x74357807701c6 0x2e00480370006 0x32ac1fa80150261)))) (q (q (q (w 0x31d4082855918b2 0x1b7c00486af05d6 0x2403c88ce802b 0xdc0058191002a) (w 0x1162005c003003a 0x13d445385070206 0x52200ac47d0ae2 0x1f402780891b36)) (q (w 0x113c671886504d6 0x22cc18a8e2906ca 0x124c563888911a6 0x241d68a5d1966) (w 0x20ac00a854e806b 0x7540bb87bb0ffa 0x32cc24982a9006a 0x60c00483ad14ba))) (q (q (w 0xc0058191034a 0x18c4324035803a 0x5047148521089e 0x124c18e86af1112) (w 0x241d68a5d1966 0x38dc41b403b81c2 0x252c00486af0ae2 0x5dc183849503c6)) (q (w 0x124c18e869903aa 0x241d68a5d1966 0xc01a81910076 0xe01b801d0016) (w 0x25240b582370fd9 0xbac40a8cab1286 0x28ba005c0090d5e 0x331c5f98b3712f6))))) (q (q (q (q (w 0x6640c7818702fe 0x1b7c35781db03ce 0x159408d40358012 0x2194013814d15ea) (w 0x1abc0bb8611175a 0x230420288891166 0xe201bc0090b3a 0x1c8c3c9817f0ade)) (q (w 0xee36f80090d5e 0x1d9452e83051801 0x36c07187b902e6 0x331c01c80090bea) (w 0xec31f83c311a6 0x234446686df0d5e 0x36c004859d006a 0x37a41cb81788073))) (q (q (w 0x234c1148a3f04d2 0xba429f85f50f8e 0x9ac55280710136 0x102c0db81270012) (w 0x48401389048077 0x18fc3c98565032e 0x11842d783c31a36 0x183c20581b7024e)) (q (w 0x15c1828b7e809f 0xf6408c823f0d06 0x234c2fa8031040e 0xe42048b4b009e) (w 0xdc06b80db0076 0x22cc44488c111a2 0x101436f8035119a 0xc46780090b3a)))) (q (q (q (w 0x2a018ce4f003a 0x233c0da87b51666 0xc400489431956 0x2e00e8e4f0006) (w 0x2435783ad0139 0x502018ccf302ee 0x4bc34288a719f2 0x38a404b81810122)) (q (w 0xaa40c184930062 0x1e41d689111036 0x7142ca86df0d5e 0xc00e85030012) (w 0x11c0d140378016 0xcc01888cf0a62 0x26743fc80148063 0x11c0298de5033a))) (q (q (w 0x1abc2988bc70ada 0xc446780090dbe 0xc00e800b006e 0x1b2001c8770322) (w 0x24b4001400b85fe 0xc0968786802b 0xbac18583090036 0x10e200dc0090d5e)) (q (w 0x6f41f4839b05c2 0x15b423888fb0036 0x6e001836d0012 0x240c884b31181) (w 0xfc40c688cc803b 0x541b288c111b2 0xa018c009000a 0xc601880338a2e)))))))) (q (q (q (q (q (w 0xe6c1f481bd0871 0x74c10189ad136a 0x1abc170825904ae 0xd94004800306da) (w 0xc6018800300fe 0x88c36881150669 0x1fc1b288b306ba 0xd0a018c0310006)) (q (w 0xde1ae808b084e 0x24018801311b1 0xee0b18ca08073 0x230449683f10ada) (w 0xc01888d31166 0x6c45940478072 0xc4968039008e 0x6c03788d68037))) (q (q (w 0x95a00dc003008e 0x11e1a181131af6 0x13e0d980eb0289 0x225c2d08c3b0571) (w 0x22240d38aef0756 0x3d40238221009e 0x15b408a815f00fe 0xe4001801b06ba)) (q (w 0x11e001892d1182 0x2222027c03111a5 0xfa44c78117006e 0x1abc2b682e118ee) (w 0xe400480030036 0xc4968047009e 0xdc00b88d6806f 0xc4009801b008e)))) (q (q (q (w 0x4e01988cd0012 0x22cc4608e8d10c9 0x4c15a8e38802f 0x25240b28d088037) (w 0x390c464833708f2 0x4b435781090ada 0x250c17580090006 0x259402f40318026)) (q (w 0x24344d78cf9007e 0xfb4048868505de 0x15b452e8cb31bca 0x1abc29886df18ee) (w 0x240098003025a 0x7943084037875a 0x24001812d0d5e 0x143449283c88073))) (q (q (w 0x26440628329005e 0xe446487b50c12 0x250c4c78c770ada 0x4c1758109039e) (w 0xcc46640398012 0x56c25889ae807f 0xfc4721872711fa 0xc42b681d9017a)) (q (w 0x4c46c8943007e 0xc49688b3000a 0xe446c40318012 0xc4968031007e) (w 0xc600488b3000a 0x136200ac5950029 0x35b41ff849d02de 0xf3c6fd8b930906))))) (q (q (q (q (w 0xcc31b807b02ba 0x18ac35e8009000a 0xe600181b3022a 0x2e4c1348d6d193d) (w 0x454019807b02ba 0x132408540338006 0x26bc32484550b9a 0x13d4403802f0dca)) (q (w 0x9540b6867910a2 0x6bc45288970302 0xc8c444803910ca 0x24b4009856d0062) (w 0x4b400288d90d5e 0x2401f88d70006 0x225c2a1859e805f 0xeac0d3801b1bc6))) (q (q (w 0xc496856d02be 0xfc00288d90026 0xbe017801b8012 0x8643f8844717e9) (w 0x60461d805b00aa 0x6bc12289c1114a 0xea401988650582 0x57c01883230736)) (q (w 0x6c44481b30ada 0xc00288d9125a 0x2401f801303b6 0xe3c24389aa8037) (w 0x4c357801b106a 0x2364001892d0ada 0x234401f8009000a 0x5600a88d7005e)))) (q (q (q (w 0xc8c00180371259 0xfc00288d90062 0x19200ac0150012 0x5446b80310646) (w 0x19b200dc009000a 0xb942778439186a 0x23041ac800511b2 0xc0188009002a)) (q (w 0x534035402f8036 0x2ab431280d700ea 0x724017803d022a 0x2f1c44483e90c7e) (w 0x24b4298898f18ee 0x1446c83230c1e 0xc400a88c106b2 0x2401f801b0006))) (q (q (w 0x24b401a88d0805f 0x23640098323005e 0xc40048015000a 0x2bea00ac01b0006) (w 0x7f4083816504d6 0x20f41f8827d089a 0x25458f88c91c86 0xfc2b6818d0212)) (w 0x234c2f786af1286 0x62c00980150bea 0x24b4175800911ae 0xdc0031166)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,8412152194057900466201),(1,1245237),(2,2089081),(3,2535603292888582958786322291458097),(4,983093),(5,1107989974220062867),(6,85772108734599),(9,434216),(10,852021),(11,7084369458610010071081),(12,27771541841931476980144017406425353823809196572677),(13,125906296209461),(14,864759854777425973),(15,1139516816717439028),(16,247720521641435143),(17,100609676443681),(18,4686036011200463429657),(19,106113409368209),(20,563013731605815325),(21,106115153993780),(29,38387195238944507204976695),(31,704565),(33,855785096552194183),(36,172884214058024461204248386799918320517152),(37,14942254530466181971985),(38,584376917663376681137812709417),(44,76473118411319672397291684),(47,1837537373954220110),(48,3837386691425358962720),(50,1144053401693716534),(52,84121834545192),(57,84121834528808),(60,123703178821686),(63,10268778536),(65,968374537145385126),(71,12953264180),(72,2535571094356827459098052686889001),(74,139103724937412),(80,139103724937421),(81,8301967178909223223446),(82,802221719743082816760656986121),(83,1139540462862303411),(87,4612235524109293625421),(89,62870636581021727692275848),(90,9076626847213527859350),(96,8449410521610939695156),(97,4021840617514677665836),(101,127008962437172),(103,1044961022799355956),(104,105563586273341),(106,21104030036372685446239567487525290016),(116,69826370822199),(118,1040432129505288244),(119,86321663205428),(121,1148557008570081332),(122,1908776),(123,86321663090740),(131,21103847425358586812202240793481912343),(135,8523427192483634978969),(137,8560118003803140194344),(143,118208037281844),(146,436899197473005597),(148,968374534258720808),(157,8560113500203512963112),(161,8449437548705657290792),(173,4095636594410358423596),(175,69825297129531),(182,37480279499791652299735068),(185,314474553005990655443782287404),(194,38387195238940656766492694),(197,1032313),(198,70126220505421030774784055),(206,119688342164338246664437836),(225,73751264200036359472685117),(226,963840147366273049),(227,9335065932174101938336),(229,2040001),(235,4280108551390592573478),(239,4612235524110165966893),(245,95118829191208),(246,314469716896838773715000213548),(248,90718635196456),(249,125905154768936),(252,125905692565556),(253,125905155432500),(254,774709854475821097),(256,139103053660317),(258,17593863929863),(268,30829748465705265861550086),(269,100617059360808),(270,8560118008750942519336),(272,100616522227752),(273,127005875298344),(279,1035923583015108649),(284,16442687540),(293,38388007003775639980097581),(296,8560118009300832780328),(300,8560118009300698333224),(307,55011880739619910873260086),(321,2039894),(323,9445872513896452309044),(324,572025876515348512),(328,1819489987478298665),(337,12819341489),(338,140204712960052),(342,81922609283100),(343,9002857885867223318580),(347,38388007003771790145626129),(350,3837377657284981891077),(351,4464575992126815543303),(355,108312969494662),(364,1787959290313760772),(368,12953460776),(379,12282388532),(392,9002839868169239298100),(395,846777896022474804),(396,828757449729155124),(397,9002857885867223187508),(398,572025879065714767),(399,9002857882567748780084),(402,1071986469256954001),(415,15638241320),(417,855785096552431766),(421,136901614297140),(424,101717106917416),(425,101717107744820),(429,314466089639638480371205775385),(432,7895778489426350972983),(433,106115287646248),(434,15638257704),(436,101715093651496),(437,136901613223976),(439,9187050574586019586103),(442,2398355982997856133142),(443,9150449853405433364521),(458,4685968447310448222249),(467,38388006918205595376345110),(471,4685909879623900176409),(483,1126023616599310493),(486,139100906020916),(488,16443547700),(489,106115556941876),(490,139100905775156),(491,139100905906228),(494,9002857885867558862900),(496,74357940746170611323273268),(498,9482766002593492795444),(510,85770296369245),(511,76473561164703735578198173),(515,574460400068223070638363279400),(533,3837386693622905561120),(538,139103590695076),(553,8523224525002375233576),(557,572024229395554366),(566,9076798001593970106518),(573,702630267856863264),(580,9334881264244320411700),(582,103915527053364),(583,1148554810553204776),(586,4021840609816753848364),(598,1031427681042202664),(603,9002857885867223064628),(606,4685909891719199268893),(618,9076766458802043297844),(630,314474553190453592580847755289),(636,1751949738842415122),(642,38387232159450402621153321),(645,47834259382294),(659,522471439086608434),(660,572024229395554336),(661,1801492083522560018),(662,1139511322648936488),(664,572025878663061551),(666,74357940935342691024519315),(668,391835709717291015),(669,1031424930250530868),(680,1031410636598706216),(685,1144031961216901145),(687,1121500773102043188),(703,4612235521357964099629),(715,134155788370125),(730,1153058409375260724),(731,5922750837791199965689772211765252),(732,69822255308792517060386856),(734,1153060608197230779),(737,1062975419294580776),(743,574473698252265853157117050920),(745,139100905914420),(747,9076626847213594787892),(751,391851654649405462),(757,140204444524728),(765,1022420481855488052),(772,2535600808242131822202296369053714),(773,1139516820878950452),(777,118210453495860),(796,6936804524215174070300),(798,1121500773101920308),(807,4021840619162602684460),(814,8449437548707335872564),(818,8449437545957482864692),(821,84122639843380),(826,2576106208444461033808192818479136),(829,1139547611432681512),(831,9445881518898026217662),(839,4990047223805073543605530114949160),(844,572025879065534511),(858,1139536614906896436),(861,1153060607525888052),(866,184665178586120197),(875,76473819184913245789143092),(876,1139511321576022068),(889,127008962699471),(890,4280113054993776779309),(893,136904567169207),(905,1148513574035103796),(906,1153060608667254972),(911,139103590424628),(927,79167588868105),(932,4685909891719199383577),(935,9002857885865813893172),(940,1253462),(941,1139511871331786804),(942,216055242866692),(945,213858904293420),(946,222652312633348),(947,1044961022799028276),(948,224851335888900),(949,671089675154432022),(958,3350799),(966,571992890495336480),(968,16980549684),(969,69827377872990),(976,3252517),(978,77380661402830224840327313),(980,3252519),(983,274853519207667371243443904518),(984,216057927548972),(985,14646976032994075500562),(986,217707194990636),(988,222105241501740),(989,224854020571180),(992,1819489987679600669),(994,134155922612429),(996,213861052039244),(998,216060075294796),(999,220458121805900),(1002,1153061709118619823),(1009,983142),(1016,3318085),(1017,257507245719818253582884552710),(1025,217709342736460),(1027,69826371084375),(1028,1837518131762454546),(1030,17249017980),(1033,3318097),(1037,563017030878896181),(1049,4686031507602312454169),(1054,70126220505419381507285014),(1066,1824005133320118278),(1082,9002839860471919697972),(1099,572010484829118496),(1106,571992889958408224),(1107,69825095983126),(1124,51682885427219),(1149,69827377741886),(1152,563003286044123168),(1157,572017629976780822),(1163,15905816676),(1167,1253496),(1168,983064),(1171,1139547611433050296),(1173,17114325164),(1174,1253472),(1183,4686035998007800373303),(1185,571987392802971689),(1189,3320765255823988736044),(1205,1153060606586618013),(1213,69825498669118),(1218,2039832),(1223,572025878662783005),(1224,218254266122244),(1230,4095636601008770613294),(1239,572010484829143110),(1263,572010485164728352),(1271,436871705521209361),(1275,15301812341),(1305,702645114888167556),(1306,19275915559573569869821912760382242852),(1310,16712114228),(1313,563003285104205849),(1326,572025880273715260),(1340,8191178622027387027601),(1341,135255434215631),(1345,1071984270166999255),(1357,1071978770998018193),(1361,35062833733974060490399749),(1367,69827377872958),(1376,71335183583358810579746878),(1383,184665178854596613),(1389,1139538264443338916),(1391,3173083187703512612868),(1393,7121289990348714901664),(1395,34088551653395),(1399,572010485097168925),(1403,391851654649405465),(1406,37478951172067865758367772),(1411,571992890495352854),(1416,3837386691973973729321),(1418,1823973793681547270),(1419,69822679752751),(1423,139103724937380),(1430,1139548160047980764),(1439,70126220505415531740192793),(1459,139104194699489),(1465,405368501919383568),(1476,19042574141505591390339090),(1477,38386715538020300621275180),(1480,423386197889835030),(1486,38387232159441056772317225),(1494,436871705521192977),(1501,4280131071041889673284),(1507,572025879535558743),(1519,436900847075991577),(1520,4685909894469454929945),(1526,1013406683718885509),(1528,292768063391211537),(1536,3837386660635610390535),(1537,15369609380),(1540,9445777926760881823889),(1546,47833453633555),(1549,33539064520742),(1553,51682885181459),(1561,572025880273846364),(1563,38386900045993434027507756),(1565,53332622811168),(1576,6165973851538228195355205413535749),(1577,563003286044024861),(1579,4058752127205888016406),(1590,562985690569449504),(1595,572025878663061566),(1604,3837138962656239230993),(1609,139103590686896),(1621,4686036011199792324653),(1622,436884902143983641),(1625,572025880273846332),(1635,572024229798355023),(1637,31435797845041965414162437),(1639,69826370871355),(1648,105007723020320),(1649,1819524072808636460),(1650,4462635249165255850931743397904516),(1651,140754602811564),(1652,554003234286264358),(1665,626471413061253009550160543838),(1667,4095641094161963606038),(1673,1139536614571647164),(1675,4280086022948169146423),(1677,1044962122311065735),(1679,74356059178275094828253334),(1681,1843320),(1686,139103322218702),(1687,139103590449316),(1695,106115557081140),(1697,855785096552431751),(1705,9445881521099733975212),(1709,727940178971566247381821734952),(1713,4280113056093489889316),(1718,12819292332),(1727,12483698833),(1732,100615448576132),(1733,12282159236),(1738,563017030409134125),(1748,292758716737069073),(1754,101553347939368098071150657),(1759,1153058410315161784),(1774,19647332212725034982252566),(1777,292758717542432797),(1778,4612235521360111845453),(1789,9335151509363181977757),(1790,314473646016437503046470606892),(1808,21103259163667166444476969642063085572),(1810,2576081440877856162699231914672132),(1815,19647295278696244109811718),(1816,139101174472756),(1825,69825297080375),(1828,1112493574183149725),(1833,136904567095422),(1834,292766963879583761),(1835,572017630178107414),(1845,100615582834820),(1849,138548934877277),(1858,4685909879624235933721)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2728372 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x4c00a85f511a5 0x1384026402f8012 0x5e40a884830c5a 0xe6c61988890a7e) (w 0x41c24a84a701ae 0x20f46f2815b0c12 0x740de88c91c86 0x250c4c7856d178e)) (q (w 0x1abc45986df1956 0x17d42fb85ef0006 0xbc0048013002a 0x1446c801b007e) (w 0x2344001892d0012 0x2400980150bee 0x1bb429a87168037 0xb1c241827f05fe))) (q (q (w 0x2c7c53d844d03fa 0x1af42fb8917012a 0x346c36888d70142 0x17d4469801b0b5e) (w 0x542f780090026 0x206c0af8090803b 0x1a1408788c1075a 0x18fc2f18451135e)) (q (w 0x16bc36888891bca 0x263c2b68531178e 0x1abc46c88d30dbe 0x542fa85ef0006) (w 0x14009801d0036 0xc496803f0012 0x4c00a85f711a2 0xf342de40038012)))) (q (q (q (w 0x17ec2e040098006 0x32b2009c39b0c3a 0x6b42bf845b0092 0x5636f86ab07e2) (w 0x414355818509d9 0x7624580c28037 0x2302017c0030fe5 0x10a018c003011e)) (q (w 0xd4412881130546 0x32ca019c0030442 0x21da01aca5d0c9e 0x173a01bc00306d2) (w 0x21da01cc00f00e6 0xc443b403d8eb2 0x1a410e85d28063 0x2c7c56d80390bf6))) (q (q (w 0x7cc1e88875067e 0x24fc13340398006 0xe446b88d90ada 0xf400280370aa2) (w 0x63446940378006 0xfe1f885050073 0x183c01f85f50071 0xdc46c88b307e2)) (q (w 0xde43b803d000a 0xc06786a30181 0xc401b88d48073 0x23641cd8e84806f) (w 0x3ec2364043800a 0x14fc2cf85650272 0x10c18f871701ae 0x1a5434d86a30d42))))) (q (q (q (q (w 0x235c48b8adb0b86 0x16c446688d9004a 0x7cc0d6800507a2 0xdc4598003067e) (w 0x11e3a488d88087 0x2ca024c8b3000a 0x27c2778d7f00ce 0x7e45f883ff10ca)) (q (w 0x1bbc1f282af055a 0xf5438a8717014e 0x13600183d102aa 0x134027c3af1111) (w 0x9448b88d707e2 0x13600288d90b62 0x18fc2288a9b002d 0x234c2fa8395173a))) (q (q (w 0x14fc2cf85650de6 0x108c1bb88cd009a 0x23640d680490086 0x5e01b812d000a) (w 0x13400b8201009d 0x1446c802511ae 0x108c024804306ee 0x5e4598037025a)) (q (w 0xff42a583d30c71 0x4c61940438006 0x235c022804314ba 0xb8438f825104b2) (w 0xf440f9833f06c6 0x4e001800511b2 0x35c008803919c9 0x21944f78bad05b2)))) (q (q (q (w 0xf4c3078c03004e 0x2c42008c003036e 0x165c46985a90bea 0x35c0be80930f8a) (w 0x21940fc81fb175a 0x1fdc22b80270022 0x14a401087cd1006 0xf4c36f801307a2)) (q (w 0x2364466811f036e 0x2192008c003000a 0x47c00881ab004e 0x235c73985470a82) (w 0xc29f88cd1182 0x447188d128023 0x4600188c10a7e 0x167c2d185690039))) (q (q (w 0x47c01340138a52 0x6ac0d088651112 0x297461982770026 0x1446c85b10dbe) (w 0xc00f401d8006 0x6c008801c803f 0x230400f88d7038a 0x5c01b800511b2)) (q (w 0x19fa008c8d51166 0x165c067892b19ce 0x4200bc00307a2 0x11c466401d930a) (w 0x230446b8515054a 0x4445980030396 0xd8446c4021803a 0xf441b5848f0a2a)))))) (q (q (q (q (q (w 0x1dac01c40278006 0x5c34d87d50e26 0x2f7a01bc003020a 0x1a6c6048d530aca) (w 0x3954432801709de 0xa0c01b83fd01a2 0xdbc46c86c30e7a 0x72c30688c1004e)) (q (w 0x84008801d1166 0x4449688768023 0x760018310802f 0xc6a010c0030631) (w 0xc18f40278006 0xe60018316806f 0x1e42021c0031479 0xc1e840458006))) (q (q (w 0x12600182f6808f 0x7e2026c00303d1 0xc0fd404f8006 0x1560018e3080a7) (w 0xf5a02bc00307a9 0xc1ee405b8006 0x19e001855e80c7 0x1222034c00307c1)) (q (w 0xc246406b8006 0x1be0018d3e80db 0x174a038c0030b69 0xc2eb40738006) (w 0x1de001811e80eb 0x8e203dc0030f65 0xc305407d8006 0x21600182868103)))) (q (q (q (w 0x2bf2043c0031711 0xc00040898006 0x22e001863c8003 0x1972046c003096d) (w 0xc33240918006 0x25600186b48127 0x14ea04bc0030d75 0xc36b40998006)) (q (w 0x27600186d88137 0x1d6a04fc0030e9d 0xc3b340a18006 0x2a600185b6814f) (w 0x32a055c003019d 0xc01540ad8006 0x2c600182ac8057 0x19aa059c00301dd))) (q (q (w 0xc30940b78006 0x2f600183528173 0xf4a05fc0030695 0xc07b40c18006) (w 0x316001836a8187 0x23a063c00303e5 0xc1b4408f8006 0x32e00183628193)) (q (w 0x7c2066c00301d9 0xc01140cf8006 0x34e00183508047 0x135206cc00303d5) (w 0xc25640db8006 0x37e001814281bb 0x101a070c0030a59 0xc09440e38006))))) (q (q (q (q (w 0xe00180f281cb 0x3a008c011119d 0x144400840c38186 0x5c002855a81cf) (w 0x22cc0088d2301ce 0xdc029800e800b 0x5e0c588d48023 0x21dc05b833f0065)) (q (w 0x34c06f80dd018e 0x86c3474053800a 0xcfc56d80730d2a 0x34c063804911ae) (w 0xd1a073c00501ba 0x12409c80fb19c2 0x37401180d70736 0x1436980d301be))) (q (q (w 0x151418e800681d7 0x1b7c52e84330a9a 0x8c2d8818b0d56 0x1405688d3119a) (w 0x23641fe89de800f 0x235428c85eb119e 0x55407588cd000e 0x31c19f80330162)) (q (w 0x3741cd80d301be 0x14c07380050046 0x1bc10d8250800f 0x31c460833f05c2) (w 0x1c00280dd01a6 0x18c02780b4800f 0x2f473580db00e6 0x1436980470132)))) (q (q (q (w 0x37ec05d80f88067 0x34bc02c8adf005a 0x4e4102805d0c1e 0x11c01b80d7027e) (w 0x1c28180490646 0xa42016c877000a 0x333c2ec8cc710aa 0x183c336863f19d2)) (q (w 0xacc160886509de 0x30040418203047e 0x140c02481d3009e 0x2b446980070bea) (w 0x183c1924037800a 0x20c15082ab10ca 0xe6c02d80731caa 0xcc43b8037005a))) (q (q (w 0x23640118049119e 0x144400280070006 0xe46b85b1122e 0xc46a80bf124d) (w 0xe46b80050da6 0x1eec02f80131865 0x16c44678cc718da 0x234c14488a50dbe)) (q (w 0x1c0028023015a 0xc00b85110027 0x32001c51511aa 0x1d46b6822f0122) (w 0x4e00988d4801b 0xb600280bf1ca5 0x19c1a4800d00d1 0x1c0568049008e))))))) (q (q (q (q (q (q (w 0x3600280bf0d8e 0x19d2001c0031199 0xce2b68897024a 0x2cb404280a31a59) (w 0xde3a58009000a 0x26c027805b00c5 0xcc46781bf006e 0x27444488a51bc6)) (q (w 0x1c0018023008e 0xde0028115017a 0x297415a82bb03d9 0x70c2198cb3085e) (w 0x5c05e803711ae 0x11c2d8892110ee 0x1401180070092 0x35fc39f8244806f))) (q (q (w 0x10d433681d30566 0x340c34d86ef0c7e 0x183c00380470e2e 0x15c1ad8888809f) (w 0x14fc267804f0736 0x8c2b68be10b42 0x1405688d30bea 0x38bc025404f800e)) (q (w 0x333c21988650f72 0x18fc1598d7f1bc6 0x2d9c64988890012 0x13c46780950e96) (w 0x22942d888d7122e 0xc46a8539002e 0x1c01b80050046 0x120c05182688013)))) (q (q (q (w 0x39241e385970156 0x1a5434b833d0672 0x183c00280470d26 0x362c53c404f8372) (w 0x159431f866d0c5e 0x219447d8aaf17da 0x1c15982c1084a 0x344275860f000a)) (q (w 0x17402640538846 0x1c2d88243047e 0x48c0588010809b 0x124023800b069a) (w 0x36241a1400b800a 0x1a5402780a7013e 0xfa402682030016 0xecc3d080530862))) (q (q (w 0xd43da839b01a2 0x24009828918da 0x5c2fa860f114a 0x11c2d888d311aa) (w 0x1405680230846 0x11ea003c007006e 0x233c007856d0126 0x20343a88123023a)) (q (w 0x14740168dbf001a 0x1b1c00180230092 0xe0028007017e 0x2302003c08f10ed) (w 0x235400180050056 0x1bec00188c08013 0x3142001c0050012 0x40416c87bd1c5e))))) (q (q (q (q (w 0xe7c6ee87b50ec6 0x1e342178b1704de 0x643e7400587e2 0x14ac3de877d0ed2) (w 0x6b400084f91012 0xd9454140098006 0x345c2d485ab11a6 0x390c294863f0012)) (q (w 0x9bc04486e701d2 0x2b9c58b897b0202 0x32b40028375085e 0x22cc4fb83f1004a) (w 0x6b400088d111aa 0x1eba005c003007a 0x14a40048d170b56 0x1b9c60d80e91c86))) (q (q (w 0x25ec080826f0112 0xdd42178ae7162e 0x1ab400a8cad000a 0x22d447088dd07e2) (w 0xf400081ad0016 0x1646788c10006 0xe446b80290161 0x10bc06c80e10736)) (q (w 0x1d41a380b507d2 0x21dc00080d301ca 0x12409389f70a2e 0x235400186d30046) (w 0x230446788cd000a 0x284035800e800b 0x3040db8ae28013 0x347c0048a328017)))) (q (q (q (w 0x39404080e1011a 0x32c04780490da6 0x7c459400d80aa 0x1403e88d7001a) (w 0x4601588b2801b 0x8400780f501c5 0x1dc005826501b2 0x2b02005c2e10196)) (q (w 0x122c30e8b8b01ea 0x77c2948aef099e 0xff40d08a431866 0x22cc170800b1112) (w 0x3436f86ab0172 0x2e4678005000e 0x14047800110ed 0x646780030016))) (q (q (w 0x2332002c0b30185 0x2342000c8d50002 0xa0c000400b8006 0x23041f8803a8003) (w 0x2302006c0010ada 0xd940c6400f8e92 0x446088d307e2 0x7843144013801a)) (q (w 0x11140548d631776 0x20ec6ad845108ee 0x1f2426787a10f52 0x168407a807f1006) (w 0x16ac03081251876 0x1ab4011856d0be2 0x22cc04e888911a2 0x33c73540158006)))))) (q (q (q (q (q (w 0x1b4405b8349003a 0x5446980cd0446 0x22cc46080c90092 0x5646b804510ee) (w 0x400a891f1101 0x204c6da40158026 0x92c6f28ce302e6 0x23ec3c983ed0c82)) (q (w 0x1b7c2b685f10b56 0x6600188d10d56 0xd2473580cf0275 0x234c11186d106ca) (w 0x21dc45980c90092 0x5446a88c10032 0x2dca00ac0130002 0x6609280331b52))) (q (q (w 0x7606982211a85 0x7400480191111 0x1842158c3b0b42 0x3842f881ad1ada) (w 0x15b446b88d11182 0x234a004c00301a6 0x22cc06980090b72 0x5400988d50ada)) (q (w 0x15045b940098002 0x14a45f085a1056e 0x42b681ad1bca 0x5446086ab0dbe) (w 0x19ea004c8d50012 0x4c46b88b30d8e 0x200ac009018a 0x1b4013401998ee)))) (q (q (q (w 0x22c1a280050436 0x10c444801907d2 0x22cc3638049018a 0x2304000856d18a6) (w 0x1600480150026 0x141c2e881d7010d 0x13d44bd88070a4e 0x2642004c5ab0ada)) (q (w 0x240ce815b1996 0x234a004c6e5100e 0x22cc006803f0c06 0x235c46885f7013a) (w 0x446088d5000a 0x230425e88890006 0x5b2006c001000a 0x229444b8c3b0012))) (q (q (w 0x6b429c8c2317c2 0x12f40068877001e 0x230435685f702be 0x142b688d111aa) (w 0x352004c0030002 0x1b7c6f2853118da 0x36000856d0d56 0x24fc00680231165)) (q (w 0x2446088d50002 0x1d244594005800a 0x203430b898500e2 0x364c280048013) (w 0x1f8c2cf85411bf9 0x6b400589011b2a 0x1b7c36a80010ada 0x140008009001a))))) (q (q (q (q (w 0x20cc03240059182 0x1c6c46b887711aa 0x4002808f0846 0x3600d88d48013) (w 0x1c006801111a9 0x72c00280010012 0x341c1d34001800a 0x4141f88e570bbe)) (q (w 0x1a1c27a8a34800b 0x1d9403d81dd057a 0x30542858458800f 0x2629c80ff09ee) (w 0x233a006c02f0d89 0x17d428240018002 0x462888000801f 0x1d2c2ae8097038d))) (q (q (w 0x4600888cc8027 0x10c402882b308a5 0xd2407d8023027a 0x1b44111834507d2) (w 0x200ac04901a6 0x2cfa00cc8770a36 0x2bdc2e888d306ca 0x4141f8890b0662)) (q (w 0x14008401b9166 0x6c00840058016 0x6406588c101a6 0x4fc0e980a4803b) (w 0x1f0471780630fe2 0x17c401186ad0736 0x2c5402582c4803f 0x1bd43d887b90f7e)))) (q (q (q (w 0x44217843307da 0x16ac00f800b0d5a 0x17c4011842b057e 0x25ac009401f8016) (w 0x235c009c74b00ae 0x234c00f88890372 0x403e801b002a 0x1ec343401b8022)) (q (w 0x30dc3da84f51846 0x2bc34c831d1296 0x5414488d30b56 0x146ca88b30046) (w 0x1ab4008801b0dbe 0x71403c40158016 0x400e80150037 0x235400c80110a06))) (q (q (w 0x4e0dc8012802b 0x4c4448acf1c41 0x8c29c88a511ae 0x4e00880190002) (w 0x21243118aa30eb9 0xbc44ce864902b6 0x12bc02082990d06 0x2e4458388a70662)) (q (w 0xfc45738af71cae 0x4c4598105001e 0x2c35685f70032 0x308c003400f8022) (w 0x16ac057831d186e 0x1b7c00586ad0bee 0x1e3dc87b50022 0x14e41d98acf1c49)))))))) (q (q (q (w 0x2400689908027 0x1eec3da82190ffa 0x67c00940098a72 0xa240038008801b) (w 0x22cc0118539114a 0x365400c8005001a 0x542fb800f0dbe 0xc4002c0110016)) (q (w 0x140c00080050036 0x428c88d50022 0x2362002c0170003 0x10c062848f0002) (w 0x261400b4005800a 0xb0464440078002 0x18fc62b4009800a 0x2443284ef0f4a))) (q (w 0xa0c45981050416 0x1cf42f980711182 0x234430b81cb0d86 0x5c0c588d90fc6) (w 0x140018001000e 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1.H1 := by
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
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
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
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
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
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
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h36 h42 h56 h59 h64 h79 h81 h100 h106 h108 h120 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3995 u42 42) u106 106)
  have u33 := (R (R Z4081 u42 42) u106 106)
  have u97 := (R (R Z4082 u42 42) u106 106)
  have u53 := (R (R Z4118 u42 42) u106 106)
  have u117 := (R (R Z4119 u42 42) u106 106)
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2728372 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3663,(R u1 Z3 1),(R u1 Z3 1)⟩,(R Z934 u81 81),(R Z1579 u15 15),(R u120 Z2678 120)⟩,⟨⟨Z262,Z3937,Z262,Z262⟩,(R u85 Z1108 85),(R u101 Z1889 101),(R u57 Z2926 57)⟩,⟨Z520,Z1288,(R (R Z2112 u97 97) u106 106),Z3178⟩,⟨(R u79 Z754 79),(R u21 Z1456 21),(R u79 Z2417 79),Z3413⟩⟩,⟨⟨⟨(R Z61 u130 130),Z3742,(R Z61 u130 130),(R Z61 u130 130)⟩,Z970,(R u79 Z1599 79),Z2771⟩,⟨⟨(R u79 Z344 79),Z4027,(R u79 Z344 79),(R u79 Z344 79)⟩,(R u85 Z1156 85),(R u101 Z1939 101),(R u121 Z2942 121)⟩,⟨Z554,Z1340,Z2276,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z790,Z1504,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3491⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3814,(R u1 Z104 1),(R u1 Z104 1)⟩,(R (R Z1013 u28 28) u148 148),Z1657,Z2823⟩,⟨⟨(R u1 Z415 1),(R (R Z4068 u42 42) u106 106),(R u1 Z415 1),(R u1 Z415 1)⟩,Z1199,(R u101 Z1995 101),(R u121 Z2981 121)⟩,⟨(R u108 Z598 108),Z1385,Z2332,(R u120 Z3298 120)⟩,⟨(R u79 Z811 79),Z1525,Z2589,Z3547⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3902,(R Z164 u36 36),(R Z164 u36 36)⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u100 Z1799 100),(R u120 Z2888 120)⟩,⟨⟨Z471,Z4130,Z471,Z471⟩,(R u120 Z1226 120),(R u120 (R u100 Z2049 100) 120),(R u57 Z3111 57)⟩,⟨Z690,Z1430,(R Z2376 u106 106),Z3322⟩,⟨Z902,Z1545,Z2639,Z3610⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3670,(R u65 Z19 65),(R u65 Z19 65)⟩,Z944,Z1584,Z2682⟩,⟨⟨Z284,(R (R Z3950 u42 42) u106 106),Z284,Z284⟩,Z1128,(R u37 Z1907 37),(R u121 Z2930 121)⟩,⟨Z532,(R (R Z1310 u28 28) u154 154),(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R Z3182 u64 64) u190 190)⟩,⟨(R u79 Z764 79),(R Z1470 u157 157),(R u79 Z2424 79),Z3422⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3747,(R u65 Z67 65),(R u65 Z67 65)⟩,Z980,Z1614,(R (R Z2777 u53 53) u56 56)⟩,⟨⟨(R Z374 u136 136),(R (R Z4039 u42 42) u106 106),(R Z374 u136 136),(R Z374 u136 136)⟩,(R u85 Z1167 85),(R u37 Z1959 37),Z2946⟩,⟨Z558,Z1358,(R u37 Z2285 37),Z3258⟩,⟨Z794,Z1511,Z2488,Z3501⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3820,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1017,(R u100 Z1750 100),(R (R Z2829 u53 53) u56 56)⟩,⟨⟨(R Z429 u137 137),Z4077,(R Z429 u137 137),(R Z429 u137 137)⟩,Z1213,(R u101 Z1999 101),(R u121 Z3036 121)⟩,⟨(R (R Z642 u5 5) u15 15),Z1391,Z2344,Z3303⟩,⟨Z815,Z1530,Z2594,Z3553⟩⟩,⟨⟨⟨Z175,Z3909,Z175,Z175⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R Z1817 u97 97),(R u120 Z2906 120)⟩,⟨⟨(R Z484 u42 42),Z4138,(R Z484 u42 42),(R Z484 u42 42)⟩,Z1235,(R u120 Z2053 120),(R Z3129 u53 53)⟩,⟨(R Z695 u142 142),Z1434,Z2385,Z3327⟩,⟨(R Z908 u17 17),Z1553,Z2644,Z3632⟩⟩⟩,⟨⟨⟨⟨Z35,Z3692,Z35,Z35⟩,Z954,Z1588,(R u120 Z2686 120)⟩,⟨⟨Z293,Z3954,Z293,Z293⟩,(R u21 Z1132 21),(R u37 Z1911 37),(R u121 Z2934 121)⟩,⟨Z541,Z1325,(R u108 (R u100 Z2254 100) 108),Z3206⟩,⟨(R u79 Z772 79),(R u85 Z1482 85),(R u79 Z2428 79),Z3428⟩⟩,⟨⟨⟨Z88,Z3755,Z88,Z88⟩,(R Z988 u81 81),(R (R (R Z1631 u28 28) u64 64) u160 160),(R u120 Z2793 120)⟩,⟨⟨Z401,Z4050,Z401,Z401⟩,Z1180,(R u37 Z1970 37),(R u57 Z2951 57)⟩,⟨Z567,(R (R (R Z1366 u28 28) u59 59) u155 155),(R Z2299 u173 173),Z3262⟩,⟨(R Z801 u15 15),Z1515,Z2541,Z3517⟩⟩,⟨⟨⟨Z141,Z3825,Z141,Z141⟩,Z1037,Z1765,(R u120 Z2839 120)⟩,⟨⟨(R u65 Z447 65),(R (R Z4116 u42 42) u106 106),(R u65 Z447 65),(R u65 Z447 65)⟩,(R u120 Z1218 120),Z2020,(R u121 Z3040 121)⟩,⟨(R u79 Z648 79),Z1422,(R Z2354 u42 42),(R u120 Z3307 120)⟩,⟨Z822,Z1537,Z2613,Z3598⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3917,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u21 Z1080 21),(R u108 (R u100 Z1853 100) 108),(R u120 Z2910 120)⟩,⟨⟨Z496,Z4152,Z496,Z496⟩,(R u57 Z1248 57),(R u120 Z2057 120),(R u121 Z3143 121)⟩,⟨Z708,Z1441,Z2394,Z3372⟩,⟨Z923,Z1560,Z2649,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3701,(R u1 Z40 1),(R u1 Z40 1)⟩,(R Z962 u17 17),(R u79 Z1595 79),(R u120 Z2691 120)⟩,⟨⟨(R u79 Z331 79),(R (R Z4023 u42 42) u106 106),(R u79 Z331 79),(R u79 Z331 79)⟩,(R u21 Z1142 21),(R u101 Z1934 101),(R u121 Z2938 121)⟩,⟨Z546,Z1336,(R u108 (R u100 Z2266 100) 108),Z3210⟩,⟨(R u79 Z776 79),Z1496,Z2439,Z3447⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3774,(R u1 Z99 1),(R u1 Z99 1)⟩,Z995,Z1653,Z2797⟩,⟨⟨Z405,Z4058,Z405,Z405⟩,Z1190,(R Z1983 u167 167),(R u121 Z2974 121)⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z1374,(R u101 Z2317 101),Z3293⟩,⟨(R u79 Z807 79),Z1519,(R Z2563 u178 178),Z3524⟩⟩,⟨⟨⟨Z152,Z3872,Z152,Z152⟩,Z1041,(R (R Z1788 u33 33) u36 36),Z2849⟩,⟨⟨Z460,(R (R Z4123 u42 42) u106 106),Z460,Z460⟩,Z1222,(R u100 Z2044 100),(R u108 Z3097 108)⟩,⟨Z674,Z1426,Z2369,Z3317⟩,⟨Z897,Z1541,(R (R Z2619 u59 59) u179 179),Z3603⟩⟩,⟨⟨⟨Z184,Z3930,Z184,Z184⟩,(R u85 Z1103 85),(R u37 Z1873 37),(R u57 Z2918 57)⟩,⟨(R Z507 u106 106),(R u121 Z1268 121),(R (R Z2086 u33 33) u42 42),Z3166⟩,⟨Z720,Z1446,Z2411,Z3382⟩,⟨Z927,(R Z1574 u15 15),(R u120 Z2674 120),Z3645⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3665,(R u1 Z5 1),(R u1 Z5 1)⟩,Z936,Z1580,(R u120 (R u100 Z2679 100) 120)⟩,⟨⟨(R Z270 u5 5),Z3943,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 Z1109 85),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u57 Z2927 57)⟩,⟨Z521,Z1294,Z2170,(R (R Z3179 u64 64) u190 190)⟩,⟨(R u79 Z755 79),(R u21 Z1458 21),(R u79 Z2418 79),Z3415⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3743,(R u65 Z62 65),(R u65 Z62 65)⟩,Z971,Z1606,Z2772⟩,⟨⟨(R u79 Z346 79),Z4033,(R u79 Z346 79),(R u79 Z346 79)⟩,(R u85 Z1157 85),(R u101 Z1941 101),(R u121 Z2943 121)⟩,⟨(R u79 Z555 79),Z1341,(R u37 Z2278 37),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z791,Z1506,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3495⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3816,(R u65 Z116 65),(R u65 Z116 65)⟩,(R (R Z1014 u28 28) u148 148),Z1658,Z2824⟩,⟨⟨(R u1 Z417 1),Z4070,(R u1 Z417 1),(R u1 Z417 1)⟩,(R Z1204 u56 56),(R u101 Z1996 101),(R u121 Z3026 121)⟩,⟨(R u108 Z604 108),Z1388,Z2333,(R u120 Z3299 120)⟩,⟨(R u79 Z812 79),Z1526,Z2590,Z3548⟩⟩,⟨⟨⟨Z172,Z3903,Z172,Z172⟩,(R u85 Z1060 85),(R u100 Z1800 100),(R u120 Z2889 120)⟩,⟨⟨Z473,Z4131,Z473,Z473⟩,(R u120 Z1227 120),(R u100 Z2050 100),(R u57 Z3112 57)⟩,⟨Z691,Z1431,(R Z2377 u106 106),Z3323⟩,⟨Z903,Z1546,Z2641,Z3611⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3689,(R u65 Z21 65),(R u65 Z21 65)⟩,Z945,(R u79 Z1585 79),(R u100 Z2683 100)⟩,⟨⟨Z287,Z3951,Z287,Z287⟩,Z1129,(R u37 Z1908 37),(R u121 Z2931 121)⟩,⟨(R Z533 u15 15),(R (R Z1311 u28 28) u154 154),(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R Z3184 u64 64) u190 190)⟩,⟨(R u79 Z765 79),(R u85 Z1475 85),Z2425,Z3424⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3749,(R u65 Z69 65),(R u65 Z69 65)⟩,Z982,(R (R Z1627 u28 28) u160 160),(R u120 Z2790 120)⟩,⟨⟨(R Z375 u136 136),Z4040,(R Z375 u136 136),(R Z375 u136 136)⟩,(R u85 Z1168 85),(R u37 Z1960 37),(R u57 Z2947 57)⟩,⟨Z562,(R (R (R Z1363 u28 28) u59 59) u155 155),(R u37 Z2287 37),Z3259⟩,⟨Z795,Z1512,(R u57 Z2490 57),Z3503⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3821,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1020,(R u100 Z1751 100),(R (R Z2830 u53 53) u56 56)⟩,⟨⟨(R u65 Z434 65),Z4078,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u120 Z1215 120),(R u101 Z2000 101),(R u121 Z3037 121)⟩,⟨(R (R Z644 u5 5) u15 15),Z1392,Z2345,(R u120 Z3304 120)⟩,⟨Z817,Z1532,Z2604,Z3555⟩⟩,⟨⟨⟨(R u100 Z176 100),Z3910,(R u100 Z176 100),(R u100 Z176 100)⟩,Z1076,(R u100 Z1845 100),(R u120 Z2907 120)⟩,⟨⟨Z486,Z4139,Z486,Z486⟩,(R u57 Z1239 57),(R u120 (R u100 Z2054 100) 120),(R u121 Z3132 121)⟩,⟨Z702,Z1435,Z2387,Z3328⟩,⟨Z920,Z1554,Z2645,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3694,(R u1 Z37 1),(R u1 Z37 1)⟩,Z956,(R u79 Z1589 79),Z2688⟩,⟨⟨(R Z296 u69 69),Z3959,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u21 Z1133 21),(R u37 Z1913 37),(R u121 Z2935 121)⟩,⟨(R u79 Z543 79),Z1326,(R u108 Z2256 108),Z3207⟩,⟨(R u79 Z773 79),(R u85 Z1488 85),Z2429,Z3430⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3756,(R u1 Z90 1),(R u1 Z90 1)⟩,Z989,(R (R (R Z1632 u28 28) u64 64) u160 160),(R u120 Z2794 120)⟩,⟨⟨Z402,(R (R Z4054 u42 42) u106 106),Z402,Z402⟩,Z1182,(R u37 Z1971 37),(R u57 Z2953 57)⟩,⟨Z570,Z1369,(R u101 Z2304 101),Z3263⟩,⟨(R u79 Z804 79),Z1516,Z2547,Z3519⟩⟩,⟨⟨⟨Z146,Z3854,Z146,Z146⟩,Z1038,Z1782,(R u120 Z2840 120)⟩,⟨⟨(R u65 Z450 65),(R (R Z4117 u42 42) u106 106),(R u65 Z450 65),(R u65 Z450 65)⟩,Z1219,Z2026,(R u121 Z3041 121)⟩,⟨(R u79 Z660 79),Z1423,Z2358,(R u120 Z3308 120)⟩,⟨Z883,Z1538,(R (R Z2615 u59 59) u179 179),Z3599⟩⟩,⟨⟨⟨Z181,Z3918,Z181,Z181⟩,(R u21 Z1081 21),(R u108 (R u100 Z1855 100) 108),(R u120 Z2911 120)⟩,⟨⟨Z497,Z4153,Z497,Z497⟩,(R u57 Z1251 57),Z2064,(R u121 Z3144 121)⟩,⟨Z710,Z1443,Z2399,Z3373⟩,⟨Z924,Z1562,Z2651,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3703,(R u1 Z43 1),(R u1 Z43 1)⟩,Z967,(R u79 Z1596 79),(R u120 (R u100 Z2692 100) 120)⟩,⟨⟨(R u79 Z334 79),Z4024,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u21 Z1143 21),(R u101 Z1936 101),(R u121 Z2939 121)⟩,⟨Z548,Z1337,(R u108 (R u100 Z2267 100) 108),Z3211⟩,⟨Z777,Z1500,Z2450,Z3475⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3810,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1001,Z1654,Z2799⟩,⟨⟨Z406,Z4062,Z406,Z406⟩,Z1193,(R u101 Z1985 101),(R u121 Z2976 121)⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z1375,(R u101 Z2320 101),Z3294⟩,⟨(R u79 Z808 79),Z1520,(R Z2565 u178 178),Z3525⟩⟩,⟨⟨⟨Z153,Z3895,Z153,Z153⟩,(R u21 Z1044 21),(R (R Z1789 u33 33) u36 36),Z2850⟩,⟨⟨Z462,Z4124,Z462,Z462⟩,(R u120 Z1223 120),(R u120 Z2045 120),Z3100⟩,⟨Z681,Z1427,Z2370,Z3318⟩,⟨Z898,Z1542,Z2627,Z3604⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3931,(R u100 Z185 100),(R u100 Z185 100)⟩,(R u85 Z1104 85),(R u37 Z1875 37),(R u57 Z2923 57)⟩,⟨Z512,(R u121 Z1271 121),(R u121 Z2102 121),Z3167⟩,⟨Z721,Z1447,(R u79 Z2412 79),Z3384⟩,⟨Z929,(R Z1576 u15 15),Z2675,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3666,(R u1 Z9 1),(R u1 Z9 1)⟩,Z941,(R u79 Z1582 79),(R u120 Z2680 120)⟩,⟨⟨(R Z271 u5 5),Z3945,(R Z271 u5 5),(R Z271 u5 5)⟩,(R u85 Z1111 85),Z1905,(R u57 Z2928 57)⟩,⟨Z522,Z1305,Z2188,(R (R Z3180 u64 64) u190 190)⟩,⟨(R u79 Z757 79),(R u21 Z1461 21),Z2420,Z3417⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3745,(R u65 Z63 65),(R u65 Z63 65)⟩,Z972,Z1608,Z2773⟩,⟨⟨(R Z349 u69 69),Z4034,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1159 85),Z1957,(R u121 Z2944 121)⟩,⟨(R u79 Z556 79),Z1353,(R u37 Z2281 37),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z792,Z1507,(R u108 Z2472 108),Z3498⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3817,(R u65 Z117 65),(R u65 Z117 65)⟩,(R (R Z1015 u28 28) u148 148),Z1712,Z2826⟩,⟨⟨(R u1 Z420 1),Z4071,(R u1 Z420 1),(R u1 Z420 1)⟩,(R Z1205 u56 56),(R u101 Z1997 101),(R u121 Z3027 121)⟩,⟨Z612,Z1389,Z2339,Z3300⟩,⟨(R u79 Z813 79),Z1527,Z2591,Z3550⟩⟩,⟨⟨⟨Z173,(R (R Z3907 u42 42) u106 106),Z173,Z173⟩,(R u85 Z1062 85),(R u100 Z1801 100),(R u120 Z2894 120)⟩,⟨⟨Z476,Z4133,Z476,Z476⟩,(R u120 Z1228 120),(R u120 Z2051 120),(R u57 Z3117 57)⟩,⟨(R Z692 u142 142),Z1432,Z2382,Z3325⟩,⟨(R Z904 u17 17),Z1548,Z2642,Z3612⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3690,(R u65 Z25 65),(R u65 Z25 65)⟩,Z946,Z1586,(R u120 Z2684 120)⟩,⟨⟨Z288,Z3952,Z288,Z288⟩,(R u21 Z1130 21),(R u37 Z1909 37),(R u121 Z2932 121)⟩,⟨(R Z538 u15 15),(R (R Z1312 u28 28) u154 154),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3188⟩,⟨(R u79 Z768 79),(R u85 Z1478 85),(R u79 Z2426 79),Z3425⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3750,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z983 u81 81),(R (R (R Z1628 u28 28) u64 64) u160 160),(R u120 Z2791 120)⟩,⟨⟨(R Z376 u136 136),Z4041,(R Z376 u136 136),(R Z376 u136 136)⟩,(R u85 Z1170 85),(R u37 Z1961 37),(R u57 Z2948 57)⟩,⟨Z565,(R (R (R Z1364 u28 28) u59 59) u155 155),(R u37 Z2290 37),Z3260⟩,⟨Z796,Z1513,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3505⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3823,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1026,(R u100 Z1754 100),(R u120 Z2837 120)⟩,⟨⟨(R u65 Z440 65),(R (R Z4114 u42 42) u106 106),(R u65 Z440 65),(R u65 Z440 65)⟩,Z1216,Z2009,(R u121 Z3038 121)⟩,⟨(R u79 Z645 79),Z1393,Z2349,(R u120 Z3305 120)⟩,⟨Z818,Z1533,Z2606,Z3557⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3915,(R u100 Z177 100),(R u100 Z177 100)⟩,(R u21 Z1077 21),(R u108 (R u100 Z1846 100) 108),(R u120 Z2908 120)⟩,⟨⟨Z488,Z4140,Z488,Z488⟩,(R u57 Z1242 57),(R u100 Z2055 100),(R u121 Z3137 121)⟩,⟨Z705,Z1437,Z2388,Z3351⟩,⟨Z921,Z1557,Z2646,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3696,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z957 u17 17),(R u79 Z1591 79),(R u100 Z2689 100)⟩,⟨⟨(R (R Z322 u5 5) u15 15),Z3960,(R (R Z322 u5 5) u15 15),(R (R Z322 u5 5) u15 15)⟩,(R u21 Z1140 21),(R u37 Z1914 37),(R u121 Z2936 121)⟩,⟨(R u79 Z544 79),Z1328,(R u108 (R u100 Z2257 100) 108),Z3208⟩,⟨(R u79 Z774 79),(R u85 Z1490 85),Z2435,Z3445⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3767,(R u1 Z91 1),(R u1 Z91 1)⟩,Z990,Z1640,(R u120 Z2795 120)⟩,⟨⟨Z403,Z4055,Z403,Z403⟩,Z1187,(R u37 Z1972 37),(R u57 Z2955 57)⟩,⟨Z576,Z1372,(R u101 Z2310 101),Z3291⟩,⟨(R u79 Z805 79),Z1517,Z2548,Z3521⟩⟩,⟨⟨⟨Z147,Z3866,Z147,Z147⟩,Z1039,Z1785,(R u120 Z2841 120)⟩,⟨⟨Z455,(R (R Z4121 u42 42) u106 106),Z455,Z455⟩,Z1220,(R (R Z2034 u36 36) u56 56),Z3052⟩,⟨Z671,Z1424,Z2359,(R u120 Z3310 120)⟩,⟨Z894,Z1539,(R (R Z2616 u59 59) u179 179),Z3601⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3922,(R u100 Z182 100),(R u100 Z182 100)⟩,(R u21 Z1083 21),(R u108 (R u100 Z1862 100) 108),(R u57 Z2915 57)⟩,⟨⟨Z499,Z4167,Z499,Z499⟩,(R Z1256 u17 17),(R u57 Z2076 57),(R u121 Z3150 121)⟩,⟨Z718,Z1444,(R Z2406 u15 15),Z3376⟩,⟨Z925,Z1566,Z2656,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3704,(R u1 Z44 1),(R u1 Z44 1)⟩,Z968,Z1597,Z2753⟩,⟨⟨(R u79 Z335 79),Z4025,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u21 Z1144 21),(R u101 Z1937 101),(R u121 Z2940 121)⟩,⟨(R u79 Z550 79),Z1338,(R u108 (R u100 Z2269 100) 108),Z3227⟩,⟨Z788,Z1501,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3488⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3811,(R u1 Z102 1),(R u1 Z102 1)⟩,(R (R Z1010 u28 28) u148 148),Z1655,(R Z2804 u117 117)⟩,⟨⟨(R u1 Z408 1),Z4063,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1194,(R u101 Z1986 101),(R u121 Z2977 121)⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1377,Z2325,(R u120 Z3295 120)⟩,⟨(R u79 Z809 79),Z1521,(R Z2567 u178 178),Z3545⟩⟩,⟨⟨⟨Z155,Z3896,Z155,Z155⟩,(R u21 Z1046 21),(R u100 Z1796 100),(R Z2858 u117 117)⟩,⟨⟨Z465,Z4125,Z465,Z465⟩,(R u120 Z1224 120),Z2046,Z3105⟩,⟨Z688,Z1428,Z2371,Z3319⟩,⟨Z899,Z1543,Z2630,Z3606⟩⟩,⟨⟨⟨(R u100 Z186 100),Z3932,(R u100 Z186 100),(R u100 Z186 100)⟩,(R u85 Z1106 85),(R u37 Z1879 37),(R u57 Z2924 57)⟩,⟨Z515,(R u121 Z1274 121),(R u121 Z2106 121),Z3168⟩,⟨Z723,(R u21 Z1449 21),Z2414,Z3390⟩,⟨(R Z930 u81 81),(R Z1577 u15 15),(R u100 Z2676 100),Z3651⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3668,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,Z943,Z1583,(R u100 Z2681 100)⟩,⟨⟨(R Z272 u5 5),Z3946,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u85 Z1112 85),(R u37 Z1906 37),(R (R (R u57 Z2929 57) u59 59) u185 185)⟩,⟨Z528,(R (R Z1309 u28 28) u154 154),(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R Z3181 u64 64) u190 190)⟩,⟨(R u79 Z761 79),(R u21 Z1462 21),(R u79 Z2421 79),Z3418⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3746,(R u65 Z64 65),(R u65 Z64 65)⟩,Z979,Z1609,(R (R Z2776 u53 53) u56 56)⟩,⟨⟨Z369,Z4035,Z369,Z369⟩,(R u85 Z1166 85),Z1958,(R u121 Z2945 121)⟩,⟨(R u79 Z557 79),Z1355,(R u37 Z2284 37),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z793,Z1510,Z2485,Z3500⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3818,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1016,(R (R (R Z1734 u33 33) u36 36) u42 42),(R (R Z2827 u53 53) u56 56)⟩,⟨⟨(R u1 Z421 1),Z4072,(R u1 Z421 1),(R u1 Z421 1)⟩,(R Z1206 u56 56),(R u101 Z1998 101),(R u121 Z3029 121)⟩,⟨(R (R Z640 u5 5) u15 15),Z1390,Z2343,(R u120 Z3301 120)⟩,⟨Z814,Z1529,Z2593,Z3551⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3908,(R u100 Z174 100),(R u100 Z174 100)⟩,(R u85 Z1066 85),Z1808,(R u120 Z2895 120)⟩,⟨⟨(R Z481 u42 42),Z4134,(R Z481 u42 42),(R Z481 u42 42)⟩,Z1229,Z2052,(R u57 Z3118 57)⟩,⟨(R Z693 u142 142),Z1433,Z2383,Z3326⟩,⟨(R Z906 u17 17),Z1550,Z2643,Z3613⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3691,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,Z953,(R u79 Z1587 79),(R u120 (R u100 Z2685 100) 120)⟩,⟨⟨Z291,Z3953,Z291,Z291⟩,(R u21 Z1131 21),(R u37 Z1910 37),(R u121 Z2933 121)⟩,⟨(R u79 Z539 79),(R (R Z1314 u28 28) u154 154),Z2222,Z3205⟩,⟨(R u79 Z771 79),(R u85 Z1481 85),(R u79 Z2427 79),Z3427⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3752,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z985 u81 81),(R (R (R Z1629 u28 28) u64 64) u160 160),(R u120 Z2792 120)⟩,⟨⟨Z400,Z4049,Z400,Z400⟩,(R u85 Z1171 85),(R u37 Z1969 37),(R u57 Z2950 57)⟩,⟨Z566,(R (R (R Z1365 u28 28) u59 59) u155 155),(R u37 Z2291 37),Z3261⟩,⟨Z797,Z1514,(R u121 Z2516 121),Z3506⟩⟩,⟨⟨⟨Z139,Z3824,Z139,Z139⟩,Z1029,(R (R Z1763 u97 97) u106 106),(R u120 Z2838 120)⟩,⟨⟨(R u65 Z441 65),(R (R Z4115 u42 42) u106 106),(R u65 Z441 65),(R u65 Z441 65)⟩,(R u120 Z1217 120),Z2011,(R u121 Z3039 121)⟩,⟨(R u79 Z647 79),Z1421,(R Z2351 u42 42),Z3306⟩,⟨Z819,Z1536,Z2610,Z3559⟩⟩,⟨⟨⟨Z178,Z3916,Z178,Z178⟩,(R u21 Z1078 21),(R u108 (R u100 Z1849 100) 108),(R u120 Z2909 120)⟩,⟨⟨Z491,Z4141,Z491,Z491⟩,(R u57 Z1245 57),(R u120 (R u100 Z2056 100) 120),(R u121 Z3138 121)⟩,⟨Z706,Z1438,Z2390,Z3357⟩,⟨Z922,Z1558,Z2647,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3697,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z959 u17 17),Z1592,(R u120 (R u100 Z2690 100) 120)⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z4018,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,(R u21 Z1141 21),(R u101 Z1933 101),(R u121 Z2937 121)⟩,⟨(R u79 Z545 79),Z1335,(R u108 (R u100 Z2258 100) 108),Z3209⟩,⟨(R u79 Z775 79),(R u85 Z1493 85),Z2437,Z3446⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3769,(R u1 Z92 1),(R u1 Z92 1)⟩,Z992,Z1643,Z2796⟩,⟨⟨Z404,Z4056,Z404,Z404⟩,Z1188,(R u37 Z1974 37),(R u121 Z2973 121)⟩,⟨(R (R Z586 u28 28) u140 140),Z1373,(R u101 Z2311 101),(R u120 Z3292 120)⟩,⟨(R u79 Z806 79),Z1518,(R Z2562 u178 178),Z3522⟩⟩,⟨⟨⟨Z149,Z3868,Z149,Z149⟩,Z1040,(R (R Z1787 u33 33) u36 36),(R u120 Z2842 120)⟩,⟨⟨Z459,(R (R Z4122 u42 42) u106 106),Z459,Z459⟩,(R u120 Z1221 120),(R u120 (R u100 Z2043 100) 120),(R u108 Z3090 108)⟩,⟨Z672,Z1425,Z2365,Z3313⟩,⟨Z896,Z1540,(R (R Z2618 u59 59) u179 179),Z3602⟩⟩,⟨⟨⟨(R u100 Z183 100),(R (R Z3929 u42 42) u106 106),(R u100 Z183 100),(R u100 Z183 100)⟩,(R u21 Z1085 21),(R u100 Z1867 100),(R u57 Z2917 57)⟩,⟨Z502,(R u121 Z1265 121),(R u57 Z2080 57),Z3158⟩,⟨Z719,Z1445,(R Z2408 u15 15),Z3380⟩,⟨Z926,Z1571,Z2662,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3706,(R u1 Z45 1),(R u1 Z45 1)⟩,Z969,(R u79 Z1598 79),Z2770⟩,⟨⟨(R u79 Z343 79),Z4026,(R u79 Z343 79),(R u79 Z343 79)⟩,(R Z1154 u151 151),(R u101 Z1938 101),(R u121 Z2941 121)⟩,⟨(R u79 Z551 79),Z1339,(R u108 (R Z2272 u106 106) 108),Z3231⟩,⟨Z789,Z1503,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3489⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3813,(R u1 Z103 1),(R u1 Z103 1)⟩,(R (R Z1011 u28 28) u148 148),Z1656,Z2806⟩,⟨⟨(R u1 Z414 1),Z4064,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1196,(R u101 Z1987 101),(R u121 Z2979 121)⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z1381,Z2329,Z3297⟩,⟨(R u79 Z810 79),Z1524,Z2588,Z3546⟩⟩,⟨⟨⟨Z158,Z3901,Z158,Z158⟩,(R u21 Z1050 21),(R u100 Z1797 100),(R u120 Z2887 120)⟩,⟨⟨Z470,Z4126,Z470,Z470⟩,Z1225,(R u120 Z2047 120),(R u57 Z3106 57)⟩,⟨Z689,Z1429,Z2375,Z3321⟩,⟨Z901,Z1544,Z2636,Z3608⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3933,(R u100 Z187 100),(R u100 Z187 100)⟩,(R u85 Z1107 85),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u57 Z2925 57)⟩,⟨Z516,(R u121 Z1277 121),(R u121 Z2109 121),Z3175⟩,⟨(R u79 Z751 79),(R u21 Z1452 21),Z2416,Z3412⟩,⟨(R Z932 u81 81),(R Z1578 u15 15),Z2677,Z3661⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
