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
private def s2727046 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 139650862661696) (lf 155653) (lf 155653)) (lf 12685025453) (lf 1053962173398220994) (lf 17114783975)) (node (lf 13892968591) (lf 33538661720085) (lf 1794139) (lf 3277077)) (node (lf 6241624093) (lf 35738221977645) (lf 61029808365639) (lf 3318163)) (node (lf 56628540153895) (lf 106115691421873) (lf 16040911023) (lf 11274616867))) (node (node (node (lf 4630683653) (lf 17047249022) (lf 4630683653) (lf 4630683653)) (lf 4228243471) (lf 5436465223) (lf 68727732019293)) (node (lf 10403111059) (lf 1499191) (lf 68725718491165) (lf 3195179)) (node (lf 122058542629014) (lf 139100906021021) (lf 66527500755045) (lf 9663963152)) (node (lf 127005875298439) (lf 680003) (lf 17248919729) (lf 100066832859176))) (node (node (node (lf 4765048839) (lf 126459138850916) (lf 4765048839) (lf 4765048839)) (lf 11215841098488869093392) (lf 16040845519) (lf 69827243532351)) (node (lf 10537312389) (lf 9076653869361651925142) (lf 69825498701903) (lf 3211583)) (node (lf 303139) (lf 35738356244535) (lf 909419) (lf 286744)) (node (lf 128104984289447) (lf 1630279) (lf 811091) (lf 13087703092))) (node (node (node (lf 11342520455) (lf 16912449656) (lf 11342520455) (lf 11342520455)) (lf 11879653521) (lf 5839151123) (lf 17249050817)) (node (lf 13745439023113) (lf 8254890043) (lf 4280131071041755430980) (lf 3195211)) (node (lf 125905692598437) (lf 140200686117039) (lf 15906676909) (lf 10469269532)) (node (lf 876603) (lf 1908945) (lf 1859795) (lf 126456051843126)))) (node (node (node (node (lf 548871) (lf 1597536) (lf 548871) (lf 548871)) (lf 11611185293) (lf 7315529805) (lf 8523849851)) (node (lf 936828446616682632) (lf 522446697188851732) (lf 6376087635) (lf 3178785)) (node (lf 103914386137229) (lf 68723839311901) (lf 495453140528414758) (lf 3309933)) (node (lf 88858040197222780681601030) (lf 141300197728441) (lf 140203773452495) (lf 548899))) (node (node (node (lf 10000375941) (lf 876630) (lf 10000375941) (lf 10000375941)) (lf 12819243183) (lf 7449731143) (lf 563017031416119356)) (node (lf 1220629) (lf 34088551858198) (lf 14832853149) (lf 3326251)) (node (lf 1946361873) (lf 106115557073053) (lf 15638257893) (lf 105562780467216)) (node (lf 1035927981531652230) (lf 1728707) (lf 1153052362330144944) (lf 11274993704))) (node (node (node (lf 13355835527) (lf 138553766936676) (lf 13355835527) (lf 13355835527)) (lf 11879702697) (lf 1712209) (lf 69827176415294)) (node (lf 30238247673875) (lf 106115288719541) (lf 17114587355) (lf 3326271)) (node (lf 1351717) (lf 69823350956079) (lf 1958123) (lf 12885426200)) (node (lf 128105521160357) (lf 12027736546106338197510) (lf 2023669) (lf 126455917625396))) (node (node (lf 11342585993) (lf 3959857203) (lf 1810643) (lf 3195139)) (node (lf 1269787) (lf 12685107379) (lf 130307497681061) (lf 3342667)) (node (lf 99517413499013) (lf 17114325179) (lf 139104127590573) (lf 105563585773596)) (node (lf 1925293) (lf 745549) (lf 8389599349) (lf 138550679928886)))) (node (node (node (node (lf 1597575) (lf 15436636262) (lf 1597575) (lf 1597575)) (lf 15906218125) (lf 14832771277) (lf 8523833403)) (node (lf 936845489248239752) (lf 101716973625493) (lf 14832853147) (lf 3309861)) (node (lf 990895282651873428) (lf 68723570745373) (lf 131407143297191) (lf 3244399)) (node (lf 96218610196615) (lf 9445602264933595545776) (lf 9372022478413690945710) (lf 15301640227))) (node (node (node (lf 7231862348606289805445) (lf 17046683734) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 16040452263) (lf 4058707078566841466894) (lf 139104127525053)) (node (lf 29138736029701) (lf 105015777091735) (lf 16980353181) (lf 3309873)) (node (lf 6509797393) (lf 139100905971885) (lf 15638257833) (lf 125353990062096)) (node (lf 216195324652584968) (lf 1679557) (lf 1153051262549885104) (lf 11275165736))) (node (node (node (lf 7305658333200028598407) (lf 15436021862) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 106114751766697) (lf 14027448465) (lf 9445881521099734106302)) (node (lf 47832447000599) (lf 105565532897460) (lf 6510338129) (lf 3227973)) (node (lf 55528894308389) (lf 11732696719620923932718) (lf 68726792429645) (lf 786456)) (node (lf 8560118005452542083208) (lf 1035941177349128326) (lf 2007219) (lf 138550545711156))) (node (node (lf 112710479126669) (lf 92484965266054652776169490) (lf 1613973) (lf 3293443)) (node (lf 10537361555) (lf 16845856923) (lf 8707908163813707907236) (lf 3227987)) (node (lf 810742502202318980) (lf 17114325167) (lf 69826438291535) (lf 10469769244)) (node (lf 1417261) (lf 1695949) (lf 8389566517) (lf 12885606464)))) (node (node (node (node (lf 1409359877) (lf 1597560) (lf 1409359877) (lf 1409359877)) (lf 7449485359) (lf 15906611405) (lf 17114816731)) (node (lf 3422740499) (lf 9002857885867424759956) (lf 68725987057755) (lf 3260711)) (node (lf 12819062927) (lf 106115557187741) (lf 9076843046387410583718) (lf 3187075)) (node (lf 127004935774343) (lf 1153027620096901296) (lf 17248919785) (lf 983075))) (node (node (node (lf 4764803079) (lf 1925216) (lf 4764803079) (lf 4764803079)) (lf 35737416622121) (lf 14027448463) (lf 9445872513899808129212)) (node (lf 99516339626131) (lf 105015642742935) (lf 53332690034775) (lf 3178813)) (node (lf 6510092313) (lf 9298023808194401697948) (lf 15638241449) (lf 9664659472)) (node (lf 468400752277356552) (lf 15369543813) (lf 958515) (lf 139649252048936))) (node (node (node (lf 22541666230281) (lf 16912449643) (lf 22541666230281) (lf 22541666230281)) (lf 12953460909) (lf 14027432081) (lf 9408965512754617893054)) (node (lf 12282159251) (lf 1531963) (lf 106993846205060452603936802) (lf 3227975)) (node (lf 88253503491431971867082756) (lf 106115691372719) (lf 13429720636300764741676) (lf 1925144)) (node (lf 368675) (lf 1630345) (lf 2023603) (lf 13087719478))) (node (node (lf 9731956871) (lf 12550856883) (lf 51682885648454) (lf 3211529)) (node (lf 1286173) (lf 68723839311931) (lf 1892455) (lf 3277149)) (node (lf 1368103) (lf 4362592305) (lf 13503516619794991923246) (lf 15771861020)) (node (lf 4094009381) (lf 1794255) (lf 16980549813) (lf 12885778496))))) (node (node (node (node (node (lf 286725) (lf 704579) (lf 286725) (lf 286725)) (lf 11879686285) (lf 1679437) (lf 17114783927)) (node (lf 3288473609) (lf 270245118056103956) (lf 6376104027) (lf 3211543)) (node (lf 86322065875085) (lf 35738221977629) (lf 56631493189671) (lf 3228003)) (node (lf 56627600613383) (lf 141300197744825) (lf 17114718415) (lf 12080021539))) (node (node (node (lf 9463472261) (lf 786518) (lf 9463472261) (lf 9463472261)) (lf 7449600047) (lf 6376005711) (lf 68727329366109)) (node (lf 12013723795) (lf 34638307680279) (lf 12839366271999406604316) (lf 3244331)) (node (lf 122058542629006) (lf 106115557138605) (lf 57731273498665) (lf 92368640737296)) (node (lf 819750800968704134) (lf 811075) (lf 15906513073) (lf 105564391079976))) (node (node (node (lf 10134560903) (lf 15301697636) (lf 10134560903) (lf 10134560903)) (lf 11215908654132681342992) (lf 14966972559) (lf 69826438225983)) (node (lf 12147990677) (lf 9076626847213796245654) (lf 69825364451415) (lf 3244351)) (node (lf 319523) (lf 69823350956091) (lf 876643) (lf 11274616856)) (node (lf 101716705222821) (lf 56630687948871) (lf 811059) (lf 12080300084))) (node (node (node (lf 92918464454789) (lf 17046683768) (lf 92918464454789) (lf 92918464454789)) (lf 12953460881) (lf 12470404365078690807826) (lf 141304291885248)) (node (lf 1677910025) (lf 4228341811) (lf 4280131071041755430948) (lf 3244363)) (node (lf 99517145063557) (lf 17114341567) (lf 16980484301) (lf 92369446043676)) (node (lf 10994736881380318609442) (lf 1712265) (lf 1859763) (lf 12214689846)))) (node (node (node (node (lf 9518817198302440767492) (lf 15301640259) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 15906218149) (lf 6241755205) (lf 8389615707)) (node (lf 7674638247921714299016) (lf 522450545680875540) (lf 4501428942933745877018) (lf 3326241)) (node (lf 121508719730829) (lf 33538661785629) (lf 468430992672604198) (lf 3342701)) (node (lf 88859811084653856798556166) (lf 141300197728433) (lf 140203773452463) (lf 1597475))) (node (node (node (lf 11074117765) (lf 1925206) (lf 11074117765) (lf 11074117765)) (lf 16040468655) (lf 5302181903) (lf 563017031415988284)) (node (lf 29138736029715) (lf 30239925518358) (lf 139103053766813) (lf 3178801)) (node (lf 4362313753) (lf 139101174472877) (lf 15638257893) (lf 13087408144)) (node (lf 1384489) (lf 1859779) (lf 1071986469257216176) (lf 11275075624))) (node (node (node (lf 11208417415) (lf 139653278580836) (lf 11208417415) (lf 11208417415)) (lf 106114751783057) (lf 53331750395921) (lf 69826371108926)) (node (lf 47830433718291) (lf 101717107974313) (lf 17114587343) (lf 3350935)) (node (lf 29140078370853) (lf 69823216705591) (lf 1925347) (lf 548888)) (node (lf 128105521160329) (lf 15503843527) (lf 2056437) (lf 12080472116))) (node (node (lf 9887797121271134789636) (lf 3557187603) (lf 1728661) (lf 3227907)) (node (lf 1270046982634954770) (lf 16845873339) (lf 130307497435301) (lf 3178833)) (node (lf 125906229502117) (lf 12819292335) (lf 139104127393965) (lf 10469531676)) (node (lf 1532079) (lf 745551) (lf 8121131109) (lf 139650191573046)))) (node (node (node (node (lf 1597587) (lf 1925187) (lf 1597587) (lf 1597587)) (lf 1433647) (lf 15906513101) (lf 17114833147)) (node (lf 1204243) (lf 103915996881045) (lf 14967070875) (lf 3162407)) (node (lf 990895282651873420) (lf 95507501207548606221221916) (lf 9076870068535266394310) (lf 3285391)) (node (lf 127005338443943) (lf 1153027620231151800) (lf 17248936173) (lf 15435874339))) (node (node (node (lf 1105927) (lf 15301640288) (lf 1105927) (lf 1105927)) (lf 16040583343) (lf 14027448519) (lf 9445872513900345131228)) (node (lf 29139004465157) (lf 101717107859607) (lf 139103053652125) (lf 3326257)) (node (lf 6510092317) (lf 139100905971869) (lf 15638257833) (lf 126453501706256)) (node (lf 468400752277372964) (lf 15369609413) (lf 1007733) (lf 15771959336))) (node (node (node (lf 1122313) (lf 138553901154406) (lf 1122313) (lf 1122313)) (lf 97318390276241) (lf 14027448465) (lf 9445881521099733975230)) (node (lf 47832446984211) (lf 101717040857256) (lf 53332622934096) (lf 3342661)) (node (lf 55528088969221) (lf 106115691405495) (lf 68726792429613) (lf 15301640216)) (node (lf 8560118009301034123400) (lf 1630405) (lf 2056439) (lf 139650057355316))) (node (node (lf 112711552966797) (lf 12282405043) (lf 1098999269451923604) (lf 3326211)) (node (lf 12550643867) (lf 9224227824150620029082) (lf 9003056068993060733092) (lf 3277139)) (node (lf 1026919682631073957) (lf 1581121) (lf 69826438291503) (lf 125354795368476)) (node (lf 3288703013) (lf 1679555) (lf 7852564533) (lf 12885688384)))) (node (node (node (node (lf 2483101701) (lf 16912449603) (lf 2483101701) (lf 2483101701)) (lf 4228243495) (lf 15906480269) (lf 17114816699)) (node (lf 3025491222364862709779) (lf 9002839869819446395028) (lf 68725718605853) (lf 3309863)) (node (lf 14966513807) (lf 139101174472891) (lf 9076870068535266164902) (lf 3219847)) (node (lf 100617059360903) (lf 1597507) (lf 15906709713) (lf 16912449571))) (node (node (node (lf 2617368583) (lf 983136) (lf 2617368583) (lf 2617368583)) (lf 35737416605737) (lf 14966972615) (lf 9335178535360133824700)) (node (lf 10537312403) (lf 135801968320663) (lf 69825498701915) (lf 3277117)) (node (lf 6510092305) (lf 9298023808194401632412) (lf 1908905) (lf 138548129792016)) (node (lf 97318121824421) (lf 15369609413) (lf 1007715) (lf 100067638165556))) (node (node (node (lf 9740061023700435124228) (lf 16913358972) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 11879686289) (lf 1712273) (lf 17249067261)) (node (lf 12282159239) (lf 4228358203) (lf 15504023779) (lf 3293511)) (node (lf 88255274378863047984037892) (lf 12953575607) (lf 13429788191944845393964) (lf 983064)) (node (lf 483373) (lf 1712325) (lf 2056419) (lf 12214517814))) (node (node (lf 11745239183) (lf 12282388627) (lf 51682885648406) (lf 3244301)) (node (lf 4093878299) (lf 33539064504349) (lf 61029942616135) (lf 3293533)) (node (lf 30239724216359) (lf 4362575921) (lf 13503584176538449985582) (lf 10469965852)) (node (lf 7315234853) (lf 1925327) (lf 2007269) (lf 15772155968))))) (node (node (node (node (node (lf 155655) (lf 1597526) (lf 155655) (lf 155655)) (lf 15906250925) (lf 5436448837) (lf 16577781943)) (node (lf 2951695233922430500872) (lf 522450545680990244) (lf 6241869907) (lf 3195163)) (node (lf 103914386186381) (lf 68723839311925) (lf 61029808136231) (lf 3178861)) (node (lf 56628540203047) (lf 141300197744817) (lf 17114718383) (lf 12214255651))) (node (node (node (lf 10000343173) (lf 15301640278) (lf 10000343173) (lf 10000343173)) (lf 4058562945784431820814) (lf 7449747535) (lf 68726792364093)) (node (lf 14161207443) (lf 34638307581975) (lf 12839492372788972978204) (lf 3260715)) (node (lf 122058542596238) (lf 106115557138589) (lf 66527500754985) (lf 98965710602256)) (node (lf 1035923583082487942) (lf 1614019) (lf 17248886993) (lf 11274838056))) (node (node (node (lf 11208302727) (lf 15772450916) (lf 11208302727) (lf 11208302727)) (lf 106114751783081) (lf 16040714383) (lf 69827176546398)) (node (lf 12147925125) (lf 9076653869361651826838) (lf 69825364418639) (lf 3277119)) (node (lf 417827) (lf 35738356211759) (lf 1007723) (lf 12080021528)) (node (lf 97318121808009) (lf 56630687883271) (lf 679987) (lf 12080382004))) (node (node (node (lf 9731907717) (lf 139654889193596) (lf 9731907717) (lf 9731907717)) (lf 1466419) (lf 1794259) (lf 3162371)) (node (lf 1677893641) (lf 4501284810151336230938) (lf 4280113054993776934948) (lf 3260747)) (node (lf 125906229469349) (lf 12819325111) (lf 16980484269) (lf 98966515908636)) (node (lf 1433773) (lf 1044949476048404616) (lf 1728691) (lf 15772074038)))) (node (node (node (node (lf 1106053) (lf 15302418532) (lf 1106053) (lf 1106053)) (lf 12684992653) (lf 7315497029) (lf 8389615675)) (node (lf 936845489248256140) (lf 99517816152213) (lf 14967087323) (lf 3178789)) (node (lf 846763051944411276) (lf 68723570810925) (lf 495453140528185382) (lf 3162479)) (node (lf 88859811120685952352403462) (lf 141300197695665) (lf 131407143362735) (lf 704547))) (node (node (node (lf 11074183301) (lf 983126) (lf 11074183301) (lf 11074183301)) (lf 12819226791) (lf 7449862223) (lf 563017030879117372)) (node (lf 29139004465171) (lf 34088551759894) (lf 16980353229) (lf 3211569)) (node (lf 6509797401) (lf 139101174472861) (lf 128108608659625) (lf 9664380944)) (node (lf 26940786663461) (lf 1613893) (lf 1153052362329948336) (lf 125355600674856))) (node (node (node (lf 13355901063) (lf 15435915366) (lf 13355901063) (lf 13355901063)) (lf 12953460911) (lf 1513254010252525584) (lf 141304358887615)) (node (lf 30238247673863) (lf 106115288719529) (lf 139652943790286) (lf 3178821)) (node (lf 55528357437477) (lf 69823216672815) (lf 2056427) (lf 1597464)) (node (lf 8560118009301034123428) (lf 13893165191) (lf 2007267) (lf 15772057652))) (node (node (lf 86321394720901) (lf 3959873587) (lf 1810629) (lf 3252619)) (node (lf 1270064574820999186) (lf 16845889723) (lf 9003074085041039229124) (lf 3211601)) (node (lf 125905692565637) (lf 140200551833775) (lf 9298226494919463764140) (lf 13087506460)) (node (lf 1925295) (lf 745539) (lf 8121131061) (lf 12885450816)))) (node (node (node (node (lf 106662426886276) (lf 1597547) (lf 106662426886276) (lf 106662426886276)) (lf 3288719399) (lf 14832738501) (lf 16980599003)) (node (lf 1543675923) (lf 6936804533563976614036) (lf 9224371956933029675162) (lf 3211559)) (node (lf 990895282651824268) (lf 95509714830349899919622172) (lf 9076870068535266394278) (lf 3342703)) (node (lf 100616656707719) (lf 1153027620231151792) (lf 16040960209) (lf 876579))) (node (node (node (lf 1543577607) (lf 15435874400) (lf 1543577607) (lf 1543577607)) (lf 8781505959783715618958) (lf 14966989007) (lf 9445872513900345131196)) (node (lf 10182728842672787832836) (lf 135802102669463) (lf 1135028616763637916) (lf 3227955)) (node (lf 4362280977) (lf 139100905906333) (lf 1908965) (lf 9664552976)) (node (lf 468396903785332744) (lf 1876165) (lf 958563) (lf 11275272232))) (node (node (node (lf 22541666164743) (lf 139653412798566) (lf 22541666164743) (lf 22541666164743)) (lf 11879686313) (lf 1712333) (lf 9445881521099197104318)) (node (lf 47832446984199) (lf 105565532897448) (lf 1859683) (lf 3162439)) (node (lf 55528894341157) (lf 12953575611) (lf 59930162339885) (lf 15435874328)) (node (lf 8560118009301034107016) (lf 1712327) (lf 2023651) (lf 105565330604086))) (node (node (lf 918828891648401540) (lf 12550840499) (lf 52232641470535) (lf 3350935)) (node (lf 14698127515) (lf 1548349) (lf 9003074083391570215076) (lf 3342675)) (node (lf 1026915284316102788) (lf 35738356260913) (lf 61029808201775) (lf 126454307012636)) (node (lf 4094042157) (lf 1925325) (lf 16980549861) (lf 125357211287616)))) (node (node (node (node (lf 4630585349) (lf 16913031292) (lf 4630585349) (lf 4630585349)) (lf 3154436111) (lf 8707854109071898083468) (lf 16846119099)) (node (lf 10134659219) (lf 9002857884217955877012) (lf 68725987057741) (lf 3326247)) (node (lf 104463940632718) (lf 103916399665309) (lf 9076870067985174806694) (lf 9663873040)) (node (lf 127005875364007) (lf 565315) (lf 15906709681) (lf 17046683683))) (node (node (node (lf 2617434119) (lf 16912449632) (lf 2617434119) (lf 2617434119)) (lf 35737416572945) (lf 16040714439) (lf 9445872510601273245884)) (node (lf 12147925139) (lf 7010591510958326464662) (lf 53332690001999) (lf 3309885)) (node (lf 1297071878934036496) (lf 9298023808193998979228) (lf 1925227) (lf 139647641436176)) (node (lf 101716168335525) (lf 13758931077) (lf 1007699) (lf 105565196386356))) (node (node (node (lf 92918464454791) (lf 17046683755) (lf 92918464454791) (lf 92918464454791)) (lf 106114751733905) (lf 1728595) (lf 141304359002305)) (node (lf 100065692762246) (lf 4094124083) (lf 1876069) (lf 3342663)) (node (lf 99517413531813) (lf 140200686117047) (lf 16980484325) (lf 16912449560)) (node (lf 385059) (lf 1908933) (lf 2056403) (lf 12214599734))) (node (node (lf 13892722831) (lf 12550824083) (lf 47834259308566) (lf 3260685)) (node (lf 4093878293) (lf 68723570860085) (lf 61029942616103) (lf 3342685)) (node (lf 56628003282983) (lf 35738289143856) (lf 17114718439) (lf 138548935098396)) (node (lf 7315365933) (lf 1794243) (lf 16443547829) (lf 12885884992))))) (node (node (node (node (node (lf 286727) (lf 786499) (lf 286727) (lf 286727)) (lf 12684992677) (lf 6241787981) (lf 2056315)) (node (lf 792713258540826760) (lf 522450545680990228) (lf 8255152219) (lf 3244315)) (node (lf 121506572230797) (lf 68723839311917) (lf 495453140528414790) (lf 3195245)) (node (lf 56628540137479) (lf 106115557171377) (lf 16040714415) (lf 12885426211))) (node (node (node (lf 11074084997) (lf 15435874390) (lf 11074084997) (lf 11074084997)) (lf 11879702695) (lf 6375989319) (lf 563017031416119388)) (node (lf 7748434236364146507923) (lf 34088551858214) (lf 16980353243) (lf 3309867)) (node (lf 999903581216882830) (lf 139101174472885) (lf 66527500738601) (lf 100065222246416)) (node (lf 1035927981128999046) (lf 1630403) (lf 1153052362330144976) (lf 13087604776))) (node (node (node (lf 13355786375) (lf 15301804132) (lf 13355786375) (lf 13355786375)) (lf 97318524493969) (lf 8781650092566125265038) (lf 69827176546366)) (node (lf 1237015) (lf 9076653868811560468630) (lf 12913153249393756520526) (lf 3309887)) (node (lf 811043) (lf 69823350956087) (lf 1941739) (lf 12214255640)) (node (lf 101716168319113) (lf 12027664488512300269574) (lf 549502932790951986) (lf 125356405981236))) (node (node (lf 11342520453) (lf 3691421747) (lf 1728659) (lf 3187075)) (node (lf 13745371906056) (lf 12819341499) (lf 4280131071041755185188) (lf 3293515)) (node (lf 125905424130181) (lf 140200551866551) (lf 15906480301) (lf 100066027552796)) (node (lf 1532077) (lf 647245) (lf 9224480056518695862450) (lf 12214796342)))) (node (node (node (node (lf 1597573) (lf 15435874371) (lf 1597573) (lf 1597573)) (lf 15906349229) (lf 7315628109) (lf 8523833435)) (node (lf 936845489248256136) (lf 103916265447589) (lf 16846135515) (lf 3227941)) (node (lf 990878240020267148) (lf 68723570810909) (lf 495452590436827174) (lf 3211631)) (node (lf 100617059377319) (lf 869299194305118384) (lf 140203773255855) (lf 786467))) (node (node (node (lf 13221798021) (lf 16912449622) (lf 13221798021) (lf 13221798021)) (lf 11745419407) (lf 7449731087) (lf 563013732344234044)) (node (lf 29139004497941) (lf 101717107957927) (lf 14832738461) (lf 3260721)) (node (lf 4362313745) (lf 103915996946589) (lf 1908967) (lf 9664462864)) (node (lf 22542605918217) (lf 1459208065340948484) (lf 1153052362061512880) (lf 126455112319016))) (node (node (node (lf 13356032135) (lf 15772467302) (lf 13356032135) (lf 13356032135)) (lf 11879702673) (lf 1712335) (lf 9445881521099734106334)) (node (lf 47830433718279) (lf 106115288703145) (lf 6510338141) (lf 3195205)) (node (lf 29139809902597) (lf 11732417495893935570990) (lf 1941613) (lf 704536)) (node (lf 8560081976655523119240) (lf 15503777927) (lf 2007251) (lf 12080578612))) (node (node (lf 95118293082253) (lf 3691405331) (lf 1810581) (lf 3260675)) (node (lf 1270064576834273307) (lf 12550824091) (lf 9003074085041039229092) (lf 3244369)) (node (lf 125906229436549) (lf 17114325175) (lf 1957999) (lf 10469687324)) (node (lf 128655344124076) (lf 12175328519692063703106) (lf 8389566565) (lf 13087801408)))) (node (node (node (node (lf 1089541) (lf 983107) (lf 1089541) (lf 1089541)) (lf 4228259887) (lf 15906480325) (lf 16980598971)) (node (lf 5570207763) (lf 9002857885867424759972) (lf 1810525) (lf 3227943)) (node (lf 10403111055) (lf 106115557187765) (lf 8781695141208057757862) (lf 3252619)) (node (lf 127005875314855) (lf 1153027620231119024) (lf 16040960177) (lf 1925155))) (node (node (node (lf 2617319431) (lf 876640) (lf 2617319431) (lf 2617319431)) (lf 1450033) (lf 16040730831) (lf 9445872513900345000124)) (node (lf 10182836931262867980292) (lf 100617327796375) (lf 1826911) (lf 3309875)) (node (lf 6509764625) (lf 7084401006900703232156) (lf 15638241449) (lf 15771762704)) (node (lf 468400752277372936) (lf 1613957) (lf 958547) (lf 138549740404776))) (node (node (node (lf 22541666164741) (lf 1925240) (lf 22541666164741) (lf 22541666164741)) (lf 106114751766673) (lf 14027432081) (lf 9445881518900173848766)) (node (lf 10256632912558071889926) (lf 105565532881064) (lf 6913040483) (lf 3211591)) (node (lf 55528894275589) (lf 140200686117051) (lf 68726792233005) (lf 876568)) (node (lf 385069) (lf 14027382921) (lf 2023635) (lf 12214362166))) (node (node (lf 918828892453707908) (lf 12148170899) (lf 52232641372183) (lf 3178761)) (node (lf 14698373275) (lf 35738222026805) (lf 9003074085041038983332) (lf 3178845)) (node (lf 1026919682631049348) (lf 4362592317) (lf 69826438094895) (lf 10469859356)) (node (lf 7315267629) (lf 1695939) (lf 2072821) (lf 126456722931776)))) (node (node (node (node (lf 2483200005) (lf 17046683715) (lf 2483200005) (lf 2483200005)) (lf 7449468967) (lf 1695823) (lf 2072701)) (node (lf 10403094675) (lf 9002857885867424645268) (lf 68725987057693) (lf 3162411)) (node (lf 122056126677134) (lf 139100906021045) (lf 1908841) (lf 85771570872336)) (node (lf 127005338427527) (lf 581699) (lf 17248919761) (lf 98967321215016))) (node (node (node (lf 4764917767) (lf 17046683744) (lf 4764917767) (lf 4764917767)) (lf 11215908654132681343016) (lf 13893165199) (lf 2089087)) (node (lf 99516339626117) (lf 9076653869361651925158) (lf 69825498701911) (lf 3162431)) (node (lf 1297089473536032784) (lf 1564735) (lf 893035) (lf 10469212184)) (node (lf 92919941079177) (lf 15369543813) (lf 1007667) (lf 12080144436))) (node (node (node (lf 9731907719) (lf 17047576702) (lf 9731907719) (lf 9731907719)) (lf 12953460905) (lf 6107619411) (lf 17249067201)) (node (lf 1677910037) (lf 4094124059) (lf 59930162520101) (lf 3162443)) (node (lf 95119098552453) (lf 12953575599) (lf 15906676941) (lf 17046683672)) (node (lf 483363) (lf 1613961) (lf 2056371) (lf 125356540198966))) (node (node (lf 13892706439) (lf 1482805) (lf 51682885550102) (lf 3178773)) (node (lf 6241361941) (lf 68723570860061) (lf 57731273252903) (lf 3211615)) (node (lf 30239321546759) (lf 106115691421881) (lf 16040911055) (lf 139648446742556)) (node (lf 11879686309) (lf 1925339) (lf 2007221) (lf 138551351017536))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x219e1e184bd08f1 0xaf615e85d90589 0xa5614a85d1053d 0xb1605f8169065e) (w 0x1922434c2730581 0x824086486b8c12 0xd840f7486d840e 0x16f4324435786ae)) (q (w 0x18f42e5863890df 0x142c2e182aa8c73 0x13c42e684f68c7b 0xd340bd82a689e3) (w 0x1a34351815b03c6 0x199433586670cda 0x178c28a44f78016 0x16fc154468d8bb2))) (q (q (w 0x21ce2e2847a90e3 0x18ca43ac2670551 0x18aa43bc5f70c26 0x2e408648798c12) (w 0xad414c487b81e2 0x2bc143487d8b92 0x17142db830310ff 0x1a6638986988b6f)) (q (w 0x22063e8855d0f8d 0x220e1aa835f03dd 0x18da442c4d70a0d 0x8d2443c6130cba) (w 0x157443b48898b0a 0x222e3ff88010fea 0x18da446c71b0dc1 0x17e4443488f8c26)))) (q (q (q (w 0xdbc15e4891864e 0xb0244ac1971127 0x13b244bc60306de 0x1d2244cc3b50aba) (w 0x226e3a38743059a 0x11e444ec5bd0c89 0x22863098634913f 0x20ca451c3470c91)) (q (w 0x1c6c34248a58a42 0x35e34180d68d0b 0xa9a341c25103dd 0xe6210ec221043a) (w 0x99c144422184be 0xa2c2dc8282914f 0xa2e2ae86388507 0x22a62e885df0c69))) (q (q (w 0xfbc35387010dcd 0x16140f748ab83c6 0xa62457c549115b 0x227a458c0bd04ee) (w 0xe42217c42b085e 0x57414a489f84be 0x22d62fb86369167 0x1aa60f186750d51)) (q (w 0xaf245bc6030581 0x139245cc35b032a 0x17e431b48bb8b86 0x185c0f748bd8666) (w 0x229e2f688a6917f 0x52460c1ff03dd 0x158c31c48199032 0x63c15e48c38966))))) (q (q (q (q (w 0x231e1b381ee918b 0xed414e85e508e5 0x752464c5ff02ca 0x153c31c48cb84be) (w 0x233e3078648919b 0x1642353c6a703c5 0x97c1cb48d1887a 0x2356437847a91a7)) (q (w 0x235e29d825f03a5 0x236624f830f0c55 0x133246dc347054d 0xed427948dd8926) (w 0x23862e2828691bf 0x238e1f7888d0e1d 0x184c32748e58af2 0x1a8c38b866a91cf))) (q (q (w 0xcc40f748e98016 0x153c31448eb863e 0x23be2ef865891db 0x138a478c2670509) (w 0x12fc23c48f38b76 0x23de13382a691eb 0xc86190833503dd 0x29a339c6750ce5)) (q (w 0x9e42f3467584ee 0x23ee0a881b291f3 0xe5247ec27903dd 0x159c20048ff85ea) (w 0xe9c2d785a90866 0x16bc10285a68867 0x240630d81ee8acf 0x240e25f80d108fd)))) (q (q (q (w 0xe641cb83291105 0x19b4335800a920b 0x16bc209856c8cd7 0xbd4315466d8b52) (w 0x24263548714920f 0xb02485c40d0c4d 0xa5a47ec19d11fa 0xbb42f3490d84e6)) (q (w 0x6740f788fd04f2 0x244613987cc921f 0x191a489c19303dd 0x23a40f14915867e) (w 0x245e2a7862691d3 0xa9a351c6a303c5 0xcfc32c49198b86 0x24762dd84e09237))) (q (q (w 0x7ba371c6e307dd 0xc740f7491f862e 0x1fec3b4832f865e 0x248e07a84949243) (w 0xa62492c6190992 0x15a42774927840e 0x4e409687689253 0x24b62df86489257)) (q (w 0x199633386650015 0x11fa333c35b071d 0x1534480492f818e 0x24c626486589203) (w 0xbca499c0590e59 0x184c328493584f2 0x15e41a18908926f 0x242632286490446)))))) (q (q (q (q (q (w 0x13ca49cc2670555 0x171423e493b877e 0x24fe1b78658927b 0x2324a0c0f10221) (w 0x16fc315494380de 0x2324a3c287128b 0x12fc3dc494984b6 0x9ec2f3494b8f52)) (q (w 0x3c4053494d88ce 0x119c13d894f8176 0x254e1b4865892a3 0x25563ea81970f45) (w 0x47a4abc0f50221 0xbbc2f34959813e 0x223437f42ef85e2 0xd9c32c42f187de))) (q (q (w 0x7ae0f5861b0346 0x11e21b3c61b12a5 0xc8c48f46ff8b7a 0xcf248fc299111b) (w 0x138a19cc33903ce 0x254e144833d8b86 0x104e2d784130b51 0x256e23e85c10a0d)) (q (w 0xe4c1cc825706ad 0x177c0ff829692bb 0x21f24afc2050c6a 0x1724139890d005a) (w 0x258603d808e90fb 0x258e18c832903dd 0xa5a367c71b0d9d 0x79e0f3827502ea)))) (q (q (q (w 0x25962b885731155 0x14524b3c5c10a15 0x9341cb496989b6 0xe641ac896292d7) (w 0x964441496d872e 0x14724b7c3930732 0x220a4b8c56f0782 0x25ce1c9839904ae)) (q (w 0x7ba4bac07b0469 0xe641a9835904b2 0x67415f49778726 0x25ee2f4887892f3) (w 0xbca4b3c96708f9 0xd7415f497d81e6 0xeb4272497f8c06 0x9401382949303))) (q (q (w 0x26162b785129307 0x18d24c3c0f30221 0x8a446049898aba 0x11e02385189183) (w 0xa6414f82751181 0x178c14d429f8732 0x19cc00548c18b9a 0x262e03c808e8ce7)) (q (w 0xa6a463c36d118d 0xafa4c6c5fd02de 0xdb4328898f8462 0xb0a1b6c6030c26) (w 0x26461398869045a 0x25e24c9c4d70a11 0x181443449958c0a 0x249e493829a932f))))) (q (q (q (q (w 0x21a24ccc4d70a15 0x1942434c35d0c06 0xecc276499b9202 0xc6c0f7499d8abe) (w 0xf044c2499f8656 0x26862ef8650930b 0x24024d1c6090c8d 0x269632b86530b0a)) (q (w 0x269e19182590731 0x26a631985db09e9 0x24040f783690ca5 0x177c2a386349357) (w 0xc9c1c98299053e 0x19542e98656853f 0xac10481748cab 0x16462a485908caf))) (q (q (w 0x15b21e8c3a707a1 0x1524468456d8a8e 0x21a6164886891a3 0x15622adc53f0ab5) (w 0x50c0c445598a7e 0x6360a1818c8313 0x9c20c5c1430315 0xe842314271828a)) (q (w 0xf1e1cf83c688c7 0x5621e4c39f0791 0x15042bd41598282 0xebe1ce83ae8af7) (w 0x13622bcc5410af1 0x5040ad44d98a86 0x22e606d88b882b7 0x24a246fc5fb11bd)))) (q (q (q (w 0xad443e49298bea 0x21f62fd893a856b 0x257a49dc5f51351 0x181447e495f8662) (w 0x10ce0f4843291fb 0x2592217c4c5085d 0x181448749658a82 0x13de0a084f6921f)) (q (w 0x2a338c6710015 0x19bc00546698cd2 0x19be34f81e28017 0x78a34fc6a103c5) (w 0x1ad413841e38d4a 0x9c635b82708d43 0xfba352c6df07dd 0x1b941f746b58dc2))) (q (q (w 0x1b7e37383ee8d6f 0x118a1f7c6e907dd 0x1bcc23146e18de2 0x118e37a84628dcb) (w 0x1afa26cc70309b1 0x1c6434946bf8e32 0x1b5638c86d48d27 0x19ba373c7190e19)) (q (w 0x1c64352466f8e32 0x1ba638d87068d4b 0x1a7a334c71b0cd1 0x1c6c35a469f8e36) (w 0x1a3e38b868e8d6b 0x1b4234bc7170d2d 0x1c5c36c46d18e2e 0x1a8638b86a08db3))))))) (q (q (q (q (q (q (w 0x1362370c7170dc1 0x1c4c33e44d98e2e 0x1abe38986ae8cfb 0x78a005c7130015) (w 0x1c4c35b41e38e26 0x1b6e38086da8d6f 0x19c2378c7010df5 0x1c0436f46718e02)) (q (w 0x1b2636586c88dbf 0x1a2a34ec6cb0d39 0x1b2c359468b8d96 0xfde1fb80148d67) (w 0x521d4c3a90029 0x1e2c00a43a5874a 0x1bce40a80148d97 0x521cdc39b0029))) (q (q (w 0xeac00a43a7874e 0xfce1f980148757 0x521fec3fd0029 0x203400a46f58f4e) (w 0x1c063f780148df7 0x52381c81d0029 0x201400a47079042 0x1c4e3ec80148e1b)) (q (w 0x5238bc8110029 0x202400a47198e9a 0x1d363e080148e37 0x52395c72b0029) (w 0x4c20040158eda 0x3e00784008027 0x22e2008c0110801 0x51c26c4401859a)))) (q (q (q (w 0x1db62fc895e89b3 0x254a3c5c8fd0579 0x54427347a782a2 0x54445d82848f83) (w 0xc0c182877c8fb3 0x9ac13488e88fdf 0xa0c143814f100b 0x249c01381749013)) (q (w 0x17cc3ec480d8536 0x4400988188fb3 0x1462408c857001e 0x20760cb88158c0a) (w 0xa1a410c20f0c6d 0x58c14d48bb84ce 0x17a42f5884891fb 0x15f40cb851492a7))) (q (q (w 0x257e301853709b6 0x11ca4d4c359072d 0xb414b49ad875a 0x79e0f38275135f) (w 0xe4c3b6822903de 0x45214fc29f0732 0x16ec31349b18cae 0x22fa4d9c5ef09c6)) (q (w 0x81631c8637040a 0x22fe0be818311d1 0xa7a4dac6130ca5 0x5d214fc3270bf2) (w 0xa5c14c802d0416 0x26de31c86370bbe 0x79e13a81e70531 0x26e612b824b03dd))))) (q (q (q (q (w 0xe3a4ddc0c90cd5 0x12ec46749bd867e 0x26fe0c08992919f 0x185c4e0c27512f9) (w 0x6ca4e1c3951372 0x19ca4e2c1430282 0xaa24e3c05700aa 0x1aa4339826d0192)) (q (w 0x54c0a6817f02f6 0xaa24e4c1b9036e 0x27224e5c0c904de 0x1faa4e3c9cb138e) (w 0x24324e4c35b06c6 0x171415449cd8592 0x274603e808c939f 0x142a005c00b0d01))) (q (q (w 0x3141cd46818302 0x4c38049d3817a 0xa9a4eac00f0022 0x5fc15549d78b7e) (w 0x3c008870693b3 0x19404849db90be 0x19744da49dd80da 0x262e02f898a93bf)) (q (w 0x2424f0c3630729 0x1b4032800f08a2 0x1e4037808693c7 0x279e16482c093cb) (w 0x1e424f4c2c90ccd 0x27ae0a0814709c6 0x21624ddc0cd1375 0x27b629f85450c52)))) (q (q (q (w 0x19bc4f7c6b90625 0xd440f186c493e3 0xcfc1ca49f385b6 0x27de2a2862693eb) (w 0x6e42738057075d 0x27ee306862a93f3 0x262c40c49fd85fe 0x86432349ff93ba)) (q (w 0x19744504a01842e 0x28162b288829407 0x15bc2d64a078a8e 0xa7413982d49413) (w 0x1c142ad4a0b852a 0xe52506c53f0d4a 0x275c5004a0f9106 0x27824ebc217042a))) (q (q (w 0x19bc3554a118cbe 0x842734a138486 0x113435286ea942b 0x285e0fb855a8dd7) (w 0x841d786730da5 0xb2414c4a19873a 0xdac4ba4a1b84e6 0x287e2c0819d143b)) (q (w 0x138a510c36f1369 0x1a843514a238a86 0x170c28542e385c6 0x90c35983ee8d43) (w 0x28040fa853f0aa2 0x25ec25d84c10c4e 0xab2512c5eb0c12 0xa9a513c217042a)))))) (q (q (q (q (q (w 0x14fc4fb4a29842e 0x50c0a081b493ef 0x101448e86269457 0x137c2e3491d8aa2) (w 0x2e00580b689bf 0x138a05bc03f0a15 0x28be2f58a2d89ae 0x28c619383250ef9)) (q (w 0x28ce2fc83271435 0x283a05bc03d016d 0x15f42d74a0f90be 0x28de26b84e0946b) (w 0x243250ac1531429 0x28e616485f9064e 0x113251dc6ad0485 0xe421f4c3eb07d2))) (q (q (w 0x19843ea4a3d86ba 0x103c2734a3f8fd2 0x19843f64a418816 0x1bc0f74a439036) (w 0xa742ef8636948b 0x285c354870a948f 0x15043224a178a7e 0x18443244a498a8a)) (q (w 0x2002526c3431497 0x2192527c65b0cc2 0x294652787ff0cbe 0x16aa523c5f9148d) (w 0x135c05b4a5388b6 0x295e22d83e494ab 0x18a2511c53f1445 0x137a52cc55303ea)))) (q (q (q (w 0x9cc4f344df8c42 0x279e01783a48c43 0x29662a988f314b1 0x6d252dc19d058d) (w 0x4437d4a5d803e 0x196252fc00f0026 0x15c0dc4a618afa 0x6bc1554a6382a6)) (q (w 0x299e32f839494cb 0x2441ac83531489 0x26c45054a45871e 0x29a619f86489363) (w 0x194a4eac7fb13a9 0x98c39e4a6b8cbe 0x29be308864694db 0x17e419885651141))) (q (q (w 0x1f4229808c8663 0x24562b7891494e3 0x29ce38f84b10e75 0x17e4447c65b111d) (w 0x269412c839494eb 0x156253bc65f06c6 0x15e253cc6df0e12 0xd5c3284a7b8e2a)) (q (w 0xe5450285b094fb 0x8e411d86a6940b 0x16040ce851494ff 0x2a0e32d83309503) (w 0x4c00780110e19 0x98c0474a859056 0xb241ad8390950f 0x11cc1ee85aa9513))))) (q (q (q (q (w 0x15b454285e508a6 0x1bc03880f5053a 0x30c08a81110cae 0x133c322856f0bfe) (w 0x2a2e304861f092e 0x1af44e3834b0625 0x12ec51286df07de 0x154c2a8897b0982)) (q (w 0x18242f585270c4e 0xd2c1a689f08627 0x189c2a9831310d6 0x9fc3048a8b12f6) (w 0x20a4401878d0356 0x27a43ed8a111062 0x98c096876f064a 0x4e43f881370e5a))) (q (q (w 0x2822189c8250bd6 0x181c542864708a6 0x18e431a84b30956 0x270c19f88830aca) (w 0xc4c41785f90cc2 0xc941318a111062 0x4dc3b787f10e5a 0x20b4415812d0272)) (q (w 0x1af62ed86588627 0x18ea4e1ca4d1155 0xd5c4d249c78c2e 0xd5c4cd49f18cbe) (w 0x266e32f8259049a 0x17fc19280c31435 0x289613183949437 0x1984131845b1409)))) (q (q (q (w 0x14bc2be8412940b 0x2a2e32f857d1336 0x2042546c56f0c89 0x79a547c44f08aa) (w 0x114c0444a9185d6 0x185c31a4a9380fa 0x2a5e2c0851a952b 0x7bc47585650c69)) (q (w 0x2a6e00889e69533 0x2a7626084bb0dc5 0x2a7e2bf83cb0a35 0x276e42f801313b5) (w 0x2a8612c824d03dd 0x52198c33106ad 0x432551c0c3018a 0xe9a552c29d0cae))) (q (q (w 0x2f45514aa7817a 0x26be4d782989547 0x452554c6090c89 0x12b443b4aab80e2) (w 0x1ec0464aad8ac6 0xdc43284aaf849e 0xdac4bc4ab18b0a 0x30c197829892f3)) (q (w 0x2ad602083c69567 0x26ec55bc1870555 0x2ae635386a30ce2 0x2aee21284210a0d) (w 0x24403c806d0e01 0x18c3804abd811e 0x63c15f406380ba 0x2b060fd8158957f)))))))) (q (q (q (q (q (q (q (w 0x5d2561c3050c51 0x8c03b4ac5876a 0xf42011c08d011e 0x180c49b40778876) (w 0x2b2625b8478958f 0x26a2565c55d0c65 0x25dc18d899f1542 0x18042be899a92ef)) (q (w 0x2b362a784f09337 0x16c2023c045008d 0x14440d24acf8abe 0x24da288c04f0462) (w 0x19844bb4ad18cba 0x269c1ab839292ef 0x2b161db8ac495a7 0x5d2460c8c109e5))) (q (q (w 0x24256ac29b124e 0x11942394ad780de 0x15840b584ee95b3 0x2b7626d84ee95b7) (w 0x6924c7c233131d 0x26e44824adf8096 0x12c44434ae18632 0x10bc2184ae3865a)) (q (w 0x10c65708972885f 0x692570c9b9071d 0x2fc4c64ae5844e 0x2ba6068847c95cf) (w 0x179a575c3a1073e 0x9dc4f34aed89b6 0x279e23982950532 0x200a577c5850ca9)))) (q (q (q (w 0xf2c2894af195d6 0x2bd6300858915e7 0x193a57bc52709c9 0x23d257cc6010afa) (w 0x2bda57dc3a1073e 0x17b41d1839d02a2 0x2bf6105817095ef 0x11ca57fc32d0c71)) (q (w 0x132c32a4b0189d6 0x12c431d4b038b06 0x136c46f4b058bee 0x2c263098ab0960f) (w 0x228a585c56f0a0d 0xed42764b0d8c12 0x2c4613085ae961f 0xa1a586c4bf1619))) (q (q (w 0x171a589c2670be2 0xe8c1d08b1584ce 0x2b2e2fa8aca962f 0x2a5258cc25f0b61) (w 0x136c2794a958aba 0x26262fa89889637 0x2b8a58ec34706f9 0x10dc32a4ae38bee)) (q (w 0xd1c1544b1f886a 0xc141424b2184ce 0x116403880909647 0x1f5e57887d6964b) (w 0x16a2578c44f0b5d 0x17b443f4b27886e 0x196c5844b2984ce 0x1f5e3eb874a9613))))) (q (q (q (q (w 0x17842798afd09d9 0x65c0e845cf8b9e 0x157432d863295fb 0x15ea595c5f50c26) (w 0x5e44494b2d843e 0x11f44cc881f018e 0x1f5c1d0839f11ea 0x65c3d248938a42)) (q (w 0x1f5c2908527101e 0x2cc60cb82c2965f 0x2cce13985fd0535 0x5c259ac47d1005) (w 0x5e42874b378412 0x178c32c82c70ade 0x180c1d1839f0bb6 0x4e4403450f8fae))) (q (q (w 0xdbc1634b398e96 0x2bec4034b3b8c06 0x2cfe1658298967b 0x2cce16581651665) (w 0x237c276820b13e1 0x180c1da85fb1026 0x143c4074b418fae 0x23bc59d450f89b6)) (q (w 0x142c28381790ade 0x2d0428f852b101e 0x207c4e486030a1e 0x11e447a80c7096e) (w 0xe7c401880708fa 0x1f5c15083a30742 0x1392287cb390fda 0x23be2f583a3073a)))) (q (q (q (w 0xafc4e98359123d 0x1e9446b860500c2 0x14842938b2f101e 0xb242ff82731026) (w 0x31c59a491f8fae 0x274c1ac819b057a 0x524486829b111a 0x17fc164891f11de)) (q (w 0xe84409839f04e6 0x207a477c80b0fae 0x23d440780c7112a 0x200c403889308fa) (w 0x1efc57b87a5059a 0x1fb4287880b11de 0x1f5c1d0839f1672 0x202e43982aa8a1f))) (q (q (w 0xcbc407c3691381 0x96c12781ef1202 0x59413a82969127 0x1a0e1228682912b) (w 0xc842c082490b51 0x9240e948ef8c72 0x181415f491f8326 0x274e30085129383)) (q (w 0x2bde207848307dd 0x146a47cc60511f1 0x22aa597c57d0c02 0x5c259ac34b069a) (w 0xccc3b44b39805e 0x142c10f81889683 0x136c40e4b438a0e 0x7bc19089c6968b)))))) (q (q (q (q (q (w 0x440098718938f 0x25625a3c759001e 0x231c5634959813a 0x2d2643982a8958f) (w 0xb9c0f74b4b81a2 0x2d3631b8633041e 0x2362402c805050d 0xc3431548d98c12)) (q (w 0x2d162968b44969f 0x1a3c06a89d902b5 0x2d4635386a30ce2 0xc3414281fb0c5d) (w 0xaac020847c96a7 0x12fc46a4b5581aa 0x5145914b57868e 0x1e425acc5f10282))) (q (q (w 0x149429087811666 0xa6404e86ca96b7 0x2afe1ac8abe96bb 0x2d7e239849712f5) (w 0x15c4352845f078d 0x1b543c985090a16 0x15441d786cd0a5e 0x171c3c889eb09ca)) (q (w 0xc0a281430a6a 0x1e240a38141000e 0x18242f4851f0f2a 0x23f236ac799000f) (w 0x15ea5b0c5ff018a 0xebc1e186cd0dce 0x13942a889991326 0x14bc3c889eb0f26)))) (q (q (q (w 0x50400181430a6a 0x17a428f81dd028e 0x1b5636a87990f1a 0x25da373c9af16b9) (w 0xb243c3879b0f2e 0x1b543a081390f0e 0x2d8436546d58f1e 0xb0c0ca80bd16bb)) (q (w 0x7425b1c2cb04e6 0x1b2a5b2c163004a 0x2d965b28b6781b6 0x27416586d50572) (w 0xafc0258b5c8573 0x9cc5b1809d0572 0xaec5b242b98596 0xae416586d5013a))) (q (q (w 0x1c8409b878e8577 0x15bc12f85ab08b6 0x50c4f585090a9e 0x1e4429085eb028e) (w 0x1d0436a879902ca 0x2d8e15c86050f26 0xa5c44683591189 0xb2c139879716c6)) (q (w 0x2d8e15d82b90b92 0xcbc5b2c12b0ec1 0x2d8c3c387410f2e 0x9cc15c85c9052e) (w 0x8a40e64b638596 0x1b545b1818f057a 0xaf25b1c2bb0596 0x2dae0c78b6986d6))))) (q (q (q (q (w 0xbcc0ca809f0d95 0x2dac0f78365057a 0x2d8c016829302ba 0x1e5c15c85d30576) (w 0x1e3a15cc2cb04e6 0x1e6c3b08879093e 0x17ac3cb88eb065e 0x3645b342bb85ea)) (q (w 0xaec0c7836b057a 0x17fc14c829b02c6 0x2ccc3c882cb04e6 0x2d7215cc7990572) (w 0x1e7444b80d901b6 0xae616582730572 0x25ec24b8ac508e5 0xae415dca330f36))) (q (q (w 0x180c3ce829b0bae 0x9cc2e4829905ea 0x28743904ac58f32 0x8dc11e8b5d8ade) (w 0x2b143c389c50a12 0xae43c081470286 0x18143c98b5b03ca 0x13ac32b4ac58f32)) (q (w 0x116c04585ab07ca 0x8f402983c10e42 0x50c4e281b50a16 0x22e3c081470282) (w 0x1b5404582bb0f0d 0x1e645ad82f50572 0x794118822f044e 0x172414d82990bae)))) (q (q (q (w 0x1e4c301879d04e6 0x11ea15dcac50c0a 0x6744b44ac5896e 0x263c045878692d3) (w 0xaec4e282370daa 0x9cc14d82b90f02 0x1d84096878e8117 0x9cc14c808b064a)) (q (w 0x22e2ff822f0e82 0x1e4a117c98f1439 0x1c84117819d0116 0x27140da823700b2) (w 0x1e0413981410286 0x22e15d87410572 0x149c3c989690f21 0xaec4c7808b0a4a))) (q (q (w 0x1e0436a879904e6 0x18144bc408b8572 0x2d7215dc273045f 0x27142848059046e) (w 0x51c0a180c701ce 0x1e4c292808b0152 0x1e6415c87810576 0x1b2a15dc74116d2)) (q (w 0xaec0cd80c5017a 0x30c5b2408b8116 0x22c3a082c90f0e 0x153c2f584e28577) (w 0x116c4b485ab0f22 0x8dc11e87210b02 0x18140a38141138a 0x1e442c0896892f3))))))) (q (q (q (q (q (q (w 0x1e4c30289790a4e 0x263e36c871092f3 0x153c51783b50f21 0x1c8422d85ab07ca) (w 0x8f402983c10ade 0x6d42858509046e 0x51c0a08143138a 0x1b545ad8b5d8f32)) (q (w 0x1e1c15d82b90f02 0x25e43cc808b0592 0x1e6404582c90f0e 0x22e15c87810daa) (w 0x17a415dc8990f35 0x13b424b891692f3 0x2d6e25f878e922f 0x15f43ce86090c8a))) (q (q (w 0x18740094b638ade 0x5ac2af86cb03de 0xed446f84ed02de 0x6842fe808b0f2e) (w 0x136c28983cb0a2a 0x181436a85270f22 0x1e043cc85250f26 0x24fc3ce4b658572)) (q (w 0x171c23c8609096e 0xf045b285e708ba 0x51c0a28b630a26 0x1e4c26d89790c0a) (w 0x1e442fe878d0a4a 0x1b5415c87810a4e 0x17f415d82730f32 0x149c3c884db0daa)))) (q (q (q (w 0xae43c085250f26 0x15743c842bb8f32 0x14242b78a52927f 0x1b9a4bcc1470286) (w 0xb2413985ff01b6 0x1b9e0458797111a 0x2d6c44ec89d08f5 0x16ac2b7857d0f3a)) (q (w 0x1e1c5ae879308b6 0x8dc36a80c70dce 0x1d0402c8721138a 0xaec0a08143036a) (w 0x1e3a529c2b90f02 0x1d043c38b5b8272 0x8dc4de864896cb 0xae43c082bb138a))) (q (q (w 0x22c3cb888d0592 0x11ea5b3c8690f3a 0x12fc5b385bd01c6 0x2d9e434879d0f1e) (w 0x6d43a08a5316ca 0x1e0415d81410286 0x1b9c5b34a538572 0x5040a181b50e82)) (q (w 0x1b9e15c87810576 0x17a42f5893f0f35 0x179c4808662927f 0x7ac3ce4b6588ba) (w 0x171c23c8609096e 0x14541e083cf16ca 0x1e6c5b185af0a26 0x15842ae84db03de))))) (q (q (q (q (w 0x181449f89eb0bfa 0x1e1c5ae879308b6 0x514529854f0dce 0x1b5413981470f2e) (w 0x1c844e282370116 0x1e640da874100b2 0x1e0415d81410286 0xaaa045c78d0572)) (q (w 0x1b2a0f5c1450286 0xae600780110026 0x24da15dc0d10555 0x7aa365c57d0c02) (w 0x1adc37241eb81a2 0x15bc25b86548dab 0x182425f86448dcf 0x294e2ac8628927f))) (q (q (w 0x194a5aec1eb0e81 0x64c54b4b638c02 0x22c5ae8784952f 0xc5c44a408b8f1a) (w 0x25aa18bc2cf0bfa 0x2b4c4d3888d06ae 0x138c2a883ae912b 0x51c0a0800309ca)) (q (w 0xe04587830be2 0x1e0a469c35d11a5 0x27124b5c08b16b2 0x197c3c08391046e) (w 0x1c3ce835d0a76 0xbd44b587870a3e 0x22c3c185f1050a 0x29124d3c1450282)))) (q (q (q (w 0x14c02c872108b6 0x50c4e281b5046e 0x142a522c1410f2e 0x136c269879308ea) (w 0x153c2ac84ed0812 0x11cc24b878f0c4e 0xc3c885fb076a 0x7640a186cf0dd2)) (q (w 0x2a40a385c708ba 0x17c40a081450512 0x1c82367c08b0f06 0x136c3c98979026e) (w 0x1e3c313854f09da 0x17ec1da8473092e 0x22c3c185f108ba 0x12bc25482b88e43))) (q (q (w 0x37c23f42b98f2e 0x12f4269842112f3 0x189436686a50f1e 0x1e444f585510006) (w 0x29143c0825f0e42 0x171c22f87950f12 0x2a44b58787028e 0x2bc3b0828505ea)) (q (w 0x5040a285f10512 0x1e644d3808b0f06 0xf6446b40038e82 0x1e4c3c08197103a) (w 0x17ec3c885210a4e 0x235a390c4730b9a 0x1e4c3c0819707be 0xed43c885210a4e)))))) (q (q (q (q (q (w 0x65c54f47218e42 0x148429387930f02 0x15bc49f879c8f13 0x97c2d885ab0cbe) (w 0x136c3c985250f02 0x1e442fd83b509da 0x113c313854f0f12 0x1c8424b82b90f1e)) (q (w 0x51c2e3845d0006 0x1d84054896b0f0e 0x5142f88289015e 0x269c04587830282) (w 0x11ca15cc7410f32 0x245a3c4c5fb076a 0x14843c88721076a 0x18143c989a70006))) (q (q (w 0x2a415c85c90baa 0x11740a087990512 0x22c3c185f10b8e 0x25ac3c38145028e) (w 0x1e2426d89168007 0x1e4c3c885fb076a 0x17c428f85250a4e 0x28ea15cc08b0f06)) (q (w 0x27140ee81d90d9e 0x2a415c81b500b2 0x171c22e87990512 0x51c04587830be2) (w 0x1e040a08143028a 0x25ac3c38003059a 0xd7453346cf8e82 0x8dc36780070f3a)))) (q (q (q (w 0x2a417a82b9138a 0xa2414287810f32 0x11740a08003059a 0x22c3c185f10b8e) (w 0x25ac3c38145028e 0xc15d87848007 0xe0a281430e82 0x97c14282f51421)) (q (w 0x1e0c2f88141028a 0x1e1c304879d0116 0x160c578400792d6 0x6641e785188287) (w 0x158432f8a7c828f 0x17ec1da84db09da 0x1e4c3c886010afa 0x1e1c3cc85250a4e))) (q (q (w 0x1e5c003878112d6 0x147c304879d0c0e 0x271411b8a66800f 0x1e141ae82cd0f02) (w 0xa1417a874103d6 0x1e0c2f88141028a 0x1c304879d0116 0xae6001896b0f0e)) (q (w 0x180c23d84b714d5 0x1a0c1c742bb86ba 0x22dc51582790f02 0xd7415d80c701c2) (w 0xbd43a081eb0f0a 0x1e5c0a28289050a 0x22c3c185f10282 0x18243ce85bd0c0e))))) (q (q (q (q (w 0xc4b58787000e 0x9e415f40038572 0xae617a88cc800f 0x1e0c0a081450511) (w 0x177423942bb8116 0x1b3e2c2899e8d07 0x1d02390c24712c1 0xd3c437478196b6)) (q (w 0x37c35c847b0d7e 0x2bc0f58285062a 0x1e043c784bf0576 0x7740ec8141028a) (w 0x1e0c2f6800303be 0x7663cc87410116 0x25f20eec60512d1 0x196c31b41df84f2))) (q (q (w 0x2bc17a87610962 0x1e743098289050a 0x5040a2874103b2 0x17b4001879b0bee) (w 0xe04587830f32 0x178c23f89711139 0x181415e82bf018e 0x14c0da408b897e)) (q (w 0x51619688c28283 0x1362001c0030f19 0x196c36541d98746 0x516330814483d7) (w 0x264a15dc5211331 0x148452a43a38a42 0x1ae61318a1089b3 0x2a5235fcaeb0e95)))) (q (q (q (w 0x14c448f46cb8bea 0x1d8629f8af68e83 0x1f023c0c531152d 0x148451747838be6) (w 0x1e1e2f68b168f0b 0x222a3c6c5f111b1 0x1804545478f94a2 0x1e4e2ff8ab28f23)) (q (w 0x22523cac5f9136d 0x197c19847978cbe 0x1e662ff89e68663 0x2a623cdc5f30f4d) (w 0x17bc48e479d8bf2 0x1f060f98a588f4f 0x298226fc62309bd 0x14c447746238c02))) (q (q (w 0x145c2ea851a9117 0x146e29189be8a2f 0x1e4244ac5ed1175 0x101c3d3479187ea) (w 0x1e9e2f787c0880f 0x1f0629285271081 0x22de3da80690e71 0x28e245dc151114d)) (q (w 0x17cc27248c382ba 0x2c02466c4d702a2 0x18dc31c8a470bba 0x236606183330962) (w 0x161c477c0131535 0x7240e183db0b5e 0x7bc017841702ea 0x185410584730532))))))))) (q (q (q (q (q (q (q (q (w 0x15342ee85df0c2e 0xccc45e8a470c72 0x7262fb84b10186 0xa1a45ec5211199) (w 0x2dc474491d8bda 0xa1410b82db012a 0x23dc15581b30512 0x23a6001818104ce)) (q (w 0x23a40d981f50509 0xa22474c18104ce 0x1f5c13388e90032 0x10341d748e98542) (w 0x1b441d7491f803a 0x55c14449698dc6 0x60c02a81b492d7 0x159412d85b092e3))) (q (q (w 0x269e0c082aa9333 0x11f24dbc4170c71 0x28824dfc4610196 0xb7415349c58c06) (w 0x246428449e785b6 0x39a48cc219042e 0x19745b149eb81a2 0x211452f4a218c26)) (q (w 0x28be30185e69457 0x1ee251dc0cb08f5 0x3145534a458a4e 0x291c1e98472948f) (w 0x34c13782aa94b3 0x297e068880a84df 0x298638f849f0e75 0x4400780130e55)))) (q (q (q (w 0xb3415e4a678e6e 0x12243724a6b86b6 0x1b961398b3e8913 0x29f630784c30c89) (w 0xf22438c8710c8d 0x13144554a8b8dba 0x11ca54ac0030986 0x242254bc5cd0bc2)) (q (w 0xc4b249098006 0x2026001880892cb 0x199245fc003117d 0xc33446658006) (w 0x19ce00186728cd3 0x19c2335c0030cd5 0xc35346718006 0x1aa600186a88d4f))) (q (q (w 0x19ba351c0030d45 0xc34f466f8006 0x78e00181e28d3f 0x22aa4e1c0031385) (w 0xc17148ab8006 0x29fe0018a7e85c7 0x2862509c0031425 0xc0054a198006)) (q (w 0x285e0018a168017 0x26ea4f9c00313e5 0xc55c49bb8006 0x2a6e0018b349533) (w 0x2d42402c0031009 0x1a6c0c540038006 0x14843f04a9f8ce2 0x1adc37c4aa78fbe))))) (q (q (q (q (w 0x209458388268d6f 0x2ae633886a69567 0x156a569c66b0e21 0x135c46684e3081a) (w 0x16aa2adc1510be6 0x19da575c20b03fe 0x1a42578c05b0cca 0x62257bc15b0ce2)) (q (w 0x1c6a580c6a30d2e 0x20e4009800f0022 0x2c5e33983ee960f 0x12ae25984ab168d) (w 0x2b442468441168d 0x280c448841913e2 0x1d6419883270bf2 0x11bc14e44b39506))) (q (q (w 0x17643ad87850292 0xcc40f587550966 0x280c2a788910eb2 0x26243a983270bf2) (w 0x12ce19386130cba 0x2a0e15585c30a11 0x2cd60c2834d11ed 0xa2220ac415136d)) (q (w 0x1b3c56849b782a2 0x74c01381cc8d9f 0x1a9437b84a2967f 0xa1c00f8af68def) (w 0x5b42784af7850a 0x35e33480d696a3 0x15e2486c2cb1219 0x231c32c4b598432)))) (q (q (q (w 0x2cc63028b3096b7 0x11ca5aec2cb16c1 0xaa25b1c5ff018a 0x2d9e1338b6581a2) (w 0x2da6293825f0f65 0x151c2fd852b161d 0x12fc4354b0f8a96 0xcfc1b1885f16d7)) (q (w 0x2dbe131873696db 0xfec5838b6d1509 0x18d25b6c3ff07ea 0x2dc62a3854d0bee) (w 0xe045b88b6d10b5 0x2c3c4224381870a 0x14a428a438596d2 0x1454027851296db))) (q (q (w 0xf225b8c54b0a92 0x26ba5b9c6e30db2 0x2dba5bac5c90bb2 0x17ec2764b7780b2) (w 0x2de62a58547076a 0x2de25bdc181036d 0x1d625bcc8450a6a 0x20ac3f2818114be)) (q (w 0x194432a8603096e 0x15342a483810f66 0x2dfe0c08a5e96fb 0x28625bec65f16f9) (w 0x2ddc0dc4b818156 0x2e165bb87b29707 0xfd41fd83ff1509 0xafc56f82c0970f)))))) (q (q (q (q (q (w 0x148c02c81b69713 0x8dc5c14b8b8302 0x2e0e3d98b790a46 0x25ec3bc849f1071) (w 0x52414b82f5064a 0x188456f82be971b 0x28e442d4adf84e6 0x2e361398149171a)) (q (w 0x2e0a5c7cb7502e9 0x7b456f85c9171a 0xffc5a384f90702 0x2df442f83f507f6) (w 0x190c1564b8390ae 0x2dfc068851b171b 0x2d1c5c187e50302 0x1ecc1ff83fb07ea))) (q (q (w 0x2de45c38b7d10be 0x6e45c2875896fb 0x2de40a88523046e 0x2df43e68b838f66) (w 0x1f945c58b6e96fb 0x2e0c3e682c9168e 0x8dc3d98b7916fa 0x97c1ff83fb07ea)) (q (w 0x54448889c096df 0x24460db81b902f2 0x28aa5bcc6010ca1 0x2c3c3e6838511f6) (w 0x1ecc23f80c70c42 0x144c0bc81970782 0xfd411b86050a2a 0x12fc42b83ff07f6)))) (q (q (q (w 0x15341c08b7910be 0x213c2a4854b1056 0xf0428b438596de 0x202c23f817916fb) (w 0x12fc1c287e501a2 0xffc5a3882b160e 0x2de442f83f507f6 0x15241c08b6f109e)) (q (w 0x12fc41c43858a9a 0x2a2e3398a8a8a9b 0x213a5c1c6090c4d 0xe145c2cb6f0a5e) (w 0xb1c1e0892e870b 0x2e1e302851d125f 0x217c068854d08fd 0x181430083c10fca))) (q (q (w 0x2e1441585150a2e 0x2dbc42785490a96 0xfd41fd83ff168e 0x6cc0a887cc8a97) (w 0x28ac0ba8b69052e 0xffc42b81e9046e 0xe341c583f507f6 0x17642e48179070a)) (q (w 0x213c30281a3001a 0x1ecc2a581ed16de 0xe2e5b7884f161e 0x28ac5b48b771221) (w 0xe2c5b881a3161e 0x7b411b87b30a96 0x2e141c08385071a 0x2d1c42b8b6f109e))))) (q (q (q (q (w 0xe061fa83fb07fe 0xe1615585c515d1 0x97c1c0438b81a2 0x13bc59c84ec8703) (w 0xfee23085c687eb 0x11ea0ecc1d90b8d 0x180456840d381a6 0x20e409c875887ff)) (q (w 0xe061c087fb0a97 0x2ba22a6c92d054d 0x11ca415c0d1139e 0x9cc15f49119302) (w 0x273e23b82ac9303 0x138a0acc01f02b1 0x442568c1f903fa 0xafa014c1130052))) (q (q (w 0x1a8446d4b0f8ba2 0x15cc35146a18302 0xf1406a896691b7 0x1a3e34786a292cf) (w 0x2da62e485d9052d 0x15325b7c1810559 0x6041a386a1139e 0x7040dd84f08d43)) (q (w 0x70630486288377 0x32c5a186710d35 0xd1c25f86488d37 0x2dde24c896496e3) (w 0x1de25c2c1490505 0x12fc2694779893e 0x5442f982849717 0x116c09b87369723)))) (q (q (q (w 0x15241c085ad0e6f 0x2e4e41c865f0a8e 0x2e5605880ab1531 0x15242d683e10b51) (w 0x5c21f0c3810a8e 0x12642694b97805a 0x204c29e8a9d0dc6 0xe0439b85aa9733)) (q (w 0x2b7a1c0c5470a92 0xe0441c45478592 0x118e33984628703 0x15262728ac109c1) (w 0xbd4192877912f5 0x9a4142473790ae 0x13042b886448ef3 0xa2405883ae9583))) (q (q (w 0x4dc5008a129737 0x9a4135866b14c6 0x204c29e86d11736 0x5443fd8b9310be) (w 0x2e6409b844c8a7b 0x15442a9853d0dde 0x54445e878512e2 0x215c30485e91582)) (q (w 0x14f63fd8b9310be 0xb2456f8b8f16d1 0x2dfc43587e5067e 0x1f3439b8313097e) (w 0x21143d9884f0a7a 0x147c29a853b0a5e 0x198441c885b0702 0x1fec5c9885f07c2))))))) (q (q (q (q (q (q (w 0x7a63ac81ed03d2 0x6e20f6c66f0e09 0x253a11dc14d0476 0xe06233827b01b2) (w 0xf860c183c50575 0x1aa20f4c54b03d1 0x5fc335453d843e 0x33c339454b8d46)) (q (w 0xbf431446d18196 0x7d445546ef8c1a 0xe401b83848e6f 0x1a7c34a475981a2) (w 0xd0c35347b38316 0x5e415647cd8692 0x1fee0c389668fcb 0x204e10d82230a11))) (q (q (w 0xdf447b81ad0509 0x135c47481b4835b 0x5dc0e7483982a2 0x15406780e6908b) (w 0xe402081b6909f 0xf1423e48578792 0x171a368c6d10ce6 0x10a45544487890e)) (q (w 0x217e262847910b7 0x23c21f807907a1 0xdbc0f548e987ca 0x259e2a98628929f) (w 0x6325a0c3271681 0x2e3e0da81b9042a 0x6d25c9c0590371 0x1b041a84b998082)))) (q (q (q (w 0x28861b18a209737 0x2e76380805f1579 0xab25cfc60d0c51 0x2e8e4388ba18a0a) (w 0x5445d2c3030505 0xc540f186ba974f 0x9c235dc1f5062b 0xca44d242718ce2)) (q (w 0x5541414a7794ee 0xc1c4b34ba98602 0x2e7e17c8b9e92cf 0x1d7a170c2e10b8d) (w 0x12ce3a2875d0966 0xb025d5c1a10a31 0x2eb62e9860714d2 0xb041a9835903dd))) (q (q (w 0x6452e4baf83d2 0x7c0dc4a5d854a 0x150c2e340198032 0x14bc5974bb18a8a) (w 0x2ed630783ee9767 0x544133814b09ed 0x14603c805089ef 0x2ede30882db0c91)) (q (w 0x14a42be84db13a5 0x1d9c19687d493a7 0x2b1e0f48ac69773 0x13c2463c1e9118d) (w 0x1de25ddc55d0a6a 0xcb41ca477985fa 0x2efe2df8626977b 0xa2c17a8b851275))))) (q (q (q (q (w 0xb9c4564b858aba 0x81c2ea89a511ce 0x17d429a8bbb09da 0x7a430989890aba) (w 0x2e6601c8b98915b 0x11f401e80350369 0x19843f940359732 0x2cde0158b369733)) (q (w 0x277e301835d13bd 0x2de25e0c9c50fa9 0x5f42864bc38afa 0x136c2be8b6c8a1b) (w 0xd743294b6d8c02 0x176c2764bc58c06 0x2f262ea84ec978f 0x1f225e5c52909d9))) (q (q (w 0x2f363e387d316da 0x2f2a5e7c1810791 0x22042fa8bcb89b6 0xd5a440c7c70f92) (w 0x7a40f7435783d2 0x220e0f4888283df 0x243a3c5c1e90f15 0x7a4482490f83d2)) (q (w 0x19b60f4866c920b 0xcba190c1e90641 0x7a4446432f83d2 0x258e0f48962911b) (w 0x25ba4b6c1e912d9 0x7a44b9496f83d2 0x267e0f4899e92e7 0x26aa475c1e911d5)))) (q (q (q (w 0x7a400749ab83d2 0xa7e0f4829e801f 0x8124aec1e912b9 0x7a44dc420583d2) (w 0x460f480109373 0x2812009c1e90025 0x7a43ce4a0583d2 0x278e0f489e28f3b)) (q (w 0x1e4a4f8c1e913e1 0x7a4550479383d2 0x1e5e0f487969543 0x266a198c1e90661) (w 0x7a44bb499b83d2 0x2b860f48ae092ef 0x2d32218c1e90861 0x7a44454b4d83d2))) (q (q (w 0x224e0f488929117 0x23ba4e3c1e9138d 0x7a45ad48ef83d2 0x244e0f4891296b7) (w 0x1f220f4c1e90d9d 0x1b3e3de87d31442 0x2162170c26d05c1 0x25406b4a2193ee)) (q (w 0xb243a34bd18e96 0x2f56007874c97a7 0x27ba5ebc0db0579 0x4c38949ef8cde) (w 0x160450e4bd9801e 0x2f6e0ce824f143b 0x29d25eec0130e05 0x4438b4bdf8666)))))) (q (q (q (q (q (w 0x11f25f0c00f0026 0x99c5aa4be38782 0x14dc2fe88c097cb 0x16144b148c182ca) (w 0x97c32a8be79422 0x2f525f4c3630cbe 0x13ba5eac0130022 0x14dc0b08beb8ac2)) (q (w 0x5842b084f097db 0x231c4d24bef8a6e 0x97c1c749a58c06 0x4c37a4bf19106) (w 0x97c4d44bf3801e 0x26aa110c221133e 0xdc457749a99562 0x7ba5fbc8eb17eb))) (q (q (w 0x22bc32c4bf986e2 0x2d0a5fdc5df04ea 0x1b40184bfd816e 0x3006182862e97ff) (w 0x2c6a601c5bf0509 0x445ee4b1b8a5a 0xc043534bdd801e 0x300c3154c0585ee)) (q (w 0x14dc2ae84f09807 0x302626b84e4980f 0x1952456c65b1159 0x2fdc53a4c0b8ade) (w 0x59458d4a758cb6 0x91c0434b1b8bfa 0x43c08a81170642 0x1ec0434bf780da)))) (q (q (q (w 0x92412a81ee981b 0x304629d81cf181f 0x1bc609c0f303dd 0x305619081150222) (w 0x305e2fe81651219 0xd961b5836503dd 0x25f260cc4b30e91 0x132c4ea4c1b8ba2)) (q (w 0x16142d64c1d8992 0x4c0088014983f 0x159c4634c21801e 0x2e405f87188acf) (w 0x132c5834c238e7e 0x5541424c258992 0x9542d44c278602 0x2fca614c5310afa))) (q (q (w 0x445ec4bf38022 0xd4e1a981ee97b3 0x7ba598c2731661 0x30b61908c2b930e) (w 0x2702617c21b0315 0x6545eb4c31832e 0x59429c88ca9867 0xd4e1ac83529197)) (q (w 0x30d606c80db0e35 0x23ac486815d06c9 0x30de0fd8284921b 0x2d663238b5906f9) (w 0x2f1a61cca0106f9 0x2b2c29b855d0bea 0x30ee5508394978f 0x30f606d80d91031))))) (q (q (q (q (w 0x88c61fc1fd13dd 0x310e55f888c9883 0x310a622c3531189 0x5844944c4384e6) (w 0x37602180dc9253 0x22ce19288b317e1 0x203a623c5810a29 0x74a407c1ef1202)) (q (w 0x16b20c8c2490322 0x132432a4c498b0e 0x279602e89e49897 0x1e02626c56903dd) (w 0x7ba3a0c74107b2 0xa6414a827502ba 0x94e12989e48f03 0x48a4f2c3c308fd))) (q (q (w 0x4dc39e4c4f81e2 0x314e2a98a9498a3 0x31563b2832d0f79 0x214262bc21f0c8d) (w 0x160c4084c598a2e 0x163e2c7865898b7 0x31762af83b309e1 0x258c19485850cd9)) (q (w 0x30e61a48c3898bf 0x2792630c56f0a2d 0xee427849e5898a 0x13ca631c53902ce) (w 0x1c0a632c5c90baa 0x26f2633c0d901b6 0x86c4f949bd85ea 0x31ae5b382ab18d3)))) (q (q (q (w 0xf920f6c1ed0ab1 0xe4a636c0530782 0xf0c58b4c6f867e 0x61c55c4c71878a) (w 0x31861e08c6098e7 0x56a63ac07d011d 0xdc449b415b8d1e 0x812347c6010b16)) (q (w 0x311c0f74c77848a 0xb1c2f1827918f3 0xc5263dc60506ca 0x31f616d831583f2) (w 0x97c2b283530721 0xb341104c7f859a 0x320603488e88443 0x320e26484cb17b1))) (q (q (w 0x26aa642c3210c6d 0x18d425585650996 0x184c55883210c6e 0x13de0a784f68957) (w 0x138a4d5c2370371 0x11044da4c8782a2 0xa0a644c6130ca2 0xae43cd4c8b85ea)) (q (w 0x15fc28b42b98506 0x323e2b28356991b 0x231a390c0690e41 0xe42648c1eb0aca) (w 0x228231ac635140e 0x16ba649c1eb191e 0x323c2d44c958afe 0x323e4cd857d03d6)))))))) (q (q (q (q (q (q (q (w 0xee61dc816f09e5 0x16a430a857f11dd 0x2ce419582591312 0x157427784ed0766) (w 0x149c3a985f509b6 0x16c264bc51f0e86 0x2a841d988ef089e 0x326627784ed0c2a)) (q (w 0x326e3d585271065 0x262436585db1931 0x212a64cc55d0bea 0x162c1ff4a45948a) (w 0x3276293875287ff 0x327e3e385270f3d 0x2702647c52f191d 0x9cc0cb88c306a6))) (q (q (w 0x9941174ca1859e 0xcac1ab83fe9947 0x14d464c43ff933e 0xd741b68ade9933) (w 0xdb616482730c06 0x20ca461c8c306a5 0x220c61d4adf9932 0x31de63b83949877)) (q (w 0x2a82652cc991095 0x15fc4ea4ca78d96 0x10544c485a90c2a 0xfd4276820703fe) (w 0x17d42ae84db09de 0x149c29287f50fee 0x323220ac51f0356 0x15946144c8d8796)))) (q (q (q (w 0x32562278c949853 0x7ba2b1c5630b61 0x15fc4ed4ca98b02 0x15940f74cab8afa) (w 0x185c5408639195b 0x2582657c6370bb6 0x15fc5794961849e 0x32c60ef81ee95e7)) (q (w 0xc8419a8585158d 0x28b62918a2c9967 0x2fe2630c17918c1 0x14a456e4bf986d2) (w 0x32d61b2878a95bb 0x3132602c6711809 0x30944e24c4d8c2e 0x15a41b28cb0996f))) (q (q (w 0x13245f945698c76 0x18cc2ed83f49963 0x32e627b828487eb 0x18e25f0c4c917c1) (w 0x31361908637189a 0x77265dc2e7066d 0x52c142458b8b16 0x2d761398b5c997b)) (q (w 0x3172598c2cb1661 0x14bc6464c5d8a6a 0x32fe2058a18991b 0x2362466c5231199) (w 0x17a45c148d98bfa 0xee62fe83b89707 0x2bca540c6051501 0x7dc50b4af38a5e))))) (q (q (q (q (w 0x2d3e2f88b4e942f 0x2dea4b5c5f312d5 0x180c5ad4b7b8a4a 0x35e3a580d696b7) (w 0x2a2a440c61f1101 0x17cc6134a8b873e 0x310e1678c42984f 0x203a465c2cf1195)) (q (w 0x197c469480f865e 0x2b0e2f88ac291a7 0x32ca600c5f11801 0x17d46264cb38cb6) (w 0x2d4e2f88b52989b 0x2dca52cc5ff14b1 0x17645fd4b73873e 0x22ce16788b297f7))) (q (q (w 0x31fa638c39f18e1 0x17a43154c7f8cc2 0x24660c289189983 0x2eb22adc5230ab5) (w 0xd8c53b4bad8bbe 0x12ae32d84aa94ef 0x15a262fc65f18bd 0x292448445698bea)) (q (w 0xf7c1ee81908beb 0x82c0ba827503de 0x11cc2758799001a 0xa642ef863b0bca) (w 0x30c14a85f90962 0x23640e444eb8666 0x1e6616688d28393 0x317a469c65f14ed)))) (q (q (q (w 0xc842b448d9865a 0x24261b4879c8ad3 0x18dc31c86171959 0x16ba62fc32114ef) (w 0x7ba656c44f0b0e 0x15a42ed86171252 0x330e1e683e49253 0x33162e985df058d)) (q (w 0x18ea663cbf518bd 0x1d40894cc98bb6 0x263e4c7857880eb 0x184c347890903d5) (w 0x3dc1794ccb8cb6 0x333e07a8120999b 0x1cfa668c14f0511 0xf92669c1330272))) (q (q (w 0xdc42c74cd5808a 0x116c390458f8996 0x335e47587808e43 0x1f043d685210f5d) (w 0x1eac29288348f5b 0x1d0c29287548f83 0x327664e874299b3 0x336e3dc852510a9)) (q (w 0x23d42a68c610c95 0x337e1a38cdd897e 0x33862ea85e30581 0x196c0f58c29118d) (w 0x212c29088549853 0x1f1c29087c899c7 0x2296452883499cb 0x15bc163833f0c95)))))) (q (q (q (q (q (w 0x31c28c85170bc6 0x181447a847b0782 0xfc06b4ce7897e 0x12fc66f88f508f6) (w 0x33ae06d870699d3 0x1d522fcc5f919ad 0xeaa66bc7530a42 0x33b60088013001e)) (q (w 0x17362ed85cd0c6d 0x1d6a677c42916e5 0x317a678c83b0272 0x1cbc3b884b117b6) (w 0xae60a882b897b7 0x2ea414181571009 0x33c23d4cf38be6 0x33de01b818c99eb))) (q (q (w 0x136c2fb852b1131 0x33e62f2822e9133 0x33ee25384ad17e5 0x36c67ec05f00a1) (w 0x322267fc1a1079e 0x12fc3674d0186ba 0x277c3af46cf896e 0x2bfa681c4b7097e)) (q (w 0xffc4434aff8962 0x267c2c085ae9a0b 0x2ef2683ca0504c6 0x1dec5dec35b04c6) (w 0x1d6c09b812d0e72 0x1f9c67887fd0cc2 0xe5412582049a13 0x3426684883a9a17)))) (q (q (q (w 0x3436302852f195d 0x21da687c4bf1759 0x20862fb86131042 0x116c683c52f1a0d) (w 0x22c4004d118e7a 0x31340ce868f06d6 0x24ac25882b90fea 0x4e43de82d7082a)) (q (w 0x187c6838a728117 0x287e50f899e882b 0x187c5398263072a 0x9341ca4c4d86b6) (w 0x287a683c32d18be 0x341c38f8d0b04c6 0x22c62685f706b6 0x1d8a045c12d026e))) (q (q (w 0x22c3d18723177a 0x22e09681370272 0xb4c3938bb912e5 0x4dc096808b0faa) (w 0x2c12045cd090272 0xb0419a85df0aca 0x1e2e16b86050f16 0x32d419085650c75)) (q (w 0xdbc4008d0f143f 0xb5c65a878b03ca 0x11ca5dec5f70962 0x4541db832119f2) (w 0x1c0467cc06d0182 0x17dc5de80db01b2 0xb5c49587290962 0x33f25dec1370272))))) (q (q (q (q (w 0xb1a67ec1a1079e 0x10a45454d0b84ca 0x22c3308bbc9a1f 0x344e33087a2977b) (w 0x22c09c8bbd147d 0x33f438c408b8c3e 0xcd44a881150182 0x1cfc38e806f0962)) (q (w 0x1d24099813b196a 0xc846518286977b 0x1b4060811505ea 0x1cfc38e87190962) (w 0x4cc09d80db01b2 0x17b43a482d7177a 0x6746854bbd8e8a 0xcac4cf828706a6))) (q (q (w 0x2892651c60505ea 0x4c438e8d0b86b6 0x17dc68684b10e7e 0x345e2f68ca31a2b) (w 0x346625384ad168d 0x345a06bc03501ad 0x2ef43a280c70cc2 0x345e04587471a12)) (q (w 0x22742b7852b0a25 0x136c68a865d0ebe 0xa1c0a882f50ea6 0x11fc43983c10512) (w 0x18145de8d031a2e 0x1d143a187470bda 0x20fa045cd090116 0x149c3cd4bbd8cb6)))) (q (q (q (w 0x4ac2fb8bda9a07 0x11a68ac7f3026a 0x21c04685db0b4a 0x46450f825b0e36) (w 0x79408a81130182 0x1e2c4a8806f066a 0x1cbc3b88cb50962 0x4ac2fb860505ae)) (q (w 0x34545cc8135008f 0x33e2089c0c70116 0x1cbc3b88c350962 0x22c68a41198bee) (w 0x11e02c80468f17 0x287e03680c10229 0x21cc23e84271515 0x11a67cc5c504d6))) (q (q (w 0x1e2c3f9812b0232 0x39c02c82d70116 0x1f7404587ab0226 0x1f409240478116) (w 0x254450f871a8227 0x1cbc3308d0a8f17 0x136c29588de9a17 0x49421a808e9a2b)) (q (w 0x328c6854d1780fa 0x3312685c7c50bda 0xe5431b8205033a 0x4a43b884b10cc2) (w 0x31c651835b1a16 0x1f142f680470bee 0x20ca023cd090116 0xa240a481511a2a))))))) (q (q (q (q (q (q (w 0x13e4073805719f2 0x1f142f68047109e 0x1f74684808b0f56 0x22c3a840478116) (w 0x12c44954047808e 0x2cfc10581768117 0x4e43fe4205839a 0x8a611481ee9947)) (q (w 0x2cfa67ccca31075 0x29ac61e825f0a66 0x16c2535c197059a 0x1f9a61ec25f18fe) (w 0x29ae0238cf914d6 0x31fe25384ad1841 0x33e625881390ee1 0x4e43e24d09995e))) (q (q (w 0x18140958d089a17 0x1fcc0458cae9a13 0x2f6a045c6051a12 0x4ac09c8bdb826a) (w 0x17b44708ce6995f 0x32bc3de87f31002 0x65c614808b05ea 0x23862648bd48117)) (q (w 0x181c66289150a29 0x31ec2b2863b0bb6 0x2fdc39749158c0a 0x39c060813500a6) (w 0x1dc448a80c7186a 0x2ef409c819719f2 0x28725fbc12b0272 0x1dc4397832104c2)))) (q (q (q (w 0x4ac5fb8139026a 0x59c43e4a1d832e 0x28740454bf789b6 0x24ba50ec04714d6) (w 0xcfc2b785170d1a 0x339c2de886f0c8a 0x293c346c605097e 0x22c50e87f3032e)) (q (w 0x22e2fb804714d6 0x24be1d583a71039 0xac41b2815f15f9 0x287606d80d9125e) (w 0x293e1a4837719e5 0x22e0458533008d 0x130c22f860f0915 0xbec18586a694d7))) (q (q (w 0x2bf6330822085f7 0x1f72045c0470116 0x22c3ea8caf8272 0x2bfc5038d06998b) (w 0x4b43b386610962 0x22c66287dd0bee 0x3be34280ee8117 0x1a32503cc290ebd)) (q (w 0xa1a662c1970a62 0x33145034ce784d2 0x22c02387510e8e 0x14742f189c0808f) (w 0x21bc1e0856f067e 0x181423d847f113a 0x15bc5be882a8117 0x3443f280d110e2))))) (q (q (q (q (w 0x1f961a385330a3b 0x5e4029853303a1 0x229c0a482ab13d6 0x1ef2503c0d104ce) (w 0xb445038b7d9a16 0x2a7a503c0470542 0x2ec434f4d0988c2 0x62c54f869508c2)) (q (w 0x6c3ac81f905b6 0xaac4f588950436 0x99c45385ed16ce 0x1d6606882a10fae) (w 0x202c5d8cc611139 0x1f143678c619206 0x346e1b980d109f2 0x281a68ec0bb0e99))) (q (q (w 0x6ac3ac85331a36 0x322268fc4f9008e 0x129c2568bd506c6 0x1f4c32e86011a0a) (w 0x281c3ac85f71a3e 0x281e02384f90356 0x99c4538a650eb1 0x14bc68d4a6581a2)) (q (w 0x13e44f58a650f7a 0x19741ff895c9a37 0x342c3de8d1b0fa6 0x29943cf80590e4a) (w 0x13e450382d313d6 0x25024aec0470542 0x34459049418176 0x11ec1a68d08940f)))) (q (q (q (w 0xa843eb8b4b1016 0x4e441d4a6581a2 0x3446304d0992ba 0x34243fe4c61897e) (w 0x304c0914d0992ba 0x10de21b8435046a 0x94c441866118ed 0x12c450f89411032)) (q (w 0x4dc3bd8739065a 0x342441d85f7025a 0x17cc4db4d1b92ba 0x1dec33084308be7) (w 0x20ec09b812d0e72 0x346c4ae82a105a6 0x1d7a218cd09008e 0x2576303861316e2))) (q (q (w 0x21bc4dbc53119bd 0x1d7a5b8c347097e 0x257431b8b710cb6 0xc0c39f84b10ea2) (w 0x25762fb82f50e92 0x22ec66fcd150ea5 0x22544ae8d098e86 0x11c3ad88a70292)) (q (w 0x2d1a4aec4310e8a 0x14541e589130ad6 0x1854322856f0a26 0x17342e986070c2e) (w 0x15ae29986370c72 0x97468dc06918e9 0x2d1c09884490e3a 0x129c25684d30e7e)))))) (q (q (q (q (q (w 0x17dc2b584970962 0x34242b5c751097e 0xbd4453814912ba 0x10c43a2875b112a) (w 0x322468c4047808e 0x1804644c3631a0a 0x25742fb80470ebe 0x21bc66e40478862)) (q (w 0x10423f4431897e 0x341606a82ab19bb 0x11e4ae8661008d 0x25762fb84b11909) (w 0x65c0c98c5f0ecd 0x11745f1881c990b 0x2f8e1e98a96903b 0x177c3038a8d170d))) (q (q (w 0x29a63038a690bb6 0xeec00880130749 0x67462f43bb877e 0x1f745ed87f2877f) (w 0x2a362fb8047015e 0x8125c3c1970d19 0x317c642855d0492 0x1d9c16884b11116)) (q (w 0x14c45c385310bee 0x8165468047015e 0x18dc06383351969 0x12fc1df8a690116) (w 0x222e09c87d48117 0x17dc49584b10116 0x22e546820505ae 0x14c448a833518f5)))) (q (q (q (w 0x2a5c40e4205832e 0x31c61a83b708e6 0x12c42fb8531040a 0x33f419a878a840b) (w 0x12c43978119196a 0x81416b81350ee2 0x2a45cc87dd0ee2 0x22e0458047015e)) (q (w 0x287c61682031739 0x1ca422d81151282 0x4e409b83210962 0x14bc346819d1256) (w 0x11c045888b0152 0xcb42588d0c8117 0x2bc04585f70ee2 0x144a08cc7dd008e))) (q (q (w 0x6744cf420387a6 0x17dc2978d0d0d1a 0x81409b8c4c840b 0x14bc10142058ece) (w 0x181c23986450ade 0x173431b85d30bba 0x12fc102832d0962 0x2bc05485f70232)) (q (w 0x204208cc08b008e 0x198408c420395e6 0x4665be808b8116 0x12c431b83bf14d1) (w 0x1b3c0968765065a 0x4641b986610f8a 0x13e404585f70f76 0x185423289228117))))) (q (q (q (q (w 0x31843f941198962 0x10a442b42058a62 0x318423f889d0a3e 0x1a9c0fa87f3097e) (w 0x19a433882850dae 0x8143d1817f09ee 0xaac1a6834b0ff2 0x13e42f68b671642)) (q (w 0x99c15087d701a2 0xcd60688b56840b 0x2ac1028b210ff9 0x1472102c0d10162) (w 0x1ef41a383d38a5e 0x8160458047040a 0x11cc4a083b70e35 0x1dc419684b10bee))) (q (q (w 0x2f94020845d1206 0x1f5c0d58a9f0066 0x99c06882ab0542 0xa36bcb67069a) (w 0x1ddc3b181510296 0x1f5c17a832d050a 0x3052001c2670542 0xe4a3c5c38f0496)) (q (w 0xcfc1a6834b0006 0x17b436b82d316ce 0x22c15080a909f2 0x11c05580b1015e) (w 0x80a001c2050cc2 0x173431b85d30c2a 0x1dec19684b1028a 0x2bc33080030bee)))) (q (q (q (w 0x2992001c205008e 0x516068880b19ba 0x80e2988c610f89 0x173619684b10f15) (w 0x173436bc12d0ec9 0x4dc5a58725067e 0x1f141b980a90d9e 0x814001820305a6)) (q (w 0x11c27c808b0542 0x184c347895c8007 0x2bc3b8883f0117 0x80e0018bbd008e) (w 0x8165f2821b153d 0x20022e6c3b108e5 0x253c101868f8272 0x272468346cf8006))) (q (q (w 0x1dfc25886cf0cc2 0x11c0578003129e 0x3442367c2a10bee 0x4e409b880114a2) (w 0x80e10180030c3e 0xcfc5b3808b0ecd 0x2bc101865b03d6 0x2f52101c6cf008e)) (q (w 0x2d3426484cb095a 0x196c0f58af91562 0x17dc367c6010c26 0x80e10180030fa6) (w 0x130c3c5c45f08f5 0x215e1018750903b 0x1d2c332867f0169 0x5240a88cde8ccb)))))))))) (q (q (q (q (q (w 0x34e23080d2922b 0x1d2460a813b0e39 0x17dc25883bf0cc2 0xefe297868d033a) (w 0xc0c67485c50509 0x12b464a8b46929f 0x6cc6868237094e 0x17dc3308c97133e)) (q (w 0x1d143a189150a5e 0x2cc056894e94cb 0x14bc05483bf0e7e 0x17b46628743122a) (w 0x5e40ce8a650e92 0x11c662852f0d1a 0x11e10187450eb6 0x16bc28b83d71821))) (q (q (w 0xa1448985810292 0xbd4195831b133e 0x1d6c2f6825f0ad6 0xe4a1dfc6610a5e) (w 0xb4c48a828505ea 0x1d2433083bf0e86 0x14bc218833f068e 0x215c023874704ce)) (q (w 0x1d143ad85ed0ebe 0x118423d40478406 0x23da1dfc66517a2 0x32221ebc34d02f6) (w 0x10c630085f70cba 0x12ac2b5c1330e7d 0x17dc3a884310e92 0x10c602386010406)))) (q (q (q (w 0x33ca255c0790111 0x3544ec48578606 0xcf619e8b909227 0x18cc419854f02a2) (w 0x2a44d649159596 0x253e2fb82b90fb2 0x153c2ae8c871065 0x27663548a7a935b)) (q (w 0x18e430b85651875 0x2cc33846178c6e 0x2e4217dc2fb015a 0x180c6804a6584ce) (w 0x29ee1818b9094d3 0x2a36141826b1431 0x103450182f5050a 0x5443c283e10a9e))) (q (q (w 0x324a501c5ed117a 0x1ec44443ff87fe 0x269e13389a69113 0x208431b80f7066d) (w 0x27542eb84a7092a 0x25742fb8b030ca6 0x184c5568c1d17ea 0x25760a88784866f)) (q (w 0x2ac62fb84b10c2d 0x17962eb85e5057d 0xcb45bec12d0efd 0x2e745588b7c973b) (w 0x4b45a34bd18ebe 0x2fd42648c2117b7 0x2f961b18b03133e 0x129c5edcbdb18fd))))) (q (q (w 0x17dc5f28887910e 0xd8c5818aad15c6 0x304606889a697cb 0x244622e85c11221) (w 0x345c08e88dd0249 0xf6c2d748dd80f6 0xe421edc53b08e6 0x2fd2610c25f059e)) (q (w 0xc6c5ea81ef0992 0xd8c58183270656 0x17dc5568b03110e 0x1d7a443c36315c6) (w 0x2894616c73d026e 0xa5a61dc7d3064e 0x626c2cf02ba 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,9335092931775525740569),(3,9076653871010986516646),(5,19949194611137382822494212),(7,119860593524869),(8,119860593524871),(9,119860593524883),(10,702641815212294172),(12,468400752277233669),(17,62871669684270893469147278),(20,990895282651873413),(26,3837314625581896466439),(35,1144053409076641879),(40,7305658333200229924999),(49,7084310912915574169664),(58,544755279439118144216222531716),(59,126458804101254),(69,1153061709319823517),(91,468430992672219143),(105,51682885427219),(107,17281728717877912497238694598273024004),(110,100065692762249),(119,1769964135472398363),(137,999912929481638033),(140,139103120875677),(160,617050326306177060),(161,1153061707910340784),(162,314467601055266492132563820548),(163,9076843046387410346119),(172,10773132750418941878293),(173,262473513614020486333089488900),(196,10846928735012546469894),(197,10847144907794660253702),(198,10847144912193109417990),(200,8560118008751278063751),(214,287221736446443472858439368745),(221,8707894634869595381927),(224,572025879938302012),(228,140754468380829),(236,119990389124779569299734578),(238,8781695141208258961583),(239,9224227824150620070045),(241,1806001728584532012),(243,73752887558569537844977832),(244,9408979023550479843517),(245,140204712976574),(246,32947139744644019507281964),(247,12483674284),(257,1139537711398051865),(258,138849662721518068680408353185193921757188),(270,30239925592079),(272,1153060605781270697),(276,105015844151468),(279,1040432681274720431),(285,3837377666631099293704),(297,779215654804922503),(311,47832447107091),(312,163425616602537183589726994436),(321,32988905898004),(325,1153060608197492924),(330,846777897163456660),(335,77380587534764394476380328),(346,9113538349759926034565),(348,633901772789241148365995319316),(349,544992186539229222),(350,855785096552431766),(354,828761848849604741),(368,4280086022948169146423),(369,262462330902642123870004674578),(375,9076897086833086128283),(376,12950091770787864870978),(381,262463237855265752723526688774),(393,8412530502476195242009),(394,307041168638452088749129244700),(395,1031430430090764457),(400,139100905914525),(407,103915996954781),(408,1148557006153965749),(410,4685909891719199383577),(411,77380661434330130645680192),(412,1135012671898681500),(414,287234733948715482647170981924),(425,106115691372716),(427,140200686117036),(434,12819292332),(435,1148553160883421371),(438,633902378470203568684721938600),(448,12282208403),(450,3210048751038498021398),(453,391851654179504153),(461,80273342496835),(465,544996034964398118),(466,108311694327940),(467,109411205955716),(468,116008275722372),(469,124804368744580),(471,178125984538628),(476,1044961022799421573),(477,125908712800453),(479,232759023514602583811332030468),(483,1468220762757849094),(484,1468229558850871302),(488,126457663250566),(489,8522967767039405907993),(491,571987392802971689),(493,633899053370752279592310218900),(496,4464575992130506661895),(500,184724061036560),(503,15053020595190753755202),(505,112709740839044),(506,42540427918933106160482617329886527656),(507,113809252466820),(509,4501528025423814213651),(510,120406322233476),(511,9445881522748867272897),(512,106115154387079),(515,563007134804615245),(521,1153052362061488304),(522,633901773195596497977275023376),(535,38387453479846891496267846),(536,139103724535895),(537,77380034150470326601253037),(539,517521505343009488080813138062),(561,27204004155144888637243396),(579,4280086028997496553522),(580,1801492083522560018),(597,936828446482432135),(601,869264005636980760),(620,544992186538844167),(623,37782953708079925550268453),(629,139100570427549),(632,1062977070777794724),(635,21103644531929143198848045331077283846),(646,4058752127206894723113),(647,991299),(648,131404995559591),(651,1071984270166769830),(653,495452590638030889),(654,70126220505415531538866201),(670,15089936610131060293671),(675,609136019684333933426464112808),(676,5922750837791199965689772211765252),(677,17613609726801645310645872814238875652),(678,572008833883758630),(684,1639370194458083372),(685,110016824841387825380556841),(689,9445872504002324308144),(691,77380661366798127675728055),(692,76473782494107423305220253),(693,85768417058840),(694,1135037413527748780),(700,1648378493358686254),(701,1648386740299874350),(709,9408884439714383716527),(711,1148555360443424943),(712,1144045712428351662),(731,373834506756661273),(742,1098999269451997332),(743,70126147096801536703266948),(754,950363987329343654),(761,454892702778335252),(762,38387896237737305700835372),(764,9334881263145949929620),(779,9445872510600199282876),(784,9076667383459068944534),(785,1148555359436914878),(794,633901773896676347322996031664),(796,1153060608667254972),(798,3837386676579804168214),(810,1153061708313116862),(811,125355601207437),(818,1033125766064871882756),(819,869298094525046960),(820,1769950938648330244),(821,1787965337157812228),(822,77380550686333686760472748),(823,1751958533056086060),(824,1823994134176776196),(825,1842008532686258180),(826,7748447747163028619411),(830,3285261),(832,3837386691973973729321),(833,1130537661654139028),(834,3219739),(837,3350817),(838,70126220757660545743331415),(839,1144019866924883993),(841,3186983),(843,3252519),(844,3285287),(845,1159778962943571521339096167319894144535543812),(846,3350823),(847,1769972931565568044),(848,38387232159450402621153321),(849,1783483730447679532),(850,14352044320389790793794),(851,1819512527466643500),(852,1842030525603495980),(855,3285297),(857,3350833),(858,14499618272979467206722),(859,12876304794493026664514),(860,140200686092433),(861,307041168638452088749330645020),(862,9408947493957323702462),(863,5839020087),(868,3350847),(869,1153060608197230779),(871,9408979022453518270516),(872,1012666085185398941849200246788),(874,262470492332655769768214151186),(875,810733701343641625),(876,3252551),(877,3318087),(879,14942340130748496445506),(880,1787978535861379090),(881,14610298737421724516418),(882,9002857885317668872340),(883,1153061705090981983),(884,3219821),(885,32039854998555396720312336),(887,563013732343963701),(888,3318109),(889,80273342496875),(890,756685010740740136),(891,262472305979671133941301526556),(893,1026900988382969956),(895,67626274054214),(896,864771401797632064),(897,1134987379439861884),(899,1143994578694602878),(902,80273342496854),(905,819735405523927094),(907,1035908187637710950),(908,80273342496792),(909,80273342496864),(912,11745435793),(917,657604719426961424),(923,2150158270771006118243477641109550),(928,1108012514275614889),(934,810728206269186100),(940,299612320325443395514253123604),(944,15053034108739421585474),(950,9445872477612233072813),(956,563013729055580196),(960,73751411801025943365296276),(961,3984965149812410720297),(962,544994935452770340),(963,549505679489425461),(964,125908847050900),(965,51683154124822),(966,572025878662783005),(967,8117432152838212714560),(968,140203236368577),(969,828761849185288349),(970,633901773084911518939671339176),(971,140200686059701),(972,140200686051497),(973,3984965149811403989012),(974,9445872513896452366510),(979,563007134804353069),(982,1035953269896061033),(985,262474118076930293647676858374),(992,1035920281392980064),(998,14905541226988472623148),(1003,1491011),(1004,3837377668281373466665),(1010,69821701654246734462115865),(1015,1134992872366907445),(1021,468430991934283783),(1026,19275956037725488262696618093675855876),(1028,19275956037725488262696618095085256710),(1029,423386197419933718),(1030,604183654732200676539210301577),(1031,1148517422460141725),(1032,119860593524856),(1033,468430992672546863),(1034,8560329705973257527462),(1036,80273342496888),(1038,69825095983126),(1040,1153061709319733421),(1045,391851654649405465),(1052,2353021988747794063949504964796454),(1058,4706083583113257583045430704406660),(1063,391835709247488007),(1067,2150185501824687050840972848168966),(1069,572025878461669447),(1071,572025877991931983),(1075,463924093772251215),(1076,1148524020133961878),(1077,69827377741886),(1078,779213455781740692),(1079,69825297276990),(1080,572017629976780822),(1081,51682885394454),(1082,34088551882774),(1083,1153061709319864540),(1084,572025879938170940),(1085,846776246285262988),(1086,1044961022799282309),(1087,4279914870218672021529),(1088,9334935305786890158132),(1089,12953575596),(1090,495453140528439366),(1091,9445881522745443622964),(1092,9408695258289840373905),(1093,864791190523265049),(1094,106115557138606),(1095,1148557009576755388),(1096,1148557007965921461),(1097,1148517422661345425),(1098,544968543952085012),(1099,1148519072331612310),(1100,16980435173),(1101,833201119059836952),(1102,572017632124526614),(1103,9445602264933595545769),(1104,9445881522748867313852),(1105,572024229194113079),(1106,1035953266741813344),(1107,544965795038658580),(1108,1153060608666992819),(1109,262470492037476332793191841836),(1110,1148557008570138820),(1111,140203773083820),(1112,1098981675520925843),(1113,869294245227503764),(1114,1153060609606779068),(1115,75324599894032),(1116,869295895434567815),(1117,4464566959640202780692),(1118,4464575992129231691817),(1119,2150190453584585897409895756611588),(1120,8449491592453157101716),(1121,9334921801040758481065),(1122,7010591510958125162646),(1123,140200551833772),(1124,8449599681043237249172),(1125,1031430429688012936),(1126,463926291520200745),(1127,69825498669118),(1128,1144045712428294318),(1129,1148553159809441949),(1130,572008835561537558),(1131,869295894495019144),(1132,77077581316609641717039261),(1133,119688342114800850189107244),(1134,76773800101006713975611528),(1135,127558718603428),(1136,9408843893572164288564),(1137,13540387581146570522690),(1138,274854729019115366590001463342),(1139,9445881522749001547998),(1140,70126183976778884971634824),(1141,139100905971886),(1142,1067421839351775292),(1143,981897982156251301),(1144,522450545815232548),(1145,4538421519069932724260),(1146,572010484829143110),(1147,34088551882790),(1148,75566866777478066511241399),(1149,3837377660034230853670),(1150,73751264213560905203613829),(1151,1153027620231053373),(1152,140204578291884),(1153,4685909891719534927897),(1154,1153027619828400285),(1155,851249057237991516),(1156,77380661434362016550002862),(1157,4612235521359776161861),(1158,76473560962021411851190441),(1159,4949479939901214698630587385962646),(1160,604181235552103099311567036452),(1161,391843407506776071),(1162,348491185633614266698265244326222664998953),(1163,4949482416688578096552797654696052),(1164,468430989786751023),(1165,9408965512754617892927),(1166,544968543817842708),(1167,178128199131145),(1168,7084401004151520624668),(1169,9224371956933029675165),(1170,1148538865957093533),(1171,9002839869819446468756),(1172,626467786025539745885078233245),(1173,105563586043929),(1174,69825297104947),(1175,70126220757662196286144644),(1176,9408965512754617868478),(1177,648565628093014025),(1178,9224227824150620070042),(1179,9445881522749001547966),(1180,30240126844950),(1181,77380587570812985120686244),(1182,47833453846550),(1183,572025879535558743),(1184,120958896808083),(1185,7674638263315883761806),(1186,563013731270230067),(1187,4612208486565724725268),(1188,936843839980814476),(1189,1144006670839177256),(1190,9224480056518695641235),(1191,5192923322693374210695048517296169),(1192,100615851262099),(1193,138553766912117),(1194,8523260544995784310824),(1195,990912327162503316),(1196,122055791108238),(1197,4058752127208035762198),(1198,4464598511229094764585),(1199,1148544913941913769),(1200,114360954527880),(1201,106115557081245),(1202,314470321470415540720478142508),(1203,4612235521360380043309),(1204,32039854985043497856811012),(1205,454892702778163205),(1206,9445602261634725052573),(1207,140750441906360),(1208,3837386660635610390535),(1209,1153027620096901265),(1210,8781505959783715618961),(1211,139101174431927),(1212,423386198426460181),(1213,572025880273715260),(1214,9224227824150620029085),(1215,9408708773487305965734),(1216,9076653869361651949734),(1217,846777897163235461),(1218,9076843046387409870919),(1219,990895284665163924),(1220,1153060609606852796),(1221,114361021636743),(1222,8449437547608159715461),(1223,1472738107891236910),(1224,9076626847213997645974),(1225,495453140528439334),(1226,8523251547150365376687),(1227,8523251547150365401238),(1228,9445872504002324045969),(1229,140203236270257),(1230,1099005867797004493),(1231,139101174472878),(1232,9445881518900173586611),(1233,69827377872958),(1234,1153061707239055532),(1235,463901001746030614),(1236,9445881521099733975212),(1237,797194311400980488),(1238,626469293013327639221933350953),(1239,9002857885867424759941),(1240,4949472510446926192153639414636692),(1241,4612172464368527310884),(1242,9445881522749001416894),(1243,571979379951634296806367043639),(1244,106115355779217),(1245,14647012062339038109700),(1246,869295894963937341),(1247,47833453633555),(1248,8523251547150365376678),(1249,21103644601263457654040081686669410348),(1250,1153061709319749815),(1251,76473561164703735578198173),(1252,106115690905654),(1253,34088551653395),(1254,9002880406064719110308),(1255,3505273226209220026406),(1256,936862533758886028),(1257,140203236565190),(1258,981897982156210240),(1259,69822679752751),(1260,33551602663459632861003820),(1261,1144034165945630846),(1262,936845490053587077),(1263,1148557008100139191),(1264,1153061705292939440),(1265,8043699247228908609669),(1266,572013783364001814),(1267,33539064520742),(1268,869298094457921712),(1269,391843405828882440),(1270,138546250604604),(1271,262462633392378466706752110620),(1272,1148553159809441964),(1273,38085074315869460290191404),(1274,1153027620096835647),(1275,68727262240860),(1276,53836086856229600729910086411296735257),(1277,563013731270230075),(1278,563013731270221853),(1279,7674638254519052542072),(1280,69827176046639),(1281,42374274419446991628064080839970299945),(1282,1139538262027108497),(1283,4685864843627626668057),(1284,1153051260939010159),(1285,73751559392992931148497044),(1286,37480722203628425615786028),(1287,77380624270623805621502078),(1288,140200686092464),(1289,32038895664264827462058000),(1290,35062833733974056664997893),(1291,4575283464424686755886),(1292,342311506240749574),(1293,106115154485405),(1294,70126220793698691430146184),(1295,990895282651799685),(1296,138546250604636),(1297,522476387627212836),(1298,1153027620231151761),(1299,30239858483222),(1300,247725470584791078),(1301,1026940575633997924),(1302,4280131070491999150116),(1303,77078245471472032650027186),(1304,869298644079050780),(1305,1139516820879220884),(1306,9445881511203122577584),(1307,4280131071041889673284),(1308,1139516820879220900),(1309,423386199231766547),(1310,77380661164111953577566384),(1311,1157525168114368566),(1312,4280113054993441464356),(1313,141295566217280),(1314,9371972902526926135401),(1315,109413554888838),(1316,8523702366),(1317,69825297104955),(1318,69825297129531),(1319,2576128493479902852715309802094598),(1320,141295700901952),(1321,901258132033147823810859728940),(1322,468430992873545735),(1323,1044943978355630216),(1324,990907380098572422),(1325,74357461157846294518423702),(1326,31434395847454166983286789),(1327,423386197419933721),(1328,9297861653862831333392),(1329,3837377657284981891077),(1330,454896551404675113),(1331,981897982155816976),(1332,9445881522746383933623),(1333,572007736318550042),(1334,1144020420103487504),(1335,69826370846779),(1336,113811265822860),(1337,995374690807808016),(1338,1148557008100360373),(1339,9445872510600199241902),(1340,269902968788186869195566759980),(1341,3726535066005522423837),(1342,69826371084375),(1343,14905446628855839596585),(1344,1044962122311065775),(1345,4058752127205888016406),(1346,119860593524822),(1347,936854835097092232),(1348,9445602263833748349104),(1349,3763487110841554223108),(1350,22972136493605244360753158),(1351,14631444600),(1352,75869098218849482701185192),(1353,113809185407112),(1354,2576128491667288936085707345477676),(1355,124809335308436),(1356,144296838723706290810476723457673614475268),(1357,2576128490155799620174094440783916),(1358,119688342092277903713206338),(1359,252559716987521837668862312452),(1360,12953534641),(1361,99515802632220),(1362,4949472500775113761823840569344148),(1363,8486529194685113376822),(1364,69827377872990),(1365,8117490733720443977873),(1366,140754603188429),(1367,114360954527884),(1368,1153060605781311645),(1369,1044925280349356118),(1370,1468220762757849127),(1371,463901001544548359),(1372,262463237744553761983627837444),(1373,468430992672694351),(1374,515041091276020755919761637440),(1375,74356059178275094828277929),(1376,572024229798355023),(1377,563017030878896181),(1378,122601385639958),(1379,9445881522748464226476),(1380,122601385640006),(1381,1153060609606852828),(1382,1044961020786016365),(1383,9445777926760882086064),(1384,4280113054993776877613),(1385,1652857348336697348),(1386,604183654732200676539210301572),(1387,7674638263315883761800),(1388,1098999270055903380),(1389,9003056068993060610221),(1390,1099008066954502308),(1391,9445872482560504528992),(1392,7121298999747664085137),(1393,140204712665245),(1394,1035925232349929606),(1395,8449437547608159789189),(1396,391858252256043033),(1397,1071984268623061157),(1398,75566940623003906559590578),(1399,1153061707239112879),(1400,19948751844240868136501252),(1401,135255434215631),(1402,1148545463832297679),(1403,19275834343267866352692088810019897350),(1404,1153061709118496990),(1405,69825498636355),(1406,139101174423721),(1407,1153060608667033757),(1408,262460819745340580137078677510),(1409,140754602811582),(1410,1139548160517439645),(1411,119860593524832),(1412,140204713099439),(1413,1076417492459208774),(1414,4686035998007800373303),(1415,9076901570639759335590),(1416,9445804950007913455761),(1417,562982942461566996),(1418,4501528025423478710325),(1419,262470492037476332790507159556),(1420,9445795942808658911401),(1421,1040457421158785193),(1422,571992890830938160),(1423,1153061706366836926),(1424,571992890495377430),(1425,4612208471721847963684),(1426,923334691171475592),(1427,9445795942808726134960),(1428,4464382312055480492057),(1429,140204712960220),(1430,1648386740299874343),(1431,1148545463832068262),(1432,1040432131384615062),(1433,1031424932129874068),(1434,572013781216305199),(1435,98967322140813),(1436,887308094182588581),(1437,1148518522240155798),(1438,8523538499),(1439,8560118009301034123397),(1440,1139514621720789020),(1441,727940178971584252433408524294),(1442,1040457421293019305),(1443,119860593524760),(1444,423386197889835030),(1445,423386197889835033),(1446,77380587633871626241040558),(1447,563017029805056045),(1448,8707908163811694452869),(1449,563000534513369133),(1450,391858251249369095),(1451,4685909891719199383574),(1452,906210496653136089734894305340),(1453,9408965508355497320620),(1454,100617462030469),(1455,604178215008585621648817725500),(1456,828761849185247365),(1457,990907379897245829),(1458,391847256133091353),(1459,391847256133115929),(1460,1112492474403037348),(1461,572025878663061566),(1462,140203236565158),(1463,463904850170945558),(1464,69821701654252233496731703),(1465,32040297760945562395926534),(1466,1112492474403037317),(1467,21104030009139818081447655068085469228),(1468,9445881521099197178046),(1469,4464575966839121977352),(1470,1144000075715584025),(1471,3800452665381587591193),(1472,2804215876716876439558),(1473,572025880273846364),(1474,77380587539282838314983444),(1475,70126220757662195010773079),(1476,609136019573626447386241253544),(1477,572010485164728400),(1478,4685972946511357853718),(1479,727940178934492589958258294790),(1480,454896551270432809),(1481,3837138962656105013265),(1482,144296838723706290810587421937615168020501),(1483,810742502202318997),(1484,141304223498304),(1485,14462814842529937571886),(1486,76776124467328890014801945),(1487,563013732344012859),(1488,4095641094161963606038),(1489,4685936904520669257750),(1490,292763115253374996),(1491,3726535066004918345748),(1492,454899300049461268),(1493,74357498236005667501957255),(1494,9261094287949012394078),(1495,74356059178275094828253334),(1496,574473998380395573308752715798),(1497,140203236311206),(1498,123315119627687931564097602),(1499,69825297096763),(1500,9334903781686459678748),(1501,139103590449316),(1502,141304223744096),(1503,563013732344234035),(1504,77380661434346623453364278),(1505,1153061709118496958),(1506,9445881521098123124919),(1507,9445872502353862099113),(1508,9113790580479540109508),(1509,1099008066954502340),(1510,6641575533349660557364),(1511,98530332310453589293457414),(1512,9445877019145816490081),(1513,869296445055221784),(1514,981897982156111924),(1515,855785096552431751),(1516,981897982156128310),(1517,76472712533403857077895265),(1518,1135026966690889852),(1519,1148557007965823133),(1520,9408875428115539132518),(1521,124809335333012),(1522,1153061709319512161),(1523,1148549309572448413),(1524,1148539963723554973),(1525,9003056068993060544676),(1526,1099004218327802025),(1527,125907236135081),(1528,869298094524956841),(1529,981897982156013608),(1530,140754602934447),(1531,1044962122512277637),(1532,17114325164),(1533,9408839381174900383916),(1534,727940178971584252433408524311),(1535,59243416400319521383055493),(1536,563009333223759925),(1537,4612208486565724725284),(1538,2150098845719558045365482201071620),(1539,1139536612960837796),(1540,4280113056093489889316),(1541,1153061707239112815),(1542,792729751416569992),(1543,12483698857),(1544,3800421122591875735577),(1545,95669055627419),(1546,9335043388883103547537),(1547,1031427681043259561),(1548,567521727064997912),(1549,9224475523229704216733),(1550,1148540514217754688),(1551,9445881513400602067119),(1552,9445602264933595521193),(1553,815233455163146264),(1554,140202699489376),(1555,454899300049502253),(1556,1148557008704037033),(1557,8117414164831203991700),(1558,139647641436257),(1559,10847144917140509089798),(1560,8523251547150365376681),(1561,855785096552456327),(1562,100615448461408),(1563,4280135550448905371693),(1564,572024227247915055),(1565,633902076238582030188122218548),(1566,633901773232431431082866827433),(1567,269902967459890680502558244892),(1568,2251617368972795316747496375877660),(1569,9076667382909313130665),(1570,58337460022479933414908054),(1571,9076843046387410395302),(1572,9445795929614452129967),(1573,1153061708313092286),(1574,73751596286481079238762665),(1575,999903581418184846),(1576,1143993478645817369),(1577,172884213794315999365151217887529065201710),(1578,9334903780586948034588),(1579,572024227046481959),(1580,8781695123062088728678),(1581,1148549311250399352),(1582,15369609380),(1583,9445872510600199127197),(1584,70126220505421030774726681),(1585,129757741392005),(1586,1112516666678870180),(1587,1135007721545826428),(1588,38085074315869460290175015),(1589,171519926963825246001728762837231802195990),(1590,1044949475913162761),(1591,1153027620096901183),(1592,262474421489161483201370275844),(1593,17614360195764928077432756408097587204),(1594,936862533758886024),(1595,633901773675207332047558770857),(1596,74357498236005666696560806),(1597,8560329682332012560534),(1598,307041168638461097597651427356),(1599,1139532215585308700),(1600,70126183976778884971831441),(1601,1148540514217672758),(1603,35062833733974060490465321),(1605,103907405889556),(1606,15503843494),(1607,1153061709319823553),(1608,1148557009107083447),(1612,1153060608197271740),(1613,1026913082138239072),(1614,1026913082138239000),(1615,8412526037911579992116),(1616,9335092938926110187689),(1617,105561170124825),(1618,77380624540842532847730788),(1619,9445872502352050094257),(1620,131407143190700),(1621,1076487319165960318),(1622,1153049061848645807),(1623,100059920646169),(1624,9408843893572164190248),(1625,1148557005885464733),(1627,9445881522746182525024),(1628,1416255228738555616688877610365054853151080454),(1629,7084410015749225414812),(1630,4279914870218672152617),(1631,418872699906048006),(1632,563017031751532604),(1633,8560226112736332939399),(1634,8523220013702877814871),(1635,77380661434358720095813789),(1636,9335151509363719110844),(1637,140204712976565),(1638,9224358429639392583858),(1639,999919526551462038),(1640,4279883343371408932869),(1641,10469777473),(1642,8560226107788530868359),(1643,1035953266741813272),(1644,1035920281392979992),(1645,9371981909726180876393),(1648,1022421581367271574),(1649,9371981942711529709673),(1650,8486529193585601749044),(1651,522450546083667988),(1653,9371770231199187894398),(1654,124809201172684),(1655,33551602663466231138934790),(1656,983105),(1658,423386199231766535),(1659,10847144912193109417993),(1660,1139532206121910297),(1661,1139532215585407016),(1663,127005875118215),(1665,4464598510126361813012),(1666,423386197420032007),(1669,98960409002009),(1671,4095636590559383044100),(1672,77380624540863423904202768),(1673,1157564203729944616),(1674,15504023716),(1675,7637807827212045525128),(1677,936862533759082641),(1678,6641535013599545688116)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2727046,get4 s2727046 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2727046 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x273c30f8b7f0965 0x31343dc81810576 0xd541af879d0bbe 0x17dc61d833f1106) (w 0xc9c65287d3064e 0x177c62643558fa6 0xb3c61086351106 0x3442259c32704be)) (q (w 0xd5442a875f026e 0x329c0ba4355910e 0xda458145df8eda 0x177a1b4c79d13aa) (w 0x28e41398a89135e 0x177e19384b30592 0x7a6195835703d1 0x16b231acb670e25))) (q (q (w 0x1db621a85650402 0x1e7630983711699 0x23d24e7c54f1459 0x8545094a398b8a) (w 0x2f1c30a83ba842b 0x257441a46159596 0x1f1441d87ab1066 0x253c2ee89149513)) (q (w 0xeb43c149158bee 0x18e42ee854f08e6 0x245417a86398c6e 0x24562fb82b90152) (w 0x253e14180af0ea1 0x103450680fb14d5 0x201c41a8a89117a 0x20cc0a8894f0616)))) (q (q (q (w 0xc2e3e2883b0f56 0xf5c453891305f5 0x113c2d642fb84ce 0x14d41fa4a0d8b0e) (w 0x2c1a1fac32b0aba 0xfd425384ad141a 0x17dc18d899f1542 0xfd626e8adf0aba)) (q (w 0x17dc23980a91709 0x13d45cb8472941b 0x267c5508c489513 0x2ab465b4b4d8636) (w 0x2b1c3b688e6970b 0x1d423b6c5830c06 0x160c32a84b716fe 0xdb441a8b070fba))) (q (q (w 0x224419883ff094e 0xcc655687ab0bee 0x1dc41b6c12b0ea1 0x1fcc5e3c1c911cf) (w 0x220c51243318662 0x2b7a61dc1290e5e 0x2fd256fc4dd064e 0x267c53b4c498996)) (q (w 0x8c41db884494ef 0x11cc1ed83df07ba 0x1c84397423183ca 0x2ac21edca770252) (w 0xf6c3b883dd865a 0x2c0a1edc5f70ea2 0x27d45b343df86c6 0x2c242eb8230908b))))) (q (q (q (q (w 0x2bc3b88c5f0492 0x20ec3a8891d0152 0x17dc309863705ea 0x2e143ee87c504ce) (w 0x247609587708463 0x1fcc3a882310392 0x27d609587f28463 0x2ac625384ad160d)) (q (w 0x1a5c38846158c2a 0xe2e0c0838a9613 0xa845b382d318dd 0x2c5e22f8b16970b) (w 0x175c22e8ac51369 0x225419f80a908e6 0x2b1606885f716ce 0x20ac4ad833f1815))) (q (q (w 0x63c4cf4c0b81a2 0x28f61668a3c98df 0x34460584b708fd 0x20e60c088389817) (w 0x1a9a03fc07f088d 0x2a345c84c858696 0xcc43e24c8985ea 0x324e19f86e68663)) (q (w 0x10342a78c891141 0x5441f088bd0f0a 0x132c2648a2a9913 0x18dc2588774992b) (w 0x1ebc5c882f50606 0x29ec5f94c978bee 0x132c264879d18fe 0x325c57c81eb0116)))) (q (q (q (w 0x29ee55686130bee 0x29ec4208c9515f1 0x2106556861304ce 0x29fc53dc0350ce1) (w 0x1714134826b0042 0x288c5c887d90506 0x29fe2f6852702a2 0x29d25f0c4cb17c1)) (q (w 0x288c41c4c958992 0x1aec00c4c9782a2 0xbec5db80d30cca 0x244c35f84bf07ae) (w 0x2df43af42fb84ce 0x215235dc80115fe 0x12c431c4ca5808e 0x2a417a83030efe))) (q (q (w 0x1ee452288bb1722 0x2c0231cc2670bee 0x32de2e28cb5984e 0x1f4c1aa85df0fd5) (w 0x8a1aac5f71002 0x1d5266ec1e5049e 0x8a66fc775025a 0x98c03e85ad0aca)) (q (w 0x33a65a3871d0afe 0x2f4c679c12d0ecd 0x1d8a14fc29f0592 0x1e8c3a1812d07ba) (w 0x33f6096874297a7 0x18dc258843119bd 0x1dfa680c5f70c26 0x3f4680880107ba)))))) (q (q (q (q (q (w 0x1fda680c2f51176 0x34045c84d0797ca 0x54451182671072 0xcf2511c5eb0a4e) (w 0x18dc43b82f50a9e 0xcf630981510bee 0x7ac2be85670fa9 0x1124683852f07fe)) (q (w 0x322419e849709a6 0x7ae2f585270bee 0x4dc4e48a6d0729 0x7ac400875f173a) (w 0x2f044ef87e083d7 0xffe3098c8915f2 0xffc65289cf0d75 0x54451181eb096e))) (q (q (w 0x1ef20f5c5eb0bee 0x2f4c0f58355110e 0x224460e8a7483d7 0x2fd41b443ff955a) (w 0x184c1ff84a7183a 0xda613f8887155a 0x7ae0f5827f06aa 0xbec0018b850fed)) (q (w 0x20e445d8b9105ea 0x149c524861f04ce 0x54413f84bf0bd6 0x18cc054868285f7) (w 0x29f21aac5f70572 0x1c7437582631412 0xffe2248131025a 0x4dc5a68a2514e5)))) (q (q (q (w 0x1d9c39f8c7f06b6 0x134c2248abb07fe 0x153c2068355092e 0x135c45e8a2d075a) (w 0x187c1ee804719be 0x149c5248afb0c7e 0x12fc0a8827f0bd6 0x11ec06f874886ab)) (q (w 0x17dc15c80a91222 0xae60a885270bd6 0x12c41ffc92b0e91 0x12fc17d83550572) (w 0x11c5bf87c88573 0xcfc2a642fb8e8a 0x1c7466f8a250302 0xd5639f813119d2))) (q (q (w 0x4b409b841519bd 0x134c224835516fe 0x185c24b84a7095a 0x17dc17d81c9064e) (w 0xffa17dc4bf0c7e 0xbec1aac7bd0392 0x1b5a17dcbd30572 0xa7a20ac74507ba)) (q (w 0x2f4c15c84150392 0x2f4c15c835505f6 0x4b43a941eb83d6 0x7ac3fa83dd0ee6) (w 0xcc4501883483d7 0x20cc3d585f7191e 0x1dc420f830a853f 0x10c424b84b11562))))) (q (q (q (q (w 0x1eac30f827f122a 0x20fc41985eb1936 0xae60f587f3053e 0x16b419f856f10e1) (w 0x9642b2845b144a 0x3440948c3b0e5e 0x1dc43a885df0fba 0xae43e281c9064e)) (q (w 0x1fcc14f883f0bee 0x4cc3b141eb83d6 0xeb4562429f8962 0x153c17a84e10e86) (w 0x325c14f88770c6e 0x184c420852109ae 0xa7e2f585f70c72 0xdbc4e28b031961))) (q (q (w 0xae63dc87a1155a 0x132c3bf89c50ecd 0xbee2588c7f0efe 0x4e417d833d0ebd) (w 0xa7c15c85270266 0x242214fc1eb0bd6 0xae63098b031892 0xae45f98cfb1929)) (q (w 0xc2e3dc879f155a 0x146c5ea856f1895 0x1b3c3ce87c91606 0xcc62fb87d3155a) (w 0xcc419ec1c919a5 0x1056099877e8663 0x1d92185c3310615 0xae463f43318266)))) (q (q (q (w 0xcc420a84b10266 0x271215cc30b0962 0xcf43dd876d11c2 0x2ab430985f70c6e) (w 0xc2c09982fa8617 0x1f4c0e4841485f7 0x7ac14f82b905f6 0x10a44c783c8853f)) (q (w 0xa9c47a8505043e 0x354437864b125a 0x35625f8b57068e 0x29fa15cc1390e85) (w 0x641df42fb86f6 0x17cc527892c8033 0x23ec0dc80370032 0x544099813905f6))) (q (q (w 0x292457d82b90a4e 0x1d1200cc0d5097e 0x4e4099873f0392 0x660f5829f0032) (w 0x6414fc1390ea5 0xedc5b1401983d6 0x24545e387c485f7 0xc2c25888e68617)) (q (w 0x1eac4198c9b0bd6 0x2a2200cc1eb0032 0x17741958327076a 0x7ae565828b0bb6) (w 0x1e3a185c55d0bee 0x13742fb861f03d6 0x307445641eb8aba 0x1aec256846d17ca))))))) (q (q (q (q (q (q (w 0x32e20f5c1eb0aba 0x99c48980d30696 0x17741da8a0c8663 0xc2c1aa44159596) (w 0x292c27b430b882a 0x34c19882851226 0x2f6a198ca4904ce 0x12b425384b1169a)) (q (w 0x15bc65385ac86ab 0xd544c486070c8a 0x8a1aac4bf0aba 0xffa011c08d041a) (w 0x134c22484b106aa 0x7ac25f830b092e 0xa4c23941eb8032 0x8361da85f71276))) (q (q (w 0x1054185c1390e89 0x12c4669433d867a 0x7ae00c81eb067a 0x7ac00c8adf07e9) (w 0xd5612781ee867b 0x1f121fac4150031 0x2b2c2ee83f5041a 0x8360f580190aba)) (q (w 0x12c43b8836d0fe5 0x8360f5833d041a 0x33740f785351331 0x4bc397845300fa) (w 0x12c42568ab10ee2 0x1fcc10686cb0516 0x6600c81eb067a 0x7ae0dc8cf70365)))) (q (q (q (w 0x21cc06f802101ad 0x2e4414185c504d6 0x35e19887d902a2 0x83639f81310e39) (w 0xcc61cf83a108f1 0x199219ecb4118a9 0x4b460c439f81a6 0x187c3e981c90efe)) (q (w 0xe860c08a828393 0xfd615c8d130031 0xffe4ee898b0de9 0x129220ac4b117bd) (w 0x30c4d8446d8d6e 0x12c42fb833d0f7a 0x2eb458244a58ed2 0x1c043ea854f01b6))) (q (q (w 0x250450f8c970f0a 0xc16b82f50fee 0x129413f815101ae 0x1da425881370e52) (w 0x17ac2938749025a 0x290c52887f5097e 0xfd400c861f0cc2 0x2e4454687d88007)) (q (w 0xf0c44244a582a2 0x134c09d86ea895b 0x11b6001861f08da 0x1c540d9869d19ed) (w 0x17d42bc814d0476 0x54c138423b9146 0x14142e381b30132 0xddc06b823b09ae))))) (q (q (q (q (w 0x11ec23c803f06f2 0x217204cc3491146 0x135c2fa40d79492 0x102c270814d0b76) (w 0xa11dc40f1482 0xcc423682718266 0x11b600c865b01ae 0x183c467809914f9)) (q (w 0x117c09c875f149a 0x149c2f5800308da 0xcc400c865b07ea 0x30c19989b08133) (w 0x12b2198c4b10bee 0xcc402387550ae2 0x26409c875f0e7e 0xfd4293800306e6))) (q (q (w 0x11e00c865b04e2 0x1d1420484050f05 0x1cfc11d833109a6 0x11c1f381390ebe) (w 0x149c2f5800306e6 0x6432d827107ea 0x12fc09c875e808f 0xc00c865b008e)) (q (w 0x11c14f8002808f 0x191411185788007 0x2662de886f008f 0x11e423d803f16e5) (w 0x115c22889da8477 0xa7e330801884e3 0x15a431d8109155d 0xcce27685db152e)))) (q (q (q (w 0x1f542ae853508b6 0xfd625883b50bee 0x10c43de8c110fed 0xfd415082d509d6) (w 0x1d2409b892b0e52 0xfd6001829f0f46 0x14d422d83330e8d 0x15743af80d5076a)) (q (w 0x4ec38e85f70cb6 0x4e4099873f0962 0xe1fa80030032 0xa362f3828d0f11) (w 0x2f92199c0110751 0x7c33243f58cc2 0x4cc65d8336880b 0xa1400f866501f2))) (q (q (w 0x208431b82f5112a 0x99c2f6827f0bee 0x198458c44518c26 0x12b61a0869e88db) (w 0x1d245b3833f066d 0x18fc30f8a5117ca 0x2ac339433784fe 0x10543de44e18162)) (q (w 0x97438f45678ed2 0xd8c32e8ae3072a 0x4b409b833d0ace 0xc30f83371832) (w 0x196c66343378c7e 0x196c228433d896e 0x12c43aa87fb06e6 0x10c409981390e7e)))))) (q (q (q (q (q (w 0xcf4069833704fe 0x4cc09c873f0962 0x1cfa19ec3370bee 0x4e40998745082a) (w 0x12ca19bc337067a 0x267c502433d8cc2 0x14ec1ee820d0e42 0x10563a480030cc2)) (q (w 0x11464008a5117a1 0x141454580b10eb1 0x1142259c0410852 0x6ac30f84b3113a) (w 0x34423f80d30006 0x187c52881c888a3 0x264584818a8393 0x72444e84290a0a))) (q (q (w 0x11ec00181ab08a2 0x62e068847f0082 0x1f4c0e4c0c31165 0x62a259c8010efe) (w 0xcdc5a5880b0436 0x23a0c5c41501a2 0x1c1c02e807904e2 0x250408c825d143e)) (q (w 0x1dfc39e832d0962 0x62c25b84bf1002 0xc20a812d026e 0x26dc3aa405d866e) (w 0x21bc32584790a0a 0x1d7c25f83470a9a 0x4e402e83370006 0x25dc3a4405d80ba)))) (q (q (q (w 0x1d1c00181ab1136 0x13244da418b80ba 0x32cc3b68cbb168e 0x196c556888f1042) (w 0xf92138c6030bee 0x1d1a19bc539076a 0x15361b9805d04e2 0x159e0b283b5180d)) (q (w 0x15e62e084750a0d 0xa1c142801f077d 0x1cfc258854c8bbf 0x177a2a6c18b0266) (w 0x23541e285df86ee 0x3052307c87308fe 0x1c8422d83e508e2 0x12c41e0853b00d2))) (q (q (w 0x21bc05b85de88e3 0x177e30785c50b82 0x1d7c2ef847108f1 0x1d143aa85ed0a9a) (w 0x1c7402e80030862 0x62c099873f0276 0x153616584ea88e3 0x11c425f82710ebd)) (q (w 0x4cc39f84b10a9a 0xc3a3818b06e6 0x3c199418b80ba 0xcce19e87d484e3) (w 0xc9c46186611841 0x177e29c88de88e3 0x31da307c0d919d5 0x1c4c1298883147e))))) (q (q (q (q (w 0x1c9c2588a1f1282 0x187c3ea87671772 0x4e402e80030bee 0x1760c58137025a) (w 0x2af4129859f138d 0x30405d870100c6 0x9843908c1518be 0x2bf43b487290962)) (q (w 0x4b409c80030bee 0x17602e818b026e 0x12fc06884511015 0x1d1c06a875e80c7) (w 0x62e54b84ec81ab 0x1fd2129c65b06d1 0xc2fb8567067a 0x1fda1b4c05d0a42))) (q (q (w 0x13fc23f4451867a 0x14843fa44ff9016 0x18c66b45678fee 0x33942b383f519c6) (w 0x116c38f406380ba 0xfd6330846d15fe 0x1ca4130845b1901 0x4b409b83b507ea)) (q (w 0xc031855d082a 0x1142031c05d0a3e 0xc2fb806306d2 0x1d1c57f8cf280c7) (w 0x1f5451f8aa70aba 0x18e02e861f00c6 0x94c2598c610665 0x1054101812d04fe)))) (q (q (q (w 0x147c00185f700c6 0x12c4595406380ba 0x335c099873f01aa 0x356031805d0272) (w 0x2dc43a342538862 0x3541298ccb0ebe 0x18e00180630272 0x1740018afd0acd)) (q (w 0x31bc64c40d580c6 0xb343308353057e 0x12c4390856884a7 0x1d2409b892b0e52) (w 0x17542ed85e304a6 0x15741da8bef09da 0x147c00185f701aa 0x200206ac06300ba))) (q (q (w 0x147c2188471170e 0x18c06a8c2900ba 0x4e466b40d58006 0xb1a129c0d500ba) (w 0x178c2ea8ce1037a 0x18ec0548c8a8667 0xda62ed85f7152e 0xda42588cf90e7d)) (q (w 0x105606d83aa87eb 0x2a5c1b280bb0666 0x4cc1fa87650962 0x2fbc5dd84ed0292) (w 0x147c2fb83b518c6 0x157406a806300ba 0x73206ac00304a6 0xc7c4758c0f031e)))))))) (q (q (q (q (q (q (q (w 0x3541658165182e 0x17428f800304a6 0x94e21880d580c6 0xc7e59880db125d) (w 0xc7c05e87410bf1 0x94c5ae82cb0c0a 0x18c06a805d0a3e 0x15cc32340038006)) (q (w 0x1c14303866f0692 0xc043b8855b160a 0x129417a830305ee 0xf844d68a2d081a) (w 0x187c26b8151119a 0x1762f68003106e 0x12c43b88303129d 0x2eec276814906d2))) (q (q (w 0x20cc2ae83b50a6a 0x1eac2fb87c500ba 0xc00c8b99177a 0xed429a818a80bb) (w 0x30c19885f70aba 0x1d44330812b0ee2 0x18e00180191732 0x33e206ac3310ee1)) (q (w 0x1743a880630256 0x20d400c87c11732 0x119449240198006 0x18e06d82c680bb) (w 0x1f720c5c0030ea1 0x16c43188845187a 0xcf43e2853b089e 0x1fcc12f83db1562)))) (q (q (q (w 0x2e640c580190bee 0x9ac33442538006 0x19040c485c70d2a 0x31438c41899026) (w 0x12c44fa8770863f 0xdcc5de883f0462 0x2e8c41542318006 0x1cba198c0d1068e)) (q (w 0xf9422d833d826a 0x6221edc4790782 0x190c4c98885078a 0x135c2f5880707b6) (w 0x3043b843db8662 0xf6c22e85b708e6 0x14ec00b8067076e 0x16fc65a43db8356))) (q (q (w 0x264c4428645078a 0x32da1fac3490686 0x141423f847909b2 0x156e4a8891c88a3) (w 0x654028c0510679 0x1f7461a855b0e36 0xfd4228850b0782 0x20dc19883430692)) (q (w 0x2ea22adc4d70356 0xf140c48b010162 0x190c4c988850af2 0x6261a4834309ae) (w 0x6242ad80690679 0x17ac41b880707b6 0x17e219ec1ab0662 0x30d438d88c5017a))))) (q (q (q (q (w 0xf6e1658b5d1866 0xcf467c80af10ad 0xfd4228850b078a 0xd241ed87c50312) (w 0x6ac2fb833f0686 0x135c2f58837100e 0x62600183310fba 0x309c26c80cb1571)) (q (w 0x293449688d50ae6 0x115400740cb8c96 0x136434d433d889e 0xcf41f283c108fa) (w 0x5c26b845d08ca 0xedc0608473076e 0xcf629d81ab00ce 0x24b406580b112d5))) (q (q (w 0x1461e080508197 0x2c1c1e6844f00fd 0x15bc34a86b50806 0x46402888851686) (w 0x32c25b84c50986 0x1c6c0198061032a 0x1dc419e8c3512a2 0x201c0d585f70256)) (q (w 0xcc43ee84d7106e 0x2432028c1890006 0x1fe2fb83db06d6 0x1f140958cf900a1) (w 0x8c419887dd00fe 0x62c00c80031066 0x14600188a504a6 0x1fe06783c508fd)))) (q (q (q (w 0x1852065c4611475 0x2e6412f846d164e 0x4663f985370aba 0x13b42788c350665) (w 0x4620c4c53918c6 0x2cac41f41198006 0x4ac3b884b10662 0x622129c0030232)) (q (w 0x14e4494836b0aba 0x12c412987dd076a 0xc2fb812b0ee2 0x190c23f41198232) (w 0x626068882b12b6 0x6402881190315 0x6400188348033 0x10ec21f812280a3))) (q (q (w 0xc14f87f28233 0xaa41328c4c84a7 0xe3a14fc33f1106 0x4a4397433184ba) (w 0x3443b8829f0662 0xc9c16787dd09d6 0x94c0c582031942 0xc02885f70fe6)) (q (w 0x80e001836d0317 0xc028843101aa 0x14206ac18b06e6 0x8c43a842538862) (w 0x1f9400180d50316 0x1dc42a687dd0ea2 0xc02882530406 0x51a001c0d50316)))))) (q (q (q (q (q (w 0x3562f085d70a66 0x2602031c1a100c5 0x51e0cb82cb0c0a 0x1420c5c0950cc9) (w 0x1922001c0031132 0x7ba028c6110696 0x186c54085130866 0x266c5bc85db0c32)) (q (w 0x80e1ae865f0afa 0x2632118cc871085 0x2b0c3fc4253818a 0x1494284429f8f96) (w 0x152a198c5430a82 0x153c561433d82f6 0x108c2e0847886db 0x26ec15543db9576))) (q (q (w 0x99c05580b1067a 0x10ce2e58c1a87eb 0x1454289804f0345 0x174c2ec897c88a3) (w 0x13ae00187f089b3 0xb1a299c2cd1189 0x296c0f7454b809e 0x1724587454d86a6)) (q (w 0x159e2dc8bbe8ab7 0x15a631685b30c5d 0x2ca202ec4a900b9 0xbe454a4579861e) (w 0x96c04845b3860e 0xcac44145b788b6 0x98c330839712e6 0x274c0278b6c8b73)))) (q (q (q (w 0x18561868cbc8bf3 0x15a21cfc39f077d 0x7e40d943bf8a9e 0x18c624c83ee8c5b) (w 0x5242df836d09e1 0xdb61828283050e 0x1e02319c5e91645 0x1f0a31bc2cf111a)) (q (w 0x7dc0d946398006 0x1bda320c14d145a 0xbc4263464b881e 0x131e1a3887085e3) (w 0x22aa178c57105e1 0xd2c5374665884e 0x142455a85068d07 0x1a762a78b828d37))) (q (q (w 0x19c422f84c319e9 0x2c405780ab0946 0x125c66046b78de2 0x1b2e037810c8d77) (w 0x125c24f8aa308e5 0x9cc51746cf8bfe 0x1d062df8cc08daf 0x2b623b6c5bd08f9)) (q (w 0xd8419d47818bfe 0x25fa19dc2e703ca 0x9cc16488690096 0x1e0e055866886c3) (w 0x2e42255c05f0955 0x4b4259479d928a 0x113c57544b38272 0x3a3f2c8ef1956))))) (q (q (q (q (w 0x2152410c4af0952 0x212c67185eb1812 0x22c40ca87069083 0x1dfc096883e908b) (w 0x187466648579436 0x157c0f789db04f2 0x18145e58a8115e6 0x5b466d835309b6)) (q (w 0x17ec307802f02ce 0x2cfc30748698a3e 0x338c166819704be 0x21a628f8869148a) (w 0x21be02c85b70e79 0x45c41f808718a1 0x39c057877f021a 0x1ee40b981ff10de))) (q (q (w 0x1c1a437c7d3018e 0xd4c0268c310146 0x28e0b082cd168a 0x28604e80a10219) (w 0x163439e89b90469 0x276c0f78137033a 0x12a40798117107e 0xd4c08a810d095e)) (q (w 0x2bc1878282822f 0x5b40af886e8b1b 0x3cc10981ef10df 0xb4338810d0d4e) (w 0x207c42e80170056 0x9a4135858d0efe 0xe40298283061a 0x17a414485c508fa)))) (q (q (q (w 0x39c0a4800310ca 0x183c41887d3018e 0xac013886e90e3 0x45c4b8885490df) (w 0x1ee41668bf0822f 0x84c351866b022e 0xc3417e886f03de 0x43424b80f31806)) (q (w 0x2c4307802b022a 0x1dfc43880a90156 0x207c42e88690b1a 0xc43285e90292) (w 0x32fa08bc7d31062 0x21544208c03078a 0xa0c0b382cd1862 0x524142826b04ca))) (q (q (w 0x1d8431448418bd2 0xd433988699806 0x11f421388410f72 0x16fc2e2826b10e6) (w 0x17a40a4881f050a 0x31c418800310ca 0x81c1a982f50fa6 0x5c4318857022e)) (q (w 0x9ac36888549083 0x11f421388691502 0x17144398a9712c6 0xa1424b877f0b7e) (w 0x210428f8c030b1a 0x207c00b802f005a 0xc43285e90292 0xbd43e980c71062))))))) (q (q (q (q (q (q (w 0x21064318857022e 0x11f4368842710d1 0x171413588730162 0x17a414282830b7e) (w 0x5c405188550da3 0xbd4103884102ee 0x31c42b87d3022e 0xc4328149103e)) (q (w 0xe3a051c8631062 0xb34150825f1392 0x81c6228962822f 0x16343bf82cd022e) (w 0x20c400188650fa6 0x38436841178292 0x147c0bc8855036a 0x175c27682c70a9a))) (q (q (w 0x2a5c31484730a9e 0x9942df80a90bf6 0xd4c0b98b39092e 0xc6460182850506) (w 0x17a440f82f5040e 0x21943e9858d0efe 0x5ce3dc81490006 0x49421a808918a1)) (q (w 0x276c07981ef0102 0x45424884af107e 0x5c4013802d021a 0x3142044cb3706a6) (w 0x12bc41f89db14e2 0x1dfc43681150922 0x52400188650b1a 0x4dc41f454d83fe)))) (q (q (q (w 0x124c21a84cc8da3 0x1e4092811d011a 0x1c1c368873d1392 0x7fc2a6802d0176) (w 0x45c59b81730112 0x5243e9858d0efe 0xa84418800310ca 0x16446e873c8113)) (q (w 0x8dc02989e9111a 0x336c0bc81b3036a 0x5244e48997057a 0x1ee404482c90542) (w 0xaf44468844822f 0x5740b18353118a 0x2242ff82c9022e 0x20fa044c8630146))) (q (q (w 0x27ca051c27f0966 0xaac478821b061a 0xdcc2f4885d16ce 0xc432826701a2) (w 0x20c405187d30292 0x28e43180890fd6 0x2ac05882fd0679 0xaac45388f10c2a)) (q (w 0x1f4c08bc2670bd2 0x21940a4881f10ba 0x5ce3dc80d10006 0xcf61e7805f07c9) (w 0x5e4249c5930a2d 0xbd415583950782 0x18bc2b388830eda 0x1c1c23386cf0c4e))))) (q (q (q (q (w 0x1cf4536845b067a 0x13b42a7883f026e 0x5ac0b784db076a 0x17a428f8cdb148a) (w 0x17fc068800310ca 0x124c507454d82e6 0xaac17a83c102f2 0x189c2b3862f0eda)) (q (w 0x124e5368bcb0a9e 0x215447481810281 0x1cf4536845b0926 0x1e2424b883f026e) (w 0x21942f48467017a 0x17fc41880d10006 0x15ea0a0c3b50a6a 0x2a0c513805715a6))) (q (q (w 0xf0c13781b3036a 0xe2e068838b0302 0x1cf219ec45b0679 0x2154249c33d0da2) (w 0x50438380330716 0x5ac0b78535076a 0x5064188149103e 0x2dca249c52f0925)) (q (w 0x11ec23e8841884e 0x1f942e085510902 0xeb41d884e509ce 0x3401981750926) (w 0x13e4425814910ba 0x21ec5be43ad8a5e 0x5a41038707107e 0x29b422d80908763)))) (q (q (q (w 0x5d401386d10e7a 0x21942f483ad0762 0x50432b80d10006 0x1ee441881730a9a) (w 0x21541f0838a875b 0x207c0a0884b075a 0x15340b987b90292 0x2243f580a31062)) (q (w 0x22641f868f10c6 0x1d7a051c2670c65 0x97c0e640898112 0x118458b4141859e) (w 0x5ce27285c702a6 0xe2e0fa81f30505 0xeb61f883f90969 0x19b21d8c4590ac5))) (q (q (w 0xca64b183290b02 0x258a249c45917a9 0x1536482896f049a 0x158e554898508f1) (w 0x43232bc455159d 0x157c5e5466d81e6 0x125c01684728d1f 0x153c2b08b8302e2)) (q (w 0x22045e584f30fa2 0x136c27c85fb09ba 0x8dc2d546d18a52 0x177e0b385de8fcb) (w 0x2be2422c60313e1 0xd1c32348578cbe 0x21b62b08bca90d3 0x1f3a05bc0b7156d)))))) (q (q (q (q (q (w 0x1ec011486f8c72 0x14ec58840238496 0x11c324487188b6 0x189c6208aa8808f) (w 0x1824435897b05b6 0x16c432f859090ef 0x17dc53b487b8b56 0x125c24f87d10cc2)) (q (w 0x1841e683369103 0x119c05d8472910f 0x294a447c5fb076a 0x224630481db176e) (w 0x139a44cc0c11a39 0x4b443b48a383f2 0x22f640986469167 0x22ce2f481391165))) (q (q (w 0x2edc4558307069d 0x18243248aa90446 0x22ca461c6df0d8e 0x12a449148d5893e) (w 0x23a64b1838e91c3 0x454475caaf12c5 0xec244cc89900e2 0x16e433082d30396)) (q (w 0x127c44087d112c2 0x1e404641cb84c6 0x72c3b280711132 0x7020e5c49704c6) (w 0x196c55641c18bd2 0x22064578b5a8b73 0xf6a3c1c0b10f05 0x80411443db8842)))) (q (q (q (w 0x115c255422985ce 0x1d3c057876e85cf 0xeba457c7c30957 0x17045fe48ef803a) (w 0x2eaa484c47f08f2 0x2f72486c605079e 0x11cc20c848f15e6 0x119c05e894d09da)) (q (w 0x1c0c2fe8605076a 0x14ac26d890d0772 0xa6415986748833 0x8cc16342b384e6) (w 0x776302819d03ba 0x8ce21e899d0025 0x13bc20b8af30025 0x8cc28a441789e6))) (q (q (w 0x119c2f3861d102a 0x17f430284db04e6 0x265c14884168467 0xbb411982b3013a) (w 0x179c17782eb0c3a 0x9cc26d860508ce 0x2b6c0f742338bfa 0x8cc2fe84db033a)) (q (w 0x7bc1488bea833b 0x9cc04e81dd0586 0x136c0ce82330bfa 0x83c14e41dd8c0a) (w 0x31e42fe816b09de 0x1814119819d03ba 0x2b6a0cec27309b6 0x21f41d241dd8bfa))))) (q (q (q (q (w 0x6841d3816f09e6 0x17f426d85150a26 0x1c6a0d0c605033a 0x13b42ae8419127e) (w 0xed468a80890e1a 0x15bc2be890d0772 0x6742fe84db0342 0x1814031419d8a56)) (q (w 0x22340b589cc80c7 0x13b20d0c5fd06a6 0x1072107c5fb0776 0x9cc16b4233966e) (w 0x2392159c2c7057a 0x191c10c842d0906 0x187c4f6837d0c92 0x21e43048ac3081e))) (q (q (w 0xc7a10cc5e9060a 0xed443642c3817a 0xb6c61f42ed8bf6 0x16f4313862b05df) (w 0x2d2c52f847b0436 0x103c471431f81a2 0x17a44bd862916b2 0x182431584830c12)) (q (w 0x268c435842d0bd2 0xaec59688848777 0x10662fd8aec882f 0x10761548c2f0555) (w 0x1962239c2cd157d 0x13be30385bb1616 0xc1c1be81f70c51 0x21ac1118aa88a57)))) (q (q (q (w 0x205607981228ceb 0xf7a436c65d14d1 0x14b45fb43df8cbe 0x6627c8018921b) (w 0x14ca458c5ff1161 0x17c4377453386b2 0x195e29a86568ddf 0x2a4219ec52f0679)) (q (w 0x119447045cb8b96 0x6861ac81a091c3 0x80a1acc66107b9 0x17c430a42038c06) (w 0xbbe29f82ee87bb 0x190230ac54113b1 0x17c460146418a46 0x1e762f7879c9223))) (q (q (w 0xa3221bc439086d 0x148c41c428d8bfa 0x148e52488c28873 0x17f642985211091) (w 0x317241cc2f50381 0xa7a119c55f0466 0xecc347429f8a7e 0xbd42a781c08d1f)) (q (w 0x1e46380069187 0x24563af8143168d 0x1eda491c2611a35 0x11a494c8490a4e) (w 0x2ed438a83ef0986 0x7040fd88f09277 0x18aa4a2c5e9061a 0xafa4a7c60b0906))))))))) (q (q (q (q (q (q (q (q (w 0x6ca4a8c2c906a6 0x109430a496f9452 0x2aa426989650446 0xc3c43f497790d6) (w 0xb6c154487f8be2 0x1c417342dd85ba 0x2ba4420847a85cf 0x109c42d484181a2)) (q (w 0x3f407f897a90b7 0x10942118aa881fb 0x26065f681ee884b 0x2602462cce1118a) (w 0x23124c0c5e304f2 0x1df2462c2c104f2 0xc3db40198032 0x9cc16588fc930b))) (q (q (w 0x14940c0863c91fb 0x26262c986588c7b 0x22724c7c1370e75 0x62425f89938a0a) (w 0x4b43be418981a2 0x267606882ac932f 0x16da4d6c1390ffd 0x96440745b780de)) (q (w 0x26c625b8bf51422 0x194a4dac16703a9 0x692329c6190992 0x28d20d2c51119aa) (w 0x318443245118cbe 0x1fa4417883d13a6 0x1940b8819d07b2 0x24a41768d150a3e)))) (q (q (q (w 0x26de3db852510a6 0x1064300890310c9 0x1fa4381848f04ee 0x6741dc8a470f02) (w 0x11941e083b509b6 0x1e242548996938b 0x27164e28171005a 0xf2c4178bdd08ca)) (q (w 0xcf44db883d07ca 0x34541da82ed0d1e 0x214c494851f0bf6 0x1d743db845b0a4a) (w 0x18742328418867b 0x2bcc0f78bdd04f2 0xbb426d86051502 0x263a494c5fb0d1e))) (q (q (w 0xcf641e875d067a 0x20bc3ae8c611079 0x274c43289290fd2 0x26de25487889253) (w 0x2f7423289c51079 0x3454176868f0eba 0xf2c1e7882f0bf6 0x29645cb49299252)) (q (w 0x5ac14e49c58f12 0x273e24e8626938f 0x27662f58521146d 0x106e108841b0ad9) (w 0x15b62a98ad10381 0x29ac4bd80fb10ed 0x19d207dc4bf0932 0x14f438a49db897e))))) (q (q (q (q (w 0x1c5649e82a88a7b 0x237a12dc25b06a9 0xd562f085cf004e 0x18aa49ec5ef12cd) (w 0x18242f48b8305de 0x6340d8879e85df 0xcc200869901c6 0x7d40fc86c508fe)) (q (w 0x27bc1a7885b0e9a 0xbd416d8523143e 0x1ef415087bf0f96 0xce3b2838110d6) (w 0x7ec0fb818d0361 0x1b04362869f0d32 0x17ec56e418d869e 0x6c40db8149193e))) (q (q (w 0x2e3a0d8c79f0f9e 0x1a4c2ac81530a4e 0x1ab435586e90cd2 0x5e4297868c82a7) (w 0x76c0a982430362 0x11fc06780e3031a 0x7042a780cb10b6 0x125c24c849d0066)) (q (w 0x1c944ed886b05de 0x13e425f812d026e 0x1f2c3df82a10272 0x1e7c3e784310fa2) (w 0x126424e88e5198a 0x24fc4ed886b05de 0x1f2c25f8139025a 0x10c43e884f90f7e)))) (q (q (q (w 0x2522019c7d30f9e 0xcc3e240e380de 0x54e2e889808067 0xce3a280330f85) (w 0x19620c6cd0b0e89 0x6c62ee845d1592 0x1ef40fbc52f0405 0x23e2019c033031a)) (q (w 0x189a101c1ef1202 0x102624e84d30812 0xcde22d8069066d 0x1746131845b1315) (w 0x1d342e881370e49 0xe040c687bd002e 0x1f4424f87450eca 0xb9c44c466990de))) (q (q (w 0x4dc22a872505cf 0x2b043e9805d17aa 0xfbc23c841f0b7a 0x32c334867318e2) (w 0x1f243df87cb00fe 0x125c0c687bd0066 0x1d143b28499093a 0xce43787d1093e)) (q (w 0x12fc3e9860311a5 0x127c3b28033096e 0x21bc3e8818d0f7a 0x181c4838a108067) (w 0x197c4f88bc504b2 0x12dc25f87d30c06 0x1f442f4818d0f7a 0x19a601987cf10de)))))) (q (q (q (q (q (w 0x102431580fb0a45 0x1efc3e584250c12 0x1f442f4818d0542 0x1a4e3e784d310de) (w 0x1d9439284af05cd 0x2f543a2812d026e 0x180c32f83df0ca6 0x134c22486930fa6)) (q (w 0x1ef41ad80330cd2 0xb02019c7c3031a 0x26d20c6c53302a6 0xcc3e242c180ce) (w 0xb9e1a2866e8067 0x274c4cd83d50a21 0x1b9c54146698a6a 0x1d140688a5f06c6))) (q (q (w 0x197c33487c90302 0x1f1c019879f0f76 0x2f52334c7c30fa6 0x197c30087910ca6) (w 0x1d12349c36307be 0x15bc32a84b716fe 0xd8c34987c90a36 0x197c3e180330f76)) (q (w 0x19a63e9879f0cd2 0x1f14334830b0f79 0x2dfc42d88e48617 0x24fc4ed84bf1206) (w 0x23940c086408cd3 0x19a43a246939536 0x12fc20487bf0f96 0x17a401987bb0f86)))) (q (q (q (w 0x2c3407d87cf0c12 0x17a401987bb0f86 0xc2c3cf87cb0f9e 0x1324311430b8f8a) (w 0x68c5ea822d0c32 0xcc3e98bcd15ea 0x1a3c26d85270a3e 0x34540b8800d0bf6)) (q (w 0x1e7c29287c905da 0x21bc3e8830b193e 0x11742b141a38f9e 0x68c36884bf0bae) (w 0x1f241da84db0f86 0xc2c28f8525193e 0x1f143cf886f0fa2 0x31843a241a38f9e))) (q (q (w 0x1f143e180330f76 0x202a185c1a30a76 0x34427fc4ff0312 0x12fc18587c90e8a) (w 0xcc3dd87c50f86 0x124e22984928617 0x158e3de8be90ec9 0x134409c812d063d)) (q (w 0x1f143a285e90f96 0x18e43e880330f76 0x4b42b1431f8f9e 0xc7c26984b70272) (w 0x1d1418587d30346 0x72c5ea41a38f8a 0x1ef439283df0926 0x1f140198139026e))))) (q (q (q (q (w 0xc2c3e9805d0e8a 0x1f440d1849f0eca 0x1f0c3e287cf0c72 0x75402281a88067) (w 0x95429b8161039a 0x3445c68a5e8347 0x72e14587948353 0x1142145c17b12dd)) (q (w 0x18042be84db0a52 0x98c4998b7a8617 0x2234019431f846e 0xc5e18b803288a3) (w 0x242a249c3270065 0x22bc589440b8816 0xbd444689630066 0x158e096883c89a3))) (q (q (w 0x188e3ae8a1b0efa 0x3840da46398fd2 0x158e2b1875c81c3 0x220a334c0c30efa) (w 0x19a633485ff124e 0xcfc3ae8b65105d 0x19a631c866904ca 0xa6413a8aa1071d)) (q (w 0x158c518877d0186 0x1d7214cc5ff0cd2 0x19a639d883d026e 0xeba010c02112d1) (w 0x2a2c27286d307ce 0x11fc0d785c10ce6 0x297c5bf847b01a6 0xebe02b805501a2)))) (q (q (q (w 0x2c30a85551429 0x117c4f584290d26 0x2274028817f02f6 0x2d2423d80d3075e) (w 0x240c25f8a5f16fe 0x21244a9831301a2 0x1d7440d885904fe 0x214c29485168017)) (q (w 0xf040bc81810ade 0x3444818a5f113a 0x1edc528882f02f7 0x12fc41743af8eba) (w 0xe54528800b075e 0x28c41b9866904c6 0x1edc31c833d107a 0x9944e38882875f))) (q (q (w 0x6044ce82a70626 0x772153c33f0eba 0x21920eec4db0a52 0xc4c0058b4b1362) (w 0xa9c429888303ba 0xcfc3ae877d1462 0x17fc41e83af0706 0xa6419e87b70c72)) (q (w 0x25d2005c77d0186 0x158c00541dd8b02 0xba4053400b90c2 0x28ac0f786fb08ca) (w 0x47403e807b00f2 0x238417581ee814f 0x1f408d807b1456 0x1bea08dc07100de))))))) (q (q (q (q (q (q (w 0x297a153c38101b6 0xc644dc823502f2 0xba619a87f512c6 0x24fc515805d1095) (w 0x28aa175c56f0882 0xba21c1c05d0996 0x12dc001884905d6 0x1d4c42383831096)) (q (w 0x46c09182a70fbe 0x1bc0368109014e 0x20cc4128071020a 0x41609c8832814f) (w 0x29c44187530fea 0x4143a940a780de 0x46e25489568213 0xe3c0348aa505a5))) (q (q (w 0x1bec13e8263011e 0x9f40218a8684fb 0x3cc219811d054e 0x1f7c52f875284fb) (w 0x5e402286fb0702 0x7bc4dc808f046a 0x110421a882504fa 0x28ac03e806d096e)) (q (w 0x220c03880a70236 0x8d603781090fea 0x10c0258437011d 0x4944dc80f10df6) (w 0x220c11a88150246 0x28ac03e81090fea 0x1b4038806f0236 0x73c1694125814e)))) (q (q (q (w 0x23c1ca838f0b4a 0x10c0378177014e 0x1f7c59087f50096 0xcc1c1884b054e) (w 0x48c08e80c70186 0x1b405d86fb00f2 0x98c03881250206 0x212c3ef8b210fea)) (q (w 0x4741c180c7054e 0xcc08180710246 0x2ec37d80790186 0x209203cc06d024a) (w 0x1fd43ef884b140e 0x1e4441836517f2 0x49406187530066 0x174515406f80de))) (q (q (w 0x17c443c884b095e 0xc8424b80331092 0x43408782f5065e 0x1bc03e807b0176) (w 0x10d4515407981e2 0x8a4246808d0822 0x47c05d810d021e 0x1e6078806f00f2)) (q (w 0x1fd2053c35f12c5 0x1d4c41980a70272 0x1e603780790142 0x43c24684111455) (w 0x474046809d086a 0x258c03d824b0246 0x3c403781090fea 0x2ec086407980f2))))) (q (q (q (q (w 0x1be03780f100f2 0x26e412b88831029 0x29e287881680f3 0x40e25f885f0475) (w 0xca2084c38b1425 0x112c2ac410f870e 0x19bc3858689027a 0x38445341258d52)) (q (w 0xd2c06480cd09ee 0x3360c088f7134e 0x17b443584091535 0x297a070c609128a) (w 0x89209ec4bf0312 0x8742b9818513ae 0xbf45894189869a 0x31c436380b106a2))) (q (q (w 0x117c1e184090dbe 0x11ec065847f0b7a 0xaac0c28b670bda 0x45a10ec26701a2) (w 0x86c18a422582a2 0x8d615582a905ba 0x21d4155821b18e5 0x2b04455423b84ce)) (q (w 0x127c3a0424b8312 0x47212bc87f061e 0xca08ec1210886 0x9ac1fd427d8592) (w 0xb7618781c0854f 0xba602280430579 0xca175c2cd11ad 0xc9c0e543299436)))) (q (q (q (w 0x72e33082c908e2 0xc9e26085771551 0x7041afc1fb0505 0x258c4c34383861a) (w 0x28921c5c24d1542 0x136438f43af8cbe 0x9341318aa10a8e 0xbd40d08137071e)) (q (w 0x252c1898cc1033a 0x12fc304863f0592 0x27a4192876e8343 0x68625f81a104be) (w 0x22ca1fdc32513d1 0x97c1fd84118eee 0x13642a344338066 0xc941fd824d1542))) (q (q (w 0x1ddc43b443586b6 0xcc1b9819d086a 0x10d420844378bd2 0x172c4be44438066) (w 0x9cc16483fb1542 0x2234208844b86b6 0x10cc21b8443045e 0x9cc164812d0342)) (q (w 0x4dc53041a18066 0xd6c16481e715c2 0x4dc1218a6283cf 0x5cc36f89690d62) (w 0xb8c26b807f1582 0x18a44ca85530eea 0x276c0f382f5111a 0x149c2ff886b0196)))))) (q (q (q (q (q (w 0x1ddc3b587630ee6 0xb2415083730ede 0x127430485e904e6 0xd6c0d08499093e) (w 0xc9422541738066 0x14ca0b9c03302e6 0x2a8c00a863701b2 0x10041fd85ff16c2)) (q (w 0x79e13982c904be 0x1c24117c891069d 0x276c56086df0d8e 0x1ddc3b5877510d6) (w 0x13740ce84350ede 0x17a4150837302e6 0x79c24c849d0c12 0x5ce01981a1093e))) (q (q (w 0x5cc25f8a1b0edd 0x188c0d0849f0066 0x286c39f41738066 0x12fc3a741a18066) (w 0x3ec204897683cf 0x17a44bd831105fe 0x1d3c121c49f0c12 0x6843ab874b06e6)) (q (w 0x26f44bd41a183ce 0x6843ae41e790d6 0x1aec3c4417382e6 0xa6c17a8c4302ea) (w 0x1c6c052809d1162 0x9cc4a8804b0592 0x27944b484e4814b 0x20d4250849b09ae)))) (q (q (q (w 0x20cc4ca897b0292 0xbd44468c9b0536 0x26bc5b080c504a6 0x286c3b880a5002e) (w 0x20dc40382c90bfe 0xd4c06386090bd2 0x26ba052c82304e6 0xc8c61a81a18bfe)) (q (w 0x29613982c9014a 0x94e1648b751869 0x25ec17fc4970f11 0x3145af431195aa) (w 0x94c17a8c35076e 0xcc05285c90bae 0xc4405e871a814b 0x66c660849705f6))) (q (q (w 0x14cc2e485d7057a 0xc8c4468baf06a6 0x182413982c905ea 0x6cc11b838e8337) (w 0x1f041ad82bd02f2 0x22c438d88b90f56 0xb245b481490c0a 0x94c1ad862084a7)) (q (w 0x2940cd81a10336 0x9cc1648173107a 0x266c57240a58066 0x20fa0b9c3911842) (w 0x1e5a0cdc2c90f2e 0x155c34f41a18592 0x10a42bd870f0d6a 0x16ec30585090a16))))) (q (q (q (q (w 0x127c2b4862b13fa 0x21943bf88550bd2 0x68442e881f19b6 0xd4c1098995031e) (w 0x9cc1648179111a 0xc8c19282f50336 0x25fc096875e8343 0x25fc3bf82730592)) (q (w 0x9cc16483250342 0x2244e6419b8336 0x25fa0d0c19b0bfe 0xd7432f836102e6) (w 0xb24052819b0342 0x72a052c03304e6 0xcc0528a3308de 0x5ce0018826814b))) (q (q (w 0x2e020cdc0031045 0x4dc39641a1881a 0xc164c74f04a7 0xd6c512819b0623) (w 0x22bc68143238cc2 0xd8613f87a9104a 0x1d0c3a9895d0ea9 0x20cc0968772876f)) (q (w 0x10344b88a1887f7 0x9ac05784e30eea 0x2e443ec82830b86 0x4b43b1441182a2) (w 0x1eaa219c5ed0822 0x1eb41fd84330822 0xfee19682f50bda 0x10c42d4854f06c1)))) (q (q (q (w 0xfec1b0c52f0b02 0x934196866104fe 0x9fc1b043fb933e 0xedc1b0c24d0cc2) (w 0x6ca1dbc32d133e 0x9a42528a170306 0x5443ec8b91081a 0x1eb43a187530eaa)) (q (w 0x187c1fd8361076e 0x267c109832d05ea 0x1dba0c1c0a50646 0xc3a7872d0252) (w 0x14d42ae85b108b6 0x93419686610306 0x19841108323133e 0x1e1448f8c088307))) (q (q (w 0xc8e24e8b768443 0xd8634f86c1069d 0xede25f89db10d6 0x2bda1fdc93f0ebd) (w 0x333a208c2870156 0x81c0e644338992 0xc1c35441cd8402 0xc4e18980328403)) (q (w 0x45221ac35b17ad 0x11042664437865e 0x9dc05e829c8887 0x19402f87068897) (w 0x133625c878a88e3 0x6b2272c3051625 0x23cc56141ad84ce 0x12c43b744f78bde)))))))) (q (q (q (q (q (q (w 0x1ec1b881228a53 0x203c19786ca86e3 0x2e605c80f106e2 0xdc63f883090edd) (w 0x2cba299c9bb10e9 0x17c4314455582f2 0xc3461b86288aaf 0x1c842c845638be2)) (q (w 0x15de09b872910e2 0x22d2173c34105cd 0xc94019434199f6 0x37606e808e8b03) (w 0x19ac57b85510dc5 0x182c05680b316aa 0x330444a85690b7a 0x17a4133830f16a6))) (q (q (w 0x2ce25e84d2815b 0x2b466084210dfd 0x2d4c6344421861e 0x172e36780328b4b) (w 0x2844192c32505a5 0x188632f854d1542 0x107216cc2a105b2 0x1b1435a86990786)) (q (w 0x102416c83510d82 0x11ec020821b0b7a 0x133423f880b10e6 0x17a41b987b10f4a) (w 0x1d8c57187b70f52 0xb663da87b919fa 0xaa2311c0d10e85 0x1ea4311887305b2)))) (q (q (q (w 0x234c18c84d885b3 0x12dc1b182a10c42 0x1ee467e876305b2 0x153c303862885b3) (w 0x258c2c285ad0ca2 0x127c3b18a2505ea 0x98c32f87b50bd2 0x19740f483408633)) (q (w 0x7a6301886d0c26 0x226c18c81370e45 0x1745f9854d08aa 0xd74301837307be) (w 0x1edc32f849f0ec6 0x234a0f4c7a103d2 0x132c6584319896e 0x13665508a108683))) (q (q (w 0x23aa089c4cb0225 0x11243918a2500e2 0x12dc5f984d3026e 0x17432f88d307be) (w 0x7a467e87630e86 0xb643d0860306ba 0xc941cb41e98f72 0x158443d42d9872a)) (q (w 0x7a60f487aa864b 0x98c03e8c4f07fd 0x4b43b181370e46 0x252c4c2886b067e) (w 0x1eac31f87430f52 0x184e22781e90f6a 0x11fc26684fb11c9 0x98c07883fe89f7))))) (q (q (q (q (w 0x4dc0638723023a 0x4b427d833f0ec6 0x24fc4ed840910d6 0x1e944c285e90c12) (w 0x12dc227841f0f62 0x1eac0f487a90c26 0x1ea208ec7430f6a 0x117c58a44fb930a)) (q (w 0xedc26b80fb0c27 0x10242a986151156 0x24fc30485eb1706 0x18864bd8bb713b6) (w 0x2edc310878d0249 0x2e0c0fe8b8b13b6 0x90c43b412592f6 0x1de2092c5e9024a))) (q (q (w 0x19cc052889102ae 0x4f403f87a1069e 0xfbc47286c10e0a 0x1ec43d286b50d4a) (w 0x102443580cb06e6 0x24fc25f86090bd2 0x7a43da898513b6 0x34416f83b6827b)) (q (w 0x13345358b4f12f6 0x182409e80fb0932 0xdcc3d889850bd2 0x1ea407dc1e90f6a) (w 0x1eac3a1811d083e 0x10245db88aa823b 0x1e943d4894b13b6 0x33040fe863f0f62)))) (q (q (q (w 0x18243da85e90c4e 0x2a6c291413d83d2 0x4f43d542df90d6 0xede09b8742827b) (w 0x88c34f86ed07d2 0x233c55484d3176e 0x33040fe87b10976 0x1ed42f487ab0c4e)) (q (w 0x134a1f4c1e90c12 0xfa409e84250982 0xffa09ec1e90f56 0x1d0c09b872304c6) (w 0x1c8a1f4c7ab08aa 0x1d0c37a81370ba2 0xfa45f9811b0182 0x47608e87ab1282))) (q (q (w 0x16ac22d83b70e45 0x258c314824d0a9e 0x15bc297811d05ea 0x13045608aa90f5e) (w 0x7a43da86090bd2 0x4f424f8763092e 0x297c117411d8f56 0x3ec02384fd0a42)) (q (w 0x252c435893f13b6 0x17a431f83730f52 0x1d0c0f487b50c12 0x1a94360870f0e0a) (w 0x126424e811d0d6a 0x1eac3d887a5027a 0x1e8a07dc7b509f6 0xca08ec0fb0572)))))) (q (q (q (q (q (w 0x17c44a3413d8186 0x8be13b803283d3 0x2162061c0c3086d 0x141447a42778006) (w 0x3be07786788573 0xca0b4c1690065 0xa5c019415d82ba 0xa6e14d8032852f)) (q (w 0xca162c2c50065 0xa54019429d853a 0x2fe05f8032852b 0xca05ec0bd0065) (w 0xa4401940c5818a 0xede2ff80328523 0xca167c2cf0065 0xb2c019416382c6))) (q (q (w 0x9ce13980328597 0xca13ac2750065 0x594019431d863a 0x5ae0b5803282cb) (w 0xb5a0b7c16f0065 0x9fc16942d784fe 0xb4613f82d085a7 0x5da0b8c27f02e1)) (q (w 0x9fc19c417784fe 0xa3e14780328673 0xca149c2930065 0x248401943e99192) (w 0xcbe197803287ff 0xca15ac2b50065 0x249c01944379306 0x13ee4c880328983)))) (q (q (q (w 0xca27ec98d0065 0x28cc01945ff901a 0x188e50580328c43 0xca31bc7930065) (w 0x2b9c01946398f2e 0x173e13f85ce8cbb 0xca334cb330065 0x296401946799126)) (q (w 0x1a6637280328d13 0xca355cb5d0065 0x2d8c01945478a8e 0x1ad65ba80328d5b) (w 0xca35dcbfb0065 0x232c01946c59886 0x1b3e61180328d97 0xca368cb310065))) (q (q (w 0x230401946e59636 0x1ba640780328dcf 0xca1dcc3b90065 0xa340194147828e) (w 0x10c613f8430851b 0xca36bc6d70065 0x22c401941418282 0x1bfe13f8b368deb)) (q (w 0xa7a382c7810065 0x9fc119429f84fe 0xb0e16180328467 0xd520cec19d0065) (w 0x23f4019427f84fe 0x7260e4803286ab 0xca14cc2990065 0xbec019444b8896))))) (q (q (q (q (w 0x72e0e5803285f7 0xca005c00b0065 0x30c01940b98172 0x119c06a83a88067) (w 0x3564dd80e68187 0x1c2e06d80d90e19 0xe1e4b18387183d 0xa1a390c0b119a1)) (q (w 0xcb617a832d0956 0x134a056c49f0159 0x151405684bd0842 0xa843eb849f1982) (w 0xbd414e40ad861e 0x9d418e829c8843 0x8e011845084eb 0x56a100c2f90401))) (q (q (w 0xaac14481850036 0xc3c0f4415b84ce 0x25ec3ae431d815e 0x21ac24d82f0897b) (w 0x25ea178c97b1346 0xbc618482f10942 0x25ec0e0894f0c95 0x2ec423f449b8bd2)) (q (w 0x6a454147239016 0x1c8a392c1810353 0x190e068851d0c86 0x287449781cd086d) (w 0x51c06c80db06ca 0x51e0cb82cb0da2 0x1824435852b1529 0x127424c8a78839b)))) (q (q (w 0x182431586291582 0x1b46001883c886f 0x176414d47419046 0x14d427645d98b92) (w 0x28f21d9c3b30abe 0x199a3a2c25f0cbe 0x14a4417466785ea 0x1562181c3050606)) (q (w 0x1540dc4529881e 0x14e40b284f08ab3 0x24dc11485a88a73 0x1bbc0a885288453) (w 0x294c1db0ef2 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,16979533911),(3,77078097640791172657283238),(5,1135013220244750388),(7,119860593524869),(8,119860593524871),(9,119860593524883),(10,702641815212294172),(12,5755942663878540451868),(16,32039854985043497856811029),(17,62871669760841432983281716),(20,990895282651873413),(25,990887586070364212),(26,3837314625581896466439),(35,13503588686185123004494),(40,69825297080375),(46,17114554525),(49,1040435979809603719),(55,1026907036569444452),(58,544755279439118144216222531716),(59,126458804101254),(60,8191223660772439761038),(63,463922444504342535),(68,17047003262),(69,1153061709319823517),(76,13503588675189469765710),(80,846763051743076492),(81,4612230989720119058468),(82,106115153993780),(83,67),(86,309521583406448604964677025821),(89,436899747228942415),(91,3837386691972967055367),(92,9408839363030676545588),(94,10000425012),(95,86321663090740),(97,127007754363012),(98,10000310324),(101,51682885181459),(102,21103948867122305534606380336213729305),(105,51682885427219),(106,119988322814681399993368580),(107,17046528094),(110,62870858027520104705695886),(112,172884214037704913400008563384017880539189),(113,936843840786145422),(119,1193503383168974875),(125,12953387048),(126,572025880273199125),(129,2576175536713881281387383289954380),(130,125351036985369),(132,262462633281675482617090310160),(135,5192920850440848420526422031278237),(137,1148531717184864401),(139,20771641868164590000148104024988786710),(140,113812809695386),(141,120409140994196),(142,11275083816),(146,1416267481396878650572870225069389766669631512),(158,10537312308),(160,8560158537849188417588),(161,1153061707910340784),(162,314467601055266492132563820548),(163,1044962119425269812),(169,1031424931995697321),(172,10773132750418941878293),(173,1293587518354189450426406404002931891283066889),(174,95119098552372),(177,92919806599220),(178,125905424130100),(180,95118829854772),(181,125905692565556),(183,125905155432500),(184,774711505958502453),(185,139103656943718),(187,1026915284114505781),(189,41875326853498336486983386145241767961),(193,139101174423673),(196,572013781216280623),(197,1033125767164584837124),(198,609135717452879030319060426902),(200,8560118008751278063751),(205,16979533920),(206,127008962437172),(208,4021700985581706846214),(209,69521684065389335192903849),(210,591805464962388550286618984615),(212,314468205850217692773788885014),(214,35061247124809994245414953),(216,77078097870489597529219142),(221,8707894634869595381927),(224,572025880273846332),(228,106114214764596),(229,1139531664957300788),(230,172884213936292862358771471347516992602158),(236,119990389124779569299734578),(238,8523251542751781896337),(239,9224227824150620070045),(241,1806001728584532012),(243,477900472245684998879134335068),(244,563000534983155732),(245,727940178934492593807220351012),(246,32947139744644019507281964),(247,12483674284),(251,140203236270263),(256,15089999660526313381934),(257,631423173033954123608812273836),(258,138849662721518068680408353185193921757188),(262,85771571437592),(263,8707908163813708087502),(266,32038895664264827327799312),(268,314474553374921016274036703285),(270,11510719355270048594807108448332263868180971560985),(272,802221719743082816760656986121),(274,20771641868175168506907115448537653270),(276,633902378470275651021328679101),(279,12013690932),(280,564535720747880891862640664617),(281,69219120677191388044263477),(282,2515281253486199497524266913726486),(285,17614360195764928077464281604348329988),(289,172884214037704913400008549866621794418717),(293,1416263395516112259984570931658178929761861676),(297,79171347464217),(299,4612231007312170688537),(301,12483698833),(311,47832447107091),(312,981900731069595794),(313,12282388532),(314,9002853371271070253108),(315,68177841971287),(318,106115288719412),(319,70126147096801535897706549),(321,32988905898004),(325,3837170492802037260324),(326,619044377030223157378940182580),(327,103916265316404),(328,101715899752500),(329,103914923008052),(330,846777896022474804),(331,9002857885867223318580),(332,1135013221318492212),(333,9002839868169239298100),(334,9002857882567748780084),(335,864759856120029237),(339,4501528025423814238227),(345,74356022311808544502235286),(346,9113538349757912621108),(348,38387490413872933589631015),(349,544992186539229222),(350,855785096552431766),(352,8560320675682782093445),(353,81922609283096),(354,828757449729155124),(356,9664471126),(357,101717107875892),(359,106115288604724),(360,105565532897333),(361,101717040758837),(363,105565532782645),(364,77378373754332715639177373),(366,4686036011203349094429),(367,21104029996757697347177748377106882604),(368,4280086022948169146423),(369,262462330902642123870004674578),(371,14352044306644888641580),(372,855785096552194183),(373,869295344739205256),(374,15504023725),(375,2576175541246984021427135044763676),(376,172884214037704915213471061761260834504733),(381,120960373006388),(383,125908175454301),(385,995342801011449909),(389,9408879935012090527912),(392,139097885581409),(393,8412152194057900466201),(394,307041168638452088749129244700),(395,1031430430090666036),(396,1148553157862989919),(398,563000534513197081),(399,477898354596250717334064668697),(400,139100905914525),(401,2576175538225075449395465035399212),(402,4706088549683936759602037243887789),(403,572025878662996015),(404,106115154288692),(406,76471679385081854206320690),(407,103915527053364),(408,544994385696464934),(409,8375677594009993519254),(410,4685909891719199383577),(411,125907370320017),(412,1135012671898484789),(413,9408974489714014150812),(414,1134999473396588649),(416,1148540514217558056),(425,106115691372716),(426,9002835359620735737908),(427,140200686117036),(428,16980123805),(431,490925348289355796),(432,32038895686787773938122796),(434,12819292332),(435,1148553160883421371),(436,76473265976266161054457892),(438,574473396463276075697048035348),(440,864776898751414333),(448,12282208403),(449,4686036011199658041364),(450,3210048751038498021398),(451,633902377842915190987197718685),(453,990898032773144724),(461,80273342496835),(463,28412966620526596182818820),(464,4058752127205888040982),(465,544996034964398118),(466,108311694327940),(467,109411205955716),(468,116008275722372),(469,124804368744580),(470,138553297854620),(471,1148524020603781265),(472,9445872504002122743953),(473,134155788370125),(475,2007092),(476,1044961022799028276),(477,2576175541247500701399634892275772),(479,130300517253180),(483,1468220762757849094),(484,1468229558850871302),(488,126457663250566),(489,8522967767039405907993),(491,571987392802971689),(493,468430991934496847),(494,562979093835259945),(495,17114456257),(496,4464575992130506661895),(500,8449599681042431770676),(503,15053020595190753755202),(505,112709740839044),(506,65965089389670053909351535265074847765),(507,113809252466820),(509,9371508999877523333144),(510,120406322233476),(511,7084401000295847854108),(512,106115154387079),(514,1365185175439622160390),(515,563007134804615245),(516,4612235521360111845453),(517,563017031415865413),(520,19275834343267866352692088810019954694),(521,1153052362061488304),(522,1022417730861678724),(523,906210194384796718875747663942),(524,9224480049372071608498),(525,138554371768461),(526,88859811125191751070040070),(528,9002812838873819226164),(530,69827377635407),(535,38387453479846891496267846),(536,139103723774005),(537,1148538314254688406),(538,869295895434543239),(539,21104030021520125390058634415736061996),(540,35062759942494163139207209),(545,139654017573082),(549,1098981674178469940),(552,106115557081140),(561,27204004155144888637243396),(566,9335115478366401601705),(568,1143994579432841342),(569,9076667379610442653865),(579,4280086028997496553522),(580,1801492083522560018),(585,139101174472756),(589,21104030033899525524635491689296265244),(594,31435797894589808457883654),(597,85767678763029),(598,118780872779649556926545964),(601,9371707167057220370457),(606,9297731036828918054936),(608,9002839868169843277876),(611,572017630178107414),(614,53332421566486),(616,7121294488447360876599),(620,140200686092474),(623,37782953708079925550268453),(624,15089733919008555704326),(626,562985691240636436),(629,139101106806848),(631,631423777164660360175984369734),(632,1062977070777794724),(635,37782916828106973918961700),(637,9076626847213594787892),(638,8449437545956878884916),(639,314467903397433403022699077654),(646,4058752127206894723113),(647,991299),(648,9408884439712974512304),(651,1071984270166769830),(653,495452590638030889),(654,70126220505415531538866201),(657,2576175533086661015109635825705014),(660,110016861793418370311692329),(661,4612235521357964099629),(665,119988322846223092274110468),(668,1062975419295539252),(670,13540410107939457957927),(675,609136019684333933425994301492),(676,5922750837791199965689772211765252),(677,74356280566225577106915463),(678,140750441873565),(682,1148545463832068135),(683,563017030878855221),(684,3837138962656105013255),(685,1103486374659940518),(689,563017027187785773),(691,68726725247027),(692,68726725247036),(693,85768417058840),(694,314474553374984087561957031981),(699,5192925801595620152893734662963225),(700,4612230984222426505241),(701,1648386740299874350),(704,106115556941876),(709,9408884439714383716527),(710,562979092895604761),(711,1148555360443424943),(712,1144045712428351662),(722,20937876497283977440856711105467531303),(729,21104029996757999467943174895263260718),(731,95118293082248),(732,17114833101),(741,63475837256996001871011892),(742,1098999269451997332),(743,70126147096801535897665589),(744,12953198727),(748,1112490274037334068),(751,125909249368197),(754,950363987329343654),(761,454892702778335252),(762,38387896237737305700835372),(764,140203236565127),(766,9298194966416557285481),(767,604183654732187160241427783732),(775,1144014920800567422),(777,36876517584274087544807477),(778,4095636594410358423596),(779,9445872510600199282876),(784,1139516820878950452),(785,73751559392985784054349876),(790,3837197513300155637798),(792,1010196854899879905402200621122),(793,4612230989719984816164),(794,450654305036616288766047723545),(795,828760199649271860),(796,140200686059572),(798,4464575975085928947734),(800,4280108551390592573478),(801,70126220505428727356121113),(805,269902968640626434001976442908),(809,1153061708849963198),(810,1153061708313116862),(811,140752857964720),(814,8449437545957482864692),(818,2150170653798176453410861072367660),(819,869295895434625085),(820,1031424931324395572),(821,1787965337157812228),(822,846779544820154508),(823,1751958533056086060),(824,1823994134176776196),(825,1842008532686258180),(826,69827377741871),(828,1148515222295814196),(830,3285261),(832,3837386691973973729321),(833,69826370822199),(834,3219739),(836,990907380098187316),(837,3350817),(838,70126220757660545743331415),(839,134155922612429),(841,11601962840638541921971008097147377341580806832169),(843,3252519),(844,9002857885316863393844),(845,98531513050719486512644174),(846,1067422939064770652),(847,1769972931565568044),(848,38387232159450402621153321),(849,1783483730447679532),(850,14352044320389790793794),(851,1819512527466643500),(852,1842030525603495980),(853,100616656429108),(854,990907379896852532),(855,3285297),(857,3350833),(858,1112492474402644020),(859,67294743390343628106073905321132367893),(860,140200686092433),(861,9408839381174766108724),(862,9408947493957323702462),(863,5839020087),(866,9076667382909313032244),(868,3350847),(869,1031430428882436148),(871,671110015247155224),(872,68177841881175),(874,262470492332655769768214151186),(875,77078245471472032650027060),(876,3252551),(877,3318087),(879,14942340130748496445506),(880,1787978535861379090),(881,14610298737421724516418),(882,1040457421158686772),(883,8449491592452351623220),(884,1148513574035103796),(885,32039854998555396720312336),(887,68726724976693),(888,3318109),(889,80273342496875),(890,103366442246196),(891,262472305979671133941301526556),(893,1026900988382969956),(895,92370050850869),(896,864771401797632064),(897,1134987379439861884),(898,990912327699300404),(899,1143994578694602878),(901,100615448461398),(902,80273342496854),(905,819735405523927094),(906,391851654649405462),(907,1035908187637710950),(908,80273342496792),(909,80273342496864),(912,4279883343371408973829),(913,70126220505419381507285014),(914,314468205850217692773990211606),(917,657604719426961424),(923,2150158270771006118243477641109550),(928,8322490464),(930,1148524020469522601),(940,299612320325443395514253123604),(944,15053034108739421585474),(950,67625804152854),(956,563013729055580196),(961,14499438108649850052614),(963,549505679489425461),(964,125908847050900),(966,572025878662783005),(967,8117432152838212714560),(968,140203236368577),(972,140200686051497),(973,3984965149811403989012),(974,4612140932571314167849),(979,563007134804353069),(985,262474118076930293647676858374),(992,1035920281392980064),(998,14905541226988472623148),(1003,1491011),(1010,1071986469257216049),(1015,1134992872366907445),(1021,468430991934283783),(1026,19275956037725488262696618093675855876),(1028,19275956037725488262696618095085256710),(1029,423386197419933718),(1032,119860593524856),(1033,468430992672546863),(1036,80273342496888),(1038,69825095983126),(1040,121509860581509),(1045,391851654649405465),(1052,851250156950986860),(1056,2150187984959132326649424527958022),(1058,1148539963723669676),(1063,391835709247488007),(1067,1148555359436914881),(1069,69827377619015),(1071,572025877991931983),(1075,463924093772251215),(1076,572024230267854903),(1077,69827377741886),(1080,140753461649553),(1081,51682885394454),(1082,34088551882774),(1083,21104030033902548208114913833243803676),(1084,572025879938170940),(1085,584377824726676274136057512110),(1086,1044961022799282309),(1087,562979093835128857),(1088,9408965499556988379308),(1089,12953575596),(1090,495453140528439366),(1091,1031438677770051719),(1092,9408695258289840373905),(1093,864791190523265049),(1095,125908846616723),(1098,544968543952085012),(1099,1148519072331612310),(1101,833201119059836952),(1102,572017632124526614),(1103,9445602264933595545769),(1104,9445881522748867313852),(1105,35062833733974058477264941),(1106,1035953266741813344),(1107,544965795038658580),(1108,1153060608666992819),(1109,262470492037476332793191841836),(1110,1148557008570138820),(1113,2576175541247500678897031730069529),(1115,75324599894032),(1117,4464566959640202780692),(1118,38387896273771601955930159),(1119,2150190453584585897409895756611588),(1121,1067457024059482233),(1122,609140252252868158485553291414),(1123,140200551833772),(1126,463926291520200745),(1127,69825498669118),(1128,1144045712428294318),(1129,1148553159809441949),(1130,2576175541247500678897029045526553),(1131,869295894495019144),(1132,77077581316609641717039261),(1133,119688342114800850189107244),(1134,76773800101006713975611528),(1135,127558718603428),(1137,13540387581146570522690),(1138,274854729019115366590001463342),(1139,10469769281),(1140,7121298997547969659037),(1142,1067421839351775292),(1143,178125984538633),(1144,522450545815232548),(1146,572010484829143110),(1147,34088551882790),(1149,3837377660034230853670),(1151,1153027620231053373),(1153,4685909891719534927897),(1154,1153027619828400285),(1156,727940178971566247381821734952),(1158,127008962322565),(1159,4949479939901214698630587385962646),(1160,563000534983155748),(1161,391843407506776071),(1162,77379812726483349178138648),(1163,4949482416688578096552797654696052),(1164,468430989786751023),(1165,9408965512754617892927),(1166,85768349949977),(1169,114363102208145),(1170,1148538865957093533),(1172,9298203975272126283900),(1173,105563586043929),(1174,69825297104947),(1176,9408965512754617868478),(1178,9224227824150620070042),(1180,30240126844950),(1181,1010197459362812227416389943362),(1182,563017030409134125),(1183,572025879535558743),(1184,120958896808083),(1185,7674638263315883761806),(1186,4686036011199792324653),(1190,9224480056518695641235),(1193,138553766912117),(1194,8523260544995784310824),(1196,122055791108238),(1197,4058752127208035762198),(1199,1148544913941913769),(1200,114360954527880),(1201,106115557081245),(1202,314470321470415540720478142508),(1203,4612235521360380043309),(1204,32039854985043497856811012),(1205,454892702778163205),(1206,9445602261634725052573),(1208,3837386660635610390535),(1209,1153027620096901265),(1212,423386198426460181),(1213,572025880273715260),(1214,9224227824150620029085),(1215,9408708773487305965734),(1220,77682892875752679025655998),(1221,114361021636743),(1223,1134986279256858649),(1225,38387195225429858958237718),(1227,1134992876326625305),(1228,9445872504002324045969),(1229,140203236270257),(1231,139101174472878),(1232,9445881518900173586611),(1233,69827377872958),(1234,1153061707239055532),(1235,463901001746030614),(1236,9445881521099733975212),(1237,797194311400980488),(1238,1135012667535925273),(1241,4612172464368527310884),(1243,1031444725285232788),(1244,106115355779217),(1245,14647012062339038109700),(1247,47833453633555),(1248,8523251547150365376678),(1249,21103644601263457654040081686669410348),(1250,567043036661311792361541771398),(1252,106115690905654),(1253,34088551653395),(1255,4612235521360850067533),(1256,936862533758886028),(1257,140203236565190),(1258,981897982156210240),(1260,544994935452770372),(1261,572025878663061551),(1262,936845490053587077),(1264,1153061705292939440),(1265,8043699247228908609669),(1267,33539064520742),(1269,391843405828882440),(1270,138546250604604),(1271,262462633392378466706752110620),(1272,1148553159809441964),(1274,105559558955033),(1275,68727262240860),(1276,53836086856229600729910086411296735257),(1277,563013731270230075),(1279,7674638254519052542072),(1280,69827176046639),(1283,4685864843627626668057),(1288,140200686092464),(1289,32038895664264827462058000),(1292,342311506240749574),(1296,138546250604636),(1298,1153027620231151761),(1302,4280131070491999150116),(1308,572010484829044787),(1312,4280113054993441464356),(1316,8523702366),(1318,69825297129531),(1320,141295700901952),(1322,468430992873545735),(1323,1044943978355630216),(1326,31434395847454166983286789),(1327,423386197419933721),(1329,3837377657284981891077),(1330,454896551404675113),(1331,981897982155816976),(1333,572007736318550042),(1334,1144020420103487504),(1336,113811265822860),(1340,269902968788186869195566759980),(1341,8214633407304260020702206515888132),(1342,69826371084375),(1345,4058752127205888016406),(1346,119860593524822),(1351,14631444600),(1353,113809185407112),(1354,2576128491667288936085707345477676),(1355,124809335308436),(1356,144296838723706290810476723457673614475268),(1358,119688342092277903713206338),(1359,252559716987521837668862312452),(1360,12953534641),(1363,8486529194685113376822),(1364,69827377872990),(1365,8117490733720443977873),(1369,1044925280349356118),(1373,468430992672694351),(1376,572024229798355023),(1377,563017030878896181),(1379,9445881522748464226476),(1382,1044961020786016365),(1387,7674638263315883761800),(1393,140204712665245),(1394,1035925232349929606),(1396,391858252256043033),(1397,1071984268623061157),(1399,1153061707239112879),(1400,19948751844240868136501252),(1401,135255434215631),(1402,1148545463832297679),(1405,69825498636355),(1408,262460819745340580137078677510),(1411,119860593524832),(1414,4686035998007800373303),(1417,562982942461566996),(1422,571992890830938160),(1423,1153061706366836926),(1424,571992890495377430),(1426,923334691171475592),(1429,140204712960220),(1434,572013781216305199),(1437,1148518522240155798),(1438,8523538499),(1441,727940178971584252433408524294),(1442,1040457421293019305),(1443,119860593524760),(1447,563017029805056045),(1448,8707908163811694452869),(1449,563000534513369133),(1450,391858251249369095),(1453,9408965508355497320620),(1455,604178215008585621648817725500),(1459,391847256133115929),(1461,572025878663061566),(1462,140203236565158),(1463,463904850170945558),(1470,1144000075715584025),(1471,3800452665381587591193),(1473,572025880273846364),(1475,70126220757662195010773079),(1476,609136019573626447386241253544),(1477,572010485164728400),(1480,454896551270432809),(1481,3837138962656105013265),(1482,144296838723706290810587421937615168020501),(1485,14462814842529937571886),(1487,563013732344012859),(1488,4095641094161963606038),(1490,292763115253374996),(1491,3726535066004918345748),(1497,140203236311206),(1501,139103590449316),(1505,1153061709118496958),(1508,9113790580479540109508),(1509,1099008066954502340),(1511,98530332310453589293457414),(1516,981897982156128310),(1518,1135026966690889852),(1520,1148544363783618662),(1521,124809335333012),(1523,1148549309572448413),(1527,125907236135081),(1530,140754602934447),(1532,17114325164),(1535,59243416400319521383055493),(1536,563009333223759925),(1538,2150098845719558045365482201071620),(1540,4280113056093489889316),(1541,633902372972501819284898897945),(1542,792729751416569992),(1543,12483698857),(1544,3800421122591875735577),(1545,95669055627419),(1554,140202699489376),(1555,454899300049502253),(1557,8117414164831203991700),(1558,139647641436257),(1561,855785096552456327),(1562,100615448461408),(1564,572024227247915055),(1571,9076843046387410395302),(1576,1143993478645817369),(1577,172884213794315999365151217887529065201710),(1579,572024227046481959),(1580,8781695123062088728678),(1581,1148549311250399352),(1582,15369609380),(1584,70126220505421030774726681),(1586,1112516666678870180),(1587,1135007721545826428),(1589,171519926963825246001728762837231802195990),(1590,1044949475913162761),(1592,262474421489161483201370275844),(1594,936862533758886024),(1597,8560329682332012560534),(1598,307041168638461097597651427356),(1600,70126183976778884971831441),(1601,1148540514217672758),(1602,122106193731488467680346156),(1606,15503843494),(1608,1148557009107083447),(1609,1153061699789250623),(1613,1026913082138239072),(1614,1026913082138239000),(1617,105561170124825),(1620,131407143190700),(1622,1153049061848645807),(1623,100059920646169),(1632,563017031751532604),(1633,8560226112736332939399),(1636,9335151509363719110844),(1641,10469777473),(1642,8560226107788530868359),(1643,1035953266741813272),(1644,1035920281392979992),(1645,9371981909726180876393),(1647,126454307012705),(1648,1022421581367271574),(1651,522450546083667988),(1654,124809201172684),(1655,33551602663466231138934790),(1656,983105),(1657,819740900598399001),(1663,127005875118215),(1666,423386197420032007),(1671,4095636590559383044100),(1674,15504023716),(1675,7637807827212045525128)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2727046 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcb6268832d105d 0x5041c8815d06ad 0x97c32f82cf08a2 0x229c0d08c088283) (w 0x135c29085eb09c6 0x214094806a8343 0x1a6c1f38abb0856 0x1ac433d86dd047e)) (q (w 0x24c338866b0ce6 0x1a4030872d0e1a 0x55c0e7805300ce 0x5040d0814902aa) (w 0x5e40c281870a76 0x148426b83a3110a 0x6ac3a787db1006 0x16142b787f104be))) (q (q (w 0xcb2049c57d104e 0x197c1b1839504ce 0x7ba0a0c7db0bda 0x50416783170346) (w 0x15f42c28093104a 0x94a049c7f104be 0x1324542414190e2 0x208a0d1c459163e)) (q (w 0x1fc432f80930282 0xb643b740938e9e 0x197c3a78363025a 0xc7c41343179046) (w 0xc5c3d487db1336 0x24e3f880930e9e 0x258c41782570edd 0x151c4f08317933e)))) (q (q (q (w 0x7dc301835d0cbe 0x25f43b7431f8e9e 0x151c39683170252 0x266c13182790c36) (w 0x180c1ae831f1542 0xe1a18fc74f1046 0x68c4b682f511da 0x1dbc1ae865f144a)) (q (w 0x1d3c41182c9025a 0x19443038aef049a 0xd7432f831f0b0a 0x2b1c41785e90c06) (w 0x197c18f81e50b0a 0x11ca0d1c0930fe2 0x1b1418b85851342 0x180c41181a30e8a))) (q (q (w 0x1fc432f809306ba 0x3302049c82d0e9e 0x84401841a3893e 0x1fc20b6c16d09ea) (w 0x16fc31442118606 0xc3c24f81e88593 0x208c3b7882f0607 0x33b42ae820e862f)) (q (w 0x95c3a7420f896a 0x18ba18fc76f105e 0x1c7a196c5ed061e 0xe8e39f8387826e) (w 0xfc61f8868f07a1 0x173c1d4844f110d 0x14d41da846704e2 0x1745c5873c8857))))) (q (q (q (q (w 0x4dc396871f14ce 0x2e2c3af44d1825a 0x1d3c5a3820d00ba 0x4f44db44d189a2) (w 0x2d1c10684650a8f 0x299c09e87048c5f 0x18bc09681370e3e 0x148c404462f876a)) (q (w 0x182456089db0706 0x1743c4873d0152 0x30442408465093a 0x1ccc533873b00fe) (w 0x4dc39a872d0e3e 0x17b405384cf025a 0x10da33dc4970c5e 0x1824560838305be))) (q (q (w 0x1e24054805d0ebe 0x83424e849908ca 0x1d743ab8b470eaa 0x29c31785ed0cf6) (w 0x125c26e811d099e 0x116c22a844f09a2 0x10de22d83110892 0x1e24317802d02e1)) (q (w 0x144c2eb8b83092e 0x153c2ae85951252 0x274c5e582ed0112 0x17ec21b84db1a2a) (w 0x115422d8535076a 0x255221bc3d5089e 0x1e241cc80a9114e 0x704561849705ea)))) (q (q (q (w 0x34540a486091706 0x1d7463087e889a3 0x145c0de84d1105e 0x168c2ca859f0186) (w 0x2434044854f0aba 0x34544e98bcb168a 0x14d41da85fb0dca 0x30e21b81ab07aa)) (q (w 0x113c1cc85770e91 0x2b0c2cf85a30c7e 0x153c0e082f50c12 0x35c42f82de837b) (w 0x1fc21ccc63f0282 0xe6425f87db059a 0x6f444d82890b8a 0xc343c480a9114e))) (q (q (w 0x2b0c24b849d0932 0x30c0d58b830382 0x5940a480a70bd2 0x16542a78609086e) (w 0xe0c19141bd8b3e 0x2a5c09b80a90e66 0x94c5c5893f092e 0xe0a129c5e90ef2)) (q (w 0x12a41918a970152 0x1d5439f8b8b127e 0x1e343bc82530e9e 0x17ec0de84ed19da) (w 0x115422d84490a6a 0x17a406183b5089e 0x10dc0b28149014e 0xd5c47f88f0837b)))))) (q (q (q (q (q (w 0x4ec3a4889b0cbe 0x2f22129c5e90e3a 0x197c32a89f10b2a 0x1ccc10e87268733) (w 0xe6425b81370e6a 0xe665f78357059a 0xe644ea805d0ed1 0xbfa1ccc5fb0126)) (q (w 0xdb417fc9110152 0x16341cc83d5860a 0x116c29a81c304a6 0x2fbc0d5844f08aa) (w 0x29c2f480c3076a 0x22421b81650292 0xed41ea4253837a 0xbfe17f82828733))) (q (q (w 0xf564ea89250ed1 0x134632f8357113d 0x27543b484a907a9 0xe6417f82f509a2) (w 0x113c22a853504ae 0x5242f483b517de 0x6f4044843702ca 0x54c15f44d184a6)) (q (w 0x2741fe804b0322 0x1d1c30188c7118a 0x832025c0a9114e 0x2d1c02587890952) (w 0x14d42fd825309a2 0xf8c227845508b6 0x5940a483b517de 0x6f4044843702ce)))) (q (q (q (w 0x1234168862e8097 0x194432788c706ae 0x2e0c259875e82a7 0xe8a0c8c62f092e) (w 0x6f624b84a9065a 0x1c9a106cb831859 0x50452f8253826e 0xe0c133824a8283)) (q (w 0x1d543af87470c12 0x127426780d70282 0xb342bb889a81af 0x8341b680d70542) (w 0x1bbc0de87890152 0x7540bc81530322 0x16542cf8481039e 0x176c676854f0b46))) (q (q (w 0x12c63288df09e2 0x116c29a85e9014e 0x6ac1f1844f08aa 0x30c1da843717de) (w 0x30e4c7875c8097 0x35e25884a7041d 0x12c0a0c3110185 0x1194138404b88b6)) (q (w 0x6543ee415388ce 0xb040a4871b114e 0x1fcc12f88d703aa 0x6462f4853506da) (w 0x2bc3c484a90ee1 0x56a0dec7510152 0x229c4f581f905fa 0x1f7406887591626))))) (q (q (q (q (w 0xdb40c887f3059a 0x14d41da84dd037a 0x2c1c3a8883707c6 0x66c41e85e90356) (w 0x113c0a9804b1046 0x4d43f9420f88aa 0x1d441f1820f0d96 0x54c025845b0e5e)) (q (w 0x1dc2107c455089e 0x2c1c09482d18a8e 0x12c3a8845b0e5e 0xc4622a844f02a6) (w 0x19d440482fd06c1 0x20fc25b886b0706 0xd6c02e80f50242 0x1dc43f987dd018e))) (q (q (w 0x213c1b689eb01ce 0x16418881bd0252 0x201c29a83b50f56 0x1cbc5838751106e) (w 0x20f42f4882308b6 0x113c0a9804b0336 0x2ec3c4412188aa 0x4a43b843118952)) (q (w 0x2c1c090820f0622 0x54c025872f0ea2 0x12e22d8455089e 0x73c3ee8149114d) (w 0xf940c8804f059a 0x1e24060871b00c2 0x97c02584a90622 0x14d40de836d0fe6)))) (q (q (q (w 0xed40cd883d0bd2 0x5245668628809f 0xc3c43f858d0b7e 0x14d41da804f0ee2) (w 0x66c41e85e90ea2 0x18436589f4809f 0x1e2435680bd0e36 0x15a2090c751076a)) (q (w 0x125c23781298842 0x66c41e85fb0242 0x178c1da85390a9e 0x14d4027816511be) (w 0x198a027c04f05a2 0x303c0f78cad0b1e 0x4f43738275059e 0x31945f7819b0bf6))) (q (q (w 0x59446f85db076a 0x18466141218a6a 0x2f4107c3f70323 0x4841d687890d5a) (w 0xed40b28c5d160e 0x13c0cd804b0a6a 0x20fc30485568243 0x197c0a14275907a)) (q (w 0x4ac3f9825f04ea 0x1d4429a8771061e 0xfda13ac19b107a 0x64413a80c10176) (w 0x9d61da85350096 0x1fcc12f865f0b5d 0x20fc2c18c0105a3 0x9d43c484971706))))))) (q (q (q (q (q (q (w 0x31742788b070a9e 0x20f40258535076a 0x9d6090804f0336 0x14d42c1839905a1) (w 0x66c41e85e90096 0xb4613a81490242 0x7bc196c33f12f9 0x178c2b785871346)) (q (w 0x153c27685ab0bb6 0x2ec3c484971706 0xbd43f9877104be 0x20fc17f83990b1a) (w 0x66c41e85e90bf6 0x5243a8812117de 0x14d4025819107ee 0xb4413a8167076a))) (q (q (w 0x97c32f865685a3 0xbfe18282fe8747 0x3444a28a951139 0x11cc4d187dd0696) (w 0x21ec41f856f0426 0x1fcc12f83a30b56 0x157c2ea85e305fe 0x2c1c20183b30d1e)) (q (w 0x48413a814905a2 0x12c29a85fb009e 0x208c3a88837100e 0x592027c19b107a) (w 0x237c1d985df0856 0x17ec02785e108ca 0xbd408a404f8a6a 0x163441f87710382)))) (q (q (q (w 0x20d460887dd16b6 0x153c579843b087a 0x5b401583e50292 0x237c27683b304e2) (w 0x11ac23485cf04fe 0x17742f0846708ca 0x14d41da85fb0bae 0x66c41e88230096)) (q (w 0xae3a8804f0f56 0x304432f89a50fb9 0xf2c5c18835107e 0x1e241f284970876) (w 0x15840b8802d004e 0x12c29a83b50a9e 0x52417f87f30f56 0x20f40158751009e))) (q (q (w 0xafa090c8230336 0x169c0bc816d871a 0xf0421e850b0b56 0x2d44013835307ca) (w 0x13b426a85e30baa 0x9c62fd8535076a 0x20fc0be83611345 0x2bac2b785830a12)) (q (w 0x1de4138817103e2 0x20d43e08c110fba 0x4842768bcb09aa 0x12c29a83b50bf6) (w 0x1fcc3d585e9106e 0x1d44027814905fe 0x208c0cd883d0056 0x12bc2c687708243))))) (q (q (q (q (w 0x20f402583b50466 0x9d63a8804f0336 0x5c40f282590649 0x1dc425487890182) (w 0x1fcc02585350b1a 0xac3a8804f05fe 0x9d4583819b107a 0x20fa13fc1210292)) (q (w 0x12342478b8310ae 0x5c40168789092e 0x9fc5e582ed0a9e 0x1fcc0908275160e) (w 0xed42fd814905fe 0xac027819b107a 0x3d42e880748243 0x1e24060871b0ee2))) (q (q (w 0x1dc417a84a90622 0xbfc2c682830fe6 0xed4278856118ba 0x20f43a881210a6a) (w 0x1d601581bd0336 0x9d632985931261 0x236c284427f918e 0x1bbc15388bf0cd6)) (q (w 0x53c13f883f0c12 0x6f442780750296 0x31940158837100e 0x237c26a85db0f82) (w 0xed427885610a9e 0x208c60887dd0a6a 0x1eac0908d15106a 0x20f42f48751009e)))) (q (q (q (w 0x10c16340758336 0xf34022c3e5008a 0xd4c06080bb0e36 0x1dc424b87f30f12) (w 0x182416e8b831586 0x178c632802b0096 0x13c42b0854f11be 0x30443ee8535076a)) (q (w 0x1eac68a88351046 0x66c41e8751009e 0x48462e8075160e 0x231c26586588057) (w 0x2c1c015883f0b06 0x158460887dd00ea 0x237c27888350bb6 0x4846328d1518ba))) (q (q (w 0x1eac4118535076a 0x7ba015c751009e 0x132c22383670102 0xecc58340758b06) (w 0x16aa040c5db0c32 0x31742af81491356 0x48629a8659184a 0x4842c286e91239)) (q (w 0x14c1ec80750102 0x231c3d587510bf6 0x136026854a8243 0x196434485db122d) (w 0x1dc2c184ef0362 0xf941e0804d07a2 0x20d43e087f30242 0x6740528273118e)))))) (q (q (q (q (q (w 0x12c29a83b50bf6 0x66c41e85e91046 0x20d2090c02b009e 0x1d41e083cb0c7a) (w 0x34402787ab0096 0x1d4441181210fba 0x12dc48d82ac8297 0x6045418a5f0ade)) (q (w 0x3443d588350f82 0xe9c11785e6829f 0x17e44e983b902a6 0x2040a784db0d1e) (w 0x17ec09087dd0296 0x13c41187510a6a 0x5ac27840818056 0x31b40da41218ac2))) (q (q (w 0x1f0406881810c7a 0x18040a487dd106a 0x12c0408c650c06 0x1d4402787ab1046) (w 0xed429a802b0242 0x4f408087708103 0x2e0c31484970f12 0x17542eb84ed0a9e)) (q (w 0x17a429a83b50bf6 0x20441f86090056 0xaca080c19b107a 0xea461a83cd19aa) (w 0x188c3c4816f02a6 0xc243b8813d0702 0x2e0c314849705ea 0x12c2fd854f0abe)))) (q (q (q (w 0x66c41e86090bd2 0x1fcc1b28101009e 0x484040883f014a 0x52e1da85350056) (w 0x8ac61a81a50565 0x13c42d385b102de 0x29433183650296 0x13c0cd804b033a)) (q (w 0xed429a802b0242 0x1c920a5c1010102 0x3443d588350f82 0x1c6c0cf8c46829f) (w 0x1e2430e80bd03de 0x54c5c18497051a 0x2bcc1dc854f160e 0x136c68a868f1796))) (q (q (w 0x4040a587dd029e 0xac0908081107e 0x208c0cd883d009e 0x14d41da85fb0ea2) (w 0x216c28288e48057 0x297c4818a49113a 0x2e0c1a6849d0932 0x12fc15087d716d6)) (q (w 0x5ec3db404f81a2 0x12fc2ae854f009e 0x25940fa862c8103 0x40615087d70302) (w 0x6cc04181f51425 0x1c8c0a482a5036a 0x14d408087551a2a 0x20e25f80510eae))))) (q (q (q (q (w 0x1e2405482890279 0x40c0a482a308ba 0x33642928d150e46 0x276c435893f0106) (w 0x127424c873f0382 0x2c345c18497093e 0x1d743ab87430bd2 0xac29a84bf0102)) (q (w 0x4f2040c55d0a9e 0x54c3c480a9114e 0x2acc4728149083e 0xa843eb853509ba) (w 0x149408040839052 0x2aa4435834d0106 0x1dbc0e084cf00a2 0x125c24f849d0932))) (q (q (w 0x20441787a91706 0x15742af854f0056 0x2514377824a8103 0x182415087d704ce) (w 0x4065c18499093a 0x20a081c13d07d1 0x133c16f8aa9064e 0xbd408189450202)) (q (w 0x127424c876f0382 0x20bc5c18497093e 0xac15087d71052 0x2042ae855f0a9e) (w 0x1c641e783e48107 0x250468a890d038e 0x40417a8755071e 0x97c0e488830382)))) (q (q (q (w 0x127c3ab87490e7e 0xed45c1804f092e 0x15842a7804b0a6a 0xac0418b0d0102) (w 0x22742828852809f 0x3446308a5f1206 0x20c25f804f0eba 0x13e01585350aba)) (q (w 0x297c48189930289 0x842040c4bf01a2 0x202041c82f08da 0xc3ae81018162) (w 0x2a62081c1ab0106 0x2c40408827166a 0x52e13382a10fae 0x117c560840905bd))) (q (q (w 0x52c3a78755097e 0x1de44fb85c7012e 0x125c0818609128a 0x229c0548789050a) (w 0x6ac29c85ed04ce 0xac15087d70096 0x13b426a85e11796 0x13c27881490bf6)) (q (w 0x1d7204bc535076a 0x2e2c35083db024a 0x1d5466c8003097e 0x1f5c3a787570e86) (w 0x60468741038542 0x240c0408d05113a 0x49625f80d114be 0x1ea441385250199)))))))) (q (q (q (q (q (q (q (w 0x2c405581251052 0x2a43c484970206 0xac3eb8267114e 0x17ec27685e11796) (w 0xed402784f10292 0x33615080970a6a 0x6040da8c6d0a15 0x1ea441385250207)) (q (w 0x3442928724824b 0x22740bf8cee8297 0x202c2048903099a 0x213442985e90c12) (w 0x53e06884bf0296 0x53c07d83350f45 0x4f454b414f8006 0x90c43b873f092e))) (q (q (w 0x1d743ab85e9161a 0x49400184bf029e 0x13540a48097019a 0x13c2768bcb09e2) (w 0x12c29a83b50bf6 0x13e15087d70056 0x1d0c3aa8cd90205 0x1fdc2c083ae812f)) (q (w 0x4845fc813919be 0x214c42a8733022e 0xed409b8103109a 0x1f5c015804b0a6a) (w 0x344001804f0542 0x12c04b802b023a 0x8a066c3b50a6a 0x1ae413182d90cae)))) (q (q (q (w 0x2fe409c87f70cbe 0x213439981170242 0x336c08e81370a4a 0x25c06880cd067a) (w 0xac0258535076a 0xc150804f0fae 0x21044e78852812f 0x2ba415584cd0a06)) (q (w 0x16ec2da85c301a2 0x1cda066c5430b82 0x6cc24e849913ce 0x219c14586270c52) (w 0x1d5466c875d0302 0x13b42a780cd0e86 0x17042a184d516aa 0x25c2e185b50b76))) (q (q (w 0xac29a83b50bf6 0x25e00182a10fae 0x1c3c3a48b9f0d3d 0x7cc2d7857b0cbe) (w 0x14c0db82371232 0xf041e1856f07ca 0x6042f486810a12 0x1d7c3aa8cd90eba)) (q (w 0x159a066c7570e86 0x34452f82ab099e 0x2fe44c489a88207 0x1fda08bc7b90682) (w 0x4e466f8be111a6 0x40c08b818110aa 0x269c00541178a9e 0x45c3db89ad10a6))))) (q (q (q (q (w 0x153c2b080cd01a2 0x237c27885db09aa 0x25c0a48c6518ba 0xac0258535076a) (w 0x179a005c003009e 0x18cc303848d0d76 0x159c3138749168e 0x8b424b85110206)) (q (w 0x54c4e28179044e 0x274c185860116da 0x153c2f48af50bf2 0xbb449481490112) (w 0x136c68a868f1796 0x14d41da85fb0016 0xa84027802b0096 0x110406b400b8006))) (q (q (w 0x22b432d8b2b0b4e 0x14d41da855d0b72 0x3362ea86bc812f 0x24c3a781390055) (w 0x2c06bc04f1062 0x52405181648017 0x45e26580cc8207 0x2fbc5fc411d8b06)) (q (w 0x47608e83b50016 0x13c408e827519d9 0x176c2ea853518ba 0xed40058bef17f2) (w 0xa1408185a4823b 0x5942f682670292 0xc0426c87fe824b 0x214c00c823b12fa)))) (q (q (q (w 0x288417a82db024a 0x2c449c8875050a 0x1f5c45380af0156 0x136c2f185db0542) (w 0x59413385ed0292 0x97c508401981a2 0x643ae81030e92 0x99c0a4828505ea)) (q (w 0x2a5c24b81650bda 0x5240b288a70152 0x2fbc0278bf9023a 0x35c001800b076a) (w 0xf0419b820c8033 0x17a401586270eda 0x13c42a7875f01a2 0x219429a83b50112))) (q (q (w 0x2c06b8003009e 0x1bbc186815a823b 0x2a409e80e71626 0x125c24f8a970efe) (w 0x17a4068854f023a 0x217442a875f09e2 0x136c00c808910ca 0xac29a83b509ba)) (q (w 0xc00581ab009e 0x1194215401981ae 0xc043c18b9a823b 0x4944298a99030e) (w 0x2db43c484971442 0xa1410d82db02f2 0x2ac0588b671272 0xa843eb88a70152)))))) (q (q (q (q (q (w 0x13c04481490006 0x59408e82670bda 0x2c2ef853511be 0x3442fd80190766) (w 0x12a448a412581ae 0x2a412f865f0f12 0x2b445387490e7e 0x474092875d0206)) (q (w 0x177c0a4808902ca 0xc00c88df0766 0x13c00581ab01ae 0x2e01585350bf6) (w 0x211444083391269 0x1864254848d0922 0xefc2784019918e 0xed417f83050292))) (q (q (w 0x1d7423484970a6a 0x245206bc74f0006 0x18fc00c865f0746 0x97c1da8bef0a6a) (w 0x1d7c25f81e68207 0x1d2444d825f0206 0x1d1c001875d01ae 0x125c005802b0e9e)) (q (w 0xb3433341038356 0x16ac2b7893f0fb6 0x18245c18cc10a9e 0x3204061412584be) (w 0x49441787e9170e 0x183c0c6412584be 0xd4c1668c650582 0x14d409287eb0112)))) (q (q (q (w 0x2fbc005802b0096 0x2782092c25f076a 0x197c12f856905ea 0x1fa400c8bdc829f) (w 0x16c40a1854f029e 0x14d4092865f0746 0x2fbc24b800b0096 0x11b2092c25f076a)) (q (w 0x12c29a81250aba 0x20c2558282824b 0x2eec00184b10292 0x14d41da861f0aba) (w 0x23441f240838096 0x16c42d381c50492 0xbfc3ea414f8cc6 0x70c15f415b8fd2))) (q (q (w 0x12bc495416b8376 0x5ac2d5858319da 0x53c0ad88c70032 0x13c42ea85e30292) (w 0x14d42fd84ed1796 0x2fbc234800b0096 0xac0418103076a 0xe04381414f824a)) (q (w 0x189c25a8bdd0322 0x5ae24b8607091e 0x5ee5ee82ff13a9 0x5ec25487ef0ed1) (w 0xa1414480af041e 0x17ec4a685e704ca 0x5240ad816b09d2 0x157c0b3800b08d2))))) (q (q (q (q (w 0x20c092814f0a9e 0x14d402585ed0206 0x2e0c4d6416b876a 0x56c0b586030112) (w 0x40c23484970016 0x153c092802b0106 0x4620b5c149029e 0x19c01883e5020e)) (q (w 0x6441d683810756 0x33b4254892a8063 0xc623783650062 0xc43f48c010fa9) (w 0x153c2af816b11be 0x40c0928083029e 0x12c29a83b517de 0xc624b800b0056))) (q (q (w 0x2fe45ec85830cb1 0x1d9c3f584a91906 0x1fa43a382571706 0x132c5ad4083892e) (w 0x176c00c8ced0b06 0xe042388c748207 0x4dc676873d14da 0x40c400877f0952)) (q (w 0x125c12b8b831802 0xe044f183aa8207 0x1df413185d10952 0x4e43ff812d0186) (w 0x160c5a341038206 0xd8c32f80190ca2 0x1d745c187490ebe 0x1584041810301ae)))) (q (q (q (w 0x237c27885db0a9e 0xed46328c5d1776 0x2c015804b0a6a 0x160c1fd4083892e) (w 0x1a743af41038ade 0x33643aa884504e2 0x9c1f283cb0876 0x2d1c0818aeb02e2)) (q (w 0xc3c39f84af0952 0x35c3ae87491222 0x12c29a83b50e9e 0x52401884970056) (w 0xd4c0b640d78106 0x17542f18ae50cc6 0x40e27685ab0b4e 0x153c5c18a930281))) (q (q (w 0x17ec1e5843d0206 0x9c1f2800d0dfe 0x12c29a83b502e2 0x20c04484970062) (w 0xadc48741038056 0x1a343028419055e 0xf44247831f09b6 0x224081800f1042)) (q (w 0xf941f884690056 0x12c29a83b5004e 0xc40418171001a 0x189c4c741038bf6) (w 0x13b42a785a10122 0x269432c80cd0c0e 0x64007843d0876 0xfc408188c70c06))))))) (q (q (q (q (q (q (w 0x5c4006802707ca 0x12c29a83b50bf6 0x1bfc2f684970056 0x6606b80310106) (w 0x197c32682d71711 0x10c05083aa81af 0xf941d6835b058e 0x35c46885910cc6)) (q (w 0x13b42d885d50bc6 0x7fc5758207034a 0x794176856116a2 0x14d41da85fb0032) (w 0xc404186ff0096 0x1dbc2558ba48033 0xc258818309d6 0x6604181490032))) (q (q (w 0x12fc30484090a45 0x107c074808914d6 0x2f6417a810d0cbe 0x12bc25489110a9a) (w 0x1fa40ad82570ece 0x1f6c3a382d30006 0x52437f80190fae 0xac2f680310106)) (q (w 0x11bc23484970016 0x12fc45987e88033 0x1d1c3f187eb0006 0x125c005802b0fb6) (w 0xcb41d640318032 0x15bc2c8864703de 0x16c42d385db0456 0x33042a782f509da)))) (q (q (q (w 0x10e24b86091706 0x10e02189ad0eb9 0x153c041c2f50ad1 0x22443284f10c46) (w 0x198c09084970086 0x6cc2b787e48087 0xd9415981790a12 0x175426a85250e16)) (q (w 0x13b40a4816f0f52 0x15745dd800302e6 0x29433482730086 0x12c2fd8031033a) (w 0x64090846f0056 0x189a018c3b50a6a 0x13438140438bd2 0x10c5ee838100ea))) (q (q (w 0xee4303848f096a 0x11a424b85fb0dae 0x14d409088c704e6 0x25c00c8603076a) (w 0x157c2a7804b0062 0x15a409c875c8087 0x10c274862305ea 0x25c2378669014a)) (q (w 0x125c00c80310096 0x2862a785fb0056 0x10c17a84e90539 0x153c05087ff0ad2) (w 0x25c23780a504e6 0x125c00c80310096 0x163c67640438bf6 0x176c37484af0952))))) (q (q (q (q (w 0x3a63a4892b0143 0x13b407480a119a5 0x14d409085fb0086 0x640528603076a) (w 0x1d1a021c0310056 0x3dc25a40a19116 0x114437483b305e6 0x2fd42e985d503de)) (q (w 0x4842fd89f10d76 0x3a632f83b50a6a 0x320c09684af0ecd 0x2841ab874701d2) (w 0x2c021804b012e 0x14d400c81210056 0xe4200cc031076a 0x33ca018c2910b2e))) (q (q (w 0xae449f4043827a 0x149402987eb036a 0x1e843f083e500ea 0x5240b28af3079a) (w 0x117423381530752 0x237c1d983b90bae 0x4840218a970f12 0x12c29a83b50bf6)) (q (w 0xc3f487470032 0x10e015800b0fb6 0x23d43f58bf90361 0x9c1f283c1087a) (w 0x11740a9811d0ac2 0x237c27683b30bae 0xed42fd8a970f12 0x1f6c00c804b0a6a)))) (q (q (q (w 0x286021802b0016 0x1c4c3ea85d104a5 0x2a406080bb06da 0x10c12b87670142) (w 0x1d1c00187e90bd2 0xac29a83b50fb6 0x10041ea400b8016 0x27c0934043879a)) (q (w 0xe9c03b843f01b2 0xdbc4af804307a2 0x1dc21f89588087 0x9d40268ced074e) (w 0x237c27885db0bc6 0xdb402181711a2a 0xac29a83b504ae 0x11ac05485ed0032))) (q (q (w 0x10e005836f0c06 0xb5c67682631a2d 0x176c67082750e76 0x5c446f84f1026e) (w 0x180c0158535076a 0x25c0058c6706de 0x83c5ee409f8096 0x4ac3be838100ba)) (q (w 0x27c46282cd0f1e 0x14d41da85fb09ba 0xdbc301863f0032 0x12c04b800b18ce) (w 0x42021c3d90086 0x1743a4871907be 0xc0c39f836d0702 0x14d41da80430eba)))))) (q (q (q (q (q (w 0x2a42f6800b0056 0x1cfa021c04b012e 0x1d745a3830300ba 0x5c467688de813f) (w 0xf5442287990992 0x17b400c825706da 0x27c29a83b508d6 0x2c301804300ea)) (q (w 0xac054804b012e 0x125407b8880813f 0x2f72050c6190992 0x25c04f804300ea) (w 0x6423580a10096 0x1052021c00b0c06 0x31741198333013a 0xed42fd80430766))) (q (q (w 0x2c1b780190096 0x1dc2c180cc8087 0x317446f83e5001e 0x3401680251a2a) (w 0x14d41da80a10086 0xdbc23580190096 0x35c2d840258016 0x13c42f181ff15d6)) (q (w 0x2fbc176856109da 0x14d41da85fb03ca 0x9400586030096 0x10e0268044804b) (w 0x11638c81370e55 0x1362f68a390511 0xaf203ac31f0782 0xf940e381bf06ca)))) (q (q (q (w 0x12c04e80bb00ea 0x2242ae81490152 0x15840b8802b004a 0x237c01683b509da) (w 0x1d62fd85350016 0x1d41d383370089 0x13b42b081710056 0x237c01685fb076a)) (q (w 0xbac3f840758a6a 0xf04026882f0732 0x1d40ca806107ca 0x2242ae856102e2) (w 0x237c2768149005a 0x12c29a83b50bf6 0x2a42f6800b0056 0x10a026c02508d6))) (q (q (w 0xbfc38687f106b6 0x14d418f882f0176 0x1754235800b0096 0xac1b4802d0bc6) (w 0x13a400c83b50292 0xccc0b84075809a 0x15bc19f80c715d6 0x12fc322864910e6)) (q (w 0x14d414485bf00ea 0x2a42f6800b0096 0x2240168149009a 0x10a016c02b004a) (w 0x2ec32483ab067e 0x175405483030e7e 0x12c29a86090bc6 0x2eec3ae804d0016))))) (q (q (q (q (w 0x1d3c25f83b5005a 0x1d6012875f0056 0x1d406083030e7d 0x2eec054802b0eba) (w 0x24fa03ac3b5005a 0x1dd45c183830646 0x25e12b86ef0efe 0x2a4060831f132e)) (q (w 0x27e1b28042813b 0x1df405d80a18756 0x31e2f185d5025a 0xeac05d8097063d) (w 0x27406383650086 0x153c2b080a700ea 0x136c0168bbb09e2 0x9402685d50bc6))) (q (q (w 0x12c29a83b50152 0x1aa2012c00b0056 0xc341f783230a1a 0x7042928499093a) (w 0x209c3d486ef1706 0x29c47a8829105e 0x1dc21e8b5b0112 0x3401383e50782)) (q (w 0x15742b0841f15e6 0x54c08e81670a9e 0xecc2eb85dd08ba 0x2a5c3c488df09da) (w 0x14d41da85fb004a 0x2c00c802b0096 0x119c04f83a8801b 0x2a5c3c483b90bae)))) (q (q (q (w 0x14d409080190096 0x2c0068273076a 0x294495802a804b 0x34012813d0016) (w 0xa4c66440278eba 0x17ec2ae8bbb09da 0x3400c8535076a 0xc1c4e14019804a)) (q (w 0x1da44ed84bf1582 0x12741b887770eea 0x2e0c0e08499093e 0x13b4044854f0c12) (w 0xb0a016c5d50c06 0xd9401680431256 0x14d4090804b0bf6 0x4f40ce8273076a))) (q (q (w 0x29401580a7004a 0x64013800b001a 0x319405088de8033 0x9405e80c50032) (w 0x2c006812104e6 0x2e29a83b50096 0x23a006cbf910c5 0x98c02f83e50092)) (q (w 0x20ec3ad81370e72 0x328c0058535076a 0x66005883b0eb6 0x172c40c80830895) (w 0x31409440258bc2 0x153c2f185fb004a 0x20ec00c85cb09e2 0x237c2f083b50016))))))))) (q (q (q (q (q (q (q (q (w 0x4dc39c40198a6a 0x2c41d875b004b 0x9200cc01908b6 0x4b43bd402788b6) (w 0x10e0058cf0805b 0x10c3fe83290059 0x126005883b0eb6 0x3619f8b6b0019)) (q (w 0x13b43c484510061 0x17542eb8bf50caa 0x218c07489f10cbe 0x187c2fd84b7097e) (w 0x14d40908019001a 0x2c41d882d076a 0x5e40c08c588063 0x48c221843b14be))) (q (q (w 0x3c4257881100fa 0x1ae408d89ff1282 0x160409b873904c6 0xc4096877b027a) (w 0x343ad80430ffa 0x1f9c00c81650f6a 0xed429a81210092 0x9c005883b105a)) (q (w 0x36005875b1076 0x17ec3c482930c75 0x9e258802c8033 0x13b42ed85e10032) (w 0x34430855d1776 0x1d6c29a83b50bf6 0x1d6a006c00b1076 0x66005883b004e)))) (q (q (q (w 0x16aa013c12d1075 0x328c4b1824d0b0e 0x12a42578a8f1022 0x14d427480270ef6) (w 0x9e005883b0eb6 0x2184018cc010ff9 0x4dc4e887388087 0x2a3c4088963049a)) (q (w 0x12601684a90216 0x13b41d9854f0086 0x14d41da85fb004e 0x6424b883b0eb6) (w 0x20ea013c00d0016 0x13c42a780310092 0x14d41da802718ba 0x6443084970eb6))) (q (q (w 0x3002013c00d0016 0x123462d40318a9e 0xd5c32f89f10ca2 0xe3c1c082d28087) (w 0x248c13189ff1106 0x4dc25487391022 0x134c09684490ef6 0x1ff40218863097e)) (q (w 0x13c42ed85610062 0xed46328c5d11be 0x20b441d875b0a6a 0x2c00c8861092e) (w 0x5c2013c027001a 0x1ce4491826313c6 0x1dec4088a8f026e 0x23439c4031825a))))) (q (q (q (q (w 0x2bac1048445026e 0x2a3c408803103fe 0x4b43bd84a9095e 0x1d6c41d800d004e) (w 0x2442018c5350016 0x52401887fd060a 0x125c00c8861004e 0x27fa006c00d0016)) (q (w 0x1dec22d8263111e 0x1d6c09b812d0e72 0x1ff4006800b1076 0x2c3ad883b0272) (w 0x6625f889c801b 0xd3a013c4bf0485 0x117c364847b01a2 0x1e8a018c8e51276))) (q (q (w 0x10e3d580fb0272 0x1d0a024c1690539 0x1b453840438086 0x12bc555404b8cf2) (w 0x1d60208b00809b 0x23c203bc2f719cd 0xf443a408383e6 0x16fc5a9403d91ee)) (q (w 0x2760fe88a2812f 0x21d434a83450959 0x99c0028095083a 0xd3462b88f6800b) (w 0xdd447781b8812b 0x189452084e7039a 0x80436982f90bd2 0x7341ba81ea813f)))) (q (q (q (w 0x1a5c04f8b830aa2 0x1a6435181490086 0xa8417a82f9053a 0x17a44b383b704e6) (w 0x117417d409f8c12 0xfac42d84a311ea 0x18c37885f50e32 0xcfc1a187cd152a)) (q (w 0x7041dd84970aa2 0xe0409e809f12f6 0x9cc3ab874b01f2 0x6743a9896709f2) (w 0x18e3a485e90c12 0x25ec04fc49f0ea1 0x1d24031873f0612 0x18c4ed875080c7))) (q (q (w 0x147c0a38c9c80c7 0x732031c19d00c6 0x28617c823906ea 0x23bc0be82010da5) (w 0x102c05081b90366 0x1a640a480431812 0xc2439f813d053a 0x9cc3ab874b05ea)) (q (w 0x1d42050c3b70c12 0xd0c54a8aa90646 0x30e43ab874b06fa 0x1c62053c6090e92) (w 0x31e1c089dd1316 0x116c063809f0e7d 0x1c641b58c32813f 0x4bc39f83810c6e)))))) (q (q (q (q (q (w 0x8f402182cb0d56 0x29c11b809f0e3a 0x28425e81c10aa2 0x1d4c66b84d70ada) (w 0x17a413987490016 0x10ba04fc7550eba 0x2862128571098a 0x1d7c3ae8063013d)) (q (w 0x27e3a780638006 0x17a431580a7860a 0x182431f835b0e92 0x13e40058cd6818f) (w 0x18fc05387488017 0x9045d38062814f 0x1bdc09780ff05e2 0x1d8453c84cf0d66))) (q (q (w 0x29c0e0837d081e 0x14ac2b880c70906 0x1d2c43589a30ae6 0x1d242f4833f0eae) (w 0x18e304863f06b6 0x1d243a58219013d 0xd6c19f80630c7e 0x18c1b7875e80c7)) (q (w 0xd344a28c8480c7 0x31e4dc8396814f 0x10a049c0931061 0x160414a40d783aa) (w 0x19e456b86e881d3 0x13c3ee40f192c2 0x127c2b4404f907e 0x74402140f7861e)))) (q (q (q (w 0x3fe46b804281f7 0x104c2888b1f160d 0xd8c32886191336 0x14bc32f857d0c02) (w 0xf040bc83848207 0x41e06885130a2a 0x20ac15683c10aa9 0x34408380cd067e)) (q (w 0x13da066c6010afa 0x10b430a410b82a2 0x16fc4968869021b 0xf400f818a8233) (w 0xedc2ff411d90ea 0x1ec0c78227010e 0xb1432e806d0dd2 0x36c06c86cf0e32))) (q (q (w 0x180c1398897057e 0x1164046412186de 0x12bc019807b044e 0x44c5a3803380e2) (w 0x180c13982c70866 0x194043407186de 0x2ffa046c07b00da 0x4541de8065051e)) (q (w 0x12c0368821168e 0x364367871900ba 0x334c090807101b6 0x1d44099813b0e3a) (w 0x44c0198b068097 0x1cbc1b78b3b0866 0x4e409a82730ee2 0x232019c04b0256))))) (q (q (q (q (w 0xcbc02440718cf2 0x9cc1db80710dd2 0x1dc43978c35017e 0x4d409c812b0066) (w 0x334c47340338096 0x1c7409c872e8093 0x4d409d87508097 0x9cc27d863680e3)) (q (w 0x89c2ff8086811b 0xedc31b86ab00f6 0xb140368365057e 0x23461a80bf09fa) (w 0xbc5af407b84e6 0x2fc15a85d905ea 0xbe2eb85c9186a 0x17fc15e822711b9))) (q (q (w 0x1ad41aa8365065e 0x9cc05f84fd058a 0xba446e40878b92 0xe04127836b0e36) (w 0xbc04382730c6e 0x20fc03d819b107a 0x12c1b9809f0272 0x124678803300e2)) (q (w 0x154420589d8805f 0x16cc24d407b8bd2 0x191c43585730ae2 0x32c33540878c12) (w 0xd0c54a86a314c6 0x1ec043834906f2 0x182409583e112ce 0x1d6a043c5250bd2)))) (q (q (q (w 0x2360198373013e 0x27e09182b1023d 0xfac30a80871045 0x25ec0e0840f0946) (w 0x1f341a483770de2 0x18244b38aa910d6 0x12407c82cb0086 0x29342f58837100e)) (q (w 0xbc41d8033107e 0x20ec3a0808d0272 0x20ea043c08d0272 0x21c015c8330056) (w 0x20ea043c08d0272 0x258460940bf8336 0x1f402980e3013e 0x52458381b908a6))) (q (q (w 0xdec311804d0236 0x126c1db813d05ea 0x2fc41e8823098a 0x10c1b98087096e) (w 0x12c02480f90596 0x20fc41b8807026a 0x4e4017883b0066 0x6743e04087811a)) (q (w 0x4e441d80871936 0xbe01782cb011a 0x2042043c0030fb5 0xfcc1fb83fd0006) (w 0x10a046c70d0e06 0xedc225409f8a76 0x12e038804a817f 0x1de2038c545053d))))))) (q (q (q (q (q (q (w 0x14fc0f640d98be2 0x38e2f5856c81b7 0x29e208fc54111c9 0xe744b441218a7e) (w 0x861ce80208247 0x2352011c5810045 0x148420b412584ae 0x4a63048c38824f)) (q (w 0x282097c65b0451 0xe2408740a18786 0x51e1288042821f 0x10a0a7c2550085) (w 0x574021415382be 0x576122804282b7 0x10a0afc25d0085 0x14dc021416584be))) (q (q (w 0x5ae296804282d3 0x10a0b6c5310085 0xb3c021416f859a 0x5f6130804282f7) (w 0x10a0bfc2470085 0x184021406980d2 0x58e0b1804280c3 0x10a0c5c18f0085)) (q (w 0x664021418d8326 0x6460cb8042831f 0x10a0b0c1610085 0x19c021416782ce) (w 0x64e0ca804280cf 0x10a0cac1d30085 0x6ac0d34043839e 0x5d60d58174832f)))) (q (q (q (w 0xb520b8c1ab02e1 0x6ac16b41998356 0x67e0d582d2833b 0x13cc276820b02e1) (w 0x69e0c88518834b 0x6ae04f806914ad 0x13ca0d8c5731179 0x1c6a0b4c1690bf6)) (q (w 0x3437d41b38272 0x69a0ddc527036f 0xe9c28941a78c0a 0x6f638383ab0afa) (w 0xa0c2e1862509c5 0x8520dfc5f10512 0x70e0dc81b50f4e 0xe5a0dec16d0379))) (q (q (w 0xd6c0e2c16502de 0x2c4c141871302a2 0xd6c31a41c7811a 0x7263868719067e) (w 0x6940b8859d09e9 0x16b20b8c16504b2 0x1120e6c3951186 0x7240f482f5144a)) (q (w 0x6ec5c94045811a 0x289411b81650e56 0x72417a8281072a 0x73e38d80450e32) (w 0x24e20e8c5fb09e9 0x3445b3823b040a 0xe5c0b7871303a7 0x74437d879d02ca))))) (q (q (q (q (w 0x16f4306854f03f6 0x244466085690292 0x11405880ab039e 0xe94379839b0392) (w 0x1c3404687190756 0x2f9c2d440458e36 0x153c0b2865f013e 0x23438c8257002a)) (q (w 0x74a00ac1510e36 0x71c38985bd0156 0xe5c17a816f0c52 0x59400a86ef1422) (w 0x17c40aa815102ae 0x1bcc38c865f0392 0x6dc386808d0736 0x149c0b28a10802b))) (q (q (w 0x2340e381bf05ea 0x23c438941b78cbe 0x28441cb82f502de 0x197c04685f102ca) (w 0x12942e28034838f 0x156450c4035850a 0x189450884e7046e 0x71c0dd803505ea)) (q (w 0x3437d81b70156 0x11424e81c9002a 0x23438c85f10cbe 0x229a00ac71b0e1a) (w 0x1a7c360834f07ea 0x29ec36340458d46 0x158c1a780b10b8a 0x6ec02289450706)))) (q (q (q (w 0x12fc43580cb13b6 0x1c0400a87070c12 0x3641cd86f30e32 0x11638d870d011a) (w 0x1a7c06788730ac5 0x2041a786c10f06 0x21ac4ed86090162 0xe0c1b041b7897e)) (q (w 0x1140db88a7038f 0x12fc43589db01b2 0x1c6c38080150e0e 0x1bcc04687190e1a) (w 0xf8c06b40458736 0x7042a7809f0b56 0x1c4c0b7838f05ea 0x5a437d81570102))) (q (q (w 0x15bc1d583a502ca 0x12fc435833f127e 0x23438680150e0e 0x5a60a487190e36) (w 0x5c42cd85990399 0x1bec2fd81a503a2 0x1140a4816902a2 0x24fc435856f067e)) (q (w 0xe9400a8707097e 0x1c3438d808d0756 0x6f200ac8190e02 0x4e400a40458c02) (w 0x46200ac7190e36 0xaa4156826d043e 0x11602287068233 0x1c643868c610e35)))))) (q (q (q (q (q (w 0x1c4c1d381a682d3 0x1c5c022816982d2 0xeac28f81bb0a42 0xeac0b441719032) (w 0x15220b4c04502da 0xbc38041238246 0x6964f58713014a 0x1c6400a81590036)) (q (w 0x6920acc8190e1a 0x56460482210042 0x1a9434886cd0246 0x54379839b0dbe) (w 0x182403d84d701c6 0x5c40b487170142 0x2064386808d0bd2 0x34417140218e32))) (q (q (w 0x15cc23d886b0196 0x117c53e84c30b8e 0x1bcc30480e30042 0x5a438b84d7002a) (w 0x2342f4871902e2 0x1c02010c8190e1a 0x5440c80a50066 0x344266871a8067)) (q (w 0x1c6438680330e26 0x1cac09b871a8067 0x1c641d283c10356 0x1ec47181268247) (w 0x256c3b6847f085a 0x1bcc1cd80d10246 0x1c5c01087070066 0x23438c817102d2)))) (q (q (q (w 0x1c02010c8190e1a 0x1ee05280338366 0x5438c80210e26 0x5403d40219032) (w 0x1ee38988190e32 0x146c5bf8c930559 0x41a091c0d10302 0x1c5c2be86010a5e)) (q (w 0x1c3401083ab0246 0x197c01941078e32 0xc2019c719020e 0x240c20480510852) (w 0x2c345b589db127e 0x462083c609097e 0x18241a38869127a 0x52c1e987168233))) (q (q (w 0x206438680330e0e 0x190a091c7190042 0x1c5c38c870d0a5e 0x128404e89ee82b3) (w 0x15442058b830382 0x27e204ec6090bd2 0x154c3d3814d0d9a 0x131404e8a950d4a)) (q (w 0xd2c0ac8a7d1552 0x52c08c8123069a 0x1ec06880330e0e 0x1bcc1cd81710042) (w 0x1c3404685e9002a 0x3437d87191032 0x1dcc0378730802b 0xce0bd82988043))))) (q (q (q (q (w 0x1be0b2809f01ad 0x2c4073801b0511 0x27040a983528037 0xe4203dc16f01f6) (w 0x5bc4bf408d82f6 0x4f4074409d8322 0x2ba4281893881d3 0x1d72091c5c101a2)) (q (w 0x2ec00a41538006 0xfc07340bb8182 0x40c3f940398072 0xf3c0c78516807f) (w 0x136c0b3887c8207 0x9e403d415982d6 0x51c0ae817703de 0x5b40c8819501f6))) (q (q (w 0x35e0a780d680f7 0x23ea01ac1510069 0x1a7c5cd414f8a4e 0x5a617e8ce682cf) (w 0x5ae23e842708f5 0x268a003c603000d 0x19920b8c3490ae6 0x191c4428aa91026)) (q (w 0x5de30484d712ca 0x22920d2c4bf00fd 0x15f408141a7801a 0x342fe41ab813e) (w 0x221429e81268367 0x51c0f741278576 0x440078014836f 0xbc3a3400f8026)))) (q (q (q (w 0x121424340118272 0x1d74095877c8027 0x6f603e800e8377 0x302206bc15b01ad) (w 0x1324007401d803a 0xcec2c28aef0826 0x124c32f814308a2 0x4bc45041438b02)) (q (w 0x15f4300865b1922 0x1840338044825f 0x72620d85aa808b 0x2d408e82e70cfd) (w 0x229a002c005003e 0x9b40b340b5835e 0x1ffa08ec2ad0556 0x189a0d7c7e906ba))) (q (q (w 0x27ea0e6ccc103fa 0x35435141cf85fa 0x7463c8800e81ab 0x1d1c3ee82570ecd) (w 0x68e18781a283a7 0x28c099800509c9 0x26ec49c40058e92 0x76c09086ee8147)) (q (w 0x4ce2b587488243 0x75645383151129 0x23e59281bd011d 0x114c00741bd82fa) (w 0x23e592808f03cb 0xf4602417d82fa 0xf5c2f68347035a 0xf745c880da835b)))))))) (q (q (q (w 0xa1c63e828883cf 0x22dc0de873883d3 0x5fc60641bd951e 0x12bc254800e82ff) (w 0xbf418686a283d7 0x17ca0f9c9bb03db 0x220c1c941f584ce 0xc8433681ee83f7)) (q (w 0x51c0fd417f82fe 0x103445541fb920a 0x7fe4b8867083fb 0x130c435867506c1) (w 0x3441338c6a8403 0x5bc022807a840b 0x11631f809d04f6 0x2a6203dc1610405))) (q (q (w 0x4dc0de409d854e 0x21ea0dec75b07f2 0x116c04889610836 0x6f409b8739116e) (w 0x340b2809f0eb6 0x1d6c096877b06b2 0x1f9c06889a70ffa 0x20ec428882d0eb6)) (w 0x218c19f8b6a8123 0x15340878a11072a 0x10f90c2 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,16979533911),(2,261357629437148915411753758659274011377688),(3,9408681751889541693606),(5,66527500754968),(6,229),(7,14631420108),(8,53330676465716),(9,522471439086608434),(10,9798992004),(12,572017632325853206),(13,4279883343370335207429),(14,35062686155517867025571845),(16,1026901535856230416),(17,7674764375102713897012),(18,79172891058201),(19,21104030033899525561492944442492354589),(20,990895282651873413),(21,819296),(22,85769960824857),(23,12281454644),(24,95042822815491960840291923270454037870851494013943833),(25,1135013217291370536),(26,287233524912152361977518661673),(28,39034340671495),(30,34088551882759),(31,140203235475520),(33,8560081975006121230376),(34,77077544423121493894275112),(35,13503588686185123004494),(36,1278017),(37,1179713),(38,923341288241266833),(39,1144040211648290912),(40,69825297080375),(46,17114554525),(48,9195020328),(49,860288142531305496),(51,9195003944),(52,9731907624),(55,869295894159228968),(56,105561505751093),(58,262464748901864310168371920935),(59,522453294862737428),(60,8191223660772439761038),(61,42374091845585001948285095554854461480),(63,463922444504342535),(64,38386973832958182785490948),(65,4279914871318385139757),(67,139100435718198),(68,17047003262),(69,1153061709319823517),(70,77378373754336014173110312),(71,981881486327292040),(72,1035927977906929717),(73,8456421440),(74,572024226576769071),(75,563017579560869933),(76,13503588675189469765710),(78,747944635131395088965091988934826821337091378287325945860),(79,1908776),(80,572025879065714767),(81,119988322814696794364256260),(82,106115153993780),(83,1000293939749591038855433609269),(86,309521583406448604964677025821),(89,436899747228942415),(90,36572035423903963441954825),(91,3837386691972967055367),(92,9408839363030676545588),(93,10537312390),(94,10000425012),(95,103365100068916),(97,138548129792097),(98,10000310324),(99,9445602264933461328017),(101,51682885181459),(102,77077581330136376671658009),(105,51682885427219),(106,17613609726801645310645864016870703108),(107,8560118007649551155240),(108,68723436593188),(109,4021840609816753848364),(110,62870858027520104705695886),(112,172884214037704913400008563384017880539189),(113,38388007003775639980097581),(116,869295894159401012),(119,1193503383168974875),(120,9408776312635759067188),(123,563009333559205917),(125,8560118003803140194344),(126,572025880273199125),(127,869295894293446696),(128,314466089639593440526574231573),(129,1071984270166253608),(130,125351036985369),(131,21104030021520125353151629971876667417),(132,262462633281675482617090310160),(133,37782916828106973918961705),(134,4095636603756207259692),(135,348491019114999236697722405941464152154199),(137,1148531717184864401),(139,1148548762098589886),(140,38388006918205595376345110),(141,120409140994196),(142,311992928795566581653757542422),(143,33551455035463848864268334),(144,309515236287600690278674423861),(145,3800475183379724541977),(146,314474553374939047716922302489),(147,20937795367649191050651043086161362988),(148,572025876515356719),(151,9408979022453585797303),(153,105563586043928),(158,10537312308),(160,79173159690337),(161,9408884418820978376756),(162,314467601055266492132563820548),(163,106114751766568),(165,38387859348748908074704921),(167,4464566958540355608614),(169,68177841807384),(172,127008962027560),(173,95118829191208),(174,106114751782952),(175,106114751537192),(176,125905692565544),(177,90718635196456),(178,12953460776),(179,38085074315869460088864812),(180,563013729055580180),(181,47834259382294),(182,15638257704),(183,106115288719400),(184,572025879065534511),(185,139103656943718),(186,1026915284114505769),(187,172884213733463819398723349341585698930732),(189,106115287646248),(190,981871040161447976),(191,626449649481590099767108632616),(193,139101174423673),(196,572013781216280623),(197,100617059360808),(198,127005338427432),(199,127004801294376),(200,127005875298344),(201,100616522227752),(202,8560118009300832550952),(203,1035927981061619753),(204,105565532897321),(205,16979533920),(206,105565531840553),(207,101717039816745),(208,299612623073407133235145809926),(209,4612235524108890578973),(210,4685936918815997894663),(211,126451958227040),(212,314468205850217692773788885014),(213,140203235794984),(214,21103948867110819337317951060909899780),(215,9408974489709651165238),(216,4686022491058282971183),(217,1135033558257049705),(219,869296994543583272),(221,138548935098433),(223,37782769240639186508480532),(224,572025880273846332),(225,20771337627079353500935763046810386440),(226,1153027620231110696),(227,172884214037704903425226709302374109134868),(228,76171108330861195588665485),(229,1139531664957300788),(230,4612235524110165966893),(231,563013731270221877),(232,1148544913203904705),(233,6715317473099743936565),(234,20605488368690871163814799067119321108),(236,119990389124779569299734578),(238,8523251542751781896337),(239,9224227824150620070045),(241,1806001728584532012),(242,119860794851473),(243,2535571094356827459098052686889001),(244,20605386956642853089921111219436224532),(245,14832746653),(246,14610384314609596538926),(247,12483674284),(249,20771337532983820924986807285862031364),(250,454893802491289620),(251,140203236270263),(253,9445602263833815261224),(254,2211045117290069521017846190424108),(255,8214633412139372890757624307531780),(256,2576175536713475407967469808566316),(258,2555846079644937008645069045334041),(268,314474553374921016274036703285),(270,11510719355270048594807108448332263868180971560985),(274,20771641868175168506907115448537653270),(279,12013690932),(280,564535720747880891862640664617),(282,2515281253486199497524266913726486),(299,4612231007312170688537),(301,12483698833),(311,47832447107091),(315,68177841971287),(318,106115288719412),(321,32988905898004),(330,846777896022474804),(331,9002857885867223318580),(333,9002839868169239298100),(339,4501528025423814238227),(349,544992186539229222),(356,563013732343971891),(368,4280086022948169146423),(375,2576175541246984021427135044763676),(393,8412152194057900466201),(395,1134992873776128020),(396,1148553157862989919),(398,563000534513197081),(401,2576175538225075449395465035399212),(404,106115154288692),(408,544994385696464934),(427,140200686117036),(428,16980123805),(431,490925348289355796),(432,32038895686787773938122796),(448,12282208403),(449,4686036011199658041364),(451,702640713216786457),(453,990898032773144724),(463,28412966620526596182818820),(464,4058752127205888040982),(472,9445872504002122743953),(475,2007092),(483,1468220762757849094),(484,1468229558850871302),(491,571987392802971689),(495,17114456257),(496,4464575992130506661895),(503,15053020595190753755202),(511,7084401000295847854108),(514,1365185175439622160390),(515,563007134804615245),(516,4612235521360111845453),(520,19275834343267866352692088810019954694),(525,138554371768461),(530,69827377635407),(536,139103723774005),(538,869295895434543239),(540,35062759942494163139207209),(552,106115557081140),(561,27204004155144888637243396),(580,1801492083522560018),(585,139101174472756),(597,85767678763029),(608,9002839868169843277876),(611,572017630178107414),(614,53332421566486),(620,140200686092474),(623,37782953708079925550268453),(624,15089733919008555704326),(639,314467903397433403022699077654),(647,991299),(654,70126220505415531538866201),(660,110016861793418370311692329),(665,119988322846223092274110468),(678,140750441873565),(685,1103486374659940518),(689,563017027187785773),(692,68726725247036),(693,85768417058840),(700,4612230984222426505241),(704,106115556941876),(709,9408884439714383716527),(710,562979092895604761),(731,95118293082248),(742,1098999269451997332),(744,12953198727),(754,950363987329343654),(761,454892702778335252),(762,38387896237737305700835372),(777,36876517584274087544807477),(778,4095636594410358423596),(779,9445872510600199282876),(784,1139516820878950452),(792,1010196854899879905402200621122),(796,140200686059572),(800,4280108551390592573478),(801,70126220505428727356121113),(805,269902968640626434001976442908),(821,1787965337157812228),(823,1751958533056086060),(824,1823994134176776196),(825,1842008532686258180),(828,1148515222295814196),(830,3285261),(833,69826370822199),(834,3219739),(837,3350817),(838,70126220757660545743331415),(841,11601962840638541921971008097147377341580806832169),(847,1769972931565568044),(849,1783483730447679532),(851,1819512527466643500),(852,1842030525603495980),(855,3285297),(859,67294743390343628106073905321132367893),(860,140200686092433),(863,5839020087),(872,68177841881175),(874,262470492332655769768214151186),(876,3252551),(877,3318087),(880,1787978535861379090),(881,14610298737421724516418),(885,32039854998555396720312336),(887,68726724976693),(890,103366442246196),(906,391851654649405462),(912,4279883343371408973829),(913,70126220505419381507285014),(940,299612320325443395514253123604),(961,14499438108649850052614),(963,549505679489425461),(966,572025878662783005),(968,140203236368577),(973,3984965149811403989012),(974,4612140932571314167849),(985,262474118076930293647676858374),(998,14905541226988472623148),(1003,1491011),(1021,468430991934283783),(1026,19275956037725488262696618093675855876),(1028,19275956037725488262696618095085256710),(1033,468430992672546863),(1038,69825095983126),(1052,851250156950986860),(1063,391835709247488007),(1069,69827377619015),(1071,572025877991931983),(1075,463924093772251215),(1077,69827377741886),(1082,34088551882774),(1084,572025879938170940),(1087,562979093835128857),(1089,12953575596),(1092,9408695258289840373905),(1098,544968543952085012),(1107,544965795038658580),(1108,1153060608666992819),(1109,262470492037476332793191841836),(1113,2576175541247500678897031730069529),(1117,4464566959640202780692),(1126,463926291520200745),(1127,69825498669118),(1132,77077581316609641717039261),(1140,7121298997547969659037),(1144,522450545815232548),(1153,4685909891719534927897),(1154,1153027619828400285),(1156,727940178971566247381821734952),(1161,391843407506776071),(1162,77379812726483349178138648),(1166,85768349949977),(1173,105563586043929),(1174,69825297104947),(1180,30240126844950),(1182,563017030409134125),(1183,572025879535558743),(1184,120958896808083),(1185,7674638263315883761806),(1186,4686036011199792324653),(1193,138553766912117),(1200,114360954527880),(1201,106115557081245),(1205,454892702778163205),(1209,1153027620096901265),(1212,423386198426460181),(1213,572025880273715260),(1228,9445872504002324045969),(1229,140203236270257),(1231,139101174472878),(1233,69827377872958),(1241,4612172464368527310884),(1245,14647012062339038109700),(1247,47833453633555),(1248,8523251547150365376678),(1249,21103644601263457654040081686669410348),(1252,106115690905654),(1253,34088551653395),(1261,572025878663061551),(1262,936845490053587077),(1269,391843405828882440),(1270,138546250604604),(1275,68727262240860),(1279,7674638254519052542072),(1280,69827176046639),(1283,4685864843627626668057),(1288,140200686092464),(1298,1153027620231151761),(1302,4280131070491999150116),(1312,4280113054993441464356),(1320,141295700901952),(1322,468430992873545735),(1326,31434395847454166983286789),(1327,423386197419933721),(1330,454896551404675113),(1336,113811265822860),(1351,14631444600),(1354,2576128491667288936085707345477676),(1358,119688342092277903713206338),(1359,252559716987521837668862312452),(1363,8486529194685113376822),(1364,69827377872990),(1369,1044925280349356118),(1373,468430992672694351),(1376,572024229798355023),(1377,563017030878896181),(1393,140204712665245),(1400,19948751844240868136501252),(1402,1148545463832297679),(1405,69825498636355),(1414,4686035998007800373303),(1422,571992890830938160),(1424,571992890495377430),(1434,572013781216305199),(1438,8523538499),(1441,727940178971584252433408524294),(1443,119860593524760),(1447,563017029805056045),(1449,563000534513369133),(1450,391858251249369095),(1459,391847256133115929),(1461,572025878663061566),(1463,463904850170945558),(1470,1144000075715584025),(1477,572010485164728400),(1482,144296838723706290810587421937615168020501),(1488,4095641094161963606038),(1497,140203236311206),(1505,1153061709118496958),(1511,98530332310453589293457414),(1521,124809335333012),(1541,633902372972501819284898897945),(1544,3800421122591875735577),(1545,95669055627419),(1555,454899300049502253),(1557,8117414164831203991700),(1562,100615448461408),(1576,1143993478645817369),(1577,172884213794315999365151217887529065201710),(1584,70126220505421030774726681),(1592,262474421489161483201370275844),(1597,8560329682332012560534),(1606,15503843494),(1609,1153061699789250623),(1620,131407143190700),(1623,100059920646169),(1647,126454307012705),(1656,983105),(1657,819740900598399001),(1663,127005875118215),(1666,423386197420032007),(1671,4095636590559383044100),(1674,15504023716)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2727046 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x258a0dec45b13fd 0x80e22d811b12c2 0x81e32f8c6110c5 0x342978165021e) (w 0x10c43f3812d0ef6 0x1532087c82d0eb6 0x1dec087819f040e 0x14bc3ad87e7025a)) (q (w 0x1ff4048883b105a 0x4dc0de87388123 0x98c4ff410f8eb6 0x6f609b873908b6) (w 0x4b43bd8381021d 0x92048c75b0122 0x1ff43ad809104c6 0x192c31440259076))) (q (q (w 0x92048c60910f2 0x644346402599e2 0x2ecc5f18514821f 0x27c301857d0322) (w 0x7ec0ae8962840f 0x7ac1c541fb920a 0x21fa104ca1107be 0x64c21a420b84ca)) (q (w 0x73a0c9c381002a 0x1334638420d8932 0x99c06889030036 0x52107c4bf0196) (w 0x31c2033c06700c2 0x84624e84cf0196 0x8564d982810ad1 0x2022110c4bf09fd)))) (q (q (q (w 0x101447842278252 0x96a114c267050e 0x343a9422b84f2 0x940808758845b) (w 0x1a8c3d980a28203 0x1a1a051c2a10fae 0x12ec43a80ed1376 0x1844028834b05ca)) (q (w 0x23c400f82a10fae 0x99c14380ab015e 0x31a00fc0250bda 0x25cc18d832b1106) (w 0x3b60b98852818f 0x5ce3be80030edd 0x8ce4178ae30fe1 0x2d4c35181670a65))) (q (q (w 0x99c01285ed039e 0x2c8406481ac8473 0x5a406a40c9804a 0x142206ac0250bda) (w 0x6da03ac50700ea 0xafc1c7827902ba 0xa1a0aec16f06b6 0x6b601285ed0592)) (q (w 0xd84435810d1345 0x103c35b8708821b 0x942f686ef0a52 0x129c0f28998836f) (w 0x17dc51286171106 0x6340ee423b8cc2 0x8ec063899f06fe 0x5b40b286610762))))) (q (q (q (q (w 0x40408787e8818f 0x8c20c6c02501da 0x942f6853f0a86 0x12241f5809883bb) (w 0x1b5426f40998dc2 0xc342a981c08463 0x2a74023423b804a 0x5a408640478e22)) (q (w 0x8f601285ed0706 0x1dc40c8820b1381 0x84c4ed88e9106a 0x20da105c35b02de) (w 0x73a109c541127e 0x942f686ef0c96 0x20cc0ac8c348483 0x6440f8893d18f6))) (q (q (w 0x1adc41a87cd02da 0xdcc03882190272 0x2b0c182897b081e 0x945038caf0c12) (w 0x74c32f854c82b3 0x90e012819f0faa 0x272c467846305c1 0x91e17e801e848b)) (q (w 0x482124c2671729 0x1bbc0e784990462 0x942f6826901b2 0x21e04387e88243) (w 0x34445382351129 0x6b2118c02504ce 0x1da0d6c30d06be 0x2c7203bc0250bda)))) (q (q (q (w 0xc0401285ed0106 0x126426789c28107 0x268a11ac6091582 0x28040a7821f0436) (w 0x10a10fc609004a 0xd6466f404380d2 0x502125c8530fee 0x92c01287f1018e)) (q (w 0x1fc40c187da818f 0x31e063882e8283 0x208a0bec06902f9 0x4e441140c7818e) (w 0x92063c0c70307 0x196c045424b8a1e 0x5b40c686d08117 0x10a0c6c02501da))) (q (q (w 0x1b440a480c302be 0x24e40bc820511e2 0x5b413b85ed01a2 0xc3ff80ed031a) (w 0x3452021c025018e 0x156c26d858b00f6 0x6440b780450bca 0x1ffc0218087035e)) (q (w 0x3b40c6886502da 0x10e01280c70006 0x9403dc1390da1 0x2bd42c481168187) (w 0x7ac05d8206822f 0x2ee0c88c8d0356 0x10e06380c30085 0x9445381f91129)))))) (q (q (q (q (q (w 0x20c1ac87f0818f 0x23c40a48ab28107 0x20c41198301184e 0x17b406384ab0106) (w 0x3b4218816d0086 0x92041c02504ce 0x3040bf40c78282 0x33fc1c0801500da)) (q (w 0x4d43b7872d00d2 0x1f6c06381f10256 0x3b402180830862 0xc6423f4083804a) (w 0x1ffc0b98a9f0082 0x2c405780ab1272 0x75c3ac80d10186 0x63443286011036))) (q (q (w 0x306012882f01da 0x114003858b03dd 0x1e0c8816d02de 0x1c3ff80bb0375) (w 0x63443280c1010e 0x7c40768083105e 0x322021c0250086 0x99c01285ed0e42)) (q (w 0x792041c2a10fae 0x52468a40c188ae 0x9445d88a7104a 0x30c1ac84aa8187) (w 0x10c04184310fe2 0x9407684311052 0x9407684310282 0x9407684310306)))) (q (q (q (w 0x30c04584aa8107 0x4ba045c4311062 0x17dc04587db0a5e 0x10c04184311062) (w 0x62041c02501da 0x34448187211a1e 0x32c2f682671226 0x42200cc025097e)) (q (w 0x53c134892d042e 0x1a3442481790be6 0x216409b852f001a 0x22e41784bf004a) (w 0x54429380e50369 0x34346884902f2 0x64043808b0a5e 0x9441780ed0086))) (q (q (w 0x2d44f540198106 0x22e01280d11272 0x6401286d1105d 0x20c417807b0106) (w 0x34544244019804a 0x17b44788a650292 0x29441c9407b804a 0x67c19f807b05ea)) (q (w 0x3b402182a116ce 0x1ffc00c8025105e 0x7dc04340438106 0x219401280ed0086) (w 0x4e404187ff0032 0x94041882f0da2 0x7540f482448033 0x1f5c13385ed112a))))) (q (q (q (q (w 0x10e012812d0542 0x10c1248281003d 0x2dc0d0815502ae 0xa843eb852109ae) (w 0x7e01282670312 0x20a400f800d1049 0xc00c80c70126 0x9200fc139004a)) (q (w 0x15c41e340438336 0x1a9c36d80751686 0xaea03dc69f0d2a 0x295401c80e7006e) (w 0x7c021403980f6 0x19c0c58194803f 0x5bc1ad838111d2 0x216411887e90087))) (q (q (w 0x1ee00f877d0ffe 0x10c05880810fd1 0x27c096877d00f6 0x7c41787ff02ca) (w 0x277400a407b8272 0x98c2e8845b0103 0x1df409b873b0107 0x1df41c081390ffe)) (q (w 0x1ec60887e9025a 0x1ee00c801f105e 0x20f205ac16f0325 0x284203dc01f00f6) (w 0x59404f80c391b2 0x76c16d841109ba 0x204c3c186c106a2 0x2d9c09187fb0462)))) (q (q (q (w 0x216440d85ed04ce 0x4b43be87ff105e 0x9427c88650366 0x5bc52881fa818f) (w 0x4b43be80c70fd2 0x7c00c807b0ffe 0x31e00f883d0272 0x30413185d10101)) (q (w 0x4b43be805d0702 0x30443f481370e76 0x6406388650ffe 0x4e400f807b105e) (w 0x24e200cc01f107a 0x28c06a89bb006e 0x22540f685ed02d2 0x2640ec401f804a))) (q (q (w 0x1c3c00f800112d6 0x5a40f6869f03c6 0x225413383830bda 0x20a40128609012a) (w 0x10a000c0190496 0x1fc43ed801f82ca 0x4413816d0ede 0x600c802504ae)) (q (w 0x1cb4034820302f9 0x95c09b876f0fe2 0x6400080a9004a 0x17b40b481c68003) (w 0x216c4bc407b804a 0x8340184081897e 0x102403d8081023e 0x12fc4ed893f10d6))))))) (q (q (q (q (q (q (w 0x457d82130202 0x9400c86090bda 0xc604980018272 0xf60b3803d0145) (w 0x8e2018c1390061 0x2a7c68284cf13ee 0x2c405589390436 0x1d6435f8b6701a2)) (q (w 0x25601285ed04ce 0x21540b7865f03f5 0x95c3ba87f70fc2 0x345204cc095004a) (w 0x1e003804502c2 0x943bf81d30ed2 0x17408b81d08147 0x5b43f587d506c6))) (q (q (w 0x2240b780fa818f 0xe0403380bb1002 0x28c0b680c70322 0x2640128257012a) (w 0x4e400c80010062 0x2dc02d80d48003 0x1f5c29084d712d6 0x251413381890542)) (q (w 0x20c3b94031804a 0x863fa80210e62 0x4dc0188095801a 0x95c124866f0cee) (w 0x99c0c482a10fae 0x20a40128247128a 0x6c401c40318126 0x13e455387df09ae)))) (q (q (q (w 0x7c3f840399052 0x27c006876f0072 0x95c2f6838302d2 0x43048031004a) (w 0x154410a40398032 0x1aa419188cf07de 0x135c0d8807506c2 0x2b0427c8aa70fbe)) (q (w 0x7a03ac609004a 0x28e3f88099813e 0x1d40e7849d0241 0x28c3eb87df0476) (w 0xe4055800d0ede 0xc441482570bda 0x430480251582 0xc609c80930032))) (q (q (w 0xfbc0f6849912f5 0x1ec05884e10cd6 0x32c4358409041e 0x84c4ed84bf0272) (w 0x18240d28afb1582 0x1b0a01cc0250bda 0x78415383510cd6 0x1d601285ed0a8a)) (q (w 0x1d410e84cf0471 0x6c0918b670d7e 0x6140c382670bda 0xe401280d11272) (w 0x1ee24e863080eb 0x182c24580cb01d5 0x11fa051c4b908be 0x2de26684cf0422))))) (q (q (q (q (w 0x19cc04a8157037d 0x15d434f407b80f6 0x24242e086950a0e 0x32c03d83c310ce) (w 0x1d412b84cf00fe 0x6b409b85ed02d2 0x55c00e407b804a 0x26a00ec0250bda)) (q (w 0x2bc402d826b01de 0x11dc23a80e7003a 0x1bb200ec3c50972 0x1bac22680a30d0a) (w 0x49c00e84d3080e 0x17b40b4803904ae 0x2ca00ec025035a 0x135c00e805b9576))) (q (q (w 0x4dc12b807b012a 0x148404a401d804a 0x9412b8137003a 0x8542a88c70803b) (w 0x2ac0588095024e 0x1ee01285ed039e 0x1ea04bc097169d 0x25429084d700b6)) (q (w 0x37c26680b7012e 0x95c00e80b1026e 0x1daa00ec0250072 0x743eb87ed0132) (w 0x4018801904ae 0x51c609401d804a 0x2d41c7818b0052 0x125c17a860302ba)))) (q (q (q (w 0x21743bb89c902de 0x1c44fb89ed0fc6 0x95c30f85ed003a 0xc403a80250072) (w 0x609c80190002 0x1c3ee401d9046 0x1e41a87f3107e 0x1fcc3ee81650415)) (q (w 0x1c0128759047a 0x46a003c0250eb2 0x20cc00785511072 0x20d43b8804f191a) (w 0x2a540bc84030c7e 0xd2c1a681451272 0x1afc5b380d1128a 0x2c405480250542))) (q (q (w 0x7a014c007015e 0x1fcc3b887dd02da 0x21409f4031906a 0x1abc345806b047e) (w 0x128c37c86fd0cfa 0x18a4120840f0846 0x11fc2b18205007a 0x2d5402084850b7a)) (q (w 0x2a7c01b803b0472 0x34401489390436 0xc413386bf16ce 0x1c05880af0156) (w 0x7400080190bda 0x6c04e4007804a 0x48c59a89450696 0x99c35f8b6701a2)))))) (q (q (q (q (q (w 0xa630480250bda 0x1dc40bb84a10639 0x69c00680431066 0x27c40384f9004a) (w 0x8043f987dd02ca 0xa40d685ed02d2 0x2643b84031804a 0xc405787f30fba)) (q (w 0x81444a40298052 0x902018c025035a 0x1bf41a884a307ce 0xc43c184e10d82) (w 0x61c0c282390026 0x48c2bc801b1272 0x99c35f8b6701a2 0x712009c0250bda))) (q (q (w 0x1f744e4801b8cbe 0xa400987f3107e 0x400c801d000e 0xf22003c001106e) (w 0x117c40e8479019e 0x17d2009c3eb0986 0xa1c54a85c510be 0x8641a18159035a)) (q (w 0xdcc03885ed100e 0x70420781290c12 0xa6012830512f6 0xc602e817d0095) (w 0xde41f812b0ee2 0x6400080070052 0x130c03f88048053 0xee01285ed07da)))) (q (q (q (w 0x22ac63880091685 0x55c34a85210076 0x1a7c06d85c304d6 0x1dc0d682870506) (w 0x5c41b980710bda 0x70420780a1140e 0x26012830512f6 0x120409a817d0e5d)) (q (w 0x2bc3b888070122 0xc142f680a10012 0xdc012837300e2 0x6400380010052) (w 0x20c3964001803a 0x1f6c18b81370702 0x60c30f88230fe2 0x1a9c0ff810c800f))) (q (q (w 0x149c10f823b01b2 0x94401882502a2 0x2c40c1800d1052 0x2992003c0070156) (w 0x99c390822503e6 0x20ca004c0250bda 0x1e1c0048021026e 0x941eb85790c12)) (q (w 0x77429388428013 0x26012800d0012 0x7f2003c183000e 0x2b044668a2d119e) (w 0x8ec06c810d06c2 0x18242f68151043e 0x1c000401d804a 0xc1411340078032))))) (q (q (q (q (w 0x213c0d680250bda 0x207442f80908053 0x103c0f380df0b8a 0x21e45618129036e) (w 0x9430485ed060a 0x5dc0864037815e 0x149c10f879b0aa2 0x942f68169035a)) (q (w 0x276c01c823c8077 0xa4100803b0056 0x17b404581ad02d2 0x19aa014c0250426) (w 0x36408686a307c2 0x20cc0a8821f0476 0x941098037001a 0x4a015c0ab0162))) (q (q (w 0x1024023811f0db2 0x24fc25f80390102 0x9430485ed13b6 0xdc004802a8027) (w 0x2cf410980290026 0x1e0008019000e 0x1c41181390125 0x1e7420780348013)) (q (w 0x942f685270216 0x340824013860a 0x2400080190026 0x1e7424e80348053) (w 0xae01285270bda 0x1fac1c0808318a1 0x1dfc015830d040a 0x5442c6883f1002)))) (q (q (q (w 0x1e7452080348057 0x9429381510bda 0x1dc435c8386806b 0x14c04740378ed2) (w 0x4dc01cc1c30e52 0x54406c8527046e 0x8ac01c403b804a 0x5e402c82bf0e52)) (q (w 0xdbc01d814f0372 0x149c3f9819d00ba 0x8141218603006e 0xac01a82f5061a) (w 0x5442c680d9000e 0x9400480290032 0x186c0ef40398002 0xe44e4803b89b2))) (q (q (w 0xc341028243006e 0x1634015803505ea 0x1c000801902a2 0x82004c0290012) (w 0x244198257026e 0x9400c8029001a 0x153401d819e8013 0xd8c32f82f50eee)) (q (w 0x1c44f6885d01ee 0x187c004853f106e 0x17b400380010032 0x1e3a78001804a) (w 0x2502004c0010ea1 0x54114849705ea 0x19c421280171716 0x341402880a70c2a)))))))) (q (q (q (q (q (q (q (w 0x1d1c13380d3128a 0x19242b78103021e 0x68c39f89db127e 0x17b43048009097e) (w 0x27c01287570e96 0x1c218875d09f2 0x2ec09940178002 0x43a8800d008a)) (q (w 0x1d2461380048033 0x99c01280010eae 0x2f0c30c8914800b 0x197c0b283630f22) (w 0x1d4400c8747000a 0x1d7400b875f045a 0x27c00384f90862 0x8d443c40058002))) (q (q (w 0x1d2c01285ed060a 0x1d2200bc0010eae 0x102439f8017003e 0x1824071878d13b6) (w 0x8b4005815309ae 0x40028755013e 0x1c25f80250bda 0x184c070400b8012)) (q (w 0x182405084d70e8e 0x12fc0a9822d0016 0x143aa87570e96 0x17b400380090002) (w 0xc40994005804a 0x4002875f0e92 0x18c00d800b8012 0x4002875f02a6)))) (q (q (q (w 0x30a00bc007004a 0x2b439f800b02ca 0x340a980170e8e 0x27c00480050ebe) (w 0x1601280070002 0x4c3ab874b0039 0x1c0a980050012 0x1d7a005c0250002)) (q (w 0xa84031800b0076 0x1cfc009874905ea 0x54c0028035061e 0x2e0008025000e) (w 0x2dac3918a5d073d 0x266c1c84017897e 0x5c3af83630cbe 0x10e40fa87550a5e))) (q (q (w 0x1d1c0cf82671226 0xbd418787490016 0x17b429380350026 0x2400081530eae) (w 0x8b40128005000e 0x13400740018002 0x1600085810236 0x44c03c80b901b9)) (q (w 0x1406084cb00fa 0x41b1813d00ba 0x8bc05e829a800b 0x40bd80e8800f) (w 0x1f5c11081068013 0x2e06885e90542 0x2f3a003c001000d 0x118413789bf02d6))))) (q (q (q (q (w 0xa843eb86d90cd6 0x3f44f5401381a2 0x66109800a802f 0x2dbc1d08c9314bd) (w 0x14399401b8302 0x1642a87f70eea 0x1ce200ec00101e1 0x5200fc1370d72)) (q (w 0xa5a012c05f00ca 0x414d40298002 0xd6000827c8057 0x4f201bc0010529) (w 0x406240398002 0xf6000822e8077 0x124a020c001076d 0x41ff40438002))) (q (q (w 0x11e0008450808b 0x1882025c0010981 0x4189404d8002 0x1460008638809f) (w 0x1bd202cc0010cf1 0x4459405b8002 0x17e00082ee80bb 0x2fa031c0010149)) (q (w 0x40e540658002 0x9e000802680d7 0x1602038c0010651 0x401140758002) (w 0x1de000817a8047 0xba03cc00102c5 0x40ad402f8002 0xce000803280f7)))) (q (q (q (w 0x50a03fc0010119 0x406b40818002 0x60008010810b 0x208c3f881390e9d) (w 0x1d4441838e8023 0x23603b80fe8117 0x10c0b2866100fd 0xde03c8036811f)) (q (w 0x1e603d81650115 0x5600a803b006d 0x2603b80790011 0x23200ac05b0029) (w 0xa201bc061031e 0x220c03d85651152 0x17dc03b8661011e 0x32a42d540298086))) (q (q (w 0x106c007845500e6 0x44408a80f301ea 0x3429780750716 0x24096876e801f) (w 0x443a78823009e 0xc3ad4011801a 0x10e008803b8eba 0x4e43fe80030ffd)) (q (w 0x1d1a021c0110086 0x1d24008802f161a 0x114615405b8086 0x116c01289610b6e) (w 0xe043b481370e52 0x1da424b87d50072 0x1ff4092805d0016 0x12fc02d81390ff2)))))) (q (q (q (q (q (w 0x5d2005c0430022 0xa401940438096 0x21840a588528053 0xc11088508067) (w 0xce01d80d10066 0x344019852f0e45 0x1f9a019c03b097e 0x11bc026403b810e)) (q (w 0xec031886100d6 0x4400580290066 0x24013873e8053 0x1f5c3ad875706e6) (w 0x243bd40338542 0x440198019025a 0x1d1a019c00b0052 0x1d9a01dc75b00c6))) (q (q (w 0x18c3eb87e3004e 0x24016800906e6 0x4400580330076 0x1f5c34940338052) (w 0x1732022c2230542 0x107c42f8b4708ba 0x46c24b8499008a 0x1d401c805f0812)) (q (w 0x9c55482230e7e 0x1d4c3ab85e910d6 0x2c1b984bf0eb6 0xa430480410022) (w 0x3415087d70066 0x1d44a081bc804f 0x250c0368174808b 0x20c03e8a7100ca)))) (q (q (q (w 0x7ac09b873904c6 0x1d408d8a8f008a 0x34096877b0072 0x4400580270032) (w 0x1c9a00cc0330052 0x1d44a081370106 0x17c24b80630ece 0x12fc4ed886b025a)) (q (w 0xa400c803b06e6 0xb2013c0110016 0xec01387e700e2 0x20ea005c00b0032) (w 0x6600580110da2 0x131c38a8ba10231 0x1d4441980d1068e 0x34008800b0fe6))) (q (q (w 0x9c01787dc804f 0x9e00587f30032 0x14c04681790351 0x3444198521002e) (w 0x34008800b0ea2 0x7042508c528053 0x20dc403883312f6 0xce00680110016)) (q (w 0xcc17a80370029 0x14743918683069a 0xa441a816d0c86 0x9c03b80090ee2) (w 0x443a8801901a2 0x732004c00b1076 0x1a8c371814d1482 0x722014c5270bde))))) (q (q (q (q (w 0x3c08a844f0afe 0xe402f84970716 0xdcc30f80f900ea 0x4a007c00d0a5e) (w 0x1dc400b805500ae 0xd342628029001e 0x190c28e87230d06 0x182441b88070a5e)) (q (w 0x34400c881d004e 0x1d440a588351066 0x24006800b0022 0x1f72004c00b1076) (w 0x2c41d800900c6 0x10c0154009804e 0x243af400b801a 0x1d42008c031001f))) (q (q (w 0x20fa008c0110ad6 0x4e00481390062 0x4400981391239 0x5e41e08bb28023) (w 0x33425b8a5f08fe 0x1dc037401381a2 0x10403b800700ce 0x2400888010112)) (q (w 0x116c00e892a800f 0x1d2409b872900d2 0xd5a00bc0070022 0x5403f8061010a) (w 0x197c03b809f0102 0x1c00b801582ca 0x5400887f2802f 0x472003c007002e)))) (q (q (q (w 0x240c082ad1026 0xf40054011800e 0x116c00e89dd004a 0x4ec38e800b80b2) (w 0xe402087490332 0x1d440078133000e 0x1d401c8208802b 0x1e440cb8888802f)) (q (w 0x289401185d1008e 0x4c438e826308b6 0x197c1b180170e7e 0x1c3a8800f002a) (w 0x116c012801c801f 0x18c0008748802b 0x3c15087510eb6 0x1d403280828003))) (q (q (w 0x4dc39e81391002 0x2400080890012 0x20fc004800116fa 0x2c394400f8012) (w 0x1c01c80410332 0x8432080108033 0xcc460583a10a02 0x147c29780050302)) (q (w 0xc4a9813701a2 0x240068007009e 0x4e400b80188007 0x15bc1d04005826e) (w 0x98c00985af0eea 0x1c7c001852708b6 0x197c09b80d10ee6 0x34003804f1256))))))) (q (q (q (w 0x3c0028139025a 0x40028cf30002 0x2c3974003801e 0x1c1b98199026a) (w 0x1400b87f2800b 0x6a002c0410072 0xfc3f988350cbe 0x34429380050092)) (q (w 0xc3ee88331046 0x340038001001e 0x1609c80008007 0x1ff40168075003d) (w 0xc0028001001e 0x1ca2001c0031076 0x24ac1c08015026e 0xc031800f000a))) (q (w 0xbc3f940018002 0x600180630002 0x33c43fe803500a1 0x780030002) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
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
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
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
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2825 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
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
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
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
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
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
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h16 h28 h36 h42 h56 h59 h64 h79 h81 h100 h106 h108 h120 h188
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u80 := (R u16 Z777 16)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u107 := (R u108 (R u106 (R u100 Z2251 100) 106) 108)
  have u112 := (R u108 (R u106 (R u100 Z2260 100) 106) 108)
  have u124 := (R u108 (R u106 (R u100 Z2263 100) 106) 108)
  have u76 := (R u108 (R u106 (R u100 Z2264 100) 106) 108)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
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
  have good : Claims4 f s2727046 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4078,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1104 85),(R u101 (R Z1904 u69 69) 101),(R u121 Z3036 121)⟩,⟨(R u79 Z346 79),Z1305,Z2276,Z3417⟩,⟨(R u16 Z687 16),Z1511,Z2606,Z3756⟩,⟨Z945,Z1634,(R u120 Z2839 120),Z3981⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4102,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1143 21),(R u37 Z1959 37),Z3166⟩,⟨(R u65 Z443 65),Z1341,Z2349,Z3519⟩,⟨(R (R u79 Z773 79) u80 80),Z1536,Z2649,Z3898⟩,⟨Z982,(R u37 (R u1 Z1677 1) 37),(R u120 Z2900 120),Z4018⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4141,(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z1205 u56 56),(R u101 Z1998 101),Z3227⟩,⟨(R u106 Z503 106),Z1390,Z2390,Z3608⟩,⟨(R u21 (R u1 Z836 1) 21),Z1554,(R u37 (R u21 Z2716 21) 37),(R Z3920 u76 76)⟩,⟨Z1022,Z1765,(R u57 Z2926 57),Z4037⟩⟩,⟨⟨⟨(R u100 Z177 100),(R Z4165 u124 124),(R u100 Z177 100),(R u100 Z177 100)⟩,(R u120 Z1227 120),(R u57 Z2080 57),(R u120 Z3305 120)⟩,⟨Z567,(R u21 Z1456 21),(R Z2562 u178 178),Z3663⟩,⟨Z922,Z1588,(R u120 Z2792 120),Z3941⟩,⟨(R u21 Z1057 21),(R u108 (R u100 Z1861 100) 108),(R u121 Z2942 121),Z4058⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4086 u112 112),(R u1 Z11 1),(R u1 Z11 1)⟩,(R u85 Z1108 85),(R u37 Z1908 37),(R u57 Z3106 57)⟩,⟨(R Z401 u80 80),(R (R Z1312 u28 28) u154 154),(R u37 Z2287 37),Z3469⟩,⟨Z714,Z1516,(R (R Z2616 u59 59) u179 179),Z3816⟩,⟨Z957,Z1645,Z2849,Z3989⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4127 u107 107),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1157 85),(R u37 Z1970 37),(R (R Z3180 u64 64) u190 190)⟩,⟨Z459,(R (R (R Z1364 u28 28) u59 59) u155 155),(R u106 Z2362 106),Z3525⟩,⟨(R u16 Z788 16),Z1540,(R u120 Z2674 120),Z3903⟩,⟨(R Z988 u81 81),(R u101 (R u65 Z1703 65) 101),(R u120 Z2907 120),(R Z4024 u107 107)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4146,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u120 Z1215 120),Z2011,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z515,Z1421,(R u79 Z2424 79),Z3612⟩,⟨Z883,Z1562,(R u101 (R u85 Z2742 85) 101),(R Z3925 u76 76)⟩,⟨Z1030,(R Z1788 u36 36),(R u121 Z2930 121),Z4043⟩⟩,⟨⟨(R u100 Z186 100),(R u57 Z1242 57),(R u108 (R u106 Z2144 106) 108),Z3319⟩,⟨Z618,(R u85 Z1478 85),Z2574,Z3670⟩,⟨Z926,(R u79 Z1595 79),Z2797,Z3946⟩,⟨(R u85 Z1064 85),(R u37 Z1875 37),(R u57 Z2947 57),Z4063⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4090,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1112 85),(R u101 Z1933 101),(R u57 Z3118 57)⟩,⟨(R Z405 u80 80),Z1328,(R u101 Z2311 101),Z3495⟩,⟨(R Z720 u80 80),Z1520,Z2639,Z3821⟩,⟨Z968,Z1654,Z2858,Z4001⟩⟩,⟨⟨⟨Z87,(R Z4132 u107 107),Z87,Z87⟩,(R u85 Z1168 85),(R Z1983 u167 167),Z3204⟩,⟨Z473,Z1373,(R u106 Z2374 106),Z3550⟩,⟨(R u16 Z792 16),Z1544,(R u120 Z2680 120),Z3910⟩,⟨(R (R Z1010 u28 28) u148 148),(R u106 (R u100 Z1749 100) 106),(R u120 Z2911 120),Z4028⟩⟩,⟨⟨⟨Z139,(R Z4151 u124 124),Z139,Z139⟩,Z1219,(R u100 Z2044 100),Z3259⟩,⟨Z522,(R (R Z1443 u76 76) u124 124),(R u16 Z2444 16),Z3635⟩,⟨Z898,(R Z1577 u15 15),Z2770,(R (R Z3931 u76 76) u112 112)⟩,⟨Z1039,(R Z1817 u107 107),(R u121 Z2934 121),Z4048⟩⟩,⟨⟨Z288,Z1256,(R u108 (R u106 Z2158 106) 108),Z3325⟩,⟨(R u79 Z645 79),(R u85 Z1493 85),Z2590,Z3701⟩,⟨(R Z930 u81 81),(R u79 Z1599 79),Z2823,(R Z3952 u112 112)⟩,⟨Z1076,(R u101 Z1889 101),(R u57 Z2953 57),(R Z4069 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z4098 u124 124),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1133 21),(R u101 Z1939 101),(R u121 Z3143 121)⟩,⟨(R u1 Z420 1),Z1337,Z2332,Z3503⟩,⟨(R u79 Z764 79),Z1529,Z2644,Z3866⟩,⟨Z972,(R Z1658 u80 80),(R u120 Z2896 120),(R Z4011 u124 124)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4136 u112 112),(R u1 Z92 1),(R u1 Z92 1)⟩,Z1187,(R u101 Z1988 101),Z3208⟩,⟨Z491,Z1384,Z2383,Z3598⟩,⟨(R u16 Z796 16),Z1549,(R u100 Z2689 100),(R Z3915 u124 124)⟩,⟨(R (R Z1015 u28 28) u148 148),(R u100 Z1754 100),(R u57 Z2918 57),Z4033⟩⟩,⟨⟨⟨Z158,Z4158,Z158,Z158⟩,(R u120 Z1223 120),(R u120 Z2053 120),Z3263⟩,⟨(R u79 Z550 79),Z1447,Z2511,Z3645⟩,⟨Z904,Z1584,(R Z2776 u56 56),(R Z3935 u76 76)⟩,⟨(R u21 Z1045 21),(R u108 (R u100 Z1853 100) 108),(R u121 Z2938 121),Z4052⟩⟩,⟨⟨(R u79 Z331 79),(R u121 Z1274 121),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3352⟩,⟨Z671,Z1504,Z2594,Z3746⟩,⟨Z936,(R u16 Z1614 16),(R Z2829 u56 56),Z3956⟩,⟨(R u21 Z1081 21),(R u101 Z1895 101),(R u121 Z2979 121),Z4073⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4083 u107 107),(R u1 Z6 1),(R u1 Z6 1)⟩,(R u85 Z1105 85),Z1905,(R u121 Z3038 121)⟩,⟨(R u16 Z370 16),(R (R Z1309 u28 28) u154 154),(R u37 Z2278 37),Z3424⟩,⟨Z702,Z1512,Z2610,Z3769⟩,⟨Z946,Z1639,(R u120 Z2840 120),Z3983⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4124 u107 107) u112 112),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1144 21),(R u37 Z1960 37),Z3175⟩,⟨(R u65 Z446 65),Z1353,(R Z2351 u42 42),Z3521⟩,⟨(R (R u79 Z774 79) u80 80),Z1537,Z2651,Z3900⟩,⟨(R Z983 u81 81),(R u37 (R u1 Z1678 1) 37),(R u120 Z2901 120),Z4019⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4142,(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z1206 u56 56),(R u101 Z1999 101),Z3231⟩,⟨(R u106 Z504 106),Z1391,Z2394,Z3609⟩,⟨(R u21 (R u1 Z842 1) 21),Z1557,(R u37 (R u21 Z2719 21) 37),(R Z3922 u76 76)⟩,⟨Z1026,Z1782,(R u57 Z2927 57),(R Z4040 u107 107)⟩⟩,⟨⟨⟨Z179,(R Z4166 u124 124),Z179,Z179⟩,(R u120 Z1228 120),(R Z2086 u42 42),(R (R Z3313 u112 112) u124 124)⟩,⟨(R u16 Z570 16),(R u21 Z1458 21),(R Z2563 u178 178),Z3665⟩,⟨Z923,(R u79 Z1589 79),(R u120 Z2793 120),Z3943⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u108 (R u100 Z1862 100) 108),(R u121 Z2943 121),Z4059⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4087,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1109 85),(R u37 Z1910 37),(R u57 Z3111 57)⟩,⟨Z402,(R (R Z1314 u28 28) u154 154),(R Z2299 u173 173),Z3475⟩,⟨Z717,Z1517,(R (R Z2618 u59 59) u179 179),Z3817⟩,⟨Z959,Z1647,Z2850,Z3990⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4128 u107 107),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1159 85),(R u37 Z1971 37),(R (R Z3181 u64 64) u190 190)⟩,⟨Z462,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2365,Z3545⟩,⟨(R u16 Z789 16),Z1541,(R u100 Z2676 100),Z3905⟩,⟨Z989,(R u101 (R u65 Z1704 65) 101),(R u120 Z2908 120),(R Z4025 u112 112)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4147,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1216,Z2026,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z516,Z1422,(R u79 Z2428 79),Z3613⟩,⟨Z894,Z1566,(R u101 (R u85 Z2745 85) 101),(R Z3926 u76 76)⟩,⟨Z1035,(R u100 Z1797 100),(R u121 Z2931 121),Z4044⟩⟩,⟨⟨(R Z272 u5 5),(R u57 Z1245 57),(R u108 (R u106 Z2147 106) 108),Z3321⟩,⟨(R (R Z639 u5 5) u15 15),(R u85 Z1482 85),Z2586,Z3689⟩,⟨Z927,(R u79 Z1596 79),Z2799,Z3947⟩,⟨(R u85 Z1066 85),(R u37 Z1879 37),(R u57 Z2948 57),Z4064⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4092,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1129,(R u101 Z1934 101),(R u121 Z3132 121)⟩,⟨Z406,Z1331,(R u101 Z2317 101),Z3498⟩,⟨(R Z721 u80 80),Z1521,Z2641,Z3823⟩,⟨Z969,(R Z1655 u80 80),(R u120 Z2887 120),Z4003⟩⟩,⟨⟨⟨Z88,(R Z4133 u112 112),Z88,Z88⟩,(R u85 Z1170 85),(R u101 Z1985 101),Z3205⟩,⟨Z476,Z1375,Z2375,Z3551⟩,⟨(R u16 Z793 16),Z1545,(R u100 Z2683 100),Z3911⟩,⟨(R (R Z1011 u28 28) u148 148),(R u100 Z1750 100),(R u57 Z2915 57),Z4029⟩⟩,⟨⟨⟨Z141,Z4152,Z141,Z141⟩,Z1220,(R u120 Z2047 120),Z3260⟩,⟨Z528,(R (R Z1444 u76 76) u124 124),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3641⟩,⟨Z899,Z1580,Z2771,(R Z3932 u76 76)⟩,⟨Z1040,(R u108 (R u100 Z1846 100) 108),(R u121 Z2935 121),Z4049⟩⟩,⟨⟨Z293,(R u121 Z1265 121),(R u106 Z2168 106),Z3327⟩,⟨(R u79 Z647 79),Z1496,Z2591,Z3703⟩,⟨(R Z931 u81 81),Z1606,Z2824,Z3953⟩,⟨(R u21 Z1077 21),(R u101 Z1890 101),(R u57 Z2955 57),(R Z4070 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4099,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1140 21),(R u101 Z1941 101),(R u121 Z3144 121)⟩,⟨(R Z429 u137 137),Z1338,Z2339,Z3505⟩,⟨(R u79 Z768 79),Z1530,Z2645,Z3868⟩,⟨Z979,Z1659,(R u120 Z2897 120),Z4013⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4138 u112 112) u124 124),(R u1 Z100 1),(R u1 Z100 1)⟩,Z1193,(R u101 Z1995 101),Z3209⟩,⟨(R u106 Z492 106),Z1387,Z2385,Z3602⟩,⟨(R u16 Z797 16),Z1550,(R u120 (R u100 Z2692 100) 120),Z3916⟩,⟨Z1016,(R u106 Z1755 106),(R u57 Z2923 57),Z4034⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4159,(R Z164 u36 36),(R Z164 u36 36)⟩,(R u120 Z1224 120),(R u120 (R u100 Z2056 100) 120),(R u120 Z3292 120)⟩,⟨(R u79 Z555 79),(R u21 Z1449 21),(R u121 Z2516 121),Z3649⟩,⟨Z906,(R u79 Z1585 79),(R Z2777 u56 56),(R (R Z3937 u76 76) u124 124)⟩,⟨(R u21 Z1046 21),(R u108 (R u100 Z1855 100) 108),(R u121 Z2939 121),(R Z4055 u107 107)⟩⟩,⟨⟨(R u79 Z334 79),(R u121 Z1277 121),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3375⟩,⟨(R u16 Z674 16),Z1506,Z2600,Z3747⟩,⟨Z941,(R u16 Z1620 16),(R Z2830 u56 56),(R Z3958 u124 124)⟩,⟨(R u21 Z1083 21),(R u101 Z1896 101),(R u121 (R u106 Z2980 106) 121),Z4074⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4084 u107 107),(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1106 85),(R u37 Z1906 37),(R u121 Z3040 121)⟩,⟨(R Z376 u136 136),(R (R Z1310 u28 28) u154 154),(R u37 Z2281 37),Z3443⟩,⟨Z705,Z1513,Z2613,Z3810⟩,⟨Z954,Z1641,(R u120 Z2841 120),Z3985⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4125 u107 107),(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1154 u151 151),(R u37 Z1961 37),Z3178⟩,⟨(R u65 Z447 65),Z1358,(R Z2354 u42 42),Z3522⟩,⟨(R (R u79 Z775 79) u80 80),Z1538,Z2656,Z3901⟩,⟨(R Z985 u81 81),(R u101 (R u65 Z1692 65) 101),(R u120 Z2902 120),Z4020⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4143,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1213,(R u101 Z2000 101),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u106 Z505 106),Z1392,Z2399,Z3610⟩,⟨(R u21 (R u1 Z847 1) 21),Z1558,(R u37 (R u21 Z2720 21) 37),(R Z3923 u76 76)⟩,⟨Z1027,Z1785,(R u57 Z2928 57),(R Z4041 u112 112)⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4167,(R u100 Z180 100),(R u100 Z180 100)⟩,Z1235,(R u121 (R u106 Z2096 106) 121),Z3317⟩,⟨(R u16 Z576 16),(R Z1470 u157 157),(R Z2565 u178 178),Z3666⟩,⟨Z924,(R u79 Z1591 79),(R u120 Z2794 120),Z3944⟩,⟨(R u85 Z1060 85),(R u100 Z1867 100),(R u121 Z2944 121),Z4060⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4088,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1110 85),(R u37 Z1911 37),(R u57 Z3112 57)⟩,⟨(R Z403 u80 80),Z1322,(R u101 Z2304 101),Z3488⟩,⟨(R Z718 u80 80),Z1518,(R (R Z2619 u59 59) u179 179),Z3818⟩,⟨Z962,Z1650,Z2851,(R Z3997 u107 107)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4130 u107 107) u124 124),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1166 85),(R u37 Z1972 37),(R (R Z3182 u64 64) u190 190)⟩,⟨Z465,(R (R (R Z1366 u28 28) u59 59) u155 155),(R u106 Z2372 106),Z3546⟩,⟨(R u16 Z790 16),Z1542,Z2677,(R Z3908 u107 107)⟩,⟨Z990,Z1712,(R u120 Z2909 120),Z4026⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4148,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u120 Z1217 120),(R (R Z2034 u36 36) u56 56),Z3246⟩,⟨Z520,Z1425,(R (R Z2429 u107 107) u112 112),Z3632⟩,⟨Z896,Z1571,(R u101 (R u85 Z2746 85) 101),(R Z3927 u76 76)⟩,⟨Z1037,(R u100 Z1798 100),(R u121 Z2932 121),Z4045⟩⟩,⟨⟨Z284,(R u57 Z1248 57),(R u108 (R u106 Z2154 106) 108),Z3322⟩,⟨(R (R Z640 u5 5) u15 15),(R u85 Z1488 85),Z2588,Z3690⟩,⟨Z928,Z1597,Z2804,Z3948⟩,⟨(R u85 Z1068 85),(R u37 Z1882 37),(R u57 Z2950 57),Z4065⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z4093,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R u21 Z1130 21),(R u101 Z1936 101),(R u121 Z3137 121)⟩,⟨(R u1 Z408 1),Z1335,Z2325,Z3500⟩,⟨(R Z723 u80 80),Z1524,Z2642,Z3825⟩,⟨Z970,(R Z1656 u80 80),(R u120 Z2888 120),Z4005⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4134 u112 112),(R u1 Z90 1),(R u1 Z90 1)⟩,Z1180,(R u101 Z1986 101),Z3206⟩,⟨(R Z481 u42 42),Z1377,(R Z2379 u112 112),Z3557⟩,⟨(R u16 Z794 16),Z1546,(R u120 (R u100 Z2685 100) 120),Z3912⟩,⟨(R (R Z1013 u28 28) u148 148),(R u106 (R u100 Z1752 100) 106),(R u57 Z2916 57),(R Z4031 u124 124)⟩⟩,⟨⟨⟨Z149,Z4153,Z149,Z149⟩,(R u120 Z1221 120),(R u120 (R u100 Z2049 100) 120),Z3261⟩,⟨Z532,(R (R Z1445 u76 76) u124 124),Z2488,Z3642⟩,⟨Z901,(R u79 Z1582 79),Z2772,(R Z3933 u76 76)⟩,⟨Z1041,(R u108 (R u100 Z1849 100) 108),(R u121 Z2936 121),Z4050⟩⟩,⟨⟨(R Z296 u69 69),(R u121 Z1268 121),Z2181,Z3328⟩,⟨(R u79 Z648 79),Z1500,Z2592,Z3706⟩,⟨(R Z932 u81 81),Z1608,Z2825,Z3954⟩,⟨(R u21 Z1078 21),(R u101 Z1892 101),(R u121 Z2977 121),Z4071⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4100,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1141 21),Z1957,(R u121 Z3150 121)⟩,⟨(R u65 Z434 65),Z1339,Z2343,Z3506⟩,⟨(R (R u79 Z771 79) u80 80),Z1532,Z2646,(R Z3895 u76 76)⟩,⟨Z980,(R u37 (R u1 Z1666 1) 37),(R u120 Z2898 120),Z4015⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4139 u112 112),(R u1 Z102 1),(R u1 Z102 1)⟩,Z1199,(R u101 Z1996 101),Z3210⟩,⟨(R u106 Z495 106),Z1388,Z2387,Z3603⟩,⟨(R u16 (R Z798 u15 15) 16),Z1552,Z2700,Z3917⟩,⟨Z1017,(R u106 Z1756 106),(R u57 Z2924 57),Z4035⟩⟩,⟨⟨⟨Z173,Z4160,Z173,Z173⟩,Z1225,Z2064,Z3294⟩,⟨(R (R Z562 u76 76) u107 107),(R u21 Z1452 21),Z2541,Z3651⟩,⟨Z920,Z1586,(R u120 Z2790 120),(R Z3938 u76 76)⟩,⟨(R u21 Z1049 21),(R u108 (R u100 Z1858 100) 108),(R u121 Z2940 121),(R Z4056 u112 112)⟩⟩,⟨⟨(R u79 Z335 79),(R u121 Z1280 121),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3376⟩,⟨(R u16 Z683 16),Z1507,Z2601,Z3749⟩,⟨Z943,(R (R (R Z1628 u28 28) u64 64) u160 160),(R u120 Z2837 120),Z3959⟩,⟨(R u21 Z1085 21),(R u101 Z1898 101),(R u121 Z2981 121),(R Z4076 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z4085 u112 112),(R u1 Z10 1),(R u1 Z10 1)⟩,(R u85 Z1107 85),(R u37 Z1907 37),Z3105⟩,⟨(R Z400 u80 80),(R (R Z1311 u28 28) u154 154),(R u37 Z2284 37),Z3445⟩,⟨Z706,Z1515,(R (R Z2615 u59 59) u179 179),Z3811⟩,⟨Z956,Z1643,(R u120 Z2842 120),Z3987⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4126 u107 107),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1156 85),(R u37 Z1969 37),(R (R Z3179 u64 64) u190 190)⟩,⟨Z455,(R (R (R Z1363 u28 28) u59 59) u155 155),(R u106 Z2361 106),Z3524⟩,⟨(R u79 Z776 79),Z1539,Z2662,Z3902⟩,⟨(R Z986 u81 81),(R u101 (R u65 Z1698 65) 101),(R u120 Z2906 120),Z4021⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4145 u124 124),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1214,Z2009,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z512,Z1393,(R Z2404 u15 15),Z3611⟩,⟨(R u21 (R u1 Z849 1) 21),Z1560,(R u101 (R u85 Z2736 85) 101),(R Z3924 u76 76)⟩,⟨Z1029,(R Z1787 u36 36),(R (R (R u57 Z2929 57) u59 59) u185 185),Z4042⟩⟩,⟨⟨(R u100 Z183 100),(R u57 Z1239 57),(R u121 (R u106 Z2100 106) 121),Z3318⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u85 Z1475 85),(R Z2567 u178 178),Z3668⟩,⟨Z925,Z1592,(R u120 Z2795 120),Z3945⟩,⟨(R u85 Z1062 85),(R u37 Z1873 37),(R u121 Z2945 121),(R Z4062 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4089,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1111 85),(R u37 Z1913 37),(R u57 Z3117 57)⟩,⟨(R Z404 u80 80),Z1325,(R u101 Z2310 101),Z3491⟩,⟨(R Z719 u80 80),Z1519,(R (R Z2620 u59 59) u179 179),Z3820⟩,⟨Z967,(R Z1653 u80 80),Z2852,(R Z3999 u112 112)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4131 u107 107),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1167 85),(R u37 Z1974 37),(R (R Z3184 u64 64) u190 190)⟩,⟨Z471,Z1369,(R u106 Z2373 106),Z3548⟩,⟨(R u16 Z791 16),Z1543,(R u120 (R u100 Z2679 100) 120),(R Z3909 u112 112)⟩,⟨Z992,(R (R Z1734 u36 36) u42 42),(R u120 Z2910 120),Z4027⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4149,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u120 Z1218 120),(R u120 (R u100 Z2043 100) 120),Z3258⟩,⟨Z521,Z1431,(R u16 Z2439 16),Z3633⟩,⟨Z897,(R Z1574 u15 15),Z2753,(R (R Z3930 u76 76) u107 107)⟩,⟨Z1038,(R u100 Z1801 100),(R u121 Z2933 121),(R Z4047 u124 124)⟩⟩,⟨⟨Z287,(R u57 Z1251 57),(R u108 (R u106 Z2156 106) 108),Z3323⟩,⟨(R (R Z642 u5 5) u15 15),(R u85 Z1490 85),Z2589,Z3691⟩,⟨Z929,(R u79 Z1598 79),Z2806,(R Z3951 u107 107)⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u37 (R Z1888 u5 5) 37),(R u57 Z2951 57),Z4066⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4097 u124 124),Z35,Z35⟩,(R u21 Z1131 21),(R u101 Z1937 101),(R u121 Z3138 121)⟩,⟨(R u1 Z415 1),Z1336,Z2329,Z3501⟩,⟨(R u79 Z761 79),Z1527,Z2643,Z3854⟩,⟨Z971,(R Z1657 u80 80),(R u120 Z2889 120),Z4006⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4135 u112 112),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1182,(R u101 Z1987 101),Z3207⟩,⟨(R Z484 u42 42),Z1381,Z2382,Z3560⟩,⟨(R u16 Z795 16),Z1547,(R u120 Z2686 120),Z3913⟩,⟨(R (R Z1014 u28 28) u148 148),(R u106 (R u100 Z1753 100) 106),(R u57 Z2917 57),Z4032⟩⟩,⟨⟨⟨Z155,(R Z4157 u124 124),Z155,Z155⟩,Z1222,(R u100 Z2050 100),Z3262⟩,⟨(R Z533 u15 15),(R (R Z1446 u76 76) u124 124),(R u57 Z2490 57),Z3644⟩,⟨Z903,Z1583,Z2773,(R Z3934 u76 76)⟩,⟨(R u21 Z1044 21),(R u100 Z1851 100),(R u121 Z2937 121),Z4051⟩⟩,⟨⟨(R Z298 u69 69),(R u121 Z1271 121),Z2188,Z3351⟩,⟨(R u79 Z660 79),Z1501,Z2593,Z3742⟩,⟨(R Z934 u81 81),(R u16 Z1609 16),Z2826,Z3955⟩,⟨(R u21 Z1080 21),(R u101 Z1894 101),(R u121 (R u106 Z2978 106) 121),Z4072⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4101,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1142 21),Z1958,Z3158⟩,⟨(R u65 Z437 65),Z1340,Z2345,Z3517⟩,⟨(R (R u79 Z772 79) u80 80),Z1533,Z2647,Z3896⟩,⟨Z981,(R u37 (R u1 Z1672 1) 37),(R u120 Z2899 120),Z4017⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4140 u112 112),(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z1204 u56 56),(R u101 Z1997 101),Z3211⟩,⟨Z502,Z1389,Z2388,Z3606⟩,⟨(R u16 (R Z801 u15 15) 16),Z1553,(R u37 (R u21 Z2710 21) 37),(R Z3918 u76 76)⟩,⟨Z1018,(R u106 Z1758 106),(R u57 Z2925 57),Z4036⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4161,(R u100 Z174 100),(R u100 Z174 100)⟩,(R u120 Z1226 120),(R u57 Z2076 57),(R u120 Z3299 120)⟩,⟨(R u16 Z566 16),(R u21 Z1455 21),Z2548,Z3661⟩,⟨Z921,(R u79 Z1587 79),(R u120 Z2791 120),(R Z3939 u76 76)⟩,⟨(R u21 Z1053 21),(R u108 (R u100 Z1859 100) 108),(R u121 Z2941 121),Z4057⟩⟩,⟨⟨(R u79 Z344 79),Z1288,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3412⟩,⟨(R u16 Z684 16),Z1510,Z2604,Z3752⟩,⟨Z944,Z1633,(R u120 Z2838 120),Z3960⟩,⟨(R u85 Z1103 85),(R u101 Z1901 101),(R u121 (R u106 Z2982 106) 121),Z4077⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
