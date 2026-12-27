import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s1884242 : Store4 := (node (node (node (node (node (lf 57349) (lf 68723839311901) (lf 59930162274341) (lf 3228003)) (node (lf 83417800140907063963435012) (lf 745551) (lf 1153052362330144976) (lf 125355600674856)) (node (lf 4362346525) (lf 50583239802948) (lf 68727664771132) (lf 4362346525)) (node (lf 4228259887) (lf 105181121531399715726917660) (lf 3277083) (lf 4228259887))) (node (node (lf 4764852231) (lf 4362592303) (lf 495453140528414758) (lf 3309947)) (node (lf 5838659591) (lf 14832738501) (lf 2056439) (lf 138551351017536)) (node (lf 106113677893785) (lf 51682885550102) (lf 9445881521099733975230) (lf 106113677893785)) (node (lf 11215841098488869093392) (lf 1826911) (lf 3309867) (lf 11215841098488869093392))) (node (node (lf 13691486349) (lf 35738289045536) (lf 1908967) (lf 125354526933016)) (node (lf 972861642219094152) (lf 16040730831) (lf 16712130775) (lf 139654620758136)) (node (lf 10773348923201055662084) (lf 14564368537) (lf 17249018081) (lf 10773348923201055662084)) (node (lf 29140413874196) (lf 8523604047) (lf 3277119) (lf 29140413874196))) (node (node (lf 3025491222364862709779) (lf 56630687883271) (lf 1639378441399271468) (lf 1376296)) (node (lf 8117414157133615890572) (lf 15101206673) (lf 8523849851) (lf 8117414157133615890572)) (node (lf 15570698409) (lf 1810525) (lf 3227913) (lf 15570698409)) (node (lf 4228341811) (lf 53332622835744) (lf 3293515) (lf 4228341811)))) (node (node (node (lf 1409359877) (lf 95507501207548606221221916) (lf 486445941139210276) (lf 3244397)) (node (lf 117108525703317) (lf 1794255) (lf 1153052362061512880) (lf 105565196386356)) (node (lf 6509830169) (lf 134705007206597) (lf 9445872513900345131196) (lf 6509830169)) (node (lf 3154436111) (lf 123709890977949) (lf 3260709) (lf 3154436111))) (node (node (lf 1122313) (lf 8523341871) (lf 135255501365446) (lf 1179664)) (node (lf 18143619768341) (lf 1695823) (lf 16980582645) (lf 138552693194836)) (node (lf 106113677861009) (lf 9076798002144061571222) (lf 17249067261) (lf 106113677861009)) (node (lf 105564995911824) (lf 53332690001999) (lf 3244337) (lf 105564995911824))) (node (node (lf 9961593105863934074886) (lf 1153027620096835744) (lf 16712016101) (lf 139648178307096)) (node (lf 3959660571) (lf 1712209) (lf 2089207) (lf 3959660571)) (node (lf 56627600613383) (lf 16711884953) (lf 3162371) (lf 56627600613383)) (node (lf 134153036538004) (lf 140202833862871) (lf 3227973) (lf 134153036538004))) (node (node (lf 46730922074131) (lf 15503909063) (lf 138554371768524) (lf 1753174)) (node (lf 6375612439) (lf 5839167571) (lf 8523833403) (lf 6375612439)) (node (lf 385069) (lf 68725718605909) (lf 3326221) (lf 385069)) (node (lf 4501284810151336230938) (lf 9445746397716005191840) (lf 3244369) (lf 4501284810151336230938)))) (node (node (node (lf 2483200005) (lf 139101174472885) (lf 134155989721284) (lf 3211631)) (node (lf 116560313385109) (lf 6241787981) (lf 1007667) (lf 126455917625396)) (node (lf 35736342732825) (lf 9003002018649834406036) (lf 9445872510601273245884) (lf 35736342732825)) (node (lf 1450033) (lf 139103322218709) (lf 3211559) (lf 1450033))) (node (node (lf 9739988966106397196292) (lf 1581121) (lf 66527500755045) (lf 125353990062096)) (node (lf 13745371906056) (lf 5436465167) (lf 16980549861) (lf 125359358771296)) (node (lf 29140078370853) (lf 136903762043093) (lf 17249067233) (lf 29140078370853)) (node (lf 1378133375302656018) (lf 6510338127) (lf 3309875) (lf 1378133375302656018))) (node (node (lf 97317584773257) (lf 1459212463857246212) (lf 15638241449) (lf 105563585773596)) (node (lf 51129237069845) (lf 1513254010252525584) (lf 2039929) (lf 51129237069845)) (node (lf 22542605918217) (lf 6241869907) (lf 3252619) (lf 22542605918217)) (node (lf 2015422) (lf 1008928926708973774) (lf 3211591) (lf 2015422))) (node (node (lf 29139004497941) (lf 1044953874766020804) (lf 1648378493358686254) (lf 2031736)) (node (lf 279240770828025870) (lf 5839151123) (lf 16980599003) (lf 279240770828025870)) (node (lf 3288703013) (lf 53332555767837) (lf 3293455) (lf 3288703013)) (node (lf 68723839311931) (lf 6913040483) (lf 3178845) (lf 68723839311931)))) (node (node (node (lf 1543577607) (lf 138551351550108) (lf 61029808365639) (lf 3252619)) (node (lf 1677910023) (lf 5167947789) (lf 67076786634802) (lf 117660629778496)) (node (lf 53328528744465) (lf 1761367) (lf 69827176415294) (lf 53328528744465)) (node (lf 35737416605737) (lf 139103322218653) (lf 3162411) (lf 35737416605737))) (node (node (lf 92369178460297) (lf 35738221944865) (lf 15638257893) (lf 98966247473176)) (node (lf 119307280507029) (lf 7449862223) (lf 16443547829) (lf 126459138850916)) (node (lf 55528088969221) (lf 15101272277) (lf 141304224751841) (lf 55528088969221)) (node (lf 29140480991253) (lf 8523604059) (lf 3244349) (lf 29140480991253))) (node (node (lf 3422724115) (lf 15369674949) (lf 1941613) (lf 125354795368476)) (node (lf 51129237020685) (lf 15101206733) (lf 1121531563521933528) (lf 51129237020685)) (node (lf 468396903785332744) (lf 8255168603) (lf 3326211) (lf 468396903785332744)) (node (lf 4228358203) (lf 53332690051105) (lf 3162443) (lf 4228358203))) (node (node (lf 46732801155093) (lf 1044953874766020744) (lf 17114718415) (lf 105564391079976)) (node (lf 423372451980951566) (lf 14698602707) (lf 68727731888189) (lf 423372451980951566)) (node (lf 7315234853) (lf 68725718556749) (lf 3227925) (lf 7315234853)) (node (lf 35738221977629) (lf 59930162520101) (lf 3293533) (lf 35738221977629))))) (node (node (node (node (lf 155653) (lf 68723570810925) (lf 486445941139456068) (lf 3309923)) (node (lf 83418980732527781374738436) (lf 181425459019852) (lf 1153052362330144944) (lf 126455112319016)) (node (lf 6509830173) (lf 50583239802900) (lf 563017030879117372) (lf 6509830173)) (node (lf 3288719375) (lf 105181121517887267174711324) (lf 3326235) (lf 3288719375))) (node (node (lf 2617434119) (lf 69823350956079) (lf 468430992672604198) (lf 3342715)) (node (lf 14429659287) (lf 15906480325) (lf 2023635) (lf 139650862661696)) (node (lf 123705863938201) (lf 122609976631447) (lf 9445881521099197104318) (lf 123705863938201)) (node (lf 11215908654132681342992) (lf 53332690034775) (lf 3326251) (lf 11215908654132681342992))) (node (node (lf 3154255887) (lf 35738154827808) (lf 15638257833) (lf 126454038577176)) (node (lf 972865490711134344) (lf 14966972615) (lf 2040055) (lf 139654889193596)) (node (lf 10773348927599370608644) (lf 16711950553) (lf 17249018049) (lf 10773348927599370608644)) (node (lf 32988905898004) (lf 123710025195735) (lf 3350935) (lf 32988905898004))) (node (node (lf 1220629) (lf 1468229558850871302) (lf 16980484325) (lf 1474612)) (node (lf 2214813719) (lf 1712273) (lf 8389615707) (lf 2214813719)) (node (lf 127555161366664) (lf 53332555817045) (lf 3293449) (lf 127555161366664)) (node (lf 8254906427) (lf 53332488618016) (lf 3342667) (lf 8254906427)))) (node (node (node (lf 4630585349) (lf 95509714830349899919622172) (lf 1099008067021611204) (lf 3309933)) (node (lf 117110136316053) (lf 14631420108) (lf 1153051262549885104) (lf 116560312827956)) (node (lf 4362346513) (lf 121510330671253) (lf 9445872513900345000124) (lf 4362346513)) (node (lf 7449468967) (lf 139103053766869) (lf 3309861) (lf 7449468967))) (node (node (lf 22541666164743) (lf 11732696719620923932718) (lf 1108016365787996358) (lf 92368640737296)) (node (lf 13745439023113) (lf 5436465223) (lf 16712114405) (lf 139652204838996)) (node (lf 123705863905425) (lf 9076798002144061472918) (lf 141304359002337) (lf 123705863905425)) (node (lf 3959857203) (lf 69825498701911) (lf 3260721) (lf 3959857203))) (node (node (lf 44533509398541) (lf 1613893) (lf 1908965) (lf 1277980)) (node (lf 6107144219) (lf 53331750412305) (lf 16577781975) (lf 6107144219)) (node (lf 1324114368627269638) (lf 9150593986187843240088) (lf 3187075) (lf 1324114368627269638)) (node (lf 16376045716) (lf 140202833862863) (lf 3260741) (lf 16376045716))) (node (node (lf 46731190509587) (lf 126458200178887) (lf 1957999) (lf 1835104)) (node (lf 6375858209) (lf 6107603027) (lf 8255135803) (lf 6375858209)) (node (lf 483373) (lf 51133398294557) (lf 3162383) (lf 483373)) (node (lf 1548349) (lf 9445746397716005126304) (lf 3293521) (lf 1548349)))) (node (node (node (lf 4630683653) (lf 139101174472861) (lf 134156258156740) (lf 3285391)) (node (lf 1237015) (lf 7315529805) (lf 811091) (lf 138550545711156)) (node (lf 35736342732817) (lf 9002984002601856041108) (lf 2089087) (lf 35736342732817)) (node (lf 35737416622121) (lf 123709890928797) (lf 3227943) (lf 35737416622121))) (node (node (lf 9740061023700435124228) (lf 35738356260913) (lf 57731273498665) (lf 85772107743256)) (node (lf 17593863946248) (lf 6375989319) (lf 16980549845) (lf 126458870415456)) (node (lf 55528357437477) (lf 15101272279) (lf 17249067201) (lf 55528357437477)) (node (lf 1482805) (lf 8523620447) (lf 3326259) (lf 1482805))) (node (node (lf 7674638256168252833928) (lf 1459221259950268420) (lf 2040041) (lf 116558702215196)) (node (lf 33537319477269) (lf 15101206735) (lf 9445854497302812360920) (lf 33537319477269)) (node (lf 26940786663433) (lf 8255152219) (lf 3260675) (lf 26940786663433)) (node (lf 16510337174) (lf 1144036915530088654) (lf 3227975) (lf 16510337174))) (node (node (lf 46731190542357) (lf 972891882010476680) (lf 1648386740299874350) (lf 2064508)) (node (lf 423355958903881742) (lf 12470404365078758055954) (lf 17114816731) (lf 423355958903881742)) (node (lf 4094042157) (lf 68725987057741) (lf 3326223) (lf 4094042157)) (node (lf 68723570860085) (lf 194620404039779) (lf 3195229) (lf 68723570860085)))) (node (node (node (lf 2617319431) (lf 1564735) (lf 56631493189671) (lf 3187075)) (node (lf 5838675991) (lf 7315628109) (lf 2023669) (lf 123158187999296)) (node (lf 53330676293657) (lf 51682885648454) (lf 69826371108926) (lf 53330676293657)) (node (lf 26941055115281) (lf 139103053717709) (lf 3195179) (lf 26941055115281))) (node (node (lf 24740957921293) (lf 292768064666468384) (lf 15638257893) (lf 105563317338136)) (node (lf 720660063086346376) (lf 6375989263) (lf 16443416757) (lf 138553766936676)) (node (lf 55528894341157) (lf 136904298930389) (lf 17249050849) (lf 55528894341157)) (node (lf 33538661720085) (lf 69825364418639) (lf 3277117) (lf 33538661720085))) (node (node (lf 5570207763) (lf 125358554316997) (lf 68726792429645) (lf 126454307012636)) (node (lf 51131384569877) (lf 1712333) (lf 1153058410315186392) (lf 51131384569877)) (node (lf 468400752277372936) (lf 4501428942933745877018) (lf 3350935) (lf 468400752277372936)) (node (lf 4094124083) (lf 53332622934096) (lf 3195211) (lf 4094124083))) (node (node (lf 46731190509573) (lf 1044953874766004360) (lf 139654017630414) (lf 116559507521576)) (node (lf 1318945) (lf 1744981) (lf 68726792364093) (lf 1318945)) (node (lf 7315365933) (lf 51132995575837) (lf 3277077) (lf 7315365933)) (node (lf 68723839311925) (lf 55531981545509) (lf 3342685) (lf 68723839311925))))) (node (node (node (node (lf 155655) (lf 68723570810909) (lf 486445941139456036) (lf 3178861)) (node (lf 83418980840616371454885892) (lf 1695949) (lf 1071986469257216176) (lf 138549740404776)) (node (lf 2214797329) (lf 46734747664404) (lf 68726725247036) (lf 2214797329)) (node (lf 7449485359) (lf 123709890978005) (lf 3326241) (lf 7449485359))) (node (node (lf 4764917767) (lf 8523358271) (lf 495453140528185382) (lf 83572547584016)) (node (lf 14362542231) (lf 13758931085) (lf 2056403) (lf 117661971955796)) (node (lf 123705863938193) (lf 9076798002144061571270) (lf 9445881518900173848766) (lf 123705863938193)) (node (lf 12953460905) (lf 69825498701915) (lf 3178801) (lf 12953460905))) (node (node (lf 5301739535) (lf 869299194305052832) (lf 16712016103) (lf 136349643374616)) (node (lf 972865490711117960) (lf 16040714439) (lf 17114783975) (lf 972865490711117960)) (node (lf 25841275035655) (lf 15101272217) (lf 141303956119745) (lf 25841275035655)) (node (lf 12617949332) (lf 140202833862875) (lf 3178821) (lf 12617949332))) (node (node (lf 15944596496403) (lf 14430101703) (lf 15906676941) (lf 1572928)) (node (lf 6375612443) (lf 15101206673) (lf 8389615675) (lf 6375612443)) (node (lf 15570641032) (lf 68725987057755) (lf 3326217) (lf 15570641032)) (node (lf 3959840795) (lf 9445746397716005191888) (lf 3178833) (lf 3959840795)))) (node (node (node (lf 1409392645) (lf 95509714816837451367415836) (lf 134156258181349) (lf 3342701)) (node (lf 117110136348821) (lf 1679437) (lf 1007715) (lf 123157382692916)) (node (lf 6509830161) (lf 9003002018649834406084) (lf 9445872513899808129212) (lf 6509830161)) (node (lf 7449600047) (lf 121510733455517) (lf 3326245) (lf 7449600047))) (node (node (lf 22541666164741) (lf 17114341567) (lf 135255904018630) (lf 98965710602256)) (node (lf 18143619751945) (lf 6376005711) (lf 16712114389) (lf 138552827412566)) (node (lf 123708011454617) (lf 123709622509781) (lf 141304359002305) (lf 123708011454617)) (node (lf 3557187603) (lf 6510338135) (lf 3162419) (lf 3557187603))) (node (node (lf 2951623176328392572936) (lf 55531042086981) (lf 15638241449) (lf 92369446043676)) (node (lf 10404369013426366930962) (lf 53331750395921) (lf 2023655) (lf 10404369013426366930962)) (node (lf 1384489) (lf 1794139) (lf 3195139) (lf 1384489)) (node (lf 134153036538004) (lf 140202699612375) (lf 3293509) (lf 134153036538004))) (node (node (lf 46732801122323) (lf 14027382981) (lf 69826438291535) (lf 1867876)) (node (lf 4228079639) (lf 5704933395) (lf 13946306041455445753914) (lf 4228079639)) (node (lf 483375) (lf 53332555767885) (lf 3244303) (lf 483375)) (node (lf 35738222026805) (lf 9445746397715736690848) (lf 3342673) (lf 35738222026805)))) (node (node (node (lf 4630814725) (lf 139100905971869) (lf 1892455) (lf 3309935)) (node (lf 1677910035) (lf 6241755205) (lf 811059) (lf 139650057355316)) (node (lf 53330676293661) (lf 9003002017000365523092) (lf 69827176546398) (lf 53330676293661)) (node (lf 26941189333009) (lf 139103322218701) (lf 3309863) (lf 26941189333009))) (node (node (lf 10268844169) (lf 35738356260897) (lf 66527500754985) (lf 1245208)) (node (lf 17593863929864) (lf 7449731143) (lf 16980549813) (lf 138553498501216)) (node (lf 29139809902597) (lf 136904298930391) (lf 141304358772929) (lf 29139809902597)) (node (lf 33538661834789) (lf 69825364451415) (lf 3178813) (lf 33538661834789))) (node (node (lf 1543675923) (lf 14295867589) (lf 16712016041) (lf 117658213859356)) (node (lf 51129505521685) (lf 15101206735) (lf 1153058410315284712) (lf 51129505521685)) (node (lf 26940786647049) (lf 6241869851) (lf 3285391) (lf 26940786647049)) (node (lf 2015382) (lf 1843297) (lf 3293511) (lf 2015382))) (node (node (lf 29138736029701) (lf 1044949476048404616) (lf 17114718439) (lf 2080894)) (node (lf 423372451980984342) (lf 14430150867) (lf 2072701) (lf 423372451980984342)) (node (lf 7315267629) (lf 53332555702301) (lf 3178773) (lf 7315267629)) (node (lf 68723570860061) (lf 1876069) (lf 3244381) (lf 68723570860061)))) (node (node (node (lf 4764803079) (lf 4362592315) (lf 61029808136231) (lf 3219847)) (node (lf 47830433718279) (lf 6241755149) (lf 2056437) (lf 125357211287616)) (node (lf 53330676293649) (lf 51682885648406) (lf 9445881521099734106334) (lf 53330676293649)) (node (lf 35737416605713) (lf 121510330736797) (lf 3244331) (lf 35737416605713))) (node (node (lf 42333143965709) (lf 35738289143856) (lf 128108608659625) (lf 117657945423896)) (node (lf 7969714099905612644488) (lf 14027448519) (lf 17114800375) (lf 139653278580836)) (node (lf 55528894275589) (lf 123709622493337) (lf 17249050817) (lf 55528894275589)) (node (lf 32988906012708) (lf 6376054863) (lf 3326269) (lf 32988906012708))) (node (node (lf 3422740499) (lf 1630279) (lf 68726792429613) (lf 138548935098396)) (node (lf 2213753419977885646860) (lf 15101206733) (lf 1153058410180968664) (lf 2213753419977885646860)) (node (lf 468400752277356552) (lf 14967087323) (lf 3178761) (lf 468400752277356552)) (node (lf 4094124059) (lf 436900847076114464) (lf 3244363) (lf 4094124059))) (node (node (lf 46732801187861) (lf 647245) (lf 17248919785) (lf 117659019165736)) (node (lf 2214830105) (lf 51132995624981) (lf 68727664902236) (lf 2214830105)) (node (lf 3984766962290204639244) (lf 68725718556701) (lf 3293461) (lf 3984766962290204639244)) (node (lf 35738221912093) (lf 59930430971973) (lf 3318163) (lf 35738221912093))))) (node (node (node (node (lf 141838207991812) (lf 68723570745373) (lf 468429893160960036) (lf 3195245)) (node (lf 99516339658901) (lf 1794253) (lf 1153052362329948336) (lf 139649252048936)) (node (lf 4362346521) (lf 50583239688212) (lf 9445872513900345131228) (lf 4362346521)) (node (lf 4228243495) (lf 139103322218715) (lf 3227941) (lf 4228243495))) (node (node (lf 4765048839) (lf 8523341883) (lf 135255904026855) (lf 85771570872336)) (node (lf 1253401) (lf 15906611405) (lf 137455464251602) (lf 136353669906516)) (node (lf 123708011454621) (lf 8191327264458147414166) (lf 141304359002361) (lf 123708011454621)) (node (lf 12953460881) (lf 6510338139) (lf 3211569) (lf 12953460881))) (node (node (lf 3154239495) (lf 1153027620231151776) (lf 15638257833) (lf 138548666662936)) (node (lf 1946378259) (lf 16040845519) (lf 17114783959) (lf 1946378259)) (node (lf 56628003282983) (lf 136904298930329) (lf 17248821441) (lf 56628003282983)) (node (lf 16376103093) (lf 123710025162959) (lf 3195205) (lf 16376103093))) (node (node (lf 29138736029715) (lf 15503843527) (lf 16980484301) (lf 1736788)) (node (lf 4228128791) (lf 1728595) (lf 8523833435) (lf 4228128791)) (node (lf 127555161366664) (lf 53332555816989) (lf 3260685) (lf 127555161366664)) (node (lf 8254873627) (lf 8302034753247350751392) (lf 3211601) (lf 8254873627)))) (node (node (node (lf 4630618117) (lf 106115557138589) (lf 129757943210180) (lf 3162479)) (node (lf 98966516727957) (lf 5436448837) (lf 1007699) (lf 125356405981236)) (node (lf 6510092321) (lf 8117540287063797563540) (lf 9335178535360133824700) (lf 6510092321)) (node (lf 7449468943) (lf 123709890928845) (lf 3162407) (lf 7449468943))) (node (node (lf 22541666230281) (lf 17047224511) (lf 1908841) (lf 105562780467216)) (node (lf 17593863946260) (lf 7449747535) (lf 16712114357) (lf 139652339056726)) (node (lf 123708011454609) (lf 14564384981) (lf 17249067257) (lf 123708011454609)) (node (lf 3959840787) (lf 69825498701903) (lf 3227955) (lf 3959840787))) (node (node (lf 2951695242168969052172) (lf 55531042021381) (lf 16712016101) (lf 98966515908636)) (node (lf 33537051025429) (lf 1513262256791076940) (lf 2023639) (lf 33537051025429)) (node (lf 26940786663461) (lf 6376104027) (lf 3227907) (lf 26940786663461)) (node (lf 1556630) (lf 140202699579599) (lf 3342661) (lf 1556630))) (node (node (lf 15944596496389) (lf 15637995717) (lf 69826438291503) (lf 1884262)) (node (lf 6375858199) (lf 6107619411) (lf 17114833147) (lf 6375858199)) (node (lf 163831125229612) (lf 68725987057749) (lf 3260687) (lf 163831125229612)) (node (lf 35738222026781) (lf 9445746396616225063072) (lf 3162451) (lf 35738222026781)))) (node (node (node (lf 2508919334607006007301) (lf 105565801316508) (lf 61029942616135) (lf 3342703)) (node (lf 47830433718291) (lf 7315497029) (lf 679987) (lf 116561118134336)) (node (lf 35736342700049) (lf 9003002018649834291348) (lf 69827176546366) (lf 35736342700049)) (node (lf 35737416622097) (lf 123709890863261) (lf 3326247) (lf 35737416622097))) (node (node (lf 11342651529) (lf 35738356162593) (lf 66527500738601) (lf 92369177608216)) (node (lf 88520954929301) (lf 5302181903) (lf 16443547861) (lf 139653010145376)) (node (lf 55528894308389) (lf 16711885015) (lf 17249050873) (lf 55528894308389)) (node (lf 33538661834773) (lf 6376087639) (lf 3195197) (lf 33538661834773))) (node (node (lf 1812111379) (lf 15369609413) (lf 1908905) (lf 123155772080156)) (node (lf 51131384602653) (lf 123709085573265) (lf 1153058410315284696) (lf 51131384602653)) (node (lf 468400752277372964) (lf 6376087635) (lf 3293443) (lf 468400752277372964)) (node (lf 16510337174) (lf 53332690051153) (lf 3342663) (lf 16510337174))) (node (node (lf 46730922074117) (lf 1044953874094915720) (lf 16040911055) (lf 98967321215016)) (node (lf 423372451980984334) (lf 14698586323) (lf 68727732019293) (lf 423372451980984334)) (node (lf 4094009381) (lf 68725987057693) (lf 3195157) (lf 4094009381)) (node (lf 35738221977645) (lf 59930162520133) (lf 3277149) (lf 35738221977645)))) (node (node (node (lf 1543626759) (lf 69823350956091) (lf 495453140528414790) (lf 3277179)) (node (lf 5838659603) (lf 3984911095072614285324) (lf 2007251) (lf 126456722931776)) (node (lf 87046201075363972785569808) (lf 47834259308566) (lf 9445881521099734106302) (lf 87046201075363972785569808)) (node (lf 35737416572945) (lf 139103053717661) (lf 3260715) (lf 35737416572945))) (node (node (lf 9887797121271134789636) (lf 35738289143840) (lf 16712016103) (lf 123155503644696)) (node (lf 972865490711134356) (lf 14966989007) (lf 16712130791) (lf 139653412798566)) (node (lf 10773132750418941878276) (lf 16711885013) (lf 141304224555201) (lf 10773132750418941878276)) (node (lf 32988906012692) (lf 8523604055) (lf 3244351) (lf 32988906012692))) (node (node (lf 5570224147) (lf 56630687948871) (lf 1639370194458083372) (lf 139648446742556)) (node (lf 3394471143134332141580) (lf 1843409) (lf 2056315) (lf 3394471143134332141580)) (node (lf 11812544648) (lf 14967070931) (lf 3211529) (lf 11812544648)) (node (lf 8254890043) (lf 53332622934048) (lf 3260747) (lf 8254890043))) (node (node (lf 46732801122309) (lf 745549) (lf 17248919761) (lf 123156577386536)) (node (lf 2214830097) (lf 51132995510293) (lf 68727664902204) (lf 2214830097)) (node (lf 3288719399) (lf 68725718491165) (lf 3244315) (lf 3288719399)) (node (lf 68723839311917) (lf 57731139018789) (lf 3162467) (lf 68723839311917))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b1612f83a90635 0xd7c0eb832307a1 0xd7e27085188647 0xc02363c2e90639) (w 0x1462364c4fd091e 0x14d41f746cb891e 0x12e425d825a8d9b 0x144424e850c8d9f)) (q (w 0x14361d68320893b 0xc92288c20f0391 0x1472368c4c7079e 0xc3a369c4a3094a) (w 0x141a187c317093e 0x1b56259831789de 0xca236bc2e90605 0x138428046d9898e))) (q (q (w 0xc9c251832a8db7 0xcae1e38265064f 0xc5a286c09b0a19 0x107a18bc4a90a4e) (w 0x14b4285452787e2 0x114c26e46dd89de 0x137424d84da8dbf 0x137630e85da89b7)) (q (w 0x142a370c2df07c9 0x12d436e46e389de 0x118c20546e58422 0x132c214440b84b2) (w 0x74a374c2690dcf 0x12a426b46eb899e 0x1bbe24785148ddb 0x1a6a378c2550619)))) (q (q (q (w 0xd1435b46f3868a 0x1bde27785088deb 0x1b8a2aac5550add 0x114c26d456f8a56) (w 0x193c04586528dc7 0x1bee12a830e8df3 0xfba37ec1a50491 0x22c33b46ff85be)) (q (w 0x130c26c467b8cf6 0x1c0e231849c8e03 0xa0c2d085fd0bc1 0x130426b470582de) (w 0x1c2610d81d28e0f 0x168a385c2110a15 0x74a2d1c16f0ab6 0x1c3e116870d8992))) (q (q (w 0x142a388c495080d 0x1a2a389c215096a 0x1a2e37c80870112 0x10aa37cc4670939) (w 0x8540e4442b899a 0x1a3409686888e2b 0x48c090869a8e2f 0x1c6e22c849c8e33)) (q (w 0x146238ec2e90609 0x115c0b2471f89ce 0x1c8e1ca83e48e43 0xc12392c4c903a9) (w 0x16840b74727892e 0x1ca61cc87128b43 0x1202395c2c508f5 0x1b2c18e472d8546))))) (q (q (q (q (w 0x1cc626781d48e5f 0x59a399c4b50e29 0x1bea39ac457034a 0xd405e439d873a) (w 0x30e01a80c2817b 0x136237dc2590821 0xf7a39bc4ad067e 0x13743084739821e)) (q (w 0x14bc26944dd8506 0x1cf611282408e77 0x13bc28e473f821e 0x1d0e30c854e8e83) (w 0x17723a2c0070b3a 0x1d0e14180070e86 0x10123a3c6190bb9 0xeac18d4749891a))) (q (q (w 0x1d3609b84068e97 0x100a2acc55b0ab1 0x129a2adc3010926 0x1f4181474f89e2) (w 0x12bc26a475186e2 0x1d560fd85008ea7 0xcc4269475789c2 0x11a42404759895a)) (q (w 0x1d6e22c84fe88d3 0x193a3aec0930165 0x116427e475f80e6 0x153c0034761881a) (w 0x12ac3b0454f8aa2 0x70424b83028aa3 0x1d8e01780b28ec3 0x2ba3b2c5a30c2d)))) (q (q (q (w 0xa5c27e47678126 0x1d163a2816e8ed3 0x7ec03c8491037d 0x16740b7476b8eaa) (w 0x1db624684028b3b 0x14022eec5dd0505 0x10323b7c301091e 0x1e40e0477188c6)) (q (w 0x1d7e03c875e8ee7 0x14623bac24b0609 0x152400347778922 0x26c05745498a96) (w 0x1de61b883de8a97 0xc823bdc1090a95 0x1cc181477d8126 0x1e0603180ae8eff))) (q (q (w 0x1d9228fc4ef0a3d 0x14640c68471043e 0xeac1ef47838a2a 0x1d603a80b48f0b) (w 0x14023adc1fb0eb5 0x1e260df87878922 0xd7a3c5c0ef047d 0xeac343478d8766)) (q (w 0xe7c188467d8cfa 0x1e4603e81be8f1f 0x1ce23c9c10307bd 0xdc0624795875a) (w 0x1e66049831e8f2f 0x1ce23cdc4af09b1 0x1e7e1b7879d8766 0xc3a3d0c3ad07bd)))))) (q (q (q (q (q (w 0x89428c47a38496 0xdf428047a5877e 0x1ea624a84048f4f 0xdf436b47ab8382) (w 0x1ebe22984d88f5b 0x13523d8c0730f59 0xcd438347b38892 0x1ed61be83028e0f)) (q (w 0x1ede06480cb0e09 0x1ee619982df04e5 0xc92383c5410e0d 0x171a3ddc2f90786) (w 0x13843d345c78c3a 0x11b423787048f4f 0x1efe16f827a8f7b 0x13623e0c3430dc5))) (q (q (w 0x150426d44d9888a 0x1f1616c83ee8f87 0x28c39847c7872a 0xb541e383ec8f93) (w 0x1ab41df86c28f97 0x1f3e03181c88f9b 0x8b40e847d1860a 0x92c20347d38992)) (q (w 0x142623185088fab 0x1b1a3ebc3bf06bd 0x11d428e47d9877e 0x10b6265842c8a3b) (w 0x109a2acc559000d 0xf2419347db898a 0x1b9e21c86e6864f 0x74a3eec3f10841)))) (q (q (q (w 0x8bc0e947df899a 0x1b661e486d88fc3 0x1a8a3f1c4630825 0xfc421147e58a62) (w 0x1fa627087a48fcf 0xc422a2c5450dbd 0x1f43da47eb8722 0x1fb627085168f6b)) (q (w 0x94c14187470b91 0x148c25085248e8f 0xcae199832a8a47 0x1d4a292c4c10eb1) (w 0x15043e047598986 0x1bee25b86fa8f83 0x1e4a191c4a30645 0x12d43e847ef86ee))) (q (q (w 0x155e2ab80068fa3 0x1a2a6c54d000d 0x16640b740078aa6 0x16662cd816e8aa7) (w 0x6c20b7c59f02dd 0x16c40d8459b8b5e 0x16b62d681b08b3f 0xa0a0d8c5b30361)) (q (w 0x176c14145af8bb2 0x16ce2ef82828b63 0xa0a2ecc5e10505 0x17bc17942838bc6) (w 0x176e30083f285e7 0xfca2efc60307e5 0x187c27643f38bfe 0x178e31184ec8bc3))))) (q (q (q (q (w 0x15aa276c62109d9 0x186c2c7456b8c36 0x17be30d860e8b1f 0x16b22a9c61b0aa5) (w 0x186c2d745ad8c36 0xbce30d82f28b5f 0x15da1f9c61b07e5 0x18742db45778c3a)) (q (w 0x17ce30e85f28b6f 0x15322ffc61d0c0d 0x18742cc454d8c3a 0x16c630e85b08b33) (w 0x15e22b0c6190ac1 0x18642c345798c32 0x164e30c85928b0f 0x174a2e4c6190b91))) (q (q (w 0x18642cd45d38c32 0x176e30c85da8b37 0x172a2c4c6130b11 0x184c2b345cb8c26) (w 0x16ae30985aa8acf 0x5ba003c613000d 0x184c2d9416f8c26 0x158e2fe85628b67)) (q (w 0x15f22b8c5fd0ae1 0x17f42e6457d8bfa 0x17562fe85d48b9b 0x17e22f5c5fd0bd5) (w 0x17f42ab45f98bfa 0x17662fe85d88aaf 0x16322b9c5c30ae5 0x170c2c1458d8b86)))) (q (q (q (w 0x165e2e185968b07 0x16f22b2c5c30ac9 0x170c2b445bd8b86 0x16162e185848ad3) (w 0x1eaa0d8c5c30361 0x116420945c3826e 0xc3c1b085050bfb 0x4dc2044601896e)) (q (w 0x4dc38881bc8c07 0x6b40d587448c0f 0x184e26684288c1f 0x8fa30cc4b90395) (w 0x7e4121461b844a 0xb7c22b82788c3b 0x5d414b87048c3f 0x1762310c405080e))) (q (q (w 0x193a311c3bd076e 0xf92388c1fb0402 0x59216ac3cb05aa 0xe7c24e47ab8886) (w 0x1fce12583148fe3 0x13f23fac32f0625 0x1d0a3fbc405091a 0xac3fcc2ed05d6)) (q (w 0x1c9e39381be8ff7 0x1ff60a381490e89 0x9123ffc4ef0a41 0xe9438f42458436) (w 0x20061d383de8e3f 0x2d4181802d0ff5 0x1d9a3fdc37100e6 0xd8c180476781f6))))))) (q (q (q (q (q (q (w 0x20161d283de9007 0x131c3ff480786c6 0x202e1b0871a9013 0x2ba400c3631001) (w 0x203e034880d812a 0x16ea408c3f70931 0x15ea409c20d02de 0xd9c4024815800e)) (q (w 0x101409c8250900b 0xcbc18848178806 0x1b4240cc08d0623 0xe6c378481b84ca) (w 0x207629687fe8de3 0x5a40fc2270a31 0x4e40168077049e 0xac04c80b2802f))) (q (q (w 0x208e1b783e29043 0x52a412c5b50411 0x2064328482787e2 0x942414c2f50976) (w 0x20ae0ae8409005a 0x7d4416c4e50a01 0x6040c2851683eb 0x6040c2851a905f)) (q (w 0x56401185489063 0x1dc03484010166 0xb441818301005e 0x182c2d785eb05d6) (w 0xa4c15684610c0a 0x5d408483e307be 0x179440085ae8bd7 0x1d0a41ac2d11067)))) (q (q (q (w 0x20e640088378132 0x20ee0e680630169 0x16c42f3483d82aa 0x2106017883a907f) (w 0x562421c83f05a2 0x211601580b30046 0x93410a88011085 0xab425a85eb0ab6)) (q (w 0x200608483e307be 0x2d4421c0730c95 0xab441982d1005e 0x20fe41f82d0908f) (w 0xf8c1ef8801108d 0x17ac2ad824d0212 0x211e38786c29003 0xbc05980930766))) (q (q (w 0x20ce156883305a2 0x20cc350819f1069 0x4241f183df055a 0x17ac2ad824d1002) (w 0x11842ff85a68bd7 0x5d414988018346 0x16bc30284609067 0x212e01681589093)) (q (w 0x1452426c1751091 0x12341f8884f88e2 0x68c0b581710c42 0x18862d885a70c22) (w 0x21460d185530b49 0xc92429c0130811 0x1182265c4cb04d2 0xe9c41f485582ea))))) (q (q (q (q (w 0x102242cc2ad10af 0x21641478293107a 0x173a41ec211096a 0x216e00982510ab2) (w 0xf7c10888411079 0xca241ec4b507c6 0x1d02420c2f5065e 0x1e2c34b485d8a52)) (q (w 0x24c0e6884103d6 0x2d405984cf00c6 0xa3c149840902aa 0x1e2e25a83a110b2) (w 0x210242fc0130169 0x1a5c3518093098e 0x1e2c017819f0166 0xf8c2f5883d0766))) (q (q (w 0x17ae08483df0742 0xbd427784c7094d 0x202629488088f17 0x12d434b878b0d45) (w 0x7842cd859c8f17 0x21062388516907b 0x14122f5c5eb0ce5 0x9342ad486182e6)) (q (w 0xab441a486388b6 0x20b241ac86307c6 0x1a441c482d83e2 0x12c05a80b3002e) (w 0xab44318835005e 0x21641f1401787c6 0xa3c3b684fc8097 0xf8c025883588b6)))) (q (q (q (w 0xfe424c404b8212 0x205640a80849073 0x4e40ac8827080d 0x216c2ec88370b2a) (w 0x2cc02a83a70132 0x12c0178195016a 0xf8c1568017106a 0xf7a00bc5eb0212)) (q (w 0x5e00b804b8212 0x1f722f5c0250845 0x2d2413c18502fe 0x101242cc02d00ee) (w 0x9343fc486587e2 0x107a433c303060e 0x21ae15988698572 0x156242fc02d10bd))) (q (q (w 0x4e405a80b300aa 0x1e2c350486d82aa 0x844107865c8f17 0x12d410881c890df) (w 0x17ae01185ea90e3 0x100a439c28f04a1 0x33407b487587e2 0x214e09c885290ef)) (q (w 0x18342a4886d1095 0x2542a6484b8c0a 0x21e610881c690db 0x24c398487b896a) (w 0x21ec423487d8166 0x3e41588048908f 0x16a40d1816b0456 0x8aa2dfc5bf0ada)))))) (q (q (q (q (q (w 0x16942e081a302d6 0xac4024856b0aaa 0x153c02b80f501e6 0x2cc057802d0b7e) (w 0xa6c20440f59042 0x1941c1422b852a 0x153c2fb855580d2 0xbca2b5c5dd0b66)) (q (w 0xbf617e835100b6 0x11c21a8c1751001 0x20f4157849907e2 0x17bc17e85190a2a) (w 0x2d42d284e900aa 0x5540d188510166 0x16fe41881b302e2 0x18441b185c710e5))) (q (q (w 0x145415784710c42 0x1014204848d10be 0x20c441985bf10ca 0xc422dfc3e10522) (w 0xbc43e431185ea 0x5c1d981090b7e 0x170606c803e8b7f 0x188640b82ff0805)) (q (w 0x2102400c29b1099 0x1c142d8821f0c22 0x8ac2028865091a 0x21542d1860c902f) (w 0xd8c1b380849067 0x21062468514907b 0x20f438282af0c42 0x5bc2d1857b0b9e)))) (q (q (q (w 0x7ac11f821f1066 0x2d40318055039a 0x6cc0aa81390166 0xf8414881990326) (w 0x87c38f416f8236 0x1e0a43ec8331002 0x21f42028865091a 0x123441984048f07)) (q (w 0xabc28d8515043e 0x5bc3c1c2910f06 0x5c25a83b307c2 0x16fc0cc81930236) (w 0x11c41f8862090fb 0x172410f84e90a2e 0x16c42ee87050c22 0x1aa425d83108c43))) (q (q (w 0x2d4031862106da 0xebc400881702aa 0x64c08d8361069e 0x13a428c43118332) (w 0xabc4204621843e 0x188441987050806 0x12ec354880705fe 0x1e0c0aa816f016a)) (q (w 0x21f418883e10522 0x6640c9811b002e 0x1704026416f8b7e 0xd4430682bb0ad2) (w 0xd3c14d8855109a 0x14a429e86a28623 0x26604c88148b7f 0x170602a836d06ea))))) (q (q (q (q (w 0x1542e083b1106d 0x55409c80b3016a 0x1e0e1a783d90366 0xd3c4008853106d) (w 0x34026480180aa 0x216a188c31106a2 0x5d4188480785fe 0x200415d88070812)) (q (w 0x8ac05980b500aa 0x15ac40685588577 0xec4188c34f0506 0xf5c15d8841805a) (w 0x1e0c11583d9108a 0x5fc42081588577 0x1e0c422822b0576 0x14cc36142bb87b2))) (q (q (w 0x1a5a299c5bf0d42 0x21bc0e245bf9052 0x1e0e42386648d2f 0x3e60c0818301f1) (w 0x1e0a414c29b0805 0x1aa23aec1550eba 0x21c40e488418976 0xd9c43ec5bf10de)) (q (w 0x21f243fc36106c6 0x21fc2b5836d06ea 0x2bc016802b00c6 0xe0a43ec3610166) (w 0x94403285c90bea 0x10222fac2ff100e 0xa042fa80f906a2 0xb4015802f04fa)))) (q (q (q (w 0x3e605980af10fa 0x1d7407c80930f05 0x5c0b781090576 0x2cc40080b481f3) (w 0xaee1f885ea82df 0x55400b83b102dd 0x16c20b7c0f90236 0xb442f38577107a)) (q (w 0x4e40cf81b306a3 0x55405980b500aa 0x77407b45778236 0x153c2ce821d047e) (w 0x15dc15885eb9042 0x64c00b816f07c2 0x2d402a81390332 0x3e408d81550166))) (q (q (w 0x4e405980b50b82 0x46c00b81b302aa 0x8ac188416f81f2 0x94442a84088623) (w 0x1a42f385c70bfe 0xc441f0835105a2 0xb4057822b108a 0x17e42aa43518166)) (q (w 0x102442a860b1096 0x54c1a882810bea 0x211405980af005a 0xd8c2d841538456) (w 0x17fc42a840910e6 0x8ac16885e70b8e 0x372188c31107c2 0x2542f5435183de)))))))) (q (q (q (q (q (q (q (w 0xec41f082b10aab 0x54c42281990622 0x6cc08d819f0326 0x18142c7814a82a7) (w 0x101c42a83f10623 0xb442f81590812 0x5bc422822b02a6 0x3e40c9811b002e)) (q (w 0xbf402f80b081f3 0x13fc1fc849905e6 0x169442881e103b2 0x4641ec81a306be) (w 0x1384417836506de 0xb2c427415382e2 0xfc0d1804d07ae 0x15ec2f785670b56))) (q (q (w 0x21400f82bb0aea 0x2cc05a8055102a 0x5c40aa813902a6 0x20bc1bb837306de) (w 0x89c1af415389c2 0x16442d88599075e 0x101c0ba83f10296 0x15440a885f10a6)) (q (w 0x20bc0ac80b3016a 0x10220b7c84509c2 0x17140d1825108ba 0xabc28a42fd8b4a) (w 0x13fa1d7c3af07c2 0x5ba1ebc45d02e6 0x16bc2d281a3005e 0x6cc0a98109075e)))) (q (q (q (w 0xddc1b2837306de 0x54e27083d7105e 0x15404285af0ae9 0x55409c80b3016a) (w 0xfe610f823e82df 0x5bc40b870509f6 0x6cc0a9811b075e 0xddc1b2837306de)) (q (w 0x54e27083d7105e 0x5be25d82f51031 0x15de02682cb0b5d 0x13fa2d2c4f71071) (w 0x9442d285c18eda 0x68c0b685ad0412 0x16ac2dc803f0aee 0x7c17985cb0ace))) (q (q (w 0x20542ba857b0af2 0x2cc05a8055010a 0xd941b981b30212 0x5540b8836f06ee) (w 0x15404c401f8272 0x7c08d80b3016a 0xddc0d981550272 0xac41f0401f86de)) (q (w 0x156414183b10bd6 0xfc424c40858236 0xdcc04a80848133 0x21608d884506ca) (w 0x8fc2c8821d0b31 0x10241f884fb0296 0xb442f8159080e 0x21608d8845010a))))) (q (q (q (q (w 0x5560f8821d047d 0xec41f082b101e5 0x15c079c1550e0a 0x2cc057802d102a) (w 0xd941b981b3010a 0x46c422836f06ee 0x3e400f81930332 0x60c43b4085802e)) (q (w 0xbf41d8816d0302 0x15642a485810506 0x16a20aac095000e 0x5d40a581a30b26) (w 0x101c204817f07e2 0x554016885f02b2 0xb2c022804c82ab 0xfc40a585910b62))) (q (q (w 0x2054006885f080e 0x6540ac80b500aa 0x360d98155005e 0x16bc1d880f507c1) (w 0x2cc017802d05fa 0x6040c180f0808b 0xb440a8057008a 0x211400680b3015e)) (q (w 0xf5a006c1b30212 0x32022c45d0e92 0xddc0a9801f010a 0x3e41b7837306ca) (w 0x1f3c057400d802e 0x36006866c802f 0x7e034805f0605 0x1552026c17510c1)))) (q (q (q (w 0xf84158882b0272 0x1c142a985c501de 0x884121824103b2 0x884079405f8482) (w 0xb4015881500ae 0x6cc02f80b3015e 0x13ec12181ff0482 0x90c1b9836506ee)) (q (w 0x52c2cb85ce80af 0xb40ae405f9056 0x19440640858272 0x16842da8557041a) (w 0x219402f40f38aa6 0x4cc0bd81570456 0x9040ec882101e6 0x90202fc0850486))) (q (q (w 0x15c02f80f38442 0x21b42c840578366 0xbfc05788450296 0x5ec0ab840910ca) (w 0x2140ec88130266 0x17e0d9837106de 0xb8c07ac44104e9 0x13bc294850a81f3)) (q (w 0x17a0aac4b502a7 0x15c12182410442 0x5bc3554057801a 0x86c116878d0cbe) (w 0xddc2df84cf03a2 0x12d4420405f86c2 0xac6108867282df 0x17c332816f038e)))))) (q (q (q (q (q (w 0x12d40e3405f80ae 0x15c332886f0ce6 0x15e02f837106de 0x17e17a808d0629) (w 0x15a165c21b0a31 0x153c2f440578212 0xbc43382d100d2 0x138c41b42f38056)) (q (w 0x2cc0f580550a02 0x218c179883b016a 0x156a17ec2ad10b2 0x1a821ebc28f0526) (w 0x7ac1218651042a 0x155642c82f31076 0xbc2a785e905a1 0x2d4176802b0ab7))) (q (q (w 0xf5c2aa80730606 0xf8c1ef82ad05fa 0x100427e42fd90b2 0x1fe42ee830106b2) (w 0x56c00f80230a9e 0x216417980b302ba 0x4cc409401f855a 0x5740ad81d9030e)) (q (w 0xbcc3fd82430482 0xf5c156801f0d42 0xbce42c83e307be 0xf7c156802f10ad) (w 0x155602b83e3106a 0x2d402a83a7106d 0xf7c15680850166 0x342aa83e3106a)))) (q (q (q (w 0x164c0a5455580ae 0x7ac07780168acf 0x1e2c0b782430482 0x15c1ef800d0766) (w 0xbc41f40178aaa 0x2cc04a883681df 0x21441a83a701de 0x2161f183df055a)) (q (w 0x19ca04ac4e90a2d 0x24c42340ef90f6 0x214077416f8166 0x5e02b800d002e) (w 0xbca042c4790e81 0x340d982fd096a 0x156a179c01700ae 0x21640b78821101e))) (q (q (w 0xf5c156801f0766 0x15c00683e307be 0x19b408482f3002e 0xa3c14986c8801b) (w 0x7e10781c6802f 0xf7a02bc61708e1 0x10dc336416f86de 0x138c280400d801a)) (q (w 0xbf604681cc85e7 0x16821d3c1f107f1 0x1c521ebc1930332 0x88c12043f9811a) (w 0x3600686688aab 0xbf625d820f05f9 0x8fa006c00d0ce1 0x1884382455b83de))))) (q (q (q (q (w 0x1606067835a8aef 0x13f22d5c2eb0601 0xbd426545b988b6 0xecc0b744cb865e) (w 0x171e15683de8b7f 0x208440788590a9d 0xbae17588028bcf 0xf8a2f5c52f0a49)) (q (w 0x23432545ef859a 0x1d2610781c48beb 0x1eba00fc01f0c95 0x3419b84c1095e) (w 0x1db627085148ebb 0x1b56233839b0da9 0x1d623c1c52f0eb1 0x114c3c1478b8a6e))) (q (q (w 0x1cdc2df86a48f07 0x1e0c35784c30236 0x1d7400686990d5a 0x322dfc00d08a6) (w 0x342df878b08a6 0x1ab625e873a8b7f 0x150c22987590019 0x3ca006c00d0b7e)) (q (w 0xff418040f3832e 0x1cee41382408b7f 0x182a3aec86b07c1 0x4c22f82530b9a) (w 0x1b223c1c30302f6 0xf8a3c5c45b049a 0xaac20f45c78b8e 0x1cea157c75d055e)))) (q (q (q (w 0x674121473b8442 0x93c03b83068ebb 0x1ebe25e84268f1b 0x136a3e7c1fb09fd) (w 0x1b8a3fdc4530a86 0x14e43764801867e 0x200e161826a8ddb 0xc6a406c53b0a0d)) (q (w 0x130c37648138742 0x118c2834347868e 0x116420746ed8962 0x12a429b84d6902f) (w 0x14f433c44d78982 0x15242e282529033 0x20ae25d81c89043 0x20d625f843f09a9))) (q (q (w 0x20de08783ad07c1 0x1eca41cc2e70639 0x12f625e84ab0a5e 0x13623d9c45309a9) (w 0x96418644d9866e 0xe4424e483b8672 0x210616f848a907b 0x21161b283a307bd)) (q (w 0x1360ff804d0485 0xccc423c2df07d9 0xd3c1ab83029097 0x1f4610887d086af) (w 0xc1a427c071015d 0x1e4a428c07306e2 0xccc1f24793875a 0xb941f5485785be))))))) (q (q (q (q (q (q (w 0x1476262851c90bf 0x218623c83cb0a45 0x1802284c4b10a11 0x84c24e460184b2) (w 0x21b62a383ea90d7 0x14b425882130a15 0x12cc1cf850e90e7 0x1ca6277872890ef)) (q (w 0x141a43ec4b30fd5 0xfb2233c36108ce 0x4b405f42d785ae 0x1ab622986ac90ff) (w 0x107a291c4790a45 0x49c1f5488188d6 0x221608380b29107 0x130419a854109a5))) (q (q (w 0x1ebe23a87ae910f 0x1bc23fac2f50fe9 0x1bc617a832f0966 0x1e3e25980890f1d) (w 0x212a444c4a50a15 0x41c11f488b8792 0x1c2e29f870a911b 0x1422447c2150e05)) (q (w 0xca2284c4ef042a 0x474121432985f2 0x224e29d87029123 0x13bc23185290a0d) (w 0x12cc18645078962 0x12ec0e548958722 0x21c244cc08b112f 0x12d40e5489b8116)))) (q (q (q (w 0x2161e58084913b 0xc7a44fc1e30479 0x7ec11f48a18136 0x9c4151825a9147) (w 0x229e174831e914b 0xb1613882c504d5 0x22a614d834f0505 0x22ae036807f0ab1)) (q (w 0x213a3b7c36f0edd 0x183c0df48ad81fa 0x22be10185008c1f 0xc72062c3410189) (w 0x22ce17488b18136 0x184a45ac0350175 0x5e428248b7887a 0x98a45cc203037a))) (q (q (w 0x176427648bb8556 0x22fe1d586c6917b 0x1cbe1df82250e5d 0x8fa45fc09b117d) (w 0x7ac30d48c18202 0x1cbe04d872e9187 0x1012462c1070c35 0x9a437348c788b2)) (q (w 0x1bbe377831c8dcf 0x147a464c02f0169 0x1452465c475098a 0x1b5a466c4e10756) (w 0x117c27f48cf86de 0x1e8608487a091a3 0x136a3ccc25d0f31 0xd1437f48d38686))))) (q (q (q (q (w 0x1c6e0f5871a8dff 0x16ea3cbc3450f2d 0x235610582530b96 0x1ece25484c30f65) (w 0x1e8a26ac4c309a9 0x22243f547a380c6 0x1fae259833d0722 0xe0a15fc2bf07dd)) (q (w 0xce41f748898522 0x123c3a548d785be 0x1eba46cc3af0556 0x46c12147af887e) (w 0xcd619a84da91b7 0x136a380c4550e01 0x7ac40548dd866e 0x122c160847a9017))) (q (q (w 0x14a446542c18906 0x232e04586668907 0x17a16ac53105a9 0x10c43f3405f8976) (w 0xaee21882ba8fcf 0x136246fc4bf084d 0x12dc41d44d9897e 0x1c2e25a870a9077)) (q (w 0x722284c5290a11 0x10c443248e18936 0x1e2e1bc878a91c7 0x16e2079c10b01e5) (w 0x5c402245b98522 0x218e1bc8862808b 0x1ae200bc379002d 0xa0a35cc435086e)))) (q (q (q (w 0x1d32472c36306da 0xe64447474d87e2 0xfe625983f8911f 0x562473c4310e99) (w 0x1d02474c1490056 0xa8c24e47418a56 0x12a419d86de91d7 0x23be22a84d491db)) (q (w 0x23c616f833907c9 0x2d4059805510b5 0x23d604b831c91e7 0xce41c9812707dd) (w 0x1a1a47bc54705be 0x97c3a148f9886e 0x1b1c18d809711f7 0xa0c1b4830091fb))) (q (q (w 0xde43b4830091ff 0x15242ba80809203 0x24160b881429207 0x1abe1d983ad0d5d) (w 0x189a483c3f10d65 0x1182484c103021a 0x124c203840302f2 0xafe15f83e89217)) (q (w 0xfaa44ac32d1129 0x170a169c2d30796 0x45c3ae490d80f2 0x139c1da85148ebb) (w 0x26c1df86ee921f 0x26c1db831c9223 0x24562eb82629227 0x245e1da83bb0e09)))))) (q (q (q (q (q (w 0xf7a442c09b1109 0x23ba148c3e10522 0x16cc2fb48ef8a6e 0x1bea48dc8891233) (w 0x674382491d8896 0x12407b491f907e 0x101414b84609243 0x248e09b83f10e9a)) (q (w 0x23ba492c5490ab9 0xeec28d48ef8952 0x219c1a988bc924f 0xeac28d48bd8932) (w 0x1d0a2f0c4990bc2 0x143c32349298556 0x23aa287c36106de 0x4dc0e048eb8542))) (q (q (w 0x24b6083854a9257 0x1772497c0551205 0x11c2498c3a90746 0x7e43c84933830a) (w 0x24d626681d48f23 0x22c249bc341061d 0x10e421348b1877e 0x17742e982629273)) (q (w 0xd7c1dc87bc9277 0x414059493d8a2e 0x113e22788d2927f 0x2452469c12f07dd) (w 0x138427e49158ab2 0x15e2d180569283 0x75e0eb825d0ef9 0xac23bec4cd084d)))) (q (q (q (w 0x22524a1c1eb0f4e 0x1f5418a489585ea 0x1c2604987088fab 0x10124a2c09f0ab1) (w 0x1daa4a3c17702f6 0x46c120494986de 0x253609a815c9297 0x90a492c9250061)) (q (w 0xda427e494f82ee 0x1ff40ab495189c6 0x255603c830292a7 0xc024abc4e109fd) (w 0x1e4393495985d2 0x256e09b81bc8e4f 0x16aa09fc58b027d 0x10740ac495d86d2))) (q (q (w 0x4cc0cc815c92bf 0x258e03c81c292c3 0x259604b80690161 0x259e09c824f080d) (w 0x5260a482610fcd 0xf9a4b4c1d90fd9 0xd3c27e496b85c2 0x2742ac496d89c6)) (q (w 0x10040de496f812e 0x228e08d88a292e3 0x25ce111821f0b41 0x1f5a4bac2e91201) (w 0xad414147d78436 0x14fc1cc886a92ef 0x25e601b861e90d7 0x1082243c2e5090d))))) (q (q (q (q (w 0xdcc2f74421891a 0x1de608187788bdf 0x10324bdc4b90391 0x274058497d8962) (w 0x9c0ad497f8056 0x260e131801d1303 0x261612181fd12e5 0xc6c4c3c025125d)) (q (w 0x5724c4c2e90d8e 0x8f209cc0090272 0x1ffa4c5c24101a6 0x253c0a1498d8a56) (w 0x2b60ad8157015a 0x25bc2ac8261063d 0x17344b98926929f 0x8f24c7c2530e8e))) (q (q (w 0x26462cf81e103b6 0xc024c9c1e506b5 0x11ca414c24d1052 0x53c3ee87e7056a) (w 0x183430b885511c6 0x94c47f4995904e 0x97c43448ff8b9e 0x4cc3de486991fa)) (q (w 0x1db247ec7dd02ae 0xeec18d8997856a 0x153c43485dc9333 0x17dc1c0486985d2) (w 0x17ec1c0499b8b66 0xc7c18d896f06ae 0xba41818305052a 0x9d416f834a933b)))) (q (q (q (w 0xa041c0499f84ee 0xc7c01589809343 0xbca4c0c96f0ab2 0xd8c2ee42f386d2) (w 0xc6c14883df0556 0xa0a4d1c2e907c2 0x26c18f825f1226 0xba41f8894f1052)) (q (w 0x15bc3978686929f 0x269e00e8884934b 0x1b1c18f82b3122a 0x1dc174894f0136) (w 0xc024a7c92d00d2 0x239414189a9849a 0xacc48a49ab8ab2 0x167a4d6c06900ee))) (q (q (w 0x19424c9c4911326 0x167a4d7c65f0e1e 0x5fc0a541e183c2 0x1f924d8c15902ba) (w 0x1a6c17083eb0fb2 0xba418183610c5e 0x1c3c33a43eb81f6 0x1f6618c87d9014a)) (q (w 0xfaa3f2c2e110d9 0x2bc01783d90fb2 0xd5c434809712ca 0xe844a780a70606) (w 0x20a44b381491166 0x91a1ecc2e907e2 0x244c43443eb8a6a 0x259c41483d900d2))))))))) (q (q (q (q (q (q (q (q (w 0xf6617483f10292 0x26742f882b30b5d 0xc1414a83570702 0x2c23ecc2e90606) (w 0x21a64b785590056 0x174418f800504c5 0xa0c2d8896f10d2 0xc1414a8357077a)) (q (w 0xc1412782e90606 0x9c0ac486d85d2 0x274015831f12cb 0x164405589b092df) (w 0x25bc4d6854d063e 0x2ae034807705d2 0x12640ed85ad1049 0xc0420083fb0a06))) (q (q (w 0x13fa2d6c34f06b2 0x2540f081d90b4a 0x138441785a108e2 0x253c33240958266) (w 0x184404a838083c3 0x16c42ec89810be2 0xed41dd82830b5e 0x1a403b807305d2)) (q (w 0x10044a040958156 0x2ac17480950602 0x2944d7409590c6 0xc640e2820f0c23) (w 0x18c34b8095014e 0x2560d9886d00e6 0x141427e84e50411 0xc0414184010b7a)))) (q (q (q (w 0x16b404a836f0752 0x4cc0f0869710c6 0x18c03980690156 0xba445983d910da) (w 0x256330894f0366 0x223a055c5f10701 0x71635e86b70a76 0x18140f0c4e511a1)) (q (w 0xf661b485af0e0a 0x52a27ec4e509fd 0x24140a1815b02d2 0x165c4d845ad9362) (w 0x1a5e20e82b50506 0x2aa04bc0971041 0x9d2412c5af07b2 0x1d1a13ac2e10896))) (q (q (w 0xc7c05882b3005a 0xc141ab82950136 0x22cc04a82e90606 0x7860f881e085c3) (w 0xf8a436c3990d41 0x223e4728301051e 0x26042ac890512dd 0x76c24c494f8b1a)) (q (w 0x12e410a856e9303 0x194434d86a10d46 0x774078456f8d3a 0xf5c024821d047e) (w 0x13b424c41dd8326 0x2b44c881d90836 0x162c0ee82430482 0xbc2b68557122a))))) (q (q (q (q (w 0x41c44285e70056 0x1cc14183790ade 0x1dc034894f063e 0xefc1b082e90366) (w 0xc7c159834f075a 0x254170809b1166 0x5cc0ae499d85d2 0x1414272820902ee)) (q (w 0x24144c141779202 0x15242c4826112de 0x253c2eb85b50b76 0x1944436856e8b77) (w 0xa5c0bb456f8d36 0x18ba0bbc2e90602 0x5dc014802f04ea 0x1a6c14185bb0ade))) (q (q (w 0x253c18f825d0d3a 0x244c180824b0366 0x71432f417785d2 0x112c4cf41c58d86) (w 0x126402685e284eb 0x26440ec841b0ffa 0x7741218241015a 0x179c2b6802f1226)) (q (w 0x155c2c5894f020e 0xba418f802b122a 0x22140d9806900ee 0x26741d683bf02ee) (w 0x1a403b8073012a 0x26c18f82b305c2 0xfaa056c8b305d2 0x1af41078127045a)))) (q (q (q (w 0x56a0bbc6590d62 0x18420eec159120a 0x12e428883eb8462 0xefc053831902ee) (w 0x2b41d6807300c6 0x2b604a88b305c2 0x1d1a170c00b1041 0xc7c05882b30016)) (q (w 0xa5436383570adb 0x15be1748303060a 0x9d22ddc0950136 0x134412588850052) (w 0x1a04053831905f6 0x26c18f825d012a 0x9d6056867905d2 0xacc14189a70ab1))) (q (q (w 0x179e1a78679063e 0xde434282151349 0x9d418083610bce 0x25434084b90cfe) (w 0x1cc326806900ee 0xba404d86c70b76 0xa0a13ac0ad0cf2 0x2cc00e8559111e)) (q (w 0x19e413a811b0746 0xacc2dd806900ee 0x26c36382e9063e 0x14443264275815a) (w 0x12e42dd806300e6 0x2b413a80950d02 0x2b627d81c2812b 0x1afa13ac90d026e)))))) (q (q (q (q (q (w 0x14460ea84cd0992 0x16ee1eb89850481 0x7e40e145e78c42 0x146a317c1370c23) (w 0x5ec230486d883a 0xad4382488f8386 0x97c382494f8eda 0x1f6406b854a92df)) (q (w 0xba418181370386 0x26764968688930b 0x25c2b64985930a 0xd5c4c2809792fe) (w 0xba41818305052a 0xc0c13a899c8adb 0x254459856d05d2 0xa541ab80968adb))) (q (q (w 0x25e1748303060a 0xbc07d885f0c59 0x14fc04d80b1015e 0xd841d0868d0d26) (w 0x118242fc2e90606 0x6b44a388690c1a 0x4dc1fb87730386 0xc1414a885f121a)) (q (w 0x1dce04b82e90606 0x2c401787e50c59 0x193c34681270136 0x15b43b987ad04ea) (w 0xba41818361012e 0x25e45983a1012a 0x198a13ac5570b3d 0x25d4141456d80f2)))) (q (q (q (w 0x1dce1da83bb09c2 0x25604b80950ad9 0xae42c8841f1361 0x5740bf87050b32) (w 0x3a4058409782b2 0x25403b802d10b2 0xeb445940959166 0x4ec0e14095812a)) (q (w 0xd4c4bb456d83ee 0x1f964b985190a36 0x11044cf48598aae 0x6344a7485f8052) (w 0x1982434c76d06be 0x1e94332490d812a 0x25844b9494f86a6 0x44c06b8031047a))) (q (q (w 0x17642b283d70bce 0x249a06bc6210506 0x44e26681d30436 0xc6c12f869f056a) (w 0x27c2ac828305d2 0xba418d80250126 0x35c0554977849e 0x4cc0ab40ab8b5e)) (q (w 0x16543f283d70296 0x14ec37f40d78c42 0xad411289268fcb 0xa5448689770156) (w 0x1b1c174831b004a 0x26413140ab849e 0x17742ac85d300ba 0x1db427082b50506))))) (q (q (q (q (w 0x253c0558099804a 0x1b1c18d8303052a 0x2ae1748305049e 0x18cc323852b0e51) (w 0x1ca631c863f0c92 0x155c2ac89951321 0x253e1f8849900ba 0x5a40c3820d0479)) (q (w 0x67c0ab814b02da 0x15941fd89b10062 0x175c24c85b70b2e 0x2454131805d0ba2) (w 0xc6c0b4c025129e 0xdac1b48665052a 0x2434174828106a6 0xa0a106c24f0d8e))) (q (q (w 0x243431a45b7928a 0x238c0a787dc929f 0x16da426c84d08e6 0x93c0128303052a) (w 0x9c24bbc2e9060a 0x14424bfc44105be 0x25dc12f86c70126 0x2ac1818305041a)) (q (w 0x2ae174831b0d8e 0x92c37a897f0d7d 0x18e443d8646841b 0x1a4c38b87e492ef) (w 0x25dc07789858d1a 0x19224cec231121a 0x21c3a4499f8e1e 0x269e11889af134b)))) (q (q (q (w 0xa2a4d6c9a50cad 0xfa416c89b3878a 0xd1429a82d30d9a 0x269c34687170d2a) (w 0x1eb41b48099133e 0x24340558231133a 0xd8418d86c70126 0xc141278303052a)) (q (w 0x106424c409985d2 0xa041a9890f04c6 0xb4e27786ec8157 0x27c41042d98a56) (w 0x24ea366c0250a6b 0x21c399499d92be 0x14d24cfc6510e67 0x1b1c29ac025052a))) (q (q (w 0x1a7a4d3c2e90636 0x75410d84cd10da 0xba418d8093039e 0x52c055896e936b) (w 0x16642c8859d0b36 0x18840cc83d70baa 0x5740ac817f136a 0x269c001800b002a)) (q (w 0xba418d8025052a 0x1c940e240ab8d8e 0x1a5416c868e8b37 0xdac2cd42d98d26) (w 0x1edc10e80f68b37 0x15cc1c080490202 0x16bc14187050be2 0xb6616c868c8093))))))) (q (q (q (q (q (q (w 0x40410e80c901ed 0x16442f985990702 0x12415b825f1362 0x5fc01280930b36) (w 0x5740cc819f02b2 0x2c00a866505b2 0xa541b086c70a6a 0x12605582e90636)) (q (w 0xda438281f11049 0x3260f884fc8157 0x16442ff81e10b31 0x664055825f1362) (w 0x540ae815902fe 0x199429a82950016 0xc1402487ad004a 0x1b1c174831b0606))) (q (q (w 0x106c0ee40498132 0xd4c2e784990b1a 0x20843a3825300ba 0x9220f0c025052a) (w 0x92609685470562 0x1ad4108853d0e05 0x6444c282490d62 0x784124c01502ba)) (q (w 0x97c11886c706c2 0x243a0f0c2e90636 0x1741a984990832 0x78400582e10e8e) (w 0xc6c012829504be 0x16b20f0c6c705d2 0x17142e7858f0b1a 0xd84118824904a6)))) (q (q (q (w 0xb82124c025052a 0xa540f08249013e 0x1b1c174831b004a 0x1b0c250870a83c3) (w 0x92638781d50d6e 0x924158c70f0d29 0x1b1c0f083610126 0x544af826283c3)) (q (w 0xad42ee87470ba6 0xba418d80250eda 0x83c4bd42498d8e 0x8c44d78177010e) (w 0x24c12481778562 0x7841b486c7052a 0xad43b681768493 0xda4124800b0e8e))) (q (q (w 0x18d402481e10f5a 0xc1414a8093121a 0x1b1c174831b0606 0x156442c40498132) (w 0x11fc23e82708133 0x12d41b0850f0e26 0x191c1b88633042a 0x107447e417786de)) (q (w 0xad42ec893b07ae 0x18840bb84df0a2a 0x5de31d836304ba 0x8540bb81550c91) (w 0x18e41a586470c66 0x243418c82fb09a2 0xba418d802506c2 0xdc41b783d50d8e))))) (q (q (q (q (w 0x5de4cf86a082ab 0xad41f08237124d 0x18840c987050556 0x97c0a3870483c3) (w 0x88c2b3859c842b 0x85449d82b5124e 0x18844b081e102b6 0xba418d802502ee)) (q (w 0xdc41b783630d8e 0x7860cc81e0846f 0x15944a388910061 0x97c47e88e5042a) (w 0x35a124c36307e2 0x88c01885650ac6 0xad41f08927023a 0x784124893b0556))) (q (q (w 0xc6c01281770c42 0xdbc1b186c705d2 0x10a206bc23706e2 0x85434884cd0882) (w 0x97414a896102b6 0x18b211bc6210636 0xaac1f0811d01f2 0xa4124893b0d22)) (q (w 0x1a2431081e1046e 0x97414a824b01ae 0x1b1c174831b004a 0x213206bc24f06c6) (w 0x64c2ec893b0c2a 0x8de399865e81f3 0x3e4124c2ab106d 0x13b40ef889e8563)))) (q (q (q (w 0x5a612485d902d2 0xa5401281770562 0xd8c36382e90636 0x35c127837106de) (w 0xb8c07a86908563 0x3e431686c5006a 0x1a240b4825d033e 0x93c0aa80d70562)) (q (w 0x9414a824b121a 0xd8c36382e90636 0x1cfa06bc37106de 0x3d61b1829503c2) (w 0x142432440f98c76 0x1904323863301f2 0xc6c1b8836f0c72 0x3d418d40f985d2))) (q (q (w 0x5dc34440f585d2 0x3e41b8836f01ea 0x194428486a281eb 0x3e6344869d0d42) (w 0x20dc0ae819f05a1 0x1d1c2f2800b002a 0x5561b182950b5e 0x35c07a80f90492)) (q (w 0xdbc174831b121a 0xdbc4bb40d786e2 0x944a288e481eb 0x26943ef865a81f3) (w 0x1b1415a89270436 0xba418d809301f2 0x44c348416986e2 0x24c07c86c5056a)))))) (q (q (q (q (q (w 0x3d40b482e90636 0x74a07ac6c7121a 0x84c285849b045a 0x1974372865e81f3) (w 0x14b407c4113934a 0x1a4c34a864f09de 0x93c07a86350226 0x1b1c1b08093121a)) (q (w 0x3d606b837106de 0x24ea07cc6cd0635 0x86c28d82b5083a 0x2c00a8159039e) (w 0xc6c012809301f2 0xdbc1b0811281f3 0x13bc439411386e2 0x1a4c34a868f0c9e))) (q (q (w 0x3d407c86350226 0xba4363890d01ae 0xdbc1b1829506c2 0xc0c182804906e2) (w 0x5dc31d404985d2 0xdac1bd874281af 0x440ae40f580f6 0x97c34f40f98012)) (q (w 0x35c3f080f5099a 0x12402a809309ea 0x1b1c174831b004a 0x267206bc90d0a26) (w 0x262415a80090022 0xdf41bc83690eda 0x12448680d70d42 0x1b1c174831b004a)))) (q (q (q (w 0x26c4112886c81af 0x64c0cc859d0b26 0x2400880f902b2 0x36c30d4113804a) (w 0x1884089892f01aa 0x94024890d01ae 0x35e36382e90636 0x13d43948725046d)) (q (w 0x5a639286c281b7 0x97c20d89670155 0x36c0b483790a22 0x3e40ac81930332) (w 0x24c4c480090022 0x36e174831b0d8e 0xf5c0ad804f0061 0x3dc110821d0296))) (q (q (w 0x3d415582b704be 0x15342ab855f0b22 0x1ec06a80d901a2 0xc6c012805501b6) (w 0x1994068c6c705d2 0x356024890d01ae 0x24c39282370c91 0x1db206bc09302d2)) (q (w 0x3661bc83690d2e 0x36e0ac80250c8e 0x9406c89a50cb9 0x2400880db02b2) (w 0xc6c0d980491312 0x21c448686c705d2 0x6cc06a804900c6 0xba417f87d081b3))))) (q (q (q (q (w 0x5a61a280be81b7 0x1ad43238177825a 0x3641be80db039f 0x243436380d50126) (w 0x3560d9804900c6 0x227206cc1010bcd 0x36e0d9804900c6 0x7d4103818d0b39)) (q (w 0x7863d3876d06be 0x155c2a780d90d42 0x1b1c174831b004a 0xc04009892f01b6) (w 0x6cc024805501aa 0xba418d8025121a 0x6542ce40db8d8e 0x1240318870840f))) (q (q (w 0x191a11bc0db0366 0x24c0bb424983c2 0x5dc0f086b482ef 0xc6c012854f0492) (w 0x36c11b86c705d2 0xc6c0098025125e 0xba436380550602 0x6cc0248063121a)) (q (w 0x7dc0e140d581aa 0x8cc3bb40db8262 0x540e081c302ba 0x224c32041778016) (w 0x6fc09b81e183d6 0x5dc04c81ad0382 0x94182829501b6 0x18e436382e90636)))) (q (q (q (w 0x62c2ce423786c2 0x146c0dd81f702ae 0x155c1eb8225047a 0x92603f806d0a9e) (w 0x9412482370605 0x18e436382e90636 0x5dc04c42378c42 0x26618280db052a)) (q (w 0x243431f82370c75 0x155c06c417781aa 0x1540128113125e 0x243402486890c42) (w 0x1b1c174831b01aa 0x4c40b981c281b3 0x5ce274881e8227 0x8de08988310b39))) (q (q (w 0x146415a84e70505 0x251c17042b18a36 0x7040e1815d092a 0xac4114859d0262) (w 0xc1414a8173046e 0x942ac854f0606 0x8a636382e90636 0x266a11bc8930d39)) (q (w 0x146428d84e7056a 0x25cc2e682528697 0x10663c8834b8696 0x4dc09881eb046e) (w 0x8a40d681c1037e 0xa541b084f50636 0x8de1748303060a 0x7043c881370695)))))))) (q (q (q (q (q (q (q (w 0x1a6c06d8099035a 0x1b1c18d8025046e 0xc0c182829509ea 0x7ac449423785d2) (w 0x2640e1869b0d3a 0x8dc0018135049e 0x94181830506c2 0x8de36382e90636)) (q (w 0x194438c83990fc9 0x1884124434b80fa 0xc6c012834b08fb 0xd2e11b86c705d2) (w 0x8dc1a5847d0d35 0xc6c012817701b2 0x5a20bbc6c705d2 0x1b1c03186390126))) (q (q (w 0xb7c2258270846f 0x1c5c11b434b868a 0x243402486390d1a 0x8de0bb823101aa) (w 0x11f609b888f0b85 0x15642e7860d04a6 0x13d4363831b004a 0xba41818305052a)) (q (w 0x93c0f081c288ff 0x1b1c04f847f026a 0xba41818361060a 0x190c42f89b083c3) (w 0xbec268813711c6 0x190409b84090496 0x16441cc82131126 0x1164036807f0a9a)))) (q (q (q (w 0x78403e863310d6 0x9412e890d0632 0x78636382e90636 0xc1414a847d1041) (w 0x942ac860d0606 0x102636382e90636 0x11fe0f588930cd9 0x6b40e081bf026e)) (q (w 0xc0c1b084f50812 0x11fc0e144ed85d2 0xc142768135049e 0x11fe174830306c2) (w 0x238a05dc12d0175 0xa44d8815d10aa 0x2ee306824d0176 0xc04301880b0c0d))) (q (q (w 0xba409b80bb09db 0x19b205dc53f09ea 0x142612e824b0696 0x19b437684a103a9) (w 0x142418083610a7e 0x1fc2a685910176 0x9403188ab00da 0x1b1c04982e90636)) (q (w 0x8dc0bb81e108fe 0x7040d684088177 0xba41828137049e 0x2ee05d866a82ef) (w 0x364096806302d1 0x243402486390d1a 0x356363809301aa 0xa5418d84190d41))))) (q (q (q (q (w 0x3661748303060a 0x3641b481f310d1 0x4c411481ad037e 0xa5418d8135026e) (w 0x3661748303060a 0x1a841b4820310d1 0x70c0d681ab0132 0xc6c01280d90382)) (q (w 0xc0c18282950d8e 0x27c36340d985d2 0x1db41b5820a82d3 0x16d44d8841d042a) (w 0x44c2ce85530b26 0x5640ae81ab02fe 0x4d400581c10386 0xa54363831b004a))) (q (q (w 0x7861748303060a 0x8c40f081690451 0xda41ad40d981b2 0x240407682b50bba) (w 0x3b6270835f0eda 0x153c0b982490d42 0x5a6012807f00da 0x153c0b480ed039d)) (q (w 0x364031807f00da 0xba418d80250126 0x243405d80d50d8e 0x35643886388177) (w 0x167410a85931361 0x39c1f040d982b2 0x107441f851b01db 0xaac07641698d8a)))) (q (q (q (w 0x165c2d880ed8562 0x66c0b489b10b22 0x20c41b6817301b2 0x3e40ac830105d6) (w 0x262400480130022 0xba418d80250ef2 0x2ec48680490d8e 0x73e362874682d3)) (q (w 0x8de27481d90a31 0x9261b683631275 0x92415a898f11a9 0x6b40df81cf046e) (w 0x9409a81310452 0xc143a886c70636 0xdbc0bb836d06c6 0x8a20bbc2e90606))) (q (q (w 0x7040d6809903c2 0xc6c012830302ee 0x239204cc6c705d2 0xac2076c36d01da) (w 0xf7c1ed80e7051e 0x26445580ed0602 0x1b1c174831b004a 0x208204cc0bb02d2)) (q (w 0x2ee14a8135026e 0x24940ae40ed804a 0x155c2ce83d701e6 0x24820b4c0250a9e) (w 0x3642b8828106aa 0xf5c0cf82330472 0x2c0ac815d02fe 0x7040e181ab02d2)))))) (q (q (q (q (q (w 0x9414a80db01da 0x251c27d846081db 0x156430688210b86 0x941818305052a) (w 0x70c36382e90636 0x82a0bbc1c1092a 0x3642da836b06d2 0x574089817f0aa6)) (q (w 0x6ac0bb800b02b2 0x3b405d81c10386 0x941818305052a 0x2ee36382e90636) (w 0x94a0bbc4b10fc5 0xa541c085f70b96 0x171412f83f283c3 0x13e424c82530e8e))) (q (q (w 0x2ea0f0c29503c2 0x243402486c7013e 0x2494085823a8177 0xf5c2ce815b0442) (w 0x7a2114c5570a9e 0x177c20d8229043a 0xba41a983550932 0x4dc03f806d0aae)) (q (w 0x8ce0dd81b90262 0x1902114c7fd0451 0x196409186b10fca 0x19d211cc6b10c82) (w 0x1bfa124c23905a6 0x1bd443f42b18246 0xd6e32486a30d6e 0x17721b5c22d0cc9)))) (q (q (q (w 0x1c32204c37906d2 0x66c103441986d6 0x1ac41cc86588337 0xf5c0be8228840f) (w 0x5f62ab81ab036e 0x107636380930e49 0x66c0bf892502b1 0x26c223fc54f0b3a)) (q (w 0x8842ce44e9924a 0x24940ad4509843a 0x167407b80430312 0x40411d81ef019e) (w 0x25fa021c54f0a12 0x1a6c31d869f0de6 0x8f4110814a8a1f 0x6ac0db83d702ae))) (q (q (w 0x11cc21081e88a23 0xf5c07189150843 0x8fc13e814f0326 0x8cc2848381047a) (w 0x153c09881b90376 0x185c02a807f0aae 0x1f401288ab0bf6 0x11ce13e89a08467)) (q (w 0x42c24c81b70485 0x5740ab89250836 0x7b40d581e88a37 0x146c0cc83d70a12) (w 0x155c2a7835306aa 0x7b41eb895283d3 0xa6c0be81bd03ee 0x155c0f48381053a))))) (q (q (q (q (w 0xba41198473122a 0x1fc45585fb00fa 0xf5a0f4c055004a 0x142422f823d09fa) (w 0x4c428881bc8467 0xde4141825f0466 0x153c0f481fb05e6 0x1644455860d0aae)) (q (w 0x154012807f0a9a 0x7ec0fb846083d3 0x4dc30186070456 0x22ac30682ff03d2) (w 0x38c21041e9804a 0x8f411f816d029e 0x6e40dd85090452 0x38e02a854f0262))) (q (q (w 0x53e0fb81ed02d1 0x2454071817d037a 0x208413e82970532 0x22ac30b805500fe) (w 0xf5c28d40e3804a 0x6f424881ab0a22 0xc040718137029e 0x16442ab82e903d2)) (q (w 0x154012807f0a9a 0x61c0c480f681c7 0x60c0c080f6829f 0x55a0a7c14f02ae) (w 0xd6a0b4c7fd08fe 0x38c0318093083a 0x2ec363831b0132 0xf5a071c2e9121a)))) (q (q (q (w 0x153c02185090ab6 0x90a021c1010aae 0x404021819903fa 0xc6c01280551312) (w 0x2f2021c6c705d2 0x18e431683450256 0xc040cf80d10d1a 0x2434021801301f2)) (q (w 0x2ec04980630132 0x10e07186c705d2 0x6340c780ff01ed 0x1ff40ad87dd124a) (w 0x167414080cb122a 0x1c941ad40bd8a9e 0x243436380630126 0x10e02180bb0132))) (q (q (w 0x192205dc2970a09 0x138c2c040d1841a 0x38e1be82e905e6 0x7b411a83f30bc1) (w 0x6fc1f085c50b96 0x1b1415582b504a6 0x3b40aa8003035a 0xd8c36382e90636)) (q (w 0x2532076c2ff06da 0x177a07fc82105c2 0x82c0ef8499039e 0x173c2e681310b7a) (w 0x6b412981bf0382 0x5fc06c41558006 0x44c0e081590356 0x208417080ff026a))))))) (q (q (q (q (q (w 0x1d4417f80ed02aa 0x1b1c174831b004a 0x268a076c36d06c6 0x1fc07fc54f021e) (w 0xba418d802500aa 0xba407683050d8e 0x55c0a7814a8227 0x53e0d581b9019a)) (q (w 0x178c0f381e301ed 0x17820a7c14f0932 0x5740a581b902da 0x39c086892502b6) (w 0x153c2bf8007029e 0x177c02a854d0b22 0x155c36282b5056e 0x1e18d802500aa))) (q (q (w 0x6ac0dc819b09d1 0x39e2a685910a9e 0x5b407b810d0345 0x178c0f381e302d6) (w 0x153c2d480e70932 0x1c02a85570bbe 0x44c47286c5056e 0x3b4182807f1156)) (q (w 0xc6c012875106c6 0xf6a003c6c705d2 0x15403f8821051e 0x9400383030602) (w 0x10c36382e90636 0x23fa003c90d0132 0x1fc45582ab051e 0xdbc181830107b6)))) (q (q (q (w 0x1b1c18d8025000e 0x1a4a003c04305d2 0x35c34a868f0a0e 0xd8404c890d0d8e) (w 0x1c021837106de 0x40c14783dc81af 0x9400980551042 0xc0418d80131312)) (q (w 0x10c48682e90d8e 0x1e06b80070092 0xc0418d8013130d 0x11f206bc2e90d8e) (w 0x93c0d685590c1a 0x7041b6836f01cf 0x3b609b8303060a 0xba418d802501fd))) (q (q (w 0x106433a40f78d8e 0x1b407b80990126 0x1b1c01280ed00fe 0x1c17480430636) (w 0x94188885481db 0x214c0ac83f102fe 0x24008813912ce 0x24341b683711312)) (q (w 0x3b402480070086 0x3de174831b0d8e 0x2f401d894701bd 0x264c065849909d6) (w 0xa0c16883f1132a 0x40c1ee82ab1176 0x15642f685d70aae 0x9340218099004a))))) (q (q (q (q (w 0x3dc180824f1312 0x2434174831b000e 0x3b402486c700aa 0x93c07189288077) (w 0x1e2c18080d707b6 0xc6c012803b06de 0x243417486c700aa 0x3b402480070086)) (q (w 0x4d43088380800f 0xa0c2d985590bee 0xee1de809f0142 0x40411d81ab07ad) (w 0xe0410d81f90f22 0x16cc26485f70ffe 0x141c358852b0bb2 0xd2c35d404386c2))) (q (q (w 0xacc02186b50c8e 0xe8401d831f04ba 0x92c181829506ae 0xee1d682e9060a) (w 0xec36181770d79 0xee17483050496 0xeb429482d30471 0x5da021c07d06c2)) (q (w 0x10c180866d0496 0xd14423404385d2 0xe8429881230093 0x1ad204cc07d0cba) (w 0x2f63238099075a 0x2434003803b0086 0x17e4239403b8cea 0x21240fc860b0752)))) (q (q (q (w 0x36c0e1822b08c2 0xba418185c306ae 0xe641584043826e 0xc7c00e89648197) (w 0xa0c45580d78142 0x36e17483bd076e 0x14a42768137049a 0x10c05ec0bd05d2)) (q (w 0x32a06fc90d000e 0x35c4d540cb8a76 0x32c35b83a90746 0x37c32486c30cbe) (w 0x10c03e807f00da 0x2434174803b026e 0xefc003403b800e 0x8ac4d4403b8076))) (q (q (w 0x5dc33640438506 0x38e096804881bf 0x37c35086470d6a 0xc141d6824b0a66) (w 0x81a076c3a105d2 0x92c03e824902ee 0x191c04c86b481ef 0x14cc07b86c30133)) (w 0x3fe169866c81ef 0x3dc18083610132 0xeb4299867505d2 0x9981da))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,50779349004306307181355049),(6,8412530502476195242009),(11,68725181653069),(15,134153372082204),(29,3407751859117066763501078508380201),(33,1010190507854827958266768244772),(34,563007134804353069),(36,1153045214564450457),(37,53332622934041),(38,563000535318634528),(43,4095636594410358423596),(47,8117535783463230546077),(58,238708374114467845),(66,9445881522749001441487),(74,50779349004302458756079641),(75,1159772156797833466235783947336243416435589126),(76,2555890649416504011325163948122136),(85,170157800757758147670517743929882518585372),(86,4612176961917619044372),(93,563000536124137532),(94,347108619402912590311579811647258175406101),(97,972865490711134353),(98,959354691829006472),(100,68726725025851),(101,139103321694361),(104,628941549339804665363399483416),(106,9334921779597931872280),(107,3837314625581896466439),(108,1159761266432580034302558510024558872509874182),(109,2109605833684510811756171631034389),(111,16980148324),(113,1153045214564720793),(115,168797336005464524531815244322292694679558),(119,12953493628),(121,4362461201),(122,28110661603829374198628358),(124,468400752277233669),(127,1153061709319733348),(159,14905203422929881440260),(164,4464575992130506661895),(169,1148557009576755388),(180,17282053177007426723718187985863229444),(183,563003286044188704),(185,8523595835),(187,16980418756),(216,1842004136921817106),(226,76773467834405364932804636),(235,1107994922491560023),(238,722988418703555085364703068164),(240,1115167943809529880737083957033292312701272068),(250,68725651234845),(266,2089311044680134223620899460161575),(277,468429892825489444),(283,69825297096763),(290,869298093987987519),(314,2140056527769685770244),(321,224306412503116),(328,53332622811168),(343,3837386691975785865248),(349,544992186538844167),(351,9445746396616225054880),(352,9445877009802585751728),(354,72241878047170970334658756),(357,105011884277854),(362,1148541614803321039),(363,77379554490087314904318097),(364,66497561474192869528698932),(368,3689691126247949672454),(373,53332421550148),(377,68725584339004),(382,117110941851805),(391,990910679573102740),(395,1148557009912430812),(401,1008928926239146174),(403,9408852906269715513494),(404,9076798003793396162710),(405,123709488226454),(410,1153058409375604951),(419,139104932864153),(421,1031448023015129241),(424,19647221428669554555518988),(427,52232909922324),(431,69827377741886),(437,17114325056),(462,972894631258988692),(467,572025876515348512),(471,572024229395554336),(491,1819489987478298665),(492,2535548816574977482903601574953004),(501,7896075744047879143452),(508,139102516584605),(516,1783494178157273166),(517,1139544861714456789),(533,130857454854342),(534,130857387614406),(551,140754200338657),(563,9445872513900344877149),(564,77380550686333686760734924),(575,17281140446292341691412265411371122692),(577,140204712976574),(579,9445804952208077619345),(590,1153060608667254972),(606,17114800357),(613,127008492937429),(618,140754200461544),(619,139104932790487),(620,136905574113495),(621,140754200363224),(622,201766424133708),(638,68726724984891),(643,140204712960220),(646,53332152991769),(647,59849060059348248283316248),(654,1153061709118496990),(655,9445881522749001547966),(657,1153061707239252158),(658,1153058409375523029),(659,495453140528439366),(674,1121530462735106241),(676,213856219611140),(677,47830903496724),(678,216055242866692),(679,218254266122244),(680,9187523509723377647708),(681,213858904293420),(682,571992890025566240),(683,222652312633348),(684,224851335888900),(688,3252489),(692,3350797),(693,2515249074903823188992562502352900),(694,454899300049461268),(695,3689740674640413638676),(699,314465183056012789434441646124),(700,3252501),(702,3318037),(705,3350811),(706,3350817),(707,3252517),(708,3285285),(713,3252519),(715,3350823),(718,217707194990636),(719,1819486138784964626),(720,222105241501740),(721,224854020571180),(722,37782953708079925550268453),(725,50583642480708),(727,213861052039244),(728,216060075294796),(729,220458121805900),(731,27204041026120535813177348),(732,563017030409265229),(733,122106193546838133239447581),(734,3350845),(735,4021863141561068068946),(736,4612172464368527114300),(737,3984965149811403989012),(739,53332488609824),(740,3252549),(742,3318085),(745,3252551),(748,222657145061452),(749,218259904036963),(750,217709342736460),(751,222108194734179),(757,1148554809748152533),(759,563003284902903825),(762,117110136283164),(764,3318109),(766,134155788124269),(768,8449581680386408161340),(769,3984965149812410720297),(771,3837377668281373466665),(775,18135842856281024290144260),(777,15571148998),(780,15369412756),(781,69823350931488),(782,292763116058705949),(783,1013428676703101064),(784,69825297129531),(785,222657480679500),(791,3726535066004918345748),(829,6198795141428650868776),(830,9371909852130196578344),(837,689132662241525788),(854,140204444647640),(855,139652338819167),(860,1035953266741813289),(867,51682885672982),(868,563009333223923780),(869,69825297276990),(871,134703866224821),(872,9408812373322977894598),(873,1153061708313116883),(874,1153061709319676109),(875,50583374045204),(876,9408852906269715611798),(877,69827377725500),(878,9408979022452780179644),(879,140754200461528),(880,1153045214564942040),(881,17181909208),(883,15504023767),(884,15571149015),(885,14429962390),(887,572017632124526614),(888,139102651064525),(889,977386682524106816),(891,9445881522748867313852),(892,1153060607593390268),(893,15571132629),(894,1153027620096778400),(895,1153045214430232729),(896,136905573990569),(898,3320765255823988736044),(899,136905574064343),(900,16509296663),(902,17114316950),(903,17114341526),(904,810733703222796349),(906,1139544858291314836),(907,6641553030194527731764),(909,1153060607592603709),(910,47834460618772),(911,69825498669118),(912,1384584),(913,77380587521269540660576461),(914,2089110),(915,382843355748802585),(917,139654017630407),(918,9445804950007913750725),(919,69824827367449),(920,1761430),(922,12953395336),(923,136905708339413),(924,53332622934081),(925,3837386693622905561120),(926,69823350833184),(927,69825498456112),(928,9408979023553500029150),(929,3320765255821304053764),(930,2140029502323630850052),(931,3689754181594427990020),(932,106115020071060),(933,572010484829143110),(934,3837386693623106936873),(935,1139545962031309010),(937,1153058410315186357),(938,563017029805154357),(939,572025878327337013),(940,140754200363189),(941,1067421839351357493),(942,292766964148019217),(943,810733700538114069),(944,414377898519330836),(945,184665178586136593),(946,201764276387884),(947,88520819679252),(948,563017029805252677),(949,4612100396326712680473),(950,69827377872990),(951,563003285440069692),(952,139104597377253),(953,15053115190025522962517),(954,108307600261140),(955,69825297104947),(957,53332152623124),(958,15973810407),(959,414377900465430553),(960,81915763957782),(961,269901155104287026273338302525),(962,572010485164728352),(963,68725651243059),(964,563000534983155732),(965,68726255427661),(966,454914145603756037),(967,9335025395928627650713),(968,382841706011574301),(969,53332488675357),(970,53332488675393),(971,1013402835629580436),(972,109411541114962),(973,1121531562716496053),(974,69825498677313),(975,572025878663045185),(976,53332488675353),(977,990910679572062229),(978,69827176357953),(980,486445941139071012),(981,15503532168),(982,562997787881611284),(983,17114800359),(984,562997787881611289),(985,17181942009),(986,562996688168853533),(987,2878034374362090676251),(988,1013428126947508360),(989,9076811514592278274246),(990,38387490413869084560539692),(991,1044958823105200264),(992,2040033),(993,136904768757976),(994,9445746396616225038496),(995,9445872500154570481824),(996,1761433),(997,9445746394417134690464),(998,1144052858179518559),(999,563017030878896181),(1001,2089153),(1002,4949452701291341344343972727504932),(1003,105011884302423),(1004,2515256504055548257719871319736324),(1005,140203706351847),(1006,495453140528439334),(1011,544992186539229222),(1012,69827377684545),(1013,77380587521264590978752660),(1014,69827377872958),(1015,68725987065885),(1016,9445872506201682968733),(1017,9003002017000365129797),(1018,1098996520874180756),(1019,4612172464368527310884),(1020,3136320334185749331972),(1021,16711876801),(1023,9445881522749001416894),(1024,17181909205),(1025,126458804224199),(1026,572010485097168925),(1027,3431436709216217350150),(1028,1148557008100319422),(1030,9335178535360133865692),(1031,46731391868947),(1032,4501496501875354673202),(1033,122601385640006),(1034,25389360799403214108672004),(1035,127558718357613),(1036,1157564203729944616),(1037,1148536666665402575),(1038,9408979023552426025150),(1040,3689691126247949647876),(1041,563003285440167968),(1043,468430992873758767),(1044,3837377684775725842509),(1045,117110606307476),(1046,68725651284027),(1047,69827176046639),(1048,69825296998447),(1049,37480722140567033904218156),(1050,140754200461543),(1052,116004785676310),(1053,1031448024491663570),(1054,9445872506202488479932),(1055,405368501919383568),(1056,1153051262550024368),(1057,85767611424789),(1058,563003285842878496),(1060,4575283472122610548780),(1061,1153045214564901024),(1063,238708374383042582),(1064,436895897662758937),(1065,3984965149810598518789),(1067,1153045214564942039),(1069,3099395315889445421062),(1070,1148557009711120606),(1072,1153061707440578750),(1073,563007134804648013),(1074,486445941273698340),(1075,30528771529027799841030148),(1079,869298644079050780),(1082,486445941273698372),(1083,9335178530960543547549),(1084,139104597057717),(1085,16980123829),(1086,9335065929974743187604),(1088,1076417492459208774),(1089,77379554490089513994952861),(1090,47833118089224),(1091,1121530463204942039),(1092,105181121517887267174752284),(1093,1153061707440644256),(1094,35738289143833),(1098,1139534415213011140),(1099,14295670932),(1100,14295670937),(1101,1139527816666587289),(1104,47834259308569),(1105,4612122903329531928601),(1106,71637415128356456358346950),(1107,47834460635158),(1108,1837528577726980174),(1109,1842018980395655174),(1110,29139004497942),(1111,563017029805056045),(1112,69824827506713),(1113,51682885672985),(1114,720660063086346385),(1115,127008962560169),(1116,563000534513369133),(1118,11510708177673530382704159784512483238466725920772),(1119,572010484829167641),(1120,35738289143837),(1121,103912372183072),(1122,69823350931481),(1123,1067410293070250020),(1124,184665178586120209),(1125,99516071190612),(1126,572025879535558743),(1127,563003285574426644),(1128,110016861820443817507520556),(1129,77379554481080115716956305),(1131,1153045214430666912),(1132,4685909891720273322016),(1133,436884902009765913),(1134,140754200363223),(1135,136905171468519),(1136,135802303979668),(1137,544994935452770340),(1139,4464575992129231691817),(1140,3837386660635610390535),(1141,1153060606586691772),(1142,1153060609539711189),(1143,16980582569),(1144,1153045214564942037),(1145,25390246427772384673071110),(1146,423386199231766547),(1147,123709353894045),(1148,9371702663459204046949),(1149,255042852133805447216663412740),(1153,15717068780756244143063044),(1154,10773348927599706152964),(1155,1035951066376331360),(1156,85771571437601),(1157,110016824845891427021455428),(1158,6198651001501764984857),(1159,69826371084375),(1160,69826371051545),(1161,50033618206745),(1162,3763487110841554223108),(1163,38386900045993434027507756),(1164,191870819483724),(1165,307037240588872628475169177628),(1166,1876181),(1167,222853690697250030531020988462),(1169,901257829137551587253078556713),(1173,454892702778335252),(1174,47833118089236),(1175,15717068780757343856017412),(1176,1783478785128718412),(1177,1648378493358686257),(1178,1892502),(1179,990909029164458132),(1180,135255904018661),(1181,3763541157889266212870),(1182,314474553411819013518439956524),(1183,13745371881480),(1184,69827377856604),(1185,7121294492295785783325),(1187,468429893160902701),(1188,4612122914324849532953),(1189,436884902143983641),(1191,6198790622437203173461),(1192,68726725238869),(1194,414377900465627161),(1195,69827377856572),(1196,50583374045252),(1197,454896551270432809),(1198,68725584339012),(1201,382838957232390169),(1203,3837377684775725506565),(1204,572025879535263803),(1205,8302034753247350358161),(1206,68726725271643),(1208,4021845109568224796722),(1209,1819524072808636460),(1210,563017029469773901),(1212,1013428676703101081),(1213,125906699329684),(1214,139104060506341),(1216,549493036112388155),(1217,98531291680769657035685929),(1221,292768063861006357),(1222,9408979023552627589310),(1224,14905261974123822055442),(1227,572025878461669447),(1228,572025877991931983),(1229,37480242601799905253621788),(1234,106115020071065),(1238,8265010639266032386076),(1240,88859885123832280323784710),(1241,1148541615004565708)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1884242,get4 s1884242 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1884242 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3b629d853d0d35 0x182204cc3bf0131 0x8ac07340f78a9e 0x4dc18183050382) (w 0x39c05e867481cf 0xec04c813701ae 0x2f6174890d000e 0x2f41da83bb0085)) (q (w 0x4dc06b80e71156 0x2434174803b0132 0x8b440e403b800e 0x6b42ac40438992) (w 0x170c0e0824f1152 0xef409b8303060a 0xef4141409985d2 0x39e0d68559017b))) (q (q (w 0x78418f83bd0b6d 0xdbc3da80e7037e 0xc141ab830306f2 0x182c46840e785d2) (w 0x12440da82530b9a 0x177a086c0d70262 0x8c21282530b9a 0x1d1c24c831f0572)) (q (w 0x4340df84f903c2 0xde41b787b501ce 0xba418283570606 0x5fc06c809681cf) (w 0x57424a81ab0406 0x2c0e081c302b2 0xde40738001026a 0xba4181830506ae)))) (q (q (q (w 0x140c14b80da812f 0x6e40db849105fe 0x39e1bc80da81b3 0xba40dc80d90602) (w 0x11d449c40d9812e 0x8b4290410d898a 0x6ec28241138992 0x624074804e826b)) (q (w 0x98c0ab8031063e 0x16840b4847f1362 0x4d40de81f30406 0x16442a4855d0aae) (w 0xa3c14b82990a9a 0x173c2eb825304fa 0x364036807f1156 0x3a604b82ff05d2))) (q (q (w 0x141209ac07f0e8d 0x94c2e6860b08be 0x6ec09882ff00fe 0x6ec05d82e901ae) (w 0xba417f80e901ae 0x2434003803b012e 0x2ee45580bc80ff 0x2f61bc819307b1)) (q (w 0x3a611e80eb0485 0x3ae1de80bd817a 0x6540c0811f01e1 0x12642728705019a) (w 0x984010815b0bb6 0x28418f801d004e 0x102414185850b06 0xde41a7836f05d2))))) (q (q (q (q (w 0x6ec05d80eb077a 0xd3c1bc80e70262 0x1b406c807f0602 0x1ed4003890d012e) (w 0x262010c2e90076 0x4dc43180d701b6 0xec00382e90042 0x9e1de84088043)) (q (w 0x199401dc7d30ce9 0x374080806d877e 0xeb42d985f70702 0x3c2cf81e503b6) (w 0x16bc2e282530006 0xc1414a83570bb2 0x1c1de82e90606 0x27c030407f8042))) (q (q (w 0x1edc1a84097818e 0x5740a3819907ae 0x2c00789b102b2 0x40404b8559002a) (w 0x1764141899b0b2a 0x14ec35b400f852a 0xef400740978a52 0xc14003835700fe)) (q (w 0x162a007c2e90606 0x77403fc2530b9a 0xacc18f80190046 0x26600087470002) (w 0xa5404c800f00d9 0x8418283570606 0x1c1d682e9000e 0x2661b082d8801f)))) (q (q (q (w 0x241418f82611305 0x1ec07a80d70142 0x266c2c585d100d6 0x2ee17485d90b62) (w 0x714063c52901fd 0x3341bd80ba819b 0x2641de834f06c2 0x1a4c30c86ba8133)) (q (w 0x33600987468177 0x2ea06cc3b7077a 0xc04125806301be 0xba403180bb0132) (w 0x3c0108007077e 0x1a007c007075a 0x77204cc14d075a 0x8e18f80230032))) (q (q (w 0x2ee06780d301e1 0x19b433a810d0cdd 0x16241598022819f 0x2042ba857b0b5e) (w 0x122011c0050002 0x1b400340d38a62 0x4b432b406d829a 0xa5c06c40db8242)) (q (w 0xdf410083010a0a 0x1b40a6800705d2 0x37e050892e81bb 0x19b2073c97b0d61) (w 0x1a3a075c06312f6 0x3ac34686390696 0x7ac06f831f04ba 0x1c06c82970a0a)))))) (q (q (q (q (q (w 0x37404c80950042 0x53418080130496 0x66407440d985d2 0x106c2ef40bd817a) (w 0xf5c0a1849902ae 0x2f40f881ff09f2 0xacc20485d90b0e 0x240c4978059063e)) (q (w 0x1b404a802105d2 0xde40a68007069e 0x6641de80aa817b 0x2f407c80ab8326) (w 0x3641a783790046 0x254010800705d2 0x37404c806d029a 0xc141de87468047))) (q (q (w 0xc0c1bc800706ae 0x2f60a682e90046 0x5400580ab02b9 0xde418287ad119e) (w 0x1c03680230606 0x3c05e82e9029a 0x6418f400f829a 0x6044c1402382b6)) (q (w 0x52405080bb063e 0x1c142e9854f008e 0x9d424c40478bba 0x25b420083f701ae) (w 0x11c28240ab86b2 0x153c06b81330802 0x2ac1de81f50bba 0x1ac0a680070042)))) (q (q (q (w 0xc04007886300f6 0x822055c1f505d2 0x209c0ab40bb928e 0x36610a8705017b) (w 0x24ea05ec2150179 0x24bc18f82b301b2 0x1394200845d01ae 0x1c17985010a0a)) (q (w 0x218c0a680950042 0x3c1748301049e 0x126427280ba81b3 0x1402c893b07e2) (w 0x15e42de831f0102 0x3762ee828301be 0x35c24c80591205 0xd644b6840107ee))) (q (q (w 0x3a41de80dc81d3 0x1c010809501b2 0x93c43180ab029a 0xc0c00782e90602) (w 0x26b434d40ab85d2 0x24ea06ec63f0d1a 0x1402c849907e2 0x37c2bc831f0102)) (q (w 0xef427b834f0bba 0x26c4311859481bf 0x24008896707e2 0xba42e080df0002) (w 0x3c1be8379000e 0xbfc0a680950042 0xacc49d40df8156 0xba40028055063e))))) (q (q (q (q (w 0xfc41bc8007069e 0x2ac17f84fb0806 0x16ba075c00f029a 0x3ac0408575077a) (w 0xd3c06f84fb10a6 0x3c1be8379000e 0x2ac0a680950042 0x62c0c387ec81bf)) (q (w 0x3ae270882f02ae 0x444b383f11361 0x604080010012 0x12640d780bd0b41) (w 0xfc420284f708ba 0x184072804e8023 0xc40c78491059e 0x2ec0ad87dd09fe))) (q (q (w 0x140b68827028e 0x260427e404f87e2 0xfc027870509ca 0xfc400881330802) (w 0x15a42f2831f1276 0x16bc04f85610b7a 0xd3c2ee82830bb2 0x13dc408403f800a)) (q (w 0x1c1de803e809f 0x37c182824f06f2 0x2ac1b7837d05d2 0x3c0a680950042) (w 0x18d406d8048807f 0x374068850f0a62 0x28418f825d0496 0xba42ee854f0292)))) (q (q (q (w 0x25401080070742 0xef4007824f029a 0xde4003834f007e 0xdf417480df060a) (w 0xfe0a680ab06de 0xc7c27f84010021 0x12640d7805d0176 0x25a42d0406187e2)) (q (w 0x52c0ab80451266 0x126427f83fb01d6 0x24ec18f805d009e 0x1854270800500c2) (w 0x76c0d840458bb2 0xfec200849909fe 0x16f4022855901ae 0xeec27087730b2e))) (q (q (w 0x37c182824f007e 0x2ac1a7837d06f2 0x534010800705d2 0xc40ad403f801e) (w 0x1c142b083d701e6 0x24ec10a85dd0bb2 0x15418f82b30063 0x5140114045800a)) (q (w 0x16bc2a983d70566 0x20448185750afa 0x93c0ff80e9008a 0x1b5c180882d01b2) (w 0x84003809505d2 0x8e0a6800f10c6 0x4cc20080c90061 0x27c18f893b0022))))))) (q (q (q (q (q (q (w 0xef4002834f0bb2 0x218c003809505d2 0x93c01f8023029a 0x3241eb4031801e) (w 0x35c18f84011306 0x174c2a780a10292 0xc41de85dd0bb2 0x3c43182e9049e)) (q (w 0x1c01f8023069e 0x16942014031829a 0x176449d83f10022 0x15402c831f0566) (w 0x2002c34f000a 0x1401385790b26 0x841748031060a 0x8c0078863012a))) (q (q (w 0x60a68007007e 0x262c0ab81870b39 0x117406b847f0a9e 0x1414035807b0802) (w 0x8040fa87ad0602 0x254174800106fa 0x60a6803f001e 0x19ca002c0ef0cc9)) (q (w 0x18c0e540118002 0x8e25a82e90606 0x7bc02340278022 0x67c035823b03fa) (w 0x4ac091862d0c9e 0x86c16f83ed01f6 0xef41db83450ffe 0x18e434a84c90a56)))) (q (q (q (w 0x8400880270d1a 0x26400383a1012a 0xc04126824f0606 0x3c174814d00da) (w 0x3e0a68007077e 0x1c9405b80b907d1 0x9e25a852b0396 0x18d4008866b0cea)) (q (w 0xe8404c800f06c2 0x460a68095000e 0x1a5429583450dc1 0x18d4008868d0d26) (w 0x41d080950042 0x1c00783610132 0x53400383bf029a 0x1e052870e8003))) (q (q (w 0x3e10781270df9 0x1e3328319000d 0x151c007877f07d5 0x1a8c32482e90632) (w 0x253c1d680070d6e 0x1a244aa863a800f 0x1a544aa8648801f 0xba43e9800e8023)) (q (w 0x1e17480070022 0x1a1c007c0630f2d 0x1982010c3030002 0x4b401040318002) (w 0x1c17487d30d6e 0x115c3df4021875a 0xc04379824b006e 0x1e64060403f8d36))))) (q (q (q (q (w 0x1161a280370c3e 0x433c82e9007d 0x1e00383ad0042 0x112010c6190cd9) (w 0xf414f403f85d2 0x20b402685a0807b 0x90c0c0823e808f 0x7ec2824047808e)) (q (w 0x156400e831e809f 0x18624881bc80bb 0x1ae32387550c71 0x1a404d805d1109) (w 0x7dc2d0405d85d2 0x174141406d83da 0x1c03dc3bd00bb 0x1b5c17483010026))) (q (q (w 0x20412680208103 0xc0436b80630c6a 0x804326402185d2 0x34c07d8123008e) (w 0x4343867f0c46 0x11e00383ad0742 0x11c1d6803f0cd5 0xfe36b80630042)) (q (w 0x1964023c1230f2d 0x39c0e484b90d02 0xa5c28281eb0402 0x4010803f049a) (w 0xc0436b8063075a 0x861db82e9000e 0x124402781fb12e1 0x93403d806b0c72)))) (q (q (q (w 0x1c36b83010026 0x190a01fc2e90042 0xae420f840f087a 0x13c09a84590566) (w 0x1ac31c8641091a 0x1c180824b0dae 0xfc4a7802105d2 0xc7c04e882080d7)) (q (w 0x1ac034805d0566 0x1b5c17483010026 0xca02ec03f000e 0x22142ce855d01e6) (w 0x1a44130854f0a92 0x18e4034825d116e 0x18e434781ff1142 0x17414b804f0a0a))) (q (q (w 0x4c4168001007e 0x1c36b82e90602 0xfe1db894f0042 0x7ec20080610a01) (w 0x18633b805d809e 0x17417480450d19 0x10ec341405d80c2 0xacc15c841f081e)) (q (w 0x1404179848d026a 0x13c0fd8459052e 0x17412586770d02 0xba41808021007e) (w 0x1c1d686d700c6 0x48c38840618002 0x33414b85050f2e 0x17434683bd076e)))))) (q (q (q (q (q (w 0x18c17483010042 0x400383ad0dae 0x502030c03f00c2 0x124445c81bd00fe) (w 0x13c0fd82970a02 0x8401f805d00c2 0x1b5c03183010026 0xeb4003800105d2)) (q (w 0x861a28978800f 0x8c003c0070ce5 0xfe1f884068047 0x1d7c319807d0c71) (w 0xc0c03c8634809f 0x210202ec2e90cc6 0x114326406188ae 0xba433580458246))) (q (q (w 0x19aa035c07d00c6 0x198c181806b0092 0x17400082e90a52 0xe840038023075a) (w 0x1abc02386b6800f 0xc0c031807d0cbe 0x1c34380110d2a 0x417483190046)) (q (w 0x4607e80ae800f 0x59a011c24f0609 0x18c496404988ae 0x1ae1d6866a80bb) (w 0x132403dc0a503a9 0x21c023407f8632 0xdf4018807f0c96 0x19ca023c06b000e)))) (q (q (q (w 0x1ac023807f004e 0x198c1d0800706c2 0x93c00e8032804f 0x15bc18f80b1020a) (w 0x10242b0809b015e 0x1c12023c2e9060a 0x8fc0cb819d043a 0x19aa035c1fb0486)) (q (w 0x1eaa03fc00706de 0x26c4564081806e 0x6fc0f688bc812b 0x93c1f8854f035a) (w 0x14744834099860a 0x13bc06385291052 0xd3c1b082e91336 0x1fc35a83bd000e))) (q (q (w 0x1c1204ec3a1075a 0x8fc0d581710442 0x1f43c881c30486 0x1a6c055c10103f2) (w 0xef404e837b0086 0x9c003834f0742 0x1fe03f83ad0d6a 0x15bc02380230fb1)) (q (w 0x417480790136 0x1fc1ea8027000e 0x18ea011c635077a 0x42021c6470086) (w 0x98429340478136 0x147432086430132 0x14ac3a0846b0a0e 0x10c2ee84c909de))))) (q (q (q (q (w 0xdec1de80470c8e 0xba4011807d06fa 0x1c1a783610742 0x1992011c07f004e) (w 0xde403540438fa6 0xc14031804480d7 0xef4035899b052a 0x3ec091812b0c4e)) (q (w 0xf541a7800105d2 0x1ae085806a808b 0x3c315834512d5 0xd841a783bd00d6) (w 0x1d1a007c0010742 0x124400a84ff0802 0x3c18281bf0386 0xba41bc81fb077a))) (q (q (w 0x8c0218045069e 0x3e003802700fe 0xc1403187970cc1 0x3c1de899b052a) (w 0xf541a7800105d2 0x1fc0118043008a 0x1b82007c007004e 0x14ac09683d50de6)) (q (w 0xdf41b083a10d42 0x1fc0968007001e 0xef405540158046 0xdec013834f002a) (w 0xfa200ac007001e 0xe84339852b068a 0xdf4011807f06c2 0x19d400a8007001e)))) (q (q (q (w 0x3e4598634800f 0xb1c1e84007800e 0x1c8200ac7ff0a3e 0xc40038023806e) (w 0xb7c22b8488800f 0x7dc09d81bc804f 0x1e1df80068063 0x10e31d80d50c8d)) (q (w 0x1562022c8e103a5 0x11c2035c06900ee 0x20bc11e407d831a 0x26649a866e80ff) (w 0x3a04ec4e70f49 0x433080070046 0x1e29784d48003 0x1e12007c0010ce1))) (q (q (w 0x137c3d2402386de 0x2e611781d08157 0x2ee231844d0819 0x245a05ec4550f85) (w 0x95c20740c188ba 0x88c03f40c788ca 0x9ec15e826a80ff 0x1abc39c40c984ee)) (q (w 0x34e0f5824481a3 0x1b8a06ac26111f5 0x116430140d98692 0x14dc3d940db893a) (w 0x37e08c876281bb 0x42072c0790ef5 0x1c6c2e1401180e6 0x11dc21540738386)))))))) (q (q (q (q (q (q (q (w 0x3e06e800e81cf 0x1dc206ec0dd0ce1 0x10dc33680e98962 0x3c075c42f0cc2) (w 0x23e435e400f81ba 0x3c601b816481df 0x198a079c4370c81 0x6940b040f58422)) (q (w 0x3fe078863481f3 0x1982080c0630ee9 0x42e31a80f181e2 0x2192073c26701cd) (w 0xd8c424410d8866 0xd0c26184d28233 0x47e22985370952 0x1032091c1eb0c0d))) (q (q (w 0x45c05a41318872 0x2243334117805e 0x31e22580c68267 0x201a073c44101cd) (w 0x14ac0424135852a 0x4e6219874c810b 0x20ca05dc4b10175 0xbbc489414182ea)) (q (w 0x51621989228287 0xb820a3c53911d9 0xb14240414b803a 0x5564218634829f) (w 0x1ae434084310d05 0x19fc21a86b282af 0x3ce079863682b3 0x13343a5825d0851)))) (q (q (q (w 0x5761b0879482b7 0x19b20b2c4170635 0x190a0b3c66f0862 0x184a0b4c6410862) (w 0x421788a704ba 0x59c49a809301ba 0x1f6a06ec0dd0002 0x5b633a816b88ea)) (q (w 0x3e00780bb01b9 0x1ca06ec33f09a5 0x4f43074073826e 0x1bea0bec56d0386) (w 0x40c319417f8876 0x61e21b85c28307 0x86c23581d70855 0x56c24786cb0a2a))) (q (q (w 0x1ea0adc4cd0756 0x62e18c8189899a 0x90a0c7c00b080d 0x5c60fb81c302e2) (w 0x8fa0c9c4450e6d 0xbbc41f41958236 0x37c18e86ef056a 0x15aa06fc3ab0642)) (q (w 0xf84148801d0556 0x14340a187a10166 0xc64357809b0212 0x15242ba8082832f) (w 0x14ec1c886fe8107 0x7ac055850a8333 0x18c3f9419b8c36 0x68e25980730c0e))))) (q (q (q (q (w 0x118c35881370809 0x1e8c0e141af88b2 0x216a0d8c1370c0e 0x59a0dbc1c3035a) (w 0x21d20dcc0eb0176 0x5b20ddc4590496 0xdc39a41bd8882 0x71604d884e8383)) (q (w 0x73e17384930fa9 0x520eac1cd0cc5 0x1b741c584c9045a 0xf54259831901ea) (w 0x75e17b84a681eb 0x114c06e41db8516 0x776096819881bb 0xc540efc24b0c05))) (q (q (w 0x20320f0c4a508b2 0x256c2528495118e 0x4dc1c884b30346 0x20f40f0850a8347) (w 0x1cc03181a303d6 0x19b40d1c3910966 0x152a0f0c66101d6 0x3ec3c041e380c6)) (q (w 0xe4419c88d710fa 0x79e44c863483cb 0x12cc264808503b5 0x21f2042c6d509de) (w 0xe8447841e98672 0xe44173809b063a 0x7bc02e81e883df 0x22c2042c0850d46)))) (q (q (q (w 0x13240ed41ef85ce 0xf920edc4ef0daa 0xb5433a41f385ba 0x7ca0fac3910672) (w 0x6dc4ad41f38672 0xa5c22c86f703d6 0x4dc0a488e711c6 0x21ec34a4203801e)) (q (w 0x1e840c142078d46 0x3f4059418387be 0x82e1ba83e28413 0x83640285d90b75) (w 0x36a10ac3e111b2 0xa441ef885b06c2 0xdac24140db801e 0x8a43e9869e8453))) (q (q (w 0x48a101c4b30406 0x35c02a80db10b6 0x1cc03181cf063a 0x3c14883df06c2) (w 0x15609b84370966 0x1a2206dc2030ce9 0x198406d820701ea 0x81c07a866481b7)) (q (w 0x2fa06dc0db0366 0x24c05486350682 0x1cc03181cf063a 0x3ec09b84370966) (w 0xd4020805280e7 0x242416481a70306 0xd841cf839b07b6 0xeac02a80fb00e6)))))) (q (q (q (q (q (w 0x226c33140418cca 0x18e404d80de80a7 0xf84148805310f6 0x23431940738756) (w 0x42402980430c72 0x10403984f50206 0x19b406d86650cc2 0x43c02a40418cd6)) (q (w 0x10e0208661075a 0x12cc26481d70029 0x43c11f821b09de 0x12cc28581eb0632) (w 0x65a00ac15d09de 0x2264324892d00de 0x5434a83f90cbe 0x56020804309ea))) (q (q (w 0x20fc38281fd0eb9 0x27448d404391b2 0xa4446c820d00a7 0x3c27a83e107be) (w 0x43c33083ab0c42 0x563368041002a 0xf8414888050085 0x19aa020c3ab0c42)) (q (w 0x22c0e54015802a 0x12cc12c84128087 0x5600a805588c6 0x52037c1c70cc5) (w 0x1a1a039c3d51032 0x2a61ea80150a52 0x19dc33d88c30391 0x25cc0ce883e81b7)))) (q (q (q (w 0x36c0fc8243047e 0xa441f088d90bb2 0x3c05483ab100a 0x2a603981150966) (w 0x10411188311295 0xc6429486870cfa 0x540548637022a 0x14a020c07307aa)) (q (w 0xa441ef83e111b2 0x19f4343800f09ea 0xc641ea80150a52 0x1060208073021e) (w 0x1992029c9190705 0x1ce1ea80150a7a 0x4dc4ad81b70c0d 0xb601680748153))) (q (q (w 0x85206dc8d907c1 0x37e08a82910c42 0x5407ac5290ce9 0x10403980df07aa) (w 0x13d402987948083 0x1060208073001e 0x54020809d01e9 0xa42020c07307aa)) (q (w 0x1060398041021e 0x14a433a810f01b5 0x1cc02083d5002a 0x14e1a0878e8083) (w 0x5418c85290d5d 0x1212020c04107aa 0x1f428a407388d6 0xc74012893a80fb))))) (q (q (q (q (w 0x22418740258636 0xe8c1b383de813b 0x3d612c893681bf 0x12cc20541158112) (w 0x5760e080408247 0x100a029c0530cbd 0x284249817d10b6 0xaac190831b013e)) (q (w 0x8740a0866d123e 0xa441f0800f09ea 0x8fc30e818101be 0x27e0ae866503f2) (w 0x17c41f882af0b5d 0x128c02940a19112 0x238a029c1d30e1a 0x9040da88270282))) (q (q (w 0x6ac029821b047e 0xd4c18e84990126 0x13d41f880a105de 0xf8414883df001e) (w 0x4ec0ba87a880a7 0x1b42a982430062 0x17e42f88221043a 0x7ac0a986748063)) (q (w 0x13d44448031047e 0x19b41f084b3001e 0x199404f83df06c2 0x24c04c403182ba) (w 0x14c01882ef063a 0x27c0ae86650cda 0xc60ae8665021e 0xc433184b30085)))) (q (q (q (w 0x1c7c418891e8063 0x19940b982250e7e 0x57406d83e10522 0x43c33240318062) (w 0x9ea018c15d0062 0x9641a0803708a2 0xd841ed80438592 0xc402183e080a7)) (q (w 0x45432540438082 0xc4021810300a6 0x15aa018c3ad0082 0xa4419082ab06ce) (w 0x82a021c3e107be 0xcc0218931059a 0x1942a7854d0abe 0xc431a40338012))) (q (q (w 0x143412f891a8087 0xf7c14880950286 0x10c27a800f07c2 0x62c33740538cc6) (w 0x2052018c0530062 0x2400e803305e2 0x2cc057831d0642 0x1d409e818e8067)) (q (w 0xc61d6803080a7 0x10a032c4f50009 0x3c27a80330136 0x10401881b3029a) (w 0x10c08483ad0086 0x12cc20581670063 0x62a018c031085e 0xc602080310102))))))) (q (q (q (q (q (q (w 0x1c5c33c81a30d39 0xce076819903ba 0x18dc32081a30c71 0x1902019c0ed0066) (w 0x10629d86370346 0x23c41d0883903c9 0xcc021c09b0722 0x106020863880db)) (q (w 0x27203ac87b0c75 0x11bc28b40818682 0x181426f85530446 0x7dc32b814510ee) (w 0x2a40f581f903da 0x5240d7810d052e 0x13d41f881370272 0x1ac204cc031001e))) (q (q (w 0x19fc346809900aa 0xc400a80ed012e 0x3b4397863e80ab 0x22640188015012e) (w 0xc4359815900aa 0x18b40d18630802b 0x55c03640558a76 0x1b600a853b0062)) (q (w 0x118c12c844b029d 0x21ec021863a812f 0xb7c04b806d1132 0xc6400a853b0672) (w 0x19dc29d81e080db 0x128405b81d28133 0x7ac10d850b0fd6 0x1540cf82430482)))) (q (q (q (w 0x14ec1c884b30256 0x10c020405581f6 0x14ec46b809900aa 0x1cbc04240418722) (w 0x1b4118804103ce 0xce416f809702ae 0x5618c80150a76 0x199202ac0310cd5)) (q (w 0x1b602a863503ba 0x15401880ed0085 0x76c33a406d80da 0x25e29d84b303ea) (w 0x26647888030041 0x14ec1c884b30335 0x276036819901f6 0x26629d83910131))) (q (q (w 0x203412e81bb04e1 0xc6c19c845705be 0xefc3d286cb09be 0x19041c884b3044a) (w 0x1b400a8097013a 0x2640b4409780aa 0x5418c8055012e 0x15429d8042812f)) (q (w 0xbc447a4043812e 0x266092896a812f 0x19bc02180bb0029 0x10e04d8208802b) (w 0x62c05380310065 0x152018c055002a 0x52018c0310082 0x85c285403382d6))))) (q (q (q (q (w 0x8416183d309e2 0x12cc29d88f10196 0x111c010c0330722 0x62c018806d0462) (w 0xc602a80150632 0x7bc0f440339132 0x1d429d887b010a 0x10601880550066)) (q (w 0x15429d808503cd 0x18cc11288c080db 0x12cc055850b03d6 0xe4429d83f90066) (w 0x1b4397803100aa 0x10601880410462 0x1d443d80470ca1 0xc601883f90066))) (q (q (w 0x18c018892d0c69 0x1992018c0330082 0x12cc0e5403390f2 0x10404586348083) (w 0xc640ee80208083 0xc40c580eb085e 0x5b2010c01500aa 0x10bc25980330e5e)) (q (w 0x5401880210082 0x5421d81228043 0x151c44140158042 0xc624f83248043) (w 0xccc019c3870dc1 0x44a020c53f0786 0x3c3334047878a 0x19a4036c01500ab)))) (q (q (q (w 0x10408f867100eb 0x2160a386708083 0x27632281dd0d4d 0x21204fc00f0cd1) (w 0xc92042c667002a 0x23c43e40a184ca 0xa2a055c2f5065a 0x84c09388eb057e)) (q (w 0xcb444a80ab0722 0x2ae29f86690cce 0x2aa05bc0fb0169 0x216042804110f6) (w 0x6940af80290161 0x198c39880790126 0x21411884f5000a 0x21400786690c6a))) (q (q (w 0x27e04f8084800b 0x2861e383330141 0x1984055c8c90c51 0x214002887b009e) (w 0x16093812f01f6 0x24fa027c3330f95 0x13c1454085805e 0x10429f80050f8e)) (q (w 0x1631a809f0666 0x19a2020c7c90cd1 0x15600287c900aa 0xbec04e80150081) (w 0x141a380a700aa 0x1561e382d6800b 0xc2019c3c30065 0x1d9c19540318936)))))) (q (q (q (q (q (w 0x24057404f809e 0xf244c640098166 0x64433409d898e 0x27e3c680af016a) (w 0xc0c00c800b0ff1 0x2e05780b5060e 0x2cc00d801d0845 0x17c325401b8576)) (q (w 0xd841b783770cce 0x12443ad840e80bf 0x13fa05dc1fb037e 0x32e12c84b70bfa) (w 0xa2a06dc6e90cd1 0x14bc06c40df8712 0x3b426180b881db 0x129a05cc6350ce2))) (q (q (w 0x37a076c2f50966 0x1fb406740df872e 0x198c345882a8207 0x199c0f581fb0402) (w 0x3b627780ec821b 0x88c27f829b0181 0x138436d876d043e 0x5fc336816d0fda)) (q (w 0x36c0008667021a 0x10dc07840c18882 0x19bc0608103085e 0x40c112816c8207) (w 0x19bc33280c1085e 0x43e22080da8183 0x11ac060867300da 0x9a421640c18cde)))) (q (q (q (w 0x24cc22d84dc8227 0x5fc336823d09fe 0x199c08683bb076a 0x894081800106be) (w 0x1b433984e10cde 0x44c334877d085e 0x110421341038cde 0x3040818675098a)) (q (w 0x1982060c6650cde 0x19b409b810388ae 0x6fc0e184910196 0x32e031808b0cc6) (w 0x4dc089c8990cc5 0xfc420384570cc2 0x3d4187866d0496 0xd04217850106c2))) (q (q (w 0x19b44ad810281eb 0x124444c86630c02 0x4341a080cb01ea 0x30421780010cce) (w 0x32e332806d0ce6 0x124444c895b0cc5 0xdc1b086610a02 0xd0418c80c9061e)) (q (w 0x1bec33682fb021a 0x19cc0608665082a 0x4dc078403780da 0x92c20381130193) (w 0x19b40b383f1006e 0x32c06084150df6 0x421a80f0806f 0x30401b866701e3))))) (q (q (q (q (w 0x3240e140378196 0x232c37d86630cda 0x18c0788667021a 0x19cc06080cb006e) (w 0x199a01bc66500da 0xdc31a40c18002 0x131c07640378172 0x32621786fa8173)) (q (w 0x19a4065c7c90c69 0xf3c1454037806e 0x31c0b340ed879a 0x3240b340f1882a) (w 0x81432540c9882a 0x10bc21a810a81eb 0xe3c3e241038002 0x3662a180d88217))) (q (q (w 0x742086c635006e 0x19cc3e986750fae 0xdc3e4866900da 0x4cc07a41158c6a) (w 0x92c14b83130152 0x4dc09c84050292 0x32403686730cc2 0xd040e083f10cce)) (q (w 0x199c08a84a30936 0x19c43e486690206 0x2a601b8635021a 0x2a407ac91d0cd9) (w 0x1f2433481030cce 0x2a608686710c6a 0x226433381030081 0x40e31a80a90cc6)))) (q (q (q (w 0x198c10884b500dd 0xec4a18666822b 0x12bc44c801f00de 0x18d401b81030ce2) (w 0x73200fc0a90cc6 0x198a054c6630bea 0x18c03c81550e2a 0x12d43314103814e)) (q (w 0x40e03c8103023f 0x10ec0bf80c101b5 0x72c04682188183 0x2a2037c66300de) (w 0x2360f581fb0402 0x8fc049821b0e19 0xda054c107015e 0x2232091c635134a))) (q (q (w 0xe14145412b8436 0x1dc2ab4133871e 0x12ec186413b80d2 0x151c17288d28283) (w 0x516045882a8287 0xaba0a3c78712b5 0x64a0a4c3f10866 0xcc4380414d897e)) (q (w 0x54e26780a0829f 0x55e0bd81750485 0xf8c1ef82ad05a1 0x5761e1832882b3) (w 0x70c05d83ff0d79 0x438e842f0496 0x2ee0fd80790d82 0xf8a0afc33709ad))))))))) (q (q (q (q (q (q (q (q (w 0x37200bc36f002e 0x4941f740dd8a6e 0x5a623d8480824b 0x21720b5c6d30da1) (w 0x5ce23c83cf098e 0x121a03ec07d0a31 0x12a0bfc1a70a8e 0x86c375404b8766)) (q (w 0x209c00d87448307 0x6343b2418b87e2 0x243c1af807d046e 0x1a8203ec4e1076a) (w 0xbe43a7418f8e5e 0x60414987048327 0x20b4121823f0a0a 0x4bc02a404d809a))) (q (q (w 0xf9440d813280ab 0xf2416f853105ea 0x12ec3314197865e 0x654451808d0333) (w 0x19cc0cb866b0337 0x4ac33241978172 0x7ec0cc419d806e 0x19cc0ce808d811a)) (q (w 0x86c0cb866900da 0x5aa0cbc0370cca 0xf9406f847904ca 0x14c416f83c90666) (w 0x734080841082d7 0xba421781670972 0x59c0c541018002 0x1dc0e684b90cda)))) (q (q (q (w 0xab4005806300d2 0xdbc0b78823002e 0x5ac335894b0236 0x198c32581010cd2) (w 0x7c40fd820103fe 0x144c0de866f03d6 0xdc332821b0256 0x25f2034c1970cce)) (q (w 0xc0a080c4630896 0x64c173828b08ce 0x4ae0078669094e 0x46c029880f0315) (w 0x192c0b5866b1296 0x15b405481f903da 0xfc409584b50cc6 0x5cc0dc81010cda))) (q (q (w 0x40c2948669098e 0x1a4339800f09de 0x6f433781970cce 0xdc332821b0a26) (w 0xd7c0c6876c80d3 0x28e05186688153 0x11a095c38f03e5 0x12a406e404789e6)) (q (w 0x6e218801a81bb 0xa54058814b114d 0x2c638e82e90606 0x1b1c00182b30e8d) (w 0x229a058c8a70162 0xc6c3e687ed0e12 0x144c174800f0632 0x109c235861304ba))))) (q (q (q (q (w 0x52e2668001085e 0xc0a071c54701c5 0x1c72066c301019a 0xe00180590e8e) (w 0x16aa02cc3bf0049 0xda417989510f06 0x6f20c5c2e904fe 0xd7437f414b8296)) (q (w 0x82071c12d01c6 0x11c01b418d8712 0x266402c41938a62 0x1afc0cbc4e112ea) (w 0x64c339801f033b 0xd340a582e9001e 0x52c174819c8327 0x11644ab419d869a))) (q (q (w 0x5960b2876c833f 0x6741748001077e 0xc141bc80b0833b 0x1a5430c80630606) (w 0xe8401086a30176 0x197c1c4809b0d8e 0xb7c17484d10f62 0x6740c9834d07ea)) (q (w 0x2c600786728043 0x1a429040218042 0x132402384f3078a 0x1d72010c0210a62) (w 0x52c33740bb83fe 0xa2c03485228297 0xa2a0c9c0f10fa6 0x31e0c980c70796)))) (q (q (q (w 0x19d20c9c22d00d1 0x40a58021018e 0x8429886748043 0xefc0b280248043) (w 0x13840c589751332 0xfd417480010042 0x59c00040218162 0xff42d540c78042)) (q (w 0x41b489510316 0x421780fe8297 0x3342df894081ff 0x5960a58196819b) (w 0x62e063841505d2 0x65e35d84370d09 0xa9c12e881307c9 0x14c42348481114a))) (q (q (w 0x65c0c580ef08ea 0xbec07f80f3068a 0x421782e9001e 0x3be063802105be) (w 0x2442079c72d08d1 0x151c0d2802708d6 0x5940cb402781de 0xba40078001004e)) (q (w 0x9e06384150042 0x255c3e781f10b3d 0x258c4c840ff89c2 0x13ec22f817502f2) (w 0x181424c800301fe 0x10242d785d90bb6 0x13844ba80cd0d3a 0x4174814b1332)))))) (q (q (q (q (q (w 0x26643c580588007 0x31c20a82e90296 0x9c077800f031e 0x16400186ba80b3) (w 0x1054010800f004e 0x31c0de80ef018e 0x1a1c09c86bc8007 0x150c3a9400f8d7e)) (q (w 0x138c1a785008043 0x1661598996804f 0xd601a808b0189 0x20ea045c3430179) (w 0x21d205ec2f7070a 0x12b435640c58862 0x11744a38956818f 0x3be29888f0819b))) (q (q (w 0x2562061c1290185 0x55c4ab40ff86de 0x13602683e28253 0x26c04b800901a9) (w 0x25e1d681090a1a 0x21ba06ac2950ed1 0x1aa20a5c65306de 0x52e0a5837706e2)) (q (w 0x1120abc53b0e45 0x26640124045841e 0xcdc03d40258756 0x1e3443341658986) (w 0x130c03d418b86de 0x3640b287fa80f7 0x63e3e0866a82cb 0x52e107814b0f09)))) (q (q (q (w 0xd8427d81df061d 0x27e2e3809e832f 0xaac00e80971229 0x211428683e10522) (w 0x42400480b3075a 0x5c1d8800a8013 0x42403c836f02de 0x2cc0828626802f)) (q (w 0xfba00ec09b0086 0x1d8204bc3ed06ba 0xc334410580f2 0x2184145416f8cce) (w 0x11e2a3822d008e 0x744a0845902fd 0xa433980430cbe 0xce416f800504e6))) (q (q (w 0x151c46b836111ee 0x19344738658803b 0x22bc0ec820500ae 0xd7c3b686db0152) (w 0x198a007c00f09c2 0x1104339800f0396 0x3cc185830908ae 0xb0c00e824b04b2)) (q (w 0xfb41b083a1058e 0xb7c2a3800511ae 0x3e15488f70672 0x189c04d80850c99) (w 0x18c44b866300e2 0x7607d84570a96 0x1934313809b0ec5 0x714331404381f6))))) (q (q (q (q (w 0x3ec02181e3112e 0x7407c88f7025e 0x11c007812f11ee 0x18d2007c16f0516) (w 0x7ac1234043825a 0x13841af821b0a02 0xfb41b083a10ce6 0x1433a804311ae)) (q (w 0x3c19c82df0a8e 0x622007c16f008e 0x11a423d854701c6 0x11c16f8547000a) (w 0xf2021c0bd0512 0xdfc06a845b0b72 0x89c066876d0f7a 0x190c270835f07e2))) (q (q (w 0x192431986410c4a 0x10bc220801d0c8e 0x23c40a183a10086 0x38c1c280bd012e) (w 0x14023800f069a 0x23dc19c82df0a8e 0xe2007c66902de 0x1eec13c828b00aa)) (q (w 0x554057401d8666 0x63401ec0fb0126 0xa2c1e1809702ba 0x199c31a801d04ca) (w 0xb7c2a380f90f92 0xa2a00ec4cf0666 0x10e0978055012e 0x24c023c15d0515)))) (q (q (q (w 0x18a43dc808504ca 0x198431a80430072 0x96c19984cf0f92 0x4cc1e188568073) (w 0x10e17a80a10516 0x7422584570071 0x151c00784cf0086 0x554055400f85be)) (q (w 0x18d407d8127025e 0x3f4236800a803b 0x19d432581550eda 0xe841e48361072e) (w 0xa3400e884b07de 0x18d416f85470666 0x115c07c400b8cc2 0xc3c0a0808e803b))) (q (q (w 0xbd447b838f04aa 0x19bc00e800b0cce 0x143e48673021e 0x292002c3190666) (w 0x151c19c810b025a 0x1c3c1e9400b82de 0x14005816f0256 0x151c0078285050e)) (q (w 0x2bc02d831c800b 0x2604d81090012 0xddc32582fd0ccd 0x19cc331804b06de) (w 0x242404380be8017 0x2264329400f81f6 0xddc34580bf0242 0x30c00783df06de))))))) (q (q (q (q (q (q (w 0x198c31a87c90d5e 0x1d24329400f8a26 0x198c1b783770d16 0x242416580448073) (w 0x144c35784e1116a 0x34c36d404581f6 0x21c48481a706be 0xe41ef80fb008a)) (q (w 0x144c357800f0682 0x3e33186350f92 0x199c325836f0f25 0xddc32940398146) (w 0x5141ef804586de 0x52a02ac5130d5e 0x15433480579132 0x1563e480fb0242))) (q (q (w 0x16e10787ef0ca9 0x242401a80450a01 0x7ac107805b00ae 0xd628986af09c2) (w 0xd409181450071 0x18d43e4800f00aa 0x19ac331800b0ce6 0x2e08a803b000a)) (q (w 0xa440a4856b1255 0x14c38f87770096 0x18d41f8810911d2 0x19a408787c90cde) (w 0x1b407581370766 0x74330866d0cea 0x86c27a81010cd6 0x4d2007c00b000a)))) (q (q (q (w 0x4e402580af00ce 0x18d4049810911d2 0x43c3e486eb0cde 0x1b407581370cd2) (w 0x74330866d0cea 0x1400781010cd6 0x18c0cb400f8016 0xd609b87f70b86)) (q (w 0x151201cc1ff0b45 0x51a022c33b095a 0x198a025c1b106c2 0x2334352400d801a) (w 0x233c34c40558d56 0x15402bc94900f2 0x1924466863c80ab 0x1d64331816500aa))) (q (q (w 0x63c46f846b0f5e 0x10fc25484ad0ce6 0x15621f84db0692 0x20d402a843f11b9) (w 0x1542a1866480ab 0x199c1b780d080b7 0x63c26c814d0ce6 0x16c02a852f0a6e)) (q (w 0x1542a1803680b7 0x19cc02b866680db 0x15c18c810e80af 0x12bc256866300da) (w 0x150c29b818f00b6 0xe64092405580aa 0xbd4198830c80af 0x4a44b9405b895a))))) (q (q (q (q (w 0x261d6800880db 0x9bc13680730a4d 0x7ec3c4407384ba 0x25e19f80c6810f) (w 0x5c204dc36507bd 0x23a050c11100e2 0x6cc048408f8366 0x28e36786628123)) (q (w 0x198a052c4af0cc5 0x1d6433140a98972 0x2f63cd86628157 0x198a032c0650cc5) (w 0x504331405f80be 0x860108662817f 0x3ba01cc1f10071 0x1433840c38792))) (q (q (w 0x19ca022c045018f 0x231401b40cd8de2 0x19d412a80bf03f6 0x11433280c3019a) (w 0x186a05fc33305ea 0x10a066c107011a 0xdc06686730a76 0x133c33280c30cea)) (q (w 0x24f2021c0bf008a 0x694030404589c2 0xbd40a940618a8e 0x1b4a021c0430266) (w 0xc9c36c825d1102 0x2fe29883330792 0x8fa061c3af0e09 0x14c4430406d80da)))) (q (q (q (w 0x5d41d380c2819b 0x1fc121837306ca 0x7ec36d87cf0236 0xe9404d407f89c2) (w 0x34626180dc8187 0x2b603c80ad0209 0x34e1dc83c10505 0x34a06ac541089d)) (q (w 0x1e2c11f85190072 0x138439e87ed030a 0x752069c225020e 0x4ec09f40dd80c6) (w 0xe5437c407780ee 0x3ae199809881c7 0x1b401c882f0aa9 0x17bc06185d90506))) (q (q (w 0x198201cc4e1023a 0x7c337406d834a 0x416005867081fb 0x207fc0ff0161) (w 0x42e3368667086e 0x19ba088c1bd01f9 0x7a08ac01f02da 0x364082411d814e)) (q (w 0x48622a8660820b 0x8fc05081810c1d 0x2d405782430032 0xda00cc07103f2) (w 0x18d2050c1070462 0x1a41174107820e 0x496267812383a2 0x186c33a41278462)))))) (q (q (q (q (q (w 0x129a094c1eb0142 0x64c404809d0646 0x47c094817309de 0x38a04ec075099e) (w 0x2dc3e340e38a76 0x14ec37886670206 0xf0c1e3828a816f 0x1f9c02c8674823f)) (q (w 0x1ac0a8816b0506 0x29c05780b302aa 0xfc400d843510c6 0x3f402186670cde) (w 0x8ba02cc319021e 0x16404986eb017e 0x10d41f8803f0142 0x1994337866112ba))) (q (q (w 0x10c3338319021e 0xcac02340598496 0x99406f40478666 0x18a401480eb04f2) (w 0x4404280b30c96 0x47c0238093020e 0x16433682570896 0x199c05382df0666)) (q (w 0x199433084cf0086 0x4618c810f01fa 0x242c4b3802b01ed 0xfc414680b705da) (w 0x40c336825b060a 0x10d400886730202 0x19bc199824b0cc2 0x43c07e80430cce)))) (q (q (q (w 0xf240b440118632 0xae142853b02ae 0xf2402cc0d30ce9 0x215c298805880d7) (w 0x1994015867300d6 0xb7c199845700c2 0x96c15182a10cda 0x43c07e80430cce)) (q (w 0x239c005402b8632 0x92c01586610022 0x19b418c810f0cde 0xf941e4847a8023) (w 0x15040af845301e6 0xa1415080110ce2 0x10c18c810f04b6 0x11a008c2df0666))) (q (q (w 0x14c4445816b007a 0x43c07e80a7098e 0x1cac018402b8632 0x250422c840d0902) (w 0x1032018c3e506c2 0x1dac22c803d8146 0x2ec02240479282 0x2641d38629044a)) (q (w 0xde41f3864b01f6 0x1994023836106fa 0xac33a80310a8e 0x95c2258673023e) (w 0x19bc33380110202 0x10c19982df01fa 0x19c2008c319021e 0x594063402b91de))))) (q (q (q (q (w 0x443f486688063 0x19c2022c0310cca 0x4cc35680cd00d2 0xc619c80310612) (w 0xc407782d51365 0x19c2018c33904aa 0x14ec00a84b30dbe 0xc433a80450ce6)) (q (w 0xc600886690672 0x199c00180d50ce1 0x11600886690062 0xfbc0d4805104f1) (w 0x594045848b04d6 0x114c14282a10546 0x11412d82df0686 0xc33880550a82))) (q (q (w 0x4433480310cce 0xc64a480aa8023 0x120423d83170ce6 0x3f422980110cd6) (w 0x1160b2866500aa 0x14bc339879f0ce9 0x59433280450a6e 0xb6c33380110cd6)) (q (w 0x96c15182a1050a 0x11e09c800c808b 0x6c42480770315 0x3e4332811b055e) (w 0x146330817907e2 0xdbc07d82af1091 0x1e40f5830701c2 0x115c02887270122)))) (q (q (q (w 0x192c0bc80470cc2 0x2144175803f10ea 0x19bc0b380a707e2 0x19b4125810f01fa) (w 0x96c15282a1051a 0x4433580450ce2 0x92c07f40458cce 0x11433380110cd6)) (q (w 0x7ac3f8864a808b 0x199408d82430032 0x443358191034a 0x6422b82c08033) (w 0x4f40628459008a 0x19b4125866f007e 0xe9431085528033 0x14623088490c0a))) (q (q (w 0x144149829b07c5 0x14608d873b055e 0xfc400c853d0cca 0x19bc062803f02f2) (w 0x19d433686730496 0x19200cc0110cd6 0x5e4330801900a2 0xfc4062803f008e)) (q (w 0x19d4336824b0cde 0x19ac33480450172 0x6608786730022 0x6421780db0371) (w 0x36c0b340198ce6 0x9c04d4051885e 0x6842d385b1004f 0x46c39d808d0486)))))))) (q (q (q (q (q (q (w 0x131c076832480b3 0x64401c80730cea 0x234157824300b2 0xcbc00e86650236) (w 0x198422c845b04aa 0xfc023887502f2 0x144087866f07e2 0x44335824b0032)) (q (w 0x11433482f50cda 0xe6256814e8033 0x92c01c80470cc1 0x19bc33680110cd6) (w 0x64338804500aa 0x110c07c40198cd2 0x32a01cc0fd006e 0x1f200cc6690032))) (q (q (w 0x124c08880251332 0x180c203817b08b6 0x4dc00a86730c0e 0x3643308671086e) (w 0x7c01b80390226 0x44335824b0c6a 0x9600c80450cda 0xeac1d780c30aed)) (q (w 0x24339403f89c2 0x19ac0228019002a 0x2f202cc0250022 0xcfc33784c30272) (w 0x164338805508a6 0x166022866d0496 0x29c00c831900f5 0x743304061804a)))) (q (q (q (w 0x1c32032c059003b 0xa402440698126 0xfc33a80690166 0x6440ba818108b6) (w 0x66c46d85c10436 0x194332811b011a 0x19b412580150ce6 0x443358025008a)) (q (w 0x5602c86610032 0x5600a80610ce1 0x5b40b380970ce1 0x59a012c42f0cea) (w 0x94030867102b6 0x11400c8015085e 0x247400ac0110cd6 0xdbc27085508033))) (q (q (w 0x19cc008866b0cce 0x43a012c01501d2 0xfe21a866f01fe 0x103418380790151) (w 0x198401c894108b2 0xdbc0128671007e 0x19ac12580190cce 0x10bc07486730022)) (q (w 0x1e401e4039802a 0xdbc364830708b2 0x92c06480f10cce 0x3a433980110cd6) (w 0x45400a83f5019e 0x19d201ec42f0072 0xf43388039097a 0xc43324039802a))))) (q (q (q (q (w 0x9433a852f02ca 0x3a433980190cce 0x19ac02a844901fa 0x37200cc0150022) (w 0xdbc3b7830703d6 0x1e409880fc804b 0x1b24012830708b2 0x404339402586de)) (q (w 0x30407e4031802a 0x94054830700f2 0x92c333803106de 0x19c401c80110cd6) (w 0x5448e80150032 0x57c09286708023 0x1d40688670802b 0x18bc04e4015802a))) (q (q (w 0xcc145864b01c6 0x14ec199804f00ae 0x19c400881770cda 0x45c31482e302be) (w 0x46200cc665006e 0x5240c38171052e 0x46c0068047013e 0x19bc33880190cd6)) (q (w 0x40c334810f02be 0x198400a86670162 0x19cc00881770cda 0x252a00ac0370cca) (w 0xa40b181910306 0x46c05780b50126 0x199c25987f48033 0xa2a012c0630206)))) (q (q (q (w 0x9c40148265016e 0xccc16f87bf0066 0x9400c866b0a76 0x199400a801108ae) (w 0xaa00cc0370ce6 0x19cc00a801900ea 0x5940078670802b 0xec00a86730a26)) (q (w 0x34335400f802a 0x560cc806e801b 0x17a00cc0230161 0xfc400d40238022) (w 0x9601a804a8037 0x1982014c44d0cc1 0x584330402b8886 0xce05484108063))) (q (q (w 0x104201ac4ab0821 0xc2014c029096e 0xc605380fd0056 0xc201cc3770105) (w 0xc6053803700da 0x19aa01dc43701e9 0xcf400980d70072 0x51c0e18497035a)) (q (w 0x4dc4ad804b0c0e 0x4e17d80a7001e 0xe741c680e70515 0x22400883410102) (w 0x814325811d0cde 0x10401d800f0026 0x4e018891d0cda 0x4c0538105006d)))))) (q (q (q (q (q (w 0x10e440b89408027 0xdbc00f80fd019e 0x199c00780a70022 0x3f200fc66d0026) (w 0x19ac00186690dce 0x199c053866d003e 0x42c020401f8026 0xc4009801f07ea)) (q (w 0x7e3ab86648027 0x4c33880a70219 0x19c405688e28027 0x70c0fd866502ca) (w 0x18d403c800f026e 0x1433540318026 0x18d4332800f002e 0x112401a40058026))) (q (q (w 0xd60938004802f 0xc433680170ce2 0x67c20740178022 0x3c1fa8439019e) (w 0x170a018c66f0022 0x3c09b8437015a 0x19bc02a867100f2 0xde0098635002e)) (q (w 0x19b401881fb0009 0x19bc02a8671006e 0x142002c00f002e 0x59433240178632) (w 0x4c31a800f1292 0x19ac2a083348063 0x19c400281210062 0x150c00f4005806a)))) (q (q (q (w 0x3c2f585250cea 0x199c008805b06c2 0x56200fc453000a 0x23cc2e4802f0bd2) (w 0x19bc47388e904a2 0x13ec1ef83a10996 0x12c012813708b6 0xb448e832f0cda)) (q (w 0x18d400286670076 0x7c338800f0026 0x1994084801d004b 0x5b200ec0130c6a) (w 0xdcc3a1402b8056 0x14c0be804d00ce 0x19bc1f8801b055e 0x6540c080270056))) (q (q (w 0xa433680170486 0x46c0fd802500fe 0x199c0078011003a 0x18d400f8671000a) (w 0x10c33540178026 0x160028667002e 0x18d400280950cd1 0x5e47b864b0026)) (q (w 0xc3c0388361010d 0x44007808f0c96 0x5c33280130c6a 0xe4c02e830e8037) (w 0x4400b86650036 0x1433480130c6a 0x2431a40178672 0x14334800f0026))))) (w 0x63a004c0170cd6 0x3c0b286651292 0x4c31a80090cce 0x2f)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,66527433515093),(1,123703179010133),(2,1761333),(3,140204444647656),(4,1744949),(5,12953002036),(6,8412724151210576519193),(7,124),(8,197),(9,153),(10,138552760860724),(11,2039861),(12,572010484829167648),(16,1121531562716307508),(17,968342645871714356),(21,15503179816),(25,127558718357556),(82,16712114228),(114,436896998315434009),(133,1026937271393902633),(144,16712015912),(145,16510353529),(178,2040001),(899,136905574064343),(974,69825498677313),(992,2040033),(1024,17181909205),(1091,1121530463204942039),(1119,572010484829167641)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1884242 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (w 0x18d400180e50cd5 0x199c00286690026 0x5c33840058012 0x6433a4005800a) (w 0x114c00280a5000e 0x19ac0b286650236 0x2600986350f82 0x5e00488010ccd)) (q (w 0x199c00b85430029 0x19c400784f50012 0x8c3ce4009800a 0x1c33586650cea) (w 0x3c09088870042 0x19a42608005014a 0x1042003c6710012 0x19c405280110892))) (q (q (w 0x1c1c0064017800a 0x4c31a80a50cd2 0x5c0038009000a 0x2c09140078ce2) (w 0x262678007000a 0x10bc00280110065 0x2433480070002 0x19bc45f802a801b)) (q (w 0x34336810b0862 0xbec00080030cd6 0x19a400380130c6a 0x2c00a40018012) (w 0x1c002800f09ea 0x10cce 0x0 0x0)))) (w 0x0 0x0 0x0 0x0))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H4 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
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
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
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
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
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
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h15 h28 h44 h58 h59 h64 h81 h91 h92 h100 h120 h188
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u81 (R u65 Z22 65) 81)
  have u67 := (R u81 (R u65 Z26 65) 81)
  have u73 := (R u81 (R u65 Z31 65) 81)
  have u79 := (R u15 Z724 15)
  have u17 := (R u81 Z830 81)
  have u21 := Z1042
  have u85 := Z1043
  have u86 := (R u85 (R u81 Z1061 81) 85)
  have u87 := (R u85 (R u81 Z1065 81) 85)
  have u93 := (R u85 (R u81 Z1069 81) 85)
  have u27 := (R u91 Z1341 91)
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
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u33 := (R u81 Z3991 81)
  have u97 := (R u81 Z3992 81)
  have u53 := (R u81 Z4007 81)
  have u117 := (R u81 Z4008 81)
  have u82 := (R u85 (R u81 (R u65 Z862 65) 81) 85)
  have u83 := (R u85 (R u81 (R u65 Z868 65) 81) 85)
  have u89 := (R u85 (R u81 (R u65 Z873 65) 81) 85)
  have u113 := (R u85 (R u81 (R u65 Z875 65) 81) 85)
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s1884242 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1516,Z2560,Z3769⟩,⟨Z480,(R u37 Z1879 37),(R u120 Z2906 120),Z4026⟩,⟨(R u15 Z780 15),(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R (R Z3181 u58 58) u64 64) u190 190),(R u15 Z780 15)⟩,⟨(R u21 Z1131 21),Z2353,Z3446,(R u21 Z1131 21)⟩⟩,⟨⟨(R u1 Z101 1),(R u15 Z1561 15),(R (R Z2616 u59 59) u179 179),Z3871⟩,⟨(R u15 Z530 15),(R u101 Z1936 101),(R u121 Z2935 121),Z4077⟩,⟨Z815,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3260,Z815⟩,⟨(R Z1205 u56 56),Z2382,Z3524,(R Z1205 u56 56)⟩⟩,⟨⟨(R (R (R Z298 u66 66) u69 69) u86 86),(R (R (R Z1631 u28 28) u64 64) u160 160),(R u120 (R u100 Z2679 100) 120),Z3932⟩,⟨(R Z615 u92 92),(R u101 Z1987 101),(R u121 Z3028 121),Z4166⟩,⟨(R Z906 u17 17),(R u100 Z2264 100),(R u120 Z3307 120),(R Z906 u17 17)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R u15 Z2402 15),Z3610,(R (R (R Z1312 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R Z429 u137 137),Z1785,(R (R Z2777 u53 53) u56 56),(R u81 Z3982 81)⟩,⟨Z723,(R u100 Z2055 100),(R u57 Z3106 57),Z723⟩,⟨(R (R (R Z1037 u82 82) u83 83) u92 92),Z2329,Z3353,(R (R (R Z1037 u82 82) u83 83) u92 92)⟩,⟨(R u21 Z1458 21),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3668,(R u21 Z1458 21)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1521,(R (R Z2567 u58 58) u178 178),Z3813⟩,⟨Z498,(R u101 Z1895 101),(R u120 Z2910 120),Z4035⟩,⟨(R u15 Z784 15),Z2160,Z3206,(R u15 Z784 15)⟩,⟨(R u21 Z1141 21),Z2359,Z3493,(R u21 Z1141 21)⟩⟩,⟨⟨Z141,(R u15 Z1573 15),(R (R Z2644 u83 83) u113 113),(R u81 Z3899 81)⟩,⟨Z566,Z1958,(R u121 Z2973 121),Z4122⟩,⟨Z820,Z2219,(R u120 Z3292 120),Z820⟩,⟨(R (R Z1229 u86 86) u87 87),Z2387,Z3547,(R (R Z1229 u86 86) u87 87)⟩⟩,⟨⟨(R Z323 u5 5),(R Z1658 u92 92),(R u120 Z2684 120),Z3939⟩,⟨(R u15 Z621 15),Z2011,(R u121 (R u91 Z3038 91) 121),(R u15 Z621 15)⟩,⟨Z946,(R u100 Z2269 100),Z3317,Z946⟩,⟨(R (R Z1337 u89 89) u92 92),Z2414,Z3635,(R (R Z1337 u89 89) u92 92)⟩⟩,⟨⟨Z463,(R u100 Z1799 100),(R (R Z2804 u86 86) u117 117),(R u81 Z3998 81)⟩,⟨(R u15 Z731 15),(R u57 Z2067 57),(R u57 Z3118 57),(R u15 Z731 15)⟩,⟨(R u21 Z1044 21),Z2335,Z3380,(R u21 Z1044 21)⟩,⟨(R Z1470 u157 157),Z2484,Z3691,(R Z1470 u157 157)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1539,(R (R Z2591 u82 82) u113 113),Z3820⟩,⟨(R (R Z509 u66 66) u73 73),(R u37 Z1907 37),(R u57 Z2925 57),Z4043⟩,⟨Z789,Z2166,Z3210,Z789⟩,⟨Z1182,Z2367,Z3500,Z1182⟩⟩,⟨⟨(R Z163 u36 36),Z1606,Z2649,Z3910⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u37 Z1962 37),(R u121 Z2977 121),Z4133⟩,⟨Z894,Z2252,(R u120 Z3298 120),Z894⟩,⟨(R (R Z1256 u17 17) u27 27),(R u15 Z2391 15),Z3560,(R (R Z1256 u17 17) u27 27)⟩⟩,⟨⟨Z396,(R (R Z1734 u33 33) u36 36),(R u100 Z2689 100),Z3946⟩,⟨Z678,(R (R Z2034 u36 36) u56 56),Z3052,Z678⟩,⟨Z992,(R u37 Z2281 37),Z3322,Z992⟩,⟨(R (R u91 (R (R Z1389 u83 83) u89 89) 91) u92 92),(R Z2430 u79 79),Z3644,(R (R u91 (R (R Z1389 u83 83) u89 89) 91) u92 92)⟩⟩,⟨⟨Z471,(R u100 Z1865 100),(R (R Z2829 u53 53) u56 56),(R u81 Z4012 81)⟩,⟨(R (R u15 Z745 15) u143 143),(R u57 Z2080 57),(R u121 Z3137 121),(R (R u15 Z745 15) u143 143)⟩,⟨(R u21 Z1077 21),Z2342,Z3388,(R u21 Z1077 21)⟩,⟨Z1504,(R u57 Z2490 57),Z3742,Z1504⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z1550 u86 86) u93 93),Z2606,Z3854⟩,⟨(R u15 Z517 15),(R u37 Z1912 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4069⟩,⟨Z795,Z2170,(R (R (R Z3234 u59 59) u64 64) u191 191),Z795⟩,⟨Z1193,Z2371,Z3517,Z1193⟩⟩,⟨⟨(R (R Z188 u66 66) u67 67),Z1620,(R u120 Z2674 120),Z3923⟩,⟨Z595,(R u37 Z1972 37),(R u121 Z2981 121),Z4141⟩,⟨Z899,(R u100 Z2260 100),Z3302,Z899⟩,⟨Z1296,(R u15 Z2398 15),Z3601,Z1296⟩⟩,⟨⟨(R u1 Z414 1),(R u100 Z1752 100),Z2753,Z3953⟩,⟨Z689,(R u100 Z2048 100),(R Z3102 u92 92),Z689⟩,⟨(R (R Z1013 u28 28) u148 148),(R u37 Z2290 37),Z3327,(R (R Z1013 u28 28) u148 148)⟩,⟨(R u21 Z1449 21),Z2439,Z3661,(R u21 Z1449 21)⟩⟩,⟨⟨Z475,(R u100 Z1869 100),(R u120 Z2840 120),Z4019⟩,⟨(R (R u15 Z749 15) u143 143),(R u121 Z2102 121),Z3168,(R (R u15 Z749 15) u143 143)⟩,⟨(R u21 Z1083 21),Z2346,Z3415,(R u21 Z1083 21)⟩,⟨Z1512,Z2548,Z3747,Z1512⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z1518,(R (R Z2562 u58 58) u178 178),Z3773⟩,⟨Z481,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u120 Z2907 120),Z4027⟩,⟨(R u15 Z781 15),(R (R (R Z2140 u44 44) u58 58) u170 170),(R (R Z3183 u58 58) u190 190),(R u15 Z781 15)⟩,⟨(R u21 Z1132 21),Z2354,Z3449,(R u21 Z1132 21)⟩⟩,⟨⟨(R u1 Z102 1),Z1562,(R (R Z2618 u59 59) u179 179),Z3872⟩,⟨(R u91 Z548 91),(R u101 Z1937 101),(R u121 Z2937 121),Z4078⟩,⟨Z816,Z2209,Z3261,Z816⟩,⟨(R Z1206 u56 56),Z2383,Z3525,(R Z1206 u56 56)⟩⟩,⟨⟨(R u15 Z308 15),(R (R (R Z1632 u28 28) u64 64) u160 160),(R u120 Z2680 120),Z3933⟩,⟨(R Z616 u92 92),(R u101 Z1995 101),(R u121 (R u91 Z3029 91) 121),Z4167⟩,⟨(R Z908 u17 17),(R u100 Z2266 100),(R u120 Z3308 120),(R Z908 u17 17)⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),Z2409,Z3613,(R (R (R Z1314 u28 28) u58 58) u154 154)⟩⟩,⟨⟨Z459,(R (R Z1788 u33 33) u36 36),(R u120 Z2790 120),(R u81 Z3984 81)⟩,⟨(R u15 Z725 15),(R u120 (R u100 Z2056 100) 120),(R u57 Z3111 57),(R u15 Z725 15)⟩,⟨(R (R Z1038 u82 82) u83 83),Z2330,Z3357,(R (R Z1038 u82 82) u83 83)⟩,⟨(R u21 Z1462 21),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3670,(R u21 Z1462 21)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1524,(R Z2588 u113 113),Z3816⟩,⟨Z501,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u120 Z2911 120),Z4039⟩,⟨(R u15 Z785 15),Z2161,Z3207,(R u15 Z785 15)⟩,⟨(R u21 Z1142 21),Z2361,Z3495,(R u21 Z1142 21)⟩⟩,⟨⟨Z149,(R Z1575 u27 27),(R Z2645 u83 83),Z3900⟩,⟨Z567,(R u37 Z1959 37),(R u121 Z2974 121),Z4123⟩,⟨Z821,Z2221,Z3293,Z821⟩,⟨(R u57 Z1242 57),Z2388,Z3548,(R u57 Z1242 57)⟩⟩,⟨⟨Z369,Z1712,(R u120 (R u100 Z2685 100) 120),(R u81 Z3942 81)⟩,⟨(R u15 Z622 15),Z2020,(R u121 Z3039 121),(R u15 Z622 15)⟩,⟨(R (R Z962 u17 17) u27 27),Z2272,Z3318,(R (R Z962 u17 17) u27 27)⟩,⟨(R (R (R Z1338 u82 82) u89 89) u92 92),Z2416,Z3637,(R (R (R Z1338 u82 82) u89 89) u92 92)⟩⟩,⟨⟨Z466,(R (R Z1817 u67 67) u97 97),Z2806,(R u81 Z4000 81)⟩,⟨(R u15 Z734 15),(R u57 Z2070 57),(R u57 Z3124 57),(R u15 Z734 15)⟩,⟨(R u21 Z1046 21),Z2336,Z3382,(R u21 Z1046 21)⟩,⟨Z1500,Z2485,Z3694,Z1500⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1542,(R (R Z2592 u82 82) u113 113),Z3823⟩,⟨Z512,(R u37 Z1908 37),(R u57 Z2926 57),Z4048⟩,⟨Z791,Z2167,Z3211,Z791⟩,⟨Z1187,Z2368,Z3501,Z1187⟩⟩,⟨⟨(R Z164 u36 36),Z1608,Z2651,Z3918⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u37 Z1969 37),(R u121 Z2978 121),Z4134⟩,⟨Z896,(R u100 Z2254 100),(R u120 Z3299 120),Z896⟩,⟨Z1288,(R u15 Z2392 15),Z3561,Z1288⟩⟩,⟨⟨Z405,(R (R Z1735 u33 33) u36 36),(R u120 (R u100 Z2690 100) 120),Z3950⟩,⟨Z683,(R u100 Z2042 100),Z3099,Z683⟩,⟨Z995,(R u37 Z2284 37),Z3323,Z995⟩,⟨(R (R u91 (R Z1390 u89 89) 91) u92 92),(R Z2434 u79 79),Z3645,(R (R u91 (R Z1390 u89 89) 91) u92 92)⟩⟩,⟨⟨Z472,(R u100 Z1866 100),(R (R Z2830 u53 53) u56 56),(R u81 Z4014 81)⟩,⟨(R (R u15 Z746 15) u143 143),(R Z2086 u33 33),(R u121 Z3143 121),(R (R u15 Z746 15) u143 143)⟩,⟨(R u21 Z1078 21),Z2343,Z3390,(R u21 Z1078 21)⟩,⟨Z1507,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3743,Z1507⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z1553,Z2610,Z3866⟩,⟨(R u15 Z519 15),(R u37 Z1913 37),(R u121 Z2930 121),Z4070⟩,⟨Z796,(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R (R Z3236 u59 59) u64 64) u191 191),Z796⟩,⟨Z1194,Z2372,Z3519,Z1194⟩⟩,⟨⟨Z261,(R (R Z1627 u28 28) u160 160),(R u100 Z2676 100),Z3925⟩,⟨(R Z612 u92 92),(R u37 Z1973 37),(R u121 Z2982 121),Z4146⟩,⟨Z901,Z2261,(R u120 Z3304 120),Z901⟩,⟨Z1305,Z2399,Z3602,Z1305⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z1763 u66 66) u97 97),Z2770,Z3954⟩,⟨Z690,(R u120 (R u100 Z2049 100) 120),(R Z3103 u92 92),Z690⟩,⟨(R (R Z1014 u28 28) u148 148),(R Z2299 u173 173),Z3328,(R (R Z1014 u28 28) u148 148)⟩,⟨(R u21 Z1452 21),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3663,(R u21 Z1452 21)⟩⟩,⟨⟨Z477,(R u100 Z1870 100),(R (R Z2858 u87 87) u117 117),Z4023⟩,⟨Z777,Z2117,Z3178,Z777⟩,⟨(R u21 Z1085 21),Z2347,Z3417,(R u21 Z1085 21)⟩,⟨Z1513,Z2551,Z3749,Z1513⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1519,(R (R Z2563 u58 58) u178 178),Z3810⟩,⟨Z484,(R u101 Z1889 101),(R u120 Z2908 120),Z4032⟩,⟨(R u15 Z782 15),(R (R (R Z2141 u44 44) u58 58) u170 170),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u15 Z782 15)⟩,⟨(R u21 Z1133 21),Z2356,Z3475,(R u21 Z1133 21)⟩⟩,⟨⟨(R u1 Z103 1),(R u15 Z1563 15),(R (R Z2619 u59 59) u179 179),Z3895⟩,⟨(R (R (R Z560 u67 67) u73 73) u79 79),(R u101 Z1938 101),(R u121 Z2940 121),Z4114⟩,⟨Z818,Z2217,Z3262,Z818⟩,⟨(R u120 Z1226 120),Z2385,Z3545,(R u120 Z1226 120)⟩⟩,⟨⟨(R u15 Z309 15),(R Z1653 u92 92),(R u100 Z2681 100),Z3937⟩,⟨(R Z617 u92 92),(R u101 Z1996 101),(R u121 Z3036 121),(R Z617 u92 92)⟩,⟨Z942,(R u100 Z2267 100),Z3309,Z942⟩,⟨(R (R (R Z1335 u82 82) u89 89) u92 92),Z2411,Z3632,(R (R (R Z1335 u82 82) u89 89) u92 92)⟩⟩,⟨⟨Z460,(R u100 Z1796 100),(R u120 Z2791 120),(R u81 Z3988 81)⟩,⟨(R u15 Z728 15),(R u120 Z2057 120),(R u57 Z3112 57),(R u15 Z728 15)⟩,⟨(R (R (R Z1039 u82 82) u83 83) u92 92),Z2332,Z3359,(R (R (R Z1039 u82 82) u83 83) u92 92)⟩,⟨(R u21 Z1464 21),Z2482,Z3689,(R u21 Z1464 21)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z1525,(R (R Z2589 u82 82) u113 113),Z3817⟩,⟨Z504,Z1905,(R u57 Z2923 57),Z4041⟩,⟨(R u15 Z786 15),Z2164,Z3208,(R u15 Z786 15)⟩,⟨(R u21 Z1144 21),Z2362,Z3496,(R u21 Z1144 21)⟩⟩,⟨⟨Z155,(R u91 Z1586 91),(R (R Z2646 u83 83) u113 113),Z3901⟩,⟨Z576,(R u37 Z1960 37),(R u121 Z2975 121),Z4131⟩,⟨Z822,Z2250,Z3294,Z822⟩,⟨(R u57 Z1245 57),(R u15 Z2389 15),Z3553,(R u57 Z1245 57)⟩⟩,⟨⟨(R Z375 u136 136),Z1729,(R u120 Z2686 120),Z3943⟩,⟨(R Z643 u5 5),Z2026,(R u121 (R u91 Z3040 91) 121),(R Z643 u5 5)⟩,⟨Z989,Z2276,Z3319,Z989⟩,⟨(R (R Z1339 u82 82) u89 89),Z2420,Z3639,(R (R Z1339 u82 82) u89 89)⟩⟩,⟨⟨Z469,(R u100 Z1845 100),Z2823,(R u81 Z4002 81)⟩,⟨(R u15 Z736 15),(R u57 Z2074 57),(R Z3129 u53 53),(R u15 Z736 15)⟩,⟨(R u21 Z1050 21),Z2340,Z3385,(R u21 Z1050 21)⟩,⟨Z1501,Z2486,Z3696,Z1501⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1545,Z2594,Z3824⟩,⟨(R u15 Z513 15),(R u37 Z1910 37),(R u57 Z2927 57),Z4049⟩,⟨Z793,Z2168,(R (R (R Z3232 u59 59) u64 64) u191 191),Z793⟩,⟨Z1188,Z2369,Z3505,Z1188⟩⟩,⟨⟨(R u100 Z185 100),Z1609,Z2656,(R u81 Z3921 81)⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u37 Z1970 37),(R u121 Z2979 121),Z4139⟩,⟨Z897,Z2255,Z3300,Z897⟩,⟨Z1293,Z2394,Z3598,Z1293⟩⟩,⟨⟨(R u1 Z408 1),(R u100 Z1749 100),(R u120 Z2691 120),Z3951⟩,⟨Z684,(R u120 Z2045 120),(R Z3100 u92 92),Z684⟩,⟨Z1001,(R u37 Z2285 37),Z3324,Z1001⟩,⟨(R (R u91 (R (R Z1391 u83 83) u89 89) 91) u92 92),Z2435,Z3649,(R (R u91 (R (R Z1391 u83 83) u89 89) 91) u92 92)⟩⟩,⟨⟨Z473,(R u100 Z1867 100),(R u120 Z2837 120),(R u81 Z4016 81)⟩,⟨(R (R u15 Z747 15) u143 143),(R u121 Z2093 121),Z3158,(R (R u15 Z747 15) u143 143)⟩,⟨(R u21 Z1080 21),Z2344,Z3412,(R u21 Z1080 21)⟩,⟨Z1510,Z2541,Z3745,Z1510⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u15 Z1556 15),Z2613,Z3868⟩,⟨Z521,(R u37 Z1914 37),(R u121 Z2931 121),Z4071⟩,⟨Z797,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3258,Z797⟩,⟨Z1196,Z2373,Z3521,Z1196⟩⟩,⟨⟨Z262,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2677,Z3930⟩,⟨Z613,(R u101 Z1985 101),(R u121 Z3026 121),Z4147⟩,⟨Z903,Z2262,(R u120 Z3305 120),Z903⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),(R u15 Z2400 15),Z3604,(R (R (R Z1310 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u1 Z420 1),Z1765,Z2771,Z3959⟩,⟨(R Z692 u142 142),(R u120 Z2051 120),(R Z3104 u92 92),(R Z692 u142 142)⟩,⟨(R (R Z1015 u28 28) u148 148),(R u101 Z2304 101),Z3351,(R (R Z1015 u28 28) u148 148)⟩,⟨(R u21 Z1455 21),(R (R Z2457 u44 44) u176 176),Z3665,(R u21 Z1455 21)⟩⟩,⟨⟨Z478,(R u37 Z1873 37),(R u120 Z2896 120),Z4024⟩,⟨(R u15 Z778 15),Z2124,(R (R (R Z3179 u58 58) u64 64) u190 190),(R u15 Z778 15)⟩,⟨(R Z1102 u150 150),Z2348,Z3418,(R Z1102 u150 150)⟩,⟨Z1514,Z2553,Z3756,Z1514⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1520,(R (R Z2565 u58 58) u178 178),Z3811⟩,⟨Z497,(R u101 Z1891 101),(R u120 Z2909 120),Z4033⟩,⟨(R u15 Z783 15),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3205,(R u15 Z783 15)⟩,⟨(R u21 Z1140 21),Z2358,Z3491,(R u21 Z1140 21)⟩⟩,⟨⟨(R u1 Z104 1),(R u15 Z1569 15),(R (R Z2642 u83 83) u113 113),Z3896⟩,⟨Z565,(R u101 Z1939 101),(R u121 (R (R Z2945 u89 89) u113 113) 121),Z4121⟩,⟨Z819,Z2218,Z3291,Z819⟩,⟨(R u120 Z1228 120),(R u15 Z2386 15),Z3546,(R u120 Z1228 120)⟩⟩,⟨⟨(R u15 Z317 15),(R Z1655 u92 92),(R u100 Z2683 100),Z3938⟩,⟨(R u15 Z619 15),(R u101 Z1998 101),(R u121 Z3037 121),(R u15 Z619 15)⟩,⟨Z943,Z2268,(R u120 Z3310 120),Z943⟩,⟨(R (R (R Z1336 u82 82) u89 89) u92 92),Z2413,Z3633,(R (R (R Z1336 u82 82) u89 89) u92 92)⟩⟩,⟨⟨Z462,(R u100 Z1797 100),(R u120 Z2793 120),(R u81 Z3996 81)⟩,⟨(R u15 Z730 15),Z2064,(R u57 Z3117 57),(R u15 Z730 15)⟩,⟨(R (R Z1040 u83 83) u92 92),Z2333,Z3376,(R (R Z1040 u83 83) u92 92)⟩,⟨(R u21 Z1467 21),Z2483,Z3690,(R u21 Z1467 21)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1538,(R (R Z2590 u82 82) u113 113),Z3818⟩,⟨(R (R Z506 u66 66) u73 73),(R u37 Z1906 37),(R u57 Z2924 57),Z4042⟩,⟨(R u15 Z787 15),Z2165,Z3209,(R u15 Z787 15)⟩,⟨(R u21 Z1145 21),Z2366,Z3498,(R u21 Z1145 21)⟩⟩,⟨⟨Z158,(R (R (R Z1603 u79 79) u87 87) u93 93),Z2647,Z3903⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u37 Z1961 37),(R u121 Z2976 121),Z4132⟩,⟨Z823,(R u100 Z2251 100),(R u120 Z3295 120),Z823⟩,⟨(R u57 Z1254 57),Z2390,Z3557,(R u57 Z1254 57)⟩⟩,⟨⟨(R Z377 u136 136),Z1732,(R u100 Z2687 100),Z3944⟩,⟨Z677,(R (R Z2032 u36 36) u56 56),(R u121 (R u91 Z3041 91) 121),Z677⟩,⟨Z990,(R u37 Z2278 37),Z3321,Z990⟩,⟨(R (R u91 (R (R Z1388 u83 83) u89 89) 91) u92 92),Z2425,Z3641,(R (R u91 (R (R Z1388 u83 83) u89 89) 91) u92 92)⟩⟩,⟨⟨Z470,(R u100 Z1847 100),Z2824,(R u81 Z4004 81)⟩,⟨(R u15 Z743 15),(R u57 Z2076 57),(R u121 Z3132 121),(R u15 Z743 15)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2341,Z3386,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨Z1503,Z2487,Z3697,Z1503⟩⟩⟩,⟨⟨⟨(R Z61 u130 130),(R (R Z1547 u86 86) u93 93),Z2600,Z3825⟩,⟨Z516,(R u37 Z1911 37),(R u57 Z2928 57),Z4068⟩,⟨Z794,Z2169,(R (R (R Z3233 u59 59) u64 64) u191 191),Z794⟩,⟨Z1190,Z2370,Z3506,Z1190⟩⟩,⟨⟨(R u100 Z187 100),Z1614,Z2662,Z3922⟩,⟨Z592,(R u37 Z1971 37),(R u121 Z2980 121),Z4140⟩,⟨Z898,(R u100 Z2257 100),(R u120 Z3301 120),Z898⟩,⟨Z1294,(R u15 Z2395 15),Z3599,Z1294⟩⟩,⟨⟨(R u1 Z411 1),(R u100 Z1750 100),(R u120 (R u100 Z2692 100) 120),Z3952⟩,⟨Z687,Z2046,(R Z3101 u92 92),Z687⟩,⟨(R (R Z1011 u28 28) u148 148),(R u37 Z2287 37),Z3325,(R (R Z1011 u28 28) u148 148)⟩,⟨(R u91 (R (R Z1393 u83 83) u89 89) 91),Z2437,Z3651,(R u91 (R (R Z1393 u83 83) u89 89) 91)⟩⟩,⟨⟨Z474,(R u100 Z1868 100),(R u120 Z2838 120),Z4017⟩,⟨(R (R u15 Z748 15) u143 143),(R u121 Z2096 121),Z3166,(R (R u15 Z748 15) u143 143)⟩,⟨(R u21 Z1081 21),Z2345,Z3413,(R u21 Z1081 21)⟩,⟨Z1511,Z2547,Z3746,Z1511⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1557,(R (R Z2615 u59 59) u179 179),Z3870⟩,⟨(R u15 Z525 15),(R Z1931 u166 166),(R u121 Z2933 121),Z4072⟩,⟨Z803,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3259,Z803⟩,⟨Z1199,Z2374,Z3522,Z1199⟩⟩,⟨⟨(R Z272 u5 5),(R (R (R Z1629 u28 28) u64 64) u160 160),(R u120 Z2678 120),Z3931⟩,⟨(R Z614 u92 92),(R u101 Z1986 101),(R u121 Z3027 121),Z4153⟩,⟨(R Z904 u17 17),(R u100 Z2263 100),Z3306,(R Z904 u17 17)⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),(R u15 Z2401 15),Z3609,(R (R (R Z1311 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u1 Z421 1),Z1782,(R (R Z2776 u53 53) u56 56),Z3960⟩,⟨(R Z695 u142 142),(R u120 (R u100 Z2054 100) 120),Z3105,(R Z695 u142 142)⟩,⟨(R (R (R Z1036 u82 82) u83 83) u92 92),(R u101 Z2313 101),Z3352,(R (R (R Z1036 u82 82) u83 83) u92 92)⟩,⟨(R u21 Z1456 21),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3666,(R u21 Z1456 21)⟩⟩,⟨⟨Z479,(R u37 Z1875 37),(R u120 Z2899 120),Z4025⟩,⟨(R u15 Z779 15),Z2135,(R (R (R Z3180 u58 58) u64 64) u190 190),(R u15 Z779 15)⟩,⟨(R u21 Z1130 21),Z2349,Z3445,(R u21 Z1130 21)⟩,⟨Z1515,Z2557,Z3765,Z1515⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
