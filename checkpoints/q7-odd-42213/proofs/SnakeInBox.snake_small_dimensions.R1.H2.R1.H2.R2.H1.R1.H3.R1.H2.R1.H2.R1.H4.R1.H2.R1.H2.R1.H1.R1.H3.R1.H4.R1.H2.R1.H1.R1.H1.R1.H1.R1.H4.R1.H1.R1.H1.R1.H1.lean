import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s2652806 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3342681) (lf 155653) (lf 155653)) (node (lf 417827) (lf 138552827412566) (lf 417827) (lf 417827)) (lf 1441187619047702576) (lf 66527500738601)) (node (node (lf 92919001391241) (lf 3539327) (lf 92919001391241) (lf 92919001391241)) (lf 1044928033423917192) (lf 1794255) (lf 1080995317913600174)) (node (node (lf 99516071190661) (lf 13087522846) (lf 99516071190661) (lf 99516071190661)) (lf 106114751783081) (lf 14832787653) (lf 14020088513050138345532)) (node (node (lf 1286173) (lf 12080472116) (lf 1286173) (lf 1286173)) (lf 68723839311931) (lf 6376054863) (lf 3309861))) (node (node (node (lf 4630585349) (lf 3408231) (lf 4630585349) (lf 4630585349)) (node (lf 125905692598437) (lf 131956831289446) (lf 125905692598437) (lf 125905692598437)) (lf 1153027620231053472) (lf 132506789388457)) (node (node (lf 113809185431687) (lf 136349106503696) (lf 113809185431687) (lf 113809185431687)) (lf 4094042157) (lf 14027432077) (lf 9445818464107210014896)) (node (node (lf 47832446984199) (lf 12215148598) (lf 47832446984199) (lf 47832446984199)) (lf 3959857203) (lf 118211594469526) (lf 1720442135247568958)) (node (node (lf 8117414157133615890572) (lf 136351656640566) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 106115557187765) (lf 12986944728738600452128) (lf 3457327))) (node (node (node (lf 4764803079) (lf 3408241) (lf 4764803079) (lf 4764803079)) (lf 56628540137479) (lf 15369543813) (lf 68727060930661)) (node (node (lf 7674638256168252833928) (lf 126454038577176) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3288719399) (lf 14027448519) (lf 1859795)) (node (node (lf 118209782210711) (lf 1925155) (lf 118209782210711) (lf 118209782210711)) (lf 11363716799950764670996) (lf 14832853203) (lf 3350935)) (node (node (lf 35736342749213) (lf 14362001475) (lf 35736342749213) (lf 35736342749213)) (lf 7084401006900703232156) (lf 1062977070778040484) (lf 3277117))) (node (node (node (lf 7305658333200028598407) (lf 3539321) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1384489) (lf 44535120453701) (lf 9298240007368015970476)) (node (node (lf 29138736029715) (lf 117658213859356) (lf 29138736029715) (lf 29138736029715)) (lf 16040452263) (lf 53331750395921) (lf 17181909224)) (node (node (lf 84122707067016) (lf 125355600674856) (lf 84122707067016) (lf 84122707067016)) (lf 104465886920854) (lf 12839366271999406604316) (lf 3375385)) (node (node (lf 53330676293649) (lf 14362001480) (lf 53330676293649) (lf 53330676293649)) (lf 4228243487) (lf 1071983720075411622) (lf 3490121)))) (node (node (node (node (lf 1204357) (lf 3375457) (lf 1204357) (lf 1204357)) (node (lf 1466531) (lf 1925216) (lf 1466531) (lf 1466531)) (lf 1441187618913386528) (lf 62129453998121)) (node (node (lf 86321394720901) (lf 9663963152) (lf 86321394720901) (lf 86321394720901)) (lf 483373) (lf 1053962173398220994) (lf 62129856946257)) (node (node (lf 10537312389) (lf 125354929586206) (lf 10537312389) (lf 10537312389)) (lf 132504104607919) (lf 14094467220) (lf 139104127525053)) (node (node (lf 85837127663781805736280084) (lf 138550545711156) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 35738221977645) (lf 122610245099679) (lf 3375401))) (node (node (node (lf 10000343173) (lf 3539303) (lf 10000343173) (lf 10000343173)) (node (lf 125906229502117) (lf 16108052592) (lf 125906229502117) (lf 125906229502117)) (lf 581699) (lf 1080992019110461608)) (node (node (lf 96217938911367) (lf 10200834072) (lf 96217938911367) (lf 96217938911367)) (lf 7315365933) (lf 15906611405) (lf 1007733)) (node (node (lf 118207768879251) (lf 1335363) (lf 118207768879251) (lf 118207768879251)) (lf 12282405043) (lf 8120967255) (lf 141303956250817)) (node (node (lf 86441664369572614550798350) (lf 12885491776) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 139100906021045) (lf 15504023779) (lf 3391797))) (node (node (node (lf 2617434119) (lf 3539313) (lf 2617434119) (lf 2617434119)) (lf 100617059377319) (lf 56630687899719) (lf 68727060930605)) (node (node (lf 1812127763) (lf 136349643374616) (lf 1812127763) (lf 1812127763)) (lf 4228243495) (lf 14966972615) (lf 8389599349)) (node (node (lf 7896026205551422750854) (lf 16643981347) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 846776247694688404) (lf 16846151899) (lf 3383707)) (node (node (lf 53328528793625) (lf 15301640259) (lf 53328528793625) (lf 53328528793625)) (lf 35738356244511) (lf 61029942616103) (lf 3473729))) (node (node (node (lf 40134925950983) (lf 3391869) (lf 40134925950983) (lf 40134925950983)) (lf 10920688686960707141640) (lf 4899528713) (lf 62129856897103)) (node (node (lf 29138736029701) (lf 10469859356) (lf 29138736029701) (lf 29138736029701)) (lf 35737416622121) (lf 62128917192721) (lf 8389615675)) (node (node (lf 17044376608787) (lf 131952670539816) (lf 17044376608787) (lf 17044376608787)) (lf 4094124083) (lf 14832738461) (lf 3522841)) (node (node (lf 88521357598865) (lf 876616) (lf 88521357598865) (lf 88521357598865)) (lf 106115691372703) (lf 57731273498697) (lf 3260747)))) (node (node (node (node (lf 1335431) (lf 3539297) (lf 1335431) (lf 1335431)) (node (lf 55528357437477) (lf 126459138850916) (lf 55528357437477) (lf 55528357437477)) (lf 141300197744801) (lf 108807751488355205353373736)) (node (node (lf 918828892453707908) (lf 100065222246416) (lf 918828892453707908) (lf 918828892453707908)) (lf 1532077) (lf 7315529805) (lf 13577312605488510992464)) (node (node (lf 1237015) (lf 131951999451166) (lf 1237015) (lf 1237015)) (lf 132503030833321) (lf 6376054855) (lf 1139548160517701820)) (node (node (lf 103914386186381) (lf 12214403126) (lf 103914386186381) (lf 103914386186381)) (lf 68723839311917) (lf 122610177917086) (lf 3506473))) (node (node (node (lf 11074117765) (lf 3309933) (lf 11074117765) (lf 11074117765)) (node (lf 8412490009117514285188) (lf 16913358972) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1630403) (lf 909419)) (node (node (lf 82209907429036952849072140) (lf 100065759117336) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 15906250925) (lf 6376005711) (lf 1007699)) (node (node (lf 100615582834823) (lf 14362001443) (lf 100615582834823) (lf 100615582834823)) (lf 12282388627) (lf 8120967241) (lf 3162371)) (node (node (lf 7010483411371519295630) (lf 126456722931776) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 139101174472885) (lf 107598678076773038304280644) (lf 3522869))) (node (node (node (lf 10134560903) (lf 3539315) (lf 10134560903) (lf 10134560903)) (lf 127005875314855) (lf 98530627489893313900199942) (lf 110016824881924623630434348)) (node (node (lf 14161191059) (lf 10940022812) (lf 14161191059) (lf 14161191059)) (lf 7449600047) (lf 14966972559) (lf 8389566517)) (node (node (lf 1677910025) (lf 98967321215016) (lf 1677910025) (lf 1677910025)) (lf 1396149973036711958) (lf 1810525) (lf 3211535)) (node (node (lf 35736342732825) (lf 1925187) (lf 35736342732825) (lf 35736342732825)) (lf 4362592311) (lf 13208337187768711561254) (lf 3178821))) (node (node (node (lf 40134926016521) (lf 3506557) (lf 40134926016521) (lf 40134926016521)) (lf 10920940892388331913224) (lf 5436416009) (lf 7449927759)) (node (node (lf 99516071190675) (lf 138548935098396) (lf 99516071190675) (lf 99516071190675)) (lf 62125695672361) (lf 114912791199888) (lf 16980599003)) (node (node (lf 87421711769747) (lf 105565196386356) (lf 87421711769747) (lf 87421711769747)) (lf 16845873339) (lf 6510338139) (lf 3440925)) (node (node (lf 106113677893785) (lf 16912449608) (lf 106113677893785) (lf 106113677893785)) (lf 864796144299327662) (lf 62129454243881) (lf 3359063)))) (node (node (node (node (lf 873787397950718084) (lf 3424613) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 55528894341157) (lf 136354743648356) (lf 55528894341157) (lf 55528894341157)) (lf 869299194305052832) (lf 136905372803303)) (node (node (lf 9961593105863934074886) (lf 117657408552976) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 1925307) (lf 7315496973) (lf 132507057856689)) (node (node (lf 47832446984211) (lf 11275624488) (lf 47832446984211) (lf 47832446984211)) (lf 132504104607913) (lf 12617996332616565440534) (lf 210014909087838)) (node (node (lf 121508719730829) (lf 126456051843126) (lf 121508719730829) (lf 121508719730829)) (lf 68723570810909) (lf 53332690051105) (lf 3244331))) (node (node (node (lf 13221798021) (lf 3244399) (lf 13221798021) (lf 13221798021)) (lf 30239321546759) (lf 55530505183301) (lf 1958123)) (node (node (lf 7674566190327676371080) (lf 10201137176) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 15906349229) (lf 5302181903) (lf 13651140117477859147826)) (node (node (lf 118208171532435) (lf 15301640227) (lf 118208171532435) (lf 118208171532435)) (lf 11363716799950764785700) (lf 1549304248285069336) (lf 3260675)) (node (node (lf 8191210140077751713934) (lf 136352327729216) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 103915996946589) (lf 130307766132933) (lf 3473719))) (node (node (node (lf 13355835527) (lf 3424633) (lf 13355835527) (lf 13355835527)) (lf 6715398561535624495238) (lf 127008023044231) (lf 132507057823917)) (node (node (lf 14161240211) (lf 105563585773596) (lf 14161240211) (lf 14161240211)) (lf 12819243183) (lf 62128917192783) (lf 17181909224)) (node (node (lf 88520954929289) (lf 13087604776) (lf 88520954929289) (lf 88520954929289)) (lf 105015642841255) (lf 68725987057741) (lf 3178773)) (node (node (lf 53330676293661) (lf 16643981379) (lf 53330676293661) (lf 53330676293661)) (lf 4228341815) (lf 1071984270166999238) (lf 3211591))) (node (node (node (lf 92918464454791) (lf 3408255) (lf 92918464454791) (lf 92918464454791)) (lf 97318121808009) (lf 1679555) (lf 132507192058031)) (node (node (lf 12147925139) (lf 98966650126366) (lf 12147925139) (lf 12147925139)) (lf 62125695639569) (lf 1794259) (lf 68726792364093)) (node (node (lf 981871590655615122) (lf 117659824472116) (lf 981871590655615122) (lf 981871590655615122)) (lf 16845856923) (lf 6510338127) (lf 3522847)) (node (node (lf 864779649745649808) (lf 14362173526) (lf 864779649745649808) (lf 864779649745649808)) (lf 1581121) (lf 66528037642341) (lf 3211609))))) (node (node (node (node (node (lf 155655) (lf 3178845) (lf 155655) (lf 155655)) (node (lf 811043) (lf 15301640288) (lf 811043) (lf 811043)) (lf 1441187619047702560) (lf 57731139051561)) (node (node (lf 756683911430455428) (lf 83572547584016) (lf 756683911430455428) (lf 756683911430455428)) (lf 1044931881915957384) (lf 1925327) (lf 1076488969238724782)) (node (node (lf 10268876933) (lf 10603790366) (lf 10268876933) (lf 10268876933)) (lf 97318524493969) (lf 14832787605) (lf 114852565098911132447113276)) (node (node (lf 33537051025429) (lf 15772057652) (lf 33537051025429) (lf 33537051025429)) (lf 33539064504349) (lf 6376054815) (lf 3211559))) (node (node (node (lf 2483200005) (lf 3424615) (lf 2483200005) (lf 2483200005)) (node (lf 99517145063557) (lf 136354877866086) (lf 99517145063557) (lf 99517145063557)) (lf 1153027620096835744) (lf 136904835899561)) (node (node (lf 96217938927759) (lf 138548129792016) (lf 96217938927759) (lf 96217938927759)) (lf 7315267629) (lf 14832738501) (lf 9445818464107209818288)) (node (node (lf 84023517438318590189256710) (lf 12885426211) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 3557187603) (lf 122060220711062) (lf 141304224751857)) (node (node (lf 1302559) (lf 138550679928886) (lf 1302559) (lf 1302559)) (lf 106115557187741) (lf 1859683) (lf 3178801))) (node (node (node (lf 1543626759) (lf 3441009) (lf 1543626759) (lf 1543626759)) (lf 88858040197222780681601030) (lf 1026932878448541828) (lf 62129722662989)) (node (node (lf 1204243) (lf 10201423896) (lf 1204243) (lf 1204243)) (lf 4228259887) (lf 14966989007) (lf 1859763)) (node (node (lf 118209782145159) (lf 1925283) (lf 118209782145159) (lf 118209782145159)) (lf 103366241173668) (lf 16846135515) (lf 3416479)) (node (node (lf 53328528793629) (lf 14362894422) (lf 53328528793629) (lf 53328528793629)) (lf 9298023808194401632412) (lf 1044961022799544484) (lf 3375425))) (node (node (node (lf 1122313) (lf 3187075) (lf 1122313) (lf 1122313)) (lf 26940786663461) (lf 4899528773) (lf 9298226494919463764140)) (node (node (lf 29139004465171) (lf 10469769244) (lf 29139004465171) (lf 29139004465171)) (lf 16040583343) (lf 62128917192777) (lf 2056315)) (node (node (lf 87971199107208) (lf 126455112319016) (lf 87971199107208) (lf 87971199107208)) (lf 855784546461073558) (lf 16980353243) (lf 3424537)) (node (node (lf 88521357631641) (lf 786504) (lf 88521357631641) (lf 88521357631641)) (lf 106115691405495) (lf 1908841) (lf 3162443)))) (node (node (node (node (lf 1335429) (lf 3408225) (lf 1335429) (lf 1335429)) (node (lf 1859747) (lf 16107044960) (lf 1859747) (lf 1859747)) (lf 141300197744829) (lf 66527500509225)) (node (node (lf 95118293082253) (lf 10939924496) (lf 95118293082253) (lf 95118293082253)) (lf 10994736881380318609442) (lf 1679437) (lf 62129856946225)) (node (node (lf 12147990677) (lf 126454441230366) (lf 12147990677) (lf 12147990677)) (lf 132503030849681) (lf 120960373522580) (lf 1153060609606910172)) (node (node (lf 85837127663781805736230924) (lf 105565330604086) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 35738221977629) (lf 122609976598687) (lf 3408169))) (node (node (node (lf 11074084997) (lf 3178857) (lf 11074084997) (lf 11074084997)) (node (lf 125905692565637) (lf 16643981419) (lf 125905692565637) (lf 125905692565637)) (lf 680003) (lf 1117020816129425576)) (node (node (lf 927837191354310790) (lf 10939990040) (lf 927837191354310790) (lf 927837191354310790)) (lf 11879686309) (lf 14832738445) (lf 958563)) (node (node (lf 87421443301511) (lf 1597603) (lf 87421443301511) (lf 87421443301511)) (lf 12550840499) (lf 6510272537) (lf 141304157634800)) (node (node (lf 86441664369572614550765582) (lf 117660629778496) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 139100906021021) (lf 8634112179769926238370) (lf 3424565))) (node (node (node (lf 4764917767) (lf 3359091) (lf 4764917767) (lf 4764917767)) (lf 96218610196615) (lf 56629748359175) (lf 68726792429645)) (node (node (lf 10134659219) (lf 138548666662936) (lf 10134659219) (lf 10134659219)) (lf 3154436111) (lf 16040714439) (lf 8121131109)) (node (node (lf 1253401) (lf 16644333688) (lf 1253401) (lf 1253401)) (lf 103366241058964) (lf 14967070875) (lf 3178761)) (node (node (lf 35736342749201) (lf 15302418532) (lf 35736342749201) (lf 35736342749201)) (lf 4362592315) (lf 13208364209916567371846) (lf 3506497))) (node (node (node (lf 22541666164741) (lf 3416479) (lf 22541666164741) (lf 22541666164741)) (lf 10920940892388331929636) (lf 5436416069) (lf 62129856897071)) (node (node (lf 29139004465157) (lf 15771861020) (lf 29139004465157) (lf 29139004465157)) (lf 62125695688745) (lf 132505178595473) (lf 1007707)) (node (node (lf 32437673631771) (lf 136350717116456) (lf 32437673631771) (lf 32437673631771)) (lf 94905178124558541550665754) (lf 16980353181) (lf 3162395)) (node (node (lf 106113677910169) (lf 1925192) (lf 106113677910169) (lf 106113677910169)) (lf 106115691307167) (lf 57731273498665) (lf 3293515)))) (node (node (node (node (lf 1597575) (lf 3309923) (lf 1597575) (lf 1597575)) (node (lf 29139809902597) (lf 15301697636) (lf 29139809902597) (lf 29139809902597)) (lf 106115557105825) (lf 132506789404901)) (node (node (lf 1171471) (lf 105562780467216) (lf 1171471) (lf 1171471)) (lf 1532079) (lf 6241755205) (lf 13577312605488510992432)) (node (node (lf 30238247673875) (lf 136350046027806) (lf 30238247673875) (lf 30238247673875)) (lf 106114751766673) (lf 6376054807) (lf 1153060608667254972)) (node (node (lf 88521223348365) (lf 117659958689846) (lf 88521223348365) (lf 88521223348365)) (lf 68723839311901) (lf 122609909481630) (lf 3522857))) (node (node (node (lf 13221601413) (lf 3342701) (lf 13221601413) (lf 13221601413)) (node (lf 1368103) (lf 136355548954736) (lf 1368103) (lf 1368103)) (lf 1728707) (lf 876643)) (node (node (lf 82209907429036952849072136) (lf 105563317338136) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 12684992677) (lf 7449747535) (lf 1007667)) (node (node (lf 118207768879239) (lf 14362632278) (lf 118207768879239) (lf 118207768879239)) (lf 6863008549520194945170) (lf 6510157849) (lf 3187075)) (node (node (lf 8191075032088930599054) (lf 12885778496) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 106115557073053) (lf 107598678076773038304280612) (lf 3359031))) (node (node (node (lf 11208302727) (lf 3252619) (lf 11208302727) (lf 11208302727)) (lf 100617059360903) (lf 127008023109831) (lf 110016824868412175078228012)) (node (node (lf 10403111059) (lf 92369446043676) (lf 10403111059) (lf 10403111059)) (lf 7449468943) (lf 16040714383) (lf 7852564533)) (node (node (lf 10330320810210796666888) (lf 100066832859176) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 1396146124410372118) (lf 68725987057755) (lf 3244303)) (node (node (lf 53328528777241) (lf 1925315) (lf 53328528777241) (lf 53328528777241)) (lf 35738356146207) (lf 13208364209916567142438) (lf 3227973))) (node (node (node (lf 40134926082057) (lf 3539325) (lf 40134926082057) (lf 40134926082057)) (lf 92919941079177) (lf 99135754491495030974873608) (lf 7449927727)) (node (node (lf 10268876947) (lf 10603487262) (lf 10268876947) (lf 10268876947)) (lf 62126769446957) (lf 1728595) (lf 16980598971)) (node (node (lf 120407194837147) (lf 12080144436) (lf 120407194837147) (lf 120407194837147)) (lf 12819325083) (lf 53332690034719) (lf 3490077)) (node (node (lf 106113677893777) (lf 14362083414) (lf 106113677893777) (lf 106113677893777)) (lf 864796144299327646) (lf 66527500755017) (lf 3408215)))) (node (node (node (node (lf 1089541) (lf 3457381) (lf 1089541) (lf 1089541)) (node (lf 55528894275589) (lf 138553766936676) (lf 55528894275589) (lf 55528894275589)) (lf 1153027620231151792) (lf 132506789404841)) (node (node (lf 9961593105864873598982) (lf 9664462864) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 1053944579064430754) (lf 14027432133) (lf 141303419314385)) (node (node (lf 30238650327047) (lf 12080021539) (lf 30238650327047) (lf 30238650327047)) (lf 132503030800529) (lf 118211661586583) (lf 210014909087806)) (node (node (lf 6936696433977169445004) (lf 12214689846) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 68723570745373) (lf 6510338081) (lf 3260715))) (node (node (node (lf 1105927) (lf 3285391) (lf 1105927) (lf 1105927)) (lf 56628540153895) (lf 11953832472922519257092) (lf 1925347)) (node (node (lf 7674638247921714299016) (lf 117657945423896) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 15906218125) (lf 7449862223) (lf 2056419)) (node (node (lf 118209782145171) (lf 15302156388) (lf 118209782145171) (lf 118209782145171)) (lf 11363716799950764785684) (lf 1794139) (lf 3293443)) (node (node (lf 1318945) (lf 138551351017536) (lf 1318945) (lf 1318945)) (lf 139100905971885) (lf 128108474179749) (lf 3506487))) (node (node (node (lf 11208417415) (lf 3449251) (lf 11208417415) (lf 11208417415)) (lf 8486322024707362447522) (lf 963883583311200390) (lf 139104396091565)) (node (node (lf 7748434236364146507923) (lf 10469531676) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 16040468655) (lf 53331750395977) (lf 17181909224)) (node (node (lf 720660063086346376) (lf 11274879016) (lf 720660063086346376) (lf 720660063086346376)) (lf 104465887019174) (lf 53332555702301) (lf 3211543)) (node (node (lf 35736342700049) (lf 16644595832) (lf 35736342700049) (lf 35736342700049)) (lf 4228341791) (lf 1071984270166999206) (lf 3227975))) (node (node (node (lf 92919001325703) (lf 3441023) (lf 92919001325703) (lf 92919001325703)) (lf 128104447385737) (lf 1794253) (lf 132507191861423)) (node (node (lf 86321931657349) (lf 100066161770526) (lf 86321931657349) (lf 86321931657349)) (lf 62126769446929) (lf 1728659) (lf 14020088513050675347548)) (node (node (lf 981886983952629915) (lf 12080382004) (lf 981886983952629915) (lf 981886983952629915)) (lf 1548349) (lf 6510338079) (lf 3178789)) (node (node (lf 1335331) (lf 15772336214) (lf 1335331) (lf 1335331)) (lf 35738356260913) (lf 62129454227529) (lf 3227993))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3211615) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1351843) (lf 15435874400) (lf 1351843) (lf 1351843)) (lf 11806208975238779502624) (lf 66528037642313)) (node (node (lf 1155085) (lf 85771570872336) (lf 1155085) (lf 1155085)) (lf 1044931881915941000) (lf 1794243) (lf 1974385)) (node (node (lf 12147957909) (lf 117658348077086) (lf 12147957909) (lf 12147957909)) (lf 132503030849705) (lf 14765670596) (lf 14020088509751603462204)) (node (node (lf 51129237069845) (lf 131953475846196) (lf 51129237069845) (lf 51129237069845)) (lf 68723570860085) (lf 6375989279) (lf 3227943))) (node (node (node (lf 4630683653) (lf 3457383) (lf 4630683653) (lf 4630683653)) (node (lf 125906229469349) (lf 138553901154406) (lf 125906229469349) (lf 125906229469349)) (lf 1597507) (lf 136905372803241)) (node (node (lf 113810124972175) (lf 85772107743256) (lf 113810124972175) (lf 113810124972175)) (lf 4094009381) (lf 15906480325) (lf 9445818464106941382832)) (node (node (lf 87421443301523) (lf 12886237248) (lf 87421443301523) (lf 87421443301523)) (lf 3959873587) (lf 999917328870719638) (lf 141304224751809)) (node (node (lf 52231030431767) (lf 12885450816) (lf 52231030431767) (lf 52231030431767)) (lf 139101174472891) (lf 6913040483) (lf 3211569))) (node (node (node (lf 2617368583) (lf 3457393) (lf 2617368583) (lf 2617368583)) (lf 88859811084653856798556166) (lf 1630279) (lf 62129722662957)) (node (node (lf 1543675923) (lf 15771828248) (lf 1543675923) (lf 1543675923)) (lf 3288719375) (lf 16040730831) (lf 1728691)) (node (node (lf 6715326495144419672198) (lf 16107044899) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 103366241173652) (lf 14832853147) (lf 3514795)) (node (node (lf 18144022437905) (lf 786499) (lf 18144022437905) (lf 18144022437905)) (lf 1564735) (lf 1062975421309026468) (lf 3408193))) (node (node (node (lf 22541129293831) (lf 3219847) (lf 22541129293831) (lf 22541129293831)) (lf 22542605918217) (lf 40136939708425) (lf 1957999)) (node (node (lf 15944596496389) (lf 125354795368476) (lf 15944596496389) (lf 15944596496389)) (lf 8781505959783715618958) (lf 53331750363153) (lf 1024123)) (node (node (lf 87971199090824) (lf 11275165736) (lf 87971199090824) (lf 87971199090824)) (lf 1531963) (lf 14832853149) (lf 3473689)) (node (node (lf 88521357631633) (lf 15301640264) (lf 88521357631633) (lf 88521357631633)) (lf 106115691405471) (lf 62129454243941) (lf 3195211)))) (node (node (node (node (lf 1597573) (lf 3490145) (lf 1597573) (lf 1597573)) (node (lf 1351717) (lf 16643981408) (lf 1351717) (lf 1351717)) (lf 106115691323553) (lf 108807751488355205487820872)) (node (node (lf 112710479126669) (lf 92368640737296) (lf 112710479126669) (lf 112710479126669)) (lf 1433773) (lf 5436448837) (lf 62129856913457)) (node (node (lf 12147925125) (lf 10604077086) (lf 12147925125) (lf 12147925125)) (lf 106114751766697) (lf 14765555860) (lf 1153060609606910140)) (node (node (lf 88521223397525) (lf 12214362166) (lf 88521223397525) (lf 88521223397525)) (lf 68723839311925) (lf 122610177982670) (lf 3424553))) (node (node (node (lf 13221568645) (lf 3260777) (lf 13221568645) (lf 13221568645)) (node (lf 125906229436549) (lf 16644923512) (lf 125906229436549) (lf 125906229436549)) (lf 811075) (lf 1925227)) (node (node (lf 1187857) (lf 92369177608216) (lf 1187857) (lf 1187857)) (lf 12685025453) (lf 15906480269) (lf 958515)) (node (node (lf 100615985504407) (lf 589859) (lf 100615985504407) (lf 100615985504407)) (lf 12148170899) (lf 8120885321) (lf 141304157569216)) (node (node (lf 105014166282391) (lf 12885688384) (lf 105014166282391) (lf 105014166282391)) (lf 106115557138605) (lf 1876069) (lf 3473717))) (node (node (node (lf 4765048839) (lf 3391859) (lf 4765048839) (lf 4765048839)) (lf 127005338443943) (lf 56630687948871) (lf 68726792429613)) (node (node (lf 10403094675) (lf 86871887822876) (lf 10403094675) (lf 10403094675)) (lf 7449468967) (lf 13893165199) (lf 8121131061)) (node (node (lf 1677910037) (lf 16912449571) (lf 1677910037) (lf 1677910037)) (lf 1499191) (lf 14698569883) (lf 3293449)) (node (node (lf 53328528793617) (lf 15435874371) (lf 53328528793617) (lf 53328528793617)) (lf 35738356211759) (lf 13208364209916567371814) (lf 3522881))) (node (node (node (lf 22541666230281) (lf 3441021) (lf 22541666230281) (lf 22541666230281)) (lf 10920940888539839889416) (lf 4899512329) (lf 7584211023)) (node (node (lf 10182728842672787832836) (lf 131951865233436) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 62126769446959) (lf 132505178579089) (lf 1007675)) (node (node (lf 50029859676187) (lf 138549740404776) (lf 50029859676187) (lf 50029859676187)) (lf 12819341499) (lf 1135028616763637916) (lf 3244315)) (node (node (lf 106113677910161) (lf 16107044936) (lf 106113677910161) (lf 106113677910161)) (lf 105015911309471) (lf 66528037642343) (lf 3342667)))) (node (node (node (node (lf 1335443) (lf 3375461) (lf 1335443) (lf 1335443)) (node (lf 55528894308389) (lf 15772450916) (lf 55528894308389) (lf 55528894308389)) (lf 141300197728433) (lf 136904835916005)) (node (node (lf 17043571204103) (lf 13087408144) (lf 17043571204103) (lf 17043571204103)) (lf 1925295) (lf 7315497029) (lf 13577312605488242360368)) (node (node (lf 30238650343447) (lf 138549069316126) (lf 30238650343447) (lf 30238650343447)) (lf 132504104607917) (lf 5839052823) (lf 8255299679)) (node (node (lf 121508719763613) (lf 12214599734) (lf 121508719763613) (lf 121508719763613)) (lf 33538661785629) (lf 6510338141) (lf 3162411))) (node (node (node (lf 11074183301) (lf 3162479) (lf 11074183301) (lf 11074183301)) (node (lf 30239724216359) (lf 138554572243056) (lf 30239724216359) (lf 30239724216359)) (lf 1859779) (lf 1007723)) (node (node (lf 82209907429036952849055752) (lf 10201096216) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 11611185293) (lf 6375989319) (lf 811091)) (node (node (lf 118209782161559) (lf 786467) (lf 118209782161559) (lf 118209782161559)) (lf 1482805) (lf 8120967193) (lf 3227907)) (node (node (lf 8191210140627843104918) (lf 15772155968) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 139101174472877) (lf 107598678058756990325784612) (lf 3408183))) (node (node (node (lf 13355786375) (lf 3375481) (lf 13355786375) (lf 13355786375)) (lf 127005875364007) (lf 118211393151111) (lf 139104396091621)) (node (node (lf 12013723795) (lf 98966515908636) (lf 12013723795) (lf 12013723795)) (lf 91277957943850287122137102) (lf 8781650092566125265038) (lf 2039929)) (node (node (lf 88520954929301) (lf 105564391079976) (lf 88520954929301) (lf 88520954929301)) (lf 1396149973036613654) (lf 53332555816989) (lf 3457297)) (node (node (lf 35736342732817) (lf 16107044931) (lf 35736342732817) (lf 35736342732817)) (lf 4362592303) (lf 13208364209366475784230) (lf 3293509))) (node (node (node (lf 79791760533807327459983364) (lf 3359103) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 128104447402149) (lf 12175328519692063703106) (lf 110620845065368920025317422)) (node (node (lf 99516339626131) (lf 10940039198) (lf 99516339626131) (lf 99516339626131)) (lf 35737416572945) (lf 6107586579) (lf 1135045110511911098)) (node (node (lf 120407060603027) (lf 13087703092) (lf 120407060603027) (lf 120407060603027)) (lf 16845889723) (lf 6510338135) (lf 3359007)) (node (node (lf 106113677861009) (lf 125358687682646) (lf 106113677861009) (lf 106113677861009)) (lf 864796144299262110) (lf 66527500754985) (lf 3424599)))) (node (node (node (node (lf 1409359877) (lf 3539301) (lf 1409359877) (lf 1409359877)) (node (lf 88255274378863047984037892) (lf 15435915366) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1153027620231151776) (lf 136904835915945)) (node (node (lf 87420906365063) (lf 15771762704) (lf 87420906365063) (lf 87420906365063)) (lf 1417261) (lf 14832771277) (lf 141303419314353)) (node (node (lf 47830836371463) (lf 12080930868) (lf 47830836371463) (lf 47830836371463)) (lf 1466419) (lf 122060220809414) (lf 210014908956734)) (node (node (lf 8117288054694580748428) (lf 15772074038) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 95509714830349899919622172) (lf 6510321697) (lf 3309867))) (node (node (node (lf 1543577607) (lf 3309935) (lf 1543577607) (lf 1543577607)) (lf 56627600613383) (lf 15369609413) (lf 2056427)) (node (node (lf 7674638256168252850316) (lf 10201333784) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 8707709976289488437388) (lf 7449731087) (lf 2056403)) (node (node (lf 100615985488007) (lf 15435874339) (lf 100615985488007) (lf 100615985488007)) (lf 11363716796102272647188) (lf 6376104027) (lf 3318163)) (node (node (lf 18144022470681) (lf 589891) (lf 18144022470681) (lf 18144022470681)) (lf 139100905971869) (lf 130307497435301) (lf 3522871))) (node (node (node (lf 13355901063) (lf 3473785) (lf 13355901063) (lf 13355901063)) (lf 8486285992611741450374) (lf 1035941177349128326) (lf 139104127590573)) (node (node (lf 1220629) (lf 13087506460) (lf 1220629) (lf 1220629)) (lf 12819226791) (lf 62127843418185) (lf 2097401)) (node (node (lf 720660063086346376) (lf 117659019165736) (lf 720660063086346376) (lf 720660063086346376)) (lf 104465887019158) (lf 68725987057693) (lf 3277079)) (node (node (lf 53328528744465) (lf 16912449603) (lf 53328528744465) (lf 53328528744465)) (lf 4228309039) (lf 1044962122311188646) (lf 3293511))) (node (node (node (lf 84122371432581) (lf 3473791) (lf 84122371432581) (lf 84122371432581)) (lf 792726454291169416) (lf 1925325) (lf 131407143362735)) (node (node (lf 99516339658901) (lf 105563719991326) (lf 99516339658901) (lf 99516339658901)) (lf 91882494582086001678942224) (lf 14698602707) (lf 14020088513050675347516)) (node (node (lf 981886983818403986) (lf 125356405981236) (lf 981886983818403986) (lf 981886983818403986)) (lf 35738222026805) (lf 6376087639) (lf 3195173)) (node (node (lf 303139) (lf 131955757547606) (lf 303139) (lf 303139)) (lf 35738356162593) (lf 62129454227497) (lf 3277145))))) (node (node (node (node (node (lf 1106053) (lf 3318163) (lf 1106053) (lf 1106053)) (node (lf 1368227) (lf 876640) (lf 1368227) (lf 1368227)) (lf 1441187619047604256) (lf 66528037642281)) (node (node (lf 9887797121271134789636) (lf 86871082516496) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 385069) (lf 1925339) (lf 62129856946281)) (node (node (lf 99516339626117) (lf 10603986974) (lf 99516339626117) (lf 99516339626117)) (lf 106114751783057) (lf 14765670548) (lf 141304224522429)) (node (node (lf 51129505521685) (lf 136351522422836) (lf 51129505521685) (lf 51129505521685)) (lf 68723570860061) (lf 105784551419033653416149022) (lf 3309863))) (node (node (node (lf 4630814725) (lf 3506535) (lf 4630814725) (lf 4630814725)) (node (lf 125905424130181) (lf 16107044971) (lf 125905424130181) (lf 125905424130181)) (lf 565315) (lf 1117024664621465828)) (node (node (lf 113811198713999) (lf 86871619387416) (lf 113811198713999) (lf 113811198713999)) (lf 7315234853) (lf 13758931085) (lf 9445818463007429755056)) (node (node (lf 100615582834835) (lf 1597475) (lf 100615582834835) (lf 100615582834835)) (lf 3691405331) (lf 6510272585) (lf 141304224686273)) (node (node (lf 86441664369572614550798358) (lf 13087801408) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 103916399665309) (lf 106993846205060452603936802) (lf 3375413))) (node (node (node (lf 4764852231) (lf 3482023) (lf 4764852231) (lf 4764852231)) (lf 88859811120685952352403462) (lf 56630151028807) (lf 68727060930637)) (node (node (lf 1812111379) (lf 131951596797976) (lf 1812111379) (lf 1812111379)) (lf 7449485359) (lf 14027448463) (lf 137454121795762)) (node (node (lf 7896026202252887867526) (lf 16107462768) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 99517749035156) (lf 14967070931) (lf 3547567)) (node (node (lf 35736342749209) (lf 1597536) (lf 35736342749209) (lf 35736342749209)) (lf 35738356244535) (lf 1892455) (lf 3440961))) (node (node (node (lf 22541666164743) (lf 3375485) (lf 22541666164743) (lf 22541666164743)) (lf 57727112241189) (lf 5436416071) (lf 7584211047)) (node (node (lf 29139004497941) (lf 126454307012636) (lf 29139004497941) (lf 29139004497941)) (lf 1450033) (lf 62127843385361) (lf 8389615707)) (node (node (lf 1269787) (lf 15771959336) (lf 1269787) (lf 1269787)) (lf 4228358203) (lf 16980353229) (lf 3490073)) (node (node (lf 106113677910173) (lf 15435874376) (lf 106113677910173) (lf 106113677910173)) (lf 106115691372719) (lf 66527500755045) (lf 3244363)))) (node (node (node (node (lf 1204359) (lf 3514795) (lf 1204359) (lf 1204359)) (node (lf 29140078370853) (lf 16912449632) (lf 29140078370853) (lf 29140078370853)) (lf 141300197744817) (lf 108807751488355205487591464)) (node (node (lf 918828891648401540) (lf 98965710602256) (lf 918828891648401540) (lf 918828891648401540)) (lf 1417379) (lf 6241787981) (lf 62129856716849)) (node (node (lf 6641530511650192507012) (lf 15771877406) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 97318390276241) (lf 1761367) (lf 1153060609606779068)) (node (node (lf 121506840682651) (lf 13087719478) (lf 121506840682651) (lf 121506840682651)) (lf 35738221912093) (lf 122610177982622) (lf 3457321))) (node (node (node (lf 10000375941) (lf 3178861) (lf 10000375941) (lf 10000375941)) (node (lf 6641602578041397330052) (lf 16912449643) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 1614019) (lf 893035)) (node (node (lf 26939175854089) (lf 98966247473176) (lf 26939175854089) (lf 26939175854089)) (lf 11879686285) (lf 1695823) (lf 1007715)) (node (node (lf 118208171548823) (lf 1335368) (lf 118208171548823) (lf 118208171548823)) (lf 12550856883) (lf 5839069209) (lf 141303889133760)) (node (node (lf 122608365609119) (lf 125357211287616) (lf 122608365609119) (lf 122608365609119)) (lf 106115557138589) (lf 59930430971941) (lf 3506485))) (node (node (node (lf 9597689991) (lf 3473779) (lf 9597689991) (lf 9597689991)) (lf 100616656707719) (lf 56630687883271) (lf 110016382146554406048989228)) (node (node (lf 12013707411) (lf 10469269532) (lf 12013707411) (lf 12013707411)) (lf 4228243471) (lf 16040845519) (lf 8389566565)) (node (node (lf 2214797335) (lf 16912769148) (lf 2214797335) (lf 2214797335)) (lf 1396149973036711974) (lf 9224371956933029675162) (lf 3178765)) (node (node (lf 53330676293663) (lf 15436636262) (lf 53330676293663) (lf 53330676293663)) (lf 35738356211743) (lf 108202919607636519910162470) (lf 3547567))) (node (node (node (lf 40133852274697) (lf 3473789) (lf 40133852274697) (lf 40133852274697)) (lf 10920940892388331929608) (lf 7047094345) (lf 7584210991)) (node (node (lf 86321931657363) (lf 136349911810076) (lf 86321931657363) (lf 86321931657363)) (lf 35737416605737) (lf 131955422773452) (lf 8255135803)) (node (node (lf 10404369013426366930962) (lf 100067638165556) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 12685107355) (lf 1826911) (lf 3277083)) (node (node (lf 88521223381137) (lf 16643981384) (lf 88521223381137) (lf 88521223381137)) (lf 105015642808479) (lf 62129454243913) (lf 3490127)))) (node (node (node (node (lf 1597587) (lf 3391845) (lf 1597587) (lf 1597587)) (node (lf 55528088969221) (lf 131956697071716) (lf 55528088969221) (lf 55528088969221)) (lf 141300197728417) (lf 128108608659625)) (node (node (lf 25840603766799) (lf 9664266256) (lf 25840603766799) (lf 25840603766799)) (lf 1532067) (lf 7315628109) (lf 13577312604388730732592)) (node (node (lf 30238650327059) (lf 11274616867) (lf 30238650327059) (lf 30238650327059)) (lf 132503030833297) (lf 52232641372183) (lf 8255299647)) (node (node (lf 121506572181645) (lf 125356540198966) (lf 121506572181645) (lf 121506572181645)) (lf 68723570810925) (lf 53332690051153) (lf 3195179))) (node (node (node (lf 13221666949) (lf 3211631) (lf 13221666949) (lf 13221666949)) (node (lf 56628003282983) (lf 138555109113976) (lf 56628003282983) (lf 56628003282983)) (lf 1613893) (lf 1941739)) (node (node (lf 6493974569610265067656) (lf 13087473688) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 15906218149) (lf 7449731143) (lf 811059)) (node (node (lf 100615985488019) (lf 1335392) (lf 100615985488019) (lf 100615985488019)) (lf 11363464594523139899412) (lf 8120770585) (lf 3252619)) (node (node (lf 8191210140627843072142) (lf 131954281152576) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 139101174472861) (lf 107598678076773038304034852) (lf 3424567))) (node (node (node (lf 11208351879) (lf 3408249) (lf 11208351879) (lf 11208351879)) (lf 127005875298439) (lf 127007486173319) (lf 132507057823949)) (node (node (lf 12013756563) (lf 100066027552796) (lf 12013756563) (lf 12013756563)) (lf 11879702695) (lf 1712209) (lf 206716307144808)) (node (node (lf 84122774184073) (lf 11274838056) (lf 84122774184073) (lf 84122774184073)) (lf 11437260579116744491030) (lf 68725718605853) (lf 3490065)) (node (node (lf 53328528777233) (lf 16107724912) (lf 53328528777233) (lf 53328528777233)) (lf 4362592287) (lf 128108608413863) (lf 3342661))) (node (node (node (lf 84122371432583) (lf 3383707) (lf 84122371432583) (lf 84122371432583)) (lf 128104447402121) (lf 1695949) (lf 132507192058063)) (node (node (lf 10537312403) (lf 92369580261406) (lf 10537312403) (lf 10537312403)) (lf 62126769446953) (lf 1761491) (lf 2072701)) (node (node (lf 837756402579759250) (lf 12080185396) (lf 837756402579759250) (lf 837756402579759250)) (lf 12550824091) (lf 53332690001951) (lf 3490079)) (node (node (lf 864779649745649816) (lf 126458199326806) (lf 864779649745649816) (lf 864779649745649816)) (lf 864796144030826654) (lf 57731273269289) (lf 3178841)))) (node (node (node (node (lf 2483101701) (lf 3359079) (lf 2483101701) (lf 2483101701)) (node (lf 99517413531813) (lf 15772467302) (lf 99517413531813) (lf 99517413531813)) (lf 9445602264933595480224) (lf 136905372803301)) (node (node (lf 96216999387271) (lf 131951059927056) (lf 96216999387271) (lf 96216999387271)) (lf 3288703013) (lf 15906513101) (lf 9445818464107210014928)) (node (node (lf 47832447049751) (lf 12214255651) (lf 47832447049751) (lf 47832447049751)) (lf 3691421747) (lf 122060220809366) (lf 210014103650366)) (node (node (lf 8117414157133615939732) (lf 131953610063926) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 95509714816837451367415836) (lf 6510223393) (lf 3326251))) (node (node (node (lf 2617319431) (lf 3375473) (lf 2617319431) (lf 2617319431)) (lf 56628540203047) (lf 13758931077) (lf 1941613)) (node (node (lf 7674638256168252850312) (lf 125354526933016) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1433647) (lf 100949364644900102929432590) (lf 2056371)) (node (node (lf 118208171532423) (lf 15436374118) (lf 118208171532423) (lf 118208171532423)) (lf 93091568025196665124454420) (lf 14967087323) (lf 3326211)) (node (node (lf 18144022470673) (lf 1597512) (lf 18144022470673) (lf 18144022470673)) (lf 139100905906333) (lf 1062977070778040516) (lf 3391803))) (node (node (node (lf 13356032135) (lf 3506553) (lf 13356032135) (lf 13356032135)) (lf 8486322024707295297670) (lf 1035945575395639430) (lf 8855504637150434525356)) (node (node (lf 15944596496403) (lf 10469572636) (lf 15944596496403) (lf 15944596496403)) (lf 11745419407) (lf 62128917192781) (lf 2040040)) (node (node (lf 87971199107220) (lf 11275075624) (lf 87971199107220) (lf 87971199107220)) (lf 100617260679318) (lf 68725718491165) (lf 3293463)) (node (node (lf 53330676293657) (lf 16913031292) (lf 53330676293657) (lf 53330676293657)) (lf 4228309023) (lf 1071984270166769830) (lf 3424585))) (node (node (node (lf 92919001325701) (lf 3506559) (lf 92919001325701) (lf 92919001325701)) (lf 1044931881915957412) (lf 1695939) (lf 1080995317913796814)) (node (node (lf 10537345173) (lf 10603749406) (lf 10537345173) (lf 10537345173)) (lf 91882494649641645491191824) (lf 14430134419) (lf 14020088513050675216444)) (node (node (lf 981886983952621714) (lf 126455917625396) (lf 981886983952621714) (lf 981886983952621714)) (lf 35738222026781) (lf 6376087583) (lf 3227941)) (node (node (lf 319523) (lf 136353804124246) (lf 319523) (lf 319523)) (lf 11806208975238779502624) (lf 66527500738633) (lf 3293529))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x28e60e083cf0805 0xd2a51dc32906b9 0x1c7251ec1070446 0x29061ef8a3f8dca) (w 0x205a358c6b10e39 0x290e420881790d6 0x1fc2522c3af0689 0x1adc1a947f190ee)) (q (w 0x21dc3d94a478ba2 0x292e2bd8a409493 0x202c526c86b10d1 0xf7411a834e949f) (w 0x1dec3cc821d0516 0x1cc439a87330e6e 0x1b0c2ed4a51800a 0x2956333871a94a7))) (q (q (w 0x122404880a10175 0x195401b84428143 0x1bc438585050a0e 0x3340bb4a5789f2) (w 0x1acc1a84177831a 0x141a52cc71d031b 0xd4252dc70b0d7a 0x21dc43a4a5d863e)) (q (w 0x1c74530c86714bf 0x1b942c18a638dfe 0x494095801894cb 0x29a6526884094cf) (w 0xcea535c6910df6 0xcbc0be4a6d81ce 0x21d438f4a6f8662 0x1c944d64a718e92)))) (q (q (q (w 0xfac14d4a73941e 0x7ac0b143e587ca 0x29de2d285ca94eb 0x29e643a887710a9) (w 0x1f0a53dc1050a0d 0x1dc21ffc3ff14e2 0x1f123b8c7ab10b6 0x21943f24a7d90d6)) (q (w 0x2a060f5890694ff 0x21dc4044a8382c6 0x212c35c4a8590ea 0x21d438e484b8e92) (w 0x1eaa543c7c30e92 0x2a0c4d647ab90b6 0x2a2652487a69507 0x25544dc8623135d))) (q (q (w 0x29c653888089517 0x2032546c7490f4d 0x29f43d4480d901e 0x2a4640685a0951f) (w 0x1b9438c4a9390fe 0x2a5e00e833c952b 0x102254cc6e50e35 0x29c42d04a9b8f8a)) (q (w 0x2a761e8871c94e3 0x21dc3e14a9f8dca 0x2a8e3e184069543 0x2332552c8750e92) (w 0x29243e14aa783e2 0x2aae08288d49553 0xd3a556c30d0535 0xd3a165c2cf0596))))) (q (q (q (q (w 0xc7c19e4aaf8f66 0xd0435683369563 0xd060828950866f 0x20fa559c10512ed) (w 0x2ade40f8ab590ee 0x1cf43af4ab98d2a 0x1d163a287728e7b 0x11d43ce88070fd5)) (q (w 0x93c1af475f8516 0x2aee19683448ee7 0xf141ae4abd81f2 0xa2c3a0879e957f) (w 0x1ea443588568f3f 0x2b0e27b85069583 0x2902562c6b70b69 0x572563c5a1150a))) (q (q (w 0x3fc5554ac983c6 0x2b2e333871e9557 0xa6a566c56b0a0d 0x21ac3d44acf8556) (w 0x252c4ed801895a3 0x2b4e1de834493b7 0x1c7a550caa110e9 0x2a3c2044aa5954a)) (q (w 0x2b5e0f1890695ab 0x2b6610282070501 0x216256dc63f0e25 0x2b7e3e38add90b6) (w 0x21dc40f4ae18dae 0x1c72572c81515c7 0x1b141af4ae78dd6 0x2bae359871c95d3)))) (q (q (q (w 0x21d23cec79d0515 0x132c3414ab5956a 0xc3410f82848d07 0x16c1808282861b) (w 0x35419581490536 0x592186c30d15b2 0x6256cc1f101fa 0x4a447ac8f51202)) (q (w 0x2412480c12f0266 0x240449989c314ce 0x8241af892094cf 0xca45694aed840e) (w 0x7c41db842295a7 0x2bc622989e095df 0x21b2579caa90805 0x1bfc19d8af58f56))) (q (q (w 0x1b44073855d0732 0x2be618f8af78dca 0x1bfa57dc85b10d9 0x2bfe19b8afd95ea) (w 0x85417b8ad5066d 0x2c062eb86de95ab 0x1f14581c3d10805 0xc7c19d87a90e86)) (q (w 0x2c1e2ae86fe960b 0xe2c50087251355 0xbd444c4b098732 0x2c3637286fe9617) (w 0x2c3e0dd806302c9 0x1bf2588c1d70b41 0x11042844b138dca 0x2c5e53086fc962b)))))) (q (q (q (q (q (w 0x292a58cca4910cd 0x1bfa58dc74910ea 0x1f0c43384030b3a 0xf441a787b310ee) (w 0x1b441c68b1d8dca 0x1bfc58c834e963f 0x298a58cc6e507a2 0xf441a74a638dca)) (q (w 0xf44579834e9643 0x21a2592c31f1647 0x2c9e2018a7d94fa 0x2ca63d4886b0f15) (w 0xbdc2fe833904d6 0x3740b04b2b842a 0x3ec0b24b2d8222 0x1e3442d87c6965f))) (q (q (w 0x157457e83389663 0x1b9457ec6d10732 0xdc06580189667 0x152428285070a3e) (w 0x229a59ac4f70a86 0x29fc41b4b37839e 0x1fd259cc67508ea 0xf5c20347f590b6)) (q (w 0x216c3ef4b3b839e 0x21ec42d87b68fbf 0x2cf638e834f0f6f 0x143cc88530e69) (w 0x170c15b8660967f 0xeec14d4b418b7e 0x1b14383850a9687 0x1e325a2c3470696)))) (q (q (q (w 0x210e421878d90b6 0x1bfa5a1c3a91685 0x2d025a3c74310d2 0xc7c19c4b418882) (w 0x2d2e35785b29693 0x2aba5a6c329068d 0x1adc1a747498e92 0x2d3e18f834e955f)) (q (w 0xeae1d583bf0535 0x6dc0d9837307e1 0xefe3a0873e8367 0xa6a39fc32d01b5) (w 0xd1c1a283ed0566 0x2aea3a0c3291476 0x3d45694abb81ea 0x2d4610a826a95a7))) (q (q (w 0xcbc14d4b538bfa 0x2d5e37286fa96ab 0x2cf25acc3d1169d 0x1b942bd8b5b87be) (w 0x85430185b496bb 0x2d8659386fe96bf 0xcec5b1ca8f0805 0x2d9e17b840696cb)) (q (w 0x1bf25b4ca7d0df9 0x203c3f04b6b8c92 0x2db634586fc8fc3 0xf923b4c7470ed1) (w 0x79c21184210766 0x1cdc39a800496df 0x279432089ec8e6b 0x77c1e88b668e6f))))) (q (q (q (q (w 0x256c4d4899113da 0x15d42bd890496cf 0x2dce24a86fa96e3 0x2dd6469807311bd) (w 0x81c12a8b5506b9 0x2dde194834296ab 0x9bc3c9c7470f25 0x2dee3a387bc96f3)) (q (w 0x1d1c3d84b7d869e 0x2cfe59f828a96ff 0xa2a5c0c22916ed 0x1abc2d847998f32) (w 0x2e163018a169707 0xa6a3f3c7e708e9 0xe9c14d4b878742 0x29f43824b898772))) (q (q (w 0x211642388449717 0x21225a9c2f716a5 0x1d1e3e686970e8e 0xd125c6c0350689) (w 0x35c1994b8f8566 0x2e463598a9c81af 0x2e4e27184e9112d 0x22325cac4ef0181)) (q (w 0x1702037c07300de 0x4541aa465d8cba 0x77c0e988d8972f 0x2e6e5758b209733) (w 0x1cc639987310009 0x1e3a399c3df172d 0x21a4586478f908e 0x2c0c3e28b978e86)))) (q (q (q (w 0x1d8e42d8762973b 0x141a5cfc31f06a5 0x25da5d0c0dd0aa2 0x158c2444ba389c6) (w 0x13dc28485070946 0x170a22dc43108b6 0xf7c4884ba58882 0xf443568b60974f)) (q (w 0x2d3a5d4c6e51646 0x15bc28f4bab95e6 0x5c40cf4bad8222 0x2ec604580bc975f) (w 0xcec5d9c6b30dfd 0x1d0c3d48869176b 0x1dae431876a8e87 0x1b1a3d4c4410a19))) (q (q (w 0x1c02434c4fb0662 0x1ebc5da47018dca 0x2e25dac6d110e2 0x12842774bb780fa) (w 0x1e22250c0bf016e 0x2eee3d98bb990ee 0x2d3a5dec31f16b9 0x2d8c19c4bbf879e)) (q (w 0x2f0632086fa96c7 0x1b1a5e1c4f70a3d 0x1bf21bcc37906ee 0x20125e2c649072e) (w 0x2eda402c47514fe 0xbd42044a7f8112 0x2f261cc88d8978f 0xf0a5c3c3ad170d))))))) (q (q (q (q (q (q (w 0x2ad434942b38566 0x19bc1758bcb8e32 0x2f3e5548354979b 0x10dc2864bd1880e) (w 0x1abc2a885b117a7 0x2f5e27b850897ab 0x1ecc5ecc8771029 0x160c1eb871c8f67)) (q (w 0x2f76096835c97b7 0xcf45efc6b70b65 0x216c3d8881917c3 0x1ec6439886d0f9e) (w 0xd0a16fc2df0155 0xac438686bf0556 0x2f8e05180be8563 0x1d7a5f2c6670e31))) (q (q (w 0x21d20b6c16b02da 0x2ad434a4bd997b2 0x21ea5f4c71917cf 0xa441fa4beb90b6) (w 0x16a42ee4bed851a 0x2bec40c4bef8c2a 0x2dda5f9c6fd17e3 0x14825c6c329171a)) (q (w 0x2fde09d8bf589fe 0x1bea5fcc13b13b5 0x1b444b4bfb8d5e 0xecc14d4bfd80e6) (w 0x8c41a143b38746 0xd7a148c2910656 0x1a025ffc05d00be 0x19cc3af4c018996)))) (q (q (q (w 0x16a42ed4c038ce2 0xd7416e825c980b 0x1d7a603c6c515d2 0x19241ec83dd0afa) (w 0x1c6c38c84b10922 0x20fc43d86950d26 0x207c411887710b6 0x199c372823b0ba6)) (q (w 0x302e02981629813 0x4040b2802b068d 0x303e2c18a40981b 0x1ee439086b306ad) (w 0x209442d884710f6 0x290c34947219046 0x304e33385ca9823 0x172a60ac6670d25))) (q (q (w 0x1ef41ab4c178d5e 0x22042e687cf0d6e 0x47c2c18c0f0e42 0x216c40c472187be) (w 0x206654688748f7b 0x2fa243acbeb1045 0xc541f24a8d8dca 0x20925f4c41d0846)) (q (w 0x4d45764825908e 0x207e5dc881e97d7 0x5a404a8097167d 0x6fc0d381ab02d6) (w 0x25e32086fc812b 0x5a62db8bf10e05 0x6fe29085d706bd 0x57a381c8471035))))) (q (q (q (q (w 0x143240dc1630052 0x185436f4bb98aa2 0x306630c86e0981f 0xd1c1a2836d0565) (w 0x108c18983e48567 0x9541ad4c1b883a 0x216657d8858983b 0xd2a57dc4370b69)) (q (w 0x279a60fc0290056 0x1732610c60b0bea 0xb645674c238cce 0xd141a5832b159f) (w 0x4142844c258846 0x30a63338a8c984f 0x30ae37d8a690d2d 0xd0a5f1c41517c5))) (q (q (w 0x1b0c1a34c2d8d86 0x30c627b8c26985f 0x30aa1dfc3bf0009 0x184c2ee4c338dca) (w 0x95c1af4c358b52 0x30e617c8898986f 0xfd2390c6670e41 0xf5c5324c3b86da)) (q (w 0x30f614983c294cb 0xd7a61fc22d068d 0x31061948a3b05ba 0x17321ffc66707fd) (w 0x310461d4c438b4a 0x2e3c1a34c3b9476 0x240038148971f 0x311e17b83fe988b)))) (q (q (q (w 0x8cc624c3c506c1 0xbdc17a889e9897 0x1f363e787cc989b 0x1a5a627c881080a) (w 0x16942e84c5189ce 0x1d0461d4c538892 0x315619483451882 0x315e44182f9118d)) (q (w 0x31660298057016d 0x225a068c0d10d8d 0xd6a62dc9ed05f2 0x21d438f4c5d80b6) (w 0x112433385d318bf 0x208e42d882298c3 0xa6a42dc34d17d5 0x17621d2c3b5074a))) (q (q (w 0xb42844c638b52 0x1de63e7877898cb 0x57a3e7cb17147d 0x1b945ed4b17825a) (w 0x28941c988e697b7 0x27c41c988de98cf 0x182c30389ec98d3 0x1afc31b870c98d7)) (q (w 0xec420e8345184a 0xca41968148984b 0x31be2c18a3e98db 0xc601882b50461) (w 0xc216fc05705bd 0x81c12d4031840a 0xcce104833284b7 0x19fa37ac63d0de9)))))) (q (q (q (q (q (w 0x10c422e467f8c72 0x16ae21a85aa88bb 0x962221c42f0885 0x81c12f4259840e) (w 0x976103825c84bf 0x1a0222fc43108bd 0x18dc32f46818c72 0x198631b86608cbf)) (q (w 0x8c2331c6370cc5 0x8141174231840a 0x1a0e31c8682845f 0x2b3a06bc37701ad) (w 0x18e46004acf840a 0x291607e8a448c73 0x1942329c62f0ca5 0x18bc32746518c5e))) (q (q (w 0x90e0ff82428c9f 0x912123c1ff048d 0x10a4228424583fe 0x10ee213843a88a3) (w 0x169a33ac6310ce9 0x7f410e45a78c66 0x2ac63668ab0843b 0x314a53fc1ef14fd)) (q (w 0x1b4c5af4c018bd2 0xac61dd82b096bf 0xa423d8c6d30f61 0x7b460d4291852e) (w 0x295e2428a5683db 0x5a259ac4851669 0x17bc63041698d9e 0x300e3188c029837)))) (q (q (q (w 0x2823a0cc410e81 0x17c460440a18026 0x29460fe8a509813 0x1239dc73b0009) (w 0x1e5414540058e72 0x1e563cb828a8e73 0xb52145c79b0515 0x1efc1b542d58f42)) (q (w 0x1e5e3f1847486d7 0x11d23cdc7e508e9 0x1fac23a47a18fd2 0x11d63f684748f7f) (w 0x169a25fc7ef097d 0x213435c45a79026 0x1f9642886b88fc7 0x1dd235cc84f0d71))) (q (q (w 0x21ac1b5477590ee 0x1f8e43587e286d7 0xb523aac8470ea9 0x203c3ab42d5908e) (w 0x1d9e40787668eaf 0x12fa3bbc80f0eed 0x218c41a44bf901e 0x1ce643187388fd3)) (q (w 0x1df23cbc8630f2d 0x21943ca477d90ca 0x1e6e432879a8f2b 0x1e123bfc8530efd) (w 0x214c3e9478590a6 0x1f6e42987da8fa7 0x20b23f5c8530ff5 0x20ec00247ed9076))))) (q (q (q (q (w 0xa2e41d828a800b 0x1d323d0c83b0f41 0x201c3ea474d900e 0x1f7640387dc8fab) (w 0x1cea3f7c8070ffd 0x201c3df473b900e 0x1fee4e980188f7f 0x6223fc47f0031)) (q (w 0x10bc00c44338866 0x1ffe4938018885f 0x62212c4250031 0x10d400c44318862) (w 0x11e623c8018886b 0x62242c4850031 0x272c00c480792b2 0x204e4df8018901f))) (q (q (w 0x62416c9a70031 0x275c00c483593be 0x211e4e180189077 0x62426c98f0031) (w 0x22dc00c484f939e 0x214e4e3801890a3 0x62431c9750031 0x237400c4865912a)) (q (w 0x5e00b84888033 0x1222435c92b0911 0x4c244400d801a 0x12264a1886a8027) (w 0x16aa3fdc9430ff5 0x82406b45ab8416 0x1ffe0fd87fe81af 0x10d2212c9290849)))) (q (q (q (w 0x80c2d344358416 0x201e48c88068b4f 0x204a407c93b101d 0x24944164813925e) (w 0x20d64a78834905b 0x211a41dc9471075 0x248442648479266 0x213e49f884e909b)) (q (w 0x214a428c8ab10a1 0x24744314853926e 0x2196445886490c7 0xd8200cc8d10031) (w 0x11ec52b486b96aa 0x222e3698b2a90ef 0xc32050c0070141 0x8545f0430d8652))) (q (q (w 0x22de10a85b6912b 0x237610a8ac50671 0x24861c5838d11e1 0x249e305860113c9) (w 0x24ae1918321167d 0x250e19b833b0426 0xd1c5c7802b0461 0x2b4440b88dc92b3)) (q (w 0x5c4ed49758da6 0x263e516800d0026 0x269e0988127085d 0x26fe098812713b5) (w 0x2dfc3de8bdf0671 0x190437e887310da 0x270e36882150bfa 0x271e1e7811f06a1)))))))) (q (q (q (q (q (q (q (w 0xd4204bc6cf012d 0x1c3a4e5c88116f6 0xcea4e7c65f0572 0x274e18f86d71582) (w 0x275e112832d068d 0x100a4efc4370a11 0xf5c52bc6d715be 0x3cc08188069583)) (q (w 0xbec3208c5095bf 0x2614333897e9657 0x2b865708a3896ab 0x27925efc223068d) (w 0x23525f0c5f90c0a 0x1c2a628c38d0726 0x1b2c50d49cf939e 0x13ec2174c538d92))) (q (q (w 0x240c1e7899098c3 0x1c145ea809698e3 0x19044208817149a 0x1a5a5eac6cf1656) (w 0x1b427482711086 0x1c0c2d9484385f2 0x270c19c86af0f5a 0x190410a86d30bfa)) (q (w 0x14824e1c9c30d66 0x14cc4f74c738222 0x31de01a834298eb 0x10ea148c2910656) (w 0x16c43cb82170fa2 0x156427184d90b66 0x1c1434b86af0dce 0x205c5268845012e)))) (q (q (q (w 0x17f420487c50f92 0x31e617b86410d9e 0x31ee1a580310341 0x205c5268bfb0b65) (w 0xadc32f4bfb8d9e 0x31e60ef8c7898fb 0x31fe11b823d167d 0x320619582910689)) (q (w 0xc1e18983070535 0x1694333823b0b99 0x320e108879c8627 0x11d2642c57115cd) (w 0x1a42643c4d909be 0x1af42904c898c86 0x323611d8c429917 0x9aa647c2f70811))) (q (q (w 0x36a648c1ff03fa 0x5c419684ff0272 0x20c43294c9381ea 0xc9c1a84c958f7e) (w 0xfa41ae4c978226 0xca464dc1411933 0x181c2fe8a18993b 0xe7c14587c0993f)) (q (w 0xaae15582309943 0x1c72651c0390885 0x329628f86e30ade 0x1c7a653c23b0ba1) (w 0x1092654c3df0af6 0x2962655c0f9021a 0x1474290856f0222 0x32be0858506995b))))) (q (q (q (q (w 0x4342834cb18ad6 0x162c2c4898e9967 0x1cea65bc51f196b 0x169460940df81be) (w 0x32e629a8c749827 0x3400980171059 0x32f6359834e9977 0x2da65fc23906a5)) (q (w 0x1c72660c09d0116 0x16cc49c4cc387b6 0xd42662c1fd0406 0x297c52c4cc7822a) (w 0x2966408880916f6 0x19042d84cc98b42 0x10b44e489dd1997 0x1bf45174427884e))) (q (q (w 0x25a666c62f0c6a 0x162c2914ccf8dca 0x1b3c3208b5699a3 0x33562b4898e99a7) (w 0x335e09c813f13b5 0x1c6a5fcc14317f1 0x194266cc2c3058e 0x19463178797105e)) (q (w 0xb0c1608cbd19b1 0xbfc39c87a2997b 0x1e8e01285b685ff 0x1f5e21d83bf0fad) (w 0x16ca66dc3290689 0x1adc2e84cdd8c66 0x3386161834e99bf 0x338e0ff81fd04d9)))) (q (q (q (w 0x310a025c04b0ba1 0x2172672c2c70582 0x1240254ce78e06 0x33a6246843a8097) (w 0x6a2675c5a50b61 0x1cc1364ced82de 0x1e8e10b87a299df 0x33c631a86310e31)) (q (w 0xf2c679c6ed0e39 0x33763178cdc99eb 0x1bf267bc3cb0805 0xe42174cf99706) (w 0xe041e4840299f7 0xb161628cec99fb 0x203a676c02304d9 0x33fe00680170026))) (q (q (w 0x340610b806b04e1 0x33ea681c3c50e39 0x5041b14cfb840a 0x341e2b785229a0b) (w 0x341a65dc9b51975 0x34260888d07888a 0x15b2685c6ed0e35 0x2172686c5090946)) (q (w 0x13ac05e4d0f904a 0x20c432740bd814a 0xe0467b4d118f7e 0xba4177879c99ef) (w 0x3400988469a27 0x9ba68ac9fb002e 0xf3468bc4071662 0x1f342014d19846a)))))) (q (q (q (q (q (w 0x347654384029a37 0x100a67accf50ebd 0x1cec6894d1f8f8e 0x348e62f8c8c9a43) (w 0x335e66b8cb50a45 0x292452f8b9106a1 0x101c692c7c31723 0x34a640f826e9a4f)) (q (w 0x9b2695c4530bc1 0x2fc42d84d2d8476 0x323425b85d09a5f 0x12de11d85a50bd6) (w 0x444698c4450a45 0x34d63ee879c9a67 0x1ccc69bc7b71495 0x1bd41b88b8c9a73))) (q (q (w 0x50c09d8b350862 0x1c8c28f851d0d8e 0x2cd619486dd09ee 0x152437a83711901) (w 0x1c8c30c85ab0d8e 0xdc636e84f70dbe 0x141c28484a30885 0x34f600480f91a77)) (q (w 0x13ac2b681e50171 0x2c3269fc481014a 0x31a45ce4b27964e 0x1b3c69f800d0aca) (w 0x34fe2a889eb0dee 0x2d0c386c6f30e19 0xc5c18586990536 0x1b6405284eb0176)))) (q (q (q (w 0x34fc4f8872308b6 0x141c28484a30066 0x34f40a28813021a 0x13dc28f851d00ba) (w 0x26444f5892f13ca 0x101c64b8d20814b 0x22043e68b7b19ee 0x2cd234cc3d1147e)) (q (w 0x1b7c1b886190b56 0xdfc69a43718652 0x101c201845105de 0x292441287c30ba2) (w 0xd5433886730f72 0x279c2d2823b1a46 0x1b645ba85e30c32 0x1a644f887231962))) (q (q (w 0x2644052856f07a2 0x26f40a884f706e2 0x24b44f4892f13d6 0x19c5fe89e51352) (w 0x52c031807300d6 0x2452035ccb904c2 0x2e341184b358af6 0x1740a24b7596ee)) (q (w 0x13dc69e851f0a3a 0x30ec5f68b7497fb 0x342214b759476 0x141c28484a31877) (w 0x34865bd882899ef 0xe4c5b04d23869e 0x2da42014b618aba 0x15e42b887be96d3))))) (q (q (q (q (w 0x34661748d189a6b 0x34fe2bc85710fcd 0x350633b8af10bbd 0x2e6a3a4c7490f11) (w 0x31ca5cdca4914be 0x1b945b04c73888a 0x350e4f888df0d9e 0x1b6467b87230216)) (q (w 0x240c30c85890b16 0x351627b89eb13ce 0x351e2c4858b1975 0x169411d8d290ba1) (w 0x15946a14d298bd6 0x114c1e88cf708b6 0x225c17a8d2913ce 0x1424561802d014a))) (q (q (w 0x4fc2228813021a 0x279428f851d17fa 0xdc44c884f71a7a 0x29613089eb125e) (w 0xec0898217167d 0x100c0a9826d06fe 0x1d843c488df1026 0x42c08682ef0f86)) (q (w 0x346468b8b9b01ba 0x162c2f5823b19ee 0x27944818d450b12 0x34f44de89e9125a) (w 0x2941e8856f09ee 0x24bc1b889910296 0x237a089c26113d6 0x54c65881a70306)))) (q (q (q (w 0x1d844f887770806 0x2e6c69c87bb0f86 0x85e08a83d10e66 0x1a64282801b0885) (w 0x16444f8847b0a7e 0x186436c8d410e46 0x8cc11d823913ce 0x15bc08981a3042e)) (q (w 0x13dc1b88991014a 0x27a449789eb137a 0x1ac29989a9125a 0x1ae65c82610296) (w 0x1422052c6091709 0x4345a6811399f6 0x18a40df81431026 0xca427b86df1a7a))) (q (q (w 0xdc60868b4c842f 0x2b1234cc4c109dd 0xd541a882650d5a 0x1f0c3e28a49102e) (w 0x142421b83d116ce 0x147409f8431021a 0x24bc0a5851f17fa 0x27944f685fd1352)) (q (w 0x85c4c884f71a7a 0x34945b3426584c2 0x544132856f07a2 0x98410b89911352) (w 0x31a463c41518a66 0x33dc22d856513e2 0x4344f38ac308a6 0x4fc22284311a52))))))) (q (q (q (q (q (q (w 0x52c28f8bfd0a3a 0x27ac49789e913ca 0x13dc69e82f7137a 0x1bb464142659322) (w 0x2a7468082710e76 0x292452f878d192e 0x345c3e187c70472 0x9942b783d116ce)) (q (w 0x17f44c881511a32 0x27a44de821705ee 0x27944d489ed125a 0x32e4130806b0a66) (w 0xc54184829a80d7 0x824102834282a3 0xc5639486dc84cb 0x30ca399ccb900d6))) (q (q (w 0x30444b8c5b09d2 0xd2c2778417082a 0x10fc019802d0aa2 0x4342848ac319f6) (w 0x27c440987370d9e 0x34f439289e513da 0x2b1636f85e309ee 0x18a422c84530a66)) (q (w 0x98427b86df0a3a 0x1b743998cb900d6 0x42c46f4b679972 0x2e162a8855d1586) (w 0x4fc5cdc4590a41 0x240c2c58ac517fb 0x1bec4338a5f1496 0x1b9439b86cf170a)))) (q (q (q (w 0x279410b89f11322 0x1b7c31484f70e4a 0x2d9c36e853304c2 0x1ae65c806b0e66) (w 0x77c10bc5331351 0x42c08680188e67 0xb40608884958b 0x1a641d784150066)) (q (w 0x33ec251834b0886 0x116456285091586 0x105627b8d3d0e52 0x42c562813f1199) (w 0x2e161d7834a96cf 0x14fc221856d0072 0x2d9c2848ac30946 0x18a420a851d0a42))) (q (q (w 0x1ca427b86df1a7a 0x32e413087330e4a 0x7740e481d30376 0x1ae65c86dd00d6) (w 0x7763e18a4906a1 0x10561e7857b1721 0xe443248b8b0811 0x2b1607c8ac48e67)) (q (w 0x9625b3c3d11721 0x9662ee85d905c2 0x349a170c63b0b55 0x15ec5524b8b87a2) (w 0x8ec5e84b9187ae 0x320e11d8d1698f3 0xd3428d8aed180d 0x2bb663b83448a37))))) (q (q (q (q (w 0x2782603c4ff0865 0x325e0358c778a66 0x2a92680c72d0db9 0x2a1451f4d1987ae) (w 0x349639286dc950b 0x349e08a83cf06a1 0x11426a0c4a50885 0xf3c0d5404d809a)) (q (w 0x8fc1a74d43822a 0xe3437e4d45879a 0x352e39486e09a93 0x353633386e514d5) (w 0x2f2e33386e51795 0xfce1f9829307ed 0xbc25581970121 0xbe05c80bf055e))) (q (q (w 0x57a0cbc6550e15 0x15422e42af826a 0x353e272888c87ef 0x582527ca4f0b41) (w 0x1c126a8c35f00a6 0x1b4c1c686411a5e 0x2ec34d86989a5f 0xfd423d809105b2)) (q (w 0x6bc2c88bed03f2 0x17c02c832f06c2 0x148428f8bff08aa 0x4d428f42d989ee) (w 0x1b945a388789aa7 0x15741cc8a62968f 0x355603e816494c7 0x28c0d84d5781f6)))) (q (q (q (w 0x356e39186dc9ab3 0x357609a8ae90a41 0x147c6afc4c908b9 0x358e27f8d618a42) (w 0x1dc0f4812b02c5 0x19a422385ca9acb 0xf5c2bd8aca9acf 0x35ae08881609ad3)) (q (w 0x35b64ad85f312c5 0x35be01c85bb0461 0x4cc290805502c1 0x35ce09981609ae3) (w 0x592382cbf10e09 0x35de0af8d7580a2 0x105c1a54d79882e 0x35ee016803902ca))) (q (q (w 0xd1c118cb8f0461 0x176458085da9afb 0x360630f86da9aff 0x360e07d807d02b5) (w 0x361630a85a90b7d 0x28e05182d7016d 0x2b0a6c3c4f70a41 0x201a6c4c6dd0e0e)) (q (w 0x2fba6c5c10d01f2 0x317451d4d8d84ae 0x1c8c6c04c5d8652 0xe8c1838b6e9b1f) (w 0x18542d48d7e8747 0x199c6c9c9631b23 0x1b3c6654d958cca 0x2ad43484ccb8b4a)))))) (q (q (q (q (q (w 0x36663338be51b2f 0x7b26cdc4f70a09 0x21d438d41ed8746 0xee61dc8b808747) (w 0x16ca6cec1431b0d 0x44a6cfc5a50bca 0xd42089c13b09ee 0xe344e14da187a2)) (q (w 0x141401b85069b47 0x1de41ef81a69b4b 0x369e525857b1102 0x2cba6d4c31d1819) (w 0x187422e4b2f80fe 0xd141968cfa9b57 0x3342124dad8696 0x15346d285071b5f))) (q (q (w 0x149c4de4db18a8a 0x10045b6871a9b67 0x212c3e2887910ce 0x10ac18f838d0fc6) (w 0x2db61e886e5085a 0x36ba6dac6651b21 0x14c44de4daf8206 0x2c0e0ec8b029b6f)) (q (w 0x339c2d84db98716 0x36dc4e24ce78dae 0xd2a6dec9d91b77 0x342124dbf844a) (w 0x2e5c42b4dc1802e 0x307c0b24b978dae 0xdbc1d7817c9b87 0x36b43628c269b8b)))) (q (q (q (w 0x7ac0af4dc7868a 0x7c40f581789b93 0x372e42b86d682f3 0x329a6e6c3b70e25) (w 0x10926e7c42d0852 0xd2c1a2822d065a 0x374e2b587109ba3 0x375606681090849)) (q (w 0x27026ebc5331379 0x15ac5618dd99b66 0x35ac1a84ddb8206 0xe2c20187c31492) (w 0x33ec1a48973063e 0x35ae2128103005a 0x14246eec4f71bb1 0x7641b783d11ad6))) (q (q (w 0x40c6ed88db02fa 0x10944e28dd7116a 0x35ae4d28db1131a 0x374451e806b12ad) (w 0x1ae29589c1020e 0xef40c78dc3116a 0x27126e1c9c5020e 0x31ea035c3bd00d6)) (q (w 0x22d40f18dd1147a 0xef40838dc300d6 0x35c1bb817f02fa 0x1ae2128db11ad6) (w 0x37540d080330a15 0x1af4379817f03ce 0xedc39284250e1e 0x27640358db10ad6))))) (q (q (q (q (w 0x2dfc40e40d79b76 0x22d40bc841c86ef 0xdbc1b989c51bae 0x1ac39280d702fa) (w 0x1ae6dd89d91b62 0x148206bc52b1381 0x22d20bcc51f0992 0x5e400b43739bae)) (q (w 0xede06980d913a2 0xedc2b380cd1585 0xcec3b88188819b 0xede6d989c48313) (w 0x33606687719382 0x28f629084c90b21 0x331a6b5c5671585 0x15ac5614cc7863e))) (q (q (w 0x36c4066806a9b87 0xe64073818880d7 0x1422066c31f0da2 0x343456141898946) (w 0x6242834dd189ee 0x343668685068313 0x25cc6558dd101ad 0x27142ae81d3019a)) (q (w 0x3360b389dd11b6 0x22d46d78dd11bb1 0x592066c9c5019a 0x141c284818f005a) (w 0xdcc2128dd51bba 0x26346d8806b019a 0x7246d340d7938a 0x57c45a41c9822a)))) (q (q (q (w 0x63c06981670392 0x3640b888ff0a0e 0x26340668dd501ae 0x271403589dd1b62) (w 0x3362fb8dce80d7 0x101a069c1dd0805 0x17bc4de40d785ea 0x59e43a85ca81b3)) (q (w 0x10b4214866714aa 0x27243678426831f 0x199c0b38be48393 0x59e372842d0852) (w 0x331a0e9c6150db5 0x17428f437387be 0x375c4e24cab8a3a 0x187c0b389d4998f))) (q (q (w 0x3fc0be837905c2 0x11544e680130312 0x14842b7854b08b2 0x22d409984f71956) (w 0x3c4e889dd198e 0xde20b3c5e300d6 0x14140be843d0b56 0x4c6b5856701fe)) (q (w 0x4cc290845908aa 0x13dc655854b001e 0xde466388b486f3 0x1ae4e8806b02ce) (w 0x4fc0b3c4550a45 0xf3c0e7840686f3 0x16ae27b8caa8a97 0x1eea0c7c5f1031d))))))))) (q (q (q (q (q (q (q (q (w 0x317c2e54cc78eee 0x27544d2866707a2 0x10b421487230e4a 0x1ae03586de9b4f) (w 0x14826d7c6550b81 0x290c3484db180b6 0x14cc45a4a438b62 0x2db63688b6c9b9f)) (q (w 0x2c82035c06b0ee1 0x1754359882916f6 0x10b42148667031e 0x2a7a0c7c3d10476) (w 0x1ca44d285d58aea 0xc7c368833a8ee3 0x375603d82829ba3 0x2b326ebc38b0675))) (q (q (w 0x376e27b8dd981fe 0x1ae0358db713b1 0x141a6eec3191ba9 0xd422a6c54d0a8a) (w 0x1af46554ddf87be 0x69c66383509bc3 0x378e18f833a998f 0x100a035c06b1389)) (q (w 0xc643534de5838e 0x37a627b8a7a9bcf 0x36a6f5c8550dad 0x4a4078832d09fe) (w 0x37be27d85069bdb 0x1c326e0c0131b81 0x27446e0470d8caa 0x37c61c98b9c9b83)))) (q (q (q (w 0x5720b3c13302cd 0xf442004df381ba 0x141435e870a9beb 0x2daa6fbc49b093e) (w 0x3344e64b6b8722 0x3682066c619137a 0x17946094df9863e 0xbec27386949bf7)) (q (w 0x37fe27e8caa9bfb 0x1b7a700c0f30849 0x12746fb4e038c3a 0x7260e489dc9bef) (w 0x1a52702c52b192d 0xe3419c4e0785ee 0x38060818e009c13 0x32b4229845908b6))) (q (q (w 0x100c3e18a4914be 0x376c46d838b03b2 0x27444de8533116a 0xedc4e084f7138a) (w 0x1b7439289a507a2 0x4441a8445b931a 0x20a42b78b7b0a3e 0x10a42f28c131b4e)) (q (w 0x1c944d283d109ee 0x304e31186de91b7 0x63c4ab88db1392 0x1c944d2845b139a) (w 0x27044c6831f0dba 0x3642e5418f876e 0x1b9433386b9104a 0xc7c216842b0852))))) (q (q (q (q (w 0x63c4ee86d1131a 0x303c2f1842681b3 0x1b9442588150dbe 0x27344ee842d0856) (w 0x63c4ee86d101b2 0x1c1206cc98d063e 0x27740e486410d9e 0x1c6d6837b0e0e)) (q (w 0x4142a884a30886 0x22d427b8a7b184e 0x27244de85330bf6 0xedc4e086dd138a) (w 0x10920c7c0d912e6 0x4146f684411ae2 0x14cc45a84f7184e 0xedc4e089c500d6))) (q (q (w 0x26f40c780d912e6 0x1ac18a89d480d7 0x63e0978bc281b3 0x1dc42b788ff1382) (w 0x1c8c4ee8a9f1496 0x334412887d0dba 0x27144c6862512ae 0x3644d2806b13aa)) (q (w 0x33607f8ac280d7 0x26f46e7806b0dbd 0x1314350406b938a 0x98431540d98d4e) (w 0x1ae0358dbc8393 0x14721dbc1031629 0x120429f842588ba 0xd8a213c1890ada)))) (q (q (q (w 0x8cc1374429878a 0x1ae627e851e88b7 0x2f0a382c10302c1 0xcc41af4771826a) (w 0x23fe128828091b7 0xb624c6c1311aa1 0x17c0b183610822 0x4c46ce89c980aa)) (q (w 0x275639186da939b 0x58a4eec53f0b21 0x14c5ba8523035e 0x18a412e872917fe) (w 0x2c5616e8359026a 0x40c07f89cd1c01 0x1b7436f84f70a12 0x27046db89d900d6))) (q (q (w 0xd724e6c9c51b66 0xe2c5604cad8d8a 0x354608283469583 0x35c6016803702c1) (w 0x369e02980551ab9 0x27226d9c47b0b21 0x1b7c36e8e0101fe 0x13dc29089cd1ae2)) (q (w 0x1ac6dd89d9026a 0x27144de85271382 0x62429f8dc09393 0x148426489c91586) (w 0x270409a84f70a3e 0x1ac4e289bd0a4e 0x273631286de9393 0xb666d382d902c5)))))) (q (q (q (q (q (w 0x36de11280f1068d 0x36a6ddc785048d 0xe3420140db82ea 0x147c22c8c0682eb) (w 0x31459f4c078a46 0xd3c6a28353078e 0x370630f86de9b7b 0x2ab26e7c2db0d01)) (q (w 0x14f423a43018602 0xf743af4aad892e 0xb341214e0187b2 0x359a705c5cb0ba2) (w 0x73c4434d678bde 0x77c59b4e0d83c2 0x383e3568350966f 0x34009801710a1))) (q (q (w 0x18145104e11918a 0xdb414d4e138be6 0x3856387870b0572 0x1bf401183bf1559) (w 0x2ab619c86ff0676 0x2b22495c92b0675 0x1c946124e178256 0x1b941cc8b06984b)) (q (w 0x38661cb86fe960f 0x1dfc0908cbf0439 0x1dfe3ce87990e76 0xbdc5908bbb1921) (w 0x8047044e1b928a 0x2d7448f4e0983fa 0x4bc09a88f31c3b 0x24b270fc20103fe)))) (q (q (q (w 0x387c4988e218a4e 0x1e3c17c82689c3f 0x387c0af4269922e 0x9a44444e1f83e2) (w 0xd4c03e807f0f72 0x59448f87ff00c6 0x7ac09681250256 0x4440fe820103fe)) (q (w 0x1ffc20b8c0c84d3 0x4c40938cdb0652 0x9a44798b5d123e 0x233c57e891b03fe) (w 0x7f410086e51c3e 0x23cc51d8e1c84d3 0x9a40af81eb0822 0x387c4678afd1236))) (q (q (w 0x24d44a689450dca 0x8040ff87250e52 0x1f0c200426983fa 0x1b447044cdb9492) (w 0x387671089349c13 0x297c5ed4e1f9262 0x388e1c988ce9c43 0x3896498852f1259)) (q (w 0x22a449881051b11 0x389e49685330a4e 0x24b409885331151 0x2e341a280cb0ffe) (w 0x389e19489351c4e 0xdd40684e299882 0x94414d87ff05c2 0x25040fd821f049e))))) (q (q (q (q (w 0x381449a40d18652 0x1ffc07882e19152 0x389c1af80d1122e 0x2d0c1a18b8d068a) (w 0xca40fd89411c52 0x13a455c8c4286eb 0x25144448c4d0cce 0xb8449a8d5b1aca)) (q (w 0x95c49e85eb03fe 0xfd44918939122e 0x34414883751a4a 0x2e341a18e2706be) (w 0x25047148b43068a 0x24f2148c32903f6 0x2ffc6c68b910cce 0x22a43ff8935038e))) (q (q (w 0xd145c680fd15a6 0x248c17b83ed11e6 0x245c114829b07c6 0x38a45a18343044a) (w 0x251419481fb1282 0x1b7a170c2911b1e 0x1e3464883758bc6 0x70417b84070f8e)) (q (w 0x23cc49182e1119e 0xa6c48b83ed07c6 0x363c1148225128a 0x38a45a183430522) (w 0xca44a081fb078a 0xb8608687fe8523 0x389c51d4ab98196 0x41c3ff42918522)))) (q (q (q (w 0x74447988cf027a 0x1f0a569c0cb038e 0xe4c56984031c42 0xa444a6810b119e) (w 0x31741e2813d11e6 0x32c17081431262 0x38940a1811285c3 0x207e40f85cc8227)) (q (w 0xb84089c1131699 0x16c55c811285c3 0x1ffc0a18e248227 0x2e1c5c683450196) (w 0x7ec089835b07ce 0xb8449183291282 0x14bc6ce89308227 0x4343ff8bff125a))) (q (q (w 0x2e1c5c482b301f2 0x3104148894103f6 0xace0898a3b0652 0x1f240858e230805) (w 0x24b40398ce30f1e 0xad462c42e18bc6 0x3d414d8acf0ffe 0x23cc467888907da)) (q (w 0x6ec0e381d103b6 0x245a444c94103f6 0x34213ac27505c2 0x64c05d40d1844a) (w 0x9d436f4193817e 0xa444a683c51112 0xd145c6834306be 0x28ec62083290566))))))) (q (q (q (q (q (q (w 0x95c56242758226 0x2f9437d893d0aba 0x20543818a5f10de 0x19042fe857b198a) (w 0x245c3948945126a 0xd145c6835f01a2 0x1b3c37283e911e6 0xf8c14d82291272)) (q (w 0x7ec51d82751246 0xd0c4a081131882 0xa444a683290566 0x11242e840d18dba) (w 0x16ca089c20303fe 0xf145ee41fb8c82 0x2f9438d857b11e6 0x199c2e6882510fa))) (q (q (w 0x309a114c20303fe 0x1f8c2da84f3086e 0x80c0fe8201102e 0x357458a8a3a84eb) (w 0x24c422286dd026a 0x9d441081130ba2 0x187c49c892d0d9e 0x178c11489450c4a)) (q (w 0x22a4194820303fe 0xa444a686e501a2 0x44e36f893d126a 0x21bc467855d0df5) (w 0x33143968703148a 0x24e436786410dba 0x178c30c8615128a 0x1b9449a81130dbe)))) (q (q (q (w 0xa444a680d11152 0x2fc437d40d18652 0x44e49c8641198a 0x24f2114c1350a41) (w 0x16ec61342919846 0x7fc67742b39aa2 0x4345ef42e183fa 0x23ce298892c9113)) (q (w 0x25063c7885d0dad 0x291636b8d0f0b99 0x301255cc1c10805 0x14c449a425584aa) (w 0x2b4e4a48ac5925a 0x369c0b140d181a2 0x2fc617b8c90962b 0x1732602ca491bd5))) (q (q (w 0xd1a611c7b9104a 0x14cc4964c5d8d8a 0x2b4a687c8a919df 0x23cc4a44d8d8dba) (w 0x2fc65f889169bd7 0x24d447983751291 0x1c8c70d892291e7 0x37ac10081ff0e4a)) (q (w 0x363449a80d1123e 0x317c2e648f391e6 0x36b4003844298bf 0x41431187070946) (w 0x24c461886df1bd2 0x23cc48b892d0a4e 0x36345628949126a 0x1c6a479c9351a1e))))) (q (q (q (q (w 0x343e1e88ac58f6e 0x325c36782751151 0x189430f89171272 0x1b7436f872d0bc6) (w 0x23cc4a686e50a1e 0x247c59087b507f2 0x24d40ff820101a2 0x24e4367811281a3)) (q (w 0x199c40f8ce28227 0x185448b893d00e6 0x178c10181ff0c46 0x2b0c08588ce84eb) (w 0x23cc4a685510aba 0x16ac2b78be4903f 0xcb441287ff10fa 0x309c15985cd1af6))) (q (q (w 0x24f44548667020a 0x207c089861504ea 0x1b9410181ff09ee 0x1b7c2f188f3129a) (w 0x248c36e8729128a 0x387c49a892d01a2 0x1b942ba871881a3 0x3460688ad28227)) (q (w 0x9d649c86411989 0x3fc19f8399119d 0x1b440fe820101ba 0x2512159c0d11236) (w 0x189449c8cc50c82 0x246c36885e30c46 0x382448d481f81a2 0x1b4413a48f381a2)))) (q (q (q (w 0x23ca13ac0d11236 0x181c36b4ad395a2 0x338e30c86de998b 0x197a56dc37b15b5) (w 0x2f4a256c4ad0576 0xf5c2014bd381ba 0x24f42fb82e09b1b 0x1ffc6ce8459125a)) (q (w 0x369407f80f71152 0x233c58685511586 0x1e2c57e891f10e6 0x2b4c3728b1d16fe) (w 0x24d4368838d1c12 0x8040ff8723129a 0x387449884f703fa 0x1742170c0d11236))) (q (q (w 0x1c0c13685b508ca 0x1e9c3d68ae30f1e 0x1b4c10181fd03fe 0x233a3ffc0d11236) (w 0x25341c580dd159a 0x1ffc7048339067a 0x24e4496893d0da6 0x1b642f1861f0c32)) (q (w 0x246c0fe820105c2 0x387449884f701a2 0xb844e6891685c3 0x1ffe31286e085c3) (w 0xc54491491f8e52 0x33bc49a42e185c2 0x16d406e89de95fb 0x20845bf8817067e)))))) (q (q (q (q (q (w 0x199c1c585cd1052 0x24e449e89230da6 0x1b74311861d0e4a 0x80c0fe820103fe) (w 0xb844a280d11236 0x13dc6ec88cf0bc6 0x2bf44548e1d1262 0xa4630a829083fb)) (q (w 0x222c3c4893915c6 0x248c17b838b1922 0x233c0fe89171a4a 0x80c10081ff1bb2) (w 0xb844a280d11236 0x22a470e893109ee 0x2532068c5e315fa 0x2fc20fec0d111e6))) (q (q (w 0x7f43d68703103e 0xb844a28ad30f16 0x7f6068894d0bc6 0x2b8c381829104e9) (w 0x80c0ff87a70f5a 0x7fe2f182e1128a 0x1b740ff82b304d1 0x3444a681fd1246)) (q (w 0x34636f8afd1152 0x1b5a0fec07f02c9 0x30145a741ff8d9a 0x34429889488403) (w 0x2f92068c935125a 0x10441b0420390ea 0x272445a426982c6 0xa4621685a684eb)))) (q (q (q (w 0xc4a159c56310ed 0x1b4c45b42e18be2 0x169e2fd8b2a8627 0x358a40fc1c71a85) (w 0x1b445834877801e 0x22d63178c949153 0x2e4245bc1d916c1 0xdc6bd48cf839e)) (q (w 0x22563698894806f 0x1cca479c6cf19f1 0x12042c9473385e6 0xcb46db458f8b1e) (w 0x245e2f58c8c8b27 0x274a48dc4fb1a79 0x1b4453149238d9a 0x24c60658bf4925b))) (q (q (w 0x169410a86d30b69 0x34407280de926b 0x3966108d6c81bf 0x2cfa256c4ad0341) (w 0xb0c1b380c50096 0xd4c135833d0672 0x2dec3c98b7f169e 0x24e6068823b063e)) (q (w 0x24e413582a10671 0x8ec18f879316fe 0xb443a4826a9273 0x245c11d85eb19ca) (w 0x12c062873a8e93 0xcf42da8353004a 0x1e2456888171492 0x1ac18f86d30f16))))) (q (q (q (q (w 0x17ac10a85a5069a 0x24e249ec0d10476 0x1ac18f8b7f152e 0x125421d4939869a) (w 0x16cc0108465128b 0x9b449c881d0b6a 0x1b4c3ce87d5127a 0x169411d85eb0ba2)) (q (w 0x18c410a831f0e92 0x1f923a4c0d1122e 0x10ea27ac6ef09ea 0x10ee24a87e70fa6) (w 0x1d2421d84f50fad 0x16cc23284950546 0x1b4c49c881d0b6a 0x18c425b834d00d6))) (q (q (w 0x9b4020826b122e 0x169411d85eb0ba2 0x86c19e404181a2 0x8f4033826c8877) (w 0xcf41bb85b480cf 0xda41a744658da6 0x2abc2e644b786ce 0xb0e16382c309eb)) (q (w 0x1bbe01c85bb0885 0x1f4e0828c270312 0xac4ac807b0865 0x172a3ebc2050d8a) (w 0x245e2d287e58892 0x5f249eca1519fd 0x5f60db81b903c6 0x6e608c832706a5)))) (q (q (q (w 0x57a4a4c1011aa9 0x35424a6c12901e2 0x109a118c1050462 0x311413e8b87049a) (w 0x34340f58413090e 0x2c0b28da502c2 0xec4194807f000e 0x414111834b075e)) (q (w 0x142a213c8890d8a 0x11e4242842f0ada 0x285c2ff89ec8a17 0x1f5c285488997c2) (w 0x9f23ebc205020a 0x2d2c04b49598496 0x164e2c9891a9393 0x274e0828d7710a6))) (q (q (w 0xd2c36287d30619 0x14b629689e2861b 0x58409989df93e6 0x164c429810500f6) (w 0x105c36e4a63884e 0x2a5c1868344952f 0x5840998a63141a 0x7ac2c9885300f6)) (q (w 0x109c0828a0913a6 0xd143628d3a861b 0x274e0828dbf0b27 0x27bc27b852713fd) (w 0x9ec0b28a970fa6 0x109c18689d3020a 0xa0c6ea87d68fa7 0x8941d783b1084e)))))))) (q (q (q (q (q (q (q (w 0x104c13c81648faf 0x89448d87d684f3 0x276a13cc10504f2 0x105c02d86e11236) (w 0x9e4139816502c2 0x274c08282250fa6 0x256414d47d3884e 0x142c243807b0602)) (q (w 0x824362832d1a1a 0xebc3e983470603 0x274c1d683b10742 0xc023e9c427020a) (w 0xeb41d883a1075e 0x109c082834b068e 0x246c219850a8603 0x81421383b10a17))) (q (q (w 0x58402d8ad9044a 0x1f5e082830104e6 0xd146d68c3118d9 0x5840f5805b0fae) (w 0xc04082827302ca 0x1f5e1ef8a7084e7 0x89421381050b25 0x14c44f045938602)) (q (w 0xc3409989598a52 0x9e413d81610fa6 0x41418082730b26 0x164c1d883af0a16) (w 0x109c1808205044a 0x75c4664273820a 0x73444241d7910e 0x27b20ebc1d70386)))) (q (q (q (w 0x2c7a13cc4e909ca 0x205c44a427b863e 0x7760ee84008603 0xd441a780490245) (w 0x3e44eb891a8247 0x16c02f8522861b 0x14402a8522884f 0x164e53c86d68a17)) (q (w 0x2f9c38f47d39482 0x1254322875e912b 0x125606885b50b66 0x274e1ef811f06a9) (w 0x3442be85810ebd 0x256068809493af 0x30220b6c0d102d9 0x3446014a6381a2))) (q (q (w 0x250e068894294e3 0x1cc253cc0d118fd 0x344002473181a2 0xefe06883be800b) (w 0x1cea39ac0d10e69 0x3443ce473b81a2 0x1e7e068879e8f3b 0x1ce23ccc0d10f31)) (q (w 0x3443ca473981a2 0xa2e068828a8f2b 0x1d7a54bc0d119e9 0x344689475f81a2) (w 0xbfe06882fe955f 0x36f2569c0d11941 0x3447004afd81a2 0x24ae068892a960f))))) (q (q (q (q (w 0x1dfa556c0d11559 0xf5c6f240d181a2 0x2c76299895a8eff 0x201a58fc52b12b9) (w 0x304c50b4b2b81ee 0x93c1414b3f9466 0x110c4ed862100f6 0x141c2828da501e6)) (q (w 0x13242c8847b0ac6 0x13dc09a85210a3e 0x28cc4f7852713fe 0xa0c30b89ce9697) (w 0x20412885510916 0x228451185a10ebe 0x35a4347866d0e5e 0x2d2c34282f305f6))) (q (q (w 0xfe44648a371342 0x28fc31881cf0346 0x1c7437686e3190a 0x1c7c16382e704ea) (w 0x2842347c57b07ae 0x16824e7c61d0c46 0x376c4734b4b8ab6 0x28d46b48a2496c3)) (q (w 0x1d7c21c85b09723 0x1ffe39187fe97c3 0x168434b84970ebd 0x27bc50c84e30432) (w 0x19bc3368a230c2e 0x21142f1863107fe 0x10143e5880d0f92 0x16c424b85a097cf)))) (q (q (q (w 0x8643af843909b6 0x27bc50c86710ce6 0x28cc30d86211446 0x1f2c40b880d17ce) (w 0x178c31884050f8a 0x58c6ed81f897cf 0x68c29389ff026a 0x26fc1af4bf1815a)) (q (w 0x94447f8a5300fe 0x2bac0e78b6491ff 0xf5c2bd871d0d52 0x22845f889ee937f) (w 0x288c3338a330636 0x232433288ff050a 0xc6c3478be68637 0x321438f83f9069a))) (q (q (w 0x1c7437686af0d52 0x100c3e5880d041a 0x28fc51b8275039e 0x2f9a18dc3d70af6) (w 0x8cc140827d05ce 0x1c7c18d89a116b2 0x1bb435786a9190a 0x2924106857b0e3a)) (q (w 0x73c1eb84030f86 0x2b0c4ff431b84ea 0x13942d085270aa2 0xc6c04088a113de) (w 0x203406e857b1192 0xf5c4df84030f96 0x1e1c122431b839e 0xb342e4868f8e76)))))) (q (q (q (q (q (w 0x2d9c5ac80c50236 0x7e247fca490af6 0x4d40b0815f0102 0x14c44c889591bb6) (w 0x23fc4f885311172 0x9d418d86d70a62 0x28fc38f81a307f2 0x3742bd871d0d52)) (q (w 0x2b743e1802304c2 0xf5c4df84030f8e 0x13dc4ff431b839e 0x28dc477852b159a) (w 0xc6c529c0e70a6a 0x3741eb857b147e 0x10c1df431b937e 0x61407181a70352))) (q (q (w 0x1eac19c4be781d6 0x2bac38e86a90636 0x73c68f83d70af6 0x13244ee431b87ae) (w 0x2f0c28387ab8a42 0x4d45fac4f717e3 0x23fc4ae89531807 0x25ac45686d70a52)) (q (w 0x23fe13a80dd0346 0x278409a8bf513c1 0x14c44c888b90a62 0x1b5c2948267169e) (w 0x2fd629389ee84cf 0x2d9c062811b14a1 0x2fd44ff8c031342 0x85410782671192)))) (q (q (q (w 0x2bac0d1827511fe 0x1bb4354871f0c62 0x3741eb857b0e3a 0x1f1c56e87c31492) (w 0x2b4419c8a530046 0x73c18d84030f8a 0x1c743548a3f15d6 0x26fc06e83d70af6)) (q (w 0xc6e56189e084cf 0xc6a47fcc1311c9 0x2c744f888ff0ad6 0x1dbc1458219041e) (w 0x69c0d5816f05a6 0x39c2958533029a 0x73c2bd83d701c2 0x2e4218dc0dd0c62))) (q (q (w 0x1c7c3328d911b82 0x34023b7c57b07ae 0x286c10a896d139a 0x90a3b7c3f90ede) (w 0x12c47fc73b0f0e 0x11447f4a53818a 0x294c0d381ab018e 0x13945a548ff8b92)) (q (w 0x200404c816f0a72 0xefc3a9876d0fce 0x1fb43fe48018e6a 0x3182529c5390c22) (w 0x141c49989f50882 0x16842a88ac30a1a 0x11c2e88a5308de 0x6ac06388010076))))) (q (q (q (q (w 0x2d2e36a80dd034e 0x2e464ae89cd13f9 0x13dc5e185631479 0x2d2c0888b911586) (w 0x199c338867311fe 0x374318857b0346 0x13dc51e8bc291ff 0x1fbc26d85389697)) (q (w 0x19d441b883d0f36 0x2d2c08881ab05a6 0x15442b185a10966 0x18c40d18b911586) (w 0x1fac3f347ef8daa 0x20f627184df0a72 0x25744e7c9cf0dbd 0x20f42d085511586))) (q (q (w 0x15ec47f87ef0cda 0x1fbe36a80dd0c62 0x35a44e78d9512c1 0x23fe2bd83d70e3e) (w 0x273e4e78d9312c1 0x23fc4ad87ff167d 0x1c7c0e787ef0a4e 0x1c7437686af190a)) (q (w 0x1fbe36a83d70af6 0x31e06280c7034d 0x3b40b7876b0eb1 0x86410787ee82df) (w 0x1c7437686310e72 0x73c0d582d30046 0x1dae2bd83d70e3e 0x174410c820f139d)))) (q (q (q (w 0x136c233804502da 0x199429c880108de 0x12f416986d50c62 0x1f9c2708098808b) (w 0x146402387350ea6 0x16843b587f7008a 0xb4c25e816f030a 0x1ac420a81a70356)) (q (w 0x1fc401186af0c62 0x1dbc0e780c715c6 0x1c7c64287750636 0x15ec51f871d0dda) (w 0x1844705404587ae 0x1e6433a8219041e 0x9ba023c8390c62 0x1dec04cc21d0c1a))) (q (q (w 0x183c2d842d39056 0xb341698415842a 0x11c1438673058e 0x1f9c24884e100ea) (w 0x18c42598ce9190e 0x11e41587d10e96 0x1f9c169c4bd0351 0x11c2d0855b030a)) (q (w 0x1cd439d83bf0f0e 0x271c2938515023a 0x321438f863115d6 0x1c7437686af0d52) (w 0x73c063875901da 0x11e01183d70af6 0x6145f382d308e9 0x273a169c6310ab6))))))) (q (q (q (q (q (q (w 0xb1c3288d170b62 0x12c0248675050e 0x1f9c3cd8735106e 0x11bc26d846b08e2) (w 0xb4c2d084b3107a 0x1fdc07680470a72 0x1aa431886650eb2 0xc6c01186d50d5e)) (q (w 0x28fc642871d0dda 0x15ec0e780c70e3e 0x105404c404787ae 0x2661438673058e) (w 0x8641078a530095 0x1fb404c87990cea 0x1fe43fe87eb0efa 0x124426d848d0a72))) (q (q (w 0x1684259883d0f2e 0x10c0d4816f030a 0x1cc408e8049007a 0x18c402280470fd2) (w 0x8c36a86af0d52 0xc6c0e780c715c6 0x1c7c64287751492 0x15ec51f871d0dda)) (q (w 0x203418d827507ae 0x1f2c3ba88170f1a 0x100c3e187c50f8e 0x321451f871f039e) (w 0xf5c2bd871d0dda 0x73c5b18267137e 0x15ec38e86a915d6 0x112c2e8403d87ae)))) (q (q (q (w 0x27d410a895c8087 0x11e040827c808b 0xf4025cd1b1101 0x317a01ec1cf07ae) (w 0x2662d286670bca 0x1e02063c7310e95 0xb1208ec21d0e76 0x1cec39a879d0eda)) (q (w 0x1e643c2824282df 0x6a62718894830b 0x214a10ec4e30d29 0x282400b800d0026) (w 0xf745628b4e8487 0x147a133c23f0ce6 0xcf2162c4ff0276 0x1afc38542d3842a))) (q (q (w 0xaec15c81a08637 0x1b1409a835c8577 0x301c22e8522877f 0xcec011811c882b) (w 0x12c4348411d8672 0x215452f866d0e32 0x30fa237c85d108a 0x2aa451c448d8202)) (q (w 0x9c2248c3cf06a2 0x35dc6e344b1842a 0x17c2ec44b3820a 0x4d41af44bd8bb6) (w 0x49c079815e89b7 0x58c06581648c1b 0x184611d8b4e8c1f 0x297c328c6e514a9))))) (q (q (q (q (w 0x1d2e3948d808d63 0x120c23e85310485 0x1d4e4f58a2d090e 0x1fea3b5c94104e1) (w 0x1db630781630266 0x10962d584f70849 0x1d7a3b7cd310ba5 0x149c4f547758c92)) (q (w 0x120c23e82430ef7 0x40c3b6477d890e 0x11146fd478182ca 0xf6415487488f0b) (w 0x2b4418f86110672 0x16cc3c48ae31492 0x169410a878b102e 0x1f4613587878bd6))) (q (q (w 0x90c3f4c53313d5 0x374c47547ed9c22 0x11f43f647ef9462 0x110a3f6c4870906) (w 0x37449147f1805a 0x17402c817c8fef 0x15c0be47f9801e 0x10c202bc00f00b6)) (q (w 0x16c605417d81e6 0x4a407981608ffb 0x28fc36485929003 0x20e609a81629057) (w 0x15d408f81cf1715 0x23fe1948230907b 0x2dec52f8aeb069d 0x147a4a0c86110aa)))) (q (q (q (w 0xe343f749bf95d2 0x18dc31e837b0716 0xa9415485b28c6f 0x4146b987fa8fdf) (w 0x4d41b049c79002 0x28b60a08360939f 0x28e61be83890f3d 0xf0a529ca8f0801)) (q (w 0x2b161a1834701fa 0x8ec10a86d30fa1 0x337c59047d18bd6 0x2b8c4308b7b0476) (w 0x31c03a4b3f90aa 0x2d2e07787fa818f 0x26725c5c6cb0dad 0xf5c1e8890f145a))) (q (q (w 0x1aa459e4b91878a 0x25064a086d70d5a 0x5725f3c07304e1 0x3672601c52107ee) (w 0x96e12e825b00be 0x1172604c05f1b61 0x19ac3af4c0b80be 0x367c572874898c3)) (q (w 0x270c1cb8385042a 0x9ea3a4c6d10c82 0x31408e4ae58476 0xc7c308833b06a2) (w 0x2d645b580970482 0x2dec37286d1071a 0x21e4526888116fe 0x29c25b5c3d10ca2)))))) (q (q (q (q (q (w 0x1dc3b64c6d8aa6 0x7d44a689490ff6 0x30cc2a88de88edb 0x1db63b6889d05f2) (w 0x3fc3c087f10a11 0xe6427b88eb03e2 0x27ec3b689831386 0x1b7c2f1847d0ef6)) (q (w 0x28c432086cf0b5a 0x11f64f584e31a4a 0x1fb23b6c4430a09 0x18644b38a2908fa) (w 0x109223ec6df0c3a 0x27ac2718d990ade 0x287c36f85e30906 0x1dec4fd86410dca))) (q (q (w 0x11f436e87291452 0x11f65048d251462 0x8ec2e98c7306a5 0x26741f48a2c8ef7) (w 0x21ec5bd88230ef6 0x164418e8be51102 0x96c21286c70ade 0x120c14a863d09ee)) (q (w 0x188c4b3863b090e 0x199c29389fb0dca 0x27ac504861f1452 0x11f450a8615143e) (w 0x1b7c2f18d251462 0xf1469a8b3c88fb 0xdec1c284190f3a 0x1a4c1fd8a548fdb)))) (q (q (q (w 0x293441f887d012e 0x19044108ae3104a 0x15b21fdc6e50cce 0x1fc6282850901fe) (w 0x1c16c89c70665 0x148443b8dab00aa 0x376c3638591025e 0x14cc46284f7084a)) (q (w 0x18f4504852713f6 0x18ec24384830532 0x1b744f5861d08fa 0x1a4216cc6df12ce) (w 0x205c42285b108c2 0x2e44328887910fa 0x245c62189fb0466 0x1b3c32083fb1bf6))) (q (q (w 0x169433382d91462 0x287c50a89eb1452 0x259c30e86230c4a 0x11f44da86df0bc6) (w 0xcce29389fa85b3 0x2d8a3fdc0ff02bd 0x96c3638b91063a 0x260c1c6821509ee)) (q (w 0xa5431e81df192e 0x98423e89b50c76 0x1b3c504861905b2 0x285436e87231462) (w 0x27ec36f8a290c3e 0xfc43fc49678efa 0x148c362845d17fe 0x15ec487812f0a3e))))) (q (q (q (w 0x120c14c82950ade 0xd844ce4299890e 0x17443c0823b035e 0x208c222845d00aa) (w 0x1c74097887b0a42 0x96c2128b910b22 0x259c462829909ee 0x28c4372877d13f6)) (q (w 0x169436e87231412 0x186430f8a1f142a 0x121c24182951452 0x11f44da86df0bc6) (w 0x1d7a14cc2d904c2 0x1bb41f8c6450c86 0x211454e8c850d2e 0x19b43e187c914be))) (q (q (w 0xf4455284070cde 0x2d8a241c9d10c5a 0x85436986371722 0xca429089831602) (w 0x18a4241899d026a 0x98436f85e3142a 0x26d416c82f70d0a 0x231414c84e308fa)) (q (w 0x13dc363831d0fd2 0x149c4fd863b0c7a 0x2e440d4448393d6 0x185450f825b0cce) (w 0x1b7c2f182950906 0x26d416c82f704c2 0x149c4fd829908fa 0x25b93d6)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1805979735667294212),(6,1053962173398220933),(9,1053962173398220935),(11,1053962173398220947),(12,702641815212294172),(23,66800826099900788803485832),(24,125355601207437),(27,9482513769128321556613),(30,436884902009806879),(32,59488956659663841706005026728650768388),(33,108202698242201285311119367),(34,8412679160296561352741),(35,6494015113553259995281),(37,1724914395572043808),(38,12027664488512367419431),(43,549711270910478348705445650567),(51,89464348038143194538647559),(53,1491011),(55,756683907134595081),(74,389300641935207681905832873525591345864708),(75,14020088513050473963580),(76,4169428086951623770150),(80,38884340957047103400135936313234882695),(81,52896666541324006669254792),(82,1080989261941514281),(94,72845418376549429549342860),(99,178283313818643190094904737796),(102,120960708747417),(104,28317776298909169624835092882556359134184931999748),(105,19647332235249081641074710),(107,11806208975237504303121),(108,9445818463007429746864),(109,66196437058138960729112723),(111,14942159953224739758086),(114,126455112474729),(137,1720443784515035223),(142,419247151880939454853230208444748456411142),(145,6288235297788053268561628361850898),(168,8892384591956164354210),(179,999917328669024391),(180,2535603290470878943056945564057636),(182,2150128559605231334346751075393563),(183,1753254225954763819422961832527388271059811970501207703556),(186,11806479192865823432736),(187,837758051981418645),(188,118211594543254),(190,7342533808598675406980),(194,262460819745340580137078677510),(196,14094540948),(198,1396183508611162134),(199,122060220391577),(201,62870636581021727692275848),(203,9445872513900143747292),(212,279807698175895012606894129200),(217,549703412597448901392638066830),(220,1396163716931960851),(223,70428452356703584127434902),(228,1117020816129425449),(233,140754200355045),(235,711654512695975969),(238,19647332235249081641205782),(246,77379886400846562447302801),(253,881451091183207301929778298916),(254,761196308224704645),(255,206716307046453),(256,36574286156376082949251110),(257,1616859344019447902),(267,105559626350617),(270,111225344864159682557190192),(276,968389381894627481),(279,810742502202318980),(280,8412530547011920011396),(289,119860593524832),(290,10847144907794660253702),(291,10847144912193109417990),(298,8781695141208258961583),(300,70126220951332925597876358),(301,1121525506341847072),(302,1035923583082487942),(303,1035927981531652230),(306,12617949347),(307,549495783079452719),(308,77680605177702377904586888),(313,106115020169369),(314,548888),(316,131947905556497),(317,4612122903329062166566),(325,1806001728584532012),(328,222108194734179),(341,1026918033095172228),(343,968374535937269908),(344,1153060604975915181),(345,140754468872411),(349,8744747577974843482260),(353,886458763716739078921877053478),(354,122060220588179),(357,1396146124410445839),(361,93091568209844249846685716),(362,128452426897000134244352014),(367,113260906135695),(368,13208377720165559099433),(383,277330607695589446404865884176),(384,1032535084037082625523725967380),(387,8633945523490613641361),(390,12148088979),(393,107598382910851808959569961),(394,16712081601),(397,1153060608667254963),(409,129206978355273),(411,1387141674136010772),(416,756688860037414952),(437,126035017979635242799349786),(440,100617461989509),(441,1396146124611641369),(442,2039913),(443,2924853),(444,999917328669073543),(465,197370525368382),(466,9335106449725394895010),(469,9335106447525364908189),(473,8633945525139679756445),(475,125908175495301),(476,1031424932129906845),(479,968389931113570457),(498,8633945526239057166495),(504,2292182188181463838263381710028846),(505,105565935550622),(507,126457663250569),(509,108505704505395335228334145),(511,279805582186631672750512930848),(522,67103316016394208050987140),(530,126458737123534),(531,122060220457095),(532,824256599484973119),(535,887298196832829572),(536,896305396087570564),(537,950348591616016516),(538,124804368744580),(541,93091568209844249846513669),(545,125358017388676),(552,12027664488512367419398),(557,10921224649951651635208),(558,126457663250566),(559,126458200121478),(562,257522057164172478927826354196),(567,13909394532861196697679),(570,15053020595190753755202),(572,923326993851793540),(574,16712032449),(575,932334193106534532),(578,986377388634980484),(580,119860593524899),(582,1031423832416788613),(584,19647258425752038611853334),(586,32519705027659348935003224510071125509804759826468),(592,72543150028157623897014408),(598,594282856124500891624589729940),(600,89464348029142593159110664),(601,103366241026201),(603,1396149423549374502),(606,1071984270166999175),(607,129661352860747545828704270),(621,968374537145335961),(634,886458763938104537795170590758),(645,122060220211335),(653,69521167678161807717236870),(662,8120959063),(677,11806353092075787255839),(678,14698111124),(711,14967029918),(713,210564597842024),(723,111225787599526599590420497),(725,14899929223),(746,14093875475599671697463),(774,100616052613267),(775,87971199082632),(776,11437445230550093045801),(796,131957435981998),(807,13429734148748914294828),(808,1720443784716410942),(809,13429788191944442740780),(814,9335097462319832473764),(815,1080994217999302828),(816,1135039063399170220),(817,1135037413527748780),(826,13503521126143398363182),(831,131957436235982),(832,131957436039342),(833,131407076188334),(839,252559716987521837668862312452),(844,131955422757063),(856,1860055373164896318),(860,122060489285782),(887,128106796458149),(890,138555311210682),(896,1711436585126035516),(897,3481957),(898,84122706968709),(902,9445872508951535780027),(912,309519165813135867924619509791),(920,1751936540138848260),(921,37783212016539602115731488),(922,1787965337157812228),(923,1080989263283986504),(924,1751958533056086060),(925,1823994134176776196),(926,3318039),(927,7748447747163028619411),(928,70728912771027388083650708),(929,126035128903311657187844116),(930,3514653),(931,11843318661460032880688),(932,37783101291044110716018729),(933,136905372770497),(934,3318025),(937,2031851),(938,3481873),(939,3514641),(943,262470492037476332793191841836),(945,3449113),(947,3514649),(948,3547417),(949,36574286156368385428193288),(950,1026941675414061188),(951,886432171444096440866301599782),(952,122060220588185),(953,824256599686299783),(954,20771479616327491572077834781940203566),(955,3514655),(956,3547423),(957,59489240890729806887272203039627690025),(959,1441187618913247257),(962,1612398075589746789),(963,89767022214937607485693993),(966,3449129),(967,3481897),(969,3547433),(970,1769972931565568044),(971,14352044320389790793794),(972,1783483730447679532),(973,14499618272979467206722),(974,1819512527466643500),(975,1842030525603495980),(976,14794766178158820032578),(977,881448370804924729784841445381),(980,125908846542981),(981,8228243270603703042198),(984,115154169283443240294711316),(985,2924855),(987,3137847),(990,3449189),(991,14942340130748496445506),(998,3547457),(999,37783433390988083551780924),(1000,3800484172986658979881),(1001,37783396497497737109364767),(1002,3318085),(1003,272376128562311576242564104223),(1005,3252551),(1006,3318087),(1007,3449161),(1008,3514697),(1009,15385134060406556999730),(1010,108202919607636519910301769),(1011,14610298737421724516418),(1012,15771377689),(1013,3252569),(1014,9692924076035438157297710836407643538693910505767021798850598),(1015,107598678058756990325727277),(1016,9298140913330793513113),(1018,3449175),(1019,5497674726698989838389),(1021,87971467567254),(1022,91819959591047),(1023,139104932995241),(1024,118207768846472),(1026,12950091770787864870978),(1027,756685010740740136),(1030,3514721),(1031,1026900988382969956),(1033,80273342496840),(1035,3416421),(1036,3137845),(1037,87971199107205),(1039,86441664383096057816621070),(1041,3449191),(1042,3481959),(1045,563016480854884414),(1046,864771401797632064),(1050,1134987379439861884),(1052,968374535937269896),(1053,1080944183911415920),(1054,3579060199205053530143),(1057,279807093712985176152765308945),(1058,3481969),(1059,963850593599782998),(1061,15237560107816880586802),(1062,819735405523927094),(1063,1035908187637710950),(1064,684627416702812184),(1065,80273342496864),(1068,3121529),(1069,118209782243481),(1073,810728206269186100),(1074,657604719426961424),(1076,137454121574547),(1077,8634116662475879710870),(1082,3137895),(1083,126458266828947),(1092,131956697145449),(1093,279804976653788186214161260582),(1098,34156213156235533949059120),(1108,1711436584387518493),(1114,307042076661112988414421516332),(1115,37783433390982034291671069),(1127,495449289687171103),(1133,100616455241875),(1134,7221300425026880611667086758289449),(1145,940942028867007175288410374204),(1146,711649014467035166),(1151,8412539555860442194052),(1152,968358042658701342),(1163,108202919607636520111628361),(1165,15302303891),(1167,136905372475561),(1168,1134992872366907445),(1169,4464580473187998277652),(1171,125352446599209),(1173,419247152002633912475140212974032112369668),(1174,4612122919272450531357),(1176,118210788761747),(1178,107598235332395619655786537),(1180,4828598639107266825844091419660092787478790153),(1182,1026940575633997924),(1184,4464580491880165728294),(1185,419247152002633912475140212974033521770502),(1186,1459226207484157956),(1188,815239503753126021),(1190,968373436425642131),(1196,14362288225),(1210,126034354072493372836585513),(1222,824256598612541575),(1223,1117012568181407864),(1235,7268841412844082880644),(1247,999917327058518166),(1249,4612194980714644938793),(1252,63145550647122476797166260155119534116),(1253,1724912745834758166),(1254,16712081577),(1255,968378385771577497),(1257,1396163716931960863),(1258,139104932995304),(1259,262472003526792244406432153644),(1261,1116972980930379896),(1262,122610379243678),(1263,14362288224),(1308,15089914069593136472110),(1309,104465887043734),(1310,8228229759804820930710),(1311,210015110283326),(1312,1720443783440949279),(1313,2353039321721917269672125079879748),(1314,36574286183420773679251494),(1315,886458763716739087168616841238),(1316,3383607),(1317,1720443783642275871),(1318,3416445),(1319,14056855885013754445856),(1320,3456759802112509794809503356636015011421011972),(1321,1391648023146627120),(1322,1720442135448969278),(1323,36574286156377732686512160),(1324,1589822349669490710),(1325,1153060608667254932),(1326,1396149973036736534),(1327,3383679),(1328,3137917),(1329,20771479608898944531284343423091736617),(1330,37783211921961261162004511),(1331,689133764974657566),(1332,3121521),(1333,2535603292889062664220725840937040),(1334,93091568025196665124397081),(1335,981885336094474395),(1336,33551491928950896100589612),(1337,1157562001754161216),(1338,869282149525799048),(1339,13208364209916567396422),(1340,2150190453584585897409895756611588),(1341,120960373399705),(1342,3121473),(1343,7674552683927042113669),(1344,869283249036984350),(1345,5645379301272462032926),(1346,194072191680574),(1347,176479804309566),(1348,2548021),(1349,8597047495454515265576),(1350,37783101322570959992520752),(1351,2629941),(1352,15827743316089871400992),(1353,14130642861308592652320),(1354,210015110414430),(1355,63472786966907651102848931733105393708),(1356,210015110414398),(1357,1873533183140954144),(1358,1720442134173589559),(1359,1720443783441031223),(1360,3137857),(1361,1855518784765689888),(1362,4058707070319363227680),(1363,7121168378863580069916),(1364,2629943),(1365,84122639171612),(1366,284377893859581743626061815833913518716677039432286214),(1367,14905446628855839596585),(1368,11363739315200122454036),(1369,84122639335476),(1370,3137905),(1371,3023207),(1372,11806208975238779363357),(1373,103366241001619),(1374,12617949331),(1375,100617260548159),(1376,299616552193046381218226233373),(1377,14765711508),(1378,623979815102177205570130706585),(1379,309514329740872984489537830943),(1380,5866771764703841648776),(1381,1720437186975481918),(1382,139102315061396),(1383,1053947328648847525),(1384,3416373),(1385,307041168527758110209454997532),(1386,279804976653788186213557207060),(1387,725165861937872926),(1388,869294244422164616),(1389,1153060607592603709),(1390,3449209),(1391,756688860038086696),(1392,299616552193046385068060434461),(1393,3383655),(1394,37782732329121247551463465),(1395,210013029883966),(1396,116010759012502),(1397,210013029646387),(1398,103366241173637),(1399,9445872482559699689625),(1400,1040445326731427912),(1401,1400655222401368096),(1402,3121461),(1403,4612122896731656658969),(1404,4612122897831369613337),(1405,107601666485341776270606372),(1406,3456759802610970310560007358970267057571020804),(1407,309521886338902304169849552916),(1408,136904701436071),(1409,11806353092076122857501),(1410,35061247115800046077214740),(1411,262470492037476332793527459884),(1412,77682671352606235182931997),(1413,7895855029177391915049),(1414,1711436585662906428),(1415,84122571907081),(1416,106389051217826614903808017),(1417,1711436585663037500),(1418,7932924198398115102855),(1419,824246703410585748),(1420,309520072064607569498224345126),(1421,1860055372090761247),(1422,92365486620697),(1423,963862685743906841),(1424,1396151622304153638),(1425,2398346975799809458208),(1426,2398346975800010784800),(1427,37783211921949166332772384),(1428,2531625),(1429,6198813155830516449320),(1430,84121766518805),(1431,761196308493181061),(1432,2629929),(1433,4612122896731656716317),(1434,1134993975838253151),(1435,711652310518341665),(1436,2271904730338006202848682145497134),(1437,1441205211434975263),(1438,4501428926438655279142),(1439,113945095885355380191453225),(1440,623994323983129723818510745733),(1441,9335106447525834768546),(1442,9482765972356721836180),(1443,1724947384545017916),(1444,11363716799950899028004),(1445,8670676863907626270852),(1446,100617461989524),(1447,1396149973036736550),(1448,89464348029142593159110694),(1449,89464680070542517336350758),(1450,1080990366486618164),(1451,1711436585663037532),(1452,1396151622304178214),(1453,4501428922590028939295),(1454,4612122897831168360479),(1455,107598124629397786098835497),(1456,9335088447419096809500),(1457,287221736446443471758726299680),(1458,287221736446443471758726266900),(1459,1860038327513047062),(1460,309521886338974364513270726688),(1461,37783101291024869933637685),(1462,4612194962023282827317),(1463,77379886400854259230040221),(1464,117658348167263),(1465,114852565098911131373248581),(1466,68915856092016416312770710),(1467,103366375415972),(1468,15975348768584749072392),(1469,3547447),(1470,1950092727203282982),(1471,3547445),(1472,1031427681043259565),(1473,107598936367221066481573956),(1474,869294244891959444),(1475,8633945525140149616802),(1476,8633927506343123763357),(1477,206716307046501),(1478,103366375415941),(1479,99517749108884),(1481,79172421296209),(1482,594273486063756988932653416584),(1483,4612231017760954220604),(1484,864776896871931929),(1485,1040449725516660871),(1486,37783211921949166198513696),(1487,1396146124611698710),(1488,14093623317),(1489,810710061843882036),(1490,1044961022799282309),(1491,1080950779504222263),(1492,37782326356633689086279712),(1493,19647332235249081842450464),(1494,118211593625623),(1495,66497856775239681491239059),(1496,62870636653085369849487502),(1497,14020088509750529458227),(1498,15790975927630359339028),(1499,62870046267194771252543621),(1500,13154549853),(1501,2548009),(1502,4612122897831369687071),(1503,11437274089915827929119),(1504,114852565098911132782731356),(1505,14899929238),(1506,114852565098911132782338093),(1507,11806208974137992675345),(1508,7084252354570109820981),(1509,37783101313563761341874224),(1510,36876406948852788856479785),(1511,1445689568937689110),(1512,19647332212727234408218646),(1513,14764515349),(1514,3002106140506260349597222644973585),(1515,14430011540),(1516,3137893),(1517,1720443782971269151),(1518,855784546461016217),(1519,815249400431542405),(1520,266401423530833523479219857332663364526229284976967724),(1521,5213094309532466471032427897823368),(1522,1720442135448969310),(1523,89464347903039054343864345),(1524,633898146528692006745246269599),(1525,968374536138596406),(1526,105565935476894),(1527,1121523316177813670),(1528,968389379210002580),(1529,13171538285660035973180),(1530,136347495702615),(1531,118210789040275),(1532,9150553435095270719608),(1533,126035128867289459990429732),(1534,1040449725516734599),(1535,109413689344135),(1536,13208332683068834390054),(1537,569517405582639553224186708116),(1538,170982179242088),(1539,8523395679379461947524),(1540,118211594215559),(1541,126457663250599),(1542,815249399827603589),(1543,16711999717),(1544,13171484235866900856880),(1545,16711983273),(1546,13577312604388730921008),(1547,13208422760010325221446),(1548,140754200436967),(1549,34155954856778656981172262),(1550,1040435979809603759),(1551,103366240837765),(1552,126451958226985),(1553,11474370266987869519910),(1554,76473745438468247414636692),(1555,115461875736729),(1556,37783101295548812472483888),(1557,2535603292889062655211326757535792),(1558,124807187701924),(1559,124806717800596),(1560,118210654806169),(1561,309520072839564499569741529136),(1562,1085494519158849702),(1563,1040432131183132807),(1564,7895855044022208176169),(1565,8634103167071704154309),(1566,9298023808193663434908),(1567,1031423832416747653),(1568,100617462079638),(1569,13208364209916567396390),(1570,963870386419851397),(1571,279805582186631672750512873504),(1572,100616455241791),(1573,100615380787239),(1574,1080943079768596521),(1575,14130498728526183006240),(1576,810733703222796349),(1577,138553766912117),(1578,70729244821438359672111252),(1579,8855121781692070961176),(1580,6494006103054195196039),(1581,1080943080238358569),(1582,116010624778388),(1583,33249297426094277888819238),(1584,18777597050402363529304283675741339692),(1585,1071984270167023814),(1586,115458654150789),(1587,9298194926832661831741),(1588,1134992872836702269),(1589,131949516365865),(1590,2535576054278599099717986134999084),(1591,1720443782971244575),(1592,819741998432395327),(1594,136347495702553),(1595,117654254436377),(1596,255035295425001063863829135382),(1597,564567155771003225575670390932),(1598,1080994217999302821),(1600,1026924081684324520),(1601,2109625634075198725154377962881032),(1602,210013231210558),(1604,111225344864159682825683021),(1605,138003139313814),(1607,11806425149670160670752),(1609,968373436358566035),(1611,8412530502476195242009),(1612,869295345343127702),(1613,968380035039117471),(1614,968380035039142047),(1615,1117018059497611305),(1617,125358017388709),(1618,14094442994032161505342),(1619,108202698242201285109932073),(1620,1720435537305067551),(1621,122060220809351),(1622,116011228913814),(1623,120960373399709),(1624,139102315258013),(1625,120960373399685),(1626,9150589481488032718968),(1627,74961333861926786544353400),(1628,16643792921),(1629,981897982156210240),(1630,1720545485649223727),(1631,11437229051169969717255),(1632,435807185773826451725500874887),(1633,1720442134173540383),(1634,1693419988130340905),(1635,232751467765222564116929134614),(1636,240188780772685948737334542358),(1637,107599010140684363347304516),(1638,1711506404651393084),(1639,1711436585461653564),(1640,968387732626989206),(1641,1711436585461653596),(1642,9150580475938179620984),(1643,74961333834901890245099640),(1644,210014908588079),(1645,1400655222401368112),(1646,13134604256868827963428),(1648,11437229051170506792998),(1649,16712081639),(1651,36574286174413574290292804),(1652,1459210814321369092),(1653,107598678076773038438522948),(1654,89464347758918367367462917),(1656,25636462686),(1657,210013029646395),(1659,8634103167071972606100),(1661,108312969494662),(1662,11806479192865621934111),(1664,138555177173184),(1665,210019539697758),(1666,7932955736241568268447),(1667,118207567093831),(1668,118203875909655),(1669,210014103388219),(1670,1135026966958932116),(1671,1400686561704026167),(1672,2271899778577775274351287710793772),(1674,981902380337037398),(1675,257511175503540295367743766536),(1676,4058707070318423572511),(1678,4501428928088392564768),(1680,2941239),(1681,1616826354777866278),(1682,16980582593),(1683,11437274089915626545177),(1684,31133566412661804285370376),(1685,8781690634858913194150),(1686,89464348038150891455676424),(1687,2535581006341135292622127065735221),(1689,122060219670551),(1690,14942340134597927993410),(1691,1400688210098970655),(1692,4612122897830362996761),(1693,125358419640452),(1695,14610298741271156064322),(1696,130307430326404),(1698,11437445232199360462895),(1699,8228216242957416915008),(1700,114852565098911132446892085),(1701,136905372795073),(1702,309520072839564499570479824976),(1703,6198754580444501057576),(1704,99517749035161),(1705,999917328870596761),(1707,720662262310903941),(1708,57430433512784046031290513),(1709,16980582641),(1710,968382783818088601),(1711,126458804101254),(1712,1035946125889290374),(1714,87421443252359),(1715,13208377720165357969481),(1716,14093821435703349223455),(1717,139102650998932),(1719,1049447026616762533),(1720,108312164221061),(1722,720660063153455239),(1723,87971199090823),(1724,9482495752528909729927),(1726,8412530547011919970436),(1727,1121527164670107874),(1729,5903665252851260727429),(1730,1121526065091354820),(1731,14430027926),(1732,1139547609352347796),(1733,815243901531111464),(1734,1441187618913255455),(1735,139104932995301),(1736,136905171460325),(1739,14130714927699797540944),(1740,36876406948852789460844624),(1741,14765711556),(1742,118210789040263),(1743,107598678099293235598630948),(1744,1396151622304153622),(1745,4612194980714980483113),(1746,14765670533),(1747,968374535467376775),(1748,815239503753027635),(1750,887312492832915590),(1751,9335137996365948010660),(1753,122609372602526),(1754,136904701681775),(1756,11806353092075787296797),(1757,14647174191377277050886),(1759,1031427680908943508),(1760,16712081637),(1761,139102650605716),(1762,8043649714781443809426),(1764,869282149525799060),(1765,228706539700328),(1766,9445872506202152771741),(1767,131957436039345),(1768,11363757332347545362452),(1769,1139548160517439645),(1770,8560081976655523029127),(1771,93091568047714663261249556),(1772,139102315061401),(1773,139102650605721),(1774,72846340790319256964374663),(1775,1396146124410314774),(1776,138003609215111),(1777,11363716799950899027988),(1779,77380144848956864553558185),(1780,120960708944025),(1782,968373436022988947),(1783,14765162643),(1784,37783211921949165862780957),(1785,720660063086247957),(1786,1441187618913443888),(1787,140754468610253),(1788,1396151622304178198),(1789,1612350795918647366),(1790,111225344864159680946511889),(1791,122060489285767),(1793,16711999657),(1795,111225344864159681416273961),(1798,711647912471830561),(1799,1396180210076278806),(1800,981897982155882520),(1801,1080990362527146057),(1802,633901773896631326170330546338),(1803,5866771764703707332743),(1804,114852565098911131373051949)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2652806,get4 s2652806 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2652806 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15ec28f812f121d 0x27ec27b825b0ade 0x1fa446289eb0a4e 0x57c40d8b4a84b7) (w 0x1fa4462812f1aca 0x243c0f0889d0376 0x96c0ec88eb039e 0x27ac199847d136a)) (q (w 0xa5640d8c0684b7 0x282214cc4dd0d2d 0x1dc0b1425b84b6 0xcce21b8bb885b3) (w 0x11f610a86d30671 0x9c2241c3d11905 0x1edc32844879662 0x18de2a88c328c5b))) (q (q (w 0x18ee3288aa10801 0x7ea31ec05908b9 0x7ee36885a5042a 0x19c62bc86710e31) (w 0x342a39cc739105d 0x8e439a477d8796 0xbdc20047818f32 0x1b9c29e86fa8fd3)) (q (w 0x1ba41c286fc8ff3 0x154c26c875e8dd3 0x2276150875e905f 0x1e0a462c6e517c9) (w 0x123c34848eb8f2a 0x2934323848f8df6 0x243e42e884510ae 0x1e724b3c8eb0489)))) (q (q (q (w 0x29524c1c3d50796 0x26d6333899d982e 0x1fda4e3c0371861 0xb428647f786f6) (w 0x27ae119835493a3 0x2f944fdc6af0b99 0x154c3af4a098cce 0x287e0908734942b)) (q (w 0xb4616482d10b99 0xce212dc25b0ea5 0x2dfc2008b4f04c6 0x1d723a9c7cd16f6) (w 0x1cea002c123000a 0xf44308475d8472 0x169449c826c9453 0x7c43fd4939842a))) (q (q (w 0x28c60f080d6945b 0x1e72598c1eb0291 0x1bf25a5c7bf0422 0x1b41384b918c9a) (w 0x31ce3488a269773 0x1c6a63fc2f704dd 0xe2c19b4c8387a2 0xa2c3e04c87842a)) (q (w 0x1acc681428b873a 0xe2410c8336873b 0x2e461c88b90991b 0x31ea131c2631885) (w 0x31ee0f880fd075e 0x312e5048c4b1595 0xa6a648c2570bb9 0xd7c1f183e7040e))))) (q (q (q (q (w 0x33b264ac25b06ba 0x8c1384ca1803a 0xe2419b4cdf803a 0x1bb46614ce5841e) (w 0x33b61ec8cf29987 0x85418f820f14a1 0xa46148884a94a3 0x1e62677c4970ca5)) (q (w 0xcda1e4c3c907a6 0x212a679c20f072a 0x8ec2e9484b8642 0x1c54333829099eb) (w 0x1c5635d85be8523 0x33e62d486130b7d 0x28214dc25b0535 0x96c1f240a184b6))) (q (q (w 0x2d0612d8b4087cb 0x1d02435c25b10d5 0x96c5b7474184b6 0xeae12d83aa96df) (w 0x2e1a5c4c25b1711 0x96c1d94b8784b6 0x2fa612d8be88767 0xe92567c25b159d)) (q (w 0x96c5a143a584b6 0x315612d8c549687 0xc1a006c25b0019 0x96c009430784b6) (w 0x5e12d80168027 0x30ea67bc25b19ed 0x96c0a84c3b84b6 0x7b612d81ec82a3)))) (q (q (q (w 0x22f212dc25b1c29 0x7c44714cff9502 0x346e17384189a27 0x326268fc00d10c5) (w 0x34f61948d31825a 0x1a5a6a1c13d06c1 0xf343ce4d5585ee 0x35b63338e069ac7)) (q (w 0x213a6b9c0171069 0x35ee00680170026 0x347e00b80131a3d 0x36060068017100d) (w 0x16ca553c1eb154d 0x1acc19c4d938b4a 0x340098d729b2b 0x47414f84009ae7))) (q (q (w 0xe243ce4dab8672 0xe4c4694db186fa 0x36566ca86fe9b6f 0x36f61048205068d) (w 0x238a2dac5a50b69 0x7a44424ad795ae 0x7bc4434dc783c6 0x16da6f2cdc7119a)) (q (w 0x3ec4294deb8c82 0xfb414d4e0181de 0x4c00c4e0587de 0x2142704c00d002e) (w 0x382e45280f5020e 0xa6a6c0c0131b01 0xb241224e1587c6 0x350e1278d42848b)))))) (q (q (q (q (q (w 0x386e03d812b02b5 0x9f270ac3e71c29 0x214a70ec24b00f6 0x1c6a70fc137027a) (w 0x1abc52a4e218cde 0xa9c19c4e238fca 0x389e66c84009c4b 0x1c52714c66f0d25)) (q (w 0x1c560cb86210caa 0x1d0268dc3c51a35 0x18e42ed4741825a 0x2e3c64a8c548c73) (w 0x21d42e94c958652 0x1c646da897e9c57 0x19e42ed4db597ca 0x330603c8cc08cf3))) (q (q (w 0x2f0260bc667182d 0x1ec41a4e2d9706 0x12943304e2f80fe 0x38c62e186618b82) (w 0x38ce07e8b890695 0xa6a71ac7cd1091 0xd141a5832b043e 0xc3e1878cc09c6f)) (q (w 0x3306335823f0b99 0x101a3bac6470ee9 0x1abc24a4e399c6a 0x38ee166871a892b) (w 0x38a2713c3d51c4d 0x2dfc6d54e2985da 0xe8c6214dab8f9a 0x38fe5ff84309c7b)))) (q (q (q (w 0x193a12fc2d704bd 0x4c440942d78e72 0x188c3704739824e 0x390e43a8aca9c83) (w 0x101a722c4e90d29 0x1002723c1e105f6 0xf1c6b147478e8e 0x39261eb8aca9ac7)) (q (w 0x1a421ffc2fb07fd 0x2b8c0204e4b907e 0x29461098a509c9b 0x6ca727c63f0625) (w 0x6ce33e84cf09a6 0x207440a87931c99 0xc7c2d282150b66 0x3946422821c9c9b))) (q (q (w 0x250a729c6671221 0x19b424a4e5599e6 0x330c38f871d0cde 0x28642fd8a32892b) (w 0x395e02d85dc9987 0x282272cc8811411 0x952504cae314be 0x18e42ee425585b6)) (q (w 0x1aac611835285b7 0x4c40945dd8d5a 0x54231cc017001a 0x196c14d41518e1a) (w 0x308e54486108e1b 0x1a7a6c9c5eb1b25 0x2a845754e5b8cf6 0xf4459184031cbb))))) (q (q (q (q (w 0x1d60f080749cbf 0x29c2730c1d111c5 0x398e38e87190796 0x2a72681ca5f1a05) (w 0x30446cf4e6594be 0x33c45ec8cdc9823 0x399e096816297b3 0x8d45a98bbb169d)) (q (w 0x1f142004e69879a 0x1efc4c14e6b92ea 0x18443db8aca9cdb 0xdb61b683c09cdf) (w 0xf221e0c2ed1b61 0x31821e4c3d31b76 0xfc1e443d38cd2 0x101c5a982710712))) (q (q (w 0xbdc3e687930812 0xce21e4c5fd042a 0x74456a4c61841e 0x36ee01a85c295ab) (w 0x123272ece5d16c9 0x17ac49a448d8652 0x2d5e3648b56926b 0x38626f1c6cd1bc5)) (q (w 0x1b246624e198da2 0x10ee369843a998b 0x31a1fdc5e507f5 0x1b445e240c784ea) (w 0x7ee2f281fa978b 0x35226f5c6cf1bd5 0x1b3c5e04d498da2 0x38de1328e369783)))) (q (q (q (w 0xfc23bac62f0ee9 0x18c41e943f18c5e 0x31566de8c5487a7 0xb0a3e9c6cd0fa5) (w 0x17ac72642c3847e 0x30462f28c109c9b 0x2ab2020c2150081 0xef455d4aad8da2)) (q (w 0xd1436285069ce3 0x39ce1de810b0ad6 0xc3a48bc5e9122d 0x1b4c3c3430f83ca) (w 0x39363698e4c8f0f 0x317c44086b716f9 0x28825bec6671596 0x1c3273ac6090bee))) (q (q (w 0x1bce38787130de6 0x160c72443ab8756 0x2b8c3c780408e1b 0x174669085d08e1f) (w 0x17c41354e77869e 0x5ce0b981b49cf3 0x229272ece5d0805 0x36c273dc1d903be)) (q (w 0x1d767348b530eba 0x1ee273ec3f10b61 0x27ec52a4e7f908a 0x3a0e3918c189d03) (w 0x256a71bcb431c6d 0x17fc4b04e85924e 0xd72742c9271d0a 0x179c4f34e878d86))))))) (q (q (q (q (q (q (w 0x17cc5084e898bfe 0x472744ce8913ca 0x37e2144c28906fa 0x17b44f34e8b8222) (w 0x86c4954e8d93da 0x32363698c8d066e 0x91a180cad10601 0x1e543c1803f807e)) (q (w 0x91e1be83890592 0x3602164c5271171 0x25ea747c5630ace 0x22f2748c9770a4e) (w 0x2b32749c8b90a4e 0x3732566c0f709f6 0xd42864dcd8ad6 0x3a5e2208ba51d2b))) (q (q (w 0x384220fc309083d 0xf042034e998ace 0x4240d043c18806 0x29bc0d84e9b8112) (w 0x158c2b3898e94df 0x158c2b38e089d3b 0xe3c3ce4e098ad6 0xe543ce4e9f86fe)) (q (w 0xf5c72e4ea18706 0x3a96190833a9d47 0xb4a5d7c0f7175d 0x14bc4f142d38da6) (w 0x3a4c754c52b1d4f 0x3aae17a82709d27 0x12240098017085d 0x3ab6220843d0913)))) (q (q (q (w 0x34610a820f01a1 0x2944f685fd13c9 0x100c1e58aae814b 0xc7c0684aaf8812) (w 0x349a068c34d00d6 0x159c68f4d27863e 0xb405c4eaf8ac6 0x3ace2218eb18066)) (q (w 0x9d4398875901d9 0xf7411a8b4e81db 0xbdc17d888c8e63 0x1d6462689688eb3) (w 0x3cc08188528eb3 0x27604e80b89d6b 0x32fa05cc38b11c5 0x2f4c19b41218242))) (q (q (w 0x38544354bd392ea 0x38c075873a90d7 0x9c45948336997f 0x58c0af806301ba) (w 0x1dc02d815c9653 0x12b422b808f17de 0x374c42982430576 0x153435e8033094e)) (q (w 0x6846ec8acd0a1a 0x238c07f856b033e 0x26b4741837b0716 0x32fc750405b9a4a) (w 0x67e529847c811f 0xb4a0d0c31f08f9 0x3ac21d42bb811e 0x12b627c850488af))))) (q (q (q (q (w 0x3cc41d4a538ac6 0xb4c0758040997f 0x1ee4568878f104a 0x1a8a750c31f0f6a) (w 0x1b141ad4eb78986 0x2dfc65082d29d73 0x39346c9881d0f26 0xc7c36985eb042a)) (q (w 0x1bc47564e4d8476 0xc4a38ac1970e2a 0x60c1694313886e 0x3aee1bb83368307) (w 0x1bca600c23b1801 0x159c12146f3874a 0x384c7464ebd8ac6 0x3a36065810e9c27))) (q (q (w 0x39d44f685f113cd 0x256c2f789629ceb 0x26c275fce7512d2 0x3b064db89a90bde) (w 0x24e63c9823b1271 0x14b2761c3090749 0x337449c452d8a52 0xba42034939842a)) (q (w 0x3aae0388eaa9d8b 0x3b12763c10b1149 0xc2c14d4ec587aa 0x3b2630589e28617) (w 0x2472765c23b1411 0x4143a0426584ca 0x19a42268a768e83 0xe3c1778408889b)))) (q (q (q (w 0x3b3e03e88129d9b 0x58265fc103197d 0x379a4d3c50d134e 0x11c4324de78e4e) (w 0x2c0088205040e 0x46450f4047802a 0x18bc3188c728233 0x21961e38794840f)) (q (w 0x7e00f80210b6d 0x16de24f849b0b7d 0x287e4d885e7135d 0x3400984350b7d) (w 0x37dc26280171d5a 0x1c9c6f386a10566 0x26ba639c6550632 0x3a7a6fbc9b70bf2))) (q (q (w 0xe2c55c40df81be 0x160c08f8b669573 0x37ec2888aca9d3f 0x3b4e08688509da3) (w 0x3b465718a5f1da1 0x199c5718a5f1c45 0xa2619082889c47 0x278a5dcc2f91771)) (q (w 0xd2276aca030bfe 0x3b21a4c71118fa 0x1c9c4dc4c7d818a 0x149c4d44ed78e46) (w 0x2fd65fa8a0c9db3 0x3b6e1c581d916c5 0x26425fac52d17e9 0x3b7e4ca8edd8a4e)))))) (q (q (q (q (q (w 0x26b2770c6df17e9 0x149c4bb4ee39a4a 0x18ac6ad86289dcb 0x149c4ad462b9dc2) (w 0x3b9e29588b89dc3 0x14bc45e4ee993c6 0x3bb636e8bf49dd7 0x23aa777c6290dbd)) (q (w 0x10241e5803f0712 0x854203827116a2 0xfe3e68ec50f26 0x23ae5fa8e830c55) (w 0x22160ec81e11109 0xe2c2048a8f08f9 0x149c46f4a8f83b2 0x3b9e2938ee69de3))) (q (q (w 0x1432779ceeb13c5 0x2d341a280390e0e 0x3bd6082832911fe 0x3bde1b0812d120d) (w 0x67c11983c507ae 0x3764471838b1116 0x222e17b831d0d8a 0xf141eb8bdd120d)) (q (w 0x100423684869df3 0x11b610a86031cd6 0x2204243cae70929 0xfc2c18495903a) (w 0x16c1c581bb15ae 0x1b4c4458ef908da 0xd3477a897b042a 0x180c50389c50b8e)))) (q (q (q (w 0xfe4af82f71406 0x18c02d8aab02c9 0x100413881bb0382 0x3a7c3e18789080e) (w 0x624651488b87a2 0xd2c1a286c5184e 0x35bc6a84ae7820a 0x1c1c53d850d0d8a)) (q (w 0x2b9e0828ae70776 0xe2c56b82151115 0x2b9c4bd846d00b6 0x1b7c01f899507a2) (w 0x278c50186030c56 0x257c4758a0b05ee 0x278c7758bf51dda 0x16e1e88952807f))) (q (q (w 0x1b146e984a50691 0xef4658850d0d7a 0x2a6a1a4c56b0216 0x2b9c36f446d92ea) (w 0x2a6e293803e9117 0x5946bb802d1025 0x20f41e4849495cf 0x6ec0f1890307ae)) (q (w 0x3fc566850d15ce 0x52c13a85c70ad6 0x2794369821513d2 0x27b417b8575014a) (w 0x297c1ce8bdc8793 0xc7c48187c31322 0x2a3c01e8409063a 0xf2446f81d90716))))) (q (q (q (q (w 0x25dc4f6857505ee 0x222c54d89e512b6 0x23ac776803f1dce 0x3b6201fcbf50c56) (w 0x3b8c01f8bf51a4a 0x81a01fcbf5007e 0xd82103ca2709c6 0x216436b439d9816)) (q (w 0x12560868c3e8793 0x23a2315c4f70a39 0x20f62a8855d019a 0x21664c08d491365) (w 0x27a2445ccad0a3d 0x23a62f18207840e 0x26fc1e2856f0e3d 0x175c29148eb86c2))) (q (q (w 0x1c7c52a856f143a 0x302a52ac6310c6a 0x147c290858b1602 0xf5c1ae890d0d8a) (w 0x297c4758a55078a 0x26cc51388e9107e 0x34946ad8a070dbe 0x1172474c1350c62)) (q (w 0x148460484c90bae 0xd7436286df0a3e 0x13dc0df4a27826a 0x18cc2f18c5f143a) (w 0x8cc09a86df0c62 0xd665138359078a 0x175c50e83a30b9d 0x148c22286df0bc6)))) (q (q (q (w 0x18c431a83590ade 0xf1411981350c66 0x20f45034359944e 0x23ac43c8a4d0df6) (w 0xd7c19489810da2 0x18bc4748a2f06b2 0xd6609a86310c6a 0x18cc31885f51489)) (q (w 0x281c29889e88747 0xd664cd83591456 0x27a22e7c67718c5 0x27746d2483d8a66) (w 0x230c41e8a0691d3 0x1e021acc9f906b2 0x155c0764781846a 0x3b613a87350fce))) (q (q (w 0x8720b5c16b06d5 0xbdc54747358c12 0x14842c5845c907b 0x8fc71e49818a3e) (w 0x82c363499b87ba 0x71c4434a278412 0x7144494a2f83b6 0xd8a0e2ca2f11fa)) (q (w 0xed43894a2f80be 0x132c351465b8cb6 0x291604181648e27 0x80252ac6c10bc1) (w 0x4446ef42018476 0x30fe00381449537 0x148c29085470b21 0x15e4336871e8a8f)))))))) (q (q (q (q (q (q (q (w 0x100c5548e0e98bf 0x772554c3d1164e 0x98c2d941dd9ac6 0x21e443d88171046) (w 0x169446286671796 0x15b2131c6410d9e 0x150628685090a82 0x240c44b81251d9d)) (q (w 0x318e0b2815f1aee 0x31821dac3b507c9 0x1af46524c61872e 0x329636281889947) (w 0x1472656c55308e9 0x10cc28e4d638d8a 0x14c44094d6f8862 0x2b7470786d69bbf))) (q (q (w 0x2b763e187c71492 0x194e3cf88330ca5 0xd12644c4df1911 0xcd41bd83931556) (w 0x38f61c5803c9c1f 0x30ca735c6150b85 0xe3401e4e9f8aba 0x3b8e1c684009d9f)) (q (w 0x1a4268cc2f71a31 0x325c4ae4eeb87a6 0x3be62b787709deb 0x814104828f1589) (w 0xbec0234ac5852e 0x1854718404785ce 0xa3c37b8da31276 0x82e4a3820b040a)))) (q (q (q (w 0xa3e1e88c231691 0x2c00a8beb1099 0x854147493b8022 0x187c312880f100e) (w 0x2c00a8b6b1076 0xe3436889290022 0x18741058806851f 0x54147893f0c32)) (q (w 0x2472105c0110016 0x1bdc36f820b158a 0x440058015105a 0x8246a8420b9276) (w 0x39443dc4209840a 0x213c30882f70cce 0x543118c0f100e 0x178c1e880110016))) (q (q (w 0x148c5718784851f 0x8742b78a67107e 0x18a402381a9119e 0x204c28785c70cce) (w 0x5440785e3128e 0x2342023c0110016 0x201c17b8a8f1bb6 0x203c023893f0c3a)) (q (w 0x1b7c49b8947051e 0x218c18f83d11ab6 0x2c00888130412 0x82c4a7893b002a) (w 0x440058015105a 0x18446908c00808f 0x24bc29389368417 0x22ac4a580471266))))) (q (q (q (q (w 0x204c2988936808f 0xa3e00a80110016 0x1b9430ec5930e35 0x20142c3480f8d92) (w 0x1dc46af85208b0f 0x110a402c4f7026a 0xa3c023483b8312 0x90422585d2808f)) (q (w 0x23461ef8610909f 0x1092494c4c108b9 0x349437a84810a92 0x149c42384f7144e) (w 0xa5c008800b002a 0x11c2e38937125e 0x98a147c28f1296 0x82448e42638bd6))) (q (q (w 0x24741d882648413 0x24ee71c821c84cb 0x1f0a4a3cd351305 0x303c49f46b18d62) (w 0x150c3b64a8f851e 0x1bd651386f508f6 0x1bd2513c3d91a15 0x211c27b8a8f1a4a)) (q (w 0x14c429380471296 0x4400580150a66 0x199c467400b852e 0x2e005892e802b) (w 0x1362e6804d0b95 0xa5e42b8a4d16ad 0x1eb2132c33504c9 0x1bd618f87a70e1e)))) (q (q (q (w 0x24da387c3df1cdd 0x199c407400b8016 0xe3406945ed8bda 0x11842d8492f863e) (w 0x18e4299824288c3 0x2c23c847f090a 0x14840978590951f 0x2a3c70884330862)) (q (w 0x2c242847f08f2 0x1d7a547c00b1ade 0x1f6c0264ac59ace 0x30062f88eca97d7) (w 0x1ee45bd88251cb1 0x107456784229847 0x13a417c86968847 0xa5e14b86d69abf))) (q (q (w 0x10cc613852f10a1 0x2a3c68a8813085e 0x2c242847908fe 0x2a3c2938d149acf) (w 0x121423c847f0486 0x1bf223cc8130016 0x12163cf87750736 0x32ac09483b70869)) (q (w 0x211a1dbc6c10a3e 0x211a21ac0f10202 0xd12547c1270262 0x1dc4234e31820a) (w 0x1fc4234e3980fa 0x29343804e5180f6 0x29f46474e598f8a 0xe4c0e887011d97)))))) (q (q (q (q (q (w 0x62437785089df7 0x11f277ec34b0ddf 0x11f65688a4d1766 0x36525d9c1e1178d) (w 0x13525e3cad1149a 0x20ec61344d58b1e 0x155c2af875e8b1f 0x173a1c3c3870736)) (q (w 0x1b1477e439b88a6 0x173e11d8b9e8aaf 0x2da41dc0391d29 0x39e2263c0c1098e) (w 0x162435c4d9585ee 0x1b441c68b629cf3 0xbdc304893a96c7 0x3b8e17b8ee29d2b))) (q (q (w 0x13dc01c80350a11 0x31ce3108c72806b 0x148429f84c91d59 0x147277fc4f7180e) (w 0x148a780c5d9099e 0x34b2781c4cb099e 0x395c12c4d2d80e6 0x15a42b2800c9caf)) (q (w 0x3c1e2d284649e0b 0x3c1a0bfc54502fd 0x16a47354f07842a 0x3c262c48eac9cd7) (w 0x141a785c5650a0d 0x2d92786c4fb01f2 0x3c3e18f81d101ce 0x3b454f84bb0e35)))) (q (q (q (w 0x8c071804914be 0x2d94069855f0f86 0x2c8c5ce840316c6 0xf4478786e5063e) (w 0x35a2afc3930da2 0x34d43ce4f118396 0x3c5609485209e27 0x3c5e23b84810ad9)) (q (w 0x14fc261849d1a3d 0x157455585069e33 0x2d1c54f4f1b8aa2 0x17bc4bb4b4798a2) (w 0x3c7e1eb8b269e3b 0x1b945208a611781 0x4cc09488629e43 0xfee1fd8dfa9e47))) (q (q (w 0x25e2792cee512f1 0x25dc4bd8f278a4e 0x25dc5eb8f269e53 0x15ec7904f2b92f6) (w 0x114c67b85631312 0x3cb64b7855112fa 0x25c446a81d91991 0xf7c4c48d251bb2)) (q (w 0x3cb428e856f1e42 0x4d4097896f11f2 0x154479585011e52 0x138c30a897d0222) (w 0x1b7c4bb8619130a 0x2b0c793450192f6 0x14064bd89770a02 0x2620b6c16d034d))))) (q (q (q (q (w 0x4bc47c409987a2 0x34fc3758be4834f 0x1f6e3ec87db0f36 0x2df25f5cbeb0f31) (w 0x2df62f883d10476 0x25da0d4c2f70351 0x69c5e14d3f8a66 0x3c8a0d3c56f0af6)) (q (w 0x11142a885211b4a 0x208c4068dfb0b42 0x69c565887b10fe 0x188c46a897d03b2) (w 0x34fc45786df1bb6 0x1ffc4c284e309ee 0x25e4692897112ee 0x2602793c9891dca))) (q (q (w 0x25bc47c81411a86 0x3c9c1e283d107ae 0x262427b8d2512e2 0x350e2e38ee512f2) (w 0x301c09f81391add 0x350c701897e9adf 0x3c9e003810e9a87 0x119c1aa85a50ba1)) (q (w 0x16842fb823b12fa 0x154452c897f0882 0x25bc1eb850117ae 0x4d447c81031b4a) (w 0x25dc088812f1e46 0x25c40ec8d4312a2 0x13dc46a89891a4a 0x25e469f88af034e)))) (q (q (q (w 0x2d540d445d19dca 0x11ec2218d8f130a 0x25c447c859107ae 0x25fc2fb89891a4a) (w 0x6a64bb8d4312a2 0x3ab4777cd5b1ddd 0x218c22c81a90b12 0x2b0c2828da501e6)) (q (w 0x2f0c29081791d5e 0x350c27b81a70ba2 0x25e44c48d3f115e 0x376c45741a99dca) (w 0x35046e645d18a66 0x13dc2b585051b4a 0x208c27a4d438e4a 0x17440d444f596f6))) (q (q (w 0x25dc4c48ee512f2 0x118453b41a992f6 0x219c4368ae30f7a 0x36d44be44618b4a) (w 0x20245268a5f1782 0x19046cc45d19016 0x36d622c8d9c9313 0x1682757c14112dd)) (q (w 0x223c2ae84e90ba2 0x6ec0f881f511aa 0x1742772c1a90dca 0x33aa2e8c1a90dca) (w 0xc943c04f2b8bca 0x3cbe2228cf49e5b 0x21ea798cd3f115d 0x13d638d888109ea))))))) (q (q (q (q (q (q (w 0x1774799c1111785 0x1dd45d18d4c8bbb 0x15bc2b885790bba 0x13d41ee83d912e6) (w 0x17764c281a90dca 0x173435b84f70ef5 0x2a54611887b1046 0x261411d81a90bba)) (q (w 0x235406688ae8bbb 0x17742a8855d1a7e 0xc544c38f250352 0xc545aa45dd930e) (w 0x17764c385c70bba 0x5f23bdc7291831 0x57c40d85211aca 0x23e417c812f111e))) (q (q (w 0x3c6c7728f211866 0x22bc4bc84f7034e 0x25dc27185330a4e 0x261432086cf123a) (w 0x25fc607897d0ef6 0x5f64c381a90bba 0x23e41f481411115 0x3cc20d3c56f0af6)) (q (w 0x10dc5eb45dd826a 0x3c6c2e885a09117 0x23522e8c1a909ee 0x22bc51685d10386) (w 0x17744bb84e30a66 0x5f44b78987034e 0x2d5471588c48ba3 0x148422285d712fe)))) (q (q (q (w 0xd8436282330dbe 0x174447c83e91932 0x25bc0d481a70bba 0x3c94342898702fa) (w 0x5f418a898482fb 0x303c4be417d930e 0x26142f885fd12fe 0x5f42f186e10e52)) (q (w 0x3c744bf417d930e 0x25da0d3c987181e 0x69e0d3897d0bf6 0x297c2e8c7db0099) (w 0x4e423f45dd95c6 0x147c21288f91b4a 0x15ec2a884f70b56 0x366453589790ade))) (q (q (w 0x2d544bb84e30a4e 0x1b3c3208e0312fe 0x6a4372891d12fa 0x1a140be8951130e) (w 0x25444c38c13034e 0x247c4c241a782fa 0x261c0be8951034e 0x1824178869682fb)) (q (w 0x5f60be897a834f 0x54618483a502a1 0x25dc184c53112f5 0x1f6e6278a3e874b) (w 0x33c28f85490d8d 0x35436340cf8196 0x141c28485431dfe 0x33e2d484f7019e))))) (q (q (q (q (w 0x356756865719f1 0x2b1a2a1c009019d 0x2a142d046578af6 0x1ae2363c57b07ae) (w 0x1304315491d825e 0x2aa475788f892a3 0x314408881d90d8e 0x15442b28bc311aa)) (q (w 0x254468f84d70352 0x25ec7488979093a 0xe944c3817d12e2 0x297c4ce44d79e32) (w 0x2e5a363c66715c6 0x13a458849738d92 0x164e2c98aca92f3 0x172a0a8c72702a1))) (q (q (w 0x634641497f888a 0x26162b88b06831b 0xe6a4cec4771b65 0x1dc04e439b8c26) (w 0x2b1e2c18f20950b 0x2c46198813b06bd 0x27425aac10318c9 0xf7c41549d18206)) (q (w 0x55c0168bd69747 0x2c6c42a41579e46 0x62429f84889637 0x218c0798ac317ae) (w 0x2d54290817900aa 0x55e0ab84f71786 0x29fc44784e50cad 0x117478b84cd0913)))) (q (q (q (w 0x1bdc09a896f0266 0x369426b85510a02 0x25c40e781a909ee 0x4bc47c897b02fa) (w 0x3c8c081898712ee 0x15b426884888a03 0x140428e853f0b22 0x154426b81cf12ee)) (q (w 0x25c437b818912f6 0x261c0be81a91b4a 0x23e4791810309ee 0x122609a896f025e) (w 0x135e08181f102c9 0x1a42184c3090911 0xc244bb4489956e 0x23545558ac88613))) (q (q (w 0x218e37b8d008a03 0xe944c381a902fa 0x23564ee8506911f 0xd82280caab0a02) (w 0x2c344b788671a06 0x302c4be86cf168e 0x1b9436f8ce30c3e 0x14040c083930352)) (q (w 0x15bc4bd8f1b111e 0x2f0c4b8852102f2 0xe944c3817d0352 0x55e27b81570612) (w 0x55c4578d3f12f5 0x2f0c065843082af 0x110a065c62b0b56 0xb343ce417d933a)))))) (q (q (q (q (q (w 0xc260078f268353 0x2b0a1d2c6c91625 0x140627b8da50196 0x242447c3d11461) (w 0x24605d80bf03de 0x37ea05fc2e30d01 0x29d2457ce4910ea 0xfdc29048f9825e)) (q (w 0x31419e496f82f2 0x1ee43d68df90246 0x32424b8c3d1063e 0x14cc506497788b2) (w 0x25f6464897b93de 0x27f24c3c4cf017d 0x2e0255bc95d18fe 0x30da564ce15170e))) (q (q (w 0x72c4834b138262 0x3ab42df41cb9136 0x14142b483089703 0x212a60cc6c5194a) (w 0x1e6c3ca842b085a 0x125c1518675106e 0x12ec29e82c70d1a 0x1b5c5868d49199a)) (q (w 0x21cc38e871b0802 0x2dfc52f87c510ae 0x1b2437b87a715a2 0x2ce2215c38d0dca) (w 0xb1c34584bb0a7a 0x1f34200871d0e36 0x333442a8a5f10c2 0x1b946a484970dee)))) (q (q (q (w 0x2934364838d161a 0x40c23f42c790ae 0xcbc567442d81e6 0x1a2e07c8ed28ceb) (w 0x1acc3548c051641 0xd4412283528d1b 0x100415186fc848b 0xc7c5ad48378722)) (q (w 0x2a3e09a8a8e9097 0x1a2a48ec5891239 0x994612468b820a 0x2d6e0f58e1a84cb) (w 0x3c52374c6d10dd1 0xf9c5644c2589fe 0x2dae5b68b6a9593 0x194a379c7270de5))) (q (q (w 0x1b4463046538c5e 0x313e2298f0096db 0x254258ac1311629 0xc7c02049518986) (w 0x31466de8c948083 0x163a630c5ef1c45 0x1b445e3458f820a 0x31962fb8d2c978f)) (q (w 0x11f263fc5eb1e0d 0x17a4230447d8d9e 0x300e0bc8c0288c3 0x121a49cc5eb1271) (w 0x17cc512448799ba 0x17cc4cc4c9193e2 0x38843ce4c999322 0x2166317885899bb))))) (q (q (q (q (w 0x340e6bd85f30c71 0x347e46f85f311cd 0x25b2696c00d08f1 0x2d2269fc9f10c16) (w 0x1b241cb83a5054e 0x215c526886116fe 0x12142b08b569af7 0x11d437286c90eea)) (q (w 0x30f223ac7971006 0x8a44264485851a 0x1bfa114c4310866 0xd6a2b0c6e70a7a) (w 0x338413548039c2a 0x30f608081fc96af 0x29b6368839914d9 0x3386094813310a5))) (q (q (w 0xda61b4836706a1 0x27ca6d9c1010695 0x742324dbd9d4e 0x2d2413686f50042) (w 0x169418f823b0f0e 0x12c641401d842a 0x37ba010c1d107a2 0x75406b46f581ee)) (q (w 0xf5c5438d8c81af 0x159c2b18d02950f 0x1c9c35084c50e2a 0x3a242f186551bce) (w 0x1c5670980e50632 0x5ca03ac1df00e9 0x6b41f9417383c6 0x2dec43e818c835b)))) (q (q (q (w 0x6361e88829104a 0x10521f9c6030961 0x139c23944b18a16 0xb4c07480409a07) (w 0x20943c787b515a2 0x17c460a4de78f72 0x37be2208bd6982b 0x291a5efc32917bd)) (q (w 0x218442a8b7b15c6 0x386e3e6888e948f 0x2f72711c53113e1 0x1d2c50d4bdd8662) (w 0x38ae3048603146a 0x31a744ce691b61 0x31e136826b05f2 0x283c748c52713e1))) (q (q (w 0xdbc242829a9d5f 0xcb439f8abd171e 0x1b14606436f89f6 0x23c558473f96aa) (w 0x20d2769c6cd1692 0x20d2772c07d00ee 0x8c277fc1330252 0x8c6607858f0d8a)) (q (w 0x3bfc2c7ceaf1401 0x1ab43558e769e03 0x1aae11d8b3f0dae 0x57c0b2873f1e01) (w 0x149c50046ad820a 0x3c1e7118a0e9cef 0x3c3455e819506dd 0x13dc0ca8efc86df))))))))) (q (q (q (q (q (q (q (q (w 0x149c5008de90dbe 0x28dc1b78ee503f2 0x283c4a783f91e0e 0x4140b089f10d5a) (w 0x20c29f850a86df 0x30c427b802d1a1a 0x7c47578a011bd2 0x4140b086ad03ea)) (q (w 0x3b941b789ba9dcb 0xc34717816086df 0x28da1b7c36f020a 0x4d42c74e2f9c46) (w 0x36b2772c36f1346 0x100c618813306f6 0x34fc2948add1402 0xf3c0888a0f020a))) (q (q (w 0x338c34c4d3f9376 0xab42128d630176 0x34341e180ab0a7e 0xcac0fc84851e2e) (w 0xcc6d68347032a 0x4cc77f84a30072 0x4146f48c3109ee 0x2ae356836f02b2)) (q (w 0x28dc0558c451e01 0xdbc48a81bb1a7e 0xab6772834d0d5a 0x3bfc01b86dd1c5d) (w 0xab47578a011862 0x163a156c36f141e 0x9cc7838a370156 0x4bc2c740ab855a)))) (q (q (q (w 0xac62e42ad8156 0x12c21b7c10516aa 0xab44a781611ae2 0x343429f8f171862) (w 0x2ac0f1810509ee 0x3abc5008de90d5a 0xab6194835e8157 0x1b2c2f385a519cd)) (q (w 0x205c52f84868787 0x1022242c80b1012 0xbbc1c8864d1cb2 0x1e743ea8ce885df) (w 0x19ac11b85cc8963 0x173621f850c8b1f 0x34ea185c3170615 0x220218bc4f70196))) (q (q (w 0x1cb40e945e79c36 0x179e2f385d48cd7 0x34020abc1571e51 0x19240d346ad99c6) (w 0x2cfc6998354834f 0x2dec1e8823b0bea 0x133431e494f90c2 0x18f65f18b86899b)) (q (w 0x2cfe19680f10689 0x2f8e0e186571325 0x28ea673c95913fd 0x2d5a674c48d151e) (w 0x2d5e11a8b7b0f26 0x55a699c3991bc5 0x12d42e54d3f970e 0xec61d88156896b))))) (q (q (q (q (w 0x13d2249c49316e5 0x172e1e8823b0d1a 0xd4466f80c50eb9 0x1f1c52483010f1a) (w 0x17f417b87c30f8a 0x1d2346c31f07a2 0x355411c801f09c6 0x1c0c422826b04e2)) (q (w 0x101c59d89710f1e 0x1b4c2fe89c10d1a 0x36c439e874d042a 0xf4417b831f033e) (w 0xb4a00fce6913f2 0x2dec5bf8351018a 0x19b41f88c851102 0xdf43ae80750e6a))) (q (q (w 0xc7c0cf8db10e9a 0x8e41388e6907a2 0x8542fe82f704d6 0x48c544843a80eb) (w 0x211403a800119be 0x27040e789710f1e 0x1cf410a86d30bfa 0xbdc18f819f1b62)) (q (w 0x7c73489f907a2 0x297c64283f080eb 0x101c55287c30cda 0x7c3218d3500ea) (w 0x39a40cf837d1b62 0xbdc4e089f9063e 0x38e40ae401f87a2 0x78c058889900eb)))) (q (q (q (w 0xdfc470808701fa 0x30c00080c906d6 0x15ec5b881230136 0x1bb43be8ced0d12) (w 0x8e411a811107e2 0x1f143228b2106a2 0x22ec3e487551492 0x1d6c3a885ad192e)) (q (w 0x32143cb874f0f36 0x297c62f89f91382 0xf4417b84070f86 0xc9466e40018c86) (w 0x317c3df80010d66 0x190c4e089f9190a 0x101c3e18a5f0c8a 0x67a000c3d105ee))) (q (q (w 0x1efc0ab831f1d12 0x27cc6428c5f0002 0x27e420387c314be 0x190c1e882f71382) (w 0x44406180748003 0x2924043c3510246 0x27ca04dc8bb0f86 0x2dec04340b18b36)) (q (w 0xe7c0588ced1102 0x1d6c3e0809b0802 0x27044fc879b0f42 0x190432183d105ee) (w 0x22640e781bb0c8a 0x76447080fd03c2 0x77c00f81571176 0x1d2043c9f30002)))))) (q (q (q (q (q (w 0x2dec1a881111ce2 0x21a03ac0fd1102 0xf4403a8c8518be 0x22ec0dd86411402) (w 0x78444c81d911c2 0x40ef801f02ae 0xc741a2407593e6 0x55c07e83bd00ea)) (q (w 0x76445d801f11c2 0x19040008a0103be 0x143c64b400193e6 0x21e29989f080eb) (w 0x26e05588cb141e 0x7940c88d590765 0x1d7c7108d108163 0x30e51f871b0976))) (q (q (w 0x11e2064c3eb0765 0x305c5f241239736 0x7960998b9a8323 0x1cfa11ac5311359) (w 0xc9c796436b82b2 0xe7e1948d50864f 0x1fb21dec31513d9 0x99c17382a30c96)) (q (w 0x17ac11d8e4d003a 0x1b44372831f0fa2 0x10ee092847887d7 0x28ea228c7dd08a1) (w 0x104420b834502aa 0x11e2346c6dd0652 0xbfa39ecd7d01e2 0x3dc23c406d80da)))) (q (q (q (w 0x1b943e7473f8212 0x1cc425b806c8e9b 0x74136862f0546 0x39343e887871bce) (w 0x8ec18f82150bd6 0x12de3d886fa80db 0x1d3e18f8de70c21 0x1d465b68af51c31)) (q (w 0x1d564818d3706e5 0x248a3adcdd11325 0xb0c16a475d8732 0xf741658673047e) (w 0x8fc65e82d48587 0xb2e1ee82cb0ce6 0xb561b987b71481 0x154437c83130a19))) (q (q (w 0x1e6e6bb84788f2f 0x11e23d0cdad17ad 0xe923d8c1430276 0x1441b047c18792) (w 0x154414b47cf80a6 0x1fb65aa81608fbb 0x22e24b8c6e90ebd 0x20ec2194a898a6a)) (q (w 0x232a5b9c5071e1a 0x15646364c178156 0x1a06394868098bf 0x18542d486611cd5) (w 0x395c5cd4661845e 0x15ec47d4c6d88b2 0x337602e81b6997b 0x2abe7628db1155d))))) (q (q (q (q (w 0x361269bc0871195 0x3a5c5a084410952 0x22ea254c6150b52 0x85c4594d5598ee) (w 0x361674989f29ab3 0x36c674d8baf08f1 0x1e5a6f1c5331161 0x205c5fd830101ba)) (q (w 0x376c3964301842a 0x38f40ab479783e2 0x36244c58efd1bcf 0x235c66989a31a4a) (w 0x16844058a4d0f2e 0x36940b285510376 0x8a447d8b550206 0x2c0998129025e))) (q (q (w 0x26542718c0f132e 0x1b7436f8991133e 0x3cc114479789ee 0x2f5a6c4c4f71a76) (w 0x2e6c6c48d710206 0x1e5a6c4c4f7181e 0x2c6c4812f197a 0x149c4c94797932a)) (q (w 0x378c4c889950f2e 0x11e23cbc991132a 0x4040788a8f186e 0x2dd40ab4cbd8652) (w 0x386603883f296eb 0x2f4e10a8ad117a5 0x11f65e9855108f9 0x307270dc52713d9)))) (q (q (q (w 0x386c5054c1d87ce 0x48e3d881229c43 0x1e5c00581351b11 0x2b346d281229b13) (w 0x14cc4634e2f8ad6 0x27f450589ed1b12 0xcc40df4e599c42 0x27b20dfc7b10246)) (q (w 0x39ae4638e698a66 0x2572738c52713e9 0x9c2744c95b0a4e 0x323c2038b53048e) (w 0x17f410a87c50f16 0x13dc717424785ee 0x38be29989e496a7 0x27c274bc53311bd))) (q (q (w 0x148274dc9e51b46 0x2c061b086c51602 0x380c58e8d891159 0x11e412b8ae89dcb) (w 0x23a40df41238246 0x13dc36f8bc302f2 0x3c060d1879711d3 0x222a78ac68b1699)) (q (w 0x1ef44528deb0212 0x334c2d0886d0386 0x8545fd880b0af6 0x15442718f1502ae) (w 0x13dc01a8da51172 0x222e45f85fd0c82 0x3c544598de71149 0x232c01a8d2516a6))))))) (q (q (q (q (q (q (w 0x4d40a187b11116 0x39643cb8c0f1e02 0x30dc345488b9dca 0x229c0a08c9d18aa) (w 0x32f464a4c378652 0x143c0058c37026a 0x36940bc8e98986f 0x22cc6d188cb09ee)) (q (w 0x22fc61b81571dca 0x50473c8e59181e 0x222c6c488a70f2e 0x326c1f48b00986f) (w 0x13fc0df4b018282 0x1b7c61b81238246 0x222c45381411602 0x23a227fcd890f2e))) (q (q (w 0x32445c7971602 0x13dc6d281790ace 0x30de64b81569603 0x340436f8b010245) (w 0x222c3cb88e91cf2 0xdc601a83708247 0x2d4c445ce3d11bd 0x14cc4d489031d36)) (q (w 0x13fc72c807502ae 0x303c3cb81230282 0x30745c340759dca 0x18aa474c329171a) (w 0x114c4a88eb109a2 0x4240f98f0517ae 0x237c44b84f71b4a 0x85432088430a66)))) (q (q (q (w 0x349404389c30732 0x396477284ff014a 0x1d44748157181e 0x2c3cb81230f62) (w 0x48e299890280eb 0x303c27f80751c5d 0x14cc29589e080eb 0x18da421c07509ff)) (q (w 0x1f44e88b9318b6 0x28b40f8873902ca 0xb7c0fa8bb68c6f 0x225c5898d3108f2) (w 0x3c5c2b6849d0956 0x1b1427d84f91d72 0x202c284850d12f2 0x5a45fd83c5086e))) (q (q (w 0x237c1cc855d125a 0x190436982150c6e 0x5a669289f10dca 0x11e449682571891) (w 0x3fc079873911be 0x27c42ba81690206 0x5a64f088b91a4a 0x5a44d4803f1d35)) (q (w 0x5a605289e513c2 0x1e2c1238b0f07e5 0x78c470424785ee 0x323c59d838b120a) (w 0x386212bc1bb05ee 0x7a43e388990f1a 0x24140968b2904ae 0x95e17b8215007a))))) (q (q (q (q (w 0x374c40b84371c9d 0x15ac35e82470a1a 0xe2c4708dd901fe 0x22ec4d5825706f6) (w 0x171c356803f06b2 0x380c03a8169014a 0x1e5c4218e59181e 0x49c03e8478848f)) (q (w 0x7bc0af81651aee 0xfc396425781fe 0x1d412389f50dba 0x1a5a123cc0f1c06) (w 0x238442082571872 0x19044e183990602 0x149c45d8d251402 0x91c0b484e3014a))) (q (q (w 0x1e5c72c80751086 0x3a7a123cc0f1c06 0x91c73842df8c82 0x380c607884302d2) (w 0x5a603a8e590f2e 0x380c0b480751d11 0x91e47486ac82d3 0x2c589873d007e)) (q (w 0x14ac45644ab8652 0x1cf2255c95d0956 0xca40058b13048e 0x2dca123c03f1dce) (w 0x38c436e86ad0e0e 0x22ec65e8b13073e 0x22ea31bc329192e 0x18dc47488ff0a66)))) (q (q (q (w 0x12ac005824713c2 0x157477d424782ae 0x91a255c6411d2e 0x380c607807502d2) (w 0x29344e440758f2e 0x5a632086cf102e 0x1bdc123c3f91a01 0xca4589873c8c6f)) (q (w 0x18dc4d688e91de6 0x283a31bc9f30016 0x18de4f98637007e 0x13dc36f8371037d) (w 0x15444e843718c6e 0xbe427380831856 0x3fc6bb889b02ca 0x257c4718d1304ae))) (q (q (w 0x146231bc6e513c6 0xf141ae811108c6 0x34c4483858318de 0xcfc06e85090d8a) (w 0x16cc21b86b70d6a 0x21b45bf87bd1bd6 0x333c3f9887910e6 0x26b431b839902d2)) (q (w 0xfc5078da30c82 0x8542fe8d8913e6 0xdc40ab86d312be 0x1e5c72c89e31406) (w 0x5a603a8c0f1c06 0x3694084817f0335 0x27cc27b8b11037e 0xf8c483808b18de)))))) (q (q (q (q (q (w 0x10641e283e91c2a 0xb9c44d823303e6 0x21e45f38bb904da 0x2c36f83010f16) (w 0x278c03982150bfa 0xdec6d189ad0c82 0x22f44e1839911c6 0xdc40ab895f02d2)) (q (w 0x280c72c8e030f2e 0x2b520dfcc0f00ea 0x238c31bc38b01ce 0x27cc36e8b5314e6) (w 0x22f40df8a0f1d26 0x1e5c1b8815702d2 0x257c6078a031cb2 0x226a03ace0300ea))) (q (q (w 0x71c75141698326 0x1d66718074837f 0x177a1b8cf051b49 0x28fa356c67708a6) (w 0xae4331473d9542 0xc7c10a84648573 0x198e18f883c88cb 0x5746c180770865)) (q (w 0xb4c1bb8dea8867 0x29347164377842a 0x1e3632086cf102e 0x1bfa3cbc03702ad) (w 0x105c5ca47f38d5e 0x1c945c2834b1e2e 0x23a61b88d3a9087 0x360068f050b99)))) (q (q (q (w 0x11e22e6c43b02bd 0x27266e18acd0212 0x2a862b786a91539 0x37e24b8cbc512e1) (w 0x15bc088871f0f6e 0x1ede1e8851d0a42 0x30a56ac13308f1 0x1bfc2bf8647070a)) (q (w 0xf7c52086fb0ea2 0xc7c1a6806b0dca 0xfca061c88110e6 0x44403183511a36) (w 0x1e2c07f8a2d02ca 0xc044718d130f6a 0xc7c4e1837b0732 0x31123a8c64112be))) (q (q (w 0x5840b28bd703d6 0x8c4082836f006e 0x278c36e875102ae 0x185450588bd1406) (w 0xd3436f85e30c32 0x283a01bce0300ea 0xde01b87519a4a 0x1ac1a8832706a9)) (q (w 0x19b473e4327869a 0x33b435786eb0cde 0xd340358a9d0e3e 0x1f1440b87c314be) (w 0x2c3e01f89aa9603 0x2c4e03a83d11359 0x2c4a594c03f13e5 0x1a146804b13806e))))) (q (q (q (q (w 0x1d4a5a9c6f7006e 0x67c3274753863e 0x2ce4418828705d2 0x14f424b84bb0f7e) (w 0x282a0cfca9f0e36 0x238a143cb5319c6 0x18c6f942e99bb6 0x37e41f982d30222)) (q (w 0x35c44d43f3863e 0x3f46b388e300ee 0x6ec0b1815f1036 0xd4206bc2f7080e) (w 0x35c0888ce11b52 0x6ec1f98157129a 0x2ca406bc2f7080e 0x1b7c30a89e31406))) (q (q (w 0x1f345bd879316fe 0xfce4af80751102 0x14f636f8615007d 0x1fbc3af83f10531) (w 0x1abc375866f0cda 0x33b438e871f0d52 0x238a14cc34d00d6 0x3c440e0889b1aae)) (q (w 0xa540978ce1120e 0x278c50182990ade 0x6ec36f85e30c2a 0x205c42287c3080e) (w 0x281c3da87b91492 0x14f44f983f300ea 0x257c7418a0b05ee 0xc745764295935a)))) (q (q (q (w 0x33846fc835102ae 0x1fbc5f042998222 0x1e4c5bf80d68c9f 0xfc4327881d0f9a) (w 0x1abc375866f0cda 0x33b438e871f0d52 0x278c5018bc30ade 0xd3403585e30c2a)) (q (w 0x1d41bd8299140e 0x14f44f982950dbe 0x26b47418a0b07e6 0x1c1c77e40d792be) (w 0x1b746f484f7020a 0x55c36f803f13e6 0x2b446078a030342 0x1d406b84010f8a))) (q (q (w 0x26b47418a0b05ee 0x380c1438a0f12be 0x2c4c45e8037008e 0x33340cf8d48806f) (w 0x1d4c4398881161a 0xc7c1a6806b0dca 0x301a06bc6d1071a 0xdec66d419f95aa)) (q (w 0xc746268c1f06a2 0x404606894902ca 0x444092812b08f2 0xa560628780850f) (w 0x23f40e183df1991 0x79421742998ade 0x2b0c6cd8da501e6 0x11c58783f389ee)))))))) (q (q (q (q (q (q (q (w 0x55a200c9bb1c06 0x4bc14c453d8f42 0x114c0bc851d0222 0xfc65d89ab09ee) (w 0x380c03a85630ace 0xdc4d484e30aa2 0x15ac46c4299936e 0x303c4dd84010532)) (q (w 0x4a4603429990c6 0x338c14c419f833e 0x100629f83f28533 0xdec1cc8aa70831) (w 0xbe416f464f9386 0x1b3c0fa8aa7110e 0x23d422c85468dd7 0xbe4443894914ce))) (q (q (w 0x10641d788cd05be 0x193c0ab86eb129a 0x244447b890309c6 0x6c22a3c6cf0a1e) (w 0x25346e28479009e 0x7ac097881b11f2 0x193e2a883f2809f 0xcec5bf88730dfe)) (q (w 0x3740278157063e 0x4bc20c815f06f6 0x1d42a381eb123a 0xdc3bd800b1c06) (w 0x1b3c36f85e30dca 0xb4c51688d2809f 0x22045bf831f125a 0x14c52a4547947e)))) (q (q (q (w 0x253423c845917fa 0x3742b7854702ae 0x23e440d815f033e 0x151e00581eb025e) (w 0xd441c287a30529 0x2dfc3de82d3069e 0xbc418f89c316f6 0x30cc0ab887310da)) (q (w 0x102c2a884b319a6 0x138c37586dd07e6 0x23dc48689030c82 0xf1405f85471222) (w 0x2c701834d00d6 0x178c01b80750ef6 0x30ca05fc6cf0dbe 0x240c32084e30c9e))) (q (q (w 0xa56367800b1222 0x154c2ac8a4d12e1 0x2aac42086310cda 0xb7c34b8a8d1866) (w 0xb7e32086cf0dca 0x35943d0c0f308f1 0x206c17382df1726 0x32fa16fc1eb02be)) (q (w 0x15bc16f84f717fa 0x206c0af83dd033e 0xa540f5812f0a8e 0x2fc02782e71b9e) (w 0x2c701834d00d6 0x178c01b80750ef6 0x4bc668404f8dbe 0x25442688eb2817f))))) (q (q (q (q (w 0x221c27b87f10c56 0xa5427182f90dd6 0x2fc48888f71206 0x13c23b848108a6) (w 0x303c7018d25006e 0x13e36f85e30ef6 0x8c214ac00b0c9d 0x28b216fc6dd138e)) (q (w 0x24b41a888ed0222 0x380c16f8157063e 0x22045bd83df0ef6 0x15ec14a8f211496) (w 0x13e0278075006e 0x2ff440d87a102bd 0x151e27b81eb025e 0x15ec4968a2d11c9))) (q (q (w 0x30c5bd83510222 0x1b442a3890907be 0xb7c2a88157063e 0x258450b8a1307e6) (w 0x303c7018037009e 0x13e03a877b0016 0x3fc0b28b551dfd 0x30e27b81f1145a)) (q (w 0x23c40e184850b41 0x2cd448a83df0186 0x85436982950a8e 0x38ac51a84e302ae) (w 0x27c44b680ab1436 0x34943bd8c0f009e 0x380c03a834d00d6 0x3a44500404f806e)))) (q (q (q (w 0x13c01b8d25052b 0x357c63142df8532 0x2ccc42088df01fe 0xc7c10a89c30602) (w 0xdbc0b2448592b6 0x12140ab8ab30462 0xdc03a81a303d6 0x29439b89e5077a)) (q (w 0x303c3bd8e0312b6 0x1bd46ba8148890b 0x237c0f88a2d01fe 0x240c56385510aba) (w 0xd344f089e5090a 0x303c027803700ea 0x149c01b4485877a 0xa6416f84850c9f))) (q (q (w 0x59459881608dd7 0x41448d800706de 0x303c03a834d0462 0x59403e88988463) (w 0x292c17c8a6703e2 0x21e451680ff0d2e 0x2ccc18088e11082 0x55c18f80451386)) (q (w 0x17ec375895d0462 0x13c70180750c82 0x121401b84e3181e 0x13c738829905be) (w 0xdc14c8485181e 0x149c4fe404585be 0xb7c3bd8485008a 0x11601b8299009e)))))) (q (q (q (q (q (w 0xebc08585570689 0x15747638506809f 0x8c645d84f70aa2 0x62401680331085) (w 0x11e45eb8ac30dde 0x292c4538bfd0d16 0x219c1738c5714be 0x1b7c36e8cd31866)) (q (w 0x22cc03a891b0462 0x1b3c2d6860909c6 0x22b446384f70c82 0x193c45d80371c06) (w 0xc4c5eb4231808a 0x12dc43680dd0f7a 0x190436786e519a6 0x2ff46d84299842a))) (q (q (w 0x292c14c88a70aa2 0x21e434b8c5703e6 0xe6418088a51082 0x8c40ab89c306f6) (w 0x22cc03a864109ee 0xdc271864f1176 0x11445688c70c12 0x162c31542319c06)) (q (w 0x22ca16fc4530533 0x5e2180c0451a4a 0x384452c83138222 0x15442b185670b42) (w 0x36940be448589ee 0x121425bcd9b0a02 0xdc03a857b07be 0x121645384f71156)))) (q (q (q (w 0x8c402283011195 0xc0614686608463 0x8c42abcc0f117d 0x114459877b008a) (w 0x3c2a022c0451172 0x7a4542423189f2 0x35e1e880d68c9f 0x114330c3d100e9)) (q (w 0x35944a485cc8dd7 0x3fc469473783d2 0x1fbe08281568f47 0x1fc637b82470089) (w 0x27aa06bc6f701ad 0x177e29085df0222 0x24223f8cce30fe1 0x8cc0888bef0366))) (q (q (w 0x1c6c359834f06a2 0x20fc0dd8b7b14be 0x182410e8e951092 0x132c1e883f9069a) (w 0x11401b82f7119e 0x278240ec66500ea 0x6ec55285751ade 0x395c12c81b3000e)) (q (w 0x279448185a90c2a 0xd3417b88cf103a 0xf4470183f9008e 0x199401b804500ea) (w 0x257240ec4cb099e 0x185472b85270a46 0x20744b0895b0b52 0xdc03a8e03069a))))) (q (q (q (q (w 0x197240ec4cb099e 0x313405d8091056a 0x2fc4fe409185ce 0x6cc0dd8aa50aea) (w 0x1c04888cf1222 0x2fbc72b825900a6 0x25a450b85a90c2a 0x132c262881d146a)) (q (w 0xd34332867709a6 0xf443f88e0307f2 0x155c01b804500ea 0x13dc0bc409188ee) (w 0x2cec3e18b670222 0x114c05f89090af6 0x285c17b803f13ea 0x364450d89611d06))) (q (q (w 0x1fc403a8e030122 0x2462ab8037008a 0xfc4fa856707e5 0x11c7018a1b127a) (w 0x155c3f8804507f2 0x1ae2048cc0f0122 0x1f0c5b381110802 0x2474484857b1676)) (q (w 0xdc03a83f9008e 0x3a0c50b82f70122 0x1142ab87f11436 0x27d2048ce0312c2) (w 0x380c50d8091007e 0x34ea048cc0f0fe2 0xb4c08880dd1b06 0x2dec5bf81ef1bf2)))) (q (q (q (w 0x32a417a88811146 0x13f448e8915119e 0x16b433286771ae6 0x1b4c0228edb11e2) (w 0x85403a831f0dd6 0x25b404880ab02ae 0x6ce3f880371c06 0x20d46b980ef01b5)) (q (w 0x36e77f8b9b02f2 0x114c5af87b30bbd 0x3ec5eb88e9086e 0x1b0c36085a301b6) (w 0x27c42d681b31afe 0x11476d88f10c32 0x1d418f86eb0da6 0x2440558157042a))) (q (q (w 0x1fc401b8e0312da 0x16b427b88e881b7 0x1b4c0228edb11e2 0x85403a831f0dd6) (w 0xdc701896d0122 0x3fc06d84770fe2 0x1bac3698edb11e2 0x2ac0ab8215063e)) (q (w 0x1143f8809112da 0x39dc01b80751c06 0x36e3f889f1006e 0x6ce01b87f10529) (w 0x245459a8b011675 0x10dc0bc812f07a2 0x16b427b8bd711d2 0xbdc36989f10c06))))))) (q (q (q (q (q (w 0x28d441e88f101fe 0x2ac0ab831f01b6 0x1143f8809112da 0x6cc01b80751c06) (w 0x2cec0ec88cc81b7 0x2ec3ac41b3880e 0x2d9c3e181b305ce 0x15bc26184d107a2)) (q (w 0x2fc0bc862b0222 0x158c61d802d08a6 0x35ac6ec8d3b0066 0xdc27b8bd707e6) (w 0x380c02283f9008e 0x3a0c04885ad00ea 0x137c5a541b381b6 0x1aa435786970b66))) (q (q (w 0x321454e8ced07e2 0x19b452f8817108a 0x1f143e486310cde 0x1ac2038aa50f86) (w 0x9661e882f7069a 0xa5607981e508f1 0x6ce0d984f70206 0x27f4470866302ad)) (q (w 0xfc07f810512ba 0xdc70180750b5a 0x36c7418091008a 0x1b1471842b58366) (w 0x55c1bd86df1dfa 0xf4400f80010e8e 0x27f405284e305ee 0xad401f895d13c2)))) (q (q (q (w 0xdc06d8e830366 0x16b403a8e03008a 0x44452c40018122 0x39ec5fe89c8803f) (w 0x15bc2218259133a 0xdc2808d9b1b4a 0x1d402283f9008e 0x13dc45688b90c06)) (q (w 0xfc74188c71176 0x232c70180910b5a 0x1212052c0010fe2 0x384473d84530532) (w 0x2942b185670ad6 0x231c27188bb008a 0x2442d6803f1d06 0xdc3f888cb1c06))) (q (q (w 0x14ac000c0011172 0x1166db896c806f 0x2466de852b1de9 0x32cc086883b18b9) (w 0x36e7868479014b 0x380c0d9c0910001 0x5f46cd42998c2a 0x1c27b862b17fa)) (q (w 0x1b7c30a80db0532 0x116460780908533 0x4701829901b6 0x11602289548123) (w 0x36e4d5839311c1 0x34b2048c09102ad 0x3bd44f942998026 0x280c5638906856b))))) (q (q (q (w 0x6d415a852b1416 0x105c2058dc5028e 0x35f41a2858d000e 0x1b1427c84f70a06) (w 0x26c2a8814b069a 0xdc75341479e2e 0x340c44d40378002 0x105c6b1863d088a)) (q (w 0x13bc29f8437005a 0x34342a08efd068e 0x214c08680350312 0xad42f1800b17fa) (w 0x1b7448d8147006e 0x1d436f804f1e2e 0x44af89e300e6 0x282c669886d0fbe))) (q (q (w 0x1dec6928e030136 0x6d66078a030aa2 0x37418e86ef068d 0xf7c08a815306a2) (w 0x1da40da8907037a 0x1cc669887316f6 0x278c5058a0311c6 0x51c04d855112be)) (w 0x1b7448d86df009e 0x380c3bd8d25181e 0x27c0750002 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16711999512),(2,421964425521710937570674693505602948218884),(5,163),(6,981897979001733253),(9,119860593524871),(10,4169428084750654242847),(11,119860593524883),(12,702641815212294172),(14,287233524986002379870711488553),(15,1589853687898423351),(16,36876296074709370749034521),(23,66800826099900788803485832),(24,125355601207437),(26,14429757573),(27,16711999575),(30,436884902009806879),(31,139103523110999),(32,886454532439467932373360123908),(33,108202698242201285311119367),(34,9298023796647515365416),(35,12886237208),(37,1724914395572043808),(38,7261909808262209505806627541467208),(39,9187519001730267652192),(43,549711270910478348705445650567),(45,819747495520755752),(51,89464348038143194538647559),(53,1491011),(54,2353036843725960079999665409695769),(55,756683907134595081),(58,16711999542),(67,138546787393561),(71,262463237855265752723526688774),(72,136904701607988),(74,389300641935207681905832873525591345864708),(75,14020088513050473963580),(76,34155954888307702126534694),(78,62870046294216368882516103),(80,4422080338314117699579800034803847),(81,52896666541324006669254792),(82,14765432965),(85,138550613057660),(88,3914975527847423274356054047203469),(92,702614322790506549),(94,72845418376549429549342860),(95,968387732626989209),(97,9298127393182908096636),(99,402913099889380477215662886066372529405956),(100,7121303503895436451997),(101,999917325649092740),(102,120960708747417),(103,69823915677937120580886660),(104,421967749017621098016838501415330152333316),(105,19647332235249081641074710),(106,8892371100950639263949),(107,37783064393032572460245033),(108,9445818463007429746864),(109,7896071240446439505981),(111,2150098845719558013830939430526982),(114,126455112474729),(118,20771337599837721755763337266649415684),(137,1720443784515035223),(140,14647106643980540108804),(142,419247151880939454853230208444748456411142),(144,11437373169107428777991),(145,86867928399897),(168,9335137994714264248482),(171,1474612),(179,999917328669024391),(180,515036254871729991605453324304),(181,1032478867289171909012273487901),(182,26125523834744543262775689672621798926481331822614),(183,1753254225954763819422961832527388271059811970501207703556),(185,67103463518287554891948182),(186,11806479192865823432736),(187,837758051981418645),(188,118211594543254),(190,1026943323808710788),(191,995397782834733202),(193,762601591827481013987880181787),(194,262460819745340580137078677510),(196,14094540948),(198,1616852743728062486),(199,122060220391577),(200,115465624150917801633890374),(201,62870636581021727692275848),(203,9445872513900143747292),(207,8523395679379461972100),(208,11363649245956488470569),(211,111225787599515054718165033),(212,14905469169393964777511),(214,864796144030720151),(217,9187519005579967635624),(220,1396163716931960851),(223,287230501269316142261225070612),(226,864777999537676313),(228,1117020816129425449),(229,711647912404721697),(233,140754200355045),(235,711654512695975969),(238,8194355942810861777645007886712854),(242,1040449725516685447),(246,9445602249538486378641),(253,107599010140683813456879657),(254,761196308224704645),(255,206716307046453),(256,299616552193217522953412321321),(257,1616859344019447902),(259,1657456611449176161),(260,10939998260),(261,255046176679795871702692831273),(267,105559626350617),(270,111225344864159682557190192),(276,64985740238497216365363254),(279,810742502202318980),(280,14698127508),(282,105561237037120),(289,119860593524832),(290,767611684168060962188527058950),(291,138555177173057),(298,8560329707621518287023),(299,100615851286673),(300,2292169807269766153997007519555616),(301,77380587633858430155210914),(302,1035923583082487942),(303,1035927981732978822),(305,4612194981816908365865),(306,9335174003719268466836),(307,549495783079452719),(308,77680605177702377904586888),(313,106115020169369),(314,548888),(316,131947905556497),(317,4612122903329062166566),(323,39880511385874610157496081575452270633),(324,51177630844841242232007917163149148166),(325,307041168638452088749129302044),(327,10939588632),(328,8377635456922900705291778294169650),(330,8523364151432687296644),(331,4612231017761222754396),(332,119860593524882),(333,102266259734690),(341,1026918033095172228),(342,100617462005910),(343,968374535937269908),(344,1153060604975915181),(345,140754468872411),(346,8412679167448890130457),(348,1135037413527748797),(349,419245490366227133614272204014627229769734),(353,1052357243690878499665100554287),(354,122060220588179),(355,933444573017611153723598815285),(356,83569393983512),(357,128462463042699176935047215),(360,13208337187768711503919),(361,11363649242107862130708),(362,4612109387032487518233),(363,277331515939669825596911108140),(364,720660063086321799),(365,8855482117502895767718),(367,127008023109791),(368,13208377720165559099433),(372,1139528913493164060),(375,37782658519626953905217568),(383,277330607695589446404865884176),(384,5111783786803857670274693842927748),(387,869296994543485073),(388,810733705035423879),(389,1085469776657268881),(390,12148088979),(391,6383334645262242160775),(393,118211594543127),(394,16712081601),(395,1026942775260889220),(397,1153060608667254963),(403,767554863178799545422083964932),(409,9932873797),(411,1387141674136010772),(416,756688860037414952),(420,1139542662422372509),(428,7181353014),(436,1396149423549374486),(437,815235655328145541),(438,7084410015749225414812),(439,99516071092357),(440,115462546628741),(441,1396146124611641369),(442,2039913),(443,2535581006341135157492696559722516),(444,999917328669073543),(451,309517049787010571166800003101),(461,1085494519158989007),(462,8486430124843791212694),(463,100617461989529),(465,4464634542225271103526),(466,1711436585998581820),(469,77380587593326032367927453),(472,139101174472756),(473,869298643609600157),(474,9334921801041160978591),(475,1031449124137525401),(476,1031424932129906845),(478,136902150586440),(479,968389931113570457),(480,1000352269977598010409617891360),(481,544994935452770372),(484,209465086214248),(489,279808000370424893023302664236),(498,869299742987010207),(501,262724574358443866989537110955257699409961),(507,126457663250569),(509,4612194981816908169281),(511,279805582186631672750512799761),(522,67103316016394208050987140),(527,77380144655278989490118816),(529,9445602263833949544608),(530,126458737123534),(531,122060220457095),(532,824256599484973119),(533,93394131796240165501386805),(534,932334193576419462),(535,887298196832829572),(536,896305396087570564),(537,4279989567306056674019465418129553),(538,7896021699202881994838),(541,716156463525970052),(545,125358017388676),(550,108203030288100962368938063),(552,14942250052158476574726),(555,11363649242107862032389),(557,10921224649951651635208),(558,126457663250566),(559,126458200121478),(560,943345372842998735326683996233),(562,257522057164172480027539349524),(566,2109620683221846651329439890481184),(567,13909394532861196697679),(570,4237311749011144477127889244471517599710527534),(572,9798992004),(574,126035128849273409461723177),(575,932334193106534532),(577,257522660409538627833044402184),(579,520010609654045720836650860347833543065631),(580,13245271212161739063376),(582,1031424932129742981),(583,63145794036039534116643755205296193613),(584,19647258425752038611853334),(585,14020088513050675093573),(586,125906229543045),(592,72543150028157623897014408),(596,9298280541413728624773),(597,386275075358320680481635770393),(598,14765744324),(600,262467771732989741396790706180),(601,103366241026201),(602,108202919607636519910367311),(603,8412706207741171220638),(606,1071984270166999175),(607,129661352860747545828704270),(611,7637744768020833730696),(614,15436669071),(618,71938982410396518818496654),(619,869281050014056581),(621,968374537145335961),(634,36876296250373396186456102),(639,14362091545),(640,122060556394658),(645,122060220211335),(653,69521167678161807717236870),(662,991319),(670,968377283910877236),(673,8523427206779433664659),(675,1040449724375883929),(677,11806353092075787255839),(678,14698111124),(687,37782842865465004040388637),(688,14020088509750731038780),(707,2150173131189928875084353894891550),(711,108203030288100962167283753),(713,36574286196931572561330238),(723,111225787599526599590420497),(725,14899929223),(730,107598678058758090038738980),(731,1044961022799651021),(741,36574064795469739094106153),(742,5903674260050381160580),(743,11437445226701668032534),(744,285879038595004440879550291984990936304984975586426946),(746,14093875475599671697463),(750,37726271155449504382122829621900411479132369125442),(755,37782510923156366763040785),(758,563016481458937918),(774,100616052613267),(775,87971199082632),(776,11437445230550093045801),(782,4501550553319099662398),(789,14899929286),(790,1400688211173105726),(795,34155880939179279103795225),(796,119860593524808),(797,37783101291024319976538160),(807,7674561691126296838279),(808,1720443784716410942),(809,37480722248663321169739820),(811,37782510945682611237027871),(813,9445872508950931841197),(815,1080994217999302828),(816,136904700338239),(817,279804977834402326029422370845),(821,9298280541413728624832),(824,1720442134777831503),(826,860288146155643045),(828,8892375605650314879142),(831,131957436235982),(832,9482747981599390310574),(833,131407076188334),(837,99515802632216),(838,9187347844052901175449),(839,252559716987521837668862312452),(844,131955422757063),(853,299612925378716573780503093289),(854,8892375605649576943782),(856,1445724207446810686),(867,15237519568823499931710),(884,1711436585125765173),(887,128107198849172),(889,9335137989766461898914),(890,14765236371),(896,1711436585126035516),(897,3481957),(898,84122706968709),(902,14093821435702678134815),(903,34155954856761063452778527),(905,77380144848943670346965168),(906,1139537162514931817),(912,309519165813135867924619509791),(920,1396146124611772457),(921,37783212016539602115731488),(922,111225344864155832655675433),(923,815238953997336721),(924,824242854582845512),(925,1823994134176776196),(926,176480005636158),(927,10537312390),(928,824258248484053145),(929,126035128903311657187844116),(930,3514653),(932,37783101291044110716018729),(933,136905372770497),(934,4612208495364099522620),(935,31133566376633007601950745),(936,136902150684768),(937,1072091135268264128056886992937),(938,47757181997685029753757721),(939,3514641),(941,762635748446321472065432363028),(942,37783396443427600794361876),(943,262470492037476332793191841836),(945,3449113),(947,3514649),(949,36574286156368385428193288),(950,1026941675414061188),(951,886432171444096440866301599782),(952,122060220588185),(953,824256599686299783),(954,309519165997544756919495245870),(955,3514655),(956,3547423),(957,136905372786881),(958,210014103412795),(959,1441187618913247257),(960,2150098843603716459575852614696964),(962,1612398075589746789),(963,10957829906074121445417),(966,126035128889807458127282244),(967,3481897),(969,3547433),(970,1769972931565568044),(971,9482513769126442344500),(972,1783483730447679532),(973,720660062952112260),(974,1819512527466643500),(975,1842030525603495980),(976,84122639843460),(977,756688860037316636),(980,125908846542981),(981,8228243270603703042198),(984,118209782145156),(987,64987511328570479873548341),(990,3449189),(991,14942340130748496445506),(992,4612231017761222754364),(998,3547457),(999,104465886683271),(1000,3800484172986658979881),(1001,37783396443449041405517855),(1002,3318085),(1003,272376128562311576242564104223),(1005,37782400143611083771740192),(1006,8154023897061282119784),(1007,3449161),(1008,3514697),(1009,15385134060406556999730),(1010,108202919607636519910301769),(1011,14610298737421724516418),(1012,11806425149670295044137),(1013,3252569),(1014,945840044454871173),(1015,10268876852),(1017,14020088509750999482428),(1018,3449175),(1019,6973540362734121967669),(1020,14020088509751603486811),(1021,87971467567254),(1022,91819959591047),(1023,139104932995241),(1024,118207768846472),(1025,7121267469051774681250),(1026,1035946124077375622),(1027,756685010740740136),(1030,3514721),(1031,563016481257619518),(1033,80273342496840),(1035,3416421),(1036,3137845),(1037,87971199107205),(1039,86441664383096057816621070),(1041,3449191),(1042,3481959),(1045,563016480854884414),(1046,864771401797632064),(1047,170159960956085300133604519592278347857964),(1051,940931148534693700615275003949),(1052,968374535937269896),(1053,14765301893),(1058,3481969),(1059,963850593599782998),(1061,4501428922590230265887),(1062,819735405523927094),(1063,108202919607636518232317959),(1064,684627416702812184),(1065,80273342496864),(1068,14020390286112150470763),(1069,118209782243481),(1074,118780872779649556926545964),(1076,137454121574547),(1077,8523265057398753345686),(1082,3137895),(1083,126458266828947),(1090,702640713217089569),(1092,131956697145449),(1093,5755821039748016152607),(1095,11806353092075787198481),(1098,34156213156235533949059120),(1102,2150158270771006118243477641109550),(1108,1711436584387518493),(1111,34155954888307702462160927),(1114,307042076661112988414421516332),(1115,37783433390982034291671069),(1122,1720443784716410974),(1128,11437445226701668032543),(1130,1004418179450257556),(1133,100616455241875),(1134,7221300425026880611667086758289449),(1140,1026936177587101844),(1141,14094280846850437333102),(1145,940942028867007175288410374204),(1146,711649014467035166),(1148,968380033428299912),(1151,8412539555860442194052),(1152,968358042658701342),(1159,933444573054567718107344601165),(1163,13208364209366677250121),(1165,15302303891),(1166,120410952949913),(1167,136905372475561),(1168,1134992872366907445),(1169,4464580473187998277652),(1171,125352446599209),(1172,126457864577158),(1173,419247152002633912475140212974032112369668),(1174,4612122919272450531357),(1175,37781330218940160975044630),(1176,118210788761747),(1178,13134545706772720951337),(1180,8783169831047979680099375392399401),(1181,2292184663456931848695686485114912),(1184,4464580491880165728294),(1185,419247152002633912475140212974033521770502),(1186,1459226207484157956),(1187,262472608284849956900842233900),(1188,815239503753126021),(1191,933473892936810283072366239785),(1192,14430118095),(1196,14362288225),(1203,262474118076930293647676858374),(1207,1035946125889290377),(1208,4237311749177297981555786200275051154778791982),(1209,563016480854868028),(1210,126034354072493372836585513),(1211,8560329705974398378119),(1212,106389641527148872808505361),(1213,16643981337),(1214,16644243576),(1215,13208765033582005379170),(1216,8486470663285670854790),(1217,1819512527936544812),(1218,2150175607069564678944540447924268),(1219,131957436178623),(1220,309521886228275906565842387024),(1222,824256598612541575),(1223,1117012568181407864),(1229,36876296250373398803701807),(1230,14966956190),(1235,66497672316802844511502468),(1242,115465624150917801633693758),(1247,999917327058518166),(1252,139102650605702),(1253,1724912745834758166),(1254,16712081577),(1255,968378385771577497),(1256,120956547833989),(1257,1396163716931960863),(1258,139104932995304),(1259,262472003526792244406432153644),(1261,1116972980930379896),(1262,122610379243678),(1263,14362288224),(1277,13208422760010325221414),(1284,15237519568823500128294),(1290,20771337609745775615891122542405337132),(1295,8486529200182671515712),(1299,210014103363639),(1300,11437445232199360487465),(1302,106113409425558),(1303,7342659925882862485639),(1304,11806353092076256960529),(1308,15089914069593136472110),(1309,104465887043734),(1310,8228229759804820930710),(1311,210015110283326),(1312,1720443783440949279),(1313,2353039321721917269672125079879748),(1314,50780788071050128907092100),(1315,113945095885355379520225302),(1316,3383607),(1317,1720443783642275871),(1318,3416445),(1319,14056855885013754445856),(1320,51509734935509093791522631834990166022),(1321,16980336836),(1323,36574286156377732686512160),(1324,1589822349669490710),(1325,1153060608667254932),(1326,1396149973036736534),(1327,3383679),(1328,3137917),(1329,20771479608898944531284343423091736617),(1330,37783211921961261162004511),(1331,689133764974657566),(1332,3121521),(1333,2535603292889062664220725840937040),(1334,11363757328498918924313),(1335,4422035766125953499335997233741966),(1336,33551491928950896100589612),(1337,1157562001754161216),(1338,869282149525799048),(1339,13208364209916567396422),(1340,2150190453584585897409895756611588),(1341,120960373399705),(1342,3121473),(1343,7674552683927042113669),(1344,869283249036984350),(1345,5645379301272462032926),(1347,4501428928088258117663),(1348,83571004678216),(1349,8597047495454515265576),(1350,37783101322570959992520752),(1351,824242854582845526),(1352,15827743316089871400992),(1353,14130642861308592652320),(1354,210015110414430),(1355,63472786966907651102848931733105393708),(1356,210015110414398),(1357,1396198901304147999),(1358,1720442134173589559),(1360,1720497661054296119),(1361,1855518784765689888),(1362,4058707070319363227680),(1363,869283249036443676),(1364,37782326356633689086230550),(1365,84122639171612),(1366,34714098371530974360876913147404806476809793323014),(1367,122113314174702018944639008),(1368,11363739315200122454036),(1370,3137905),(1371,6004187518583481351833409825325064),(1372,11806208975238309601309),(1373,103366241001619),(1374,12617949331),(1375,100617260548159),(1376,299616552193046381218226233373),(1377,14765711508),(1378,3991987215781190081523141789265487285484634156),(1380,8449478085502700003490),(1381,1720437186975481918),(1382,16979828883),(1383,105015844151461),(1384,3416373),(1385,307041168527758110209454997532),(1387,725163659088871452),(1388,869294244422164616),(1389,1153060607592603709),(1390,11843354688055209811990),(1391,756688860038086696),(1392,299616552193046385068060434461),(1393,3383655),(1394,37782732329121247551463465),(1395,7268737825104515448904),(1396,116010759012502),(1397,210013029646387),(1398,103366241173637),(1399,9445872482559699689625),(1400,1040445326731427912),(1401,1400655222401368096),(1402,3121461),(1403,4612122896731656658969),(1404,4612122897831369613337),(1405,107601666485341776270606372),(1406,3456759802610970310560007358970267057571020804),(1407,309521886338902304169849552916),(1409,11806353092076122857501),(1410,35061247115800046077214740),(1411,262470492037476332793527459884),(1412,77682671352606235182931997),(1413,7895855029177391915049),(1414,1711436585662906428),(1416,118209782268051),(1418,968374535937269895),(1419,824246703410585748),(1420,309520072064607569498224345126),(1421,1697925785505423391),(1422,92365486620697),(1423,963862685743906841),(1424,1396151622304153638),(1425,2398346975799809458208),(1426,2398346975800010784800),(1427,37783211921949166332772384),(1429,6198813155830516449320),(1430,84121766518805),(1431,761196308493181061),(1433,4612122896731656716317),(1434,1134993975838253151),(1435,711652310518341665),(1438,4501428926438655279142),(1439,103366240968851),(1440,76171182117838041390874757),(1441,1139514621721690274),(1442,9482765972356721836180),(1443,445705566861910357168882196535),(1444,11363716799950899028004),(1446,100617461989524),(1447,1396149973036736550),(1448,89464348029142593159110694),(1450,115458989695109),(1451,130870057143776410199203876),(1452,1396151622304178214),(1453,7121204408210355814535),(1454,4612122897831168360479),(1455,107598124629397786098835497),(1456,9335088447419096809500),(1457,37781330218939061262123040),(1458,287221736446443471758726266900),(1459,1860038327513047062),(1460,309521886338974364513270726688),(1461,4612194981814492127285),(1462,11363757328498919055401),(1463,9445602257235269116061),(1464,117658348167263),(1465,8117382634685338910854),(1466,68915856092009268816035892),(1467,103366375415972),(1468,15975348768584749072392),(1469,3547447),(1470,4169428083101386858537),(1471,3547445),(1472,8707908163813708087502),(1473,107598936367221066481573956),(1476,851279847053607069),(1477,206716307046501),(1478,103366375415941),(1479,99517749108884),(1480,114852565098911131977130029),(1481,79172421296209),(1483,4612231017760954220604),(1484,864776896871931929),(1485,1040449725516660871),(1486,37783211921949166198513696),(1487,1396146124611698710),(1488,14093623317),(1489,4612231011163213062175),(1490,1044961022799282309),(1491,1080950779504222263),(1492,37782326356633689086279712),(1493,19647332235249081842450464),(1494,118211593625623),(1495,8117414157133750182035),(1496,62870636653085369849487502),(1497,11806353092076122742801),(1498,15790975927630359339028),(1500,89464680084040120937947153),(1501,2548009),(1502,4612122897831369687071),(1503,11437274089915827929119),(1504,14020088513050473963612),(1505,14899929238),(1506,14020088513050473570349),(1507,15385147558008749203492),(1508,7084252354570109820981),(1509,37783101313563761341874224),(1510,36876406948852788856479785),(1511,1445689568937689110),(1512,19647332212727234408218646),(1513,126038633730647414276530217),(1514,3002106140506260349597222644973585),(1515,14430011540),(1516,4280126567442128027684),(1517,1720443782971269151),(1518,855784545185898643),(1519,824258248953725061),(1521,4340886303138268294830686506049565),(1522,1720442135448969310),(1524,77380144655277888233537695),(1525,3991983132392807325053002493891056829720805420),(1526,105565935476894),(1528,968389379210002580),(1529,13171538285660035973180),(1530,2031703),(1531,118210789040275),(1532,9150553435095270719608),(1534,1040449725516734599),(1535,109413689344135),(1536,15237519568273140015145),(1537,69521167673636765599711380),(1538,170982179242088),(1540,118211594215559),(1541,126457663250599),(1542,815249399827603589),(1543,16711999717),(1544,287236245327382478658266857508),(1545,16711983273),(1546,13577312604388663361577),(1547,138550612819992),(1548,7564047874715941011591),(1549,34155954856778656981172262),(1551,103366240837765),(1552,126451958226985),(1553,11474383777786751598630),(1554,118210788794515),(1555,115461875736729),(1556,37783101295548812472483888),(1558,124807187701924),(1559,124806717800596),(1560,118210654806169),(1562,1085494519158849702),(1563,8412152194057900466201),(1565,1026940575633998021),(1566,815244452025278597),(1567,6715326495144419672197),(1568,100617462079638),(1569,13208364209916567396390),(1570,963870386419851397),(1571,279805582186631672750512873504),(1573,945894395627069972385255710814),(1575,8560329705974398599375),(1576,100617461874836),(1577,138553766912117),(1578,864791745917010068),(1580,6494006103054195196039),(1581,1080943080238358569),(1582,116010624778388),(1583,309518561313305554164122075180),(1584,15237519568272670400574),(1585,5903647235698736742416),(1586,89464311009554755215458329),(1587,9298194926832661831741),(1588,1134992872836702269),(1589,131949516365865),(1590,574474002033395903085571014791),(1592,819741998432395327),(1593,1139543212245393577),(1594,136347495702553),(1595,117654254436377),(1596,255035295425001063863829135382),(1597,68916889154720540321357977),(1598,1033125767164584837124),(1599,31133566403653505653219348),(1600,1026924081684324520),(1601,1720442135247331383),(1602,210013231210558),(1603,93091014645392451370721300),(1604,111225344864159682825822285),(1605,138003139313814),(1606,51177428023221085793878941840464576518),(1607,11806425149670160670752),(1608,1135033558257049705),(1609,968373436358566035),(1611,8412530502476195242009),(1612,1035927977974374454),(1613,968380035039117471),(1615,1117018059497611305),(1616,10920940888539839766533),(1617,1720513060794449982),(1618,13758783636),(1619,108202698242201285109932073),(1620,1720435537305067551),(1621,122060220809351),(1622,1010196854899879905402200621122),(1623,120960373399709),(1624,139102315258013),(1626,9150589481488032718968),(1627,74961333861926786544353400),(1628,16643792921),(1632,108203030288100962167349295),(1633,9150666049822886010953),(1634,1693422187489140777),(1635,232751467765222564116929134614),(1636,240188780772685948737334542358),(1637,107599010140684363347304516),(1639,1711436585461653564),(1641,1711436585461653596),(1642,9150580475938179620984),(1643,74961333834901890245099640),(1644,210014908588079),(1646,67102725648525156399825031),(1647,10920940892388331790341),(1648,968358042658701408),(1649,16712081639),(1650,11363487112520941248532),(1651,136353803935830),(1652,8449464570305636933718),(1653,107598678076773038438522948),(1654,210013029621815),(1655,13429788191944442880044),(1656,25636462686),(1657,11363433064927097757716),(1658,108202919607636518030991401),(1659,1026940575902449812),(1660,1085497268072390852),(1661,108312969494662),(1662,11806479192865621934111),(1663,869283245211238424),(1664,138555177173184),(1666,7932955736241568268447),(1667,118207567093831),(1668,118203875909655),(1669,210014103388219),(1670,1135026966958932116),(1671,1400686561704026167),(1672,2271899778577775274351287710793772),(1673,869283249036984348),(1674,981902380337037398),(1675,257511175503540295367743766536),(1676,34156213111183592139259935),(1678,4501428928088392564768),(1679,1035913684323213340),(1680,2941239),(1681,1616826354777866278),(1682,16980582593),(1683,11437274089915827871769),(1684,31133566412661804285370376),(1685,8781690634858913194150),(1687,2535581006341135292622127065735221),(1689,93091900341310668878880788),(1690,14942340134597927993410),(1691,138548666663009),(1692,4612122897830362996761),(1693,125358419640452),(1694,869295345544454297),(1695,869298643609600052),(1696,130307430326404),(1697,9335174022963003924637),(1698,11437445232199360462895),(1699,8228216242957416915008),(1700,14020088513050138124341),(1701,136905372795073),(1702,309520072839564499570479824976),(1703,6198754580444501057576),(1704,99517749035161),(1705,999917328870596761),(1706,117657945514070),(1708,105563317608512),(1709,16980582641),(1710,968382783818088601),(1712,1035946125889290374),(1714,87421443252359),(1716,14093821435703349223455),(1718,111225344837137533896237097),(1719,8523395679379462021252),(1720,108312164221061),(1723,87971199090823),(1724,9482495752528909729927),(1725,13909408048054568132653),(1726,8412530547011919970436),(1728,981897982156013608),(1730,14362542176),(1731,14430027926),(1733,815243901531111464),(1734,1441187618913255455),(1735,139104932995301),(1736,136905171460325),(1737,107598678076772488547999780),(1738,89464680079549715785760804),(1739,14130714927699797540944),(1740,36876406948852789460844624),(1741,14765711556),(1742,118210789040263),(1743,107598678099293235598630948),(1744,1396151622304153622),(1745,4612194980714980483113),(1746,14765670533),(1747,968374535467376775),(1749,4828269243116819972885765104543256983550181382),(1750,887312492832915590),(1751,9335137996365948010660),(1753,846776246755074181),(1754,127008022913159),(1756,11806353092075787296797),(1757,8560320698773868290181),(1758,14362083353),(1759,1031427680908943508),(1760,16712081637),(1761,139102650605716),(1762,8043649714781443809426),(1763,725166961448943632),(1764,869282149525799060),(1765,228706539700328),(1766,1153060608667033757),(1768,11363757332347545362452),(1770,8560081976655523029127),(1771,93091568047714663261249556),(1772,139102315061401),(1773,139102650605721),(1774,72846340790319256964374663),(1775,657599221734514785),(1776,138003609215111),(1777,819738701575299126),(1778,725163654659670032),(1780,120960708944025),(1782,968373436022988947),(1783,125908510998661),(1784,37783211921949165862780957),(1786,1441187618913443888),(1787,8855464081656862548032),(1788,1396151622304178198),(1789,1612350795918647366),(1790,111225344864159680946511889),(1791,122060489285767),(1792,707149264137011296),(1793,16711999657),(1794,860288145685758111),(1795,111225344864159681416273961),(1796,139103053660188),(1797,6678405983748827086872),(1798,711647912471830561),(1799,6678523079537558298685),(1801,131956831363177),(1802,869299743725289634),(1803,5866771764703707332743),(1805,131948912320599),(1806,6494042136800291659911),(1807,824246153117728864),(1808,16107044951),(1809,138546787590241),(1810,93091568245876895357747245),(1811,14094753691269427855407),(1812,13577312604388730609711),(1815,125351037247513),(1816,103366241173657),(1817,6678505071188846551193),(1818,3023169),(1819,9334867748498441519252),(1820,7895895594564756512854),(1821,1720442132025958439),(1822,436884901539864605),(1823,7342628397935618048132),(1824,140754200338601),(1825,1616854395545960510),(1826,111225344864159682556985361),(1827,11806425167262682431505),(1828,14093821435703147896863),(1829,15200626083974951534672),(1830,3984960646211910934569),(1832,7895967656007152246870),(1833,1080950779437441054),(1834,419247152002633912475140212972383449022470),(1835,70126220951332925597876375),(1837,77380144848956864553672879),(1838,287230501269325153310246961172),(1839,3468280652822214918176),(1840,702614322790277145),(1841,7748182557097831983063236356874284),(1842,1860053722622074935),(1843,824246703410585736),(1844,131948912320537),(1845,131951596798049),(1846,262470492037476332793661743148),(1847,34155954856764911877791785),(1849,16980025501),(1850,131956831232041),(1852,120410952949910),(1853,702645111263600673),(1855,3023159),(1856,945894393044345653132953894950),(1858,125355600846953),(1859,124807321936022),(1860,117659019255848),(1861,1396198901975277621),(1862,6641530511650326749316),(1863,1139532215585407016),(1864,138546787393623),(1865,1245271),(1866,279807697917532493240246542368),(1867,85768416755737),(1870,1139547059999326328),(1872,93997782959210404992327709),(1874,11363716799951167463444),(1876,712729),(1877,89464347903048400192700433),(1878,125908712800453),(1879,16912449623),(1882,84122639843424),(1883,77380144857966263838302384),(1884,116011228913830),(1885,1607818055877165076),(1886,139103053660256),(1887,131956831748201),(1888,1080990367291875392),(1889,9335137974922786513058),(1890,1441187618040913952),(1892,66527500697641),(1893,14056927926662725967904),(1894,11806208965891655467037),(1895,563003284097769503),(1896,15237519568273610039358),(1897,51177732271744540592822693277680771078),(1898,125352446599264),(1899,1157564208629350464),(1900,105559626539072),(1901,287231407963689860433635999773),(1902,100062068400182),(1903,12214526006),(1904,92365487005736),(1905,96718677764131257546350633),(1907,10201342039),(1908,10201260104),(1909,500914421643819640010504582637496452988972),(1910,2097239),(1911,1139547610359300264),(1912,85768417239068),(1915,7010586998011171962910),(1916,118209782161503),(1918,1049454174516191380),(1919,9298127371192272715900),(1921,131406069620886),(1923,16912449657),(1924,8449613206687204286623),(1927,287221736446443472858439196697),(1928,11806208975237504294929),(1929,262472608284849956900372332588),(1931,138553297854620),(1933,7748321630426986422324),(1935,37783211921949166198325279),(1936,37783101282033065653624863),(1941,107598678099293235598630980),(1943,108206203155103788065808425),(1945,14899929111)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2652806 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xdc0278c971639 0x13e7018001181e 0x25544db8bb91125 0x1d843b28b670f1e) (w 0x714037820d02a6 0x7dc2f0802f185a 0x133c2c58c0900a2 0x11e42b784c309a2)) (q (w 0x37408680cb0222 0xa6477e845302f2 0x158c2b38707056a 0x13c0a5872d007e) (w 0x246c03a8e030002 0x2c36e85e3181e 0x257a017c6df0c32 0x13dc15a406f963a))) (q (q (w 0x4396802f007e 0x303c048804f1c06 0x55c36f86190dba 0x12ac01f89f0805f) (w 0x27944ad89ed192e 0x186401789e31352 0x380c0008c0f0dbe 0xbe0ab8091009e)) (q (w 0xfe0a98b670ec1 0x30fa04dc56f0c55 0x5e43158d3b0b16 0xa640d984f708a6) (w 0x15a4671866b1236 0xbc2b5810b0aca 0x1d41a68091009e 0x55c70180010296)))) (q (q (q (w 0x13e00b8298805f 0x2462298e571e05 0x1b9404b838719a5 0x45613c889e812f) (w 0x1dd20a3c5330001 0xe2c78741b38cda 0x6f61be8966836b 0x36942178bfd02f9)) (q (w 0x2c27b85011b36 0x52c7498c77038b 0x15ac56685ad0002 0x158c2b3804e83ef) (w 0xf440da8e968533 0x401786d303ee 0x85c00041f780ea 0xdca0fbcd2503ee))) (q (q (w 0x71210bc88116f6 0x6d44718acd0ad6 0x1b745398d8507a2 0x1d42d686d303ee) (w 0x1bdc01780010296 0x14cc6078a02836b 0x6d460789e50002 0x259c15f82da836b)) (q (w 0x157a0e2c5c70466 0x37411841d183a2 0xad62fe837683ef 0xdde3728d0f1bf1) (w 0x366a1c3c2d511f9 0x1c0447984370aa2 0x1c0c1cc86410bf6 0x29b45bf88730f5a))))) (q (q (q (q (w 0xbc18f81b5141e 0xfc64f1800100ea 0x18fc6b785891701 0x1bf42d486150952) (w 0x1b4434283f11406 0x24dc5bf88730732 0xdcc48382df0dca 0x283c53687a71492)) (q (w 0xbc03a831f036a 0x7444d643f18002 0x27cc1f88a0b0ef6 0xbc0008075140e) (w 0x20e8c1b5141e 0x2be401743f198ee 0x27c21f9c00100ea 0x7440da83f3028e))) (q (q (w 0x5e416f8144828f 0xd34004800706e2 0x13dc000814b00ea 0x40da80868013) (w 0x20b45fe8386810f 0x34ec18b80f70ade 0x13dc4928075005e 0x236460780010012)) (q (w 0x15a400b41d1810e 0x2e7200bc0cf0dea 0x2d9406e8ac30aa2 0x7440ef838d0cc2) (w 0x1b440008075063e 0x33e0178147010e 0x12a404883010d01 0x16a430a8d9103a6)))) (q (q (q (w 0xbc19a8075069a 0x246701877b036a 0x24c423c8bfd0245 0x3dc74b41b589ee) (w 0x6d20e8c4590862 0x34ec2b781d105aa 0x403a802f062e 0x21c048800b09ee)) (q (w 0x21c0048e96810f 0x21e0a380cf0002 0x31b4627801710a5 0x238c27b80091c06) (w 0xd342d48615126e 0xdcc483401780ea 0x214c3d38bfd1492 0x257c06e80f705a6))) (q (q (w 0x13dc0048e031a76 0xbc18f88e31406 0x21c00b800100ea 0xfc44f94001828e) (w 0x1bf2000c0370002 0x2636883971c4a 0x1794226899b012d 0x333a00bc6e50cce)) (q (w 0xcea017c8c514c2 0xc7c2af8b0d030e 0x12c201bc3930da2 0x366479586e90436) (w 0x199c3208d9f1336 0x1b945e286d1102e 0x17944628879149a 0xf5c358877e80eb)))))) (q (q (q (q (q (w 0xdcc1ef862c810f 0x25e1e8892e8123 0x29ac43384df0bb9 0x199c32085e51782) (w 0x1742067c6e50b4a 0x33c2ac85970912 0x17942d288c50ce2 0x33e33386410dca)) (q (w 0xbcc32282191821 0x61e11d8d94828f 0x55c18e81010689 0x100c6fc835106f6) (w 0x73c44087cd16f6 0x16c47b88071952 0x4d4097812912a6 0x257c333806f115a))) (q (q (w 0x1c94391895512d2 0x444000896312da 0x16e37b86dd00ba 0x6d644088291369) (w 0x22b20e8c3af02ad 0x369440341d38a66 0xb7e756850485ab 0x2d3a180c5691b35)) (q (w 0x12cc0ab431796f6 0xe1e2f28cca86e3 0x1b3c0678a6119a5 0x4a45aa8806819f) (w 0x3fc51681651aee 0x10921d7c4f703e2 0x37a46868f170a7e 0x13dc00081570682)))) (q (q (q (w 0x2f0c09788f687e3 0x297c38c856f0af6 0x234c1f888a910ce 0x199c3728e89075e) (w 0x257c37b800112c6 0x1bc456831512d2 0x85e10b8ca880df 0xa641d7cead1b35)) (q (w 0xfce58e88ac87e3 0x1be0378d2512d9 0x55a200c12f1b91 0xf7c52e443195da) (w 0x1084761841c890b 0x2dc02a8928883b 0x2de266808b1762 0x22b2210c1091655))) (q (q (w 0x42c0ab44898f46 0x1bdc022838d0217 0x3ab467c404592aa 0x10f44b044a98caa) (w 0x154462f8d9b1722 0x21cc4408b0d0e32 0x1b94000896312ae 0x2f0c2b78e5d0796)) (q (w 0x23dc58289530282 0x374368838d1d9e 0x1bc4aa84f70312 0xc7460583628957) (w 0xf142558b7f0676 0x361c5e1856f1cba 0x458289530282 0x23dc368838d08ee))))) (q (q (q (q (w 0x1bc4aa896d1d9e 0x12ae27b818901ba 0x12ac0ec81df0911 0x1bc4aa84f70312) (w 0x13dc0828cf68913 0x1b7c30f847b08ee 0x416244815707e6 0x26fc291805f0a35)) (q (w 0x2a42244c1351aa6 0x7644ad8bb509c6 0x16ac469856f0aba 0x25541a08adf01fe) (w 0x11406e810512d2 0x25b403784f70312 0x12ae3688742820b 0x416744810507e5))) (q (q (w 0x23da07ec0fd02ad 0x5e46c085891d9e 0x13dc56f8cab0266 0x414770895d0682) (w 0xd064b6806f12aa 0x23dc3bf83d70e79 0x5e42b78d810b12 0x13dc03789551786)) (q (w 0xf5c2bd873c87e7 0x25c0ab44b18efe 0x4fc0a08d8b12a6 0xfcc08884b111ee) (w 0x1bc022895503be 0xd04456810512da 0xfce51d8156808b 0xd044568045163d)))) (q (q (q (w 0x21dc2198c02808b 0x234c44688ad025e 0x7640f081df11ee 0x448c81bb039e) (w 0x1b7a1a0c06f12aa 0x2aa40ab837b1dfa 0x354c0888953012e 0x13dc03789551786)) (q (w 0x195a04bcac30aa2 0x201c4a98a7f1a9e 0x4a4099813511ee 0x5e44a8858b09a2) (w 0x25c29f8d811a1a 0x13dc082834112da 0x256c0228ac30aa2 0x25e2c58d80808b))) (q (q (w 0x1164ad804503a5 0x35f2082c32d02ad 0x29462e86df0b76 0xcb628386c50a1a) (w 0x196a1a0cb8d02ad 0x87c0ab44338e4e 0xd0e1a18156843f 0x55a1a3c34702ad)) (q (w 0xe840ab4345868a 0xeb61d681568743 0x43a1a5c34b02ad 0x41c0ab410f866a) (w 0x3d607a8156820f 0x55a078c0f102ad 0x4040ab40f981f2 0x43608681568203))))))) (q (q (q (q (q (q (w 0x55a111c22302ad 0xcac0ab43298652 0xe9e1d381568657 0x55a1d4c3a902ad) (w 0x8b40ab4225844a 0x8be19a822e845b 0x55a1ddc3bb02ad 0x2b640ab44b194f6)) (q (w 0x132e5bb81568967 0x55a269cb4502ad 0x2d340ab45039712 0x150660f81568a37) (w 0x55a2abcc2702ad 0xac40ab458d9862 0x165e5c781568563 0x55a2d1cb4302ad))) (q (q (w 0x31040ab45d198aa 0x177e60681568bbb 0x55a2fdcc2f02ad 0x324c0ab45fd9962) (w 0x186664081568c2b 0x55a316c91b02ad 0xee40ab463d9b16 0x196e6df81568773)) (q (w 0x55a32ecdad02ad 0x37b40ab46619b8a 0x99613281568cd7 0x55a340cd5102ad) (w 0x9cc0ab46b19bd2 0x1ae64a4815684e7 0x55a186c30d02ad 0x12340ab46eb91fe)))) (q (q (q (w 0x1bd663d8156891b 0x55a38ccc5102ad 0x382c0ab473d9a7a 0x1d1e71981568e87) (w 0x55a3accabb02ad 0x38c40ab47619ce6 0xdb619a836c8ecb 0x55a3b4ce3702ad)) (q (w 0xcd4746477b9c1e 0xd261a481568f47 0x55a3d9c335168d 0x2af40ab47f19dfa) (w 0x20765648156900f 0x3062416c33510b1 0x1d040ab4831866a 0x1a2e34581568e83))) (q (q (w 0x55a184c3350611 0x30f40ab4335892a 0xab61568156892b 0x55a055c0ab02ad) (w 0x2f7c0ab48359b66 0xdbe1b78156907b 0x55a421cce902ad 0x1a340ab439f873e)) (q (w 0x216660b81568d1b 0x55a21ac43502ad 0x2dcc0ab436b86d6 0x221e59f815690c7) (w 0x55a143c28702ad 0x2940ab47378e6e 0x227e6578156814b 0x1daa0abc32d02ad))))) (q (q (q (q (w 0x20aa196c60705f2 0x15a4027476b8bea 0xf6452845658aca 0x28043928e409147) (w 0x23145138f12919f 0x139c44a48f38cce 0x336444e48ff85f6 0x11bc34987f906ce)) (q (w 0x211442b8a4d0f82 0x297c54a880f10ba 0x1b2436b890f10aa 0xf8423a446f8dca) (w 0x15fc2c2858707b6 0x3cc3fe884688eb 0x161e547815f06c2 0x5ea3fcc6cd1581))) (q (q (w 0x15d4504417b8a8a 0x14fc24e898e8a8b 0x157452788a8893b 0x246611d8ba8913b) (w 0x101c1c583c507e5 0x1ea2203c2f7191e 0x16bc5b147a98206 0x1b3c1e8831f16d2)) (q (w 0x64248dc38d0dca 0x2332492cae314be 0x1f4c49189298732 0xd3c35b8ca68fa7) (w 0x218442a8b7b15c6 0x9ac15183a49263 0x24c2135c20f072e 0x3bc71c42a38476)))) (q (q (q (w 0xd4a498c15f02c6 0x259a49ec2390236 0x2dfc1448dab0712 0x37e41b48ad28513) (w 0xf443e68b7b0806 0xc7c1c580d286d3 0x34c35980209293 0x3cc71c402187a2)) (q (w 0x22640f4815f1cce 0x27d423e87c51766 0x1b74096872d0c3e 0x178c1c686f707f2) (w 0x3b3c48286df1aaa 0x25364ae8ae51326 0x8f466f832301d9 0xff41358ce516da))) (q (q (w 0x77c2cc8a3f152e 0x389c33887bf155e 0x1e4c5bf8a4d14be 0x215424b85530f9a) (w 0x1f044b9886110ae 0x25344ff85f50dae 0x1b444ae89c113f2 0x339a076c6e5071a)) (q (w 0x3b607689f70002 0x1b7a135c95913e5 0x1fbc4ff83fd8fe2 0x1fbc1a286c504d6) (w 0x12c62a884b08b33 0x1b2430583c90dfd 0xf264f086e512ba 0x1ae45478be314cd)))))) (q (q (q (q (q (w 0x29124a6c1f502be 0x253422084171aee 0x1ca44f989fd09c6 0xf244ff85570dba) (w 0xdec13987ef0962 0xec450081d111c2 0x35e436e44b193c2 0x27ca2abc7ef13fe)) (q (w 0x211c2ab83c90aba 0x12c436284fb066a 0x744470837b04e6 0x26ac2cc83b11402) (w 0x2dc444e8a008793 0x25644ff84b19a4a 0x7d4470889909ca 0x6ec0f581f113e6))) (q (q (w 0x27841e489ab1aee 0x226427284b08aaf 0x7c44f981f511c2 0x26ac1e481bb03d6) (w 0x20c32b88ce8963 0x28020e6c0ad039a 0x8ec5de85999a4a 0x233e00089f712ba)) (q (w 0x1ca444c82790399 0x27cc4678e410102 0x5945478a671326 0x27844d584b102be) (w 0x211c27d85070aa2 0x27fa0e6c3c90aae 0x17120e6c1cd04d6 0x29ac0b2863f0056)))) (q (q (q (w 0x12c436889f309c6 0x178c4fe86e50cce 0x1d2c4fb89e11402 0x27fc0008d250dbe) (w 0x154428486c104d6 0x26ac0e687a90882 0xed45f441cd8792 0x226213cc727083a)) (q (w 0x20944fd43b597aa 0x199c20ec7b909ea 0x13d2258c3d116b2 0x27fa2abc23b07a2) (w 0x2cbc69d45c5939a 0x171439648cf81fe 0x25364ff86dd0dee 0x211a4a8c4fb1a75))) (q (q (w 0x359430781650206 0x24ea4a9c08103d2 0x24c24abc2fb03c2 0x23841b481ef0222) (w 0xf471e88810712 0x254c48281cf1ad2 0x12c411f89571132 0x199c1e889f313f2)) (q (w 0x28043ff89fd0bde 0xda64ff800113ee 0x131427c84770141 0x8941728d3b0cfe) (w 0x311470e824b013e 0xa344a983030292 0x1fbc1868e5102c2 0x2943838834813f))))) (q (q (q (q (w 0x7e40d18a670446 0x5940b081ad013e 0x1b7418687691ca2 0x24cc1b487610fde) (w 0x1ffc1a689ab0002 0x27844ff894d1402 0x15cc67e83d2813f 0x238448281d90b42)) (q (w 0x86444c825712a6 0x20342d985a70d22 0x21c43e687bd108a 0x10e4439886d10de) (w 0x16944e08d2f0e02 0x19041c686d30bd2 0x26ac2e289fd09c6 0x27c4c98c1313ea))) (q (q (w 0x44fb89f313c2 0x3fc1da40a193fe 0x2842ae88e104ae 0x27cc1c685c513fa) (w 0x304c4fa85e91356 0x27dc4f0809f1326 0x2382050c9ff0002 0x2ba42028dd91612)) (q (w 0x24140c2812d05a2 0x35a43be844b0466 0x2b8c52f8dfb1886 0x37f4424883f0f9a) (w 0x27cc4fc82fb03c2 0x27842f485a504c2 0x27dc33381470dba 0x27d436989fd0002)))) (q (q (q (w 0x28450087ff1826 0x26ac04f899313fe 0x238471e89048143 0x28444c825712a6) (w 0x27c4c989ab13e6 0x10d454787728143 0x17420a4c3290202 0x2840a4883d151e)) (q (w 0x353204fc09f1326 0x278447084e30aba 0x190436789f301fe 0x27f400089f70bca) (w 0x1b744ff809f0e52 0x2864ff8c1313ea 0x290a0a4cc1313fd 0x27842718d4d0666))) (q (q (w 0x27f432085e50cce 0x27d42d286cf123e 0x44fb80a10292 0x166404f89ff13e6) (w 0x206a04fc09f13fe 0xbe444a40a1988a 0x5262f8866709d2 0x27fa0c2cd5b13f9)) (q (w 0x34644d541ad9ab6 0x199c04f895d0af6 0x27cc4ff800113ee 0x6b44fe8d25051b) (w 0xb9650081bb13fe 0x27f217cc38d1755 0x2274274830d862a 0x7c40fa88e11132)))))))) (q (q (q (q (q (q (q (w 0x27c4ff80ed1356 0x68c5b882e50376 0x2ec585433393e6 0x24c1bd80310fb6) (w 0x5640d583410a36 0x2dd40888a8f02aa 0x1b7c30f869b0d3a 0x28fc44087790dba)) (q (w 0x257434689ab07ae 0x68c5b881bb013e 0x27fc19982e513e6 0x27d440e88428127) (w 0x24c4fe8263051a 0x6ec04f895d1266 0x27cc0d18b7105ca 0xccc4ff800113ee))) (q (q (w 0x15744bc830c8127 0x7c40fa88e11132 0x20340d18b7113fe 0x24c4c98a4b10fe) (w 0x36a0aac9f305ca 0x223c72f889903de 0x22043e681551356 0x24c4c9823b1496)) (q (w 0x27dc0d182e516e2 0x25744f989ff0002 0x1d02049c1bb013e 0x26ac04f893301da) (w 0x24c48289f303d6 0x448c89f682ab 0x27fc2ae80db0376 0x78c47081551326)))) (q (q (q (w 0x7ac4d5809f12ba 0x5564f98093120a 0x55450080011ddd 0x35b20acc09f13fe) (w 0x2ecc0d5c7c9108a 0x23840f589ab0716 0x44fb85f703c6 0x2264272809f12ba)) (q (w 0x27cc049890503d2 0x28040ac8d8f13fa 0x27da172c9ff02aa 0x27f44ae80010356) (w 0x8ec26589928357 0x25741388ab7041a 0x126416786528667 0x212405a80b30d2e))) (q (q (w 0xccc3c887930eae 0x1024766836706f6 0x44fb81ab1462 0xb944fe895d05ea) (w 0x13940ac85ad1b1e 0x44fb85f700e2 0x27c4ae89f313fe 0x23840f589ab0376)) (q (w 0x24140f4889903c6 0x27840aa8a010126 0x1e4c22d83608127 0x255c0968849078a) (w 0xa3433389051c0e 0x27fc1fc800113ee 0x139404f895d00e2 0x27844ff818513e6))))) (q (q (q (q (w 0x5cc02b88468167 0x23842b7815b01f6 0x101c625832f1c72 0x297c1ae8bdd06c2) (w 0x20fc1e287cd15c6 0x381c49d812d1092 0xa342718667120a 0x2cc44c81ad13fa)) (q (w 0x27cc00089f713c2 0x27c1fc809312ba 0xbdc0c2405793fe 0x27fc04f895d00ae) (w 0x2414096893080af 0x7840e788e11132 0x24c4f9805703b2 0x24d4012804080af))) (q (q (w 0x27d2020c31f05a6 0x1e3c41280411b82 0x1ee44fe8ad1102e 0x8ec5ac84b10f6a) (w 0x44fb80571326 0x15e04f895d13fe 0x27cc02b80ed1401 0x15e4ff8375013e)) (q (w 0x27fc4fe8d5b1401 0x157455581568167 0x27fc04f89f30aa2 0x29c33d84d4816b) (w 0x345418580bd09d6 0x6641b5808308be 0x35dc1d385030ad2 0x8c40ab815f02ca)))) (q (q (q (w 0x27c000893306e2 0x15c07e89ff0126 0x8ec59140a793fa 0xc741948993017b) (w 0x27dc04f895d00ae 0xfe406d89ff0002 0x29c47081d90166 0x177c37540ed93e6)) (q (w 0x370404f80570126 0x3b607689fd13fe 0x76407689191325 0x27dc05388e101b6) (w 0x25744f989ff0002 0x2cc05a83f9013e 0x73c5e840a780ae 0x2382059c11114ce))) (q (q (w 0x18c07e8d1703b2 0x15c049816302be 0x29c17b89f30be2 0x44fb895d0476) (w 0x2ca06dc09f13fe 0x24c06d82870142 0xbdc4f9868500ae 0x27dc4ae823b014e)) (q (w 0x27c4c989ff0002 0x177a053c99307a2 0x15c05383290126 0xd7c3fe84348167) (w 0xca40598a8f0ba2 0x15c1fc8093014e 0x24c3f7826480af 0x29e4ff80571356)))))) (q (q (q (q (q (w 0x27fa059c09306e1 0xbc447940db8dba 0x1dd46a6869309be 0x15c439e8993144e) (w 0x2114462867116e2 0x1bfc433886f14be 0x26ac4f989c113f2 0x280437280b500ae)) (q (w 0x25742f88667014e 0x27fc00089f7013e 0x1b3c1e489f4816b 0x36c39489fd016a) (w 0x2cc1bd8d3f057e 0x27fc49980a71402 0x1d6a053c0571356 0x73406e81030b0e))) (q (q (w 0x19440fd83c513ea 0x27c4ae800113ee 0xc344ff80570126 0x21b45bf8a5f0f7a) (w 0xe64454887310ce 0x15c4d580a713e6 0x107430840b393fe 0x2cc2cc40b58476)) (q (w 0x2ce4ff80571356 0x27fc02b830d1355 0x28045de890481b7 0x27cc4998aef16de) (w 0x2cc47080571356 0x44fb895d0476 0x2de2076c09f13fe 0x87444c884900e2)))) (q (q (q (w 0xf7c48289e103da 0x27cc4998667016a 0x2cc47080571356 0x257411d80db0be2) (w 0x27c4ff800113ee 0x732076c0ed05ce 0x2cc470805701fe 0x28041f589f502ab)) (q (w 0x27044fc80ed0e4a 0x15c4d5809313e6 0x44fb809f12ba 0x2dc413140ed93fe) (w 0x55407f89f5162e 0x238406d895d13e6 0x27dc04f80930166 0x26ac2cc89ff0002))) (q (q (w 0x29a02bc9ff00ae 0x15e02b899301da 0x27e4f9809392b2 0x283a053c23b1649) (w 0x1adc2c740b3871a 0x2b8c679833b1286 0xe64430885516fe 0x282c4718a07198a)) (q (w 0x36e366895f140a 0x84c35b858f1255 0x3b619b833b041e 0x28ba06dc0db141d) (w 0x396c2d1415580ba 0x1ec41f941578e0e 0x25e2c4809682b3 0x5ce4af853112b5))))) (q (q (q (q (w 0xb520c2c6cd1bad 0x162c09f81391d1e 0x66627b862b0a42 0x87444682e70175) (w 0x37ec571883f1bfa 0x17a403789550cce 0x25a205dc00112c6 0x126c4b080bb1ab6)) (q (w 0x141402a84a71d5a 0x25c4af8e8f08ba 0x256c27b85890b16 0x40cc84cd088a) (w 0x147a04bc17312d6 0x13dc0cc809700b6 0x25aa02dc17312d6 0x234a04bc1731ab6))) (q (q (w 0x2554210863d1c7a 0x2ee0b9896b00de 0x138c0ccca931c91 0x2b0c04b855112d2) (w 0x258c0e7857b0176 0x25ac03789550002 0x256c02d88f702e6 0x28e43f7409792be)) (q (w 0x33bc4568ac31066 0x168434885330aa2 0x138c20182ed05e6 0x1bdc4b281cf1276) (w 0x199c75f83d712b6 0x21f442288810f9a 0x25a4724887f101a 0x32ac2b7800112c6)))) (q (q (q (w 0x1bc4aa84f7012e 0x16c47b817312d6 0x74a05dc5ad12be 0x11144af85210266) (w 0x25a405d8961115e 0x1bc4aa800112c6 0x32ac2b7805b11ee 0x13dc0b9896b012e)) (q (w 0x5cc4b58d5b12b6 0x16c022895e80b7 0x12a022c17312d6 0x3a22025cbdb07ae) (w 0x2d22022c95f008a 0x12ec3be405b853e 0x132037cd1105ae 0x1c6c3ca86af0fb2))) (q (q (w 0x33ec2e0404d9a16 0xb4456240978b7e 0x2d3c0248a5c8177 0x6ae18f8a9a82e7) (w 0x21920d6c2230695 0x91452e8783079a 0xe18f8003018a 0x3992062c66711fd)) (q (w 0x37ea0e6c7c30d52 0x38ec5a741d38406 0x7b61ee8a4914be 0x22e40fdc5311179) (w 0x83e29888b88407 0x50c12983ef06c5 0x2b8c52f8e80848b 0x349446442538cce))))))) (q (q (q (q (q (q (w 0x2322132c8bd041e 0xa45eb420f841e 0xa1e10188c88053 0x14a4464428d8dba) (w 0x366427188b8853f 0x231c2f1857b0c82 0x1ca436f88c1117a 0xa3414386e50002)) (q (w 0x229c13288cb117e 0x4107428d87d2 0x36943d842bf917a 0x80c60988c8859f) (w 0x2f3426f882e85a3 0x1b946cc86fb0dd2 0x361a16ac5f10da2 0x149c05b88bb0f62))) (q (q (w 0x8ac0f988bd1172 0x22c16a863f057a 0x1140a48883060e 0x22ac13a88c705a2) (w 0x24b4452829d1186 0x15ec51f8879149a 0x2de46088cb117a 0xecc05b874b041d)) (q (w 0x22f42bd892d114a 0xf14146881d057e 0x22ac70a83e307ce 0x99446583e9114e) (w 0x5265d086fe816f 0x84c0768a790085 0xcdc35b83210646 0x2992021c5f70676)))) (q (q (q (w 0x180c23e40ed8aa2 0x1b5402b8d548457 0x1f14581426593e6 0x365c38d428d95a2) (w 0x178c332861c853b 0x397215fc6a70d46 0x190450542d18716 0xf7c3728297057e)) (q (w 0x283c62985ff09e2 0x278c5018f17141a 0x2a040fa8413132a 0x4d436e83b10572) (w 0x1e5c32e81650966 0x34ec0038b551ae2 0x128c2a884f70fde 0xae604f86b10b1a))) (q (q (w 0x7441d0817b0cd5 0x1ac4104865d085e 0x5ee3f784010b1a 0x58415fc0551b0d) (w 0xae216ac7ef0266 0x163416a817b0882 0xa1402242b9813e 0x56640e8158850b)) (q (w 0x3082112c2250089 0x240a172c927186a 0xc1e52582ed8a62 0x1b5a147c28f127d) (w 0xd1a186c6c91636 0x2642191c0f1020a 0x1fbc0b043338a62 0xdec7428b968683))))) (q (q (q (q (w 0x14f40bd8f1b0882 0x1b242c684f705aa 0x4565c9811486c7 0xae404f87ef06c5) (w 0x8b6116883486c7 0x27a1b3c81d07e5 0x19742c6436985aa 0xda604f83690fde)) (q (w 0xd8e1b180ab0762 0x1fbc1b5c2d50a79 0xd8a1d0c3b106e3 0x1ec23c436384e6) (w 0x348465343a79036 0xd9e09a83668767 0x228432b84e513dd 0x6ec0f581f51226))) (q (q (w 0x5ee16a817a876b 0x195c27286b91141 0x157420089130386 0xed40bd89ef0202) (w 0x74405588ef0aba 0xd9c4d083690762 0x252c15c809f1432 0x4d42ee42d586c6)) (q (w 0x10044898a4b1342 0x157437f886714be 0xdec0e88d3f11de 0xd9e37281011296) (w 0xdc21b4c8791495 0xae404f86cf06ce 0xe8405542b986c6 0x276a15cc09f0572)))) (q (q (q (w 0x5ea1b1c1290266 0xae604f82d50572 0x163216aca4b1205 0xae40bd86dd0f2e) (w 0x7d416c417b813e 0x381c129883e8573 0xb6633383d10476 0x5921b3cbf502f5)) (q (w 0x5fc37a43718a82 0x1c44f1417f8336 0x66e44d820d065a 0x2fd2196c52d02f5) (w 0xe86055817b1a4a 0xed63b286c507f9 0x279a1e4c52702f5 0x8ec39043d38002))) (q (q (w 0xf241da89ee87bb 0xf266098044876b 0x5c11d83e39406 0x2dec526882306ae) (w 0xc74440887910f6 0x160c52083df140a 0x241c0008345023e 0x283450388e3132a)) (q (w 0x5ec0a58275076a 0x5e1d0817b1c42 0x5c08fc3290ec9 0x7d4294819a802f) (w 0x1864022819b8846 0x1cac364834b04e6 0x388437b80170daa 0x66a1dac17b0742)))))) (q (q (q (q (q (w 0x196c1a280450656 0x1b243958e21076a 0xe8437b80170daa 0x1e6a00bc34b02f6) (w 0x66e44381f1035a 0x7c41a5803102fd 0xc4116879a8063 0xd14443832b0336)) (q (w 0x173200bc01703e2 0xdc400b81eb1aee 0x11e200bc01703d6 0xc66bb81650056) (w 0x5e00b831506cd 0x306a0bfceed02f5 0x9cc4f180450476 0x43948a051c42))) (q (q (w 0x241c2c1899507be 0x5fc0bd8bf502f6 0x279c1ee89908337 0x149c3428e7518c6) (w 0x5940508083015a 0x2ac13980451aee 0x5ec287819b082e 0x5fc342872b0002)) (q (w 0x2fd2050c0170762 0x5ec0508e210e52 0xdbc04140a182fe 0x105c39b8d7702ca) (w 0x2b60bf80a1002e 0x105c6e484950875 0x2845ad801702fe 0xc7434040a1815a)))) (q (q (q (w 0x105c0938030815b 0x38541cf86dd07e6 0x28400b83ad0412 0x5c19689ee802f) (w 0x5c506817b0a4e 0x11200bc7ef065a 0x21d467a403180f6 0x28633385f1118a)) (q (w 0xe9a0bdc57b1139 0x7ac09788f910ee 0x4a443b417f8002 0x5fc484419b8002) (w 0x25bc47c417f9826 0x25ba0d6c001025e 0x82627b8b551dfe 0x4d44028c0904d1))) (q (q (w 0x154425b422d89ee 0x1144068c130b42 0x268c654870f10fe 0x5c4f884e3045a) (w 0x28d4333814b051e 0x2cd451286dd0e52 0x13dc0d689150386 0x82450780c311e2)) (q (w 0x15a061c0011a4a 0x30e36a80c31d5e 0x2814104c52713cd 0x30e69280c284e7) (w 0x228c0638ca10679 0x1e243d3844f0372 0x15d42a280a11846 0xc7c36882750a4e))))) (q (q (q (q (w 0x199c11d86e509ea 0x2792063c0450be2 0x30c32085271826 0x23940f888ce865b) (w 0x231443c8a4d1152 0x304c0bf84f70af6 0x1b5400b832d00ae 0x280a196c0c30c82)) (q (w 0xcb460980c30c82 0x1a442718a02865b 0x1b7c60985e313ca 0x30c2868437070e) (w 0x1a4427188e2867b 0xcf407f88df0bde 0x1bf437d83990aa2 0x1b444338815107e))) (q (q (w 0x241a19ec0170186 0x1ec0898a830256 0x40c065847900ae 0xa3c36a83f901e6) (w 0x1ee061814b0002 0x57c23c8125120d 0x52c67f81fd1aee 0x13dc3c2851c824b)) (q (w 0x4942ba805702fe 0x15bc57186d500f6 0xcb419e8a5f118a 0x1ee06186e50cce) (w 0xf7c02b87711329 0x15bc03d857b0b06 0xcf452f8651118a 0x30c37286d5065a)))) (q (q (q (w 0x12244ca407b8cce 0x1f3c75a41258002 0x26544838b171cce 0x15c2c18cff0257) (w 0x23141e2856f024a 0x30c36a814b0ca2 0xfa4095412580f6 0x160c67f8995120e)) (q (w 0x37472a412b8296 0x238c208839902be 0x14640888a2d06c2 0x1ad41198237047a) (w 0x278c22487e50ba6 0x9d44ca8a070dba 0x5c06186d10296 0x2dfc2f886670256))) (q (q (w 0x21ec41187f51102 0x496092807b008a 0x4ae09a896f0459 0x15c36e84f7132a) (w 0x49636a8001024a 0x5fe27b81ad120d 0x1d7c526883f091d 0x208457182f10eea)) (q (w 0x174c53185810afa 0x281c4f184490142 0x199c372814b04ea 0x37420fec23b0be2) (w 0x1b445688a4d0292 0x33d428b88c48293 0x1ed4410887906a6 0x8b611d85f10cce))))))))) (q (q (q (q (q (q (q (q (w 0xf640bf81fd00ad 0x49413380b507be 0x1b9400b86d10daa 0x1142f886670186) (w 0x18bc5e5412580f6 0x1142f88575018e 0x3fc6f7890082ff 0x6b448488cd145a)) (q (w 0x1064173817f00ae 0x1b540a5814906f6 0x2d41e287490dca 0x22a455385f10cce) (w 0x11411d8bbd149a 0x5c09280c300f6 0x15c31980c682ff 0x5fc27984f70fc6))) (q (q (w 0x1b9436886d50296 0xc7c092807b0186 0x11146c340c7802e 0xd4c67a80570222) (w 0x31c3da8821045a 0x1b5400b831f0476 0x1142f886670186 0x122447d40c780f6)) (q (w 0x4aa0bfc56f0af6 0x4ae27b86dd0002 0x4cc5eb84410451 0x235c51680ff0336) (w 0x2934454812b132e 0x5fc462826310f2 0xa3c00b84f7035a 0x114061814b0002)))) (q (q (q (w 0x5fe063812500f6 0x95c08a8c5b1519 0x2934454899111be 0x44c2ba852710f2) (w 0x494063817f00ae 0x199c03d80450be2 0x1a1406186d5002e 0x31e293805680f7)) (q (w 0x279c50286d50256 0x15a092c07b0002 0x4ae2b785750ee2 0x15c0bfc4f70359) (w 0x297c52585271216 0x1b5400b88a910ce 0x279c09289990186 0x31a0d6c07b0002))) (q (q (w 0x28b44f386d5025e 0x403d81ad11ce 0xf7c4e58a4a83fb 0x4440fe890b045b) (w 0x30c0d688e7145a 0x4944cc8017063e 0x1ec502807b0002 0x45444e407b8002)) (q (w 0x6ec0f881f511da 0x2c544024125802e 0x149c4cf8057035b 0x400b892d07be) (w 0x24442bd81250daa 0x30c03d83bd062a 0x7f609a80c6824b 0x7f44cf831f0459))))) (q (q (q (q (w 0x4944768a2d0222 0x1b5400b83151222 0x30e061807b077a 0x1b54061817f018d) (w 0x282a061c07b077a 0x1ec0618125862a 0x30e199899480f7 0x237a0bfc6590d45)) (q (w 0x388c49681fd8a62 0x36c110827c845b 0x1a0c0bf8e13045a 0x38541f3840d04b6) (w 0x30c1348361078a 0x52c147801704ea 0x3740b18a2d0076 0x96c51b40db82c2))) (q (q (w 0x9a41b0889d07ce 0x26844508a0d09ca 0x110c06d88ef13de 0x277427885490a0a) (w 0x5e42b7899d0b22 0x5c6558c091b0e 0x6ec51682b900f6 0xa3c114813302c6)) (q (w 0x36e47c88010296 0x5fe426885b0451 0x20040bf81e501b5 0x8863e98e2281b7) (w 0x23bc0dd889d002d 0x28344f784e5145a 0xae403d88a102c6 0xaca114c56f0266)))) (q (q (q (w 0x16ec6ea422d9dae 0x11444a82e704fa 0x28cc73786670bde 0x11ec22183df045a) (w 0x23e4489801707f2 0x228450689ef09ca 0x15bc09982b900f6 0x3a74282859104b7)) (q (w 0x132402f8229146e 0x79451180db11f2 0x96c529405f80f6 0x23e403084d10b22) (w 0x28b4477889d146e 0x228450689ef09ca 0x6ec00b856f0572 0x8a603d813302c6))) (q (q (w 0x96e38584170e21 0x199c2f78a091c95 0x96c31f86551466 0x99e4f785050886) (w 0xf7c2d083171021 0x5c4f784e51226 0x99c2a8823300f6 0x227451b82290466)) (q (w 0x15bc02f8c8b133a 0x23bc0dd80db002e 0x23e40f28a23145a 0x58c50689ef09ca) (w 0x4cc15c807b1142 0x8a6140804480bf 0x99c2dc85bd0476 0x141412d84a51a82)))))) (q (q (q (q (q (w 0x15ec4968a371d3a 0x3784213816707be 0x28344f784e500be 0x23bc51189131142) (w 0x36c47c807b002e 0x58c15c8a2d03ca 0x156c538405f8266 0x2b8c4068cf50b42)) (q (w 0x1b5c1ca885510be 0x88437981151246 0x114072829306ca 0x14ec2a7828102ee) (w 0x350400985b90b7a 0x440a58275094a 0x5c36680dd0376 0x3946ee8e128023))) (q (q (w 0x440fe40e58bc6 0x5c06e822104b6 0x394c67a401181ca 0xa8c5238ae3034a) (w 0x11436b823b10aa 0x16e42de86550502 0x2a9a0bbc25b1a82 0x2cd449183990af6)) (q (w 0x1b3406e801102ee 0x283a008c0e5002e 0x199c05a41778eba 0x19541408a0b008a) (w 0x96c6a085b90b7a 0x33fc68983df02ee 0x5c06e814b0022 0x14c44f3401181ca)))) (q (q (q (w 0x4412dca05034b 0x109c0b38523088a 0x28b40f288f91bc2 0x4cc0b181610572) (w 0x4628280db00be 0x156c63981150b41 0x18446428a71008a 0x52c13a83df1952)) (q (w 0x33b41458ced002e 0x5c18f83f90586 0x2ac467882a505da 0x2dfc5718a5f101a) (w 0x215442f885d16f6 0x1b3449186d710c2 0x1f4c22181a5002e 0x5c0f2899d0442))) (q (q (w 0x2bd469942678ade 0x1c546488d1f1152 0x36c47c801704ce 0x6ec15c8a2d03ca) (w 0x4cc0b080dd02c6 0x99e008850500be 0x5c0b080dd02ed 0x28144f185f31a26)) (q (w 0x9a60f2813302c6 0x282c39382b31479 0x17cc13483df0b26 0x52c50289e319fe) (w 0x4cc0b181e511f2 0x9a62b780170d9a 0x99c09988f90f55 0x99e06d805f04d2))))) (q (q (q (q (w 0x2cd4491857b1251 0x158c00942218442 0x5dc68942698ace 0x4407282690442) (w 0x17c133842702ce 0x79406d88f9002e 0x58406e8163145a 0x162412140118266)) (q (w 0x2ec328405f8b16 0x2b8c52f86e9178a 0x154c420883f149a 0x16946a686910ab2) (w 0x138c37286d10c82 0x353205dc5ef0cce 0x31f2072c6470ab2 0x59e0b980238046))) (q (q (w 0x8862f786051445 0x2cdc48381c71179 0x99e09a8141038f 0x6642981d90031) (w 0xa060ec81cf1199 0xa2e73d8e611179 0x23d2147c1bb02bd 0x72a149c853039e)) (q (w 0x49c14986b91c1a 0x72e0dd812d0262 0x226c149c1d511c5 0xac2ee8747110a) (w 0x6ec080815b00fa 0x72c1fc814b008e 0xa9607e85d082b7 0xae60dd81cb02bd)))) (q (q (q (w 0x3c400ccd650031 0x238c0ea889b0572 0x72c1fc8907054a 0x6444241d582b6) (w 0x56c07e80f10502 0x660e581d5051e 0x73c47180fd02bd 0x6ec0e580190382)) (q (w 0x220c0ef889a8033 0x76c0f088bc81e3 0x132c5678c5882b7 0x3d4281808b10a6) (w 0x177470283ed020e 0x24dc1f9871906be 0xaac26540f58652 0xee4045830f18b2))) (q (q (w 0x381408387430a06 0xfcc38c835f0bba 0xca407a81df008e 0x71c0c081bb07f2) (w 0x3d600c815b01e2 0x140c01580a306b5 0xd141a380891c0a 0x1d0c428802b8b2e)) (q (w 0x11e0c08329008e 0x24dc70f81070055 0x4f409b804703be 0x71c0ad80f101ea) (w 0x640dd83f90652 0x11e046809c8057 0x6600c802b0515 0x2834015c53713c5))))))) (q (q (q (q (q (q (w 0x14142b5810e8113 0x162c1bc408d8a12 0x28e261849c813b 0x21da078c15b01e1) (w 0x421240f58002 0x4de2f2844c820f 0x3209ec6351059 0x11dc06a400d8212)) (q (w 0x56e194880281ab 0x67a0e5c20510c5 0x18bc16b419f8016 0x76e1728c6a83ab) (w 0x2c20f0c38d0ef5 0x1b443d940b18192 0x51e36981468193 0x6ca0e0c1c10ff1))) (q (q (w 0x1b4c49c41b38cde 0x762f5801c840b 0x55a147c5f50b95 0x84c06841578e12) (w 0x77618f81dc81a3 0x112152c6250089 0x87c02242ab8622 0xae618c8044843f)) (q (w 0x112161c6230089 0x185c02242d78c42 0xbb630d804485cb 0x112178c3050089) (w 0x20402243038606 0x1fe03f80448103 0x11203cc0790089 0x9dc02242238446)))) (q (q (q (w 0x926124804484ef 0x112125c24b0089 0x944022424d849a 0x89e113804484a3) (w 0x112127c24f0089 0x9f4022427f84fe 0x116141804484fb 0x8ba12ec26104b9)) (q (w 0x984314422f84c2 0x20e13080828507 0x170c2df82b7045d 0x98615286de845f) (w 0xade03f8b1108f1 0xd84434824f08f1 0x1ec4d843059d0e 0xa6a187c0011182))) (q (q (w 0x642155c2ab05e2 0x20fa178c87f104e 0x11cc057821d124a 0x139417887e1097e) (w 0x3742057c669088e 0x236c23c421d871a 0x9de03f803104ee 0x183c0b1813108f1)) (q (w 0xc443e784788623 0xe143c0868e8623 0x45c0cf8aad0036 0x29745a781731172) (w 0x2dec5bf8a4d06e6 0x218442b8d7b0cde 0x1b5c407856f0b0a 0x27a44de86cd1746))))) (q (q (q (q (w 0x17b44f3831f0dca 0x150c23c431787be 0x25c424586391682 0x212c3da857f149a) (w 0x17641198453169e 0x19b434385db097a 0x1a1400586650cde 0x27c437289e9137a)) (q (w 0xc662d485e307be 0x45c0e283850239 0x29745a781730012 0x21e45bd8b7f149a) (w 0x16a418c8a991102 0x178c63588890bf2 0xf7c2f689e7062e 0x26f434286cd063e))) (q (q (w 0x264f886e513d2 0x15441b08eb9059d 0x47637286cd0dfe 0xe344d4872b0835) (w 0x9fa0e2c9f106f6 0x15bc1628479044e 0x4744338a5f152a 0xb8c12a8665038a)) (q (w 0x16a416d85db12ee 0x178c635888904a2 0x26444f886850daa 0x14d44f1411d8012) (w 0xcc404b41c59172 0x14840f2835d0bae 0x16a41e283bf139e 0xc841484097826a)))) (q (q (q (w 0x147c0d987bf09e6 0x20ac336856f0afe 0x71409a80971532 0x1f044f2863f0c8e) (w 0x29344f489bd199e 0x1b5c42a8a5f10ae 0x3bc23c40978d9a 0x956157881b162a)) (q (w 0x71413fc13503e2 0xe341cc89a911be 0x26444f8811d012e 0x16143ba40098012) (w 0xf6c52f88c50afe 0x17b442a846f07c2 0x384c4f386d70cce 0x26f434286cd0012))) (q (q (w 0x3582004c9f113d2 0x4d41b083bf1812 0x2600489e0812f 0xf7c52e8bad1745) (w 0x14c427b8995141e 0x181436b886116f6 0x476366852d0012 0x1fb20e2c53703f5)) (q (w 0xd74198817f0206 0x4d427b834d078a 0x5fc51f8a0e82ff 0x36d40e287710ade) (w 0x1b5c42a8a5f0a62 0x2408e86cd0c0a 0xd6423a411d8a5a 0x17b4462890f07be)))))) (q (q (q (q (q (w 0x297c42b8a4d0cce 0x281437286d710aa 0x181429b82750a62 0x25fc291417f8d9a) (w 0x1c6c088856f0d5e 0x2dec1ef8a5d0b26 0x215452f8ae310c2 0x71633386cd0dae)) (q (w 0x6462b784450321 0x268c09a87711b0e 0x5fc4658a25038a 0x1b5c42a8ae314be) (w 0x2429b86050d9a 0x7ee018801082ff 0xa46127814306c1 0x13dc6c381790739))) (q (q (w 0x14b408e817e855f 0x14b4004853113e6 0x476296826a8013 0xba20bfc2351351) (w 0x278a11ac17f0382 0x2408e82350c0a 0x369c75a4235917a 0x3af46d2850701b6)) (q (w 0x13dc4ca813502f2 0x3af40d58178859f 0x7945bd8eb50a0e 0x71436b8a0510c2) (w 0x181436684f7059e 0x2411a88bd13c6 0x1e8428341ab823a 0xb3e14c82359b4a)))) (q (q (q (w 0x2dec52e811102f2 0x1b5c4f3886103ca 0x13dc36683df038a 0x3cc6d38dde85b7) (w 0xa646d2850701b6 0x14c44c8813502f2 0x313c16740db89ee 0x1c5444481e50b52)) (q (w 0x26a406d82db0bc6 0x13dc6ed88df1c7a 0x1a140d585311172 0xaa004c11d0012) (w 0x2600480db8a6a 0x44409a84851329 0xb6e3668c050357 0x1b603683d10e9d))) (q (q (w 0x1b2c1c6847d1b95 0x42406542e38c02 0x1efc08c81dc862f 0x1c0437386470fce) (w 0x4661c686d10dfe 0x1432068c3c701a1 0x11e20eec569087a 0xc6636284fb131a)) (q (w 0x6e46a280d1030d 0x1eb4524878f069e 0x34611d831f0f4e 0x2b8c43987f3194d) (w 0xe7a0dcc7a716fe 0x2040fc43218446 0x1c12196c16102be 0x89c5d2433d80fe))))) (q (q (q (q (w 0x1172113c2e50b52 0xd1623b81890612 0x4fc05486610361 0x34fc20b84790b12) (w 0xd1c1a180f90196 0x1e242b78c008153 0x8343778c650196 0xf141ef89070152)) (q (w 0x5644ca823b09ea 0x17bc3728667066a 0x27cc36f82c309ee 0x2a649b89e30a5e) (w 0x15bc29084450141 0x28627b85ab027e 0x214c0acc10d1bdd 0x13d41ef89070142))) (q (q (w 0xca408289950476 0x27cc36f82c30152 0x199c4f1852f0bde 0x11844f140a98dca) (w 0x2942a88cd31a9a 0x19042f286cf0cce 0x74c2338d98814b 0x11e44f985ab0ade)) (q (w 0x1b944f1862d0a5e 0x29450186410bca 0x2a436e40a59406 0x4944d68751014a) (w 0x4e442940a5935a 0x29605280888153 0x29450280010111 0x29614186de8113)))) (q (q (q (w 0x6c60008125862a 0x20fc1c3846b0d21 0xd4e32085e9102a 0x37ec46284450135) (w 0x199c1a98ae314be 0x1b7450787291416 0x14bc4f98a031a4a 0x14dc5068001140a)) (q (w 0x244483409b93c6 0x1ec423c89950272 0x15b418b85090882 0x14045e184770902) (w 0x13dc49b81070b56 0x4502852f13e6 0x282c4f18537141a 0x10f418043538dee))) (q (q (w 0x29b448388e300be 0x4502831f0122 0x50441889808123 0x421e899d1936) (w 0x4243d8430189ee 0x14fc4ee856d02f2 0xd6e27b8bd71b36 0x226c36e840f0325)) (q (w 0x11cc56184e7021e 0x1114266869913ba 0x5e407a896f055e 0x10dc22087b10a42) (w 0x1cc180805f06b6 0x2444ca86df0586 0x220443d8b7f0fbe 0x1b941a9856f17ca)))))))) (q (q (q (q (q (w 0x17bc27b814b0dee 0x27cc04d874b1416 0x28340008a050a5e 0x2243a889e30a6e) (w 0x278c29b8a0d135a 0x5c00489068113 0x22445e807b141a 0x5dc4ca4091935a)) (q (w 0x3ad42b388e3162a 0x62428280dd01fe 0x16242c5805f1d5a 0x13dc03d8a0d002e) (w 0x22445e89ad03d6 0x22f40c780908137 0xc4541410f8112 0x79475a8cf682ef))) (q (q (w 0x14842228dfb140a 0x13dc5c5885515c6 0x280c2c58589025e 0x1814048810f0136) (w 0x1ec5068a0b13c6 0x2464d68089117a 0x23ac2b782330edd 0x199c5718a5f1896)) (q (w 0x1c6d38010821f 0x100446a401189ee 0x1dc40bc80111d6a 0x22445e813509ee) (w 0x235420a418f935a 0x3ad427b893719c2 0x22f427b8b550327 0x13dc5aa43018112)))) (q (q (q (w 0x5e21a9c089117a 0x13dc180835319c2 0x22445e8eb50802 0x17fc5c54301935a) (w 0x1ec50684411406 0x13dc284880108f2 0x5840d58a4910aa 0x3ad42008907002e)) (q (w 0xc044d68089117a 0x6ac483430193c6 0xaa403882fe8357 0x1f44726878704da) (w 0x1c611d8215003a 0x6de29184cd036d 0xf640388a030136 0x281c3988611078a))) (q (q (w 0x265404886850d9a 0x17cc0998017031e 0x13dc18081e5140a 0x241c03d8a0d13c6) (w 0x22445e89ad1502 0x5c3668177180a 0x79450285f30266 0x28344f184f70602)) (q (w 0x26b404488bd00f6 0x16442678eb680e3 0x24632a81510b56 0x26e00384f703f5) (w 0x17cc03883df0402 0x13dc18081e5140a 0x63c4ca86cd13c6 0x22f403d8a0d002e))))) (q (q (q (q (w 0x1842038c9ad0112 0x3ad40b241778766 0x283403889de831f 0x26b404488bd00f6) (w 0x11419782aa80e3 0x3c4444d408989b6 0x2b5c0f781fb87ae 0x3fc471420191c6)) (q (w 0x80610080708553 0x3af46ec80b917a5 0x1b5c42b82e3141e 0x61205cc0710d96) (w 0x3fc71f88e3063a 0x584400833d01ba 0x13dc6c381790172 0x3b5436b886116fe))) (q (q (w 0x24dc29689f3026a 0xb8e50186cb00e2 0x49c098832108f1 0x277a098c7ef02c2) (w 0xb8e1718341026a 0x182c28381c10551 0x1dc40bc89e313ba 0x241c038834109ee)) (q (w 0x15bc16888e28603 0x374038877101fe 0x5840b186cd0376 0x241c1eb83010262) (w 0x35c46dd42d180e2 0xb142918e3f0d82 0x178c2b7831d1aa6 0x1b3452b8e5d16ca)))) (q (q (q (w 0xa4475a430181ba 0x2b5c1c58301078a 0x4c40b081630376 0x68c1718071126e) (w 0x395401d8eb48263 0x3743668a07138a 0x1b5a171c0710716 0xc0656888571d92)) (q (w 0x1b3403883d505c6 0x1b3418042e38262 0x61477c8aea8603 0xb4409882e30602) (w 0x62415480dd00e2 0x13dc3b8874100be 0x7fa168c93705a2 0x267409887411d92))) (q (q (w 0xaa2098c771126e 0xf5c35885071572 0x4c402f890713ba 0x1c427b877102f2) (w 0xb4452f88550f86 0x64a098c9df026a 0x2814113839b03ca 0x277c27b860b0be6)) (q (w 0x2cc586419393c6 0x29342838a0f0aa2 0x238c42b80ff1bb2 0x282c0c981c10dae) (w 0x13dc03886cd0012 0xd04004c90713be 0x2b5c1c58a568167 0xc9c6cd0376))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2040039),(1,51509735024642892240254338878251638803),(2,421964425521710937570674693505602948218884),(4,8449320438620859662389),(5,163),(6,119860593139845),(8,968380035038912647),(9,119860593524871),(10,4169428084750654242847),(11,12953264180),(12,100609676443681),(14,35062649252999981638787113),(15,1589853687898423351),(16,272366455901209402620680282134),(17,1365185175439756402694),(20,118210654445701),(21,8120959001),(23,4612194981816908365884),(24,84121834545192),(26,14429757573),(27,940927521757162771095495286813),(30,436884902009806879),(31,232752374459506206446622769160),(32,7261984144513478249273217291558953),(33,32704533607949322257717609316852706240407930216468),(34,1044931881714384936),(35,515045019694647706352442474631),(37,4612077867333123833887),(38,4259929635547814938896243256411439743036145708),(39,14631420108),(43,117658012811350),(45,93091568025197764837515309),(47,1004420928095117408),(51,89464348038143194538647559),(53,1491011),(54,287235942837641606380147515417),(55,4259594797532611226069142793327421635126738988),(56,786496),(58,2535581006945672002917635153387573),(60,79723788034088),(61,16711688345),(63,84121834528808),(64,84122371432488),(65,648593671881523241),(67,37783101291024319842082841),(68,4888635183644796048922745444040744),(70,76472306605925352959148085),(71,262463237855265752723526688774),(72,42540427911503349788014110776170365063),(73,117658012622934),(74,389300641935207681905832873525591345864708),(75,1035946124547383449),(76,34155954888307702126534694),(77,968380033025499176),(78,118211392823431),(79,14362550358),(80,532362276675227111700637868073),(81,1117015317967151224),(82,1121528264047493161),(83,31132238202052501259493408),(84,7932816107057980670048),(85,138548733771828),(86,90170221559859),(87,2292169807874229063812019896483857),(88,477901982886594815883943747725),(89,69216833033198027957805152),(90,33249297426074484062199849),(91,869299743725125656),(92,4259816094308913546457477879865385),(93,2535581006945672002919284488028213),(94,31132238202052501058166816),(95,968387732626989209),(97,12214804534),(98,279805884750258580171421892625),(99,963854440950669385),(100,47152719074377912071675957),(101,999917325649092740),(102,120960708747417),(103,20771479608898945047914788972629917762),(104,6267544374017579297857590547357737),(105,19647332235249081641074710),(106,1085494519159013581),(107,37783064393032572460245033),(108,9445818463007429746864),(109,991257),(111,2150098845719558013830939430526982),(114,309520072839546484621811777613),(118,66797763742192079183773727),(120,83572547919905),(122,136903627292819),(124,10000425012),(126,86321931657268),(128,84122639835188),(130,12013690932),(131,136904097587406),(133,10537312308),(134,10000310324),(135,124829523799403360160645223),(137,1720443784515035223),(138,131951059804241),(140,284361177800778518173198787046958210091618364102639620),(142,1753209),(143,103366375186484),(144,11437373169107428777991),(145,86867928399897),(146,1121522766354849833),(149,824242852502184031),(152,824242853576122464),(155,13208377720165559361615),(158,1711473419906539573),(163,34156213151735781605679149),(164,126038264890353077132386357),(168,9335137994714264248482),(170,896320791733747847),(171,5132046386948660105942762339450932),(172,125908510875700),(173,7121267465752837111860),(179,6287700498321574759799280741048341),(180,515036254871729991605453324304),(181,1032478867289171909012273487901),(182,26125523834744543262775689672621798926481331822614),(183,1753254225954763819422961832527388271059811970501207703556),(185,1396149973036736519),(186,11806479192865823432736),(187,257522661627091298389806456873),(188,118211594543254),(189,37782510891624570758094877),(190,1026943323808710788),(191,12885893184),(193,762601591827481013987880181787),(194,93091752515155400356765716),(195,89464680079549716725309476),(196,14094540948),(198,1616852743728062486),(199,720660062146707552),(200,115465624646365988118134887),(201,3265846792413783663110793227313182),(203,9445872513900143747292),(204,2292167330180651074158434042773535),(205,136903627317395),(207,1040453574142926980),(208,11363649245956488470569),(210,126451958202465),(211,111225787599515054718165033),(212,14905469169393964777511),(213,93699683831738320045211701),(214,1035946124077432985),(216,136904500060201),(217,37783101327077308130410554),(218,15938495843624462893118),(219,69521425950588288814538902),(220,51343966925626357035674394081697914921),(222,17614339910880350967769306588158156806),(223,287230501269316142261225070612),(224,4464580475936642949149),(226,532350791068189452387303727135),(227,86871619674145),(228,1117020816129425449),(229,990882637664010292),(230,1445719808124919863),(232,106115556941876),(233,4501514517374651056198),(234,33853944789819433645621292),(235,711654512695975969),(237,891803993805496361),(238,125907839983764),(240,801724854700613693),(242,1040449725516685447),(246,1860053720004730927),(251,14698127381),(253,11806564778301374930975),(254,85770027933724),(256,11806641370833201995804),(257,10201538584),(258,1072164286016540534145626316841),(259,1657456611449176161),(260,126450683093079),(261,255046176679795871702692831273),(263,136349643186200),(267,4058720575620083081241),(270,11363757335096324431892),(271,95118829191208),(272,1117019159009239113),(273,90718635196456),(274,125905154768936),(275,127008962027560),(276,1044926384022028328),(277,126035128835747217416822825),(278,1139543211573706816),(279,70126147164355527891656745),(280,14698127508),(282,120960373170310),(289,119860593524832),(290,7932924208295196221575),(291,138555177173057),(292,100617059360808),(293,96218475716648),(294,127005338427432),(295,100616522227752),(296,127005875298344),(297,15237519568823499866150),(298,7932924198398383562902),(299,100615851286673),(300,2292169807269766153997007519555616),(301,15436030054),(302,1035923583015108649),(303,1035927981732978822),(304,16712081448),(305,4612194981816908365865),(306,16711860310),(307,968374535332569121),(308,139103053660295),(309,14362288214),(313,15435874391),(314,548888),(315,8597006981203166830632),(316,9335137974920974434463),(317,4612122903329062166566),(318,792724804889280552),(319,968380035038945433),(320,711654509541597217),(321,1080992019110461481),(322,1044931881580167208),(323,16644243480),(324,2654369087968549681109046117004306293529295216821600927750),(325,85772108046369),(326,11400524722454512721949),(327,4464607518425933602857),(328,968378385771323432),(329,702614322790277137),(330,8523364151432687296644),(331,4612231017761222754396),(332,16980353230),(333,102266259734690),(334,36876406957862187805835326),(335,1116976276981866520),(337,113945095885355379990126633),(338,136905372803112),(341,1085469776657268776),(342,100616455241780),(343,1035946124547383446),(344,1153060604707446836),(345,140754468872411),(346,309519165702297758803371040788),(347,64986515060298955814387752),(348,132504104607784),(349,419245490366227133614272204014627229769734),(351,118207567437959),(353,136904835899432),(354,122060220588179),(355,933444573017611153723598815285),(356,83569393983512),(357,128462463042699176935047215),(359,1139526168271331462),(361,11363649242107862130708),(362,14094024109781208858679),(363,132506789388328),(364,34155991790795352218984489),(365,532360463876775480768799875103),(367,1031445275578351822),(368,13208377720165559099433),(370,128108608659496),(372,1139528913493164060),(374,132506789404712),(375,37782658519626953905217568),(376,15790921891034786676806),(380,37781330218940160975093792),(383,277330607695589446404865884176),(385,97318524297256),(386,9224227821399357554728),(387,14094024109782819676215),(388,702645114753835061),(389,1085469776657268881),(390,4612231011163414388767),(391,136896043286552),(392,7010586994712637489284),(393,118211594543127),(394,16712081601),(395,999917325649158293),(396,950360136957984900),(397,1153060608667254963),(400,824242853374230568),(401,90170222338100),(403,767554863178799545422083964932),(404,12282388532),(405,12550823988),(406,58034269215275157181071400),(409,100063679094838),(410,125906027847732),(411,1387141674136010772),(414,84122706944040),(416,84122706968628),(417,103366039732276),(418,69520983183699471045427253),(419,97867541938228),(420,1139542662422175796),(421,103365100077108),(428,7181353014),(433,9150553418602596302968),(436,1873566170972872735),(437,968377284246536244),(438,7084410015748688412725),(439,84121834528820),(442,2039913),(443,4612181450124217982998),(451,13134644792563942072388),(461,1085494519158989007),(463,100616321048628),(465,4464634542225271103526),(466,1711436585998581820),(468,139100906020916),(469,77380587593326032367927453),(470,106115557072948),(471,1031445275578392782),(475,1031449124137525401),(477,139100905906228),(478,136902150586440),(480,1000352269977598010409617891360),(481,544994935452770372),(484,16711983144),(489,16710942792),(497,136895909330984),(498,869299742987010207),(504,1139536614437609678),(505,104465886789684),(507,126457663250569),(509,4612194981816908169281),(511,279805582186631672750512799761),(512,968380033428299924),(527,77380144655278989490118816),(532,824256599484973119),(533,93394131796240165501386805),(534,932334193576419462),(536,103366039478324),(537,1139543211641413805),(545,125358017388676),(552,14942250052158476574726),(555,11363649242107862032389),(558,126457663250566),(562,257522057164172480027539349524),(566,2109620683221846651329439890481184),(572,9798992004),(574,126035128849273409461723177),(575,932334193106534532),(577,257522660409538627833044402184),(579,520010609654045720836650860347833543065631),(582,1031424930250530868),(584,19647258425752038611853334),(585,14020088513050675093573),(592,72543150028157623897014408),(596,9335137995816192131278),(597,15385147558008749203476),(598,14765744324),(600,34155991790787105210671142),(602,108202919607636519910367311),(611,7637744768020833730696),(613,103366375276596),(614,15436669071),(617,9482765972355580854324),(619,869281050014056581),(634,36876296250373396186456102),(639,14362091545),(640,122060556394658),(645,122060220211335),(653,100616321007668),(662,991319),(670,968377283910877236),(673,8523427206779433664659),(674,124825760307802113252712486),(675,1040449724375883929),(677,11806353092075787255839),(678,14698111124),(683,36876296250373396387782697),(687,37782842865465004040388637),(688,14020088509750731038780),(690,14832746653),(710,118210654576692),(721,1139514621251829812),(725,14899929223),(730,107598678058758090038738980),(731,1044961022799651021),(743,11437445226701668032534),(744,864791743836618804),(746,14093875475599671697463),(755,37782510923156366763040785),(765,124805576818740),(766,139102315061300),(774,100616052613267),(776,11437445230550093045801),(778,968361341596360756),(789,14899929286),(790,15302025268),(795,34155880939179279103795225),(797,37783101291024319976538160),(807,7674561691126296838279),(808,1720443784716410942),(809,37480722248663321169739820),(811,37782510945682611237027871),(814,887312490618208308),(815,1080994217999302828),(817,279804977834402326029422370845),(821,968358592548855860),(824,1720442134777831503),(826,860288146155643045),(828,8892375605650314879142),(832,97867541979188),(837,81922609283096),(853,299612925378716573780503093289),(854,8892375605649576943782),(856,120960708714548),(867,15237519568823499931710),(887,128107198849172),(889,9335137989766461898914),(897,3481957),(902,14093821435702678134815),(903,34155954856761063452778527),(905,77380144848943670346965168),(906,1139537162514931817),(908,100615381483572),(920,1396146124611772457),(921,37783212016539602115731488),(922,111225344864155832655675433),(923,716156463324733492),(924,824242854582845512),(925,1823994134176776196),(927,10537312390),(928,824247802922213428),(930,3514653),(933,136905372770497),(934,4612208495364099522620),(937,1072091135268264128056886992937),(938,47757181997685029753757721),(940,103364630306868),(944,16979828788),(945,3449113),(947,3514649),(949,4612231010613457305641),(950,1026941675414061188),(952,122060220588185),(955,3514655),(956,3547423),(959,1441187618913247257),(960,2150098843603716459575852614696964),(963,10957829906074121445417),(966,126035128889807458127282244),(967,3481897),(969,3547433),(970,1769972931565568044),(972,1783483730447679532),(974,1819512527466643500),(975,1842030525603495980),(976,84122639843460),(977,5756068781163868618805),(980,125908846583941),(984,118209782145156),(987,64987511328570479873548341),(990,3449189),(998,3547457),(999,104465886683271),(1000,3800484172986658979881),(1002,3318085),(1003,272376128562311576242564104223),(1006,8154023897061282119784),(1012,11806425149670295044137),(1013,3252569),(1015,10268876852),(1016,1049454174515920948),(1019,6973540362734121967669),(1021,87971467567254),(1024,118207768846472),(1026,1035946124077375622),(1027,12617670708),(1030,3514721),(1031,563016481257619518),(1033,80273342496840),(1035,3416421),(1036,3137845),(1037,87971199107205),(1039,86441664383096057816621070),(1041,3449191),(1042,3481959),(1045,563016480854884414),(1051,940931148534693700615275003949),(1052,968374535937269896),(1053,14765301893),(1058,3481969),(1061,4501428922590230265887),(1063,108202919607636518232317959),(1065,80273342496864),(1068,138546787024920),(1077,8523265057398753345686),(1093,5755821039748016152607),(1095,11806353092075787198481),(1098,34156213156235533949059120),(1102,37782510954689810357551133),(1103,120960373202996),(1108,1711436584387518493),(1111,34155954888307702462160927),(1114,307042076661112988414421516332),(1115,37783433390982034291671069),(1122,1720443784716410974),(1128,11437445226701668032543),(1130,1004418179450257556),(1134,7221300425026880611667086758289449),(1140,1026936177587101844),(1141,14094280846850437333102),(1152,968358042658701342),(1163,13208364209366677250121),(1164,309516143055693821953406476320),(1165,37782806134111940899151904),(1166,120410952949913),(1168,1134992872366907445),(1169,4464580473187998277652),(1171,125352446599209),(1174,4612122919272450531357),(1175,37781330218940160975044630),(1178,13134545706772720951337),(1182,11437229051169969790983),(1184,4464580491880165728294),(1186,1459226207484157956),(1187,262472608284849956900842233900),(1188,19647332212729982784610326),(1191,933473892936810283072366239785),(1192,125354258882692),(1196,14362288225),(1207,1035946125889290377),(1209,563016480854868028),(1210,126034354072493372836585513),(1213,16643981337),(1214,16644243576),(1216,8486470663285670854790),(1217,1819512527936544812),(1218,2150175607069564678944540447924268),(1219,131957436178623),(1220,309521886228275906565842387024),(1222,824256598612541575),(1223,1117012568181407864),(1230,14966956190),(1235,66497672316802844511502468),(1252,139102650605702),(1256,120956547833989),(1257,1396163716931960863),(1258,139104932995304),(1259,262472003526792244406432153644),(1262,122610379243678),(1263,14362288224),(1277,13208422760010325221414),(1290,20771337609745775615891122542405337132),(1295,8486529200182671515712),(1300,11437445232199360487465),(1311,210015110283326),(1313,2353039321721917269672125079879748),(1316,3383607),(1317,1720443783642275871),(1318,3416445),(1320,51509734935509093791522631834990166022),(1324,1589822349669490710),(1325,1153060608667254932),(1326,1396149973036736534),(1327,3383679),(1332,3121521),(1335,4422035766125953499335997233741966),(1336,33551491928950896100589612),(1338,869282149525799048),(1339,13208364209916567396422),(1342,3121473),(1347,4501428928088258117663),(1348,83571004678216),(1349,8597047495454515265576),(1351,824242854582845526),(1352,15827743316089871400992),(1356,210015110414398),(1358,1720442134173589559),(1360,1720497661054296119),(1361,1855518784765689888),(1362,4058707070319363227680),(1364,37782326356633689086230550),(1368,11363739315200122454036),(1370,3137905),(1372,11806208975238309601309),(1375,100617260548159),(1377,14765711508),(1381,1720437186975481918),(1382,16979828883),(1384,3416373),(1387,725163659088871452),(1389,1153060607592603709),(1390,11843354688055209811990),(1392,299616552193046385068060434461),(1393,3383655),(1394,37782732329121247551463465),(1395,7268737825104515448904),(1396,116010759012502),(1397,210013029646387),(1400,1040445326731427912),(1401,1400655222401368096),(1403,4612122896731656658969),(1405,107601666485341776270606372),(1406,3456759802610970310560007358970267057571020804),(1407,309521886338902304169849552916),(1409,11806353092076122857501),(1410,35061247115800046077214740),(1411,262470492037476332793527459884),(1414,1711436585662906428),(1416,118209782268051),(1419,824246703410585748),(1420,309520072064607569498224345126),(1424,1396151622304153638),(1425,2398346975799809458208),(1427,37783211921949166332772384),(1430,84121766518805),(1433,4612122896731656716317),(1438,4501428926438655279142),(1444,11363716799950899028004),(1448,89464348029142593159110694),(1450,115458989695109),(1451,130870057143776410199203876),(1452,1396151622304178214),(1454,4612122897831168360479),(1455,107598124629397786098835497),(1456,9335088447419096809500),(1458,287221736446443471758726266900),(1459,1860038327513047062),(1461,4612194981814492127285),(1462,11363757328498919055401),(1469,3547447),(1470,4169428083101386858537),(1471,3547445),(1472,8707908163813708087502),(1473,107598936367221066481573956),(1477,206716307046501),(1481,79172421296209),(1484,864776896871931929),(1485,1040449725516660871),(1487,1396146124611698710),(1491,1080950779504222263),(1495,8117414157133750182035),(1497,11806353092076122742801),(1498,15790975927630359339028),(1501,2548009),(1503,11437274089915827929119),(1505,14899929238),(1507,15385147558008749203492),(1508,7084252354570109820981),(1511,1445689568937689110),(1515,14430011540),(1516,4280126567442128027684),(1517,1720443782971269151),(1522,1720442135448969310),(1525,3991983132392807325053002493891056829720805420),(1526,105565935476894),(1528,968389379210002580),(1529,13171538285660035973180),(1530,2031703),(1531,118210789040275),(1532,9150553435095270719608),(1535,109413689344135),(1536,15237519568273140015145),(1537,69521167673636765599711380),(1540,118211594215559),(1541,126457663250599),(1546,13577312604388663361577),(1552,126451958226985),(1553,11474383777786751598630),(1554,118210788794515),(1556,37783101295548812472483888),(1563,8412152194057900466201),(1565,1026940575633998021),(1569,13208364209916567396390),(1571,279805582186631672750512873504),(1575,8560329705974398599375),(1581,1080943080238358569),(1583,309518561313305554164122075180),(1584,15237519568272670400574),(1585,5903647235698736742416),(1587,9298194926832661831741),(1588,1134992872836702269),(1589,131949516365865),(1592,819741998432395327),(1594,136347495702553),(1596,255035295425001063863829135382),(1599,31133566403653505653219348),(1601,1720442135247331383),(1602,210013231210558),(1603,93091014645392451370721300),(1604,111225344864159682825822285),(1606,51177428023221085793878941840464576518),(1607,11806425149670160670752),(1608,1135033558257049705),(1612,1035927977974374454),(1613,968380035039117471),(1615,1117018059497611305),(1617,1720513060794449982),(1618,13758783636),(1619,108202698242201285109932073),(1620,1720435537305067551),(1621,122060220809351),(1622,1010196854899879905402200621122),(1626,9150589481488032718968),(1627,74961333861926786544353400),(1628,16643792921),(1632,108203030288100962167349295),(1633,9150666049822886010953),(1635,232751467765222564116929134614),(1636,240188780772685948737334542358),(1639,1711436585461653564),(1642,9150580475938179620984),(1643,74961333834901890245099640),(1646,67102725648525156399825031),(1648,968358042658701408),(1651,136353803935830),(1653,107598678076773038438522948),(1657,11363433064927097757716),(1658,108202919607636518030991401),(1659,1026940575902449812),(1661,108312969494662),(1664,138555177173184),(1666,7932955736241568268447),(1667,118207567093831),(1668,118203875909655),(1678,4501428928088392564768),(1679,1035913684323213340),(1681,1616826354777866278),(1682,16980582593),(1683,11437274089915827871769),(1684,31133566412661804285370376),(1685,8781690634858913194150),(1690,14942340134597927993410),(1691,138548666663009),(1692,4612122897830362996761),(1693,125358419640452),(1695,869298643609600052),(1697,9335174022963003924637),(1699,8228216242957416915008),(1700,14020088513050138124341),(1701,136905372795073),(1702,309520072839564499570479824976),(1705,999917328870596761),(1706,117657945514070),(1708,105563317608512),(1709,16980582641),(1710,968382783818088601),(1712,1035946125889290374),(1714,87421443252359),(1718,111225344837137533896237097),(1719,8523395679379462021252),(1720,108312164221061),(1730,14362542176),(1731,14430027926),(1734,1441187618913255455),(1735,139104932995301),(1737,107598678076772488547999780),(1741,14765711556),(1742,118210789040263),(1743,107598678099293235598630948),(1744,1396151622304153622),(1745,4612194980714980483113),(1746,14765670533),(1751,9335137996365948010660),(1754,127008022913159),(1756,11806353092075787296797),(1758,14362083353),(1760,16712081637),(1761,139102650605716),(1763,725166961448943632),(1766,1153060608667033757),(1768,11363757332347545362452),(1772,139102315061401),(1773,139102650605721),(1777,819738701575299126),(1778,725163654659670032),(1783,125908510998661),(1784,37783211921949165862780957),(1786,1441187618913443888),(1787,8855464081656862548032),(1788,1396151622304178198),(1789,1612350795918647366),(1790,111225344864159680946511889),(1791,122060489285767),(1792,707149264137011296),(1794,860288145685758111),(1795,111225344864159681416273961),(1796,139103053660188),(1802,869299743725289634),(1803,5866771764703707332743),(1805,131948912320599),(1808,16107044951),(1812,13577312604388730609711),(1815,125351037247513),(1818,3023169),(1822,436884901539864605),(1823,7342628397935618048132),(1825,1616854395545960510),(1826,111225344864159682556985361),(1827,11806425167262682431505),(1830,3984960646211910934569),(1834,419247152002633912475140212972383449022470),(1838,287230501269325153310246961172),(1839,3468280652822214918176),(1841,7748182557097831983063236356874284),(1843,824246703410585736),(1844,131948912320537),(1845,131951596798049),(1846,262470492037476332793661743148),(1850,131956831232041),(1852,120410952949910),(1853,702645111263600673),(1855,3023159),(1861,1396198901975277621),(1864,138546787393623),(1866,279807697917532493240246542368),(1870,1139547059999326328),(1872,93997782959210404992327709),(1874,11363716799951167463444),(1876,712729),(1877,89464347903048400192700433),(1878,125908712800453),(1882,84122639843424),(1885,1607818055877165076),(1886,139103053660256),(1888,1080990367291875392),(1890,1441187618040913952),(1893,14056927926662725967904),(1894,11806208965891655467037),(1895,563003284097769503),(1896,15237519568273610039358),(1897,51177732271744540592822693277680771078),(1898,125352446599264),(1899,1157564208629350464),(1900,105559626539072),(1901,287231407963689860433635999773),(1902,100062068400182),(1903,12214526006),(1905,96718677764131257546350633),(1907,10201342039),(1908,10201260104),(1909,500914421643819640010504582637496452988972),(1912,85768417239068),(1915,7010586998011171962910),(1921,131406069620886),(1923,16912449657),(1924,8449613206687204286623),(1931,138553297854620),(1933,7748321630426986422324),(1935,37783211921949166198325279),(1936,37783101282033065653624863),(1943,108206203155103788065808425),(1945,14899929111)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2652806 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3fc0ffc18511c5 0x2dfc0c9815d01ba 0x1b3418f86d710c2 0x4c44ca83d10682) (w 0xaa605981a300e2 0x35bc73c80d500bd 0x17cc5058a05044e 0x2cc154860b0c0a)) (q (w 0x2ce4ef893713c6 0x297c5658d070d8d 0xb46220858c8553 0x4bc4838ce105b6) (w 0x89c50242db93be 0xb6c4f1860b0be6 0x2ce4ef80b319c2 0x84457d42279daa))) (q (q (w 0x3684193858d0d6e 0x30ea108c3d11bf2 0x1634358843f0a7e 0x44428f81790172) (w 0x2dec3658a070422 0x2e2c42b881710c2 0x13dc00d80711406 0x368411180ac8423)) (q (w 0x84419e81111bf2 0x89c5c5886116f6 0x2cc5018131132a 0x38040ff40ad80e2) (w 0x13f428241ff81ba 0x110c268824313ba 0x8cc2918061133a 0x2e2c4308b7b16b2)))) (q (q (q (w 0x338411380b31406 0x1c40988995015a 0x13dc07f88e880c3 0x704471806108aa) (w 0x1c40598227120e 0x8461748a0e80c3 0x57406e821d030a 0xf4403081a30326)) (q (w 0x89c5c5886116fe 0x338403880b31406 0x4c44ca831f015a 0x5d40e0821080c3) (w 0x7fc0ae81bb0326 0x1f341e8831f00c2 0x89c5c5886116fe 0x2cc5018131132a))) (q (q (w 0xd040568ce100e2 0x16c2030c0ad19c2 0xb344eb864b0926 0xd5441b86b7064a) (w 0x2dec40b8a4d1b42 0x218442b85130f9a 0xf445c5882b101e 0x277a056c6e50d96)) (q (w 0xdd4506406180c2 0x1e2413740b380c2 0x8ec16c825308e2 0x194a098c2f707a2) (w 0x3b34762837f09ba 0x80434a8c15191e 0x58c3e1883f0376 0xbdc3338135021e))))) (q (q (q (q (w 0x265436f82830b5a 0x28144f18a0b0262 0x2cc5078d5b00e2 0x5d60308a0d0002) (w 0x194c1c583cb0fd1 0xa9c11b88e3073e 0x9c41378257041a 0x305426e84711136)) (q (w 0x1e2441f86951bfa 0x265417b86670f86 0x1c40008a050262 0xf141198ef68327) (w 0x1b1c0ffc5d30e1a 0x11240c98ae314be 0xa0c2d6817513e6 0x199c09889950dbe))) (q (q (w 0x1c44f18d5b1416 0x283c0598001140a 0xf8a0bac061141a 0x45028667122e) (w 0x4446d0421195c6 0xf4464182a90d66 0x11141198d5d132a 0xf245018a771886)) (q (w 0x2b8c52f821113e6 0x281433380711492 0x13dc37742118002 0x8342da86d30fde) (w 0x8cc34a82e704fa 0x29dc621846308ce 0xf2450186df0cce 0x1845068001140a)))) (q (q (q (w 0x1c7c2b78bc2844f 0x21f41e8818d0222 0x45028667104a 0x8de0388061141a) (w 0x11e41eb8ab90201 0x7bc127890711c6 0x5840b188eb03d2 0x21f411b8995026a)) (q (w 0x1f0c0cd8227104a 0x20fc6fe889b102a 0x281433381750422 0x1c40308a0d0002) (w 0x7a40c742278166 0x22bc1f1418f9aca 0x11240c789070b06 0x37f444d822713e6))) (q (q (w 0x1c43338211107e 0x28340598001140a 0x1b82108c06102ea 0x278a113c723054a) (w 0x5d41138a0b0422 0x5d60308a0d141e 0x190423184671485 0x280c2d286cf07f6)) (q (w 0x1cb437082c313c6 0x450286850cce 0x84603883f90dee 0x282a11bc4c91815) (w 0x2834059821104c2 0x2832108c17500c2 0x3402121c0610dbe 0x63c48342538c3e)))))) (q (q (q (q (q (w 0x3aac201889b07ae 0x1eb4568878f0f8a 0x58c06e81bb066e 0x1c41c680b302c2) (w 0x63e108821502ea 0x241c5ed822b10f1 0x63c09a812d13e6 0x94c501838d0422)) (q (w 0x28340ba86f70486 0x278c03883f900c2 0x4d402589f2831f 0x1d040f085d1120e) (w 0x641fc89370fde 0x5d40c7832900e2 0x4445e782008097 0x238c07e816102ca))) (q (q (w 0x265411d807107a2 0x8440008a050096 0xd5207ec061141a 0x59408881bb15e6) (w 0x3f41c987ef02c2 0x8ec03883d102ea 0x4502804b132a 0x3f61088061141a)) (q (w 0x352441b849700dd 0x21cc44085610f86 0x1d4c59e8b191492 0x1b4418f8611003a) (w 0x19cc33380fd071a 0x26541e8823b0aae 0x5d437282110096 0x1c450389c50166)))) (q (q (q (w 0x1845068001140a 0x404111834a8097 0xe7c18c86ee80c3 0x27ca037c6df0fde) (w 0x241c01a883b01da 0x1d041cf806f03c2 0xca45068071126e 0x38fc6ce84788167)) (q (w 0x43401a851a81fb 0x187c31680fd006b 0x2c62080c6df0652 0x15441bd8347063a) (w 0x13dc56187f10dde 0xe4c72f41758dbe 0x42c2b788e30516 0x1b3c0ba810d0196))) (q (q (w 0x187c507823b1406 0x281436f8d5b054a 0x27cc08089950002 0x278c29b8a0d0a5e) (w 0x32e45e8071126e 0x11e41bd810d0fe1 0x13dc088813f0042 0x390c6fd41018dbe)) (q (w 0x361c5e184450ade 0x11a42b7803e82eb 0x37ec66085ab01be 0x840c68145109e) (w 0x16940ba81110202 0x280c31688e30516 0x1b7c39682c30ec2 0xd341e881310dba))))) (q (q (q (q (w 0x27cc1fc8a07138a 0x17bc33380710a5e 0x450280cb1416 0x22f44f18537141a) (w 0x1ec407a80fc807f 0xfc4ca8329006a 0x14dc2978a0d13e6 0xfe45e893713c6)) (q (w 0xfcc08783c51545 0x1b7c2f180190282 0x37e17b8c788197 0x2d92080c04b007d) (w 0x53452f8bc31542 0x100c06987c30222 0x1c41e8804b117a 0x241a0a2c101063e))) (q (q (w 0x504483414d837e 0x1ed40a78df8831f 0x1b941c68149028a 0x1c40808d5b141e) (w 0x283429789f309ee 0x12c45e89e30a6e 0x17c2768046829f 0xa2c13389811786)) (q (w 0x1c40dd81c701e2 0x13dc29b8a0d0002 0x22f44f1852f13e6 0x11e0a789950096) (w 0x84648385511e3d 0x361c23c81411b4a 0x14bc4f984f717ee 0x265402588bd13c6)))) (q (q (q (w 0x1c41c68047029e 0x842121c1010da2 0x13240bc85010282 0x449b824308ba) (w 0x27cc27b8537141a 0x12c45e89e30a5e 0xe34023814f132a 0x84608086d100e2)) (q (w 0xd14073805f0299 0x4080807111c6 0x283429789f309ee 0x12c45e89e30a6e) (w 0x7dc0df414d8ade 0x40403889070b22 0x6fe2b7804b117a 0x39740fbc3c5055d))) (q (q (w 0x6fc02f818901ba 0x36740bc856f029a 0x1b4410881430b56 0x13dc0388101071a) (w 0x2834000852f13e6 0x12c45e89e30a6e 0x846023814f132a 0x16441d5831b0489)) (q (w 0x110c25184a50612 0x16ac0468d3b02f2 0x13dc00780070286 0x1c8c15989d50c3e) (w 0x366c0bc8ebc8487 0x2d7c0a984370222 0x1eb43d787030ece 0x272447180e7190e))))))) (q (q (q (q (q (q (w 0x280c03985a50486 0x283c4ea861f054a 0x53c4ca80470422 0x13dc0388101126e) (w 0x4502852f13e6 0x22f44f18537141a 0x13dc6b040478096 0x1d8c2348152829f)) (q (w 0x1dfc3e187c70d8e 0x26540a0890707ae 0xa2c073838b028a 0x14bc4f9810111c6) (w 0x11c50585ef00e2 0x14dc5068001140a 0x44402588bd13c6 0x21c0c7899481cf))) (q (q (w 0x2724507838d16d6 0x1c4080814f01ce 0x4502852f13e6 0x22f44f18537141a) (w 0x21e0238a0b0096 0x50c02e87b71329 0x14bc4f984f70202 0x11c505866700e2)) (q (w 0x14dc5068001140a 0x21c02588bd13c6 0x349c73c890680bb 0x283c5018b7b07e2) (w 0xf445b58175036a 0x282c2f780710202 0x5e40008a05008e 0x1746c3844509ee)))) (q (q (q (w 0x14bc4f98537141a 0x39e02588bd13c6 0x13bc06282e702d1 0x71c4ce83d7154a) (w 0x199c2f78071120e 0x15bc50280471416 0x133427b81790b56 0x14bc4f9805d1b0e)) (q (w 0x278c29b8a0d0002 0x4040438309117a 0x31fc18240c58096 0x74c1e286b30dc6) (w 0x39e41f88a0302ea 0x10dc56180dd018a 0x2814080808d0532 0x3c0238a0b0002))) (q (q (w 0x21c2d5856f000e 0x361c22284f702f2 0x27cc29b8a0d00ba 0x12c45e89e30a5e) (w 0xeba046c0e7132a 0x6fc50185651cf2 0xe34368802f029a 0x361c0bc808d141e)) (q (w 0x21c2d5856f00ba 0x13dc50280471416 0x14bc50689f30002 0x22f408089e30a6e) (w 0x2602023c0710096 0x12e00084f7057e 0x176025813f0151 0xafa014c02d0051))))) (q (q (q (q (w 0xa402e408780a2 0x2724507405d808e 0xf5c4a4892f11c6 0x33840e38111120e) (w 0x3d409d899500e2 0xa4043885300ba 0x3d4670803f008e 0x11c014808710a6)) (q (w 0x17612882b6807f 0x280c004818900bd 0x17430587190172 0x20143b8813502f2) (w 0x22f475a84f7008e 0x1fea046c9e30a6e 0xe2c08888e30402 0x1f345bd875314ba))) (q (q (w 0x22f436686d710c2 0x2344ca83d10a6e 0xfc506860b00e2 0x5e4756408d93c6) (w 0x338469d866b0a9a 0x2342c6802910a6 0x22f475a84f7008e 0xfc50689e30a6e)) (q (w 0x4141128346811b 0x17c28f40a98c5a 0x13dc0c48d3b0012 0x1fc42980a919c2) (w 0x22f475a808d008e 0xfc50689e30a6e 0x120c6ec82928013 0x226c41582f5141e)))) (q (q (q (w 0x18c018807703b6 0x13dc5cd8a0500a6 0x2834285856f00a2 0x36744ca83d1007e) (w 0x1c4004804700aa 0x2401588bc8013 0x972004c03f141a 0x4ec588835d05ba)) (q (w 0x246de402b8662 0x1bdc12986de807f 0x283403883f900a3 0x14e0048a0313be) (w 0x2b8c52f81ff18c1 0x244f9844900e2 0x123403740558cce 0x282c02a8192811b))) (q (q (w 0x278c2fb86dd0e46 0x45028053141e 0x22f400489df141a 0x356c5054055807e) (w 0x17dc02a89950262 0x28140298a0f13c6 0x1c44ef8a0d0002 0x1c8c14140538012)) (q (w 0x402ac6dd0dbe 0x244f9852d141a 0x2c5a05cc0530b5a 0x241c03b81e91d6a) (w 0x21e47558bdb1136 0xe3410a822b0f16 0x28142f589e30166 0x27cc02380010daa)))))) (q (q (q (q (q (w 0x1c401f88bd0012 0x14c05c8a0f0d9e 0x2ce00489f317ea 0x1e22056c6010159) (w 0x9bc288851516ce 0x31611d85eb1a52 0x278c429820b0c59 0xbd444d807d00ee)) (q (w 0x28340008a05018a 0x2cc4ca83d1015a 0x14c2d680b9141e 0x281c4e2803f117a) (w 0x27cc023806300e2 0x246c2403f8012 0x214c75a895080a7 0xfc023803100fe))) (q (q (w 0x2fd2023c5ad00a6 0x27cc0238a030792 0x8a2004c03f0012 0x11201fc28504be) (w 0x1161b0835f0cea 0x49c0fa808302c1 0x2ac2023c4790c1a 0x3a92013c027004a)) (q (w 0x1141144053870a 0x17c411d84b0808b 0x193410c85b280c7 0xe5c3268bf30da2) (w 0x130438940778da2 0x9b403282fe80fb 0x3b4c071878116a2 0xb4c5ab83950706)))) (q (q (q (w 0x115c3c981a1042a 0x56a032c31f16fe 0x2b61d68d3f0492 0x11e45fb82370589) (w 0x2ce018807f056e 0x2e6176824d0cf1 0x1a7c35181c90555 0x268c4688914818b)) (q (w 0x1fc23c40e7944a 0x9dc0b140f58062 0x41610f84ca8203 0x1e6127807904f9) (w 0x49e12781430559 0x3baa082c3bb0209 0x4c62a985590df2 0x13ba0a2c2fb1c89))) (q (q (w 0x30426382bd093e 0xa840de408b8116 0x152c160840302e6 0x3065df81cf079e) (w 0x3b4a0a6c32b0685 0x21845bf831f16ae 0xc420a9c6cd0dae 0x5c458415b9036)) (q (w 0xc7c5b641699316 0x26bc00b88be831f 0x1fbc383836a8327 0xe2c57041b58d62) (w 0x6f6366891111da 0x12820dfc13908f1 0x337422e41c783e6 0x14c454441db899a))))) (q (q (q (q (w 0x7fe081847883e7 0xd82100c80102ca 0x82e09a809704a2 0x6ec0eb80810401) (w 0x13dc3f781888103 0x26ec6ed88d883af 0x10a100c1cf0386 0x14c27181a70262)) (q (w 0x308406a89268087 0x4c61c68bc880a7 0xa0446c81c311f9 0x87e1f482908423) (w 0x9440448b1101e9 0x7ac13c408985da 0x320c1ac422b8016 0x229a11bc6350c62))) (q (q (w 0x138c6b642438282 0x316c08a8694848b 0x10a4575425393da 0x8f4136425d863a) (w 0xbac39a406980d2 0x4d4121423d8cde 0x391c71a81448487 0x226005808884bf)) (q (w 0x13a133c6bf0e21 0x1a8435d867b0b6e 0x32e4464426d8d4e 0x89c138cddb04df) (w 0x9e66ed8e6a84ef 0xf141e883611161 0x267445f813f02ea 0x230427b8c09087a)))) (q (q (q (w 0xf2422142918002 0x2642148c2910527 0xf141e886e3060a 0x279c4f2817503a6) (w 0x4fc29084450a66 0x13dc000843d133a 0x376c14882930ade 0x366c6d289c904f2)) (q (w 0x9c413b84f70a02 0x22e2138c00b0aa2 0x20e213bc8c10bde 0x2c144d0820b035e) (w 0x32d421e8a190da6 0x3cc07a84791956 0x244c27b81d90716 0x9bc105c0dd1c7a))) (q (q (w 0x13dc6d285070a0a 0x8844f7427991de 0xa5627b82948527 0x9e6138855104f1) (w 0xf141e8809711ad 0x239423c813302ea 0x447383c901e6 0x1e8c184814e8543)) (q (w 0xa8615088ec854f 0x285c4cf86d31609 0x2c0c0e68b048557 0x51c73641cd8716) (w 0x22443338175015e 0xd644cc8991132e 0x15541c582ab039a 0x6ec0d780970542)))))))) (q (q (q (q (q (q (q (w 0x122c4ce81631aca 0x3d423c84430266 0x1b7c07982750bc6 0x89c153814b0792) (w 0x36942b7843701ba 0x13dc2808d9b1586 0x143c13882790002 0x141a0a3c00b0aa2)) (q (w 0x9c627b88c901fe 0x23bc2a882799972 0xa860a38a370aba 0x229a155c2e50b81) (w 0xb0c36d42ad8246 0xa840a38246856f 0x51c13082a0828f 0xe6c06a898e828f))) (q (q (w 0x91e13c88ee81ab 0x9e610a8ebb1269 0x398a091cecf0245 0x169423e807710f2) (w 0x279c4f286e50bd6 0x16247568533137a 0x14046cd856f0b16 0x48c0058001071a)) (q (w 0x15742ac8553048e 0x2302091c551028e 0x2392150c8e701fe 0x30a215ec8bf01fe) (w 0x231c45c82f709c6 0xb062c58f08857f 0xb0445380ff1199 0xa8413c82bd1d9e)))) (q (q (q (w 0x366c561843701ba 0x2c000838d0a02 0x15442ae82470246 0x3545194123828e) (w 0x91e30186091432 0x1a5c70386691169 0x1f24568884519e6 0xbdc2718c8f0f8a)) (q (w 0xb0e2fb81d90716 0xb046a980a71341 0x76427b8e3d1226 0xe2c21b82791432) (w 0x288c51b8ddb11de 0x369428280dd052a 0x51c2a884f70a0e 0x29e65c88c90246))) (q (q (w 0x284471e82c11215 0xa841c581d908da 0x366c56184370a66 0x2c17b80010a02) (w 0x15444f38e750543 0x29c0008a21028e 0x40918a251ab6 0x37456142c5814e)) (q (w 0x3fc69b42cd8aa2 0x1acc0e942d99586 0x405242db98fe 0xb7416082ac85bb) (w 0x39ac156c2f7002a 0xb642808d9b1bb6 0xb0a16cc00b0aa2 0x240c466853b0ab6))))) (q (q (q (q (w 0x5416e82c11d5a 0x14042b782f705b6 0x52c13a8d9b086e 0x4cc6c3844502f2) (w 0x369456180f308f2 0xb0e005855109ee 0x9e448882c1142d 0xb0c476838b1c7a)) (q (w 0x2b0c6d28437054e 0x427b85011b36 0xb3416c800b0aa2 0xb140538123028e) (w 0x95609a82548587 0x29c1618d5b1a6d 0xb362a880cd0246 0x13dc5618da5054d))) (q (q (w 0x370450d42a78002 0x37413c42d99ab6 0x24846cd8ac3086e 0x154416682d91ab6) (w 0xb140538123028e 0x3a2c15440a78586 0x7ea091c3d11492 0x43c56b81ef0f86)) (q (w 0x18c4ca813504aa 0xaa0a3c5f10302 0x22007c001001e 0x2fb41b6402b814e) (w 0x7ee6ac89ac814f 0x14cc1874255862a 0x95601582548553 0x9b60cb865504d9)))) (q (q (q (w 0xb0e4d485331359 0x373436c85b91a85 0x366c15381fb0e4a 0x720fdc02b0aa2) (w 0xb163698e4d15b6 0xb3633383c50169 0x26a214ec6670539 0x21141c38a8b0086)) (q (w 0x21f45bf88171046 0x2f94440887910f6 0x15bc21b80dd0bc6 0x14046cd8ac30db2) (w 0x26c439686d10dca 0x26cc4d289bb136e 0x40158551135a 0x1d544c842d98016))) (q (q (w 0xb0429982db93e2 0x268c131899685c7 0xb9e61185ce84c7 0x199c2998c5b1129) (w 0x14cc4f342e9822a 0x22c73482e905eb 0x103c20584110b76 0x39d414183c51c2a)) (q (w 0x43d886df055e 0x366c280856f1b4a 0x1544561873f010e 0x1b2045c00b09ee) (w 0x288450b899f0da2 0x284484406d946a 0xc7c10b8c7f1436 0xad2131c66704c6)))))) (q (q (q (q (q (w 0x28945088999063e 0x22c171806d04c6 0x10dc280856f0002 0x2b0c39f80dd1b36) (w 0x2c36e8551054e 0x211402188b880db 0x21ec43e8b7f1046 0x17c436888c51102)) (q (w 0x230446188cb118e 0xb64000806d04ea 0x14042b7825503f6 0x2c2a88ac301ba) (w 0x2792021c02b00e2 0x27c44f4899100ea 0x473482f50a66 0x1c605d88be80db))) (q (q (w 0x230c46588c71172 0x1ac000806d1182 0x280c37281d280db 0x1b45028a0f1416) (w 0x87c09f8d87088a 0x10c1e48443133a 0x3694153856f0e7e 0x13dc2808d9b1586)) (q (w 0x7ec16c80010aa2 0x9b2021c00b04aa 0xae40cb82d70de2 0x1b60058ed70de6) (w 0x672021c04312f9 0x3dc0b88baf0162 0x140203ac00b03ce 0x26c3d0408b8016)))) (q (q (q (w 0x2c627b85071b4a 0x26e402180bb8aa2 0xb340ed40f78056 0x7ac04e82c119ae) (w 0x268451982931446 0x1c3a0b8c43d0022 0x5c4489819d8af6 0x268418f8c7f1432)) (q (w 0x10dc23c8a230022 0x141406e80f3052a 0x154427b85071b4a 0x28cc01589b90086) (w 0x5e207bca0d01ee 0x1414756817186c6 0x65c35e86f11b4a 0x26820cbced70aa2))) (q (q (w 0x442d285eb08ca 0xa5423c84371446 0x369428280dd01e6 0x10c2a884f70a0e) (w 0x65c50c802b1372 0x10c51b80f70176 0x23ba05dc02b1372 0x283405d855d019a)) (q (w 0x262a05dc0430aa2 0x6bc0578097160e 0x58c0ba88930c8a 0x199c0978d651486) (w 0x267407a847909c6 0x3cc4d48ec1136e 0x89c2b784370886 0x14046cd8ac31b4a))))) (q (q (q (q (w 0x15542ae89bb09ee 0x413a85510ab6 0x169436989ad1366 0xc3c03d83c9135e) (w 0xac021814b0176 0x33446c40af8016 0x1ec0158551015e 0x25a057c0430176)) (q (w 0x674388898b014e 0x16e41f888fd0de2 0x356c4db82830582 0x52c18780010dbe) (w 0x5e403d8d9b0a02 0x13dc6d284790266 0x3de0058ac301e6 0x154446c855d1376))) (q (q (w 0x2ec03d802b135a 0x26ba015c0af0086 0x33401540af858a 0x2faa015c0430aa2) (w 0x36474e40439982 0xae403682d70caa 0xa6a036c3f91dae 0x2c1f240bb8016)) (q (w 0x36600585a2819b 0x38120cbc00b08fd 0x2c37941db8016 0x7ee005886a83cf) (w 0x150a10fc00b134d 0x2c0a842558016 0x98e005874082a3 0xc2a136c00b0859)))) (q (q (q (w 0x2c0ab42938016 0xa6e005831682af 0x31207ec00b01f9 0x2c04840c58016) (w 0x2e00580ac8123 0x2b627b8def02e1 0x297c04a8219090d 0x202c4048779102e)) (q (w 0x15ec1ef85a11022 0x26840fa88a10da6 0x1fc088813502ca 0x330c69d801b067a) (w 0x244c04080ad1432 0x26c14c826d0802 0x28ac01580b109ee 0x138c4dc88ef13b2))) (q (q (w 0x28344be8a3313de 0x39e414c82de815b 0x4bc15ac4f702f2 0x95423c42cd92fa) (w 0xa642c887a905b3 0x13dc5cd81790a3e 0x70c00f85a085bf 0xf7c0ce8a2305be)) (q (w 0xac16689130af6 0x28344f784e312fa 0xb7c402401f9466 0x268409a8011056a) (w 0xa5200fc97d003e 0xa6414accf71b4a 0x4bc27b81791cf2 0xbac5bf82ba859b))))))) (q (q (q (q (q (q (w 0x1f443c380691052 0x1b4c304801d05c2 0x682034c31f042a 0x2dfc5ab82d3011e) (w 0x168452c88110236 0x244c0e1857b07be 0xc7c0348a23059a 0x25f44ec8a2b0056)) (q (w 0x28cc4f7860909c6 0x1412034ca19042a 0xa641668da502fa 0x1dc40088179100a) (w 0x7c03489a1026a 0x7e506897d09ee 0x1a63988e7f0479 0x26e4477801f0159))) (q (q (w 0x23e07980f4803f 0x2b60978a750802 0x2b4489808102f5 0x138c477897d0136) (w 0x28cc5068a3713de 0x268208dc01f1372 0x2f943288671130a 0x28ac51181ad01ca)) (q (w 0x1b944f784e313b2 0x297c36881eb0a8e 0x28dc47788a910ce 0x5ea0bec97d141a) (w 0x18240be417b8386 0x22a44378845034e 0x138c51b817b1226 0x5ee4778a0d13de)))) (q (q (q (w 0x46a081c1031bdd 0x26e4519801f02f6 0x46e087883e803f 0xe2c09187c31605) (w 0x202409585a082f7 0x4bc0bd89a1021e 0x25f40158e3d1226 0x88451184e303b2)) (q (w 0x28cc4f7801f11de 0xad4166417d941a 0x157c4898a37025e 0x7644be8a2b1c7a) (w 0x5f4506801f11de 0x116419e8478834f 0x14944c385e0835b 0xd7c57486c3035a))) (q (q (w 0x4d41288b1106c2 0x5f44be81a71342 0x26843318a18834f 0x15bc0cf87710206) (w 0x10243e5880d0b42 0x138c0be81a705ee 0x28cc4be802b13de 0x7c477838b03b2)) (q (w 0x20fc0a2401f941a 0x1a520bec667021e 0x1e6208dc6670236 0x86404a41a78fd6) (w 0x1eec40b87770b6a 0x8cc45083570f6a 0x594088827d03ea 0x2d5419e84370072))))) (q (q (q (q (w 0x17a469d8bd70036 0x15ec1ef826d0da6 0x1b44898e9d1432 0xae404d822b0162) (w 0x7c47789d91456 0x13dc18f89b913de 0x8ac4be401b92fa 0x141421e8a1880db)) (q (w 0x7a04ac567058a 0x119c2d0406d80da 0x8ec42586af02ee 0x1eec406857b0bee) (w 0x1a8a0bbc3df0c22 0x296c78185230146 0x1954136836300fa 0x2864048810302a2))) (q (q (w 0x244c1ef86111d42 0x6c04a898f00da 0x7c4778ed7045a 0x288c4d08a0d1372) (w 0xfda00dc97d09ee 0x141c0ae8cd71e2e 0x286406e81030312 0x7ac056801d1ba2)) (q (w 0x297c5258913025e 0x22a4439886716fe 0x6c51b86d10732 0x26e4477897d09ee) (w 0x6e51189a1141a 0x114c35280a30c55 0xae40588e9d0cee 0x7c4be8ed705da)))) (q (q (q (w 0x2b4489401d9372 0x22a44338a5f1496 0x23bc4be801d146e 0xa5200eca0d1372) (w 0x25d2036c4f71d3a 0xd443da8ad10306 0x10dc0e183df198e 0x4445eb856f1226)) (q (w 0x5e4136862b017e 0x91c50c806d08a6 0x13dc15980d503ca 0x27bc00f88ef12fa) (w 0x1f600f8ed7063e 0x79406a810305b1 0x854599409589ee 0x23bc4be80951432))) (q (q (w 0x28dc18f8a0d003e 0x268400d801d00fa 0x44402401b941a 0x3a74219401d92fa) (w 0xc7455f8aea80fb 0x5844ee89d08147 0xcfc06e80470802 0x219c5bf8a5f0146)) (q (w 0x4450688a910e6 0x15bc09a84f702f2 0x28dc1cc897d0ee2 0x2864369821500fa) (w 0x23bc27b809502f2 0x740fd801f0112 0x26e400d897d026a 0x8341db8dae8037)))))) (q (q (q (q (q (w 0x7640e683370ade 0xe2c58187c515a2 0x38c0758004803b 0xb5c00e4005863e) (w 0x2b440028c8d1432 0x1f14120823f1492 0xf445818b230f86 0x2764515850f1c7a)) (q (w 0xe2c00f897d0296 0x7647781d9063e 0x11e0ec8a2b0abd 0x11c51b80bd0039) (w 0x23bc0ec831f0716 0x765118a0d0036 0x244c16082791431 0x38f406e84370416))) (q (q (w 0xe2c13485070a0a 0x25f427b88ef0036 0x7a45374047800e 0x39e41e288a11a0a) (w 0x2274489892d09ca 0x23bc0ec89ef1c7a 0x361c02c8c090036 0x5e40238a370ade)) (q (w 0x20143b8813509ee 0x288c00e89a112fa 0x39e4036401d941a 0x8cc09780950d5a) (w 0x25f401e8b231226 0x741c5801f063e 0x6c4778a0d03b2 0x28ac2af8a36808f)))) (q (q (q (w 0x11c4778a0d03b2 0x2244d040478036 0x7c4be82ed008e 0xa340d04059803a) (w 0x7c02386131432 0x7450688ef0716 0x1b2023c01b00b2 0x2546c38e790992)) (q (w 0x7c01e89130ee2 0x2834477801b0716 0x11c4d08135003a 0x11ac46e406d92fa) (w 0x39e42d08a19048e 0x1ef4406812b012a 0x21b4438891316fe 0xac586803d10e6))) (q (q (w 0x7641c589ef003e 0x4d402c801d11de 0x6c4be80471342 0x1b451b86d1141a) (w 0x764be8ddb0037 0x7e0e7857b0331 0x58c0af80ef01e9 0x3b3c6ed8a36807b)) (q (w 0x1662bd8cc8808f 0x13dc138817919a9 0x4bc00d814b1cf2 0x4445f8406d92fa) (w 0xf7c4408b7b06a2 0x3fc27b831f1496 0x7451b827f1342 0x283400d897d1372))))) (q (q (q (q (w 0x244c023806d1226 0x6c4be8a0d00da 0x361c0c88bc28037 0xaba00ecae314be) (w 0x41a023c3e90282 0x1b61538f1713ba 0x230446380711195 0xf2429982751186)) (q (w 0x1f600d80011a4a 0x2264e4813f0569 0xa6c08482910a09 0x231c6e189c90ad6) (w 0x5e2051c4f70036 0x5ec14c88b10486 0x13dc05188a5054e 0x446382771182))) (q (q (w 0x1f4459801f0036 0x14cc46088c709c6 0x28e015801b0002 0x1cb446582b700e1) (w 0x230c46088c70146 0x403e853304ea 0x4246f740718036 0x28e04e819680fb)) (q (w 0x22c445382430569 0x34944598063003e 0x29446380011182 0x14cc46384e30002) (w 0x34d408882e68163 0xf64050879d029e 0x67403480b5114e 0x199c46182750476)))) (q (q (q (w 0x1b4400088c101ca 0x424036406989c6 0xabc3d881411bde 0x18ea05ac001016e) (w 0xbdc1c682bf128e 0x1a445880b51166 0x39d40728d4d0c92 0x446088c304ea)) (q (w 0x232c36888c709c6 0x405285330162 0x1a600d802b00e2 0x5d2038c3c90035) (w 0x1c44e489e5027e 0xf440bd890311be 0x44f38667042e 0x6c69289a913da))) (q (q (w 0x40fb817480e3 0x2c64458902814b 0x2940a181411392 0x44f383c913ca) (w 0x237a052cd251352 0xad404481111292 0x1c448185e513ca 0x2944c8821707a2)) (q (w 0x199c69289a903be 0x6c4f6800113ce 0x2792038c0691172 0x1c44f880cf0792) (w 0x27a44de802b0a1e 0x27b400d800113ce 0x3cbc315407180d2 0xa643dc858b104a))))))))) (q (q (q (q (q (q (q (q (w 0x22408882a70b9e 0x39d410b8903056a 0x279c33388b900e2 0x1a44f6801b0002) (w 0x240c0a082b48113 0x34944d482f7002a 0x44f380891322 0x6c034807113da)) (q (w 0xa6c15685048113 0x18dc46f8dc30ad6 0x279436c87251352 0x22e427b80890506) (w 0x6c038800113ce 0x204a044c06913da 0x53c39f81391bde 0xb6c57b80a111be))) (q (q (w 0x44f3834d063e 0x71a052c9f113da 0x5e44b784cd081e 0x2d627b8d87055e) (w 0x94c05a807d0f61 0x15ec462887d108a 0x1b74023890300da 0x27b433389f11cea)) (q (w 0x2944c8800113ce 0x3b2c58640479172 0x1b636881df071a 0x279403680471351) (w 0x27a44de850f019e 0x27b445c800113ce 0x1a4038808913e2 0x37ea023c01b0056)))) (q (q (q (w 0x5d42228111031a 0x199c27b83d10f6e 0x1b6582899880d3 0x1b2023c0470011) (w 0x2f0c0d780dd012e 0x242c097816302c2 0x1b4c0ec8e3d0716 0x41878a1111ce)) (q (w 0x66c07a83c90296 0x1661ef805880db 0x11140dd8a9105e1 0x32a2038cd8702c6) (w 0x37ec47e882510fa 0x18ac5e18445025e 0x1f5a03ec66700f6 0x1c409788fd0422))) (q (q (w 0x26bc4c5807d0ade 0x239203ec66700f6 0x1c2034c17b00d2 0x23ea038cbc30ade) (w 0x4d403e801f00d2 0x99a034c071025e 0x2fb44ce80a70cbe 0x5e40d78bff0532)) (q (w 0x20143b888391b0e 0x13dc6ec8135012e 0x1a6271806880e3 0xe2c5b28b2d01a5) (w 0xc7c1e886d303b2 0x267c4db8a1711da 0x3764036807100d2 0xf24000802b09ee))))) (q (q (q (q (w 0x178c03d819b01ea 0x1a600d80470dbe 0x4bc48080fb1199 0x97c6f2816502c6) (w 0x1b633383d102f6 0x11c03d80691a01 0x1142034c0090036 0x73c1e088af09b2)) (q (w 0x1f0c120857b003e 0xf4409184b100da 0x2c2036c5e50a1e 0x5f444b81e903de) (w 0x1b44c881351072 0x27a40cd80f513c6 0x27942f2807b1352 0x44f389ed0792))) (q (q (w 0x11c00d802b00d2 0x65c099817880d3 0x3dc081829900db 0x1b7c39682831bb2) (w 0x1ec00084f70dba 0xc4c4a440718336 0xa84473829903b2 0x1f627b80011bb2)) (q (w 0xe3437281490f89 0xf4403e8a251dc6 0x39d403184f70002 0x4bc00e407d8002) (w 0x7c12288fb107e 0x7627180011332 0x29c25685b90e21 0xad41f882990d7e)))) (q (q (q (w 0xa0c3968bff1bb2 0x1b7404b8d8702f2 0x7409a88050dbe 0x473a84f700fa) (w 0x56a00ec07100f6 0x323c3f481bb078a 0xe2c09a810f0f86 0x51c03188e3132a)) (q (w 0x1ec00e8a05135a 0x1a40008e750336 0x76015801b008e 0x1f0c6dc8ddb11d9) (w 0x8ec51a8b211492 0x4510831f15ca 0x2442038c07b136e 0x376415a88ed1c7a))) (q (q (w 0x1b7c396828309ee 0x1c44cf81350dba 0x1ec4db80011416 0x1a400d8047003a) (w 0x359440d8812803b 0x545c9890303d2 0x264409a811b13c6 0x279c73a819b00c6)) (q (w 0x1ec4d482f70002 0x11c034801d13da 0x73c12c401d8036 0x98400e40478af6) (w 0x6c30f81b10036 0x7439486d9003a 0x26b46ac80698036 0x356c00e406980d2)))))) (q (q (q (q (q (w 0x19c39d40718036 0x3a407089830f16 0x1b9457f8b27178e 0x1b4c2f582ef071a) (w 0x279c4f289f1042a 0x1c429989bd13d2 0x741308dc10002 0x1a40ef802b0036)) (q (w 0x5e467b40678012 0x229c12180dd1cf2 0x1b9476788b115fe 0x1c4465838d15ca) (w 0x98410a80011182 0x370403388bf0da6 0x13dc015801d00d2 0x19e03388bd0036))) (q (q (w 0x2754134861f015d 0x1a600089b10e46 0x1b4409881b90675 0x26c418f80691376) (w 0x6bc04b40698002 0x1a44c580719cce 0x11140c480dd01fe 0x53c02581791a8e)) (q (w 0x17dc27b8bc31b0e 0x44d889a904c2 0x26ba034c12f00f6 0x1e3c412861f0082) (w 0x1ee44ea8ad1102e 0x2d741a789bb0f6a 0x26c418f823b07be 0x27743b640418002)))) (q (q (q (w 0x1dc40bc8007133a 0x4d400084f7100a 0x1044c5807d9b82 0x1ec130806911fa) (w 0x23c40ec81cc8083 0x21432740699346 0x22440ec818b09da 0x1d145d980c911ae)) (q (w 0x1a42558bb50f8a 0x3fc6ad80711242 0x15bc009818901ba 0x2f0c0a7804b02f2) (w 0x984020800109ee 0x2892009c91d025e 0x5da025c99901ae 0x2b9448a89f1039e))) (q (q (w 0x23ec76789a280d3 0x356c03e804b00d2 0x98402086850002 0x7403380090026) (w 0xaaa009c02b0036 0x2fd44ff401b8b52 0x107a015c013003b 0x10621981e7019a)) (q (w 0x297c39d81a90e3d 0x86407180490dda 0x252468e87c30436 0x36e476d81cd1cbe) (w 0xf4418f81d90716 0x3cc0ff404b8da6 0x102453e811880cf 0x149c44b4069871a))))) (q (q (q (q (w 0x3552038c8991136 0x24009807d9dce 0x8cc2a2883e810b 0x4b42f18361028a) (w 0xf141e889910dbe 0x240c0f4807107fe 0x199c1c58e3d0aea 0x149c4f389ed1352)) (q (w 0x24778807b0376 0x4009808500ae 0x4c06340898056 0x3741ff8c62814b) (w 0x7641c581cd07a2 0x38f400980570aea 0x1f3c1e28c46814f 0x4b473380670202))) (q (q (w 0x29c4c886df162e 0x27b42ba8e3d1206 0x7641c580a513ce 0x15c778807b1db2) (w 0x2401580010026 0x22ea042c089010a 0x1ec463408980ae 0x149c00440a5936e)) (q (w 0x1ec1328ee904ca 0x2be76c89ac814f 0x4c0158265014e 0x2c60008272814f) (w 0x4c0158ea904c9 0x51455a870c816b 0x199c2f1890300e2 0x59436f81e303de)))) (q (q (q (w 0x22e456680ff01ea 0xac04282650162 0x29c00980b50012 0x2401582650a4e) (w 0x9940048e910026 0x2c5a038c0130056 0x410440b183c6 0x2f6004802b016f)) (q (w 0x264448180ff0161 0x18c00a80b19172 0x2f400482f7010a 0xac13280a700e2) (w 0x99429380b50026 0x18e00980090056 0x1c62e78bbb030d 0x1b7c18c87a90505))) (q (q (w 0x388205ec0ff0002 0x4c015826500c6 0x4f4534820680c7 0x1cb415b89e4818f) (w 0xe341fc86f7005e 0x2242ba8008805f 0x26a2064c0b50026 0x149c066c8b900f6)) (q (w 0x149c01789e681a7 0x224015800101a6 0x4c05a800900c6 0xb24044402f8192) (w 0x48457e40c98026 0x35608c887316f6 0x1ccc038821300d1 0x1654289859b0162))))))) (q (q (q (q (q (q (w 0xbdc13a86d10aee 0x156450a40718a4e 0xbe403483c7079a 0x1a42ce80d480d3) (w 0x63c10e8b490426 0x1b4418f823b01a2 0x141a034c2f7071a 0x20342d08551017a)) (q (w 0x73c08a8c8f0f96 0x1a44c880b104ae 0x77402784af00e2 0x3fc118852713ca) (w 0x368c06380b70192 0x39d405383f9071a 0x9d401580850002 0x2d400480630112))) (q (q (w 0x222017c02f0026 0xbc00980091c36 0x1ec453402f816a 0x254423c406391fa) (w 0x1b7c30f89e480d3 0xbc130802a80e3 0x364c012894480f7 0x2bfc43687bd126a)) (q (w 0x260c62f87d5161a 0x21e40898a3f0796 0x27c2012c47d00ee 0x22401785271ab6) (w 0x1de0158013016a 0x16942f58bd90049 0xe341e98071042a 0x15d403b86d10dca)))) (q (q (q (w 0x9d4017802b0a4e 0x1ec00980b50112 0x22009c009014e 0xae00980258a62) (w 0x2e45c0856303cd 0xbb41cd85a90caa 0x1b3402d8df4805f 0x2d2202dc3890026)) (q (w 0x37e401b821d02ce 0xe3400986cd07a2 0x1c61cd84a8806f 0x12d203bc5310025) (w 0x320c026871f0d5e 0x32b2026c3d1046e 0x36c009407b8ab2 0x21401588b8810b))) (q (q (w 0x173c6848cf4810b 0xc14440a79802 0x7b402d8b5902e6 0x21cc43387cd16f6) (w 0x83400d863f074a 0xe3421583390676 0x9d400986cd07a2 0xc7c2d680850296)) (q (w 0x135c23c40038dca 0xf4094813301ea 0x70400281848037 0x2dfc042814b04ea) (w 0x2dec1e88173063e 0x4c36686d710c2 0x21409781aa807b 0x6e00d80848163))))) (q (q (q (q (w 0x37407f89211245 0x58a05ac0850026 0x23e042815f011e 0x58205bc9590025) (w 0x30c02ec13500ba 0x2dc27b81e500ce 0x17205bc013010a 0x2205ccdb500ce)) (q (w 0x30400440b7816e 0xce4011833a817b 0x2140a580130d9a 0x25242b78f328047) (w 0x376c46f81d90096 0x25644f889e513d2 0x2140a582750a62 0x2dc1e880130012))) (q (q (w 0x16bc2cd874c8097 0x1b5c29889e51236 0xe34163842b0672 0x52c13a86cd0096) (w 0xc7c2e38009010a 0x12e05b83d10026 0x79462782cf13e1 0x25644f484f70006)) (q (w 0x12c2d482e50a62 0x4c2e38009010a 0x29240024003816e 0x2c8c58287c30092) (w 0xe2c71e8db91292 0x52c13a86cd03b2 0xf44009831f010a 0xce01984c6800b)))) (q (q (q (w 0x26a2024c52d0025 0xc0bf404b8a62 0x7c400d40b78026 0x4c298895911be) (w 0x2dc004801b810a 0x297c05682d48183 0x22a4433853112b2 0x2dc00980090182)) (q (w 0x47400940c7810a 0xb401c82848193 0x27c40178bd700d2 0x32404d80670a62) (w 0x2400982ed0572 0xb604280b7018e 0x2b9c02c81f51725 0x2bc40bc8c250222))) (q (q (w 0x142428385510532 0x14c44f8890313da 0x26c05680670102 0x2401680c909ee) (w 0x2dc06380130092 0xb60608181010a 0xbe4d580b91315 0x26c033805d0665)) (q (w 0xbc00480130192 0x2140018049005a 0xb6024826a8007 0x245447881e31805) (w 0xf427b8085016a 0x2dec6fc81110a1e 0x32436686d710c2 0x4a017c0130006)))))) (q (q (q (q (q (w 0xdc4c840398096 0x21845bf8b7b0296 0x14c40428857149a 0x215452f8039046e) (w 0x32428786cd0dae 0x376c46f40498026 0xf40248531005e 0x21400980390a1e)) (q (w 0x1954472402f8192 0x27c46ed8711037a 0x16842a884970786 0x9c3d282fd09c2) (w 0xb2c0b78a710f2a 0x152c2bd8ca9022e 0x68c10080bd038a 0x328c1bd837d005e))) (q (q (w 0x5cc64281110046 0xf4401e805b1bf2 0x21740a58275063e 0x2dfc3bc8b7b0f9a) (w 0x21442f880d10c2 0x297c01c82370a62 0x143c36686d710aa 0x264402480130192)) (q (w 0x9e00480130a62 0x347c017cddb13e1 0x32400180850026 0x2892024c0130be6) (w 0x14024405996c2 0x1402c80c90a1e 0x3242878003010a 0x9a024c009004e)))) (q (q (q (w 0x12400180131932 0x26c42f989a88093 0x124009800300b7 0x20640114049804e) (w 0x9042e483771532 0x6941e8831f071a 0x324287827b000a 0x12401380130006)) (q (w 0x4c0018c990012 0xc009805b004e 0x4440a74023804e 0xc7c00183df06a2) (w 0x9e04280c90136 0x2b401380251205 0x1b3436b886116f6 0x4c04280230192))) (q (q (w 0x9c38a8c90804f 0x9e01180030026 0xe64481814906d1 0x14c400d84f7015a) (w 0x8c06480270dca 0x30c0048013010a 0x16ec03c401b8026 0xfd422181f90606)) (q (w 0xcbc4ce850501fe 0x6bc4ee821f008a 0x5e4059824f17fe 0x25c3b88d87067a) (w 0xc27b808f100a 0x324042801b026a 0x21404d88048047 0x8c00d80c90006))))) (q (q (q (q (w 0x3b141c58e548007 0x52c13a86cd046e 0x1f340098003010a 0x215452f886116fe) (w 0x8e6fc83328037 0x28a401b803d00b1 0x2dfc5bd80850296 0x8dc42b8a4d10c2)) (q (w 0x1b3436b885514be 0xccc009850f0006 0x9e009804b0026 0x223c01e8dc711a9) (w 0x19c27b88610f9a 0xc36686d7010a 0x57c19980130a1e 0x7940338bc302f2))) (q (q (w 0xde009808509ee 0x2dec01b81110045 0x4c36686d710c2 0x8e00480270072) (w 0x7f2013c0ff0461 0xa0428380dd0036 0x2142c889dd004e 0xec27b80130a1e)) (q (w 0x9e07f8e168037 0x300c65281af02a9 0x13c0a78d870ee2 0x4d427b81791cf2) (w 0xb047048504806f 0xcec0c282bd1242 0x9c01b80dd05a6 0x302c043825d0036)))) (q (q (q (w 0xc0a586cd029e 0x361c42a8a5f16fe 0x15bc09a84f702f2 0x4c43080850ee2) (w 0x9e0c4804e8037 0x36d403388d51cf2 0x4c36686d70036 0x4d427b81790ee2)) (q (w 0x2401c8023010a 0x1bb41c1816a8037 0xd440a9811714a2 0x9d418f83df127a) (w 0x2dec42b80850296 0xc36686d710c2 0x2e6c61040238026 0x4cc001801309ee))) (q (q (w 0xbc46f4037810a 0x264400280d7005f 0x182c287808513c6 0xc00985f50c0e) (w 0x3b3c01740058036 0x240c4f180851c7a 0x6c00180130c16 0x39e4029804e805f)) (q (w 0x3084493839b005e 0x4c001801b18d6 0x26a40428005026a 0xc009801b0c16) (w 0x26544688906800b 0x239a00dc003140a 0xf7c48440238046 0x2dec0018611040a)))))))) (q (q (q (w 0x2b8c42b881710c2 0x2dec053402f90aa 0x1b5c42a8ae310c2 0x199c00980030d9a) (w 0x444048814e8073 0x2dec00185cf005e 0x1439382b310c2 0x242c50e8022805f)) (q (w 0x21427b8dd9005e 0x39c00986cd0dae 0x1b3436b886116f6 0x4a017c0130006) (w 0x1fdc020403b9e0e 0x2140f580130a0e 0x5e414c403d8e4e 0x4bc27b803b007a))) (q (w 0xbe0178005010a 0x1b5c42a8a5f060d 0x2dec00d80130d9a 0x4c36686d710c2) (w 0x3b805e 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,2040039),(1,434216),(2,14429978677),(4,96),(5,869298644212678696),(6,119860593139845),(7,1121514516997365801),(8,968380035038912647),(9,983093),(10,4169428084750654242847),(11,12953264180),(12,100609676443681),(13,11438017253680379330613),(14,16644751480),(15,34155954870292205112139807),(16,272366455901209402620680282134),(17,569499570089418071057866596383),(18,991305),(19,119860861976724),(20,14429528197),(21,598069),(22,14362288181),(23,596756620103100808682912800821),(24,84121834545192),(25,62569179974943606433710213),(26,118209781997620),(27,118206560542773),(28,7932608915634517368885),(29,596756620103100827374610473013),(31,70126183859667699789512744),(33,32702359277124525600797663009032324197346728927276),(35,279805884676485110276748025887),(37,105561237233728),(38,520010941839327926220216970605356313329708),(39,14631420108),(40,136904567160957),(42,1139547610359300137),(43,117658012811350),(47,1004420928095117408),(48,846760851511083048),(49,1121483172929060888),(50,4828276050758811778287664560619449406038810653),(51,10268876934),(53,1491011),(54,7933045821426577326212),(55,1121496922797932596),(56,9335137995816192131287),(58,66498041238175718977986705),(59,6510157877),(61,123315045764145496264917058),(62,14362542177),(63,84121834528808),(65,648593671881523241),(66,1245237),(68,117655797940248),(69,14899970263),(70,1121522213578809396),(73,117658012622934),(74,74962293187207959269286008),(76,34155954888307702126534694),(78,118211392823431),(79,14362550358),(80,532362276675227111700637868073),(81,968387730009636996),(82,1121528256127303704),(84,81373725884456),(85,138548733771828),(87,12885614656),(88,1396234092119064629),(93,12483674284),(95,968387732626989209),(98,5192910949640875522083311016607930),(101,5050852360840381470029183678054448),(102,136894030020632),(103,20771479608898945047914788972629917762),(105,1121449639368196120),(108,139100905914420),(109,991257),(111,279805581116707001826910928918),(115,767598995169893507983779209257),(118,66797763742192079183773727),(120,83572547919905),(124,10000425012),(126,968374537145172100),(129,125908511039621),(130,1139511322648936488),(131,136904097587406),(133,10537312308),(134,10000310324),(143,103366375186484),(146,1121522766354849833),(147,968374534258720808),(155,13208377720165559361615),(162,111225344864159682557124625),(166,103366643712052),(167,126458266828934),(169,20106723629176317131498320186482860038),(171,626470506219318860588716105780),(172,125908510875700),(173,7010586994712637522066),(180,819690320177823768),(182,26125523834744543262775689672621798926481331822614),(184,74961333861928435408994424),(186,7932775553768532779070),(188,118211594543254),(191,12885893184),(198,1616852743728062486),(199,11363757329598632009769),(201,1026875694917255192),(207,1040453574142926980),(211,1553800149451784236),(217,37783101327077308130410554),(218,1157564206884790324),(219,69521425950588288814538902),(223,968361341193601156),(228,1117020816129425449),(229,990882637664010292),(232,106115556941876),(233,4501514517374651056198),(234,33853944789819433645621292),(235,118211258556468),(237,105015642783903),(240,801724854700613693),(242,1040449725516685447),(249,10201538657),(257,10201538584),(258,1072164286016540534145626316841),(259,1657456611449176161),(260,126450683093079),(263,136349643186200),(264,864778000343506977),(273,90718635196456),(274,125905154768936),(275,139104932995112),(276,1044926384022028328),(279,70126147164355527891656745),(282,120960373170310),(292,100617059360808),(293,96218475716648),(294,127005338427432),(295,100616522227752),(298,1040457422702567571),(301,15436030054),(304,16712081448),(305,100615985504308),(306,16711860310),(311,136349643374689),(314,548888),(322,1044931881580167208),(323,16644243480),(325,85772108046369),(327,4464607518425933602857),(329,132503634845841),(331,4612231017761222754396),(332,16980353230),(334,36876406948852789460729918),(335,1116976276981866520),(337,113945095885355379990126633),(338,136905372803112),(340,1121452388818427968),(344,1153060604707446836),(346,1139536614235824278),(353,12885426201),(356,83569393983512),(360,1031442522436575284),(363,132506789388328),(366,136905305653289),(390,4612231011163414388767),(391,136896043286552),(400,824242853374230568),(401,90170222338100),(404,12282388532),(406,58034269215275157181071400),(409,100063679094838),(410,125906027847732),(419,97867541938228),(420,1139542662422175796),(421,103365100077108),(433,9150553418602596302968),(439,84121834528820),(461,1085494519158989007),(463,100616321048628),(465,4464634542225271103526),(468,139100906020916),(478,136902150586440),(484,16711983144),(489,16710942792),(504,1139536614437609678),(536,103366039478324),(545,125358017388676),(572,9798992004),(577,257522660409538627833044402184),(582,1031424930250530868),(584,19647258425752038611853334),(617,9482765972355580854324),(634,36876296250373396186456102),(639,14362091545),(662,991319),(670,968377283910877236),(677,11806353092075787255839),(683,36876296250373396387782697),(690,14832746653),(710,118210654576692),(744,864791743836618804),(746,14093875475599671697463),(755,37782510923156366763040785),(765,124805576818740),(766,139102315061300),(776,11437445230550093045801),(778,968361341596360756),(789,14899929286),(790,15302025268),(811,37782510945682611237027871),(814,887312490618208308),(824,1720442134777831503),(832,97867541979188),(837,81922609283096),(853,299612925378716573780503093289),(856,120960708714548),(908,100615381483572),(920,1396146124611772457),(923,716156463324733492),(924,824242854582845512),(927,10537312390),(933,136905372770497),(940,103364630306868),(944,16979828788),(949,4612231010613457305641),(952,122060220588185),(956,3547423),(966,126035128889807458127282244),(975,1842030525603495980),(998,3547457),(1006,8154023897061282119784),(1015,10268876852),(1016,1049454174515920948),(1027,12617670708),(1030,3514721),(1031,563016481257619518),(1035,3416421),(1039,86441664383096057816621070),(1041,3449191),(1045,563016480854884414),(1058,3481969),(1068,138546787024920),(1103,120960373202996),(1108,1711436584387518493),(1115,37783433390982034291671069),(1140,1026936177587101844),(1152,968358042658701342),(1164,309516143055693821953406476320),(1171,125352446599209),(1184,4464580491880165728294),(1191,933473892936810283072366239785),(1196,14362288225),(1209,563016480854868028),(1213,16643981337),(1214,16644243576),(1216,8486470663285670854790),(1220,309521886228275906565842387024),(1222,824256598612541575),(1230,14966956190),(1257,1396163716931960863),(1262,122610379243678),(1277,13208422760010325221414),(1295,8486529200182671515712),(1311,210015110283326),(1317,1720443783642275871),(1318,3416445),(1326,1396149973036736534),(1327,3383679),(1347,4501428928088258117663),(1351,824242854582845526),(1358,1720442134173589559),(1364,37782326356633689086230550),(1377,14765711508),(1381,1720437186975481918),(1390,11843354688055209811990),(1393,3383655),(1409,11806353092076122857501),(1469,3547447),(1470,4169428083101386858537),(1471,3547445),(1473,107598936367221066481573956),(1477,206716307046501),(1481,79172421296209),(1484,864776896871931929),(1487,1396146124611698710),(1491,1080950779504222263),(1505,14899929238),(1515,14430011540),(1528,968389379210002580),(1530,2031703),(1532,9150553435095270719608),(1552,126451958226985),(1554,118210788794515),(1563,8412152194057900466201),(1575,8560329705974398599375),(1585,5903647235698736742416),(1587,9298194926832661831741),(1588,1134992872836702269),(1589,131949516365865),(1592,819741998432395327),(1594,136347495702553),(1604,111225344864159682825822285),(1607,11806425149670160670752),(1613,968380035039117471),(1615,1117018059497611305),(1619,108202698242201285109932073),(1620,1720435537305067551),(1626,9150589481488032718968),(1627,74961333861926786544353400),(1628,16643792921),(1639,1711436585461653564),(1651,136353803935830),(1653,107598678076773038438522948),(1661,108312969494662),(1664,138555177173184),(1668,118203875909655),(1681,1616826354777866278),(1682,16980582593),(1685,8781690634858913194150),(1691,138548666663009),(1692,4612122897830362996761),(1693,125358419640452),(1701,136905372795073),(1708,105563317608512),(1709,16980582641),(1720,108312164221061),(1734,1441187618913255455),(1735,139104932995301),(1741,14765711556),(1743,107598678099293235598630948),(1746,14765670533),(1751,9335137996365948010660),(1760,16712081637),(1772,139102315061401),(1773,139102650605721),(1777,819738701575299126),(1778,725163654659670032),(1784,37783211921949165862780957),(1787,8855464081656862548032),(1789,1612350795918647366),(1791,122060489285767),(1812,13577312604388730609711),(1815,125351037247513),(1850,131956831232041),(1852,120410952949910),(1853,702645111263600673),(1866,279807697917532493240246542368),(1876,712729),(1878,125908712800453),(1890,1441187618040913952),(1896,15237519568273610039358),(1900,105559626539072),(1902,100062068400182),(1903,12214526006),(1907,10201342039),(1931,138553297854620),(1933,7748321630426986422324),(1936,37783101282033065653624863)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2652806 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x13c14b848b03a9 0x1e7c2c5858900f6 0xe8c1e283d9036e 0x8ec30882050ce2) (w 0x205c0a582750d9a 0x215452f8ae310ae 0x1cc45bf8013031e 0x1b944308b7b0006)) (q (w 0x1404281eb025e 0x1f7201ec01304b6 0x3ab4245850503aa 0x162c2c4805f1406) (w 0x8141e283d9036e 0x215c40b86cd0c22 0x4c0c7885515c6 0x2dec001873116fe))) (q (q (w 0x2140f5812f10c2 0x10601e84f7000a 0xec342803d140a 0x4c36686d7005e) (w 0x184401c8ba6805f 0x1b3436b886116f6 0x242a01dc0130006 0x81c6ed803b0046)) (q (w 0x2dec04280e70036 0x1b5c42e884510c2 0xbc00980030d9a 0x162c2c483f08047) (w 0xf1450b8a35036e 0x2dec30882050072 0x2b8c42b881710c2 0xc36686d710aa)))) (q (q (q (w 0x2140f5812f0026 0x4c011825b000a 0x292c00d4023805e 0x215452f803b1216) (w 0x1b5c4308b7b005e 0x6e01180130d9a 0x1b3436b80390081 0xac4f3402f8026)) (q (w 0x6e011801b005e 0x6e00d802b1321 0x2fc2011c3330025 0xae27b81e500ce) (w 0x24246ed80651199 0xf7c081890d122a 0x4440948a5d08f2 0x141fc814b04ea))) (q (q (w 0x1b3436b886116f6 0xbe04280130006 0xe6042802b0035 0x376c10a81531199) (w 0x40c10389151212 0x11e434283df0472 0x4a40178a5d173e 0x52c13a80390222)) (q (w 0x2174422886116f6 0x4c00186cd0dae 0x21400d84f703ca 0x39e40bc8026805f) (w 0x19c0178027825e 0x21400d84f703ca 0x292c03b8902805f 0x1b5c017885514be))))) (q (q (q (q (w 0x20a01dc0130d9a 0x342b2847900ea 0x22a403b88de801b 0x39e40bc815d001a) (w 0xbc01d812f03d6 0x1b5c42b8a4d000a 0x19c00980030d9a 0x21400d84f703ca)) (q (w 0x2dec0588038801b 0x4c36686d710c2 0x7940338027001a 0x3600d808509ee) (w 0x3600689950046 0x440bc89dd0469 0x21409a84f70ee2 0x56a008c00d000a))) (q (q (w 0x7ac1f48c9b0662 0x21400681350022 0x9547564005800a 0xdc0818479045e) (w 0xe6c2d485e3010a 0x146108c6b124e 0x4c01680030026 0xb5c2fd8dae8007)) (q (w 0x253a002c003044a 0x15ec4a0400d8ade 0x1aac22280bf1206 0x26444f383d10476) (w 0xc05586b10532 0x12c61085310023 0x1fbc03880050027 0x2ac3588563002e)))) (q (q (q (w 0x2a403640058006 0xc16884f70fde 0x1600280088037 0x7942298c2508f1) (w 0xc00b80128047 0x2814333828e8027 0x4c4d689951416 0x8c00d8017000a)) (q (w 0xb4405586b10532 0x1c62002c00309ee 0x1fbc0028013826a 0x6d436e40058006) (w 0x140b880278006 0x13dc35882d10532 0x27a002c0030156 0x27ba016c0050a5a))) (q (q (w 0x149c506402f8792 0x27ba017c02f0792 0x279a01bc5271ab6 0x15d429389ed16fa) (w 0xee001808c8073 0x2fd400080391dba 0x2402b802f006e 0x140168057015e)) (q (w 0x1600180170156 0x34da016c0db0406 0x3f2017ca0f000a 0xca401a800f801e) (w 0x141e488c8806f 0x89c4f64039805a 0xe2020c9ef007b 0xf2450683c91972)))))) (q (q (q (q (q (w 0x199c74a4039805a 0x32c458404587a2 0x39ec00a8045114e 0xc17b80011182) (w 0x22e46c788c7117a 0x1446488b30bfa 0xe401784f7005a 0x27bc29980458006)) (q (w 0x1260168a0d005a 0x264408883d101bd 0x5448180cb056a 0x26a44f689e705ee) (w 0x14cc0018d8f0002 0xc27b85fd1732 0x120c01b8994802b 0x2814505807305ee))) (q (q (w 0x544f189ad0516 0x42fe8d8f1cea 0x13dc00280450092 0x560018039005e) (w 0xb6016800512f9 0x5601780151a4a 0x2400282c904c9 0x9947548015005a)) (q (w 0x37fa002c02d002a 0xc8c02784790a7e 0x6c358801585a2 0x1ac40eb8014805b) (w 0xc112820f0036 0x6e04f88ba802b 0x75c00182250059 0x5445e402d8006)))) (q (q (q (w 0x565fa801b005a 0x237c2d48c4f0ac9 0x13dc2f1860b1842 0x2f0a00dc0030d62) (w 0x20ac2b7857b1202 0x1b9436488b70036 0x6e001800505a2 0x13dc35881790ac9)) (q (w 0x76448c402d8006 0xb4477402f8726 0xd8c04a8a23005e 0x1427b8f1b05a2) (w 0x6e1e8801b0006 0x67c4a781b31441 0x25cc2b785710702 0x1b5c415880f052e))) (q (q (w 0xd3403586c918d6 0x13dc78d82d107a2 0x155a016c003000a 0x32d44ee40378cce) (w 0xdc511819f0046 0xb44f78a330c12 0x1ac40eb82d10036 0xc00286e509ee)) (q (w 0x26e200dc0150126 0x281200dc01b0096 0x20ac36b856f129e 0xb636483d11842) (w 0x11e412a80231d59 0xb442c684f703ca 0xb450640378006 0x544f98005006e))))) (q (q (q (q (w 0x2fd400d89ad0036 0x5c1014015850e 0x5c14f401b8006 0x6c464402d8006) (w 0x560018015002e 0xc0ac401b81b6 0x6c4bd8014806f 0x6e2ae802e802b)) (q (w 0x5c24687390ba1 0xc4c888b90fde 0x1fbc009402f804a 0x5401740138006) (w 0x4c00e402f81b6 0x232401780151342 0x15ec5434015805e 0xbc4bd8014803b))) (q (q (w 0x540288004802b 0x2840df8980805f 0x13d41ef80630073 0x13dc00086e50cce) (w 0xc3c11d80cd0bee 0x140b48dc1014a 0xc00a83c9006e 0x1141fc802e808b)) (q (w 0xbe00a86d50112 0x227c30a80a30ac9 0x2462022c00309ee 0x11463488df0aba) (w 0x279c11d8d391206 0x2429981df1322 0xdc1e480010dee 0x52022c005002a)))) (q (q (q (w 0x13fc4f940498792 0x11601780450097 0x54017874b0585 0xe44814045808a) (w 0x27b411d89e31a72 0x13e27b800113ce 0x1400a80370a66 0xf7c01c890680a3)) (q (w 0x144505866709ea 0x39d401b84f70476 0x1437280150002 0xe42998a048073) (w 0x5401b804f0002 0x124022802f000a 0x26442998994806f 0xbc025802f006e))) (q (q (w 0x22e46f28c62805f 0x82411d852713a6 0x179c00081810216 0xc2ea888116f6) (w 0x149c00d88de806f 0x239c6338b028073 0x22043e680370072 0xde00086f70baa)) (q (w 0x540248ea90012 0xba002c02f000a 0xba002c0051dbe 0x14ac00a800501a6) (w 0xf22002c009005e 0xcd436a8089001e 0xbe00180150652 0xc194800f13c1))))))) (q (q (q (q (q (q (w 0x5419483350a66 0xc002802f0092 0x1400a803b1dce 0x1fc01f40058012) (w 0x53405d400f88f2 0x8a4158824b01b2 0x560018031050a 0x184114824d01b1)) (q (w 0x5423c800f00fe 0x20aa007c0030646 0xf442fa86d7001a 0x27ec38b834e801b) (w 0xc1a340158d66 0xc6001834a805f 0x3e201cc0030215 0xc086403b8006))) (q (q (w 0x1160018328807f 0x134a024c0030751 0xc2c6404b8006 0x14600180d8809f) (w 0x17f2029c0030bf5 0xc31640598006 0x1760018c3680b7 0x197202fc0030861)) (q (w 0xc34040638006 0x19e00186b080cb 0xd22034c0030eb1 0xc3f8406d8006) (w 0x1ce001880680e3 0x98a03ac0030ba1 0xc34540778006 0x1ee001836e80f3)))) (q (q (q (w 0x14f203fc003073d 0xc42c40818006 0x21600181ca8107 0x1d82043c003113d) (w 0xc39b408d8006 0x24600187ee811f 0x55a049c00303a1 0xc00b40958006)) (q (w 0x25e0018222802f 0x1ba00cc0030031 0xc08f406f8006 0x18600180608137) (w 0x49a04fc0030209 0xc00540a18006 0xd600180348017 0x64a051c0030641))) (q (q (w 0xc0b440a58006 0x2a600181b4814f 0xa8a001c00303ad 0x297c38e83551a12) (w 0x21845bd823b002a 0x27ea00ac85515c6 0x2ae27a86b31a46 0x13dc69d8007029d)) (q (w 0x312056c0050122 0x1c240fc867b09d6 0x59402880490e0e 0x13dc69d807b00c2) (w 0x1403382990122 0x59427581f88163 0x724040807b012a 0x2c405681331a76))))) (q (q (q (q (w 0x13dc04880670532 0x69c29c4095800a 0x1f34762876b1456 0x28fc1c883811102) (w 0x73c1eb857b003a 0x1b3c00640ad8dca 0x1448488fb1226 0x16942338ca6801b)) (q (w 0x268450c88230cae 0x28fc3b585f710f6 0x73c1eb857b015a 0x2e2a006c005001a) (w 0x23f450f83df002a 0x144d780a71372 0x1804186400d801a 0x28444cc8a231216))) (q (q (w 0x26e2006c005001a 0x14c4477401582fe 0x1b9400e839318d2 0x29e0ca8164803b) (w 0x13dc69d807b00c2 0x18600280670122 0x244c46686cb1be1 0x154400e890911f6)) (q (w 0x76108800500ce 0x8c040807b014d 0x1594030800d03ca 0x19c2a8809109ee) (w 0x29c00e8014814f 0xa4c0fc40158106 0x1c240b284c30d46 0x20403d862b0092)))) (q (q (q (w 0x8c33b84530152 0x376414c809503ca 0x13dc0488067002a 0x944f64015841e) (w 0x22200ac0151466 0x2400a801d92b2 0x8e29a89b8802b 0x560048cb90029)) (q (w 0x23a45eb80290065 0x1401c84f71a76 0x4bc6b88d3a804b 0x1427b8091009e) (w 0x2322024c1f30067 0x32e400e80490066 0x7ca00ac009002a 0x17c23c401d8026))) (q (q (w 0x25c017404980e6 0xec03a402f807e 0x2840178bf908f2 0x7400988c900ba) (w 0x560028015008a 0x92412780510091 0x11404f81db06c2 0x5600a8ce680bf)) (q (w 0x11e401d813b00e9 0xbe02280a1005e 0x237a00ac0150011 0xc744c889030922) (w 0x18c67d837b00ca 0xcb408881330252 0x184019804f0122 0x34008403b8a62)))))) (q (q (q (q (q (w 0x1464f80670aa2 0x540f9803b0056 0x31c456e854a801b 0x3408889031322) (w 0xec17b8c9f0066 0x14c4002801503e6 0x19f4695400d81b6 0x14414c8627049a)) (q (w 0x18c041800f00a6 0x4cc0948f2119f6 0xcc489832d0af6 0x2684342872f00c2) (w 0x154402780911432 0x3e00288c900ce 0x11c489812f196d 0x2324001800f193e))) (q (q (w 0x1450c89a109ee 0x339c00a800d18ea 0x1a245c140038012 0x32a41ef871d0b42) (w 0x26bc47e82110af6 0x20c6ed8033000a 0x205c3c68a5f101a 0x26bc42b885510be)) (q (w 0x13c21b80670aa2 0x262c5c580051166 0x1b2c3428df7135a 0x8c00289b9135e) (w 0x5400189ad1356 0x3600e80088007 0x34506805d1191 0x14001802f0026)))) (q (q (q (w 0x2414547805e801b 0x333c6c680a30106 0x22ec04d837b191e 0x293443087cd0032) (w 0x27d42fc8b8b10ae 0x26ac4ff80db000a 0xe00a8003001a 0xc2006c01703e5)) (q (w 0x4623c800f812e 0x114050800b0091 0x11e401f800e8017 0x4639f8010801f) (w 0x3a006c00d0005 0x34004400f80e6 0xc00b826e801b 0x984001c00d141a))) (q (q (w 0x22fa006c0031a02 0x240a009c0051c5e 0x15e425c8779103e 0x3c0218881027e) (w 0xe3c1bf8dfb009a 0x8fc010818d06f6 0x5d42d280ab0222 0x279c46f83d10cce)) (q (w 0x22e44c889e90082 0x1b7c2f186d50002 0x23401380131cf6 0x4fc4ce401584ca) (w 0x366c04580790886 0x1427b8ac31b4a 0x3c04e88a68033 0x15443838299003e))))) (q (q (q (q (w 0x231c0ba84e30032 0x1b7411380011182 0x378c1e88533004e 0xc1328027002a) (w 0xbc01380131ab2 0x24001800d04ca 0x3e1528d4a801b 0x4e0458f17020d)) (q (w 0xef446385331415 0x34ea007c00f002e 0x5600284f70072 0x24c0348011000e) (w 0x15740674007801a 0x27a44f889e711be 0x2622008c00513ca 0x1405280830dca))) (q (q (w 0x138c009856f0a66 0x1ac2f180110552 0xfe4000800b0dbe 0x1c001800d001e) (w 0x340018d250012 0x22c2003c00304ca 0x20c46088a50036 0x2aa2005c05d1166)) (q (w 0x22cc458808301e2 0x654012816500ba 0x1c4396869d06f6 0x5e408886dd0dbe) (w 0x23a42a880350052 0xe402c8087002a 0x1400184f7000e 0x19c78b89dc801b)))) (q (q (q (w 0xd407e400f8066 0x4c007800b008a 0xc02d80070002 0x40068055000a) (w 0x4940028003000e 0x1400380030002 0x17445d400b8012 0x27cc00386d500ae)) (q (w 0xe00280030016 0x149c01e400797ea 0x14ac00180070106 0x984680400b8006) (w 0x2e00586f7000e 0x20c2938d5b13d9 0xc75480070006 0x2140768902801b))) (q (q (w 0x1fc4c681e100ee 0x1b3c01b8991008a 0x149c03e89e50122 0x2c00180050a1e) (w 0xc754800d000e 0xb2005c0031db2 0x3600580031d52 0x3400185270779)) (q (w 0x144f2400b8016 0x10dc02586dc801b 0x20546cf8ceb041a 0x44f380911da2) (w 0x3e293850f00fa 0x46047816d1205 0xbcc4f48b9311be 0x1a4c64485150b3e)))))))) (q (q (q (w 0x199c0e9829d026e 0x279c71485270aea 0x1b429380010122 0x211403e80050d0a) (w 0x21ec43e87791046 0x3c3548a9d1102 0xd3403585750a1e 0x4444b400f87a2)) (q (w 0x208c09b8dfb0a2a 0x220443d81450ef2 0x3b44565823f107e 0x1ac2ba86670132) (w 0x7641e88527069a 0x404888df13ce 0x14342806d0a4e 0x18bc321864500fa))) (q (q (w 0x1794057850f001e 0x1c293800d07a6 0x3aa404180030016 0x28c03740018006) (w 0x3629388b91322 0x1a14006800505b9 0x2c00180011d52 0x1b740034001800e)) (q (w 0x1a1400086f70e5a 0x3b9c00140018016 0x48001002e 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h44 h59 h63 h64 h92 h100 h106 h112 h122 h123
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2652806 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3732,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u21 (R u1 Z847 1) 21),Z4131,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,(R (R Z1628 u28 28) u64 64),Z2662⟩,⟨⟨Z184,Z3886,Z184,Z184⟩,(R Z1039 u92 92),(R u101 Z1895 101),(R Z2856 u127 127)⟩,⟨⟨Z499,Z3968,Z499,Z499⟩,Z1213,(R u106 Z2148 106),(R Z3182 u64 64)⟩,⟨⟨Z671,Z4044,Z671,Z671⟩,Z1504,(R u63 Z2399 63),Z3495⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3786,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z922,Z4150,Z922,Z922⟩,(R Z1657 u92 92),Z2686⟩,⟨⟨Z333,Z3915,Z333,Z333⟩,(R u21 Z1078 21),(R u101 Z1935 101),Z2907⟩,⟨⟨Z532,Z3986,Z532,Z532⟩,(R u57 Z1242 57),(R (R Z2220 u108 108) u123 123),(R u63 (R Z3237 u59 59) 63)⟩,⟨⟨Z723,Z4062,Z723,Z723⟩,Z1527,(R Z2459 u64 64),Z3540⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3827,(R u1 Z92 1),(R u1 Z92 1)⟩,Z956,(R u106 Z1758 106),Z2764⟩,⟨⟨Z405,Z3933,Z405,Z405⟩,(R u21 Z1130 21),(R u101 Z1985 101),(R u121 Z2942 121)⟩,⟨⟨Z557,Z4006,Z557,Z557⟩,(R Z1314 u28 28),(R u101 Z2307 101),Z3328⟩,⟨⟨Z780,Z4083,Z780,Z780⟩,Z1547,(R Z2589 u122 122),Z3602⟩⟩,⟨⟨⟨Z139,Z3864,Z139,Z139⟩,Z989,Z1819,Z2803⟩,⟨⟨Z462,Z3951,Z462,Z462⟩,(R u85 Z1168 85),Z2026,(R (R (R Z3104 u92 92) u108 108) u122 122)⟩,⟨⟨(R (R Z615 u92 92) u108 108),Z4026,(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,(R (R Z1392 u92 92) u123 123),(R Z2351 u42 42),Z3432⟩,⟨⟨Z797,(R Z4104 u100 100),Z797,Z797⟩,(R u63 Z1573 63),(R Z2646 u123 123),Z3658⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3758,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u85 (R u65 Z873 65) 85),(R Z4136 u112 112),(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,(R (R Z1632 u28 28) u64 64),Z2666⟩,⟨⟨Z284,Z3898,Z284,Z284⟩,(R u21 Z1046 21),(R u101 (R Z1904 u69 69) 101),Z2862⟩,⟨⟨(R u106 Z503 106),Z3973,(R u106 Z503 106),(R u106 Z503 106)⟩,Z1217,(R (R (R u106 Z2167 106) u108 108) u122 122),Z3204⟩,⟨⟨Z694,Z4048,Z694,Z694⟩,Z1511,Z2421,Z3508⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3792,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z927,Z4155,Z927,Z927⟩,(R u37 (R u1 Z1672 1) 37),(R Z2696 u100 100)⟩,⟨⟨Z343,Z3920,Z343,Z343⟩,(R u21 Z1085 21),(R u101 Z1939 101),(R u57 Z2915 57)⟩,⟨⟨Z542,Z3991,Z542,Z542⟩,(R u121 Z1265 121),(R u44 Z2229 44),Z3308⟩,⟨⟨Z748,(R Z4067 u100 100),Z748,Z748⟩,Z1533,(R u121 Z2516 121),Z3564⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3832,(R u1 Z102 1),(R u1 Z102 1)⟩,Z967,Z1773,Z2768⟩,⟨⟨(R u1 Z417 1),Z3937,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u21 Z1140 21),(R u101 Z1995 101),(R u57 Z2947 57)⟩,⟨⟨Z564,Z4011,Z564,Z564⟩,(R Z1339 u122 122),(R u101 Z2316 101),Z3341⟩,⟨⟨Z784,Z4087,Z784,Z784⟩,Z1556,Z2601,Z3617⟩⟩,⟨⟨⟨Z151,Z3874,Z151,Z151⟩,(R Z1010 u28 28),(R u44 Z1827 44),Z2812⟩,⟨⟨Z473,Z3955,Z473,Z473⟩,Z1187,Z2031,(R u57 Z3112 57)⟩,⟨⟨Z619,Z4030,Z619,Z619⟩,(R u21 Z1452 21),(R u106 Z2373 106),Z3439⟩,⟨⟨Z808,(R Z4108 u100 100),Z808,Z808⟩,Z1585,Z2650,Z3666⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3764,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z896,Z4141,Z896,Z896⟩,Z1642,Z2673⟩,⟨⟨(R Z298 u69 69),Z3902,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1062 85),(R u37 Z1908 37),(R Z2880 u64 64)⟩,⟨⟨Z512,Z3977,Z512,Z512⟩,Z1221,(R u44 Z2175 44),(R Z3209 u122 122)⟩,⟨⟨Z705,(R Z4053 u100 100),Z705,Z705⟩,Z1515,(R (R Z2432 u112 112) u127 127),Z3514⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3816,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z932,Z4159,Z932,Z932⟩,(R u101 (R u65 Z1698 65) 101),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z377,Z3924,Z377,Z377⟩,(R u85 Z1106 85),(R u37 Z1960 37),(R u57 Z2924 57)⟩,⟨⟨Z546,Z3997,Z546,Z546⟩,(R u121 Z1277 121),(R u44 Z2240 44),Z3317⟩,⟨⟨Z771,Z4072,Z771,Z771⟩,Z1539,Z2562,Z3570⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3841,(R u65 Z116 65),(R u65 Z116 65)⟩,Z971,Z1787,Z2777⟩,⟨⟨(R u65 Z441 65),Z3942,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u21 Z1144 21),(R u101 Z1999 101),(R u57 Z2953 57)⟩,⟨⟨(R u44 Z574 44),Z4017,(R u44 Z574 44),(R u44 Z574 44)⟩,(R (R Z1364 u28 28) u59 59),Z2329,Z3384⟩,⟨⟨Z789,Z4092,Z789,Z789⟩,(R u63 Z1560 63),(R Z2618 u59 59),Z3632⟩⟩,⟨⟨⟨Z160,Z3878,Z160,Z160⟩,(R Z1015 u28 28),(R u44 Z1836 44),(R u63 Z2823 63)⟩,⟨⟨Z488,Z3959,Z488,Z488⟩,Z1195,(R (R Z2059 u100 100) u112 112),(R u121 Z3137 121)⟩,⟨⟨Z645,Z4035,Z645,Z645⟩,(R u85 Z1482 85),(R u63 Z2385 63),Z3454⟩,⟨⟨Z815,(R Z4112 u100 100),Z815,Z815⟩,(R Z1601 u127 127),Z2654,Z3716⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3778,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z901,Z4145,Z901,Z901⟩,(R Z1653 u92 92),Z2678⟩,⟨⟨(R Z323 u5 5),Z3908,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u85 Z1073 85),(R u37 Z1915 37),Z2898⟩,⟨⟨Z528,Z3982,Z528,Z528⟩,Z1226,(R Z2196 u59 59),(R (R u63 (R Z3232 u59 59) 63) u64 64)⟩,⟨⟨Z717,Z4058,Z717,Z717⟩,Z1519,Z2439,Z3521⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3821,(R u65 Z71 65),(R u65 Z71 65)⟩,Z944,Z1724,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z401,(R Z3928 u100 100),Z401,Z401⟩,(R u85 Z1111 85),(R u37 Z1971 37),(R (R u57 Z2929 57) u59 59)⟩,⟨⟨Z551,Z4001,Z551,Z551⟩,(R Z1310 u28 28),(R u44 (R Z2247 u42 42) 44),Z3323⟩,⟨⟨Z776,Z4076,Z776,Z776⟩,Z1543,Z2579,Z3577⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3860,(R u65 Z127 65),(R u65 Z127 65)⟩,Z983,Z1811,Z2792⟩,⟨⟨(R u65 Z450 65),Z3946,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u85 Z1157 85),Z2019,(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨⟨Z596,Z4021,Z596,Z596⟩,Z1378,Z2343,Z3412⟩,⟨⟨Z793,Z4097,Z793,Z793⟩,(R u63 Z1566 63),(R Z2641 u123 123),Z3644⟩⟩,⟨⟨⟨Z173,Z3882,Z173,Z173⟩,Z1027,(R u101 Z1890 101),Z2839⟩,⟨⟨(R u106 Z495 106),Z3964,(R u106 Z495 106),(R u106 Z495 106)⟩,Z1201,(R u121 (R u106 Z2096 106) 121),Z3178⟩,⟨⟨(R Z666 u69 69),Z4040,(R Z666 u69 69),(R Z666 u69 69)⟩,(R u85 Z1493 85),(R u63 Z2390 63),Z3467⟩,⟨⟨(R Z827 u112 112),Z4127,(R Z827 u112 112),(R Z827 u112 112)⟩,Z1606,Z2658,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3742,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u21 (R u1 Z849 1) 21),(R Z4133 u112 112),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,(R (R Z1629 u28 28) u64 64),Z2663⟩,⟨⟨(R Z190 u100 100),Z3895,(R Z190 u100 100),(R Z190 u100 100)⟩,(R Z1040 u92 92),(R u101 Z1896 101),(R Z2858 u127 127)⟩,⟨⟨(R u106 Z500 106),(R Z3969 u100 100),(R u106 Z500 106),(R u106 Z500 106)⟩,Z1214,(R u106 Z2150 106),Z3183⟩,⟨⟨Z677,Z4045,Z677,Z677⟩,Z1506,(R u63 Z2401 63),Z3500⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3787,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z923,Z4151,Z923,Z923⟩,(R Z1658 u92 92),Z2688⟩,⟨⟨Z334,Z3916,Z334,Z334⟩,(R u21 Z1080 21),(R u101 Z1936 101),Z2909⟩,⟨⟨Z534,Z3987,Z534,Z534⟩,(R u57 Z1245 57),(R (R Z2221 u108 108) u123 123),Z3301⟩,⟨⟨Z724,Z4063,Z724,Z724⟩,Z1529,Z2488,Z3545⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3828,(R u1 Z99 1),(R u1 Z99 1)⟩,Z957,(R Z1761 u100 100),Z2765⟩,⟨⟨Z406,Z3934,Z406,Z406⟩,(R u21 Z1131 21),(R u101 Z1986 101),(R u121 Z2943 121)⟩,⟨⟨Z558,Z4008,Z558,Z558⟩,(R (R Z1336 u92 92) u122 122),(R u101 Z2310 101),Z3331⟩,⟨⟨Z781,Z4084,Z781,Z781⟩,Z1550,(R Z2591 u122 122),Z3614⟩⟩,⟨⟨⟨Z141,Z3866,Z141,Z141⟩,Z990,(R u44 Z1820 44),Z2804⟩,⟨⟨Z465,(R Z3952 u112 112),Z465,Z465⟩,(R u85 Z1170 85),Z2028,Z3105⟩,⟨⟨(R (R Z616 u92 92) u108 108),Z4027,(R (R Z616 u92 92) u108 108),(R (R Z616 u92 92) u108 108)⟩,(R Z1393 u123 123),(R u106 Z2361 106),Z3434⟩,⟨⟨Z804,(R (R Z4105 u100 100) u112 112),Z804,Z804⟩,Z1580,Z2647,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3759,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u85 (R u65 Z875 65) 85),(R Z4137 u112 112),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,Z1636,Z2667⟩,⟨⟨Z287,Z3899,Z287,Z287⟩,(R u21 (R Z1059 u5 5) 21),Z1905,Z2863⟩,⟨⟨(R u106 Z504 106),Z3974,(R u106 Z504 106),(R u106 Z504 106)⟩,Z1218,(R (R u106 Z2168 106) u122 122),(R Z3205 u122 122)⟩,⟨⟨Z697,Z4050,Z697,Z697⟩,Z1512,Z2426,Z3509⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3793,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z928,Z4156,Z928,Z928⟩,(R u37 (R u1 Z1677 1) 37),(R Z2697 u100 100)⟩,⟨⟨(R Z352 u69 69),Z3921,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 Z1103 85),(R u101 Z1940 101),(R u57 Z2916 57)⟩,⟨⟨Z543,Z3992,Z543,Z543⟩,(R u121 Z1268 121),(R u44 Z2230 44),(R (R Z3311 u112 112) u127 127)⟩,⟨⟨Z749,Z4069,Z749,Z749⟩,Z1536,Z2537,Z3566⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3833,(R u1 Z103 1),(R u1 Z103 1)⟩,Z968,Z1775,Z2770⟩,⟨⟨(R u65 Z434 65),Z3938,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u21 Z1141 21),(R u101 Z1996 101),(R u57 Z2948 57)⟩,⟨⟨Z565,Z4012,Z565,Z565⟩,(R (R Z1340 u92 92) u122 122),(R u101 Z2317 101),Z3351⟩,⟨⟨Z785,Z4088,Z785,Z785⟩,(R u63 Z1557 63),(R Z2615 u59 59),Z3618⟩⟩,⟨⟨⟨Z155,Z3875,Z155,Z155⟩,(R Z1011 u28 28),(R u44 Z1829 44),Z2813⟩,⟨⟨Z476,Z3956,Z476,Z476⟩,Z1189,Z2047,(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨Z621,Z4031,Z621,Z621⟩,Z1470,(R u106 Z2374 106),Z3441⟩,⟨⟨Z809,(R Z4109 u100 100),Z809,Z809⟩,Z1587,Z2651,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3773,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z897,Z4142,Z897,Z897⟩,Z1646,Z2674⟩,⟨⟨Z300,Z3903,Z300,Z300⟩,(R u85 Z1066 85),(R u37 Z1910 37),(R Z2881 u64 64)⟩,⟨⟨Z515,Z3978,Z515,Z515⟩,Z1222,(R u44 Z2177 44),(R Z3210 u122 122)⟩,⟨⟨Z708,Z4055,Z708,Z708⟩,Z1516,(R (R Z2433 u112 112) u127 127),Z3515⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3817,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z936,Z4162,Z936,Z936⟩,(R u101 (R u65 Z1703 65) 101),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z378,Z3925,Z378,Z378⟩,(R u85 Z1107 85),(R u37 Z1961 37),(R u57 Z2925 57)⟩,⟨⟨Z547,Z3998,Z547,Z547⟩,Z1282,(R u44 Z2241 44),Z3318⟩,⟨⟨Z772,Z4073,Z772,Z772⟩,Z1540,Z2563,Z3572⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3854,(R u65 Z117 65),(R u65 Z117 65)⟩,Z979,Z1808,Z2778⟩,⟨⟨(R u65 Z443 65),Z3943,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u21 Z1145 21),(R u101 Z2000 101),(R u57 Z2955 57)⟩,⟨⟨(R Z586 u28 28),Z4018,(R Z586 u28 28),(R Z586 u28 28)⟩,(R (R Z1365 u28 28) u59 59),Z2332,Z3385⟩,⟨⟨Z790,Z4094,Z790,Z790⟩,Z1561,(R Z2619 u59 59),Z3635⟩⟩,⟨⟨⟨Z161,Z3879,Z161,Z161⟩,Z1018,Z1841,(R u63 Z2824 63)⟩,⟨⟨(R u106 Z489 106),Z3961,(R u106 Z489 106),(R u106 Z489 106)⟩,Z1197,Z2064,(R u121 Z3138 121)⟩,⟨⟨Z648,Z4036,Z648,Z648⟩,(R u85 Z1487 85),Z2386,Z3456⟩,⟨⟨Z817,(R Z4124 u112 112),Z817,Z817⟩,(R Z1602 u127 127),Z2655,Z3718⟩⟩⟩,⟨⟨⟨⟨Z35,Z3780,Z35,Z35⟩,⟨Z903,Z4146,Z903,Z903⟩,(R Z1654 u92 92),Z2680⟩,⟨⟨(R Z326 u5 5),(R Z3909 u112 112),(R Z326 u5 5),(R Z326 u5 5)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1932 101),Z2902⟩,⟨⟨Z529,Z3983,Z529,Z529⟩,Z1227,Z2211,(R (R u63 (R Z3233 u59 59) 63) u64 64)⟩,⟨⟨Z718,Z4059,Z718,Z718⟩,Z1520,(R u44 Z2442 44),Z3522⟩⟩,⟨⟨⟨Z88,Z3823,Z88,Z88⟩,Z945,(R Z1734 u42 42),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z402,Z3930,Z402,Z402⟩,(R u85 Z1112 85),(R u37 Z1972 37),(R u121 Z2939 121)⟩,⟨⟨Z554,Z4002,Z554,Z554⟩,(R Z1311 u28 28),Z2276,Z3325⟩,⟨⟨Z777,Z4077,Z777,Z777⟩,Z1544,Z2583,Z3578⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3861,(R u65 Z128 65),(R u65 Z128 65)⟩,Z984,(R Z1813 u100 100),Z2794⟩,⟨⟨Z455,Z3947,Z455,Z455⟩,(R u85 Z1159 85),Z2022,(R (R (R Z3100 u92 92) u122 122) u123 123)⟩,⟨⟨(R Z612 u92 92),(R Z4022 u100 100),(R Z612 u92 92),(R Z612 u92 92)⟩,(R (R Z1389 u92 92) u123 123),Z2344,Z3424⟩,⟨⟨Z794,Z4098,Z794,Z794⟩,(R u63 Z1569 63),(R Z2642 u123 123),Z3645⟩⟩,⟨⟨⟨Z175,Z3883,Z175,Z175⟩,Z1031,(R u101 Z1891 101),Z2842⟩,⟨⟨Z496,Z3965,Z496,Z496⟩,Z1202,(R u121 (R u106 Z2100 106) 121),(R Z3179 u64 64)⟩,⟨⟨(R Z668 u69 69),(R Z4041 u112 112),(R Z668 u69 69),(R Z668 u69 69)⟩,Z1500,(R u63 Z2392 63),Z3488⟩,⟨⟨Z830,Z4128,Z830,Z830⟩,Z1608,Z2659,Z3727⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3752,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z4134 u112 112),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,(R Z1630 u64 64),Z2664⟩,⟨⟨Z247,Z3896,Z247,Z247⟩,(R Z1041 u92 92),(R u101 Z1898 101),Z2859⟩,⟨⟨(R u106 Z501 106),Z3971,(R u106 Z501 106),(R u106 Z501 106)⟩,Z1215,(R (R (R u106 Z2164 106) u108 108) u122 122),(R Z3184 u64 64)⟩,⟨⟨Z678,Z4046,Z678,Z678⟩,Z1507,(R u63 Z2402 63),Z3501⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3789,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z924,Z4152,Z924,Z924⟩,Z1659,Z2691⟩,⟨⟨Z335,Z3918,Z335,Z335⟩,(R u21 Z1081 21),(R u101 Z1937 101),Z2910⟩,⟨⟨Z539,Z3988,Z539,Z539⟩,(R u57 Z1248 57),(R Z2222 u123 123),Z3303⟩,⟨⟨Z743,Z4065,Z743,Z743⟩,Z1530,(R u57 Z2490 57),Z3546⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3829,(R u1 Z100 1),(R u1 Z100 1)⟩,Z959,Z1765,Z2766⟩,⟨⟨(R u1 Z408 1),Z3935,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u21 Z1132 21),(R u101 Z1987 101),(R u121 Z2944 121)⟩,⟨⟨Z559,Z4009,Z559,Z559⟩,(R (R Z1337 u92 92) u122 122),(R u101 Z2311 101),Z3337⟩,⟨⟨Z782,(R Z4085 u112 112),Z782,Z782⟩,Z1553,(R Z2592 u122 122),Z3615⟩⟩,⟨⟨⟨Z147,Z3868,Z147,Z147⟩,Z992,Z1822,Z2806⟩,⟨⟨Z470,Z3953,Z470,Z470⟩,Z1180,Z2029,(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨(R (R Z617 u92 92) u108 108),Z4028,(R (R Z617 u92 92) u108 108),(R (R Z617 u92 92) u108 108)⟩,Z1447,(R u106 Z2362 106),Z3436⟩,⟨⟨Z805,(R Z4106 u100 100),Z805,Z805⟩,Z1582,Z2648,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3762,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z883,(R Z4138 u112 112),Z883,Z883⟩,Z1640,Z2668⟩,⟨⟨Z288,Z3900,Z288,Z288⟩,(R u85 Z1060 85),(R u37 Z1906 37),Z2866⟩,⟨⟨(R u106 Z505 106),Z3975,(R u106 Z505 106),(R u106 Z505 106)⟩,Z1219,(R (R (R u106 Z2169 106) u108 108) u122 122),(R Z3206 u122 122)⟩,⟨⟨Z698,Z4051,Z698,Z698⟩,Z1513,(R (R Z2429 u112 112) u127 127),Z3510⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3797,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z929,Z4157,Z929,Z929⟩,(R u37 (R u1 Z1678 1) 37),Z2700⟩,⟨⟨Z353,Z3922,Z353,Z353⟩,(R u85 Z1104 85),(R u101 Z1941 101),(R u57 Z2918 57)⟩,⟨⟨Z544,(R Z3993 u100 100),Z544,Z544⟩,(R u121 Z1271 121),(R u44 Z2231 44),(R (R Z3314 u112 112) u127 127)⟩,⟨⟨Z756,(R Z4070 u112 112),Z756,Z756⟩,Z1537,Z2541,Z3568⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3835,(R u1 Z104 1),(R u1 Z104 1)⟩,Z969,Z1782,Z2771⟩,⟨⟨(R u65 Z437 65),Z3940,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u21 Z1142 21),(R u101 Z1997 101),(R u57 Z2950 57)⟩,⟨⟨(R u44 Z569 44),Z4013,(R u44 Z569 44),(R u44 Z569 44)⟩,Z1341,(R u101 Z2320 101),Z3357⟩,⟨⟨Z786,Z4089,Z786,Z786⟩,Z1558,(R Z2616 u59 59),Z3619⟩⟩,⟨⟨⟨Z158,Z3876,Z158,Z158⟩,(R Z1013 u28 28),(R u44 Z1833 44),(R u63 Z2814 63)⟩,⟨⟨(R Z481 u42 42),Z3957,(R Z481 u42 42),(R Z481 u42 42)⟩,Z1191,Z2053,(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨Z622,Z4032,Z622,Z622⟩,(R u85 Z1475 85),(R Z2379 u112 112),Z3445⟩,⟨⟨Z811,(R Z4110 u100 100),Z811,Z811⟩,Z1591,Z2652,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3775,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z898,Z4143,Z898,Z898⟩,Z1647,Z2675⟩,⟨⟨Z305,Z3905,Z305,Z305⟩,(R u85 Z1068 85),(R u37 Z1911 37),(R Z2884 u64 64)⟩,⟨⟨Z518,Z3979,Z518,Z518⟩,Z1223,(R u44 Z2179 44),(R u63 Z3225 63)⟩,⟨⟨Z713,(R Z4056 u112 112),Z713,Z713⟩,Z1517,(R u44 Z2436 44),Z3517⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3818,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z941,Z4163,Z941,Z941⟩,(R u101 (R u65 Z1704 65) 101),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z379,Z3926,Z379,Z379⟩,(R u85 Z1108 85),(R u37 Z1969 37),(R u57 Z2926 57)⟩,⟨⟨Z548,(R Z3999 u112 112),Z548,Z548⟩,Z1288,(R u44 Z2242 44),Z3321⟩,⟨⟨Z773,Z4074,Z773,Z773⟩,Z1541,Z2565,Z3574⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3858,(R u65 Z118 65),(R u65 Z118 65)⟩,Z980,Z1809,Z2790⟩,⟨⟨(R u65 Z446 65),Z3944,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1154,Z2009,Z3052⟩,⟨⟨Z592,Z4019,Z592,Z592⟩,(R (R Z1366 u28 28) u59 59),Z2333,Z3395⟩,⟨⟨Z791,Z4095,Z791,Z791⟩,(R u63 Z1562 63),(R Z2620 u59 59),Z3639⟩⟩,⟨⟨⟨Z163,Z3880,Z163,Z163⟩,Z1019,(R u37 (R Z1888 u5 5) 37),Z2829⟩,⟨⟨Z491,Z3962,Z491,Z491⟩,Z1199,(R u57 Z2083 57),(R Z3155 u127 127)⟩,⟨⟨Z651,Z4037,Z651,Z651⟩,(R u85 Z1488 85),(R u63 Z2388 63),Z3460⟩,⟨⟨Z820,Z4125,Z820,Z820⟩,(R Z1603 u127 127),Z2656,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3783,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z906,Z4148,Z906,Z906⟩,(R Z1655 u92 92),Z2682⟩,⟨⟨Z331,Z3913,Z331,Z331⟩,Z1076,(R u101 Z1933 101),Z2903⟩,⟨⟨Z530,Z3984,Z530,Z530⟩,Z1235,(R (R Z2217 u108 108) u123 123),(R (R u63 (R Z3234 u59 59) 63) u64 64)⟩,⟨⟨Z719,Z4060,Z719,Z719⟩,Z1524,(R u44 Z2448 44),Z3524⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3824,(R u1 Z90 1),(R u1 Z90 1)⟩,Z946,(R u106 Z1755 106),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z403,(R Z3931 u112 112),Z403,Z403⟩,Z1128,(R u37 Z1974 37),(R u121 Z2940 121)⟩,⟨⟨Z555,Z4003,Z555,Z555⟩,(R Z1312 u28 28),(R u37 Z2278 37),Z3326⟩,⟨⟨Z778,(R Z4079 u100 100),Z778,Z778⟩,Z1545,Z2586,Z3579⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3862,(R u65 Z129 65),(R u65 Z129 65)⟩,Z985,(R Z1814 u100 100),Z2797⟩,⟨⟨Z459,Z3948,Z459,Z459⟩,(R u85 Z1166 85),Z2023,(R (R (R (R Z3101 u92 92) u108 108) u122 122) u123 123)⟩,⟨⟨(R Z613 u108 108),Z4024,(R Z613 u108 108),(R Z613 u108 108)⟩,(R (R Z1390 u92 92) u123 123),Z2345,Z3427⟩,⟨⟨Z795,Z4099,Z795,Z795⟩,(R u63 Z1571 63),(R Z2644 u123 123),Z3649⟩⟩,⟨⟨⟨Z178,Z3884,Z178,Z178⟩,(R Z1036 u92 92),(R u101 Z1892 101),Z2851⟩,⟨⟨Z497,Z3966,Z497,Z497⟩,Z1205,(R u121 Z2102 121),(R Z3180 u64 64)⟩,⟨⟨(R Z669 u69 69),Z4042,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1501,(R u63 Z2394 63),Z3489⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4129,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1614,Z2660,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3756,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z4135 u112 112),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,(R (R Z1631 u28 28) u64 64),Z2665⟩,⟨⟨(R Z272 u5 5),Z3897,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u21 Z1044 21),(R u101 Z1901 101),Z2860⟩,⟨⟨Z502,(R Z3972 u112 112),Z502,Z502⟩,Z1216,(R (R (R u106 Z2166 106) u108 108) u122 122),Z3200⟩,⟨⟨Z684,Z4047,Z684,Z684⟩,Z1510,Z2404,Z3505⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3791,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z925,Z4154,Z925,Z925⟩,(R u37 (R u1 Z1666 1) 37),(R Z2694 u100 100)⟩,⟨⟨Z336,Z3919,Z336,Z336⟩,(R u21 Z1083 21),(R u101 Z1938 101),Z2911⟩,⟨⟨Z541,Z3990,Z541,Z541⟩,(R u57 Z1251 57),(R u44 Z2228 44),Z3305⟩,⟨⟨Z747,Z4066,Z747,Z747⟩,Z1532,Z2511,Z3563⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3830,(R u1 Z101 1),(R u1 Z101 1)⟩,Z962,Z1771,Z2767⟩,⟨⟨(R u1 Z411 1),Z3936,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u21 Z1133 21),(R u101 Z1988 101),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z562,Z4010,Z562,Z562⟩,(R (R Z1338 u92 92) u122 122),(R u101 Z2313 101),Z3339⟩,⟨⟨Z783,(R Z4086 u112 112),Z783,Z783⟩,Z1554,Z2594,Z3616⟩⟩,⟨⟨⟨Z149,Z3873,Z149,Z149⟩,Z993,(R u44 Z1823 44),(R u63 Z2811 63)⟩,⟨⟨Z471,Z3954,Z471,Z471⟩,Z1182,Z2030,(R u57 Z3111 57)⟩,⟨⟨Z618,Z4029,Z618,Z618⟩,(R u21 Z1449 21),(R u106 Z2372 106),Z3437⟩,⟨⟨Z806,(R Z4107 u100 100),Z806,Z806⟩,Z1584,Z2649,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3763,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z894,(R Z4139 u112 112),Z894,Z894⟩,Z1641,Z2672⟩,⟨⟨(R Z296 u69 69),Z3901,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1061 85),(R u37 Z1907 37),Z2869⟩,⟨⟨Z506,Z3976,Z506,Z506⟩,Z1220,Z2170,(R Z3207 u122 122)⟩,⟨⟨Z701,Z4052,Z701,Z701⟩,Z1514,(R (R Z2431 u112 112) u127 127),Z3512⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3810,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z930,Z4158,Z930,Z930⟩,(R u101 (R u65 Z1692 65) 101),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z359,Z3923,Z359,Z359⟩,(R u85 Z1105 85),Z1958,(R u57 Z2923 57)⟩,⟨⟨Z545,(R Z3994 u100 100),Z545,Z545⟩,(R u121 Z1274 121),(R u44 Z2232 44),(R (R Z3315 u112 112) u127 127)⟩,⟨⟨Z760,Z4071,Z760,Z760⟩,Z1538,Z2554,Z3569⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3839,(R u65 Z115 65),(R u65 Z115 65)⟩,Z970,Z1785,Z2776⟩,⟨⟨(R u65 Z440 65),Z3941,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u21 Z1143 21),(R u101 Z1998 101),(R u57 Z2951 57)⟩,⟨⟨(R u44 Z572 44),Z4014,(R u44 Z572 44),(R u44 Z572 44)⟩,(R (R Z1363 u28 28) u59 59),Z2325,Z3372⟩,⟨⟨Z787,Z4090,Z787,Z787⟩,Z1559,Z2617,Z3620⟩⟩,⟨⟨⟨Z159,Z3877,Z159,Z159⟩,(R Z1014 u28 28),(R u44 Z1835 44),(R u63 Z2815 63)⟩,⟨⟨Z486,Z3958,Z486,Z486⟩,Z1193,(R (R Z2058 u100 100) u112 112),(R u57 Z3124 57)⟩,⟨⟨(R Z643 u5 5),Z4034,(R Z643 u5 5),(R Z643 u5 5)⟩,(R u85 Z1481 85),Z2382,Z3446⟩,⟨⟨Z814,(R Z4111 u100 100),Z814,Z814⟩,Z1596,Z2653,Z3686⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3776,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z899,Z4144,Z899,Z899⟩,Z1648,Z2677⟩,⟨⟨Z308,(R Z3906 u100 100),Z308,Z308⟩,(R u85 Z1069 85),(R u37 Z1913 37),(R Z2885 u64 64)⟩,⟨⟨Z524,Z3981,Z524,Z524⟩,Z1224,Z2188,(R u63 Z3226 63)⟩,⟨⟨Z715,Z4057,Z715,Z715⟩,Z1518,Z2437,Z3519⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3820,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z943,Z4165,Z943,Z943⟩,Z1712,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z400,Z3927,Z400,Z400⟩,(R u85 Z1109 85),(R u37 Z1970 37),(R u57 Z2927 57)⟩,⟨⟨Z550,(R Z4000 u112 112),Z550,Z550⟩,(R Z1309 u28 28),(R u44 Z2243 44),Z3322⟩,⟨⟨Z775,Z4075,Z775,Z775⟩,Z1542,Z2567,Z3575⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3859,(R u65 Z126 65),(R u65 Z126 65)⟩,Z982,Z1810,Z2791⟩,⟨⟨(R u65 Z449 65),Z3945,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u85 Z1156 85),Z2011,(R (R (R Z3074 u28 28) u59 59) u64 64)⟩,⟨⟨Z593,Z4020,Z593,Z593⟩,(R Z1367 u59 59),Z2339,Z3397⟩,⟨⟨Z792,Z4096,Z792,Z792⟩,(R u63 Z1563 63),Z2630,Z3641⟩⟩,⟨⟨⟨Z172,Z3881,Z172,Z172⟩,Z1025,(R u101 Z1889 101),Z2838⟩,⟨⟨(R u106 Z492 106),Z3963,(R u106 Z492 106),(R u106 Z492 106)⟩,Z1200,(R u121 (R u106 Z2093 106) 121),Z3158⟩,⟨⟨(R Z665 u69 69),(R Z4038 u100 100),(R Z665 u69 69),(R Z665 u69 69)⟩,(R u85 Z1490 85),Z2389,Z3465⟩,⟨⟨(R Z826 u112 112),Z4126,(R Z826 u112 112),(R Z826 u112 112)⟩,(R Z1604 u127 127),Z2657,Z3725⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3784,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z920,Z4149,Z920,Z920⟩,Z1656,Z2684⟩,⟨⟨Z332,Z3914,Z332,Z332⟩,(R u21 Z1077 21),(R u101 Z1934 101),Z2906⟩,⟨⟨Z531,Z3985,Z531,Z531⟩,(R u57 Z1239 57),(R (R Z2219 u108 108) u123 123),(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨⟨Z720,Z4061,Z720,Z720⟩,Z1525,(R u44 Z2453 44),Z3525⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3826,(R u1 Z91 1),(R u1 Z91 1)⟩,Z954,(R u106 Z1756 106),Z2753⟩,⟨⟨Z404,Z3932,Z404,Z404⟩,Z1129,Z1983,(R u121 Z2941 121)⟩,⟨⟨Z556,Z4004,Z556,Z556⟩,Z1313,(R u101 Z2304 101),Z3327⟩,⟨⟨Z779,(R Z4080 u100 100),Z779,Z779⟩,Z1546,(R Z2588 u122 122),Z3591⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3863,(R u65 Z130 65),(R u65 Z130 65)⟩,Z988,(R Z1815 u100 100),Z2802⟩,⟨⟨Z460,(R Z3949 u100 100),Z460,Z460⟩,(R u85 Z1167 85),Z2025,(R (R (R (R Z3102 u92 92) u108 108) u122 122) u123 123)⟩,⟨⟨(R (R Z614 u92 92) u108 108),(R Z4025 u112 112),(R (R Z614 u92 92) u108 108),(R (R Z614 u92 92) u108 108)⟩,(R (R Z1391 u92 92) u123 123),Z2349,Z3428⟩,⟨⟨Z796,Z4100,Z796,Z796⟩,(R u63 Z1572 63),(R Z2645 u123 123),Z3654⟩⟩,⟨⟨⟨Z181,Z3885,Z181,Z181⟩,(R Z1037 u92 92),(R u101 Z1894 101),(R Z2853 u127 127)⟩,⟨⟨(R u106 Z498 106),Z3967,(R u106 Z498 106),(R u106 Z498 106)⟩,Z1206,(R u121 Z2106 121),(R Z3181 u64 64)⟩,⟨⟨(R Z670 u69 69),Z4043,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1503,(R u63 Z2398 63),Z3491⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4130,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,(R Z1627 u28 28),Z2661,Z3730⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
