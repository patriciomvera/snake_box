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
private def s2652806 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 106114751783057) (lf 127558718357668) (lf 3416479)) (node (lf 10403111059) (lf 139100906021045) (lf 110620845065368920025317422) (lf 16644333688)) (node (lf 121508719763613) (lf 56630687883271) (lf 141304224751809) (lf 15435915366)) (node (lf 100616656707719) (lf 52232641372183) (lf 3506497) (lf 100616656707719))) (node (node (lf 10000343173) (lf 3691405331) (lf 57731273269289) (lf 131951059927056)) (node (lf 12147957909) (lf 4362592287) (lf 1007733) (lf 12214689846)) (node (lf 53330676293663) (lf 1925327) (lf 3547567) (lf 53330676293663)) (node (lf 1044931881915957384) (lf 6376104027) (lf 3277145) (lf 1044931881915957384))) (node (node (lf 13355786375) (lf 1396146124410372118) (lf 136905372803301) (lf 10469572636)) (node (lf 100615985504407) (lf 35738356162593) (lf 2039991) (lf 786499)) (node (lf 303139) (lf 7449747535) (lf 3309863) (lf 303139)) (node (lf 15906218149) (lf 16980353181) (lf 3408231) (lf 15906218149))) (node (node (lf 92919001325701) (lf 35738221977645) (lf 68727060930637) (lf 125354929586206)) (node (lf 1269787) (lf 1153027620096835744) (lf 14020088513050675216444) (lf 126458199326806)) (node (lf 125906229502117) (lf 62128917192781) (lf 3391797) (lf 125906229502117)) (node (lf 1450033) (lf 122610177917086) (lf 3539313) (lf 1450033)))) (node (node (node (lf 1597573) (lf 132503030833321) (lf 13208337187768711561254) (lf 3359103)) (node (lf 29139004497941) (lf 106115557073053) (lf 62129856946257) (lf 11275075624)) (node (lf 52231030431767) (lf 4899528773) (lf 141304157634752) (lf 16107044971)) (node (lf 26940786663461) (lf 6510272585) (lf 3227973) (lf 26940786663461))) (node (node (lf 11074183301) (lf 11363716799950764785684) (lf 66527500738601) (lf 105563317338136)) (node (lf 30238650343447) (lf 4228309023) (lf 1007699) (lf 12885491776)) (node (lf 53330676293661) (lf 1679437) (lf 3178773) (lf 53330676293661)) (node (lf 1433773) (lf 1810525) (lf 3318163) (lf 1433773))) (node (node (lf 13355901063) (lf 1531963) (lf 1080992019110461608) (lf 126454307012636)) (node (lf 118209782161559) (lf 11806208975238779502624) (lf 2039929) (lf 16644595832)) (node (lf 1351717) (lf 14027448519) (lf 3457321) (lf 1351717)) (node (lf 4228259887) (lf 6510338135) (lf 3178857) (lf 4228259887))) (node (node (lf 17043571204103) (lf 68723839311917) (lf 110016382146554406048989228) (lf 138549069316126)) (node (lf 10404369013426366930962) (lf 1614019) (lf 140754468831452) (lf 136353804124246)) (node (lf 8412526040113556504708) (lf 62127843385361) (lf 3359031) (lf 8412526040113556504708)) (node (lf 35737416605737) (lf 6510223393) (lf 3252619) (lf 35737416605737)))) (node (node (node (lf 1597587) (lf 106114751733905) (lf 66527500755045) (lf 3473791)) (node (lf 99516071190675) (lf 139100905971885) (lf 13577312605488242360368) (lf 117659824472116)) (node (lf 7010483411371519295630) (lf 5436416009) (lf 3227907) (lf 136355548954736)) (node (lf 10920940892388331929608) (lf 5839069209) (lf 3195211) (lf 10920940892388331929608))) (node (node (lf 4764803079) (lf 12617949348) (lf 62129453998121) (lf 125354526933016)) (node (lf 47830836371463) (lf 106115691372719) (lf 8389599349) (lf 126456722931776)) (node (lf 106113677910173) (lf 6241755205) (lf 3244315) (lf 106113677910173)) (node (lf 3288703013) (lf 53332555702301) (lf 3514795) (lf 3288703013))) (node (node (lf 40134925950983) (lf 12685107355) (lf 876643) (lf 138548935098396)) (node (lf 1253401) (lf 106115557105825) (lf 1024123) (lf 15435874376)) (node (lf 55528894341157) (lf 16040714439) (lf 3244331) (lf 55528894341157)) (node (lf 7449468967) (lf 6376087583) (lf 3162479) (lf 7449468967))) (node (node (lf 113811198713999) (lf 68723570810909) (lf 9298240007368015970476) (lf 1335368)) (node (lf 981871590655615122) (lf 55530236715013) (lf 1153060608667254972) (lf 876640)) (node (lf 56628540153895) (lf 1802436) (lf 3506487) (lf 56628540153895)) (node (lf 62126769446953) (lf 107598678076773038304280644) (lf 3449251) (lf 62126769446953)))) (node (node (node (lf 4630585349) (lf 3691421747) (lf 62129454243913) (lf 86871082516496)) (node (lf 99516339658901) (lf 4362592315) (lf 9445818464107210014896) (lf 12214403126)) (node (lf 35736342749213) (lf 1794253) (lf 3318163) (lf 35736342749213)) (node (lf 128104447385737) (lf 8120967193) (lf 3359063) (lf 128104447385737))) (node (node (lf 2617434119) (lf 103366241058964) (lf 108807751488355205353373736) (lf 98966515908636)) (node (lf 87421443301523) (lf 105015642808479) (lf 8389566517) (lf 589891)) (node (lf 88521223381137) (lf 14832738501) (lf 3178789) (lf 88521223381137)) (node (lf 7315365933) (lf 16980353243) (lf 3424613) (lf 7315365933))) (node (node (lf 79791760533807327459983364) (lf 35738222026781) (lf 1941613) (lf 13087522846)) (node (lf 87971199107220) (lf 1153027620231151792) (lf 8255135803) (lf 16643981384)) (node (lf 125905692598437) (lf 8781650092566125265038) (lf 3457327) (lf 125905692598437)) (node (lf 91277957943850287122137102) (lf 105784551419033653416149022) (lf 3375473) (lf 91277957943850287122137102))) (node (node (lf 1543675923) (lf 106115557187765) (lf 7584211023) (lf 1335392)) (node (lf 51129237069845) (lf 1026932878448541828) (lf 210014908956734) (lf 16912449632)) (node (lf 88858040197222780681601030) (lf 1761367) (lf 3375425) (lf 88858040197222780681601030)) (node (lf 91882494649641645491191824) (lf 128108474179749) (lf 3187075) (lf 91882494649641645491191824))))) (node (node (node (node (lf 1106053) (lf 132504104607919) (lf 61029942616103) (lf 3441021)) (node (lf 84672462880915) (lf 106115557138605) (lf 132507191861423) (lf 100066832859176)) (node (lf 121508719730829) (lf 118211393151111) (lf 141304224686273) (lf 131956831289446)) (node (lf 8486285992611741450374) (lf 12617996332616565440534) (lf 3522881) (lf 8486285992611741450374))) (node (node (lf 11074084997) (lf 1482805) (lf 66528037642341) (lf 136349106503696)) (node (lf 12147990677) (lf 4228341815) (lf 958563) (lf 131953610063926)) (node (lf 35736342732825) (lf 1794243) (lf 3383707) (lf 35736342732825)) (node (lf 1044931881915941000) (lf 14967087323) (lf 3342681) (lf 1044931881915941000))) (node (node (lf 11208351879) (lf 1396149973036613654) (lf 132506789388457) (lf 117658213859356)) (node (lf 118208171548823) (lf 11806208975238779502624) (lf 1892567) (lf 1597536)) (node (lf 319523) (lf 7449731143) (lf 3375401) (lf 319523)) (node (lf 15906349229) (lf 1135028616763637916) (lf 3424615) (lf 15906349229))) (node (node (lf 92919001391241) (lf 35738221977629) (lf 68727060930605) (lf 126454441230366)) (node (lf 17044376608787) (lf 565315) (lf 141304224653533) (lf 14362173526)) (node (lf 125906229436549) (lf 53331750395921) (lf 3424565) (lf 125906229436549)) (node (lf 35737416622121) (lf 122609909481630) (lf 3359091) (lf 35737416622121)))) (node (node (node (lf 1335431) (lf 106114751766673) (lf 13208364209916567142438) (lf 3383707)) (node (lf 29139004465157) (lf 139101174472877) (lf 62129856946225) (lf 126455112319016)) (node (lf 86441664369572614550798358) (lf 40136939708425) (lf 141304157569216) (lf 16643981419)) (node (lf 57727112241189) (lf 8120967255) (lf 3293509) (lf 57727112241189))) (node (node (lf 13221666949) (lf 11363716796102272647188) (lf 57731139051561) (lf 10201137176)) (node (lf 30238650327059) (lf 4228243487) (lf 1007667) (lf 117660629778496)) (node (lf 53330676293657) (lf 5436448837) (lf 3277079) (lf 53330676293657)) (node (lf 1532077) (lf 68725987057755) (lf 3375457) (lf 1532077))) (node (node (lf 13356032135) (lf 4228358203) (lf 1117020816129425576) (lf 10469859356)) (node (lf 118208171532435) (lf 1441187619047604256) (lf 206716307144808) (lf 14362001480)) (node (lf 29140078370853) (lf 14966989007) (lf 3522857) (lf 29140078370853)) (node (lf 3288719375) (lf 6510338127) (lf 3260777) (lf 3288719375))) (node (node (lf 25840603766799) (lf 68723839311901) (lf 139104396091621) (lf 12080930868)) (node (lf 87421711769747) (lf 1630403) (lf 140754468831420) (lf 138552827412566)) (node (lf 1368103) (lf 62128917192721) (lf 3408183) (lf 1368103)) (node (lf 62125695672361) (lf 12986944728738600452128) (lf 3375481) (lf 62125695672361)))) (node (node (node (lf 873787397950718084) (lf 132504104607913) (lf 57731273498697) (lf 3506559)) (node (lf 10268876947) (lf 9298023808194401632412) (lf 13577312604388730732592) (lf 12080382004)) (node (lf 8191210140627843072142) (lf 12175328519692063703106) (lf 3252619) (lf 138554572243056)) (node (lf 10920940892388331913224) (lf 8120885273) (lf 3244363) (lf 10920940892388331913224))) (node (node (lf 1543626759) (lf 12617949332) (lf 66527500509225) (lf 136349643374616)) (node (lf 47832447049751) (lf 106115691372703) (lf 8121131109) (lf 131954281152576)) (node (lf 88521357598865) (lf 7315497029) (lf 3359007) (lf 88521357598865)) (node (lf 4094042157) (lf 68725987057693) (lf 3539297) (lf 4094042157))) (node (node (lf 22541129293829) (lf 104466222637210) (lf 1007723) (lf 10940039198)) (node (lf 84122774184073) (lf 141300197728433) (lf 8389615707) (lf 876616)) (node (lf 55528894275589) (lf 13893165199) (lf 3260715) (lf 55528894275589)) (node (lf 4228243471) (lf 6376054863) (lf 3211631) (lf 4228243471))) (node (node (lf 1187857) (lf 68723570745373) (lf 1957999) (lf 14362001443)) (node (lf 981886983952629915) (lf 11953832472922519257092) (lf 8255299647) (lf 1925216)) (node (lf 56627600613383) (lf 1802388) (lf 3522871) (lf 56627600613383)) (node (lf 62125695639569) (lf 107598678076773038304280612) (lf 3473785) (lf 62125695639569)))) (node (node (node (lf 2483200005) (lf 3959857203) (lf 62129454243881) (lf 9664266256)) (node (lf 10537345173) (lf 35738356211743) (lf 8892402629997261095088) (lf 117659958689846)) (node (lf 53328528793629) (lf 1925325) (lf 3326211) (lf 53328528793629)) (node (lf 792726454291169416) (lf 8120770585) (lf 3178841) (lf 792726454291169416))) (node (node (lf 4764917767) (lf 1499191) (lf 128108608659625) (lf 100066027552796)) (node (lf 100615582834835) (lf 860289795624386718) (lf 7852564533) (lf 1597512)) (node (lf 106113677893785) (lf 15906480325) (lf 3195173) (lf 106113677893785)) (node (lf 11879686309) (lf 14832853149) (lf 3457381) (lf 11879686309))) (node (node (lf 84122371432583) (lf 68723839311931) (lf 68727060930661) (lf 10603790366)) (node (lf 84122707067016) (lf 1153027620231151776) (lf 2072701) (lf 16912449608)) (node (lf 99517145063557) (lf 1712209) (lf 3178801) (lf 99517145063557)) (node (lf 11879702695) (lf 122610245099679) (lf 3408241) (lf 11879702695))) (node (node (lf 1812111379) (lf 106115557187741) (lf 7584210991) (lf 15436374118)) (node (lf 51129505521685) (lf 1630279) (lf 210014103650366) (lf 126459138850916)) (node (lf 88859811084653856798556166) (lf 6376054855) (lf 3408193) (lf 88859811084653856798556166)) (node (lf 106114751783081) (lf 130307497435301) (lf 3219847) (lf 106114751783081))))) (node (node (node (node (lf 1204357) (lf 132503030849681) (lf 13208364209916567371846) (lf 3473789)) (node (lf 1220629) (lf 106115557138589) (lf 1076488969238724782) (lf 11274879016)) (node (lf 6936696433977169445004) (lf 1035941177349128326) (lf 141303956250817) (lf 136354877866086)) (node (lf 8486322024707295297670) (lf 14967038151) (lf 3547567) (lf 8486322024707295297670))) (node (node (lf 13221568645) (lf 11363464594523139899412) (lf 62129454227497) (lf 85772107743256)) (node (lf 12147925125) (lf 4228341791) (lf 958515) (lf 136351656640566)) (node (lf 35736342732817) (lf 1925339) (lf 3178761) (lf 35736342732817)) (node (lf 385069) (lf 14832853147) (lf 3178845) (lf 385069))) (node (node (lf 13355835527) (lf 11437260579116744491030) (lf 136904835899561) (lf 10469769244)) (node (lf 100615582834823) (lf 1441187619047702576) (lf 1892535) (lf 15436636262)) (node (lf 1351843) (lf 7449862223) (lf 3408169) (lf 1351843)) (node (lf 1433647) (lf 1826911) (lf 3457383) (lf 1433647))) (node (node (lf 756683911430455428) (lf 68723839311925) (lf 68726792429645) (lf 131951999451166)) (node (lf 32437673631771) (lf 680003) (lf 141304224522429) (lf 15772336214)) (node (lf 6641602578041397330052) (lf 62128917192777) (lf 3473717) (lf 6641602578041397330052)) (node (lf 62125695688745) (lf 53332690051105) (lf 3391859) (lf 62125695688745)))) (node (node (node (lf 1597575) (lf 132504104607917) (lf 1908841) (lf 3408255)) (node (lf 10182728842672787832836) (lf 139101174472861) (lf 13577312605488510992464) (lf 136350717116456)) (node (lf 86441664369572614550798350) (lf 5436416071) (lf 3162371) (lf 16644923512)) (node (lf 10920940892388331929636) (lf 6510272537) (lf 3342661) (lf 10920940892388331929636))) (node (node (lf 13221798021) (lf 93091568025196665124454420) (lf 66528037642313) (lf 117657945423896)) (node (lf 47832446984211) (lf 106115691405495) (lf 811059) (lf 12885688384)) (node (lf 53330676293649) (lf 6241787981) (lf 3293463) (lf 53330676293649)) (node (lf 1532079) (lf 68725718605853) (lf 3408225) (lf 1532079))) (node (node (lf 7305658333200028598407) (lf 4094124083) (lf 893035) (lf 131951865233436)) (node (lf 118208171532423) (lf 1441187618913386528) (lf 17249018089) (lf 786504)) (node (lf 29139809902597) (lf 16040730831) (lf 3162411) (lf 29139809902597)) (node (lf 7449485359) (lf 6510338079) (lf 3178861) (lf 7449485359))) (node (node (lf 9961593105863934074886) (lf 33538661785629) (lf 139104396091565) (lf 1597603)) (node (lf 102815008776339) (lf 1613893) (lf 140754468700348) (lf 15301640288)) (node (lf 30239724216359) (lf 132505178595473) (lf 3424567) (lf 30239724216359)) (node (lf 62126769446957) (lf 6913040483) (lf 3408249) (lf 62126769446957)))) (node (node (node (lf 1089541) (lf 132503030800529) (lf 57731273498665) (lf 3539327)) (node (lf 12147925139) (lf 1564735) (lf 141303419347121) (lf 136351522422836)) (node (lf 1318945) (lf 1695949) (lf 3260675) (lf 138555109113976)) (node (lf 92919941079177) (lf 8120967241) (lf 3293515) (lf 92919941079177))) (node (node (lf 2617368583) (lf 12148048020) (lf 108807751488355205487820872) (lf 86871887822876)) (node (lf 47832446984199) (lf 106115691307167) (lf 8121131061) (lf 136352327729216)) (node (lf 106113677910169) (lf 7315628109) (lf 3490079) (lf 106113677910169)) (node (lf 7315267629) (lf 68725718491165) (lf 3375461) (lf 7315267629))) (node (node (lf 40134925950981) (lf 1548349) (lf 1941739) (lf 100066161770526)) (node (lf 720660063086346376) (lf 141300197728417) (lf 1007707) (lf 1925192)) (node (lf 88255274378863047984037892) (lf 16040845519) (lf 3309867) (lf 88255274378863047984037892)) (node (lf 7449600047) (lf 6376054815) (lf 3244399) (lf 7449600047))) (node (node (lf 7674638256168252850316) (lf 95509714830349899919622172) (lf 7584211047) (lf 14362632278)) (node (lf 981886983818403986) (lf 15369609413) (lf 210014909087838) (lf 16107044960)) (node (lf 56628540203047) (lf 1605780) (lf 3391803) (lf 56628540203047)) (node (lf 62126769446929) (lf 107598678058756990325784612) (lf 3506553) (lf 62126769446929)))) (node (node (node (lf 4630683653) (lf 3557187603) (lf 66527500755017) (lf 117657408552976)) (node (lf 99516071190661) (lf 4362592311) (lf 9445818464107209818288) (lf 12214599734)) (node (lf 35736342749201) (lf 1695939) (lf 3350935) (lf 35736342749201)) (node (lf 1044931881915957412) (lf 1549304248285069336) (lf 3211609) (lf 1044931881915957412))) (node (node (lf 10134560903) (lf 1396149973036711974) (lf 136905372803303) (lf 105563585773596)) (node (lf 118207768879251) (lf 1581121) (lf 2040039) (lf 14362001475)) (node (lf 106113677861009) (lf 13758931085) (lf 3309861) (lf 106113677861009)) (node (lf 15906250925) (lf 16980353229) (lf 3539301) (lf 15906250925))) (node (node (lf 92919001325703) (lf 33539064504349) (lf 62129722662989) (lf 117658348077086)) (node (lf 87971199107208) (lf 9445602264933595480224) (lf 14020088513050675347548) (lf 14362083414)) (node (lf 125906229469349) (lf 62128917192783) (lf 3211569) (lf 125906229469349)) (node (lf 11879702671) (lf 122609976598687) (lf 3457393) (lf 11879702671))) (node (node (lf 10134659219) (lf 139101174472891) (lf 7449927759) (lf 1925283)) (node (lf 88521223397525) (lf 56630687899719) (lf 1720442135247568958) (lf 131956697071716)) (node (lf 100617059377319) (lf 6376054807) (lf 3440961) (lf 100617059377319)) (node (lf 97318524493969) (lf 129757943210180) (lf 3375485) (lf 97318524493969))))) (node (node (node (node (lf 1335429) (lf 106114751766697) (lf 13208364209916567371814) (lf 3539325)) (node (lf 29139004465171) (lf 139101174472885) (lf 1974385) (lf 117659019165736)) (node (lf 1302559) (lf 1035945575395639430) (lf 141304157634800) (lf 138553901154406)) (node (lf 1384489) (lf 122060220711062) (lf 3178821) (lf 1384489))) (node (node (lf 13221601413) (lf 11363716799950764785700) (lf 66527500738633) (lf 100065759117336)) (node (lf 1237015) (lf 4228309039) (lf 1007715) (lf 138550679928886)) (node (lf 53328528777233) (lf 1053962173398220994) (lf 3244303) (lf 53328528777233)) (node (lf 10994736881380318609442) (lf 122060556427418) (lf 3211615) (lf 10994736881380318609442))) (node (node (lf 11208417415) (lf 104465886920854) (lf 136905372803241) (lf 125354795368476)) (node (lf 118207768879239) (lf 1441187619047702560) (lf 1761463) (lf 16643981379)) (node (lf 1368227) (lf 7449731087) (lf 3424553) (lf 1368227)) (node (lf 3288719399) (lf 6510338139) (lf 3539303) (lf 3288719399))) (node (node (lf 918828891648401540) (lf 35738221912093) (lf 68726792429613) (lf 136350046027806)) (node (lf 50029859676187) (lf 811075) (lf 139104127525053) (lf 131955757547606)) (node (lf 8412490009117514285188) (lf 53331750363153) (lf 3522869) (lf 8412490009117514285188)) (node (lf 62126769446959) (lf 6510321697) (lf 3539315) (lf 62126769446959)))) (node (node (node (lf 1335443) (lf 132503030833297) (lf 62129454243941) (lf 3441023)) (node (lf 86321931657363) (lf 103915996946589) (lf 13577312605488510992432) (lf 12080185396)) (node (lf 86441664369572614550765582) (lf 7047094345) (lf 3187075) (lf 16912449643)) (node (lf 10920940888539839889416) (lf 8120885321) (lf 3162443) (lf 10920940888539839889416))) (node (node (lf 1543577607) (lf 11363716799950764670996) (lf 66528037642281) (lf 10201333784)) (node (lf 30238650327047) (lf 106115691405471) (lf 13651140117477859147826) (lf 125357211287616)) (node (lf 88521357631641) (lf 7315529805) (lf 3162395) (lf 88521357631641)) (node (lf 1053944579064430754) (lf 68725987057741) (lf 3490145) (lf 1053944579064430754))) (node (node (lf 1122313) (lf 94905178124558541550665754) (lf 909419) (lf 136349911810076)) (node (lf 7896026205551422750854) (lf 141300197744817) (lf 17181909224) (lf 15301640264)) (node (lf 55528894308389) (lf 14966972615) (lf 3195179) (lf 55528894308389)) (node (lf 3154436111) (lf 6376087639) (lf 3309933) (lf 3154436111))) (node (node (lf 113810124972175) (lf 68723570810925) (lf 8855504637150434525356) (lf 589859)) (node (lf 837756402579759250) (lf 55530505183301) (lf 139104060407996) (lf 15435874400)) (node (lf 30239321546759) (lf 6107586579) (lf 3473719) (lf 30239321546759)) (node (lf 35737416572945) (lf 1876069) (lf 3424633) (lf 35737416572945)))) (node (node (node (lf 1409359877) (lf 132504104607889) (lf 66528037642343) (lf 85771570872336)) (node (lf 86321931657349) (lf 35738356244535) (lf 9445818464107210014928) (lf 105565330604086)) (node (lf 18144022470673) (lf 1679555) (lf 3293443) (lf 18144022470673)) (node (lf 97318121808009) (lf 6510157849) (lf 3342667) (lf 97318121808009))) (node (node (lf 4764852231) (lf 103366241058964) (lf 108807751488355205487591464) (lf 10940022812)) (node (lf 84023517438318590189256710) (lf 105015911309471) (lf 8389566565) (lf 138551351017536)) (node (lf 106113677910161) (lf 14832771277) (lf 3522847) (lf 106113677910161)) (node (lf 4094009381) (lf 12839366271999406604316) (lf 3391845) (lf 4094009381))) (node (node (lf 40134926016521) (lf 35738222026805) (lf 1958123) (lf 105563719991326)) (node (lf 720660063086346376) (lf 869299194305052832) (lf 1007675) (lf 16107044936)) (node (lf 99517413531813) (lf 14966972559) (lf 3326251) (lf 99517413531813)) (node (lf 7449468943) (lf 6375989279) (lf 3285391) (lf 7449468943))) (node (node (lf 1204243) (lf 95509714816837451367415836) (lf 62129856897103) (lf 786467)) (node (lf 1286173) (lf 15369543813) (lf 210014909087806) (lf 16643981408)) (node (lf 56628540137479) (lf 14765555860) (lf 3277117) (lf 56628540137479)) (node (lf 91882494582086001678942224) (lf 130307766132933) (lf 3539321) (lf 91882494582086001678942224)))) (node (node (node (lf 4630814725) (lf 3959873587) (lf 66527500754985) (lf 9664462864)) (node (lf 10268876933) (lf 4362592303) (lf 9445818463007429755056) (lf 126456051843126)) (node (lf 53328528793617) (lf 1794255) (lf 3416479) (lf 53328528793617)) (node (lf 1044928033423917192) (lf 1794139) (lf 3227993) (lf 1044928033423917192))) (node (node (lf 11208302727) (lf 1396149973036711958) (lf 132506789404841) (lf 13087506460)) (node (lf 87421443301511) (lf 35738356260913) (lf 2040023) (lf 14362894422)) (node (lf 864779649745649808) (lf 6376005711) (lf 3211559) (lf 864779649745649808)) (node (lf 12684992677) (lf 14832738461) (lf 3359079) (lf 12684992677))) (node (node (lf 84122371432581) (lf 68723570860085) (lf 62129722662957) (lf 10603986974)) (node (lf 87971199090824) (lf 1153027620231053472) (lf 14020088513050675347516) (lf 125358687682646)) (node (lf 125905424130181) (lf 53331750395977) (lf 3375413) (lf 125905424130181)) (node (lf 11745419407) (lf 122610177982622) (lf 3482023) (lf 11745419407))) (node (node (lf 10403094675) (lf 103916399665309) (lf 7449927727) (lf 16643981347)) (node (lf 121508719730843) (lf 56630687948871) (lf 141304224751857) (lf 136354743648356)) (node (lf 96218610196615) (lf 5839052823) (lf 3473729) (lf 96218610196615)) (node (lf 132503030849705) (lf 129757943210148) (lf 3391869) (lf 132503030849705))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1c5e08c829b058d 0x13e238cc38b0d39 0x1c76154871b89a2 0x16da254c4a909f1) (w 0x1c7e2ed85b78c02 0x8ca033c33d00cd 0x182c2cc433d850a 0x102425682408b33)) (q (w 0x1c8e30585688e43 0x17fa392c3cd0e39 0x16b62d687278c02 0x69c153816d0479) (w 0x144c29c855102aa 0x428685110a1e 0x1cae23a84f68e53 0xdcc235802b05f1))) (q (q (w 0x3ba396c4e906e2 0x8fa03fc0fd00fe 0x3f605980ef8432 0x17f4397c60b0c11) (w 0x1cce27084f90e63 0x1cd605c80bf0025 0x13742edc7270bb5 0x182427d4737891a)) (q (w 0x140435647398a46 0xabc15a81ae8e77 0xad609a80dc855f 0x17aa39ec3ed0809) (w 0xdca39fc6090c16 0x1ce42bc47418142 0x18042bd42c38586 0x16462fd85908e73)))) (q (q (q (w 0x3743a1c1350cbd 0x182430585aa8e8b 0x148c2f184ae8e8f 0x148c30484f88bc7) (w 0x17c42b147498af2 0x1d163a286ac8ac7 0x157a3a5c7230abd 0x16c42d7474d8a46)) (q (w 0x1d3e39c85608b5f 0x13da3a8c0170455 0xa7427c475389a2 0x15e23abc4d10eab) (w 0x15e416547598c16 0x18d23adc6090a46 0x1c8c2bc475d8276 0x18e605086388ebf))) (q (q (w 0x8f23b0c207035d 0x8f20e7c1d3039e 0x86411541d38ad2 0x1d9610c82248ec7) (w 0x89611784a50449 0x14b2117c60b0bb1 0x16a42ca45198a32 0x14b60d383130aaa)) (q (w 0x8ca3b3c4bf0d95 0x14742ab4769812a 0x18042f64557834e 0x1d1c38e476b8ac2) (w 0x26c31c474787d6 0x1db623a84fa8c73 0x15823b7c3c106e5 0x1b2400947718c02))))) (q (q (q (q (w 0x1d6430446c98d02 0x1d6e3ad84fa8eb3 0x67a3b9c12f0cbd 0x13c23bac145028e) (w 0x17c42f7477788b2 0x132c3bdc57d0ef3 0x1dfe30585be8efb 0x135427c47818b6a)) (q (w 0x1e1625584f88f07 0x69a3c0c7810811 0x8bc30445558aaa 0x37a3c3c4f7045f) (w 0x4a3c4c13b0132 0x2f4329c6530cb2 0x197232cc0c3018e 0x196433a86bf0e6a))) (q (q (w 0x4ec14682e08e6b 0x1e363af82c68f17 0x180a3c7c5630c05 0xa7416347918be2) (w 0x158428f857b0f27 0x13823cac2190452 0x134427047978766 0x1e6e09383ea8f33)) (q (w 0x13823cec4d109bd 0x1c8c2fe479f8752 0x148c30487248f43 0xb1c1f384e08f47) (w 0x15a430585790bfa 0x994268829d047a 0x1e8411e47a58972 0x1e86268829d09c2)))) (q (q (q (w 0x8f2399c4d10e65 0x1e3411e47a7853a 0x1eae10c87a9853a 0xb1c39cc7390bfd) (w 0x158430085448f5b 0x1ebe04b80de8ac3 0x1ec62a385f10af9 0x174a3d9c33b08e1)) (q (w 0x174e24083130b22 0x15b630785f10ad9 0x14423dac4f9047a 0x1ede00085510bd2) (w 0x151a3dcc291035d 0xa043dc45478be2 0x1eee10c82268f73 0x74a3dec5ff09bd))) (q (q (w 0x12b411e41d38a46 0x1efe10c823c8a47 0x1eca28dc51d0a35 0x68c20081bd092a) (w 0x13720dec15d07fe 0xa743df451d89a2 0xf3415487b48f67 0xab416d47c189a2)) (q (w 0x1eb63d684e0855b 0x8a43e1c74f058d 0x1ce639c84de8f8b 0x1ef23e3c46309bd) (w 0x122c26f47bd8a3e 0xb7c14482ae8917 0x23e4c13105c2 0x1972288c5130a22)))))) (q (q (q (q (q (w 0x1372289c3c9079a 0x14842a547cb8666 0x15ca3e6c1910a97 0x1f4611e87cf8a42) (w 0x69a290c5210acd 0x15440d345678f6e 0x1ede25383f08aa3 0x6ba2c9c5930625)) (q (w 0x9fc0d747d384f2 0x177c2ee428f851e 0x1f5601482328bbb 0x1d523ebc1bf0465) (w 0xdac30d47d98956 0x143400047db86ca 0x177c2a4450d8a1e 0x147c2ff87988a1f))) (q (q (w 0x15263c9857b0a3f 0xdca2ffc2190481 0x1f7e04287dd8752 0x19923f0c2f70801) (w 0x12943d647e38552 0x1f9626887a9053a 0x10ae0a7842b031d 0x20a297c5f90a5d)) (q (w 0x182c2a147e781d6 0x1f022b4c5690fd3 0xa6c3df47eb8432 0x1f0e3e182268fdb) (w 0x169a3f7c45b09b9 0x1f4a2c8c3130b22 0x8bc24742838506 0x1d7c12145a789ea)))) (q (q (q (w 0x123a3e9c2cb0ebf 0x11d427a47878f0e 0x394073852c8fe3 0x1fce117849081cf) (w 0x17c430747f589ea 0x1f563ea82308fef 0xa2613d8289035d 0x1fe623e847f0a59)) (q (w 0xa8c15383cf0a59 0x13d419f832f08c6 0x183c248848f09ee 0x170c30585f10bb2) (w 0x13440b8840b0b7e 0xfc06e433f88ea 0x37c01182348ff7 0xf5438e47fd813a))) (q (q (w 0x13f425582448fff 0x17c42ef860f0ade 0x101227ec5c30b8a 0xac4144480188ea) (w 0xab2158c2df05c2 0x83410181af0512 0x129c20242ad8562 0x12b42b982448563)) (q (w 0x13f430a84070b0a 0xaa405983d50ffe 0x15ce2f885b889fb 0x13aa2dcc74d0c11) (w 0x1fdc2e1460988b2 0x1fd626887f48e9b 0xb6c170820d055d 0x17162ef85c48fef))))) (q (q (q (q (w 0x159a2dfc7e90b7d 0x394071806900d6 0x1a608b810b021e 0x16ea035c45b09bd) (w 0x8406c40e38bbe 0x10f4267411781ba 0xb8410582ae887b 0x1e442f745bb85b6)) (q (w 0x10cc20f86d08bdf 0x1fa623584ea8f23 0x23ffc0a106e9 0xa5416d451b8a36) (w 0x11d427e480384aa 0xa4e0d6829289fb 0xb0a0b1c1630469 0xfb420342c388ea))) (q (q (w 0x1f5e3eb8234900b 0x201e0028003019d 0x10222c1c5850b05 0x186a404c2fd07da) (w 0x13ea405c6d703e6 0x11d4205880d8e9a 0x17c42e1480f85fa 0xa2c13e81ae8b87)) (q (w 0x204601283748be3 0x14da409c09f01be 0xfdc27445378b0a 0x1c1c13586488b0b) (w 0x1b6c1358640902b 0x10cc21786d6902f 0x206e14382329033 0x1212013c02700cd)))) (q (q (q (w 0xbac182406788ae 0xbe617482f8860b 0x60a0c2c1470309 0xbac1834147828e) (w 0xbae22a846e8307 0x59a183c45508e1 0x5140b24167828a 0x5a60a2816882cb)) (q (w 0x11a219ec0990679 0x50c0bc4455889a 0x50e0a1817a82f3 0x12020bdc2e305e5) (w 0x5040aa42e3889e 0xbce25a876282ab 0x16ea22bc4131011 0xc8c3964137826e))) (q (q (w 0x11be20c880e88d3 0xcfa238c44f0ff1 0x504394433f8836 0x120628b80008283) (w 0x69a000c5150001 0x153c0d344858a9a 0x69e2a981a68a2b 0x93a0ecc55903b1)) (q (w 0x163c189424f8aea 0x15362ca83128a2f 0x12ba189c5970625 0x179c257454f8bca) (w 0x14ce3058532895f 0x153a127c601049d 0x177c0ec454f8c02 0x14d62d8853483b3))))))) (q (q (q (q (q (q (w 0x12122a9c5f90ba1 0x17e428b44858bf2 0x14ee2fd853a8a2f 0x162228ac5fb0a29) (w 0x17a42cf45598bd2 0x16262eb85ca8aeb 0x69a000c5d70001 0x16a42c541a78bae)) (q (w 0x12062d484808b17 0x4a2a6c5a90a99 0xba4009431d863a 0xc5e18b801285d3) (w 0x4a191c3230025 0x1afc009458f8d76 0x165e36280128b2b 0x4a2cfc6c30025))) (q (q (w 0x4419340138c7e 0x16a633683268023 0xc9a004c009064d 0x19f42d4400d801a) (w 0x163e338858e864f 0x165a2cac6750b29 0x19e42cf45978cf6 0x4e31b80128b3f)) (q (w 0x6f2234c31908d1 0x99432841bd888a 0x86c2b345a984c6 0x44364421b843a) (w 0x16c63868009001a 0x16ee14d80b3047d 0x13b2035c4b700d5 0x8a22e5c2eb0386)))) (q (q (q (w 0x174610c84cb0ed6 0xb1a2ebc15d0469 0xa842efc4cb0ef6 0x179e3be87168bcb) (w 0x13a22f4c15b0469 0x172e1b8833b0b96 0x6322fcc3a907d5 0xe5c36c45fb8f62)) (q (w 0x82c10081ae8c03 0x11d40b884068403 0xf1c3c1420b87da 0xd741b083128c17) (w 0x18de22e848c86bb 0xb3231fc1711009 0x32c041466d83e2 0x1bfa33ec0eb0cf7))) (q (q (w 0x15da212c42f084a 0x102213bc277034e 0xf3427d46bb82e2 0x28c1b946bf8552) (w 0x2941b946c38782 0xf741ed85b08d8b 0x1ca61f688008e2f 0x8f2396c3990c01)) (q (w 0x5bc12047638956 0x2a6054823e8ed7 0x113422984df0e1d 0x1df6268806a8e1f) (w 0x1b223c1c3dd070d 0x13da065c0cb019a 0x1d8c3fcc1c9039a 0x156a400c1c9038e))))) (q (q (q (q (w 0x16320fcc1f9090a 0xfca2adc17b0a36 0x12b4204458d88a2 0x203e0e4823c9013) (w 0x201201dc03b0811 0x17ca402c1cd038e 0xe401d40e381c6 0x2076195817a8077)) (q (w 0x43240fc3ed07e1 0x113c27a482181d2 0x135c27c482388a6 0x1632413c299104b) (w 0xb4174458d889a 0x72e0e588209053 0x20a2410c01b031d 0xf141c34829828a))) (q (q (w 0x20b6053882b85f6 0xf0a417c4d709ed 0x17ca418c3750672 0xdb403a48338b8a) (w 0x173c22a406f80de 0x7a42aa40758a9a 0x342ca483583c6 0x1b9637280110012)) (q (w 0x1ec616587b10321 0xb1a41bc583058d 0x209c29648398e92 0x20ee2be82c6904f) (w 0x20f60658717070d 0x1c8c39787d9047d 0x20fe2df81908fb3 0x105431f83430811)))) (q (q (q (w 0xe1a1a1c17107da 0xbe2420c0a705f6 0x210e1b983750672 0x19a2002c005012a) (w 0x2417c4845879a 0x211e1b983750672 0x1eb2424c7cf0b8d 0xb1a3d6c3b304d6)) (q (w 0xf1c2a647398e72 0x74c2a1484b8796 0x5c441f840883a7 0x6ba41fc41507da) (w 0x8fa106c20d0406 0x1f62426c5790e46 0x1f62427c29b079a 0xf343ad47d9853a))) (q (q (w 0x5c43e9475b8542 0x214e0b887b090a3 0x1b2a304c2550c11 0xcec17c4855872e) (w 0x216613284de90af 0xfaa42dc5af0be9 0x134439b485d86c6 0x13442d3473788ea)) (q (w 0x13443c345a788ea 0x11ac274478788b6 0x1e7e12a879e90bf 0xfaa430c0410609) (w 0x9c439945ad8b5a 0x17c06f47338766 0x4cc05f80dc90c7 0xf343b6486580b6)))))) (q (q (q (q (q (w 0x107434548678542 0xfe40b3468b8d0a 0xf406f4167805a 0x13140a3486981b2) (w 0x8043e4414783be 0x8bc24641df84f6 0x4de0ef8136845f 0x13da0b3c7d702cd)) (q (w 0x103c1f941df8e9a 0xa7411f486b87da 0xdc4015837290db 0x14dc154810a90df) (w 0x21c639283cd0c2a 0x13da3d7c0610f5d 0x18342fe82c50916 0x9942a785e30af6))) (q (q (w 0x134417382e50432 0xe5435c42e5853a 0x122e094879285cf 0x38c1f8454f84c6) (w 0x9ac3cc40e38996 0x1b1c17386c08bc7 0x132c28f85ec85cf 0x1e4e09a80d88a3f)) (q (w 0x16f2146c28d09e1 0x86405448738a42 0xdcc19c83748153 0x20c6418837290eb) (w 0xb2a426c84d058d 0x47c438487783de 0x21e6181838690e3 0x48416540cd819a)))) (q (q (q (w 0x11ac1ff487b8536 0xfc438f848c90fb 0xb9625c82e48e3f 0x8a243fc3c90ead) (w 0x682440c2190972 0x98c114488380ba 0x221e04d876e910b 0x8a2444c2131105)) (q (w 0x84c24f488b8432 0x223e2f584ca911b 0x224605e80910105 0x21e2449c26b0a91) (w 0xa741624879818e 0x225e25f86bc912b 0x21b23e3c2690f8d 0x103c39448998432))) (q (q (w 0x7d41b484908e53 0x70e0e183069137 0x1ae43608389112d 0x1ae60f88490860f) (w 0x126244bc09b06e5 0x112a44ec49f069a 0xc1c173489f830e 0xc1e04f80da85cf)) (q (w 0x1792450c3a307c1 0x28411a45e584c6 0x9401580da9147 0x229618c83e08057) (w 0x229e0ae80910469 0x14b20fdc1fb0ec1 0x5923b0c2a3054e 0x7440bc4165805a))))) (q (q (q (q (w 0x18620bcc4050812 0x1c0a454c12d0242 0x8a2455c41d085a 0x9c43cb421b8436) (w 0xe24337479789a2 0x116c1f948ad8cee 0x17a605285e8915f 0x20ce2658833080d)) (q (w 0xb6a447c723111d 0x203420348b1826a 0x22ce2b684f6901b 0xf2427a48b5853a) (w 0x9543bb48b789a2 0x22e615082c68eef 0x141445dc447099d 0x22b425f8672917b))) (q (q (w 0x22b603080de8ce7 0x126424f834d00cd 0x127e027818e80cf 0x19fa45fc88f0f7d) (w 0x19dc3378673072a 0x19ce3a687f08cdf 0x82a234c3b908d1 0x12e43cb420b8836)) (q (w 0x19fe09487ac8cef 0xf8a3adc1210eb5 0x18fa1efc3df063e 0x12d42e843e3882a) (w 0x18fe25c87328ba3 0xfb40a784bb07e9 0x1a2e3c8868a8e67 0x92c03c803b0acd)))) (q (q (q (w 0x63411582270392 0x152c29087bf0482 0x19bc0b882190f9e 0x6340d982268acf) (w 0x8642a585210ace 0x74c0c6456782e2 0x5c420a880503aa 0x1e424041d387c6)) (q (w 0xfd4120801d0076 0x1dc42db87230456 0x86425d85450a86 0x10540a783ed05ce) (w 0x159a0eac66f02e2 0xb9c10c85210ea2 0xc2c199817a8acf 0x16f41fa83f30032))) (q (q (w 0x162c0ea818f0ace 0x105420484bb0aaa 0x8640e983ed02e2 0x19bc1f1844f029e) (w 0x13641b784ae83a7 0x164c2ac817a83ab 0x7542ad417b8666 0xccc0da81d302f6)) (q (w 0x16f41fa83f30616 0xd0c17384bb0ace 0xc40c683e3089e 0x5c420a8409031e) (w 0x228a018c66f07da 0x59e05087ff02ce 0x12ec115887307e9 0x756291840682f7)))))))) (q (q (q (q (q (q (q (w 0xbe20e4c1cd0392 0x21d4185c02d07f2 0x1012199c0a10ffe 0x2124120434385fa) (w 0x884120436f88ae 0x2744314221815a 0xba41e18376895f 0x2841bbc3170646)) (q (w 0x229c00244d9828a 0x284434859f0a47 0x156e1c786cc8ab3 0xccc0cd458b8dba) (w 0x11c11982d10342 0x148c2cf805d01b6 0x148e2f480a10ab2 0x13622acc0a10465))) (q (q (w 0xa1414385e91106 0xb440cb80de89b3 0x57400284d8832f 0x1b220cbc0a1032e) (w 0xb5402384cf000a 0x65c0ca80df01b6 0x1564050815d0666 0xb4605082350bd2)) (q (w 0xa1c199c00506ed 0x1e240ae81450bd2 0x228c0ca80db008e 0x65605082330142) (w 0xdde1c583950d95 0x36c1688523018e 0x6542ac81970332 0xa1419980a11146)))) (q (q (q (w 0x5140ae8559050e 0x65605085e91146 0x49e30c81270c69 0x49c08d811f0c2d) (w 0xdac1b386d6824f 0x66610c87a4832f 0x8fc11e8039016d 0x2542eb800485a3)) (q (w 0x11c02583868667 0xf4020838689b3 0x148e39f84ca8083 0x1fcc27d45d78e3a) (w 0xaa405982428e3b 0x13541e784f48167 0xf3c1e9852c89ab 0x19bc034473f8cde))) (q (q (w 0x39e33780e680d3 0x11c219fc66f067d 0x19bc28644718cde 0x633780008a1b) (w 0x144228dc66f0a35 0x19bc24045118cde 0x155633785548903 0x15422abc66f0aad)) (q (w 0x19bc24245518cde 0x14563378514890b 0x209a0d3c66f034d 0x19bc29647518cde) (w 0x1e2633788348a5b 0x9da0fcc66f03f1 0x19bc3b042778cde 0x86e337821a8ec3))))) (q (q (q (q (w 0x19be35184c10e21 0x1b641c484c70dd1 0x130425e869e8d47 0x1e961d883ea8f2f) (w 0x14b23d6c8870c91 0x5441f58493066a 0x10ec36c86ff06ca 0xb0c23d84790e0a)) (q (w 0x15fc2ee840d089e 0x15fe16485810b5e 0xd7c1f8833507d5 0x11fc0a8852d05de) (w 0x1c1436c86ff08fa 0x15fc388843f0886 0x15ec2c085b70b5e 0xb26206844f0592))) (q (q (w 0x12843c281210f89 0xbbe15083cd09f2 0x67c0cd81e10591 0x1a8c35287b302d6) (w 0x129c250860b09f6 0x5241e684f909ae 0xa8416385790e46 0xfaa164c2e70242)) (q (w 0x188c36c83670fba 0xf3431982c900c6 0xb1c2c085af010a 0xb2609082a105de) (w 0x100c24085410285 0x1ecc03c80af03a2 0x10fe39183cd0fb2 0x36c06c8063027d)))) (q (q (q (w 0x1a641bb88870192 0x1b6c1ca862b072a 0xb242658395087e 0x13ec08382bd05ce) (w 0xf3427c84a10e36 0x15e400d8187010a 0xbbc163857d0ef2 0x193a0c3c1210542)) (q (w 0x2241cc87150ede 0xa841e6871b030e 0x146a0c3c2ef010a 0x21c085810d0066) (w 0x89a164c08b01f2 0x13e425081870ac6 0x20ec15083cd0f0a 0x1a0a0c3c2a10242))) (q (q (w 0xe2c21f8687098e 0x10fe173868d0996 0xe542b1c4c70d95 0x62c3df83950d32) (w 0x1b620c5c4cb0716 0x2bc0a0457f8712 0x131c35287d900f2 0x52c0c5857f0dd2)) (q (w 0x1e14173843f029e 0x135c25084fb089e 0x1c8c15083cd09f2 0x6c2be87790af2) (w 0xb1c2bd8771044e 0x12843c28121030e 0xbbc15083cd09f2 0x1dbc260863a830f)))))) (q (q (q (q (q (w 0x2241cb80a90db6 0x1baa054c0850542 0x1a9c2dd818b897e 0xf3415087850982) (w 0xd9c3d2443f8e46 0x168c03680e9073a 0x146c29385310b26 0x16242d045a38a22)) (q (w 0x1a6a341c39d0872 0x1dbe25f86a38982 0xd841ce85750b25 0x219c3cb477986ca) (w 0x1fce27f88ba8f4b 0xe243d286850cde 0x42a337c4c90ede 0x14a203dc07900f6))) (q (q (w 0x3a604680e90a5e 0x113c242814b0cdd 0x43c0eb84f909ae 0xf3415084fb0242) (w 0xd420487968a5f 0xe742d1830f061a 0xd1c0eb84c9089e 0x164c1b1806c806b)) (q (w 0xe0c01b85110a4e 0xfac297859b006a 0x75c1a380e901f2 0x12a4427810b021e) (w 0x166400d84a7089e 0x10fc090807b0efe 0x182c29987230152 0x1c6c27c84d709f6)))) (q (q (q (w 0x5e201ac2a1079a 0xb8c0a8814b0872 0xde2ea844f0aa2 0x1b60aa84350321) (w 0xfc2087c5c90a72 0x43c0bcc14f086e 0x69423f81cd03a2 0xcbc1b18059006e)) (q (w 0xd0440e835d0b26 0x17242c38525089e 0x43e1a3810c806f 0xfac1d880f90b26) (w 0x120428d8541006e 0xe241bf80b10a22 0x13ec22787850b76 0x135c25384a10c16))) (q (q (w 0x1ec294808d09f2 0x6c15083cd0242 0xb240878312806f 0x43e22783b101f2) (w 0x1444057803b0f2d 0xd04187835f0b26 0xdc1ce810f07d6 0x113c294859b011a)) (q (w 0x2a400d84c9094e 0x13ec38d860b09f2 0xa841e6812100f6 0x7340bc806c806f) (w 0xea036c1a508fe 0xb8c0a8814b0d06 0x14ec2c4806d0aa2 0xe742ce85a10aea))))) (q (q (q (q (w 0x145c197835f0656 0x3e41f583410ef2 0xbc019810d01d2 0x154c28680b10072) (w 0x12842278035006e 0x1dfc00d84c9094e 0x1c8c054812100f6 0x135c27d860b0a66)) (q (w 0xa841e6871b09f2 0x16dc2a385af05ce 0x15e42bd857d0b02 0xbbc1508121058e) (w 0x1e1409087c3030e 0xa841e684f90942 0x1b7c0a78686805f 0xbc41b86148067))) (q (q (w 0x2032017c1210542 0xd61f68475081e 0x14f201bc50d0a49 0x72a01dc1550902) (w 0x120428885550a62 0x1ee1b2849080db 0x44004800d0b3d 0x22cc3df40a98de6)) (q (w 0x2c60ba847f054e 0x35a074c14f0455 0xe1a07cc0c70082 0xea086c4c3060a) (w 0xee11382290036 0x37a087c09d02c5 0x1efa0aac0dd00fa 0x1344395416382e2)))) (q (q (q (w 0x1e1a0c3c72f02f3 0x12fc37241cb88ea 0xc6c1ca80a8839b 0x1b5438683250642) (w 0xb26231852c83af 0xc6c05483890da9 0xc6c0e683250642 0x74a0e6c3250642)) (q (w 0x58c11382a30372 0x1dfc39187710432 0x15142db83f30a86 0x74e20a83ed029e) (w 0x6320b3c167099d 0x5241ff42e383a6 0xffc0b283fc85df 0xc3e04285d082cb))) (q (q (w 0x1fea18dc0b901b1 0x24c06d4047808e 0x12c42914321817a 0x1e1411e43258e36) (w 0x17ac3e7832b8e5e 0x1d3c162432f8bee 0x72e20781ca8683 0x5c40a784bb05c5)) (q (w 0x20243d342e3882a 0x1dfc2fb87cf02e2 0x7340eb43478bd6 0xde01b8058839b) (w 0x1ed202cc4b30995 0xcbc26584a50942 0x6621aec3c503af 0x1e401d435f82e2))))))) (q (q (q (q (q (q (w 0x8640b18229047e 0x1ecc3e3806b02ee 0x1f3c26884b904ca 0x183439386150a42) (w 0x1ed201dc29d02f2 0xb5c2aa82951096 0x1caa1c1c25504be 0x1844035848f057e)) (q (w 0x1dfc2e287270bb2 0x134423a845b0b82 0x10d604d80d8857f 0x89a21bc05b01b9) (w 0x214a21cc14f0976 0x114182443f853a 0xfb40a788ae808b 0x11f427a44a98972))) (q (q (w 0x12142e643cb8796 0x13d614c882e890b 0x146e2a8816f0a21 0x14fa292c4d10fe1) (w 0xcb424645278a2a 0x1c9c230832d89ba 0x14be2f985dd0bda 0x1caa0a1c5270285)) (q (w 0x49416345278562 0xc3e12a830e8a63 0x1fc4203c4a7080d 0x624113453388ea) (w 0x1f3c29082c50f7e 0x429541898b06 0xa740b1400185a2 0xfb42b3818e85a3)))) (q (q (q (w 0x4ec21a452b829e 0x14e60968876886b 0x13da29dc48d0e11 0x69c2bb453d853a) (w 0x54411241a784ea 0x5c410427584c2 0x5c00d81928a7f 0x52c13082248a83)) (q (w 0x154e15188248a8f 0x53c10c814b0281 0x159e28186ac8283 0x51a2bbc1710815) (w 0x7340d740438086 0x6be0e682ae828f 0x6f2157c1cd0f91 0x73414741bd839a))) (q (q (w 0xa0e0e68282851f 0x1fda144c1cd0511 0x7342f8457d839a 0x16260e687b88b0f) (w 0x802004c1cd0011 0x7340064201839a 0x460e68010801b 0x8322ccc1cd108d)) (q (w 0x734156420d839a 0x4de0e68136855b 0x6320e6c1cd03f5 0x18ba0fdc14903c2) (w 0x4ec322459b8e86 0x91c02181128b3b 0x165a021c0c10566 0xace0048011001a))))) (q (q (q (q (w 0x1d722cbc1cd05bd 0xfb41f945a1826a 0x95c13085548b47 0xfd61f683f48b77) (w 0x185a2e4c7730c89 0x18622e6c12f0266 0x17362e686350272 0x25e04780970b3d)) (q (w 0xade15c82b7028d 0xae602e80bf01a9 0x22c41708207035d 0x5fc02e819a8bab) (w 0x1caa2f8c1cd02ff 0xb121a1c343094e 0x11ec24746198ff2 0x1ae2ed806a8cdf))) (q (q (w 0x1fba2edc4830939 0x61c2fe46838f6e 0x1b562c185e0830f 0x133a379c5d91135) (w 0x1184164470d89fe 0x1b5636a82ca8593 0x18623a7c8070055 0xdf43ab4619853e)) (q (w 0x1d762b5860d047e 0x6120f3c1e70cdd 0x76e0d1819f03b6 0x21fa242c48508a9) (w 0x133a337c7990e62 0xdac2484731888a 0x9f40d785968edf 0x165e09a85d50516)))) (q (q (q (w 0xb0a2eac2a10ed9 0x176424642c383ea 0x1de63bf80308ee7 0x58a0a0c14d0281) (w 0x53614a81910ad2 0x16f42da854b0ef1 0x8641f6814f07e6 0x15a623a866487e7)) (q (w 0x7363ba81cd0341 0x14ca3bac6150a65 0x163a299c77f0e5e 0x1de60088009001a) (w 0x168a3a5c74b02c5 0x120c24b45a3882a 0xb1c3ac87848f0f 0xffa3acc29d0f52))) (q (q (w 0x11ac3f48165037e 0x1d520dfc44109fe 0x12042dd47858e5e 0x58c2b6876c8f2f) (w 0x1ee60a582268f4b 0x1b223e3c0510321 0x105439947c980b6 0x1476258851c8e67)) (q (w 0xafa3f7c4b51115 0xb9c01b42bf881e 0x12a620784a8806f 0xb223fbc4b910b1) (w 0x12d42eb42c9889a 0x7260ba81c88baf 0xc21f9c41507e5 0x12ec0e94031829e)))))) (q (q (q (q (q (w 0x10e09a804283a7 0x1f421f9c4bb07e5 0x1db44068615095a 0x108438147d188ea) (w 0xf542ea47f98862 0xc207ec0fd0ada 0x10222b6c77f0a1e 0x15ac2e0824306fe)) (q (w 0x3f614e80fc8ff7 0x201611e88490811 0x170c44c837f0e51 0x202630a860f0f9e) (w 0xdf420288491131 0x103c404876d06f6 0x202614e83ed08ea 0x1e92195c7230655))) (q (q (w 0x101c395480d853a 0x20762c482328e57 0x208621384110da1 0x2084367841d0df5) (w 0x209605388989043 0x209e36b84170da1 0x9d411281530435 0xe2431541538976)) (q (w 0x1a3c1c486928437 0x20d61c4862e84eb 0xb72146c3c10519 0xe3c31542dd8406) (w 0xee41de85b0906f 0x96413385549077 0x9741368554908f 0x3a625d80e8909f)))) (q (q (q (w 0x214e1c683910d99 0xc9c006801105d1 0x1e22193c2f705ea 0xa6616682c70532) (w 0xb9c28685290119 0xa9c0b687be811b 0x24c04f859e859b 0x2d605a876a8a1b)) (q (w 0x14a6043808b0901 0x2140c985610449 0x64e06e80d9009e 0x10e2294c529109d) (w 0x14a407443418682 0x1dae1dc83708ac3 0x1714074808b0061 0x15ac2b787710a1e))) (q (q (w 0xd2c24e47898432 0x6a40d582ba909f 0x148429f80e88357 0xfcc2d185bd0a96) (w 0x86425d8415029e 0x14c28842bb82e2 0x6d4151855103f2 0x63c11080b5059a)) (q (w 0x10543c482bb0f7e 0x8640b881d305c6 0x10e2029c14f05ce 0xfce10c82bb0c12) (w 0x10ae22b85bf0855 0x9f42c3820d0bb5 0x115e0b884568b47 0x20da276c58709d9))))) (q (q (q (q (w 0x22ac41345bd8726 0x1a1415d868e8b7f 0x16162c2876a8bb7 0x1fe436b841b0da1) (w 0x171c29083f28c13 0x85610a81a08ff3 0x14ae2a581710a55 0xfca413c2030b0d)) (q (w 0xe2c2ad43f38e96 0x53c2c6852a8ab7 0xa7c0f182ca8a57 0x8161028146853f) (w 0x1cf22c6c1710a65 0x163a17fc47705fe 0xaac27d447780be 0x1cf6281888c89f7))) (q (q (w 0x14ee226844f0a75 0x1d2e35884110d5d 0x1aa432085030519 0xd3419383fc851b) (w 0x140c39e849908d2 0x1aba41bc46b0426 0x1db2359c6b30846 0x1dfc397872906f6)) (q (w 0x1dfc397834290b3 0x109c366434388ea 0x1e404648638dda 0x13fc28186b480f3) (w 0x222e1c486a890e7 0x115a39dc73b0a02 0x15fc37b47f98ff2 0x15fa39dc73b0aff)))) (q (q (q (w 0x1cee2ad873b099e 0x176e36885db0d9d 0xfca446c55b0afd 0x1b3c342868f053a) (w 0x1fe434943f38da2 0xe2437786ed0d12 0x22ae39d83f387e6 0x1a3c36b83c91019)) (q (w 0x203636886cd0d0a 0x1bb434988090de9 0x13fc40683890dde 0x1cec2ad88ab0afe) (w 0x1cee1c486988aff 0x203626088098d3a 0x1a222bfc57f111a 0x1fe437648ab8712))) (q (q (w 0x13fc45583890dde 0x1fe62bf844b0892 0x176c02984590519 0x1b4436786d30d0a) (w 0x15fc22484870ff2 0xa361c4868e80a7 0x112c406805304e9 0x13fc1f940538afe)) (q (w 0x14c2bf844b0892 0x15fc22584c11012 0x9d61c8883480a7 0x1b341f9c38d0c55) (w 0x112e1c8862e8893 0x14c44681671069 0x13941b9457f8722 0x9d42edc0a10466))))))))) (q (q (q (q (q (q (q (q (w 0xfca13ac0530afe 0x156c36c805302ce 0xfca2bfc2750d9a 0x9d4366857f0bb6) (w 0x4b430b405380a6 0xe2432042758252 0xfce1c483f28aff 0x163a225c44b0d99)) (q (w 0x176e06f8869004a 0x14e02984bd1119 0x14ee38483650a75 0x1b4a2f7c5ef0995) (w 0x107c419453b8a76 0x1a82228c451089e 0x83230bc6e3098e 0x146a350c2d904a6))) (q (q (w 0xeb4046451b82da 0x23617385110b26 0x13c2072c0e5049d 0x1272127c46d0516) (w 0x19406f43ad86a2 0x14460b888be89e3 0x164e1a4800d0609 0x196c30d80b908ed)) (q (w 0x11de06f80d910d2 0x1ee2384c28b035d 0xeac18947b984de 0x18de1b086368ff3) (w 0x95413586390465 0x98c017480d8446 0xab628282ac9067 0xab241ac265005d)))) (q (q (q (w 0xda430f42ad8276 0x51445143698922 0x58c4248456828b 0x19c41c486788923) (w 0x19c634084bf0cea 0x1c2c783950cf1 0x13da003c00f0016 0x3e25884d10a46)) (q (w 0xbe21ecc59107b1 0x1c338459190ea 0x19c61548162800f 0x19aa33cc3490609) (w 0x1b5403d4145828a 0x1a06151882e8cd7 0x1b562f687270a39 0x8642af856d0ac9))) (q (q (w 0x15b615487a48acb 0x11d4268806b091d 0x9a035c45b081e 0x11d4007402780c6) (w 0xe543bc4417882e 0xc7425f86c90152 0x20be00383170646 0x1dd22c6c41b0b19)) (q (w 0x1dd62b787cf0b8a 0x1b9236ac6d50995 0xc74054882f0712 0x163c0038323062e) (w 0xb2413984de862f 0x2742ca42738aae 0x3142ca43238122 0x16c2ca458f8176))))) (q (q (q (q (w 0x1842ca482f80be 0xc2c1ba484980ba 0xf7c1ac430b90ea 0xf7e2c887fe86b3) (w 0x6a40dd81c100cd 0x6ee0b885fe80cf 0x70625c82650f85 0xe1a2c8c443106d)) (q (w 0x5ea1a8c35106aa 0x20408245ff87da 0xa4456407d80fa 0x2060a785fe8053) (w 0xdca082c3db064d 0x5c43c045ff8776 0x1e0620a83ed0e66 0x10e43c082f10ac9))) (q (q (w 0x2243e242f18432 0x13da044c2190246 0x1cbc0468757068a 0x15e400d80870072) (w 0x7043e2884d076a 0x8643d48549058e 0x12e414e808909a2 0x47443b408984d6)) (q (w 0xed642585548247 0x10e618a831f0785 0xea41d9863906e5 0x1ac40181ca8a93) (w 0xa540c384de80d7 0x78417082df04aa 0x134425b845b00d6 0x61e33c838680d7)))) (q (q (q (w 0xf8a0e5c349070d 0xafc39441df83be 0x39e073810a857f 0x77a01ac29d0069) (w 0x171c3e781710ec6 0x5c43e8410b87c6 0x1a420efc41b053a 0x752146c28d097e)) (q (w 0x1a4a0eac7cf0b86 0x754307428d851a 0x1a520eac4f70c2a 0x141421e428d851a) (w 0x15f4101828887c7 0x10c40f584928513 0x80c2c387e8887b 0x124e1ca86928407))) (q (q (w 0x149a31cc3cd0e8d 0x149e23a877f0e5e 0x1e6a28fc4b10a3d 0x148c3b6469186d6) (w 0x80e28182028a47 0x1d82202c2fb0809 0xc544524693878e 0x1a5604f8810862b)) (q (w 0x37a3a3c7a30bd5 0xa323b1c09f0276 0xdca146c68f0926 0x3b433d44939142) (w 0x19ee258879c81db 0x1ca2347c29d0a71 0xad22eac5d50e9a 0x18c10a47818186)))))) (q (q (q (q (q (w 0x25604a8236842b 0x1e6e36c83970ded 0xa4411b479d8c66 0x16f4316416182c2) (w 0x187c08e865e8b7b 0x24c04f831c823b 0x128444787a6863b 0x6d426f47a38956)) (q (w 0x163a3d3c269058a 0x4d415c458f8192 0x85622382148573 0x13b201dc2e50075) (w 0xee42c242e58a06 0x161625c87b889db 0x168a018c2190061 0x10641a145a38a06))) (q (q (w 0xf7e05083de8687 0x14aa040c4150101 0x1074383452b882a 0x107434f47b98db6) (w 0x10743bc47c38d32 0x107432442b38566 0x2418b47798c82 0x9cc1db851c8013)) (q (w 0xc4c26884b10592 0xa4a139c5170b4a 0xe8427041a98352 0x203c0c6429389a6) (w 0xede04e88ac8627 0x134e05e80c70b3d 0x92e126824b047d 0x5ea11cc09d0471)))) (q (q (q (w 0x63c2b28019002e 0x8640b881d30f76 0x22e200bc14f07da 0xaca00cc2a10e92) (w 0xd3442f83bd0772 0x11ac39e85030932 0x1a2c1098821081a 0x149c2bc424d8b7e)) (q (w 0x42e23a810a8567 0x1c821a6c2f706e9 0x17dc2f587cf0efe 0x14762c1868e8a2f) (w 0x14e6265877b0a71 0xda2b2c3950db5 0xde0c7818d03e6 0x1be42d2c3890db5))) (q (q (w 0x1cf612a85de8e43 0x12d43dd852905e5 0x129425188048a53 0x128e0b883470996) (w 0x62a3a4c5650df1 0x1be43a487150712 0xfb4071418b8db6 0x2132071c4b30822)) (q (w 0x812208c25b043e 0x147430a4205841e 0xea428f420f90fe 0x10f6231843c8a3b) (w 0x107c1a388410485 0x17dc3e7829d02e2 0x61601f8184868f 0x1a6a022c3530089))))) (q (q (q (q (w 0x1ba21a9c11b0c72 0x1b740b3877b86ee 0xc4a3e2c1950a06 0x5b60b687cf0a96) (w 0x1fba189c5a309d5 0xa0c14645a384e2 0xa1e143828c8507 0x752198c3310f95)) (q (w 0x1e8e14e81710f46 0xaba3e5c3950d59 0x1e2432042898512 0xb8414a813b0f7e) (w 0x78400b825505b2 0x1a140b882e30976 0x59e0b3828c85c3 0x10341f186d105c2))) (q (q (w 0x133c22086cf088e 0x1b5c26086990a0a 0x6d4232838285c3 0xaec00b80b103c2) (w 0x864171841502e2 0xc5a1c1c4b909a2 0x220434d43e38172 0x1d9c17084488fa3)) (q (w 0x1fbe13885d08ecf 0x11fc0ba81c903b1 0x7620e4c2a7039e 0x73c23f81751002) (w 0x17bc33d41cf854e 0xfc01e824683b3 0xfe1d486d4807b 0x1b72153c3990c55)))) (q (q (q (w 0x12408943938726 0xa7c2dd82988093 0x16ee42a862c8533 0x1bd4400c3890dad) (w 0x1a141c486869007 0xe5c1c686ca900b 0x2ec02f8316872f 0x4e406c80df10d2)) (q (w 0x12fc36e480f8136 0x8640a7817a9023 0x16dc393868282f7 0x1042341c45b096e) (w 0xf8c06c4297852e 0x62610c81888823 0x6940f1834108a9 0xd142a685d30b9e))) (q (q (w 0x1d5c27b83a1066a 0x18543cc870f0fee 0xb9c26881890c0e 0x69625c82650432) (w 0x2e405f87fd062d 0x8ce119828c8683 0x1e0a22ac093062d 0xa740d245cf8186)) (q (w 0x21942578410834b 0x28414644118266 0x69626d81a48143 0x174e355826b0c85) (w 0x26008800d0011 0x19fa008c1970c41 0x1aac26884b7053a 0x188636f86eb0c86))))))) (q (q (q (q (q (q (w 0x50a23cc4790591 0xef4004414384ae 0x22d444c470f8772 0x1414144478389a2) (w 0x116417741318262 0x99425c87390382 0x1e6407d82288383 0x9ac25c82190112)) (q (w 0xa2608f83ea81f7 0xffa142c2850519 0x12f4220816500ce 0x5963e787be80cf) (w 0x1e4a177c5590519 0x1f5414645598186 0x1f5615480ee8e73 0x1ff616f882705b5))) (q (q (w 0xa32410c0c301b1 0x26414640a38146 0x93e281824e8133 0xa320abc1570519) (w 0x8c4146433d867a 0x8d611a828c8463 0xa3213cc2790519 0x2441464237846e)) (q (w 0x27604e828c8123 0xa32052c0a50519 0x9fc146415b82b6 0xa06140828c84ff) (w 0x5a20aec15d0519 0xa4414641698446 0x1d063a0828c8523 0xa320dec1bd0519)))) (q (q (q (w 0x1ffc146428f851e 0x1f5e3eb828c8fff 0xa322c4c5890519 0x1414646c38d86) (w 0x209e448828c800b 0xa3240dc81b0519 0x228c14645e98bd2 0x2106453828c906f)) (q (w 0xa320cac1950519 0xccc14644af895e 0x43e087828c8667 0xa320dfc223037d) (w 0x2034146481d903a 0xf7e1ef828c901b 0xa323b4c7690519 0xedc146416182c2))) (q (q (w 0x8e611c828c876f 0xa323e2c7c50519 0x25414643238646 0xd061a0828c812b) (w 0xa32208c4110519 0x88c033428d8d8a 0x88e20f832480cf 0x1b1606c80931091)) (q (w 0x1cc2425c2a30281 0xed242ac6eb0a02 0xed623a85250d02 0xf6415282ab04e5) (w 0x1652139c3d107ae 0x3641238093008e 0x12d42f242a58b1e 0xf461d280f28557))))) (q (q (q (q (w 0x14ca1ebc77f0d75 0x1f1c24043d98792 0xcdc2d844818a36 0x16b433b43378746) (w 0x5c43f2451b8766 0x179613886348b5b 0x1aea2ebc5d70ba2 0x1f3c3bf823d095a)) (q (w 0x19ea3e3c5f70bd6 0x52c137818d036a 0x6360b887c68297 0x36406e808f105d) (w 0x5bc0578240836b 0x22641258276815f 0xa742c187cf058e 0x864131884c82df))) (q (q (w 0x42e14e810a8497 0x9be343835f0d45 0x5cc2a0821d0119 0xb040a585470b0a) (w 0x4ac1f2871b0ea2 0x18641e5854d0532 0x152c29087270e5e 0x17ac19a83ab0b06)) (q (w 0x76428f85f70bda 0x9bc374841f0996 0x12e434386bd0dc6 0x1dea046c4d104ca) (w 0x23604686e1097a 0x1d020a5c3770db9 0x17bc27041d98752 0x134434384b10866)))) (q (q (q (w 0xd4c39a421d8d96 0x4f406c84af0b1e 0xb5443484f084df 0x1b9c1b2826f05ee) (w 0x1ffc0b385050dba 0x2840ec821d0dd2 0xa143218255032a 0xbbc36582870dd6)) (q (w 0x1e9437341d98d56 0x1cc42208687043b 0x1bac1548501099e 0x9be260851b0d36) (w 0x1ba425e86e10a26 0x190c30e836706ee 0x4ec36e813d0cba 0x1aac4348115026a))) (q (q (w 0x9ba13bc6cb03b2 0x144c321861d06ce 0x4ec36e813d0cba 0x1b840ec8115026a) (w 0x2152137c6ab097a 0x1cc08f80650c72 0x1bac0df821c8533 0x1b8434381710fd6)) (q (w 0x8761e682a9097a 0x141430e81970531 0x1b7410e873100c6 0x37c2c787350d36) (w 0x1b2c355826f01b2 0x76413b83730752 0x65c0a586e8832f 0x1c242be4197869a)))))) (q (q (q (q (q (w 0x101a10ec5030ffa 0x9be2b781d50b8a 0x9de14e87b308ea 0xa660b8829d03a9) (w 0x6f642088490379 0x5ac09682150c39 0x1b7410c81990382 0x1ba422384d1053a)) (q (w 0x6f626d86e9037a 0x142c0de85e907bd 0x210a10ac6ab09b6 0x1974097809b0f5e) (w 0x6f410a88350c42 0x136c35586dd0a16 0xec45d86e6837b 0x85637484bd0dc2))) (q (q (w 0x284267830b0469 0x1ba40de82150583 0x27c2ca41bd8d56 0x4cc432815501be) (w 0x4b4335421580c6 0x29c0da435383ea 0x984321816f0272 0x219c01788330c2a)) (q (w 0x187410a865d0242 0x1b8c13b817506a6 0x106423a829d0dba 0x1b8437587f30dce) (w 0x210a017c6e9097a 0x33c403817f02ba 0x212406d821503fa 0x8e2067c0a10666)))) (q (q (q (w 0x1cd40ad828d09ca 0x36c067813f020e 0xccc40e884901be 0xbc36180a10582) (w 0x1bac11d86ab0cea 0x1a8c36586e9037a 0x17e4274402f8dd2 0x123432184590236)) (q (w 0x7842ee85af0f16 0x1db438e86110c26 0x1b8420c847506ca 0x1b7428986cb097a) (w 0x14042cb865d0552 0x130434d8675005e 0x1fcc37340cf8dd2 0x5be37480cf819e))) (q (q (w 0x5fe37488bd005d 0xbc03587310dbd 0x5fc373816f0dd6 0x1ae37484bd0dc2) (w 0x6d601786c50569 0x2fc424802903b5 0x41c0da80b90e6a 0x1ac26684c1097a)) (q (w 0x201c08b40298dd2 0x23c31f8642822f 0x36402e88490646 0x1f7431c41b581ba) (w 0x34c30e87db023e 0x6d40bf86e700c6 0x130434d865d0552 0x5bc37580290a26))))) (q (q (q (q (w 0x21c2069c6dd0dd2 0x844129861d01c2 0x6840e682cf05a6 0x34c0aa8595008e) (w 0xaa408b81b5014e 0x1334014865d0a26 0x1b740b786eb00d6 0x1ba4260869b005e)) (q (w 0xaa431f81948053 0x11c06786ea808f 0x4d4321865d0a26 0x130434d80290276) (w 0xa636e86e9005e 0x1e2436f846b00cd 0x12f437087c502c6 0x1ba428080290d0e))) (q (q (w 0xdac0f9871c805f 0x190a023c41b08ea 0x15e2033c13b005e 0x19c355868f0656) (w 0x5c436e80470dce 0x12f437080290d0e 0x13fc0b340478dd2 0x190c0ef88330dce)) (q (w 0x187409e81390d56 0x12f437082a9008e 0xf3401486870dd2 0x1bac37486a30dba) (w 0x19e1b38766808f 0xfaa035c4c10dd1 0x18741d9869100ce 0x1ba409d813d0c86)))) (q (q (q (w 0x16bc0838513022a 0x1ac34d87250c26 0x174a033c6dd008e 0x1a3c3ac861d0272) (w 0x18542c180670d56 0x1ac34d81710e4a 0x1b8408380470a26 0x1a1c36e86e9097a)) (q (w 0x1a8a023c1150052 0x1aac0f78115087e 0x12f43708421026a 0x4cc30e80570dd2) (w 0xa434380470cba 0x7401840478d96 0xc610c80e90e66 0x171401881bf0dbd))) (q (q (w 0x1b9c3b885b70a1e 0x1ecc13b856b0ade 0x1b84035869b02e2 0xa434386e9097a) (w 0x23604686ea80cf 0x19e01486dd00ce 0x1b9c36f81bf0119 0x1b84033841b082a)) (q (w 0x1a1c36e86e9097a 0xa40b340678052 0x1b9c37584ff011b 0x1b72067c6e900ce) (w 0x120c1ac40d38a92 0x814037836d00e2 0x1a5403281830dca 0x9fc14783bf0206)))))))) (q (q (q (q (q (q (q (w 0x17fc1b980df10d2 0xa425e867505de 0x19c04c86e9008e 0x5c43d4406f8dce) (w 0x1ac2d6869a80e3 0x1bc32185d30252 0x1b7437484bd0dc2 0x34c15e80290d0e)) (q (w 0x1f4a037c067019e 0x33e05387350242 0x2643d881290c85 0x11c06e80d9009e) (w 0x7c436e841b00ce 0x1b84343817100de 0x38601486e9097a 0x3841a08117019d))) (q (q (w 0x7c436e8067008e 0x1b84343817100de 0xa434d86e9097a 0x1ba4260869b053a) (w 0x1aac050881a80cf 0x234374406f80ce 0xd840f583b4811b 0x1a041648737091e)) (q (w 0x144c1e380430d36 0x177429283cb078a 0x13842fe86050e5e 0x1aac36e86bd0dc6) (w 0x1bac26880d300ce 0x1a1c20d847500de 0x1ba425e86e10052 0x12dc0ec86de8087)))) (q (q (q (w 0x23428286e70086 0xbbc12a8283038a 0x1ba433a806f0dd6 0x1f42021c0670d56) (w 0x65c042809f054a 0x5e425482950dbe 0xa434384bd0dc2 0x1be3748067008e)) (q (w 0x1a6c22083830dbd 0x1b9c28284c1099e 0x1484397857300de 0x19dc30385fd0c06) (w 0x1b8435e86e304e2 0xa434386dd097a 0x19c3558043008e 0xa543fe406f8dd2))) (q (q (w 0x14040238675005e 0x1bc37584c10d36 0xbe37480670d56 0x2360b8826f02c5) (w 0xcc08884ed01e9 0x3640c981dd0126 0x78412a858704fa 0xb7c16d865d0e6a)) (q (w 0x11d404682950552 0x1a6c206802f0dce 0x140426084cf1026 0x1b8433a806f0dd6) (w 0x11c0148687097a 0x3dc37480670d56 0x53416d402f8086 0x83430e827b00ae))))) (q (q (q (q (w 0x108433a81e1042e 0x1fac375403382e2 0x5c419e80330f16 0xab4098869b0cba) (w 0x19d437387670a0a 0x1a1c36e84bd0dc2 0x19c35580470052 0xce01786430dd2)) (q (w 0xabc37587eb0cb9 0x1aac36e86750f16 0x5c4017864300ce 0x1ba425e86e10d0e) (w 0x15c3e6406f8052 0x4dc03d861d0bc2 0x234154865d0d96 0x1aac36e867508ea))) (q (q (w 0x106c017864300ce 0x1b8434381710066 0x78401486e9097a 0x26c0cb403380de) (w 0x1b7c017864300ce 0xcc28086eb0706 0x11c36e86bd0dc6 0xa434380670d56)) (q (w 0x10c37484bd0dc2 0xddc014c06b0d36 0x1eaa019c6dd005f 0x99437c404382e2) (w 0x18ec13886a6808f 0x13943c3858880cf 0x1a241ca868480d7 0x1ee25a888480df)))) (q (q (q (w 0x201403784bf0d19 0x6c43dd406f8d12 0x12141a284f4819f 0xe407740d380ea) (w 0x9f407940e18f7e 0x6ac16c40e98106 0xb9c240855481e7 0x15e4250878481eb)) (q (w 0xb1c3ca837d0207 0x44610c829d109a 0x18ba08fc6730e51 0x18aa098c62b072a) (w 0x1cbc3954137872a 0x18ca0a6c4750efe 0x841ba4137826e 0x55609886328043))) (q (q (w 0x13820b7c38b0c65 0xa42dd417f8fbe 0x64e36e81838992 0xffa0cbc22f09ed) (w 0xb411a41ab888a 0x6c63ff80a11086 0xa1413c83d1104d 0x1d040a2823305d2)) (q (w 0x51605085590ffe 0xe8c11982870785 0x31c06d84350082 0x1d043ff83390142) (w 0x51417b81b0836b 0x51601987ff036a 0x1ba0d1c1a300dd 0x130c3c8415d82ba)))))) (q (q (q (q (q (w 0x6d61ca865a8363 0x1d1c26541bd8e4a 0xe5434c41bf8962 0x76605080da839b) (w 0x1a92008c7db0021 0x183439241db898e 0x2f406386c883bb 0x7f609e843683e7)) (q (w 0x5c435c814d0bb1 0x1ef2102c475053a 0x21342bd84a50956 0x156c0a2420d858e) (w 0x85625e86d08423 0xc5a10bc17109f9 0x8be43480df0046 0x5140ca81671119))) (q (q (w 0x1bc0b8846e82cf 0x1bbc40181950d9a 0x1a7415484bd0a0a 0x22340a2865f07aa) (w 0x1a6211cc167028a 0x182423b86d1042e 0x1940398389090e 0x1bc43480df022e)) (q (w 0x8e416a818b032a 0x141c25e814506f2 0x8cc1438167090e 0x200c282888c80e7) (w 0x1ce0b3814500e6 0x21a406f869500c9 0x1cc11982d50822 0xedc1f1406582ce)))) (q (q (q (w 0x8cc0b382d50f26 0x130403280730572 0x19410886d880cb 0x19437b81450712) (w 0x1ba032c0a10422 0x1d342bb407380ba 0x45e23a841b0a4a 0xa20a2c3cd0a35)) (q (w 0x59e26484bf0e42 0xa417083890de9 0x127c06e41958992 0x90409a884b014e) (w 0x1b4c32d80b50442 0xf241c485430eea 0x5c410c82e707b2 0x19423a808d0552))) (q (q (w 0x8042ec8368816b 0x15dc0f0827d0efe 0x1d0c17e82df05b6 0xa5415480b50d9a) (w 0x6540038475011a 0x132401480530882 0x133c206806f00ca 0x14e25f81670a02)) (q (w 0x1bbc05ac3890da1 0x12fc01484bd00a6 0x172c27440538992 0x8063a782f8832b) (w 0x139c175820701e5 0x161c0b485f081e7 0x3cc275828b04fa 0x8041ba809f063a))))) (q (q (q (q (w 0x1cc40ca870f077a 0x1c03287f30b2e 0x59c28084c1097e 0x3cc029880881e7) (w 0x130426484bf0052 0x5b40fc80f480a7 0x15402b825f0a96 0x10ac17885c7015a)) (q (w 0x86417e845706de 0x119c0a781710826 0x14fc11540558576 0xc04110884b006e) (w 0x45c3ba85430abe 0xb9c1c483c907b2 0x13440ea82190972 0x1bc20d847502e2))) (q (q (w 0x186c0088288806f 0x2e41d480630cb6 0x26c2ed837301be 0xff4320813b086a) (w 0x111439385af0cee 0x22dc367860d0c26 0x121c03283890792 0x14c22d845908ea)) (q (w 0x3ce25f8028815b 0x1bb2056c4c9015a 0x1d8207ac05308b6 0x5e429284d507a6) (w 0x8b20b3c4750e5e 0x5a625c84e10fbe 0x8bc06f802700f9 0x167432284350136)))) (q (q (q (w 0x157c0b4825504e2 0x5240ac81670bfa 0x1a740d583fd0432 0xa407a84c1088a) (w 0x118423180ad097e 0x194173844d08b2 0x9e02984d10992 0x106424683650c89)) (q (w 0xea41b9809b0c82 0x176426f84dd04e2 0x19402984b90bfa 0x1d1405f865e80fb) (w 0xc5c014805d116e 0xaf4049809f097e 0x197a02ec0530992 0x21a406c83170172))) (q (q (w 0x2b6068859b115a 0x17405683c901e5 0x1f439785250992 0x14c2688475004e) (w 0x2b6263869c80bb 0xf341ea82a90052 0x1cbc0bc852500ba 0x1344264802700fa)) (q (w 0x1a72013c47500a6 0x1764196405d8982 0x7ac164852d0e4e 0xf4c1e785c10efe) (w 0xbf408b840b067e 0x134417386f10d9a 0x1f60b8841b08ea 0x1dc4393817f1101))))))) (q (q (q (q (q (q (w 0xe0429240b98972 0x170430682410aee 0x5c420d84750ad6 0x12fc03e8028817f) (w 0x174058808d0546 0x134403284b90992 0x1bc20d847500a6 0x11342d3407d804e)) (q (w 0x1bc20d83c9006e 0x95416b81e101e6 0x134426480d10172 0x106c23a808d052a) (w 0x1fac39386770b42 0x14c013806f02e2 0x3ca01bc06500fa 0x19410c8037017e))) (q (q (w 0x9c03780530992 0x4440587f4806f 0x19dc34c8641101e 0xf241c4860d0e4e) (w 0xdc25f8029116e 0x9c037841b00fa 0x14c264806508ea 0xe240144027890e)) (q (w 0x1f626484bf006f 0x12f436880b18dde 0x12f40584027804e 0x210a058c02705c2) (w 0x110409d809b1026 0xb8205fc505099e 0x1bb203ec02700fa 0x1f4032869d05e2)))) (q (q (q (w 0x110445e806f0982 0x12fc01482fd099e 0xb8405884c90a0a 0x192c02a40f3804e) (w 0x3cc13880670c8e 0x133c03780290882 0x130445e80bf097e 0x132403282bd0a0a)) (q (w 0x9c170805309b6 0x9c03e86f50162 0x14e0e6869c804f 0x1a9202ac3950c81) (w 0x19e01384c700a6 0x19203ec5d70ac9 0x10d432781150a36 0x37437b86d906ce))) (q (q (w 0x31c0fe80270c46 0x21cc23440b1878a 0x66c1fc8882817f 0x1064037871d03c2) (w 0x2fc38887a508ea 0xaf418c82f90552 0xd9c3c0866700ca 0x9c31186f70db2)) (q (w 0x3ce1e280c703fa 0x1c5441d837107c2 0x1e041a7804b0162 0x9c261870500ce) (w 0xf84079876a8097 0x1c543c0804d06ae 0xd9c21a864f0a36 0x7f431186f70db2))))) (q (q (q (q (w 0x37408a8065078a 0x13ba058c027018e 0x1dca079c4e905aa 0x1c4423a84190a66) (w 0xbe4079845908d6 0x16ca07ac6d906e2 0x199c15483eb02ca 0x9c03286d906ce)) (q (w 0x5ac07a83a902d6 0xc5428d87150162 0x19c03283c50096 0x1c1421a864f022a) (w 0x1b641b387810986 0x9c31180dd0dee 0x1ba025c0c703fa 0xfec0b880b1833e))) (q (q (w 0xcec42b80f507ee 0x1c5441d837101e6 0x21e415483cd0c7e 0x1b641b3804b09b2) (w 0x1c1433386230dee 0x1e0401380650c9e 0x7f421a84c300ce 0x11c2025c0c701ba)) (q (w 0x16bc2bb83eb0762 0x9b42f585f50efe 0xb9400885d10996 0x1a2c0d6824900fa) (w 0xe9c0cf807f00de 0x341fb83fb073e 0x2c173833b10ae 0x19425a8085022a)))) (q (q (q (w 0x1a2c44485be80ff 0x1fc02a40f5881a 0x194042807d01e6 0x15a42bb405581ea) (w 0x63428b877f0212 0x1bc26581710bd6 0xfdc1fd846b033e 0x168203fc0f310ae)) (q (w 0x21142e88271079a 0x12d4042805500fe 0x1be202ac0f500ca 0x11d4046407f8fde) (w 0x11ac0cf86f500de 0x3cc42b83f707f6 0x166c2ce82a900fe 0x19404280d100aa))) (q (q (w 0xe54368405581ea 0x154084c6ef01e7 0x136443c838705f6 0x7f421a84c30f02) (w 0x12c06380dd01b6 0xfaa02ac37100ce 0x1bc1d885910022 0x1afc0b1860b08e2)) (q (w 0x154c03282e70552 0xaf40e48553034e 0x6dc0da80650432 0x1cbc2d782f31046) (w 0x17cc3e785210efe 0x132c2fb85eb0bea 0x3cc03284b50ba2 0xc5403e85d705f2)))))) (q (q (q (q (q (w 0x45e1e280650986 0x1de433b878f0b45 0x19408b824d0f72 0x10d426180670f02) (w 0x21406e811503fa 0xdc402580c701b6 0x21403f411780aa 0x10742ce806501b6)) (q (w 0x31c06e86ef0d9a 0xc2440f41598986 0xfb42db85c50812 0x1efc376856b0ade) (w 0xc4c0b5845908d6 0xc0c1ab834b009a 0x1bd4281846907c2 0x10740ac82a90a46))) (q (q (w 0x34437786cd0b36 0x374261800b0f02 0xf1403284b5018e 0x17ac02c86ce82b3) (w 0xa543df8723072a 0xc4c23584e70d42 0x216c1f541658a06 0x5ac0b280110996)) (q (w 0xd5c1a5824d009a 0xc5445083c30606 0x4540fe84c30016 0xf1403284b501ba) (w 0xe8c07883a902b2 0xc8406384350f02 0x19c0258159022e 0x17441e685e48017)))) (q (q (q (w 0x32026c07d108a 0x1672006c3bd0772 0x3d4006804d00fe 0x2c26c887900aa) (w 0x19c3c080650096 0x21406e84350986 0x2a2005c0c701b6 0x1cda025c3dd07b6)) (q (w 0x1e2026c461075e 0x156070801b8036 0x19e20c842d0e09 0x4e2cf81290025) (w 0x1e609481210c69 0xf601e87d7056d 0x194a03ec11501b1 0x472054c59f0242))) (q (q (w 0x2a425780f19152 0x45406080c50176 0x2ee09286448153 0x27406a80230469) (w 0x167a011c0a9022a 0x26406a803d0fce 0x2a406c403d800e 0x219400940c1822a)) (q (w 0x187c06080910027 0x197c01e8645024a 0xf601180a9022a 0x24403c801304e9) (w 0xf403e80230132 0x26406c40138152 0x4c08c81210c8a 0xe4a009c1150152))))) (q (q (q (q (w 0x4c26385bd0256 0xf626086f68047 0xf409584c10c65 0x1b32009c0130046) (w 0x1f637b80238736 0xcda048c3dd0199 0x103c17f40a98696 0x31622684848183)) (q (w 0x1d2066c2651019 0x4641554075889a 0x3d623d847881ab 0x5a08bc4bb0a55) (w 0x107c3d14017882a 0x47628183128233 0x1ba035c4e700d5 0x8240374125888e))) (q (q (w 0x55e0ab806e8257 0x1ba0acc21300dd 0x110c0374165888a 0x5a621d806e82cf) (w 0x1ba0bfc1ff00dd 0x184037406380c6 0x56e0ad806e80c3 0x1ba0bec17d00dd)) (q (w 0x604037415f82be 0x6560ce806e8303 0x1ba0cdc19b00dd 0x5fc0a3406f8342) (w 0x994440412b8256 0x67626186d082ff 0x67e36d82a9082e 0x67c0d0c4c70d31)))) (q (q (q (w 0x185c139419f8d96 0x105c292852f0552 0x1cbc2f6872708ea 0x1bbc26884cb0bd6) (w 0x12d421682e7072a 0x129c2028386834f 0x148c27b80a7078a 0x17dc3e782a901de)) (q (w 0x132c2f5872f0efe 0x1a9a077c475096a 0x69c38380ef098e 0x2a0d3c19f085a) (w 0x130c0d3400b80e6 0x67c1ca86dd0ab6 0x156c0a5419f8ab6 0x6ae3e586a8834f))) (q (q (w 0x3bc0d6c4c30ddd 0x69c366842d015a 0x676077819c836b 0x9320d0c3950341) (w 0x1aa40d0819d0986 0x18ac44386411066 0x69c0cf81b5072a 0x67e1cc8022833b)) (q (w 0x1f5434e419d833a 0x223c064c0a70192 0x56c41b41a1896a 0x364031813e836b) (w 0x18418341b781b6 0x5a40af87e083d7 0x1b341c8881082bf 0xdcc3cf823282d3)))))))))) (q (q (w 0x1f60b4807c83fb 0x1bdc032819d0cbd 0x1ab403e862f004e 0x131c03f869c82d3) (w 0x21404d83bd0c8a 0x12c193887506e2 0x1bdc03283db07ba 0x1f431786ad004e)) (w 0xff 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,421964425521710937570674693505602948218884),(2,15302025268),(3,163),(4,14631420108),(5,7932969230544890003496),(6,139103053660295),(7,563016481257619518),(8,131951059804241),(9,100609676443681),(11,35062649252999981638787113),(12,4501428928088258117663),(13,1365185175439756402694),(16,13154459781),(17,8120959001),(19,16711688345),(20,117658012811350),(21,108312164221061),(23,117658012622934),(24,7261984144513478249273217291558953),(25,14362550358),(26,34155954888307702126534694),(27,963854440950669385),(29,4612194981814492127285),(30,12281905248),(31,8154023897061282119784),(32,122060220211335),(33,31132238202052501259493408),(34,15436669071),(35,1134959887018074165),(36,67102725648525156399825031),(37,1004420928095117408),(38,309520072839546484621811777613),(41,12214804534),(42,6287700498321574759799280741048341),(44,206716307046501),(46,16710893622),(48,84121834528808),(49,84122371432488),(50,12953264180),(51,1117019159009239113),(52,389300641935207681905832873525591345864708),(53,5132046386948660105942762339450932),(54,1753254225954763819422961832527388271059811970501207703556),(55,1044931881714384936),(56,31132238202052501058166816),(57,84121834545192),(58,277331515718263861816842534956),(60,711654509541597217),(61,93091752515155400356765716),(62,786457),(63,69219231389155732751122496),(64,31133566403653505653219348),(68,37782842865465004040388637),(70,33249297426074484062199849),(72,118211392823431),(74,103365100068916),(75,707149264137011296),(76,86321931657268),(78,84122639835188),(80,10268876852),(81,10537312308),(82,10000310324),(84,1117015317967151224),(86,14429192246),(87,11437229051169969790983),(88,1044926384022028328),(89,1396163716931960863),(90,126450683093079),(92,15385147574501423636533),(93,702614322790277137),(95,1139543211573706816),(96,13208377720165559361615),(98,33853944789819433645621292),(100,93699683809219218705391647),(101,9150553421901131186296),(102,84121028665405),(103,93091568025197764837515309),(105,4259594797532611226069142793327421635126738988),(106,4464580475936642949149),(112,1396149973036736519),(113,544994935452770372),(114,1032478867289171909012273487901),(115,26125523834744543262775689672621798926481331822614),(116,5131989429918645420378743582654611),(118,968376734893375635),(119,532350791068189452387303727135),(120,86871082803233),(121,126451958202465),(122,37783101327077308130410554),(124,8191322730618124664967),(125,940927521757162771095495286813),(126,34155954825241363753639967),(129,1445719808124919863),(130,8449613206687204286623),(132,15436030054),(133,4169428086949677555753),(134,999917328601890950),(135,125904350126132),(136,26296534923593984560594964),(139,1072164286016540534145626316841),(140,4464607518425933602857),(142,76473450484232698465886370),(143,4501514517374651056198),(145,11806208975237504294929),(146,136905372803112),(147,711654512695975969),(149,1085469776657268776),(152,10201538584),(155,136349643186200),(160,51509734935509093791522631834990166022),(161,17614339910880350967769306588158156806),(162,37782510891624570758094877),(163,102266259734690),(165,14362288214),(166,15237519568823499866150),(169,51177428023221085793878941840464576518),(170,16644243480),(171,95118829191208),(172,132504104607784),(173,90718635196456),(174,125905154768936),(175,127008962027560),(176,1139536611417161780),(177,11437445230550093045801),(178,136904835899432),(179,132506789388328),(180,86869002682432),(182,130870057143776410199203876),(183,1116976276981866520),(188,1720443784716410942),(189,257522057164172480027539349524),(190,100617059360808),(191,11363757335096324431892),(192,100616522227752),(193,136903559749718),(194,1035927981531652233),(195,8486502191235196960902),(196,1072091135268264128056886992937),(197,2064508),(198,113945095885355379990126633),(201,16711860310),(202,1044931881714614312),(203,36876406957862187805835326),(204,4612122903329062166566),(205,792724804889280552),(207,991257),(208,532360463876775480768799875103),(209,1044931881580167208),(210,37783064393032572460245033),(211,1753209),(212,1135012671898640540),(213,12885893184),(214,14429241440),(215,869299742987010207),(216,118205621018665),(218,84121565429800),(219,58034269215275157181071400),(221,11437445226701668032534),(222,14094024109782819676215),(223,4612231011163414388767),(224,4706086042368613403800877134135328),(225,1135039063399170237),(228,1052357243690878499665100554287),(229,999917328803684502),(230,100063679094838),(231,128462463042699176935047215),(233,10957829906074121445417),(234,36876296250373396186456102),(235,4464580491880165728294),(236,84122706968628),(237,136353871233078),(238,1873566170972872735),(239,4169428083101386858537),(243,13577312604388730609711),(245,84122706944040),(249,9150553418602596302968),(252,277330607695589446404865884176),(253,10921269719486788083750),(254,14020192097491775029300),(257,9335137994714264248482),(258,34155991790795352218984489),(261,13208377720165559099433),(262,309517653216830649460676886550),(263,37782510923156366763040785),(266,16710942792),(269,83569393983512),(270,9335137974920974434463),(273,4612231010613457305641),(274,1387141674136010772),(280,12617809972),(281,12617678900),(282,11007066164),(283,103365100077108),(293,19647332212729982784610326),(294,1139537162514931817),(295,1139543211641413805),(320,139100906020916),(328,139100905906228),(329,14020088509750731038780),(331,4611978784842451255318),(332,36876296250373396387782697),(335,1441187618040913952),(339,83571004678216),(344,13208422760010325221446),(345,11843318659260942434366),(346,869282149525799048),(347,860288145685758111),(349,3984960646211910934569),(351,4612194981816908169281),(352,140754199715892),(353,279805582186631672750512799761),(358,1396146124611772457),(360,11437445232199360487465),(366,77380144655278989490118816),(369,3800484172986658979881),(370,9335137989766461898914),(371,67),(375,12617719860),(377,11363739315200122454036),(386,126457663250566),(389,15637717140),(391,6973540362734121967669),(395,9798992004),(397,720663361822556307),(398,932334193576419462),(400,118207768846472),(402,563016480854884414),(403,125908712800453),(407,1697908740726382630),(408,14020088513050675093573),(417,15237519568272670400574),(419,933473892936810283072366239785),(422,15369142405),(424,131406069620886),(430,8227792849608137695270),(431,37782732329121247551463465),(443,14362288225),(459,14362091545),(470,77380144848943670346965168),(485,1720442134777831503),(488,995397782834741403),(491,124825428261902436262141993),(495,125354594304052),(505,10201342039),(506,107598678058758090038738980),(515,13208422760010325221414),(520,716156463324733492),(530,1117018059497611305),(538,106113409425558),(540,138553297854620),(542,111225787599515054718165033),(543,257522660409538627833044402184),(548,10201260104),(549,10201333847),(552,4464634542225271103526),(554,84122639843460),(564,140754468872411),(567,34155954856778656981172262),(568,33551491928950896100589612),(571,5903647235698736742416),(581,11806353092076122857501),(584,255046176679795871702692831273),(585,122609372217492),(593,299612925378716573780503093289),(617,968358042658701408),(637,1720435537103675423),(646,84122639843424),(647,3481897),(648,299616552193217522953412321321),(650,1769972931565568044),(652,3318039),(654,995364245246640188),(655,563016480854868028),(656,3547445),(659,15237519568823499931710),(660,51177732271744540592822693277680771078),(662,262470492037476332793191841836),(664,11806208975238779346961),(666,3514655),(667,3547423),(668,299616552193190503005385203729),(669,1657456611449176161),(670,1720442135247331383),(676,689119468974743604),(679,11806353092075787296797),(680,1783483730447679532),(683,1842030525603495980),(684,968380033428299924),(685,991319),(688,419245490366227133614272204014627229769734),(689,12281626696),(691,1157564208629153856),(694,34155954856761063452778527),(698,3252569),(699,108202919607636518030991401),(703,85768417239068),(705,3547457),(706,11363757328498919055401),(708,1139514621251829812),(709,14362288224),(710,15237519568273140015145),(711,824242854582845526),(713,1035947775090065607),(716,125358956986516),(719,80273342496864),(722,138546787393623),(724,1134992872366907445),(726,309516143055693821953406476320),(727,3514721),(728,1117012568181407864),(731,3416421),(732,3137845),(733,117657945514070),(737,3449191),(738,3481959),(740,725163659088871452),(742,725163654659670032),(743,968387732626989209),(744,4464580473187998277652),(746,34155954888307702462160927),(750,3481969),(751,36574286156377732686512160),(753,14020088509750529499165),(755,299616552193046385068060434461),(765,11843278096073809510436),(768,136347495702553),(773,210013231210558),(779,7181353014),(795,111225344864159682825822285),(796,37782510945682611237027871),(812,968358042658701342),(822,11806425149670160670752),(823,309520072249196622269337010231),(824,11437445226701668032543),(827,1711436584387518493),(828,126457864577158),(830,968361341596369043),(831,37783433390982034291671069),(833,126035128889807458127282244),(841,2150175607069564678944540447924268),(842,10268778629),(857,8855464081656862548032),(861,108202698242201285109932073),(863,1720435537305067551),(865,16979828788),(868,1116972980930379896),(874,4612231017761222754396),(889,124523528879920601868279825),(902,139104932995304),(903,16980353230),(907,9150589481488032718968),(908,100063679012918),(909,210015110283326),(911,2353039321721917269672125079879748),(913,3383607),(914,1720443783642275871),(915,3416445),(916,1612350795918647366),(918,16643792921),(919,3383679),(924,12617556020),(925,100062068400182),(926,57126209611331801958563872),(927,262472003526792244406432153644),(928,14765203508),(929,869283249036984350),(930,5645379301272462032926),(932,16912449657),(933,8486529200182671515712),(937,210015110414398),(938,1720442134173589559),(939,1720443783441031223),(940,3468280652822214918176),(941,495449289687171103),(942,125732897317788767427682354),(943,1445689568937689110),(945,869281050014056581),(946,11363464595622852853780),(947,136902150586440),(948,12617670708),(950,1720437186975481918),(951,111225344864159682556985361),(952,3416373),(955,1153060607592603709),(956,1035913684323213340),(957,136353803935830),(958,1711436585461653564),(959,3383655),(961,4612181450124217982998),(964,93997782959210404992327709),(966,1400655222401368096),(968,126451958226985),(970,35061247115800046077214740),(971,2150098845719558045365482201071620),(972,1711436585662906428),(973,16643981337),(974,16644243576),(976,309520072064607569498224345126),(979,940931148534693700615275003949),(980,2398346975799809458208),(982,1139537159830421532),(986,4501428926438655279142),(987,107598936367221066481573956),(988,1135033558257049705),(989,11363716799950899028004),(992,4612122897831168360479),(993,1035927977974374454),(996,74959046177398833338679416),(999,3547447),(1001,19647332212727234408218646),(1004,1860038327513047062),(1005,79172421296209),(1009,1080950779504222263),(1012,1153060609002873020),(1014,11437274089915827929119),(1016,1720442135448969310),(1019,14020088513050138124341),(1020,1010196854899879905402200621122),(1021,1029997548557217048855180664870),(1023,13154590772),(1024,131948912320599),(1028,12214526006),(1034,9298194926832661831741),(1035,1134992872836702269),(1036,131949516365865),(1040,968361891486441620),(1042,1396198901975277621),(1044,108312969494662),(1045,118207567093831),(1046,118203875909655),(1048,138553096110228),(1049,436884901539864605),(1050,563003284097769503),(1051,11007107124),(1052,4501428928088392564768),(1053,1139547059999326328),(1054,74961333834901890245099640),(1055,31133566412661804285370376),(1057,15302033540),(1059,14905446628856040898589),(1063,77380144857966263838302384),(1064,255035295425001063863829135382),(1065,712729),(1068,15237519568273610039358),(1070,106389051217826614702506001),(1071,1153060609002873052),(1072,126457663250569),(1073,125352446599264),(1074,87421443252359),(1077,107598678099293235598630948),(1078,1396151622304153622),(1079,1802373),(1081,1157564208629350464),(1082,1679508),(1084,999917328669024391),(1085,11806353092075787255839),(1086,1139543212447015076),(1087,14093875475599671697463),(1088,11363757332347545362452),(1091,16979828889),(1093,105559626539072),(1094,2031703),(1095,170982179242088),(1097,37783211921949165862780957),(1098,1441187618913443888),(1099,14765236377),(1100,1396151622304178198),(1101,111225344864159680946511889),(1102,9445818463007429746864),(1103,1117020816129425449),(1116,1441187618913255455)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2652806,get4 s2652806 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2652806 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x1dfc39782b109ed 0x11d408985eb052a 0x130c37780450996 0x19425a838705f6) (w 0x9c37b86cd085a 0x5a406186ad026a 0x1d120cec07d0c5e 0x14342c681ff80e6)) (q (w 0x41c26185990dde 0xf141ee83db0186 0x1fc37680590bd6 0x1b342168169033a) (w 0x1f431780270dee 0x2b605686f50d5a 0x143426984930219 0x43603e862f0d2a))) (q (q (w 0x5a603e86950c5d 0x159c3f4825107a1 0xdcc41888430106 0x5a4269859f086a) (w 0x1564056810d063e 0x1ab403e862f0a1a 0x1bb42138058821b 0xc5c01386f705ee)) (q (w 0x1c8c2f583750642 0x197c03280db0192 0x1f4317850d0ab2 0x326366810d0d5a) (w 0x63c0dc805703f1 0x5c17182bb03a6 0x44a02bc171029e 0x44e1c3810d808a)))) (q (q (q (w 0xa8c02b86ed00fe 0x1bc41668163052a 0x1a740568487096a 0x10740638065098e) (w 0x1b3406484c30dde 0x1d0c32f80270dee 0x223c03e862f0d5a 0x31c03284b503fe)) (q (w 0x32426186ef083a 0x18bc01386f70d9a 0x13a202bc6ad00fa 0x213a006c879001a) (w 0x80c00683e106aa 0xc005400d88d6 0x15c15485110017 0x32426186ef083a))) (q (q (w 0x131c34e84b50d9a 0x18bc01386f700ca 0x37a02bc6ad00fa 0x15c2c5407f8a1a) (w 0x1f431780270dee 0x48c30f40578d5a 0x19142e481390542 0x131c2c540ad80ae)) (q (w 0x4e620e81ac8193 0x1e620b4c6cd0b16 0xdcc37c83a9008e 0x17b404d88870e4e) (w 0x5a406a84cb0c8a 0x11e32f8057096a 0x98c2ef416983b2 0x67625a81150b92))))) (q (q (q (q (w 0x26c0d6c07b0c89 0x14840ce80d7010a 0x12d410c84cb0bee 0x32434e829d03b2) (w 0x4e40b4810700ae 0x5a62c581398d9a 0x1cbc3b6882b0a4d 0x134c0d0810e8373)) (q (w 0x6862c580c30cbe 0x10cc20e815f0ddd 0x5a426981a10d9a 0x5a6431815f8b16) (w 0x37c11b81150e79 0x6b20d0c09d02b6 0x1e5a04bc085012e 0x4540ce85df0156))) (q (q (w 0x724053809701ae 0x1b0410c889901c2 0x17cc259829d0de2 0x1dfc2fb85210f9e) (w 0x32434e80590bd6 0x25e02b815f0dda 0x5c41a383c5065d 0x130c37780970342)) (q (w 0x12cc14e8003002a 0x32434e816900b2 0xe02b815f0dda 0xe00184d30271) (w 0x1cfc232833107e1 0x1e9c256821f03a2 0x16dc393886d0486 0x17b41be85830f9e)))) (q (q (q (w 0x164192800f0bee 0x25e26884b3053a 0x1b32001c0030b15 0x1bdc25e86ef0826) (w 0x44405040c98006 0x44608a808500ae 0x99413580990c89 0x37425f86dd0222)) (q (w 0x130434e805701b6 0x15aa088c0030dee 0x15c13288990172 0xcd439f413989a2) (w 0x7a410681e30eb2 0x214414b81710b5a 0x8cc08a815d04aa 0x28414e80df046a))) (q (q (w 0x29c25f86dd0272 0x15c37886c10222 0x130434e84bd0dde 0xc37b80c90dda) (w 0x106438686f48193 0x1b3420684bd0dde 0xc37b80c90df2 0x21f40fd84988193)) (q (w 0x15bc220846b0a1e 0x2340b186ed08e6 0x1b3436e82c10922 0x1a740b88057053a) (w 0x12f437784ff0982 0x150c0c84111897e 0x5c4102814d0622 0x17409cc1f1053a)))))) (q (q (q (q (q (w 0x1bbc366814d8dea 0x32437c811100ae 0x57e00186f7097a 0x1720a6c1110299) (w 0x1bbc02b8343053a 0x29c4364169897a 0xa7429e81b90956 0x5a436e84c70d3a)) (q (w 0x11d402b87230e5e 0x1bda0cec4bd0dde 0x1fa0d0c003097e 0x1a7203fc8650266) (w 0x2c4260815d01fa 0x11bc376816b02ca 0x197c1ea82a10baa 0x68436e82fd00fe))) (q (q (w 0x6742ec889b0c3e 0x12f4377805708ea 0xc0af86f70192 0x13fc09284ce80ff) (w 0x1bd403f86cc8163 0x1bdc37c815f0162 0xc3438f407f8006 0x12dc15f845b0612)) (q (w 0x59436686ed07da 0x121c23a850b099e 0xaf426d84bd0dde 0x2840fe40fd80ae) (w 0x1ba0afc7270172 0x1fec162816b03c2 0x1b74066815f0af6 0x130434e84bf053a)))) (q (q (q (w 0x1bd409284d100ae 0x1bbc1f680c901fa 0x12dc00186f7097a 0x57441b406f80fe) (w 0x2e410c875c81fb 0x1a7414e80cd01fa 0x1bb425f84c10dba 0x1fc268805700de)) (q (w 0xf2037c0030dee 0x1d7c05641258006 0x26406d80df014e 0x5c402b829d0c8a) (w 0x12f437781250d3a 0x26600186f700de 0x29c08a878d0485 0x9ac05080db01be))) (q (q (w 0x15c14e807f0132 0x1bbc092869d02e2 0x1bc00186f7097a 0x1e9c19a80d28133) (w 0x185414985790fee 0x1ed43d087230c0e 0x8640b180170312 0x11d404c82650972)) (q (w 0xa740b8829908fe 0x134403781250d3a 0x1bc436080c900fe 0x1bdc25e86ef00ae) (w 0x56c11b40038006 0x1f4317406f813a 0x15e2001c00300ff 0x9401040998372))))) (q (q (q (q (w 0xbec1ae83868043 0x130c37784a302e2 0xc219802109a6 0xa74366839b0c5e) (w 0x12fc37b84c70d3a 0x57411a402180ae 0x98c2984025800a 0x3ac2fb86450b06)) (q (w 0x1bbc20e80830996 0x1a7414e80470986 0x187c2698057098e 0x167c01284b500c6) (w 0x1434010800300c2 0x1bdc366839b0c5e 0x221c05d4021897e 0xc940f786f9087e))) (q (q (w 0x1cc02d81b10c3e 0xf1426186ef009e 0xa7425f86f70082 0x8400184c70d3a) (w 0x8c317402180ae 0x8625f86f70042 0x57c39184a50479 0x5240c785450a86)) (q (w 0x1d2011c837019a 0x15e43fb87a7066a 0x1ed439186070742 0x8640b181890f42) (w 0x11f401184b904ca 0xa740b881390532 0xc02780570d82 0x1bbc366842109a2)))) (q (q (q (w 0x18bc2c586f7097a 0x1bdc02e802100fa 0xf2011c0210b16 0x1bd2012c0210b16) (w 0x10840a6403d8222 0x1bbc01186f90d9a 0x15c2c586f7097a 0x8e03e862f0042)) (q (w 0x1f4317810b0079 0x12f4377841500ae 0x8436e855b0dee 0x156c37b805d0046) (w 0x25a01ec0210dba 0x1f642a140418852 0x20fc0c8837b06fe 0x12023c171082a))) (q (q (w 0x16c366859f0922 0x11c0f7861f00be 0x10437b84bd0dde 0x1be4012869d053a) (w 0x18bc01183ef007a 0x15c37886c100fa 0x8436e8003009e 0xc031844a800b)) (q (w 0x8e00280210dba 0x1cc030850d1085 0xfbc03f80050006 0x45418d80f0804b) (w 0x143407e82190382 0x1842cf888d02ca 0x94376807f00e6 0x8436e800309a2))))))) (q (q (q (q (q (q (w 0x15c14e8023000a 0x11d40b486f28007 0x2c437a86cd0832 0x8c30f800500ae) (w 0x156c37b84bd0dde 0xc37c80210dba 0x1a74260888c8007 0xe01086dd0006)) (q (w 0x1600f801d05e5 0x4aa00ec3490759 0x7e24b849d113e 0x1c1c35386710cd1) (w 0x1cc03083168043 0xa440ab82308047 0xf60fa876e804b 0xb1c07081b30285))) (q (q (w 0x48414d887b038e 0x5b429440418fda 0x132c2fb85210432 0x1943134047896a) (w 0x8642c2404f8d2e 0x193413185e680af 0xc1202dc4b50cca 0xa9a022c0450092)) (q (w 0x27c18b4049872a 0x18c19080df00bb 0x21d2030c115024e 0x221c31e40738142) (w 0x1d6090811b0d6e 0x1e431e811b0cad 0x1c09a821c80f3 0x113c29e861680fb)))) (q (q (q (w 0x13ec296407f88a6 0x5cc0c7409788e2 0x1cb4319409d80a2 0x2ee25f8887015b) (w 0x1bfc25d879503b5 0x21f2064c71705ea 0x1d940b380cd8292 0x15ec25d87710dfe)) (q (w 0x131c352848b0f2a 0xdcc042812904c6 0xa7415940d38c9e 0xe1c35282fb0916) (w 0x1c140648263098e 0x32c09482630986 0xdc404288330cce 0x34c388886f06e6))) (q (q (w 0x19c36c40c98c9e 0x34c38884c30197 0x2ee05d83a90192 0x98c24581030f29) (w 0x2ee25f80ba8193 0x34e39688970c65 0x1c541d9864f0752 0x193a05dc4bf0176)) (q (w 0xea41d984bf01a6 0x3ae1ee810481a7 0x4a426380430d49 0x1c54443864f04c6) (w 0x34c05d84c30e0a 0x10e25f872d0c66 0x6e205dc4ff10bd 0x34e14e8723104a))))) (q (q (q (q (w 0x5a021c0430005 0x3c625d82bb0eee 0x40e23a82950119 0x217a082c475032d) (w 0x12fc3ce411190e6 0x21bc00584548237 0x49e1d4812586e6 0x4ae02186b50236)) (q (w 0x3ac41e81030089 0x32c38281350122 0xbd426386a50e22 0x32e1e6856c808b) (w 0x20437f80450cce 0x1c1426386a50432 0x24c26182ed062e 0xdcc4378371010a))) (q (q (w 0x10c35a811b0752 0x11637b812b0e22 0x20643983a910bd 0xfb420a817b0d49) (w 0x130c1768705098e 0xea41b98371010a 0x11409380810dfe 0x10c35a811b0e2a)) (q (w 0xecc44b864e8087 0x46c1d486f70086 0x227441d4043897e 0x564088816708d6) (w 0x22022c2bd10e6 0x51a040c3bf0776 0x1c0d74103800e 0x46e00385888223)))) (q (q (q (w 0xb92093c007056d 0x1c101412b800e 0x50e003831c8273 0x1aa08ec0070239) (w 0x1c00f406b800e 0x1e003800c803f 0x1a9439784750d7d 0x130c26385ab0e0a)) (q (w 0x18438883cd07d6 0x1c3c0a185590cce 0x1ad402181250016 0x1e7438886d906ca) (w 0x3ac1b8400d8dee 0x173c1c380438e1e 0xe1408640eb8186 0x11d4046829501d6))) (q (q (w 0x30c09a84c30e0a 0x1e7436c87110862 0x3ae2618704811b 0x1bdc04686670196) (w 0x1582046c1db0e22 0x2742e381e50a42 0x5c10582e303a6 0x8640a784bb0862)) (q (w 0x1b64363870b01d6 0x2340ed86ff0e22 0x3635a864f001a 0x1564046c0930045) (w 0x51204ec0c3056a 0x2c04e866700c2 0x1b641b2864f0f3a 0x1ad438886f70e2a)))))) (q (q (q (q (q (w 0x1a4c3524061801a 0x1343f881790796 0x1b1c3858705098e 0x130c26886d906ca) (w 0x19dc2fe872f0972 0x10c437b87150c9e 0x19dc30285dd087a 0x1bdc36c83650e2a)) (q (w 0x27c1a6404d8c9e 0x340268060813f 0x15e4245400d8e22 0x1c140ed826301a6) (w 0x1b64006864f00ce 0x3626186f70e22 0x1a2026c5750aa1 0x16dc29a83f502a2))) (q (q (w 0x188c122856b0ae2 0x29c0cd813d02d6 0x7ac176802d01be 0x210c1ba80150d2a) (w 0xaa40a184bb0826 0x199c41d86ff079a 0x2c03e8125008a 0x193c363870b02b2)) (q (w 0x86435a86d9001a 0x1f43ce40158f3a 0xdc417a86fe805b 0x32022c3bd01e2) (w 0x2a424e402d805a 0x742748351070e 0x27c09c846b03e6 0xaa40b187890dfe)))) (q (q (q (w 0x1142d8802d0cce 0x193c43980bf002a 0x1a9437b86b5001a 0x218200ac79d0e0a) (w 0xdcc06b883d0872 0x1bfc042809f10ea 0x4d404e80171102 0x1cbc39286670186)) (q (w 0x19dc30385fd0a42 0x5438a84b904e2 0x1bdc35a864f0f3a 0x131c26187050d4a) (w 0x1dc40668224802b 0x5e131848b0af6 0x864043808b0001 0x1bfc0b380168003))) (q (q (w 0x1c8c3b8800102a6 0x15e42bd817702ea 0x20cc14e848b0f52 0x344363870b06f2) (w 0x864131800d0f3a 0x222006c64f0252 0x3200bc1290e16 0x98c00b871500e2)) (q (w 0x5432781290432 0x130c0ed87050dee 0x3640478022801b 0x8c3b1401581ba) (w 0x4ec00a80bd03e6 0x5e35a879d001a 0x1c543e085590ccd 0x1a940b888870136))))) (q (q (q (q (w 0x5c10c8705098e 0x1e7400684c70d4a 0x4bc41040178d6a 0x26c38a88350cce) (w 0x5c006879d110e 0x217404b400d8dee 0x11f439785af0c16 0x48c3ad85790b02)) (q (w 0xa841e6812103de 0x12fc261800c802f 0x7604c82ca801b 0xb60ca81850345) (w 0x1ba2022c1a50e0d 0x19e0068061911a 0x93c095811105b9 0x19bc1f3883880d3))) (q (q (w 0x1c625c826509a2 0x1f2202ec09300b9 0xe2430d405f80be 0x16ea03ec61d0c3e) (w 0xc006808787e6 0x22e26086988113 0x4cc03e82c3053a 0x98c41983c90cb6)) (q (w 0xe2436886d70d52 0xc2bf8027022a 0x12f400680890052 0x3401b407d80ce) (w 0x2141618476806f 0x4a413180c9053a 0x20cc00680290792 0xdc36886d70116)))) (q (q (q (w 0xa42bf80271116 0xc03384bd001a 0x18b201bc07d0112 0xe24001407d8052) (w 0x9c0c984490326 0x23e44586ac8113 0x3403381930112 0x19c42981928113)) (q (w 0x221c3154093801a 0x64c1c48093006e 0x1694006800300ce 0x3403381930006) (w 0xee01d808a806f 0x9e31580270d51 0xec36840978712 0x19c25e80970712))) (q (q (w 0x24c001803700fa 0x200403e4037801a 0x24c01b800d0006 0xee10a8066806f) (w 0xdc03383c10175 0x1b6a04cc6cf0c82 0x9c03340bb8162 0x12f402240bf8126)) (q (w 0xd7c01b848700ce 0x2ea022c4db017e 0xdc03380030712 0x1c4006809300fa) (w 0xc1e48089053a 0x22c006809300fa 0x1f403380030712 0x1b6a01bc00d0126)))))))) (q (q (q (q (q (q (q (w 0x15e4018854f0132 0x1dc42db850f0b8a 0x58c2b5856f0e46 0x1f41c480370076) (w 0x22414e800d0126 0x24c03e83890116 0x22a018c067001a 0x19c1c48031008a)) (q (w 0xdc006809300fa 0xe54001400d8006 0x225201bc00d0063 0x98400684b5019e) (w 0x5fc02a87ba8077 0x12d414e889901f6 0x1fe2022c265001a 0x67c0064055875e))) (q (q (w 0x19c01b862a80cf 0x6ec416857680cf 0x1d8c18b40718b1a 0x5405e80c70046) (w 0x354000807a802b 0x148403380d105ce 0x1f3c14e80e10432 0x3425a84cb0bee)) (q (w 0x5600a806680f7 0x21404d85a90ba1 0x372042c067001a 0x22603380d9011a) (w 0x8a2020c0410005 0x3425a82270036 0xdda00dc06701a2 0x23600680030986)))) (q (q (q (w 0x15e401c87230001 0x153c12587a90f2a 0x12d409482631066 0x86403380d105ce) (w 0x32000c29d001a 0xe5435440398ab6 0x190409d80148127 0x19c006839506ee)) (q (w 0x2660d3800c802b 0x8a01cc0390295 0x194409780d70cfa 0x1ec03380850cd2) (w 0x1f3c44c80a706f2 0x26425a84cb0bee 0x24c0064023801a 0x3440228698810b))) (q (q (w 0x1c9c2fb85210f9e 0x1fc1ca80670bda 0x132c2f5872f010a 0x3404c8379096a) (w 0x8c44386408137 0xde403d809b072a 0x264033800d010a 0x16c23586468047)) (q (w 0x38c36d888709de 0xd8c1f583a9066a 0x1454002855d03ee 0x2ac0e7806d08e2) (w 0x3bc43d83cd0d7e 0x8c08380750082 0x182c00d825504ae 0x1ec01d889901c2))))) (q (q (q (q (w 0x17cc1738219053a 0x148429b87cf0b06 0x19c2fa85af0bee 0x1cbc042807f072a) (w 0xde425a84cb0bd6 0x1a6404d800d0132 0x16001800d072a 0x1de4011c8870db5)) (q (w 0x10740468067001a 0x1eb4383403b801a 0xde4000803a8083 0x19c00080410132) (w 0x1404c8379011a 0x1f0c002403b8006 0xee01d808d001a 0x16e358841d0d51))) (q (q (w 0x1401d800d011a 0x1d4c2dc801a8077 0x9940bb84030f06 0x4079829d0432) (w 0x23404c83790332 0xc01d8005001a 0x14006808d0f86 0x14046800d00b6)) (q (w 0x1fa4271811c800b 0x20c4193835b0022 0xf441d283eb04a2 0x210c1ba80830752) (w 0xc5c031811506e6 0x7ac06d8089086a 0xaa41e6823f014e 0x2c02e809d0432)))) (q (q (q (w 0x196a005c0670132 0x16bc04e800b0062 0x132c2fb85f50f9e 0x19c0028099096a) (w 0x9343dc400b801a 0x14046800d0016 0x196c05c81dc8017 0xe5400a809d04e2)) (q (w 0x1404c800b09a2 0x14c001800d00ce 0x1604c84c7001a 0xb44022807b0081) (w 0x14843e7806701a2 0x1fc2f687270bee 0x12d426585eb0e5e 0x7340068379000a))) (q (q (w 0x130c0068093001a 0x392005c4c70006 0x2ac0a084d704ba 0xaa4057823f008e) (w 0x1f3c2f682e70432 0x1425a84cb0bee 0x8c3204011801a 0x1b3434c8001034a)) (q (w 0x10bc219837900ce 0x2c002800d083e 0x2c21986a9098e 0x197a000c005001a) (w 0x14377869d0ce2 0x4600886488017 0x58c08b82a90cc1 0x16dc2fb87cf000a)))))) (q (q (q (q (q (w 0x562f5877f0bda 0x1dfc2fb87cf00e1 0x1425a84cb0bd6 0x1fa200dc475001a) (w 0x27c02e831701d2 0x6ec00a80a7000e 0x221c2fb87cf000a 0x4281846900ce)) (q (w 0x198c3808010800f 0x132c0338887000e 0x1f3c010800d096a 0x1425a84cb0bee) (w 0x1d240064007801a 0xdcc1878068802b 0x140c0338135001a 0x444236811c8047))) (q (q (w 0x173c1ee85930226 0x11a401183bd0e1e 0x4d406180150a06 0x1e003800100ce) (w 0x132c2f5872f0379 0x1f3c005800d096a 0x3425a84cb0bee 0xca40624015800e)) (q (w 0xf6c02a80090daa 0xa8c089855707ba 0x45c1e58451052a 0xb9c25a817102c6) (w 0x1cbc3bf85ed0b6e 0x148400680570bd6 0x17dc3e78005059a 0x19c09a80c309a2)))) (q (q (q (w 0x2600681090002 0xca41b880c5007d 0xf6c02586ed064e 0xa54151811307ba) (w 0x16dc25a8163022e 0x15c2f5877f0bda 0x141668521001a 0x4d406185f70f9e)) (q (w 0x8e004800100ce 0x5424380090dde 0x3425a84cb000e 0x58c00d87e2800f) (w 0x12d426585f70f9e 0x198a004c00d000a 0x14ec44380090022 0x1f3c03380210016))) (q (q (w 0x132c2f985dd0bee 0x1c0068005096a 0x44c1ee80428023 0x6c14a86fd0e26) (w 0x17dc3e78163022e 0x17ac3bf85ed0b6e 0x3400284b50996 0x403381350186)) (q (w 0x1c00680110212 0x198c392800a8003 0x1c2f5872f0012 0x12d426585f70f9e) (w 0x8a003c001001a 0x3425a84cb0036 0x2401b86d08013 0x1a62000c001000e))))) (q (q (q (q (w 0x131c2618001006e 0xe4002800d0362 0x59c43e4001801a 0xd1a002c00102ba) (w 0xf340eb4007878a 0x128c17d85cf0cb6 0x1a64368829d02e2 0x40c587410e1e)) (q (w 0x24c3c883950013 0x19426180050017 0x3f2002c0010316 0x14001400d8002) (w 0x4032800a800b 0x1bbc23a81188017 0x2c356869d0dea 0x130c0068065000a))) (q (q (w 0x21ea002c4c70002 0xdb424d81e10bf6 0x5c0a4830b0c46 0x9541338259046e) (w 0x5c438583cd0eb2 0x409486d90842 0x10fc02880b68017 0xc2c24d81e10fa6)) (q (w 0x95442382370a32 0x414e842102e2 0x12b41eb85788023 0x71400887a90916) (w 0x1b2403b80ed0206 0x20f404882fb0cf2 0xb9c094800b0cce 0x10840b8870b06f2)))) (q (q (q (w 0x58435a87050db2 0x193c0f986a506a2 0x284068846b097e 0xea4443807300ca) (w 0x1d0438784c3001a 0x72005c001021e 0x2c38881f1053a 0x221c32781290d4a)) (q (w 0x108437b80650d6a 0x130c382800d0db2 0x425f810f03e6 0x160c58005098e) (w 0x2e002855b0065 0x1b64008c4ff0581 0x4200ac3890002 0x77c36840118002))) (q (q (w 0x5e1e483890dae 0x5c00dc4c10e75 0x3400a888d097a 0xa404780030052) (w 0x1940c580050016 0x67c09880058002 0x1425f86328017 0x1bdc25f872d0016)) (q (w 0x1e7200ac00b097e 0x64a005c00b000a 0x2c00180050436 0x540c98853002a) (w 0x20dc09b40058016 0x18b2005c00102ba 0x2c31740158066 0x25418b400b801a))))))) (q (q (q (q (q (q (w 0xf3412a85cd01f2 0xc9428f8539078a 0x12c433f85490142 0x61a00bc00109a2) (w 0x3e432c84970986 0x11cc22c85cd0616 0x14e400b83c5079a 0x6c4192800f0daa)) (q (w 0x28426884b10cfe 0x40028549021e 0x4b402f8622802f 0x3fc2d680d70106) (w 0x28411b82550202 0x7600085490e82 0x8613581290b59 0xfec24b80a90395))) (q (q (w 0x193c040801d0616 0x10840ea84730042 0x7cc261870502e2 0xa7405084d10db2) (w 0x152408787ff0e82 0xa7400b8001000a 0xd1c07a8702802f 0xf141e3825b0986)) (q (w 0xc9400786d50a3e 0xb9c25888190996 0x40028549053a 0x3ac23a8298801f) (w 0x3c36c87110862 0xbc00284d1002e 0x1426d85090016 0x3c04986b4801f)))) (q (q (q (w 0xf141a386ee801f 0xa743c883250996 0x1426186f70962 0x1ab4007800b0dba) (w 0x2e0aa888d001e 0x3e00080650261 0x5e000806502dd 0x2c032800f0c65)) (q (w 0x3e0cf800b8002 0x2e007879b0015 0x189a007c3b30041 0x18aa006c4c7001a) (w 0xe3c000815d106e 0x1a62006c00d002a 0x5600580310ac6 0x7600a800b0e31))) (q (q (w 0x1d043c882550a39 0x4262800505de 0x74006838f0c56 0x360cf80150016) (w 0x2c35284c700c1 0xf3400c400b801a 0x5625f800a801b 0x6600584c900fa)) (q (w 0x6a40e184950059 0x10041ff80a305ea 0x59411884cf046a 0x12f400284db02ba) (w 0x1b7200ec0010016 0x5600c8015072e 0x11da00cc2bd0039 0xe24059862b0b9a))))) (q (q (q (q (w 0x3dc05180b502e2 0x18543e7820f097a 0x190200ec00110fe 0x122a007c389001e) (w 0x740078649102a 0x136c43f86150b06 0x214c001800f897a 0x54002800b0032)) (q (w 0x144048014800b 0x1404b8014800b 0xc00a838d0016 0x14260800a800b) (w 0x132c0038324800b 0x8f2003c29d083e 0x2e255840709e6 0x8ca00ac0010469))) (q (q (w 0x405140198002 0x8600080a4803b 0x1ffa011c0010501 0x408d40298002) (w 0xbe0008738805b 0x1d02019c001106d 0x436140378002 0xee00083de8073)) (q (w 0x1da201fc0010a91 0x420840418002 0x11600080a08087 0x192023c00100d5) (w 0x40ad404b8002 0x4e000801280a3 0xbba029c0010581 0x403740558002)))) (q (q (q (w 0x96000802480af 0x13a02dc0010369 0x20b40c640018002 0x2c39784f90486) (w 0x1dfc2fb87cf02e2 0xdb400f400b8bd6 0x1394273813f0906 0x15c06f802d0046)) (q (w 0x1c3c02288430d2a 0x4fa00fc005006e 0x1a5402380df06da 0x7c421889f0032) (w 0x1402280370e1e 0x1c2c026839c8033 0x18542c1829f0446 0x3438d826904b6))) (q (q (w 0x134409082a1079a 0x199c25b8006803f 0x1e00286610caa 0x18e41f6830d0d75) (w 0x183c35286ff0b86 0x7c38d82230842 0x1c09082a1079a 0x2c02c4007800a)) (q (w 0x1ad432b874b0552 0x1c00286af0002 0x198c21481be8003 0x437d869f0e0a) (w 0x6ac35a4001800a 0x205c1ca864e800f 0x2e268800d04d6 0x1a5402b810101bd)))))) (q (q (q (q (q (w 0x1401b80451086 0x18d42598892801b 0x2c33086550cce 0x2e00280370752) (w 0x2a00fc4b70bc5 0x130c000400b80f2 0x8e01b83a9001a 0x62c011800b000d)) (q (w 0x221c2618018800f 0x1b5a003c137000e 0x1e00387110062 0x1c005c37700f9) (w 0xe6435a40078006 0xc39680068033 0x30c0158842800f 0x8e00280450052))) (q (q (w 0x8c319402b8092 0x1c396800b0056 0xbc18b40078006 0x14400a400b8082) (w 0x131c00340218042 0x604016800a800f 0x94093824702fa 0xc003877a8017)) (q (w 0x2f44148032800f 0xa402281b7018e 0x22006c00d0046 0x109401b83a90002) (w 0x12400684c3000a 0xe540248023000e 0x343194001833e 0x2408580ea8013)))) (q (q (q (w 0x180400286ff0d4a 0xc3bd80070002 0xfac24487b68003 0xf3435f82a909f2) (w 0x14357865700f2 0x16bc0c588870046 0x17d42db86830e5e 0xea435785ed0bd6)) (q (w 0x18a401482ed006e 0x1ab434b8059000a 0x1abc25984870d66 0x1aac00c80050d6a) (w 0x600380010d5a 0x163c0054009898e 0x22e402d818b0cba 0x15412a866d0efa))) (q (q (w 0x17dc2c180130c5a 0x108c02c85ed0e4e 0x1ba40cf80050dbe 0x1c00080090d56) (w 0x402580488003 0x12c05640078006 0x600386f70002 0x60c0004007897e)) (q (w 0x210a000c003000e 0x22340004007803a 0xe2405886d68013 0x2e00080090316) (w 0x1e0028021000d 0x361d9803f0c49 0x14318801f0c49 0x1d5c30687270076))))) (q (q (q (q (w 0x3401080010792 0xe240138005000e 0x214c00580090002 0x6c00040078002) (w 0x18aa003c0070012 0x62c1c486d70022 0x442980090002 0xe24007808a8017)) (q (w 0x2c00480070002 0x4445800110a6 0x44298016800f 0xe243b3400b800e) (w 0x1e003800b0002 0x52002c0050d9d 0x21642da886b0292 0x21c25e86d1008a))) (q (q (w 0x196a005c38906f2 0x1904006c04301ce 0xfa40f686d30fb6 0x304247863706fe) (w 0xf2423a811f020a 0x11436881e70712 0x21c01c8389097a 0x184429b85c30bba)) (q (w 0x12843aa86150c1e 0xb9c1e483790016 0x3430d400b853a 0x170c060872906fe) (w 0x1854307803d0a6e 0x21643b681750bb2 0xb9c1e48475006a 0x1b44094829d0712)))) (q (q (w 0xe2425e80450c82 0x117422f80870072 0x23c1bc800b089a 0xe240028215081e) (w 0x62c00080070012 0x1600480010036 0xe341c480530c55 0x136c28580090002)) (w 0x160038487000a 0x1402583f30001 0x6 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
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
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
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
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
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
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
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
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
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
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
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
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2652806 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1216,(R (R Z2591 u113 113) u122 122),Z3875⟩,⟨(R u65 Z443 65),Z1533,Z2829,Z4012⟩,⟨Z713,Z1785,Z3303,Z4148⟩,⟨Z970,Z2188,Z3618,Z970⟩⟩,⟨⟨(R u65 Z63 65),(R u57 Z1251 57),Z2657,Z3914⟩,⟨(R u106 Z501 106),(R u63 Z1563 63),(R u57 Z2915 57),Z4059⟩,⟨Z787,(R u101 Z1896 101),Z3339,Z787⟩,⟨(R Z1040 u92 92),(R u37 Z2278 37),Z3729,(R Z1040 u92 92)⟩⟩,⟨⟨(R u65 Z118 65),(R (R Z1365 u28 28) u59 59),Z2684,(R Z3949 u100 100)⟩,⟨Z544,Z1614,(R u123 (R u121 Z3029 121) 123),(R Z4085 u112 112)⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1961 37),Z3505,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u85 Z1109 85),(R u106 Z2374 106),Z3786,(R u85 Z1109 85)⟩⟩,⟨⟨Z181,Z1511,Z2767,Z3973⟩,⟨Z618,(R Z1658 u92 92),(R Z3181 u64 64),Z4126⟩,⟨Z927,Z2025,Z3564,Z927⟩,⟨Z1182,(R (R Z2432 u112 112) u127 127),Z3832,Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1221,(R Z2618 u59 59),Z3880⟩,⟨Z471,Z1540,Z2862,(R Z4025 u112 112)⟩,⟨Z743,(R u44 Z1820 44),(R (R Z3313 u112 112) u127 127),Z4154⟩,⟨Z990,(R u44 Z2228 44),Z3635,Z990⟩⟩,⟨⟨(R u65 Z69 65),(R Z1311 u28 28),Z2662,Z3925⟩,⟨Z518,(R u63 Z1572 63),(R u57 Z2924 57),(R Z4067 u100 100)⟩,⟨Z793,Z1905,Z3412,Z793⟩,⟨(R u85 Z1060 85),Z2329,Z3756,(R u85 Z1060 85)⟩⟩,⟨⟨(R u65 Z129 65),Z1447,(R Z2696 u100 100),Z3954⟩,⟨Z548,(R Z1630 u64 64),Z3052,Z4098⟩,⟨Z883,(R u101 Z1985 101),Z3512,Z883⟩,⟨(R u21 Z1131 21),(R u63 Z2388 63),Z3793,(R u21 Z1131 21)⟩⟩,⟨⟨Z305,Z1515,Z2776,Z3979⟩,⟨(R Z643 u5 5),(R u101 (R u65 Z1692 65) 101),(R (R Z3205 u122 122) u125 125),Z4130⟩,⟨Z934,Z2030,Z3572,Z934⟩,⟨Z1193,(R u44 Z2453 44),Z3854,Z1193⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1225,Z2649,Z3884⟩,⟨Z488,Z1544,(R Z2884 u64 64),Z4040⟩,⟨Z771,(R u44 Z1836 44),Z3321,Z4162⟩,⟨(R Z1014 u28 28),(R u44 Z2232 44),Z3663,(R Z1014 u28 28)⟩⟩,⟨⟨(R u1 Z92 1),(R (R (R Z1336 u89 89) u92 92) u122 122),Z2666,Z3932⟩,⟨Z530,Z1584,(R u57 Z2947 57),Z4072⟩,⟨Z806,(R u37 Z1910 37),Z3445,Z806⟩,⟨(R u21 Z1077 21),Z2344,Z3763,(R u21 Z1077 21)⟩⟩,⟨⟨Z151,(R u85 Z1481 85),(R u37 (R u21 Z2719 21) 37),Z3959⟩,⟨Z565,Z1646,(R u63 (R u57 Z3106 57) 63),(R Z4107 u100 100)⟩,⟨Z901,(R u101 Z1996 101),Z3521,Z901⟩,⟨(R u21 Z1142 21),(R u63 Z2398 63),Z3818,(R u21 Z1142 21)⟩⟩,⟨⟨Z336,Z1519,Z2803,(R Z3994 u100 100)⟩,⟨(R Z666 u69 69),Z1728,(R Z3210 u122 122),(R Z4135 u112 112)⟩,⟨Z945,(R (R (R u106 (R Z2164 u105 105) 106) u108 108) u122 122),Z3578,Z945⟩,⟨Z1200,Z2562,Z3861,Z1200⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u57 Z1239 57),Z2653,Z3897⟩,⟨Z497,(R u63 Z1557 63),Z2907,(R Z4053 u100 100)⟩,⟨Z780,(R u101 Z1891 101),Z3326,Z780⟩,⟨Z1031,(R u44 Z2242 44),Z3716,Z1031⟩⟩,⟨⟨(R u1 Z102 1),(R (R Z1340 u92 92) u122 122),Z2673,Z3944⟩,⟨Z539,Z1596,(R u57 Z2953 57),(R Z4079 u100 100)⟩,⟨Z814,(R u101 Z1936 101),Z3488,Z814⟩,⟨(R u21 Z1085 21),(R u106 Z2361 106),Z3778,(R u21 Z1085 21)⟩⟩,⟨⟨Z163,Z1503,Z2753,Z3968⟩,⟨(R (R Z614 u92 92) u108 108),(R Z1654 u92 92),(R u57 Z3124 57),(R Z4111 u100 100)⟩,⟨Z922,Z2009,Z3540,Z922⟩,⟨Z1154,Z2404,Z3826,Z1154⟩⟩,⟨⟨(R u1 Z408 1),Z1527,(R u63 Z2814 63),(R Z4000 u112 112)⟩,⟨Z678,(R Z1761 u100 100),(R (R u63 (R Z3234 u59 59) 63) u64 64),(R Z4139 u112 112)⟩,⟨Z957,Z2170,Z3614,Z957⟩,⟨Z1206,Z2583,Z3866,Z1206⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1217,Z2601,Z3876⟩,⟨(R (R Z455 u89 89) u105 105),Z1537,Z2842,Z4018⟩,⟨Z717,Z1809,Z3305,Z4150⟩,⟨Z985,(R Z2196 u59 59),Z3619,Z985⟩⟩,⟨⟨(R u65 Z64 65),Z1288,Z2658,Z3915⟩,⟨(R u106 Z504 106),(R u63 Z1566 63),(R u57 Z2916 57),Z4061⟩,⟨Z789,(R u101 Z1898 101),Z3341,Z789⟩,⟨(R Z1041 u92 92),(R u101 Z2304 101),Z3732,(R Z1041 u92 92)⟩⟩,⟨⟨(R u65 Z126 65),(R (R Z1366 u28 28) u59 59),Z2686,Z3951⟩,⟨Z545,(R Z1627 u28 28),(R u123 (R u121 Z3039 121) 123),(R Z4086 u112 112)⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1970 37),Z3508,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u85 Z1111 85),(R Z2379 u112 112),Z3787,(R u85 Z1111 85)⟩⟩,⟨⟨Z184,Z1512,Z2768,Z3974⟩,⟨Z619,(R u37 (R u1 Z1666 1) 37),Z3198,Z4127⟩,⟨Z929,Z2026,Z3566,Z929⟩,⟨Z1187,(R (R Z2433 u112 112) u127 127),Z3833,Z1187⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1222,(R Z2619 u59 59),Z3881⟩,⟨Z476,Z1541,Z2863,Z4027⟩,⟨Z747,Z1822,(R (R Z3314 u112 112) u127 127),Z4156⟩,⟨Z993,(R u44 Z2229 44),Z3639,Z993⟩⟩,⟨⟨(R u65 Z70 65),(R Z1312 u28 28),Z2663,(R Z3928 u100 100)⟩,⟨Z524,(R u63 Z1573 63),(R u57 Z2925 57),Z4069⟩,⟨Z796,(R u37 Z1906 37),Z3427,Z796⟩,⟨(R u85 Z1062 85),Z2332,Z3758,(R u85 Z1062 85)⟩⟩,⟨⟨(R u65 Z130 65),(R u21 Z1449 21),(R Z2697 u100 100),Z3955⟩,⟨Z551,(R (R Z1631 u28 28) u64 64),(R (R (R Z3074 u28 28) u59 59) u64 64),(R Z4104 u100 100)⟩,⟨Z894,(R u101 Z1986 101),Z3515,Z894⟩,⟨(R u21 Z1132 21),(R u63 Z2390 63),Z3797,(R u21 Z1132 21)⟩⟩,⟨⟨Z308,Z1516,Z2790,Z3984⟩,⟨Z645,(R u101 (R u65 Z1698 65) 101),(R (R Z3206 u122 122) u125 125),Z4131⟩,⟨Z936,Z2031,Z3574,Z936⟩,⟨Z1195,(R Z2459 u64 64),Z3858,Z1195⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1226,Z2650,Z3885⟩,⟨(R u106 Z489 106),Z1550,(R Z2885 u64 64),(R Z4041 u112 112)⟩,⟨Z775,(R u37 (R Z1888 u5 5) 37),Z3322,Z4163⟩,⟨(R Z1015 u28 28),(R u44 Z2233 44),Z3665,(R Z1015 u28 28)⟩⟩,⟨⟨(R u1 Z99 1),(R (R (R Z1337 u89 89) u92 92) u122 122),Z2667,Z3937⟩,⟨Z531,Z1585,(R u57 Z2948 57),Z4075⟩,⟨Z808,(R u37 Z1911 37),Z3460,Z808⟩,⟨(R u21 Z1078 21),Z2345,Z3764,(R u21 Z1078 21)⟩⟩,⟨⟨Z153,(R (R Z1496 u89 89) u125 125),(R u37 (R u21 Z2720 21) 37),Z3962⟩,⟨Z593,Z1647,(R u57 Z3111 57),(R Z4108 u100 100)⟩,⟨Z903,(R u101 Z1997 101),Z3522,Z903⟩,⟨(R u21 Z1143 21),(R u63 Z2399 63),Z3820,(R u21 Z1143 21)⟩⟩,⟨⟨Z353,Z1520,Z2806,Z3997⟩,⟨(R Z668 u69 69),(R Z1734 u42 42),(R u63 Z3226 63),(R Z4136 u112 112)⟩,⟨Z946,(R (R (R u106 (R Z2166 u105 105) 106) u108 108) u122 122),Z3579,Z946⟩,⟨Z1201,Z2563,Z3862,Z1201⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u57 Z1242 57),Z2654,(R Z3906 u100 100)⟩,⟨(R u106 Z498 106),Z1559,Z2908,Z4055⟩,⟨Z781,(R u101 Z1892 101),Z3327,Z781⟩,⟨(R Z1036 u92 92),(R u44 Z2243 44),Z3725,(R Z1036 u92 92)⟩⟩,⟨⟨(R u1 Z103 1),Z1341,Z2677,Z3945⟩,⟨Z541,(R Z1605 u127 127),(R u57 Z2955 57),(R Z4080 u100 100)⟩,⟨Z815,(R u101 Z1937 101),Z3489,Z815⟩,⟨(R u85 Z1103 85),(R u106 Z2362 106),Z3780,(R u85 Z1103 85)⟩⟩,⟨⟨Z172,Z1504,Z2764,(R Z3969 u100 100)⟩,⟨(R (R Z615 u92 92) u108 108),(R Z1655 u92 92),Z3158,(R Z4112 u100 100)⟩,⟨Z923,Z2011,Z3545,Z923⟩,⟨(R u85 Z1156 85),Z2421,Z3827,(R u85 Z1156 85)⟩⟩,⟨⟨(R u1 Z411 1),Z1529,(R u63 Z2815 63),Z4004⟩,⟨Z684,Z1765,(R (R u63 (R Z3236 u59 59) 63) u64 64),Z4141⟩,⟨Z959,(R u44 Z2175 44),Z3615,Z959⟩,⟨Z1213,Z2586,Z3868,Z1213⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1218,(R Z2615 u59 59),Z3877⟩,⟨Z459,Z1538,(R Z2858 u127 127),(R Z4022 u100 100)⟩,⟨Z718,(R Z1814 u100 100),Z3308,Z4151⟩,⟨Z988,(R u123 Z2213 123),Z3620,Z988⟩⟩,⟨⟨(R u65 Z65 65),(R Z1309 u28 28),Z2660,Z3918⟩,⟨(R u106 Z505 106),(R u63 Z1569 63),(R u57 Z2918 57),Z4062⟩,⟨Z791,(R u101 Z1901 101),Z3351,Z791⟩,⟨(R u21 Z1044 21),(R u101 Z2311 101),Z3742,(R u21 Z1044 21)⟩⟩,⟨⟨(R u65 Z127 65),(R Z1367 u59 59),Z2688,(R Z3952 u112 112)⟩,⟨Z546,(R (R Z1628 u28 28) u64 64),(R u123 (R u121 Z3040 121) 123),Z4090⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 Z1972 37),Z3509,(R u85 (R u65 Z862 65) 85)⟩,⟨Z1129,Z2382,Z3789,Z1129⟩⟩,⟨⟨(R Z190 u100 100),Z1513,Z2770,Z3977⟩,⟨Z621,(R u37 (R u1 Z1677 1) 37),Z3200,Z4128⟩,⟨Z930,Z2028,Z3568,Z930⟩,⟨Z1189,Z2439,Z3835,Z1189⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1223,Z2647,Z3882⟩,⟨(R Z481 u42 42),Z1542,(R Z2880 u64 64),Z4031⟩,⟨Z748,(R u44 Z1823 44),Z3317,Z4157⟩,⟨(R Z1011 u28 28),(R u44 Z2230 44),Z3641,(R Z1011 u28 28)⟩⟩,⟨⟨(R u65 Z71 65),Z1313,Z2664,Z3930⟩,⟨Z528,Z1580,(R u57 Z2927 57),(R Z4070 u112 112)⟩,⟨Z797,(R u37 Z1907 37),Z3428,Z797⟩,⟨(R u85 Z1066 85),Z2339,Z3759,(R u85 Z1066 85)⟩⟩,⟨⟨Z139,(R u21 Z1452 21),(R u37 (R u21 Z2710 21) 37),Z3957⟩,⟨Z556,(R (R Z1632 u28 28) u64 64),(R u123 Z3083 123),(R (R Z4105 u100 100) u112 112)⟩,⟨Z897,(R u101 Z1987 101),Z3517,Z897⟩,⟨(R u21 Z1133 21),(R u63 Z2392 63),Z3810,(R u21 Z1133 21)⟩⟩,⟨⟨(R Z323 u5 5),Z1517,Z2794,Z3992⟩,⟨Z656,Z1712,(R (R Z3207 u122 122) u125 125),(R Z4133 u112 112)⟩,⟨Z941,Z2047,Z3575,Z941⟩,⟨Z1197,(R u57 Z2490 57),Z3859,Z1197⟩⟩⟩,⟨⟨⟨Z35,Z1227,Z2651,Z3886⟩,⟨(R u106 Z495 106),Z1553,Z2900,Z4047⟩,⟨Z777,(R u101 Z1889 101),Z3323,Z4165⟩,⟨Z1018,(R u44 Z2240 44),Z3668,Z1018⟩⟩,⟨⟨(R u1 Z100 1),(R (R (R Z1338 u89 89) u92 92) u122 122),Z2668,Z3940⟩,⟨Z532,Z1587,(R u57 Z2950 57),Z4076⟩,⟨Z809,(R u37 Z1913 37),Z3465,Z809⟩,⟨(R u21 Z1080 21),Z2349,Z3775,(R u21 Z1080 21)⟩⟩,⟨⟨Z157,Z1500,(R u101 (R u85 Z2736 85) 101),Z3965⟩,⟨(R Z612 u92 92),Z1648,(R u63 (R u57 Z3117 57) 63),(R Z4109 u100 100)⟩,⟨Z906,(R u101 Z1998 101),Z3524,Z906⟩,⟨(R u21 Z1144 21),(R u63 Z2401 63),Z3821,(R u21 Z1144 21)⟩⟩,⟨⟨Z403,Z1524,(R u63 Z2811 63),Z3998⟩,⟨(R Z669 u69 69),(R u106 Z1755 106),(R (R u63 (R Z3232 u59 59) 63) u64 64),(R Z4137 u112 112)⟩,⟨Z954,(R (R (R u106 (R Z2167 u105 105) 106) u108 108) u122 122),Z3591,Z954⟩,⟨Z1202,Z2565,Z3863,Z1202⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u57 Z1245 57),Z2655,Z3908⟩,⟨Z499,(R u63 Z1560 63),Z2909,(R Z4056 u112 112)⟩,⟨Z785,(R u101 Z1894 101),Z3328,Z785⟩,⟨(R Z1037 u92 92),(R u44 (R Z2247 u42 42) 44),Z3726,(R Z1037 u92 92)⟩⟩,⟨⟨(R u65 Z116 65),(R (R Z1363 u28 28) u59 59),Z2678,Z3946⟩,⟨Z542,Z1606,(R u123 (R u121 Z3027 121) 123),Z4083⟩,⟨Z820,(R u101 Z1938 101),Z3495,Z820⟩,⟨(R u85 Z1106 85),(R u106 Z2372 106),Z3783,(R u85 Z1106 85)⟩⟩,⟨⟨Z175,Z1506,Z2765,Z3971⟩,⟨(R (R Z616 u92 92) u108 108),Z1656,(R Z3179 u64 64),(R Z4124 u112 112)⟩,⟨Z924,Z2019,Z3546,Z924⟩,⟨(R u85 Z1158 85),Z2426,Z3829,(R u85 Z1158 85)⟩⟩,⟨⟨(R u65 Z434 65),Z1530,(R u63 Z2823 63),Z4008⟩,⟨Z698,Z1773,(R u63 (R Z3237 u59 59) 63),Z4144⟩,⟨Z967,(R u44 Z2177 44),Z3616,Z967⟩,⟨Z1214,(R (R Z2588 u113 113) u122 122),Z3873,Z1214⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1219,(R Z2616 u59 59),Z3879⟩,⟨Z465,Z1539,Z2859,Z4024⟩,⟨Z724,(R Z1815 u100 100),(R (R Z3311 u112 112) u127 127),Z4152⟩,⟨Z989,(R (R Z2218 u105 105) u108 108),Z3632,Z989⟩⟩,⟨⟨(R u65 Z68 65),(R Z1310 u28 28),Z2661,Z3924⟩,⟨Z512,(R u63 Z1571 63),(R u57 Z2923 57),Z4063⟩,⟨Z792,(R u101 (R Z1904 u69 69) 101),Z3385,Z792⟩,⟨(R u21 (R Z1059 u5 5) 21),(R (R Z2325 u105 105) u125 125),Z3752,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1388 u89 89) u92 92),Z2691,Z3953⟩,⟨Z547,(R (R Z1629 u28 28) u64 64),(R u123 (R u121 Z3041 121) 123),Z4097⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1974 37),Z3510,(R u85 (R u65 Z868 65) 85)⟩,⟨(R u21 Z1130 21),(R u63 Z2385 63),Z3792,(R u21 Z1130 21)⟩⟩,⟨⟨(R Z296 u69 69),Z1514,Z2771,Z3978⟩,⟨Z622,(R u37 (R u1 Z1678 1) 37),Z3204,Z4129⟩,⟨Z932,Z2029,Z3570,Z932⟩,⟨Z1191,(R u44 Z2448 44),Z3841,Z1191⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1224,Z2648,Z3883⟩,⟨Z486,Z1543,(R Z2881 u64 64),(R Z4038 u100 100)⟩,⟨Z749,(R u44 Z1835 44),Z3318,Z4158⟩,⟨(R Z1013 u28 28),(R u44 Z2231 44),Z3661,(R Z1013 u28 28)⟩⟩,⟨⟨(R u1 Z90 1),(R Z1314 u28 28),Z2665,(R Z3931 u112 112)⟩,⟨Z529,Z1582,(R (R u57 Z2929 57) u59 59),Z4071⟩,⟨Z804,(R u37 Z1908 37),Z3441,Z804⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2343,Z3762,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨Z141,Z1470,(R u37 (R u21 Z2716 21) 37),Z3958⟩,⟨Z564,Z1641,(R (R (R Z3104 u92 92) u108 108) u122 122),(R Z4106 u100 100)⟩,⟨Z898,(R u101 Z1995 101),Z3519,Z898⟩,⟨(R u21 Z1141 21),(R u63 Z2394 63),Z3816,(R u21 Z1141 21)⟩⟩,⟨⟨Z335,Z1518,Z2802,(R Z3993 u100 100)⟩,⟨(R Z665 u69 69),Z1724,(R (R Z3209 u122 122) u125 125),(R Z4134 u112 112)⟩,⟨Z944,(R u57 Z2083 57),Z3577,Z944⟩,⟨Z1199,Z2541,Z3860,Z1199⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1228,Z2652,Z3896⟩,⟨Z496,Z1554,Z2906,Z4050⟩,⟨Z779,(R u101 Z1890 101),Z3325,Z779⟩,⟨Z1027,(R u44 Z2241 44),Z3670,Z1027⟩⟩,⟨⟨(R u1 Z101 1),(R (R Z1339 u89 89) u122 122),Z2672,Z3942⟩,⟨Z534,Z1591,(R u57 Z2951 57),Z4077⟩,⟨Z811,(R u101 Z1933 101),Z3467,Z811⟩,⟨(R u21 Z1081 21),(R Z2351 u42 42),Z3776,(R u21 Z1081 21)⟩⟩,⟨⟨Z160,Z1501,(R u101 (R u85 Z2742 85) 101),Z3966⟩,⟨(R Z613 u108 108),(R Z1653 u92 92),(R u63 (R u57 Z3118 57) 63),(R Z4110 u100 100)⟩,⟨Z920,(R u101 Z1999 101),Z3525,Z920⟩,⟨(R u21 Z1145 21),(R u63 Z2402 63),Z3823,(R u21 Z1145 21)⟩⟩,⟨⟨Z406,Z1525,Z2812,(R Z3999 u112 112)⟩,⟨Z671,(R u106 Z1758 106),(R (R u63 (R Z3233 u59 59) 63) u64 64),(R Z4138 u112 112)⟩,⟨Z956,(R (R u106 (R Z2168 u105 105) 106) u122 122),Z3602,Z956⟩,⟨Z1205,Z2579,Z3864,Z1205⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u57 Z1248 57),Z2656,(R Z3909 u112 112)⟩,⟨(R u106 Z500 106),(R u63 Z1562 63),Z2911,Z4058⟩,⟨Z786,(R u101 Z1895 101),Z3331,Z786⟩,⟨(R Z1039 u92 92),Z2276,Z3727,(R Z1039 u92 92)⟩⟩,⟨⟨(R u65 Z117 65),(R (R Z1364 u28 28) u59 59),Z2680,Z3948⟩,⟨Z543,Z1608,(R u123 (R u121 Z3028 121) 123),Z4084⟩,⟨(R Z827 u112 112),(R u37 Z1960 37),Z3500,(R Z827 u112 112)⟩,⟨(R u85 Z1107 85),(R u106 Z2373 106),Z3784,(R u85 Z1107 85)⟩⟩,⟨⟨Z178,Z1507,Z2766,(R Z3972 u112 112)⟩,⟨(R (R Z617 u92 92) u108 108),(R Z1657 u92 92),(R Z3180 u64 64),Z4125⟩,⟨Z925,Z2022,Z3563,Z925⟩,⟨(R u85 Z1167 85),(R (R Z2431 u112 112) u127 127),Z3830,(R u85 Z1167 85)⟩⟩,⟨⟨(R u65 Z437 65),Z1532,(R u63 Z2824 63),Z4011⟩,⟨Z707,Z1782,Z3301,Z4145⟩,⟨Z968,(R u44 Z2179 44),Z3617,Z968⟩,⟨Z1215,(R (R Z2589 u113 113) u122 122),Z3874,Z1215⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
