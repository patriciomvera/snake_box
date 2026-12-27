import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2599273 : Store4 := (node (node (node (node (node (lf 155653) (lf 69823350956091) (lf 68727664902204) (lf 155653)) (node (lf 12147925139) (lf 13758931085) (lf 3326271) (lf 12147925139)) (node (lf 1499303) (lf 68725987057749) (lf 123159664394326) (lf 1499303)) (node (lf 32988905898004) (lf 1941677) (lf 32988905898004) (lf 32988905898004))) (node (node (lf 13221601413) (lf 1144019871287689390) (lf 9445881521099734106302) (lf 13221601413)) (node (lf 10256632912558071889926) (lf 53331750395921) (lf 3162467) (lf 10256632912558071889926)) (node (lf 3288703013) (lf 14832804045) (lf 3288703013) (lf 3288703013)) (node (lf 101717107859607) (lf 16040960177) (lf 101717107859607) (lf 101717107859607))) (node (node (lf 13356032135) (lf 5704884293) (lf 3227907) (lf 13356032135)) (node (lf 7969714099905612644488) (lf 14698569875) (lf 1179664) (lf 7969714099905612644488)) (node (lf 7449600047) (lf 140202833862871) (lf 7449600047) (lf 7449600047)) (node (lf 4228358203) (lf 2023603) (lf 4228358203) (lf 4228358203))) (node (node (lf 10403111059) (lf 565257) (lf 3162407) (lf 10403111059)) (node (lf 123708011454617) (lf 51682885550102) (lf 105565196386356) (lf 123708011454617)) (node (lf 1466419) (lf 2900067) (lf 1466419) (lf 1466419)) (node (lf 106115557187765) (lf 16577650871) (lf 106115557187765) (lf 106115557187765)))) (node (node (node (lf 1204357) (lf 69823216705591) (lf 9445872513900345131196) (lf 1204357)) (node (lf 14295441557) (lf 6375989319) (lf 3244363) (lf 14295441557)) (node (lf 12282290311) (lf 12839492372788973043788) (lf 139653010145376) (lf 12282290311)) (node (lf 9002857885867424759972) (lf 16980484269) (lf 9002857885867424759972) (lf 9002857885867424759972))) (node (node (lf 1543577607) (lf 35738289143840) (lf 141304359002337) (lf 1543577607)) (node (lf 118207768879251) (lf 14027432081) (lf 3178861) (lf 118207768879251)) (node (lf 7315365933) (lf 53332690034775) (lf 7315365933) (lf 7315365933)) (node (lf 9076626847213796245654) (lf 1153052362329948336) (lf 9076626847213796245654) (lf 9076626847213796245654))) (node (node (lf 1677795333) (lf 13758931077) (lf 3326211) (lf 1677795333)) (node (lf 7969822190145161560200) (lf 50583239802948) (lf 105563317338136) (lf 7969822190145161560200)) (node (lf 16040583343) (lf 1843297) (lf 16040583343) (lf 16040583343)) (node (lf 12550824091) (lf 1126035163149123762) (lf 12550824091) (lf 12550824091))) (node (node (lf 1220629) (lf 14631420108) (lf 3162411) (lf 1220629)) (node (lf 11611185285) (lf 123709622509781) (lf 116560447045686) (lf 11611185285)) (node (lf 3959873587) (lf 15839297700) (lf 3959873587) (lf 3959873587)) (node (lf 139100906021045) (lf 8389615675) (lf 139100906021045) (lf 139100906021045)))) (node (node (node (lf 1409359877) (lf 11732696719070832541742) (lf 9445872510601273245884) (lf 1409359877)) (node (lf 14295670933) (lf 14966989007) (lf 3162451) (lf 14295670933)) (node (lf 828759099600830600) (lf 14832853205) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 9002857885867424645268) (lf 2089199) (lf 9002857885867424645268) (lf 9002857885867424645268))) (node (node (lf 4764917767) (lf 106115691323553) (lf 141304358772929) (lf 4764917767)) (node (lf 118209782145171) (lf 6107619411) (lf 3211631) (lf 118209782145171)) (node (lf 15906218149) (lf 69825498701903) (lf 15906218149) (lf 15906218149)) (node (lf 12953526455) (lf 1007667) (lf 12953526455) (lf 12953526455))) (node (node (lf 13758505101) (lf 5839118407) (lf 3293461) (lf 13758505101)) (node (lf 53330676293649) (lf 8117540287063797563540) (lf 1490998) (lf 53330676293649)) (node (lf 1369121227842879504) (lf 53332622934048) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 35738222026805) (lf 2007253) (lf 35738222026805) (lf 35738222026805))) (node (node (lf 29138736029701) (lf 6241755205) (lf 3309867) (lf 29138736029701)) (node (lf 12148121765) (lf 119311374647448) (lf 116561118134336) (lf 12148121765)) (node (lf 12148170899) (lf 16510730406) (lf 12148170899) (lf 12148170899)) (node (lf 139101174472877) (lf 16980599003) (lf 139101174472877) (lf 139101174472877)))) (node (node (node (lf 4630683653) (lf 140200686117047) (lf 69827176415294) (lf 4630683653)) (node (lf 47830433718279) (lf 1712209) (lf 3277149) (lf 47830433718279)) (node (lf 101166882275464) (lf 15101305045) (lf 101166882275464) (lf 101166882275464)) (node (lf 34088551858198) (lf 17114718383) (lf 34088551858198) (lf 34088551858198))) (node (node (lf 11208302727) (lf 9445602264933595480224) (lf 17248821441) (lf 11208302727)) (node (lf 17593863946260) (lf 14698586323) (lf 3342703) (lf 17593863946260)) (node (lf 4228259887) (lf 12913288357932669026382) (lf 4228259887) (lf 4228259887)) (node (lf 12416622745) (lf 2056437) (lf 12416622745) (lf 12416622745))) (node (node (lf 1543675923) (lf 117661570228358) (lf 3178789) (lf 1543675923)) (node (lf 12953329817) (lf 1761367) (lf 1835104) (lf 12953329817)) (node (lf 12953460909) (lf 9445746397716005191840) (lf 12953460909) (lf 12953460909)) (node (lf 68723839311925) (lf 17114783959) (lf 68723839311925) (lf 68723839311925))) (node (node (lf 10182981044251920580612) (lf 14832771277) (lf 3326257) (lf 10182981044251920580612)) (node (lf 12282355879) (lf 14698569883) (lf 139650862661696) (lf 12282355879)) (node (lf 1482805) (lf 1941613) (lf 1482805) (lf 1482805)) (node (lf 16980091061) (lf 16846119099) (lf 16980091061) (lf 16980091061))))) (node (node (node (node (lf 155655) (lf 35738356211759) (lf 68727664771132) (lf 155655)) (node (lf 117110136283283) (lf 15906611405) (lf 3350935) (lf 117110136283283)) (node (lf 1368199) (lf 68725987057741) (lf 138552827412566) (lf 1368199)) (node (lf 103916265447589) (lf 16980484301) (lf 103916265447589) (lf 103916265447589))) (node (node (lf 13221666949) (lf 1144019321196298414) (lf 9445881521099733975230) (lf 13221666949)) (node (lf 10256777027746147745798) (lf 6510223377) (lf 3228003) (lf 10256777027746147745798)) (node (lf 7315267629) (lf 16980353237) (lf 7315267629) (lf 7315267629)) (node (lf 7010591510958326464662) (lf 16040730801) (lf 7010591510958326464662) (lf 7010591510958326464662))) (node (node (lf 1122313) (lf 5704818693) (lf 3252619) (lf 1122313)) (node (lf 7969822190145161576596) (lf 981902380739747986) (lf 1245208) (lf 7969822190145161576596)) (node (lf 11879702695) (lf 140202833862863) (lf 11879702695) (lf 11879702695)) (node (lf 12819341499) (lf 2056403) (lf 12819341499) (lf 12819341499))) (node (node (lf 14161207443) (lf 43985163288584) (lf 3211559) (lf 14161207443)) (node (lf 1351717) (lf 9076798002144061571222) (lf 123157382692916) (lf 1351717)) (node (lf 3691421747) (lf 15906414757) (lf 3691421747) (lf 3691421747)) (node (lf 12953559227) (lf 2056315) (lf 12953559227) (lf 12953559227)))) (node (node (node (lf 1204359) (lf 69823216672815) (lf 9445872513900345000124) (lf 1204359)) (node (lf 117108257235077) (lf 7449731143) (lf 3260747) (lf 117108257235077)) (node (lf 11879637157) (lf 123709890978005) (lf 139654889193596) (lf 11879637157)) (node (lf 9002857885867424759956) (lf 15906480301) (lf 9002857885867424759956) (lf 9002857885867424759956))) (node (node (lf 2617319431) (lf 35738289045536) (lf 141304359002305) (lf 2617319431)) (node (lf 100615582834823) (lf 5839167571) (lf 3244397) (lf 100615582834823)) (node (lf 11879686309) (lf 69825498701915) (lf 11879686309) (lf 11879686309)) (node (lf 9076653869361651826838) (lf 140753461969072) (lf 9076653869361651826838) (lf 9076653869361651826838))) (node (node (lf 10268778631) (lf 14295801989) (lf 3350935) (lf 10268778631)) (node (lf 1318945) (lf 50583239802900) (lf 138548666662936) (lf 1318945)) (node (lf 16040452239) (lf 53332690051105) (lf 16040452239) (lf 16040452239)) (node (lf 16845856923) (lf 2072821) (lf 16845856923) (lf 16845856923))) (node (node (lf 29138736029715) (lf 1679437) (lf 3195179) (lf 29138736029715)) (node (lf 1417381) (lf 119311441764505) (lf 123157516910646) (lf 1417381)) (node (lf 3691405331) (lf 16376168612) (lf 3691405331) (lf 3691405331)) (node (lf 16980091067) (lf 8523833435) (lf 16980091067) (lf 16980091067)))) (node (node (node (lf 2483101701) (lf 106115691405495) (lf 2089087) (lf 2483101701)) (node (lf 1237015) (lf 16040714439) (lf 3227987) (lf 1237015)) (node (lf 101166882275492) (lf 16980353243) (lf 101166882275492) (lf 101166882275492)) (node (lf 1499191) (lf 1958095) (lf 1499191) (lf 1499191))) (node (node (lf 4765048839) (lf 7121298999747529801888) (lf 17249050849) (lf 4765048839)) (node (lf 963853893275631750) (lf 5839151123) (lf 3244399) (lf 963853893275631750)) (node (lf 15906349229) (lf 69825364451415) (lf 15906349229) (lf 15906349229)) (node (lf 106115288719513) (lf 679987) (lf 106115288719513) (lf 106115288719513))) (node (node (lf 113261375774854) (lf 5839052807) (lf 3211543) (lf 113261375774854)) (node (lf 1297071879269580816) (lf 9003002018649834406036) (lf 1572928) (lf 1297071879269580816)) (node (lf 12953460911) (lf 53332622835744) (lf 12953460911) (lf 12953460911)) (node (lf 68723839311931) (lf 2007221) (lf 68723839311931) (lf 68723839311931))) (node (node (lf 46730922074117) (lf 7315497029) (lf 3326251) (lf 46730922074117)) (node (lf 12148056197) (lf 6376104027) (lf 117660629778496) (lf 12148056197)) (node (lf 12550856883) (lf 15973531814) (lf 12550856883) (lf 12550856883)) (node (lf 16980123837) (lf 16980598971) (lf 16980123837) (lf 16980123837)))) (node (node (node (lf 4630814725) (lf 140200686117039) (lf 69826371108926) (lf 4630814725)) (node (lf 47832447000599) (lf 6510223439) (lf 3293533) (lf 47832447000599)) (node (lf 101166882259080) (lf 15101305037) (lf 101166882259080) (lf 101166882259080)) (node (lf 30239925518358) (lf 17114718415) (lf 30239925518358) (lf 30239925518358))) (node (node (lf 13355786375) (lf 9445602264933327044768) (lf 3162371) (lf 13355786375)) (node (lf 13745371906056) (lf 14295916691) (lf 3252619) (lf 13745371906056)) (node (lf 7449485359) (lf 123710025195735) (lf 7449485359) (lf 7449485359)) (node (lf 12953526425) (lf 2007251) (lf 12953526425) (lf 12953526425))) (node (node (lf 3422740499) (lf 581701) (lf 3195173) (lf 3422740499)) (node (lf 15100813465) (lf 51682885648454) (lf 2064508) (lf 15100813465)) (node (lf 1450157) (lf 9445746397716005126304) (lf 1450157) (lf 1450157)) (node (lf 68723839311917) (lf 17114783927) (lf 68723839311917) (lf 68723839311917))) (node (node (lf 10268876947) (lf 15906513101) (lf 3277117) (lf 10268876947)) (node (lf 11745419399) (lf 1810525) (lf 117661971955796) (lf 11745419399)) (node (lf 32988906012708) (lf 200118431744044) (lf 32988906012708) (lf 32988906012708)) (node (lf 16980091053) (lf 2072701) (lf 16980091053) (lf 16980091053))))) (node (node (node (node (lf 141838207991812) (lf 69823350956087) (lf 68726725247036) (lf 141838207991812)) (node (lf 10268876933) (lf 5436465223) (lf 3162443) (lf 10268876933)) (node (lf 12282355879) (lf 68725718556749) (lf 139652339056726) (lf 12282355879)) (node (lf 101716973625493) (lf 16980484269) (lf 101716973625493) (lf 101716973625493))) (node (node (lf 13221798021) (lf 35738356260897) (lf 9408965512754617893054) (lf 13221798021)) (node (lf 10256777044238822162438) (lf 15101206735) (lf 3309923) (lf 10256777044238822162438)) (node (lf 4094009381) (lf 16980353229) (lf 4094009381) (lf 4094009381)) (node (lf 9076653869361651925158) (lf 140753462198480) (lf 9076653869361651925158) (lf 9076653869361651925158))) (node (node (lf 1677795335) (lf 14295867589) (lf 3260675) (lf 1677795335)) (node (lf 7969822186296669536392) (lf 1744981) (lf 98966247473176) (lf 7969822186296669536392)) (node (lf 12819243183) (lf 140202699612375) (lf 12819243183) (lf 12819243183)) (node (lf 16845873339) (lf 2056371) (lf 16845873339) (lf 16845873339))) (node (node (lf 14161240211) (lf 745551) (lf 3227943) (lf 14161240211)) (node (lf 160531650748420) (lf 9076770979996205891734) (lf 139650057355316) (lf 160531650748420)) (node (lf 3959857203) (lf 16376496324) (lf 3959857203) (lf 3959857203)) (node (lf 139101174472891) (lf 8523849851) (lf 139101174472891) (lf 139101174472891)))) (node (node (node (lf 9798992004) (lf 11732417495893935570990) (lf 9445872513899808129212) (lf 9798992004)) (node (lf 12147925125) (lf 7449862223) (lf 3293515) (lf 12147925125)) (node (lf 12416589991) (lf 15101305051) (lf 12416589991) (lf 12416589991)) (node (lf 9002839869819446395028) (lf 1957999) (lf 9002839869819446395028) (lf 9002839869819446395028))) (node (node (lf 4764803079) (lf 35738154827808) (lf 17249067233) (lf 4764803079)) (node (lf 118207768879239) (lf 6107603027) (lf 3309933) (lf 118207768879239)) (node (lf 12685025453) (lf 53332690001999) (lf 12685025453) (lf 12685025453)) (node (lf 9076653868811560468630) (lf 140753327751344) (lf 9076653868811560468630) (lf 9076653868811560468630))) (node (node (lf 10268778629) (lf 116561924366468) (lf 3178773) (lf 10268778629)) (node (lf 53328528744465) (lf 46734747664404) (lf 139648178307096) (lf 53328528744465)) (node (lf 8781505959783715618958) (lf 53332555735073) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 9224227824150620029082) (lf 16980549845) (lf 9224227824150620029082) (lf 9224227824150620029082))) (node (node (lf 46730922074131) (lf 6241787981) (lf 3244331) (lf 46730922074131)) (node (lf 1482917) (lf 123709622509721) (lf 138550679928886) (lf 1482917)) (node (lf 12282405043) (lf 16040648871) (lf 12282405043) (lf 12282405043)) (node (lf 12953559221) (lf 8523833403) (lf 12953559221) (lf 12953559221)))) (node (node (node (lf 4630585349) (lf 140200686117051) (lf 69827176546398) (lf 4630585349)) (node (lf 30238247673875) (lf 13893165199) (lf 3277139) (lf 30238247673875)) (node (lf 96768164659336) (lf 123709890928845) (lf 96768164659336) (lf 96768164659336)) (node (lf 34638307680279) (lf 1958063) (lf 34638307680279) (lf 34638307680279))) (node (node (lf 9597689991) (lf 9445602264933595545776) (lf 17249050817) (lf 9597689991)) (node (lf 1253401) (lf 12470404365078758055954) (lf 3285391) (lf 1253401)) (node (lf 8707709976289488437388) (lf 69825364418639) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12416639129) (lf 67076786634802) (lf 12416639129) (lf 12416639129))) (node (node (lf 7674638256168252850316) (lf 14430101703) (lf 3277079) (lf 7674638256168252850316)) (node (lf 1297089473536073744) (lf 9003002017000365523092) (lf 1736788) (lf 1297089473536073744)) (node (lf 1450159) (lf 53332488618016) (lf 1450159) (lf 1450159)) (node (lf 68723570860085) (lf 16443416757) (lf 68723570860085) (lf 68723570860085))) (node (node (lf 46732801155093) (lf 7315628109) (lf 3178801) (lf 46732801155093)) (node (lf 1368103) (lf 6241869907) (lf 123158187999296) (lf 1368103)) (node (lf 12282388627) (lf 16510402726) (lf 12282388627) (lf 12282388627)) (node (lf 12685058221) (lf 17114816731) (lf 12685058221) (lf 12685058221)))) (node (node (node (lf 11074084997) (lf 140200551866551) (lf 140204578824383) (lf 11074084997)) (node (lf 47832446984211) (lf 6510223437) (lf 3211615) (lf 47832446984211)) (node (lf 163831125229612) (lf 16980386013) (lf 163831125229612) (lf 163831125229612)) (node (lf 34088551759894) (lf 17114718383) (lf 34088551759894) (lf 34088551759894))) (node (node (lf 13355835527) (lf 9445602263833815416992) (lf 3187075) (lf 13355835527)) (node (lf 17593863946248) (lf 14698602707) (lf 3187075) (lf 17593863946248)) (node (lf 4228243495) (lf 140202833862875) (lf 4228243495) (lf 4228243495)) (node (lf 864792845495992472) (lf 2007219) (lf 864792845495992472) (lf 864792845495992472))) (node (node (lf 10134659219) (lf 4765294601) (lf 3227941) (lf 10134659219)) (node (lf 12953329809) (lf 51682885648406) (lf 2080894) (lf 12953329809)) (node (lf 12953460909) (lf 9445746397715736690848) (lf 12953460909) (lf 12953460909)) (node (lf 68723570810925) (lf 2023639) (lf 68723570810925) (lf 68723570810925))) (node (node (lf 99516071190675) (lf 14832738501) (lf 3211583) (lf 99516071190675)) (node (lf 1433767) (lf 68725987057755) (lf 123159530176596) (lf 1433767)) (node (lf 32988906012692) (lf 2072813) (lf 32988906012692) (lf 32988906012692)) (node (lf 1564735) (lf 68726792364093) (lf 1564735) (lf 1564735))))) (node (node (node (node (lf 1106053) (lf 69823350956079) (lf 9445872513900345131228) (lf 1106053)) (node (lf 12147957909) (lf 7449747535) (lf 3195211) (lf 12147957909)) (node (lf 11745419399) (lf 12839366271999406669900) (lf 138553498501216) (lf 11745419399)) (node (lf 6936804533563976614036) (lf 15906480301) (lf 6936804533563976614036) (lf 6936804533563976614036))) (node (node (lf 1105927) (lf 35738289143856) (lf 17249067261) (lf 1105927)) (node (lf 100615582834835) (lf 15101206733) (lf 3342691) (lf 100615582834835)) (node (lf 7315234853) (lf 1826911) (lf 7315234853) (lf 7315234853)) (node (lf 9076653869361651925142) (lf 140753462198448) (lf 9076653869361651925142) (lf 9076653869361651925142))) (node (node (lf 1140924421) (lf 117111747289221) (lf 3293443) (lf 1140924421)) (node (lf 7969822190145161576584) (lf 51132995510293) (lf 100065759117336) (lf 7969822190145161576584)) (node (lf 16040468655) (lf 140202699579599) (lf 16040468655) (lf 16040468655)) (node (lf 16845889723) (lf 1728691) (lf 16845889723) (lf 16845889723))) (node (node (lf 7748434236364146507923) (lf 181425459019852) (lf 3309863) (lf 7748434236364146507923)) (node (lf 12148121765) (lf 9076798001593970114710) (lf 105565330604086) (lf 12148121765)) (node (lf 3557187603) (lf 16376496292) (lf 3557187603) (lf 3557187603)) (node (lf 12685107381) (lf 8389615707) (lf 12685107381) (lf 12685107381)))) (node (node (node (lf 1089541) (lf 11732696719620923932718) (lf 9335178535360133824700) (lf 1089541)) (node (lf 14295408773) (lf 14027448519) (lf 3342667) (lf 14295408773)) (node (lf 12416491657) (lf 139103053766869) (lf 12416491657) (lf 12416491657)) (node (lf 9002857884217955877012) (lf 201218077605934) (lf 9002857884217955877012) (lf 9002857884217955877012))) (node (node (lf 2617434119) (lf 141300197744829) (lf 17249067201) (lf 2617434119)) (node (lf 118209782161559) (lf 5704933395) (lf 3342701) (lf 118209782161559)) (node (lf 15906250925) (lf 69825498701911) (lf 15906250925) (lf 15906250925)) (node (lf 12416639157) (lf 1007699) (lf 12416639157) (lf 12416639157))) (node (node (lf 10268844169) (lf 1630279) (lf 3227925) (lf 10268844169)) (node (lf 53330676293657) (lf 50583239688212) (lf 1474612) (lf 53330676293657)) (node (lf 1450033) (lf 53332622934096) (lf 1450033) (lf 1450033)) (node (lf 1548349) (lf 16980549813) (lf 1548349) (lf 1548349))) (node (node (lf 46732801122323) (lf 7315529805) (lf 3260715) (lf 46732801122323)) (node (lf 1351813) (lf 123709622493337) (lf 139650191573046) (lf 1351813)) (node (lf 12550840499) (lf 16510730438) (lf 12550840499) (lf 12550840499)) (node (lf 12953559213) (lf 17114833147) (lf 12953559213) (lf 12953559213)))) (node (node (node (lf 2483200005) (lf 106115691372719) (lf 69827176546366) (lf 2483200005)) (node (lf 30238247673863) (lf 16040714383) (lf 3178845) (lf 30238247673863)) (node (lf 101166211170440) (lf 139103322218709) (lf 101166211170440) (lf 101166211170440)) (node (lf 34088551858214) (lf 17114718415) (lf 34088551858214) (lf 34088551858214))) (node (node (lf 10134560903) (lf 9445602264933595545760) (lf 141304224555201) (lf 10134560903)) (node (lf 18143619768341) (lf 14430150867) (lf 3309935) (lf 18143619768341)) (node (lf 3288719399) (lf 12913153249393756520526) (lf 3288719399) (lf 3288719399)) (node (lf 12953526453) (lf 2023669) (lf 12953526453) (lf 12953526453))) (node (node (lf 7674638256168252833928) (lf 14430036103) (lf 3293473) (lf 7674638256168252833928)) (node (lf 10805780625) (lf 9003002018649834291348) (lf 1753174) (lf 10805780625)) (node (lf 12953460911) (lf 8302034753247350751392) (lf 12953460911) (lf 12953460911)) (node (lf 35738221977645) (lf 2089207) (lf 35738221977645) (lf 35738221977645))) (node (node (lf 46732801122309) (lf 14027432133) (lf 3211569) (lf 46732801122309)) (node (lf 161631296610310) (lf 6376087635) (lf 138551351017536) (lf 161631296610310)) (node (lf 12550824083) (lf 135255903748262) (lf 12550824083) (lf 12550824083)) (node (lf 139100905971885) (lf 17114816699) (lf 139100905971885) (lf 139100905971885)))) (node (node (node (lf 13221568645) (lf 140200551833775) (lf 9445881521099734106334) (lf 13221568645)) (node (lf 47832446984199) (lf 5436448785) (lf 3318163) (lf 47832446984199)) (node (lf 12483674284) (lf 139103053717709) (lf 12483674284) (lf 12483674284)) (node (lf 105015777091751) (lf 16040714415) (lf 105015777091751) (lf 105015777091751))) (node (node (lf 13355901063) (lf 1613893) (lf 3195139) (lf 13355901063)) (node (lf 17593863929864) (lf 14430134419) (lf 3219847) (lf 17593863929864)) (node (lf 7449468967) (lf 123710025162959) (lf 7449468967) (lf 7449468967)) (node (lf 1531963) (lf 2056439) (lf 1531963) (lf 1531963))) (node (node (lf 14161191059) (lf 663623) (lf 3309861) (lf 14161191059)) (node (lf 15101075617) (lf 47834259308566) (lf 100067638165556) (lf 15101075617)) (node (lf 1581233) (lf 9445746396616225063072) (lf 1581233) (lf 1581233)) (node (lf 11658900736126696767532) (lf 2023607) (lf 11658900736126696767532) (lf 11658900736126696767532))) (node (node (lf 117108257235091) (lf 15906480325) (lf 3244351) (lf 117108257235091)) (node (lf 12282290311) (lf 68725718605909) (lf 139652204838996) (lf 12282290311)) (node (lf 29140413874196) (lf 1941709) (lf 29140413874196) (lf 29140413874196)) (node (lf 35738356244535) (lf 68727664902236) (lf 35738356244535) (lf 35738356244535))))))
set_option maxRecDepth 65536 in
private def p2599273 : Prog := (q (q (q (q (q (q (q (q (q (w 0x68e0d183c10355 0x61e0c383bd0321 0x10620c8c16d034d 0xebc16441ab87ca) (w 0x86c08f450d87fe 0xebc20c4215842a 0x10441dc840c8437 0x58c03a817c8773)) (q (w 0x10461e08370881b 0xfc4287c37d080d 0xec40cc4511879a 0x14561d982dc8a27) (w 0xb4616b83bb05a1 0x101a16bc1630331 0xb8a1ddc3cd07de 0xf94201451787b2))) (q (q (w 0xfbc215840a8a33 0x147625f84868a37 0x139a28fc3ef0815 0x1322290c1bb036a) (w 0x148629084c70362 0x5fa291c3e50829 0xebc20a452582c6 0x14a61f284168a4f)) (q (w 0x1062295c3ef0811 0x10a428f452d840a 0x14be0ac811e8a3f 0x1232298c37d0771) (w 0x4741338471093e 0x47422584728a67 0x14d615b82d288e7 0xb320d3c3db034d)))) (q (q (q (w 0xfcc08f45378556 0x6e40da84de8a73 0x4ae095811e8a77 0x106229ec21d023d) (w 0xecc166453f87d6 0x11c6238811c8a83 0x2b42a1c0a90019 0x2ac053800c8a8b)) (q (w 0x15260af81188a8f 0x3642a5c1f30479 0x153e10281968a9b 0xf222a8c0850191) (w 0xecc0be43f987f2 0x99c28e84b08aa7 0x155e1038555871e 0x11022acc3ef083d))) (q (q (w 0x7dc08f455b8976 0x156c24441e983d2 0x5ea0fbc267000a 0xcbc16d455b82c6) (w 0x157e0b181968abb 0x7ae0f581fb023d 0x19a0fdc44b0891 0x5cc1e4406782e2)) (q (w 0x112e0b9811e8893 0xffa2b0c2ab05b5 0x8142af456387ca 0x159e10982368acb) (w 0xe9c147838704d1 0x4bc1d243878756 0xfdc08f45698756 0x15b60ec822c8ad7))))) (q (q (q (q (w 0x122b7c09b05c1 0xb2a220c4430882 0xfe2221c17f0766 0x7642014571857a) (w 0x9ce13983fe8ae7 0x47a2bac16d0311 0x1d4292457781fa 0x15ee1d8817c8af3)) (q (w 0x4722b9c57303b2 0xebc1ff446d88da 0x1224133457d8596 0x7d40f3811e8913) (w 0xb241d7840283eb 0x160603a817e8aff 0x10621c4c38906cd 0x10ec00245838762))) (q (q (w 0x24c170443b887a 0x16161f78420887b 0xdaa2c3c1630335 0xecc16f424b8496) (w 0x162e03880be8b13 0xb4a2c6c10109cd 0x7241e4458f8646 0x147424e41c98396)) (q (w 0x9ec1d341cb84ce 0x85c08f427b8756 0x7bc08f451d8426 0x1040d441e383c6) (w 0x85c0f141ef807e 0x159a2c8c23b047a 0x5740ab811f03c6 0xcfc1ae45678b22)))) (q (q (q (w 0x93c1bb433f854a 0x7f40d5435d871a 0x84c10b852e86ef 0x692109c237047a) (w 0x4aa11bc3db0432 0xec1ba412b828a 0x7ee0fd80048a5f 0x63210fc21f0a79)) (q (w 0x64229ec3d301e6 0x15ac210419187be 0x7c40f2811e8b23 0x16561e284208b27) (w 0x92a1c4c3cb0711 0x111c002424b87a2 0x10fe21f8004888f 0x472002c4450009))) (q (q (w 0x11ac08e444588d2 0x476237811c88d3 0x99a235c48504cd 0x122c133446f890e) (w 0x121e2468266890b 0xad2133c48f04cd 0x125415a448b8926 0xad624882b4891b)) (q (w 0xd82247c4a306c1 0x12941b04491894e 0xd8625083608927 0x1112230c4bd08c1) (w 0x12f42354445897a 0xad625e82b488d7 0x116a1b0c4bd06c1 0x12fc21f445b897e)))))) (q (q (q (q (q (w 0x11a625f8468887f 0x113a237c4bf08dd 0x12ec22e444f8976 0x119625d846488bb) (w 0x123a245c4bb0915 0x12d4002448f8976 0x47625a811c800b 0x1142242c4b50909)) (q (w 0x127c22b4451893e 0x125624f849a88af 0x121a223c49f088d 0x120c2404487893e) (w 0x11e624184788903 0x404241c3df06e9 0xdfc15383a48937 0x127e099840a874b))) (q (q (w 0x69a250c16302f9 0x22c00641a7843e 0xe441d3408b80fe 0xacc12984408947) (w 0x32252c2dd05c2 0x4041b844a78576 0x85e10b823a896b 0x14e225dc54102f9)) (q (w 0x12f61dc840b025e 0x14fa25fc0950881 0x20400645398656 0x1422a80a48a7f) (w 0x11a423e8210814b 0x11f600284548423 0x6622a0c16b0331 0x47423d45978766)))) (q (q (q (w 0xa0e141840a88f7 0x13022ccc3b1032d 0x25c25f40dd81ba 0x166e1f48402897f) (w 0x105a2cec44708bd 0x8522cfc1390276 0x16642cf45a1870a 0x11d209bc139026e)) (q (w 0x109c2ac4475888a 0x11e623c82668b33 0x10622d1c3910755 0x169610083ed87da) (w 0x169e213843509f1 0x169c27b842f0a15 0x16a60ff846c8b4f 0xcc41a982870829))) (q (q (w 0x16ae1008228850f 0x47a212c3910849 0x12cc1c745ad82ae 0x16be19884188967) (w 0x16c624384ad06f5 0xdc22d9c4b9071d 0x74c2d545b58722 0x16de103822a8b57)) (q (w 0xe542dcc10506e1 0x16f61f9840e8b77 0x5740ab82150b21 0xcac2434157885e) (w 0xa841aa45918662 0x5760ae85ac8543 0x13b22d6c2a306a5 0xc7c1dd45bf8602))))) (q (q (q (q (w 0x11e40a845c18706 0x170e021811488f3 0xdea2e2c1d90801 0x2822e3c4450952) (w 0x16b2002c00508aa 0xf6c2c240a1819a 0x164c0ae8216819b 0x55a0aec21303ca)) (q (w 0x14ba0abc3d70722 0x10ac2c241e58072 0x85e21a815c8427 0x115606180370191) (w 0x14be1c080f106cd 0x8ca2e4c3010a31 0x214006437786ee 0xc8c28d407b80f6))) (q (q (w 0x1174244408583e6 0x14d617485348a37 0xb7a046c08d0a7d 0x33c05c453f8136) (w 0x6e407681868b97 0xf5c1c8841e8b9b 0x174615282688b9f 0x103a172c3dd05c9)) (q (w 0x14b22e9c3cd0646 0xc5416845d587ca 0x17661be83668baf 0x6722eac32f0ba9) (w 0x2242c745db81ea 0x163e15b82eb079a 0xea2287c3cb0a1d 0x81411343a9828a)))) (q (q (q (w 0x2161e680848bbb 0x58c2efc2050331 0x178e0ec817a8bc3 0xeaa2f2c0e306d1) (w 0xaf417145e7872e 0x17a61f081ac857b 0xfbc1be8427080d 0x8640d145eb8796)) (q (w 0x17be08081a88bdb 0x6321abc32706ad 0x8a22f8c16d07a6 0x14540cd45f383b2) (w 0x3b40b781888beb 0xe540aa83a68313 0x6922fbc3b903d6 0xaac16f45f987be))) (q (q (w 0x17f61eb836e8bf7 0x14ca224c3df0891 0x130a2ffc2090416 0x7ac2de4601819e) (w 0x1dc0fd45bd823e 0xc042bf460380de 0x33610f80cc8aff 0x181604d85150331)) (q (w 0x101c09981c3023d 0xc4413446078816 0x77420143118642 0x5ec09384048643) (w 0x184059460983ba 0x149c16e406181fe 0xe441eb85848167 0x161613f824c8a4f))))))) (q (q (q (q (q (q (w 0x105211dc0e10475 0x622305c3e5065e 0x6260db83d303c2 0xdc40f0c29304b1) (w 0xa441af460d8936 0xa141d7855c8523 0xf7c2dc4285850e 0x183e14c83528b73)) (q (w 0x932308c0cf0459 0xa9c1d64025804a 0x109c29346138706 0x144618785108a4f) (w 0xed2212c3d70849 0x2740ca81fb0922 0xb6c16e81ab04a6 0xaac16482ab0486))) (q (q (w 0x9fe13f83b8832b 0x32248c27d0049 0x26c05d46158096 0x11bc24e83388c2f) (w 0x2740b5819a8673 0xc1413982c882d7 0x135c19784dc88df 0xa461488358893b)) (q (w 0xbd617a82f7069d 0x28a17bc2f70919 0x28e0cc8197005e 0x12361f583330829) (w 0xd42289c513082d 0x14ca136c35304da 0x119c07b46198536 0x121424c4467888e)))) (q (q (q (w 0x126620881a8890b 0x9a22cec59d01c9 0x9fa189c3250626 0x125c183427d84fa) (w 0x94416d427f88d6 0x6bc2ba4325866a 0xcb4194848888d7 0x69c07c844a892f)) (q (w 0x9040fb41a78346 0x112e1ef85ee83ef 0x15d60b1809b0331 0x6aa2f7c3df0969) (w 0xec12c461b865e 0xf9419781948077 0x187603a80ba832b 0x10f230fc24f06e5))) (q (q (w 0x14fa21ec1ad049e 0xb72310c19b0766 0xf5c1094623813a 0x2a403f80c48427) (w 0x160e2c1819680ff 0x165e04d85970a7d 0x1002312c0cf0455 0x38c0c0462787ca)) (q (w 0x18ae197834e8c53 0x15ba316c0890185 0x5940bd456f865e 0x18c601f82588c5f) (w 0x18822f9c0cf0be5 0xb604d802d0056 0x118e07b846908c5 0x18ce103820108e1))))) (q (q (q (q (w 0xa82237c2ab08dd 0x11f405142a18606 0x18b606c862c88fb 0xb6c31ac28b0a45) (w 0xc6c1344637866a 0x37c26c430d861a 0x18e619982668637 0xb3416f825d0175)) (q (w 0x11ec0ef425d8556 0xc74178835883bf 0x17b2178c0df086e 0x4241ba41b38366) (w 0xc6018800488f7 0xfb22f6c3eb04cd 0xe442fe43ed8412 0x18f624384928c77))) (q (q (w 0x18fe18282ff0911 0x12317c1d50c5d 0xf5c2da400580b2 0x27604e85408b6b) (w 0x133a19cc5ff0671 0x1840d24541836e 0x69c08f8173039a 0x764202406187b6)) (q (w 0x10161d8817a834f 0x94c16f46418806 0x35c2604643813e 0x19160eb853281af) (w 0x191e1e980ed06d5 0x19260aa815b023d 0x134a12ec09b04b9 0x1164072464b81be)))) (q (q (q (w 0xf4c076846a8c9b 0x54c0ac806088d7 0x157a030c219046a 0x18fc164464f83fa) (w 0xe440ad83a68ca3 0x3de09e80f68ca7 0x7da0b5c16b013a 0x1cc0fd41f78486)) (q (w 0x49c0bd465580da 0x159e21c85668caf 0x39232cc59f044d 0xec08c465b824a) (w 0xe2607583888cbb 0x65232fc39506e1 0x13430a41958602 0x19862c283668c2b))) (q (q (w 0x198e04381f5030d 0xdac1b380230b09 0x16161e0818d0047 0x104414986490cb9) (w 0x404225849b02e6 0x196610386588cbb 0xdca332c0450175 0x7bc0064667871a)) (q (w 0x19a6153835e83df 0x1762333c24f0ccd 0x54c25e466b8796 0x12f6153826882a7) (w 0x1860d883ef00c1 0xe9a336c1eb0815 0x55c1c885270b42 0x9f613e824c82af)))))) (q (q (q (q (q (w 0x84a2d0c3950b25 0xe741b84213873a 0xf4c07685d88cdf 0x3bc13e83648ce3) (w 0x9f61e585d906fa 0xdf41d345d9858a 0x17640af8593072a 0x85410945d9886a)) (q (w 0x8e2109c59303e2 0x196c206415382a6 0x16841d342158af2 0x9f60af837d04fa) (w 0x194a2d0c5d909a5 0x15dc33745d9870a 0xdc2329c3d7023e 0x9a408f8577073e))) (q (q (w 0xe7e1df83f107e6 0x47a32dc1090019 0x16ec1dc8385870a 0x1262339c40b07e6) (w 0x3d4333449987be 0x19de2dd811e8ceb 0x7ae066839d03d5 0xb0a066c39d0199)) (q (w 0x11240e6806505f2 0x10cc309406582e6 0x1fe175807e839b 0x159a161c3df0b75) (w 0x6c40ae40df81be 0x55e217815682bb 0x5aa17cc3b70b09 0x10ac030416b8006)))) (q (q (q (w 0xf1c1b182d480c3 0xc8c0c583c5081e 0x7e40488187079e 0xee41f98384876f) (w 0xf140d643858816 0xa4c31843b9877e 0x10ae2f7849b0cba 0x15ea141c2830a55)) (q (w 0x19d420d4225844a 0x14ae197855d0b06 0x176410f4567840a 0x194a10fc4270a4e) (w 0xdd21c3c649070e 0x15ee1ef855d049e 0x159c2ae803105b9 0x17ac26e4031865e))) (q (q (w 0xb2615582c905f6 0x109c2da810b0945 0x42e1be83cb06ce 0xdf41b2823f0591) (w 0xc426c42c98796 0x14dc037807700ea 0x6d421540318556 0xb2401884ce8947)) (q (w 0xdf41b2823f0b42 0xc742fb40318796 0x19c4018843306fa 0x105414385568063) (w 0x26416e42c98436 0xc3c18f82688133 0x155e01884d4863f 0xf341f7849f0775))))) (q (q (q (q (w 0xa1614283528777 0x41424fc1610359 0x7c42c9817d0a3a 0x47a0f8c3df039e) (w 0xf7c3064145828a 0x4c4089455d8202 0xf14118851d0812 0x4040d8844b0346)) (q (w 0x81c322413182ba 0xac410d817d050e 0x169413683b3075e 0x19ca103c32f0af6) (w 0x8c62ab83df0646 0x8b405f814f0b85 0xf1406784d8878b 0x1026080818101c6))) (q (q (w 0x13d427c85530af5 0x1024267451d89c2 0x87c11881cf0a3a 0x81c26e421f8202) (w 0xf12103c101019e 0x81c26c42318c52 0xac41644207884e 0xcbc136857b075e)) (q (w 0x81c27184e5019e 0x92a103c101084e 0x81c10f40ef81de 0xdcc208843c840f) (w 0x86c20a81fd071a 0xf7c197857b075e 0x81e10384d2843f 0x81c164c3cd09a9)))) (q (q (q (w 0x52411042078062 0x102c1f983b906e2 0xee618e810107be 0x24c11881cf0866) (w 0x1572118c1010172 0xb641dc849b007e 0xd6c1d183728773 0x10c193824f022a)) (q (w 0xecc05d851505be 0x8840a485ee85bf 0xb7c04981ad0386 0x5f40c0816101c6) (w 0x40418e83b9039e 0x8c4065843307be 0x101c09981ea8443 0x88428f83ef0852))) (q (q (w 0x81c26984cf063a 0x4c20f5c0310592 0x24c22581f1077a 0x57406581b10172) (w 0x7c621b84cf0263 0x182098c4350261 0x87c27240618426 0x7c4080813109c6)) (q (w 0x134416c81eb00c2 0x5940be40618986 0xb841ae80b28263 0x187c2cb41eb87be) (w 0x176c04d8513071a 0xacc23341f18136 0x4940e08462840f 0x185c250813d005a)))))))) (q (q (q (q (q (q (q (w 0x58c29285750336 0x184267802d8136 0xb74105820680c3 0x81e04d86050bea) (w 0x14aa030c0610985 0xb82109c32f0436 0x27c0cd82218066 0xf34191866c8463)) (q (w 0xdc414982688593 0xb542bb824506ea 0xefc1e183f307e2 0x91413442d5879a) (w 0xd6e080821e85bf 0xe8e191837d0bed 0x13521dcc0cf0451 0x12ca1d1c0310746))) (q (q (w 0xb8405984a50516 0xe8c21984d8877f 0xd6e1ad84d08747 0x50410d43a38746) (w 0x2ce1df80b305ba 0xefe04d85e109a5 0x7c21e2c2050425 0xe8c1df84e1040a)) (q (w 0xf340f98152877f 0x136418e82f1086e 0x15bc17080cb064e 0x119c0158033017a) (w 0x58c04d819b05b2 0x1c42ba820b03fa 0x1841d183bf00d6 0x17d4110820680c3)))) (q (q (q (w 0x18426741538136 0xeec06682c880c3 0x137421383ef0646 0x15d426840cd80c2) (w 0x33426e852703fa 0x133c01884d500c2 0x33615882dc80c3 0x113403c41f38666)) (q (w 0x18426142078876 0x886159862280c3 0x81c00282b305b9 0x106c1ae82da800b) (w 0x144425e42b38436 0xbbc18b835f0522 0xa4603080db0866 0x134a164c4730b65))) (q (q (w 0xcf42e742e1810a 0xc762c9838485e3 0x81a104c20908e1 0x121418442218442) (w 0xcf619782848613 0xd7620a8141071d 0x12dc10dc3af0436 0xe5418e435f890e)) (q (w 0xd4414c82fb0756 0x13421c2c43506a6 0x13e20aec0cb02ba 0x14b426942e185c2) (w 0xc41fd830907d6 0xd7e158835e8613 0x5721d1c3c509c9 0x7fc231415d886a))))) (q (q (q (q (w 0xeee16b819b0406 0xe121dbc1b9076d 0xf3416c815f093a 0x104c1704085810a) (w 0xd44142830885c3 0xb8427c832f04da 0xeaa042c08509ce 0xc9c115814f0c1e)) (q (w 0xe4429385cf03fa 0x53e1f78085084e 0x73c19182d50ba5 0x58c292817b00d2) (w 0xd7c16d42858712 0xcf41a9826d04be 0x38c14284ef065e 0x53c1e6837d06ce))) (q (q (w 0x97c1d184de84bf 0x216338814f010a 0x57c21a81bb0a95 0x5ec0e785d2829f) (w 0x53c270839f02c6 0xe241b280e3048a 0x32c1e6837d06ce 0x53e042867100c2)) (q (w 0x2140a7815d09cd 0x38c14283a2829f 0xf34085837d06ce 0x1802085c14f09a2) (w 0x2140a7810b076e 0x19c42518060810b 0x21626c808505b2 0x212085c0ed099d)))) (q (q (q (w 0x164103414f8522 0x103c1b1818e82bb 0x10440a3811484bf 0x342bb811f03ca) (w 0x4561e0817102de 0xc5c16a81f904bd 0x191c08a8085079a 0x3bc1c4814f01da)) (q (w 0x542042c14f0122 0x3442d6411588ea 0x53e1808402828f 0xdba0f2c0930175) (w 0xde42e241f98726 0x110431f820684bf 0xa1601884d6840f 0xa46018808509a9))) (q (q (w 0xb561cd82550bf9 0xb86291866705b5 0x4605e80110171 0x10631d80410b69) (w 0x99a002c2210009 0x24429a422185fa 0x97c1b4430987aa 0x6040be80e30762)) (q (w 0x9d413f425f83b2 0x72e0e5833684ff 0x11f218bc1d90b91 0xc8e0b1806f00ee) (w 0x15f219bc2af0595 0xc64168433d8602 0xcec185835886bf 0xc2618c83088617)))))) (q (q (q (q (q (w 0x111c15883330131 0x1c403a806b060e 0x1cc2234099892a 0xbbc1af430780da) (w 0xfdc1c385fc86b3 0x10b42e7839107ea 0xd8e180850a86bf 0xa7614e830306a9)) (q (w 0xd920fcc25503f1 0x58c2f1435586fe 0x11401780bc870b 0xc5618a8668870f) (w 0xcfc18a830b04d1 0x4a4091822c8617 0xaf619d82bc862b 0x1d429b823f04bd))) (q (q (w 0x6dc0af811284bf 0xcee0448358836f 0x324169801f094d 0x36c18c833b08aa) (w 0xc6621685a28193 0x14a122c2450bad 0x70c11140538296 0x88e174830a8297)) (q (w 0xd520fcc3dd03f1 0x14a185c26905be 0x1142204053852e 0x10412c42978092) (w 0x10bc2e7433b8c76 0xd561028416867f 0xe5c1a383d90b31 0xd761ae841886b3)))) (q (q (q (w 0xcc6198829b069d 0x6a2172c25705c9 0xe5e1f081750162 0x17021cdc3dd05c5) (w 0x5242ac439f884e 0x109c1f784230c0e 0xa0412643a3879a 0x4b40a240218042)) (q (w 0x4c292412d8386 0xfe20a2c58b00e2 0x684033424d8582 0x6b2033c16d0316) (w 0xf7c08285b90292 0x2c0f084828293 0x67c0c541a1857e 0xdaa0c5c16d0386))) (q (q (w 0x1940c881830cc2 0xaec1e1800907a6 0xdc2004c063057e 0x17c004818b0342) (w 0x962004c3d307be 0xdc40d682930162 0xf240e3800b0906 0xf4c1ef816d0012)) (q (w 0x6440c280228017 0x2c033808300ba 0xf240e481c5038e 0xf4c0b683df0012) (w 0x4cc040818e8013 0x41408f80f106ce 0x2e00483d302da 0x47c0c2838106cd))))) (q (q (q (q (w 0x5b402e81490352 0xf7c005800907a6 0xd9c099818e80bb 0x47a02fc3d301e2) (w 0x2c02e805f0cbe 0x260b683df0012 0xf4c07980230a79 0x7bc32d83748017)) (q (w 0x240b683df0016 0x8c02f400b835e 0x1761e9816d01e2 0xc2a02fc3d30a5d) (w 0x6b40e383c90572 0x5b41b68259007e 0xb0c02f811f07a6 0xfe1c983df0016))) (q (q (w 0x424031c0f30019 0x19e125800c80cb 0xdd4032c10900ca 0xf7c0058009007e) (w 0x340798066807f 0x24032837080cf 0x2e01f83df0016 0x11ea01fc00900cd)) (q (w 0x9a2032c3df04ae 0x19e00682490726 0x15c4033806306d5 0xdbc082805d023e) (w 0xf4c0b683df06ea 0x2c032803f0012 0x9a42b8867680c7 0x34079836b0492)))) (q (q (q (w 0xf4c0b683df00ba 0x954032803f0012 0x32004c00b00c6 0xa1426a400b872e) (w 0xf4416f8364807f 0xa34179855480bb 0x89c20c84170276 0x14641f285c504ea)) (q (w 0x5cc095406383b2 0xd94248866a80cf 0x3f40fa408186fa 0x8c17c85cd06e2) (w 0x2c60dc83d301da 0x133a078c3d10791 0xbf430c40f38612 0x416136835106a6))) (q (q (w 0x3de0cc80f70335 0x76c11381230801 0x4ae0a085228213 0x10d418e41338356) (w 0x19041bc85e48277 0x76411f82c7034e 0x5b60dc84ce8293 0x6da0b9c03109b5)) (q (w 0x17c07681890aee 0x24c24f83b48307 0xf9429485fb03fa 0x11bc31e41858556) (w 0xcd424683e5030a 0xc426d82ab05b6 0x10b41fa82f0830b 0x62e22086508313))))))) (q (q (q (q (q (q (w 0xf5c2b5814306e1 0xb641a1833a8287 0x18f41da419186be 0x191c0768660833f) (w 0x180c29b41a187a6 0x18dc199826703ee 0xec415582e108de 0x40c013817302ce)) (q (w 0x13e412f84cc804f 0x13bc21581b1036a 0x69e01882d90a16 0xf7c127838d0309) (w 0x121a0c2c49b0bde 0x124c19282e10666 0x6b61f2846f076a 0x69c013818509da))) (q (q (w 0x9e08182ab0062 0x40c0b982ab0359 0x13740c8802702c6 0xb140d084cf0322) (w 0x18e41ae4027800e 0xc841bd41038972 0x180c10384af0ac6 0x6161f2807700de)) (q (w 0x17ec0cf805b03ed 0x14dc165825b05fe 0x134202dc46f0556 0x190c01382d90aba) (w 0xf9402d419f8556 0x40a02dc2ab0c6e 0xaac31b805b0caa 0x69e0cf83e508de)))) (q (q (q (w 0x96c039806d0315 0x13bc29f825d04a2 0xaac16c81a70aba 0x1b60cf80270322) (w 0xd9c00f83a10235 0x191c07681a10162 0x64426e401f87a6 0x16c0c284ce8163)) (q (w 0xaac31b81b90317 0x62a0c8c3e508de 0x18dc1628191003e 0x6461f2846f0556) (w 0x13140fd800f0341 0x8140818063013a 0x18dc16281910992 0x3e1f2846f0556))) (q (q (w 0x131c26f853b003d 0x3c02d81850aba 0xaac31b82c505b2 0x62a007c3e508de) (w 0x11bc15586370306 0x67c036800f07ca 0x40a007c0b1004e 0x3c26d401f8bda)) (q (w 0x49c2ad400f8062 0x100a013c1dd0c4e 0xd9a02dc3e705e6 0x18d2036c3d301da) (w 0xf40a640b18512 0x168a01ec10706e6 0xcbc09940ed885e 0x41e2c481988207))))) (q (q (q (q (w 0xd4a099c24705a1 0xc5431341838536 0x62e1e88366830b 0x62421683a504d1) (w 0x15ac22441918722 0xe2c02e419f823e 0x4d20d0c3f504d2 0xd6418f40218042)) (q (w 0x9bc1ff41358746 0x11120d3c303069e 0x25c33241ad8406 0x6e61388272836f) (w 0x3020e1c08509b5 0x80c2d4404f809e 0x11742288079013a 0x27600b80e508be))) (q (q (w 0xb92002c2310009 0x7542cd40c1815a 0x72603a8442838f 0x786282800f09fd) (w 0x7be1bc823f0bc9 0xde01c80370345 0x6020fac0b10591 0x7de0ee8627024e)) (q (w 0x15aa0fdc24d04d1 0xec42e241a18342 0x76e0ed84728407 0x63a101c20302f9) (w 0x332041c1710106 0xc4409940cd8652 0x5ac03c413384d2 0x89e0178322840f)))) (q (q (q (w 0x8142f0856502fe 0x89c0cb417f82c6 0x13ca0cbc1630332 0x7ea0ccc4f10062) (w 0x76425041fb82ee 0x77432b8400844f 0x6b60ff81ac848f 0x133a124c1ed099d)) (q (w 0x7b60e781ed081a 0x12602480710175 0x133a05dc1850c65 0xea421040918122) (w 0xcb40c141858732 0x21e04384ce8497 0xd420b8c171099d 0x484202424d85fa))) (q (q (w 0x75c18a822d0b8a 0x39e07384ce84a3 0x133a0c6c18d099d 0x61c267418f831e) (w 0x1f603e84ce830f 0x133a12ac3cf099d 0xf4c267425b87aa 0x6be0d784ce84bb)) (q (w 0x133a0b7c16f099d 0x5e40de41e783ce 0x7a60f484ce837b 0x133a046c08d099d) (w 0x11ac267425f8be2 0x9be33184ce84db 0x133a030c17900c1 0x1b426740098012)))))) (q (q (q (q (q (w 0x20e04184ce80db 0x160202fc05f099d 0x5400982cd0766 0x6ac14681ca8027) (w 0xda200ac3e5082e 0x5e61bf83ad04ee 0x72e1fb816f0791 0x79e0b781e7031d)) (q (w 0x76a064c2ef0191 0x17fc29441d383a6 0xfd41a2841e83b7 0x9d41bd427187b2) (w 0x9ce0ec84030b8a 0x63213bc2870a65 0x6b4326428182c2 0x1dc0cb855b050b))) (q (q (w 0x7640a4857e80ef 0x157a0a4c3010ae6 0x54a0a0c13f0282 0x8a20a9c071065e) (w 0x26c10640bb8176 0x7c158848105ba 0x16ac13b401f8aaa 0x8b418182fd0246)) (q (w 0x14642e280cf0cb2 0x932091c3e503b2 0x4ac29c420d8656 0x12b42d884450b22) (w 0xff41bd83310952 0x5060a084168257 0x69c0e081290255 0x6ac0a783010ac6)))) (q (q (q (w 0x4842ad412987ca 0x53e03a81968257 0x39415682410a35 0x72416582cf0036) (w 0xbc16b419780ea 0x182403b402f8abe 0x1de0ec857302c6 0xeea0e0c29109ad)) (q (w 0xe0b1800300b2 0x5ca02cc20b0281 0x8140314141832a 0x25404b843a832b) (w 0x187401580f68483 0x116423082410b0e 0x9c104402b842a 0x16fc27440f78416))) (q (q (w 0x13fc01885048413 0xae0b1802a8417 0x2ec0e9859f0b6d 0xa84106848704ce) (w 0x18b205dc3e501a2 0x9240c340d1815a 0x1f40b8818c83a7 0x22604480c880fb)) (q (w 0x1fe03f80d10019 0xdc412780f50c41 0x572064c09b06de 0xb5c01780d1802e) (w 0xbfc182801482bb 0x5c630084d8802b 0x932106c3ef0505 0x96c041405b80b6))))) (q (q (q (q (w 0x23e04781328107 0xf2040c3cb0101 0x764101403d872a 0x80e1f286588267) (w 0xdaa009c0730025 0x1372039c25d0216 0x16540d24241885e 0x167c08a41a587b6)) (q (w 0xfb4145801e822b 0x40c305856f034e 0xf9419785d50c36 0xcc0248466803f) (w 0x74087800a8067 0x6d4026800a803b 0x43e0d885488017 0x8da0c7c25b031d))) (q (q (w 0x1520d3c1010362 0x74a01ac057006a 0x7f415940578122 0x4040f580930346) (w 0x5c07241d387be 0x7540b2862f02fa 0x4420b2c45b08d2 0x12c03f40e981d2)) (q (w 0x2ac07f81b280ff 0x1c0dd807e8223 0x1fe09f8462800f 0x1ea005c1010015) (w 0x12e06180c70096 0x68c0d480670231 0x1ee085825e80cf 0x3a2061c1010231)))) (q (q (q (w 0x67c0068159009a 0x4041de83c702ea 0x31e0dd81a70222 0x6600d80190a49) (w 0x19ba00dc1d50261 0x31e1eb80c70202 0x1532033c067022d 0x612074c15f0376)) (q (w 0x83420381e904f2 0x44612a83ef0706 0x46a098c2430b39 0x3ec01c811f01ce) (w 0x39e13882688073 0x3e61cc80f90349 0x9207dc0fd0cbd 0x19241b2866b039a))) (q (q (w 0xdf4298850f038a 0xdf403640258796 0xc642b4814280db 0x38411e41438722) (w 0x6ec11d40e18376 0xe601c811282b3 0x57c076827b0ba1 0x37a0c2c3910312)) (q (w 0xe040c540df8362 0x134006419f81d6 0x5d60ba8614809b 0x12aa03bc30100ed) (w 0x46a0d1c0e508ba 0x79c0aa8039009a 0x97403e808704de 0xb3a01cc10b02da))))))))) (q (q (q (q (q (q (q (w 0x1360e4833d03de 0x9ca03ec00f09ad 0xa942f340878346 0x10b4085817904d2) (w 0x3e607c81e282db 0x4ca0bcc0d90aa1 0x18ba0d1c01b0b8e 0x1c410883e9010e)) (q (w 0x11dc0a882a10346 0x1844114813902ca 0x5460ec80cf04a2 0x14128834b0c11) (w 0xe1400b8163013a 0x9741b3409d844e 0x82402641a386f2 0x5cc26b404d89da))) (q (q (w 0x6d4005806682e7 0x6960328101015e 0x13620d3c0810bd5 0x134c0d384db0292) (w 0x185432480c2834f 0x12642fc80a7043a 0xe440808411036a 0x50c16a84bc8187)) (q (w 0x62421683410b9e 0x1f60d3807d0367 0x10bc13882d504d1 0xc9c19f41a78722) (w 0xc041ff834f07c6 0x55c14c837909b6 0xe4426c80ed074e 0x3b603e815f085e)))) (q (q (q (w 0x1f407684310309 0xde411f850c80fb 0x42c12e836706d6 0x109c08880e681db) (w 0x5bc0c640e786b2 0x97407d8023023e 0x136a088c05f0216 0x39e1eb839101ce)) (q (w 0x39c076c30101d9 0x3f408c40e780fa 0x39c26c411982aa 0xfc26d40e782e6) (w 0x39c03e80ec82ab 0x9ec0d340e789b2 0x3b60af842f0722 0x16d40b6810d0221))) (q (q (w 0x39c03e818907ae 0x6b4226407d89aa 0xc00b807902ba 0x11940b584408007) (w 0x1be037833680f3 0x15c2073c1cb023d 0x2542e5410d82de 0x4d204ac447060e)) (q (w 0x7fc268411187b2 0x16c09c829d0a66 0x7642b682510452 0x18540bc800c80b7) (w 0xd9c0978112826b 0x3c40bb811f01d6 0xe7420e81bd001a 0xb9c1b882eb04ae))))) (q (q (q (q (w 0x157c04980f50a2e 0x3bc15b83d905ae 0x3c60fe807d07a2 0x13241c28003044d) (w 0x4be25f85868007 0x44603e811109b5 0xb8c05480ef0019 0xadc1ec82eb0182)) (q (w 0x484001415780fa 0xe26383850ada 0xa120a8c41302a1 0x15b409085f3028a) (w 0x5c40018151070a 0x1f407682c502ae 0x68421241118222 0x16d40fc80f101fa))) (q (q (w 0x1f4076811109ce 0x3f407340ed89b2 0x96c073c5b500be 0x3c61ec807d056e) (w 0x4042da40ed81da 0x136a076c1b301da 0xd1c1a28269073e 0x1512088c07d01da)) (q (w 0x35c260804f011e 0xc9c113814700d2 0xbac0768345068e 0xd0426884d900fa) (w 0x13e08884d301da 0x13c26481710005 0x3b41a08111058a 0x60c02d400380fa)))) (q (q (q (w 0x134c05a817109b2 0x3b41a083270006 0x23c2a140038222 0x1c0dd82eb0c5a) (w 0xd1c1a2807d05d6 0x1e00184c301da 0xd402a80530755 0x3b41a084d8806b)) (q (w 0x3740288034809f 0x1304154842f02be 0xc02780070142 0xd1c1a28269064e) (w 0x30c261400381da 0xa6c23c40078006 0x9441a9824d0272 0x7640b883b9045a))) (q (q (w 0x9a4135834109a6 0x2d40888347068a 0x1c07683270142 0x1e076834109b2) (w 0x57c21780f90469 0xc00381b10432 0x163c283400381e2 0xc26e400783b2)) (q (w 0x13e42d380e8806b 0x10d4074404f8a16 0x452028c4d309b6 0x10fa029c5ab0176) (w 0x53c22982cf0032 0x1bc0b1802f0146 0x1bc09882ce80ab 0x1054112841a80b7)))))) (q (q (q (q (q (w 0x13441ee81a480df 0x44a050c4c3011f 0x3ec2de401d803a 0x2041e5837d0712) (w 0x2ee27683dd0147 0xf2c1be83890b79 0xabc13082cc81af 0x2fc0148013014a)) (q (w 0x1d416c80cf0172 0xfec02640138142 0xa605080750176 0x57c08780650039) (w 0x13e400ec1010362 0x404033404d8006 0x24c02184d30362 0x19603a80b9017e))) (q (q (w 0xc041908331032d 0x6c410b84db07ca 0x13403280cb09a6 0x284009802907c2) (w 0xf74051850a8027 0x4c00182d900ee 0x8ac1a5806e8053 0x7442318137027e)) (q (w 0x53c0bf84a1024a 0x8142b2802f00aa 0xa600982d90052 0x25c04a845f0429) (w 0x1d406785cb028a 0x152014c0130052 0x3ec0f1823303fa 0x6ec027815f0602)))) (q (q (q (w 0x13e426683dd01b2 0x35a026c00305b2 0xa4269404f8626 0x132c21a827c80cb) (w 0x6ec119405180a2 0x73c0fe84c301b2 0x144180851900aa 0xb64026806502be)) (q (w 0x16a026c0290026 0x1d40db866b06c6 0x58c2c0812501c6 0x1640ef4051881a) (w 0xd2c18083af07da 0x640a282cf059a 0x58c2c0812500ea 0x134028802b081a))) (q (q (w 0x135400980030052 0x3ac01083688027 0x21a010c15b0702 0x77423640298486) (w 0xde40c5402b83aa 0x146413f8400809b 0x49c014405187ca 0x76409984bb0302)) (q (w 0x1560da81d28053 0x4040d4817500cd 0x1852032c1b507be 0x1343134067814e) (w 0x1be0a9802c809b 0x1de2368463025d 0xad2043c02f08c5 0x11641b083b505ea))))) (q (q (q (q (w 0x77403b409581ca 0x136a03bc4a1036e 0xa7c131406180c2 0xa204bc1b901aa) (w 0x4c27d402980ea 0xd426b40a189fa 0x7600e84d28147 0xf740fc80fb009d)) (q (w 0x92027c4d709b6 0x140a012c4330102 0x13a052c50b0006 0x124059404f80c2) (w 0xe3c19581da8093 0xf9414e828706ba 0x1ac1a6809480c3 0x12842ad851900e2))) (q (q (w 0x256013816307ca 0x122c17b82650435 0x40358076814f 0x47424783b5014e) (w 0x18404a81d50056 0x9c0b181650962 0x616283e500b2 0x15e418081b700b5)) (q (w 0x9c00080a100ea 0x6268804f09b2 0x1364091801d09ad 0x193a000c04f0002) (w 0x6c0db823908c6 0x88a00dc07503da 0xd2426984390636 0x57c00d84d4803b)))) (q (q (q (w 0xf9402c80270872 0x65400e864b09a6 0x134426b804f0002 0x7606f84d28037) (w 0x79202dc01b0002 0x5840b385e9052e 0x1860fb817d08da 0x18403483d105a5)) (q (w 0x40403181fd0402 0xbec10182b705d2 0xa2030c1d90a32 0x18426a402987ca) (w 0x7dc2e340618052 0xf942e282750406 0x135a03ac1d90a32 0x13c00d805b00c2))) (q (q (w 0x11404b40018002 0xcc19a833908ae 0x12407b8447070e 0x1c403581f30b0e) (w 0x9c04d857500b2 0x13441f2806f005a 0x74a00dc001009e 0x87a016c4d9065e)) (q (w 0xce0c984f50b1a 0x401981b10059 0x6e00d801d0036 0x14200ec12309b1) (w 0x2dc1d981f3064a 0x2643198251048e 0x9d4031820100ea 0xf942e281d90a32))))))) (q (q (q (q (q (q (w 0x6c014801d0692 0x28c000c04f0002 0x140400185088037 0x600084dc803b) (w 0xa61c883d70191 0xe4401484b509a1 0x130c00d800107ae 0x174187813a8003)) (q (w 0xf740fc837d01f6 0x6e21a827d079a 0xa60eb812b0bb9 0xb610280870ac9) (w 0x882019c0870abd 0x1f426e40498606 0x1940558258809f 0x17bc24d81a50526))) (q (q (w 0x132028c00107be 0x58c0ec817b01c6 0x40dd8088809b 0x1760a185ce80b7) (w 0x22c006824503f5 0x67c15b811f0182 0x7e417683d101de 0x2030c3dd01f6)) (q (w 0x52c0704063811e 0x1ae0af843902b2 0x3ec035819509a5 0x1374000800307ba) (w 0x18b2031c00300c6 0x6ec07782eb0a8a 0x74000819509ea 0x7f40df803280df)))) (q (q (q (w 0x78c0108233023e 0x6ec0af806f01b2 0x3ec0ca805909ea 0x7427583e5004e) (w 0x135c1ee800100c6 0xa9c1ab401d80a2 0xc341c682690836 0x24c1b882bd01b6)) (q (w 0x8142b285e101ea 0x9427b80a509da 0x7e407d806100d6 0x417683dd0006) (w 0x1c040840e8007 0x38c1f9855b039e 0xe24335811f09ea 0x3ec1e5837d0036))) (q (q (w 0x7400184eb0a0e 0x14400084d707ba 0x2a405681348007 0x172003c1bb0096) (w 0x200dc2a50686 0x151c0324007800e 0x19c087401d8002 0x30c26e402180ca)) (q (w 0x3bc00e40258002 0x134402684da803b 0x760018085003a 0x13641e8805b09a5) (w 0x6c0c8401d803a 0xce26e801b885a 0x3c26a84d9003a 0x312001c00309b2))))) (q (q (q (q (w 0x13440da80af0016 0xbac15b80c10116 0x1342005c00109ae 0x2c001835b004a) (w 0x405a809c8017 0xb1404284db0006 0x5f200ec0a30016 0x405a817b01a2)) (q (w 0xbac15b839a804b 0x4fc20d8327093a 0xbc01281d1005a 0xb5c04980290a9e) (w 0x58c16280030002 0x7400582050826 0x135c17580068017 0x760e180a2800f))) (q (q (w 0xa62278465040d 0x960b1809f0049 0x5c00080b50009 0x160b1817d02f6) (w 0x125c1078303038d 0xb5c2c3813d000a 0x5c014847f004a 0x405a817b02fa)) (q (w 0x134a00bc00302c6 0x90411e40258016 0x5c0e780d902be 0x74162800b0146) (w 0x5e00080250376 0x9426880c709b9 0x12200bc001002e 0x11c31582630162)))) (q (q (q (w 0x2d408280d30546 0x11c422b84730002 0xcbc1f680270206 0x1401580790032) (w 0x21416284f70206 0xc19781630462 0x73c0af82328033 0x6ac00280d903fa)) (q (w 0x1600081bb065e 0x2c162801909b6 0x660428003002e 0x5c19781d309cd) (w 0x2c00c85210006 0xdda00ec001016a 0x14840018017065e 0x640af80b50016))) (q (q (w 0xa600e800101b2 0xa3c0a6822f0755 0x3f41b9803b052a 0xa40f18119072a) (w 0x2c00c852105b2 0x740af8001016a 0x740e984ec803b 0x21419780190a42)) (q (w 0x2c0018001016a 0x1c000400b802e 0x4012800b01b2 0x17540a084f0800f) (w 0x13fc0a484f88017 0xc26b807d0016 0x38c335400b800e 0x81410980a102fe)))))) (q (q (q (q (q (w 0x2c26d81990416 0xd2403e8001016a 0x1c00980070006 0x1c027400b8006) (w 0xfb40fa8560802f 0xc197860b000a 0x135c1f28059004e 0x1c0aa80170016)) (q (w 0x1600380030026 0x154273831709d1 0xcbc00380050002 0x135c00b84db0006) (w 0xea005c007007e 0x126c2f7810f0726 0x1c03e84ef0202 0x13a200bc00b000a))) (q (q (w 0x6ec00281d30252 0x5c19780010016 0x5e00384db0006 0x1c27481010041) (w 0x6000800b000a 0x135c0008031002d 0x600180070026 0x1cc16f811f021a)) (q (w 0xf7402f81f901f6 0x39a001c00104ba 0xf5c12e80ef094e 0x1b2002c0010082) (w 0xe2003c4db0002 0x15a005c4c30002 0x5e27980138a82 0x4242d780530c49)))) (q (q (q (w 0x5c1f28205019e 0x1c08580030a02 0xe05180010016 0x1362009c0010025) (w 0x122200bc007003e 0x2f4008804500f2 0x334067829d0496 0x1427c40118136)) (q (w 0x4600380170022 0x185c0cd80690501 0x46c089804301ea 0x26c085825d02be) (w 0x4200cc0010a82 0x2c001810b0026 0x1428440118002 0xc00580170022))) (q (q (w 0x407984d68007 0x46048818e800b 0x1fa002c0050005 0x4240ce816904a6) (w 0x8141aa85df020e 0x1c019809b07ca 0x192401e811e8027 0x5c0b78010802f)) (q (w 0x189c0e78083001a 0x67c0f8837903fa 0x42c003818b01de 0x6c27c400d8002) (w 0x1400c8013001a 0xe26880030016 0x44c08b812d006d 0x1600080ff035e))))) (q (q (q (w 0xe00080090005 0x2600081a30ac5 0x1a005c00309a9 0x1a005c00b0602) (w 0x4085800b0012 0x2c001804e8017 0x150401181868017 0x42c001825d0492)) (q (w 0x4046400d8002 0x4e000810a8023 0x9b200bc001035d 0x403d40198002) (w 0x6e00584d88003 0xc26a80150011 0xb64004c2050016 0x1e01a80070026))) (q (w 0x135400780130011 0x1f40f081c109b6 0xe003801b0006 0x1344001800d09a5) (w 0x4c00280108007 0xc00c80170002 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2599273 : (runProg 5 (evenMask 217) (s2599273,get4 s2599273 0) p2599273).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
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
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h15 h28 h44 h52 h58 h59 h60 h64 h79 h100 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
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
  have u78 := (R (R (R Z3940 u14 14) u15 15) u79 79)
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u36 := (R (R (R Z3969 u15 15) u79 79) u100 100)
  have u53 := (R (R Z3975 u15 15) u79 79)
  have u117 := (R (R Z3976 u15 15) u79 79)
  have u51 := (R u60 (R u52 (R u36 Z2655 36) 52) 60)
  have u50 := (R u60 (R u52 (R u36 Z2661 36) 52) 60)
  have u56 := (R u60 (R u52 (R u36 Z2664 36) 52) 60)
  have u20 := (R u60 (R u52 (R u36 Z2667 36) 52) 60)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u185 := (R Z3833 u205 205)
  have u84 := (R (R (R Z3963 u15 15) u20 20) u79 79)
  have u114 := (R (R (R Z3973 u15 15) u50 50) u79 79)
  have u115 := (R (R (R Z3974 u15 15) u51 51) u79 79)
  have u120 := (R (R (R Z3977 u15 15) u56 56) u79 79)
  have u113 := (R u121 (R u115 (R u114 Z2516 114) 115) 121)
  have good : Claims4 f s2599273 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z1557,(R (R (R Z3180 u58 58) u64 64) u190 190),(R u1 Z5 1)⟩,⟨(R u78 Z491 78),(R u101 Z1938 101),Z3612,(R u78 Z491 78)⟩,⟨(R u115 (R u84 Z971 84) 115),Z2341,Z4124,(R u115 (R u84 Z971 84) 115)⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),(R u120 (R u114 Z2792 114) 120),(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R (R Z1314 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u65 Z68 65),(R Z1603 u79 79),Z3259,(R u65 Z68 65)⟩,⟨(R Z533 u15 15),Z2026,Z3765,(R Z533 u15 15)⟩,⟨(R u21 Z1077 21),(R u78 Z2373 78),(R u21 Z1077 21),(R u21 Z1077 21)⟩,⟨Z1375,(R u120 Z2889 120),Z1375,Z1375⟩⟩,⟨⟨(R u65 Z130 65),(R u36 Z1723 36),Z3321,(R u65 Z130 65)⟩,⟨Z613,(R u121 Z2109 121),(R (R Z3897 u15 15) u79 79),Z613⟩,⟨(R u21 Z1144 21),Z2414,(R u21 Z1144 21),(R u21 Z1144 21)⟩,⟨(R u21 Z1449 21),(R u121 Z2938 121),(R u21 Z1449 21),(R u21 Z1449 21)⟩⟩,⟨⟨(R u65 Z443 65),(R u52 (R u36 Z1834 36) 52),Z3498,(R u65 Z443 65)⟩,⟨Z822,(R (R (R Z2195 u44 44) u59 59) u171 171),Z4035,Z822⟩,⟨Z1235,(R (R (R (R (R Z2511 u17 17) u33 33) u50 50) u51 51) u53 53),Z1235,Z1235⟩,⟨Z1527,(R u121 Z3041 121),Z1527,Z1527⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1566,Z3206,(R u65 Z21 65)⟩,⟨(R u78 Z498 78),(R u37 Z1969 37),Z3665,(R u78 Z498 78)⟩,⟨(R u115 Z982 115),(R Z2354 u14 14),Z4140,(R u115 Z982 115)⟩,⟨Z1336,(R u114 Z2797 114),Z1336,Z1336⟩⟩,⟨⟨(R u1 Z90 1),(R (R (R Z1629 u28 28) u64 64) u160 160),Z3293,(R u1 Z90 1)⟩,⟨Z542,(R u120 Z2053 120),Z3810,Z542⟩,⟨(R u21 Z1085 21),Z2383,(R u21 Z1085 21),(R u21 Z1085 21)⟩,⟨Z1391,(R u120 Z2909 120),Z1391,Z1391⟩⟩,⟨⟨(R u36 Z156 36),(R u114 Z1757 114),Z3327,(R u36 Z156 36)⟩,⟨Z617,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3925,Z617⟩,⟨(R u85 Z1170 85),Z2435,(R u85 Z1170 85),(R u85 Z1170 85)⟩,⟨(R u85 Z1490 85),(R u121 (R Z2945 u113 113) 121),(R u85 Z1490 85),(R u85 Z1490 85)⟩⟩,⟨⟨Z459,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3517,Z459⟩,⟨(R u84 Z921 84),Z2250,Z4054,(R u84 Z921 84)⟩,⟨(R u57 Z1248 57),(R (R u114 (R Z2590 u113 113) 114) u116 116),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z1533,(R u57 Z3112 57),Z1533,Z1533⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z1579 u15 15),Z3210,(R u1 Z37 1)⟩,⟨(R u78 Z504 78),(R u101 Z1986 101),Z3697,(R u78 Z504 78)⟩,⟨(R u84 Z1036 84),(R u78 Z2362 78),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1340,(R u120 (R u115 Z2837 115) 120),Z1340,Z1340⟩⟩,⟨⟨(R u1 Z103 1),Z1640,Z3300,(R u1 Z103 1)⟩,⟨Z554,(R u57 Z2076 57),Z3820,Z554⟩,⟨(R u85 Z1109 85),Z2390,(R u85 Z1109 85),(R u85 Z1109 85)⟩,⟨(R u84 Z1425 84),(R u57 Z2925 57),(R u84 Z1425 84),(R u84 Z1425 84)⟩⟩,⟨⟨(R u78 Z288 78),(R u36 Z1770 36),Z3418,(R u78 Z288 78)⟩,⟨Z797,Z2165,(R (R Z3965 u15 15) u79 79),Z797⟩,⟨(R (R Z1205 u20 20) u56 56),(R (R (R Z2458 u44 44) u64 64) u176 176),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨Z1501,(R u121 (R u114 Z2980 114) 121),Z1501,Z1501⟩⟩,⟨⟨Z473,(R u37 Z1910 37),Z3524,Z473⟩,⟨(R u114 Z927 114),(R (R Z2273 u100 100) u124 124),Z4068,(R u114 Z927 114)⟩,⟨(R u121 Z1271 121),(R (R u115 (R Z2642 u113 113) 115) u116 116),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z1541,(R u121 Z3137 121),Z1541,Z1541⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1586,(R (R (R Z3234 u59 59) u64 64) u191 191),(R u1 Z44 1)⟩,⟨Z521,Z2011,Z3746,Z521⟩,⟨(R (R u84 Z1040 84) u116 116),(R u78 Z2368 78),(R (R u84 Z1040 84) u116 116),(R (R u84 Z1040 84) u116 116)⟩,⟨(R (R (R Z1364 u28 28) u59 59) u155 155),(R u120 Z2841 120),(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R (R Z1364 u28 28) u59 59) u155 155)⟩⟩,⟨⟨(R u65 Z117 65),Z1656,(R u120 Z3310 120),(R u65 Z117 65)⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u121 Z2096 121),Z3825,(R (R (R Z588 u28 28) u44 44) u140 140)⟩,⟨(R u21 Z1131 21),(R Z2406 u15 15),(R u21 Z1131 21),(R u21 Z1131 21)⟩,⟨(R u84 Z1434 84),(R u121 Z2931 121),(R u84 Z1434 84),(R u84 Z1434 84)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z1813 u97 97) u100 100),Z3488,(R u1 Z408 1)⟩,⟨(R u78 Z815 78),Z2170,(R (R Z3972 u15 15) u79 79),(R u78 Z815 78)⟩,⟨(R u84 Z1219 84),Z2484,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z1513,(R u121 Z3037 121),Z1513,Z1513⟩⟩,⟨⟨(R Z481 u14 14),(R u101 Z1933 101),Z3551,(R Z481 u14 14)⟩,⟨(R u84 Z967 84),(R u101 Z2320 101),Z4078,(R u84 Z967 84)⟩,⟨Z1288,Z2753,Z1288,Z1288⟩,⟨(R u78 Z1545 78),(R u121 Z3150 121),(R u78 Z1545 78),(R u78 Z1545 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1558,(R (R (R Z3181 u58 58) u64 64) u190 190),(R u1 Z9 1)⟩,⟨Z495,(R u101 Z1939 101),Z3613,Z495⟩,⟨(R u115 (R u84 Z972 84) 115),Z2343,Z4131,(R u115 (R u84 Z972 84) 115)⟩,⟨Z1325,(R u120 Z2793 120),Z1325,Z1325⟩⟩,⟨⟨(R u65 Z70 65),(R Z1605 u79 79),Z3260,(R u65 Z70 65)⟩,⟨(R Z534 u15 15),(R u36 Z2029 36),Z3769,(R Z534 u15 15)⟩,⟨(R u21 Z1080 21),(R u78 Z2374 78),(R u21 Z1080 21),(R u21 Z1080 21)⟩,⟨Z1388,(R u120 Z2895 120),Z1388,Z1388⟩⟩,⟨⟨Z141,(R u36 Z1727 36),Z3322,Z141⟩,⟨Z614,(R Z2112 u97 97),(R (R Z3919 u15 15) u79 79),Z614⟩,⟨(R u85 Z1156 85),Z2416,(R u85 Z1156 85),(R u85 Z1156 85)⟩,⟨(R u85 Z1475 85),(R u121 Z2940 121),(R u85 Z1475 85),(R u85 Z1475 85)⟩⟩,⟨⟨(R u65 Z447 65),(R (R (R u36 Z1840 36) u44 44) u164 164),Z3500,(R u65 Z447 65)⟩,⟨Z883,Z2219,Z4041,Z883⟩,⟨(R u57 Z1239 57),(R u114 Z2586 114),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u78 Z1529 78),Z3105,(R u78 Z1529 78),(R u78 Z1529 78)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1571,Z3207,(R u65 Z25 65)⟩,⟨Z500,(R u37 Z1970 37),Z3666,Z500⟩,⟨(R u84 Z1016 84),Z2356,Z4167,(R u84 Z1016 84)⟩,⟨Z1337,(R u114 Z2798 114),Z1337,Z1337⟩⟩,⟨⟨(R u1 Z91 1),(R (R (R Z1631 u28 28) u64 64) u160 160),Z3294,(R u1 Z91 1)⟩,⟨Z546,(R u57 Z2067 57),Z3813,Z546⟩,⟨(R u85 Z1103 85),Z2385,(R u85 Z1103 85),(R u85 Z1103 85)⟩,⟨Z1392,(R u120 (R Z2910 u116 116) 120),Z1392,Z1392⟩⟩,⟨⟨(R u84 Z175 84),(R u114 Z1758 114),Z3328,(R u84 Z175 84)⟩,⟨Z777,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3938,Z777⟩,⟨(R u85 Z1171 85),Z2439,(R u85 Z1171 85),(R u85 Z1171 85)⟩,⟨(R u85 Z1493 85),(R u121 (R u114 Z2977 114) 121),(R u85 Z1493 85),(R u85 Z1493 85)⟩⟩,⟨⟨Z462,Z1905,Z3519,Z462⟩,⟨(R u114 (R u84 Z922 84) 114),Z2253,Z4056,(R u114 (R u84 Z922 84) 114)⟩,⟨(R u57 Z1251 57),(R (R u114 (R Z2591 u113 113) 114) u116 116),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u78 Z1536 78),(R u57 Z3117 57),(R u78 Z1536 78),(R u78 Z1536 78)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1580,Z3211,(R u1 Z38 1)⟩,⟨Z512,(R u101 Z1996 101),Z3701,Z512⟩,⟨(R (R u84 Z1037 84) u116 116),(R u78 Z2365 78),(R (R u84 Z1037 84) u116 116),(R (R u84 Z1037 84) u116 116)⟩,⟨Z1341,(R u120 (R u115 Z2838 115) 120),Z1341,Z1341⟩⟩,⟨⟨(R u1 Z104 1),Z1653,(R u120 Z3304 120),(R u1 Z104 1)⟩,⟨(R Z560 u79 79),(R u57 Z2080 57),Z3821,(R Z560 u79 79)⟩,⟨(R u85 Z1111 85),Z2394,(R u85 Z1111 85),(R u85 Z1111 85)⟩,⟨Z1426,(R u57 Z2928 57),Z1426,Z1426⟩⟩,⟨⟨(R (R Z352 u69 69) u79 79),(R u36 Z1774 36),Z3424,(R (R Z352 u69 69) u79 79)⟩,⟨(R (R Z798 u14 14) u15 15),Z2166,(R (R Z3966 u15 15) u79 79),(R (R Z798 u14 14) u15 15)⟩,⟨(R u84 Z1213 84),(R (R (R Z2460 u44 44) u64 64) u176 176),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z1504,(R u121 (R u114 Z2981 114) 121),Z1504,Z1504⟩⟩,⟨⟨Z474,(R u37 Z1911 37),Z3525,Z474⟩,⟨(R u114 Z929 114),(R u37 Z2278 37),Z4069,(R u114 Z929 114)⟩,⟨(R u121 Z1274 121),(R (R u115 (R Z2643 u113 113) 115) u116 116),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u78 Z1542 78),(R u121 Z3138 121),(R u78 Z1542 78),(R u78 Z1542 78)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1588,(R (R (R Z3236 u59 59) u64 64) u191 191),(R u1 Z45 1)⟩,⟨Z522,(R u36 Z2016 36),Z3747,Z522⟩,⟨(R (R u84 Z1041 84) u116 116),(R u78 Z2370 78),(R (R u84 Z1041 84) u116 116),(R (R u84 Z1041 84) u116 116)⟩,⟨(R (R (R Z1365 u28 28) u59 59) u155 155),(R u115 Z2849 115),(R (R (R Z1365 u28 28) u59 59) u155 155),(R (R (R Z1365 u28 28) u59 59) u155 155)⟩⟩,⟨⟨(R u65 Z118 65),Z1657,Z3317,(R u65 Z118 65)⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u121 Z2100 121),Z3854,(R (R (R Z589 u28 28) u44 44) u140 140)⟩,⟨(R u21 Z1133 21),Z2409,(R u21 Z1133 21),(R u21 Z1133 21)⟩,⟨(R u84 Z1437 84),(R u121 Z2933 121),(R u84 Z1437 84),(R u84 Z1437 84)⟩⟩,⟨⟨(R u1 Z420 1),(R u52 (R u36 Z1821 36) 52),Z3489,(R u1 Z420 1)⟩,⟨(R u78 Z816 78),(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R Z3979 u15 15) u79 79),(R u78 Z816 78)⟩,⟨(R u120 (R u84 Z1221 84) 120),Z2485,(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨Z1515,(R u121 Z3038 121),Z1515,Z1515⟩⟩,⟨⟨(R u78 Z486 78),(R u101 Z1934 101),Z3602,(R u78 Z486 78)⟩,⟨(R u84 Z968 84),Z2329,Z4114,(R u84 Z968 84)⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R Z2776 u50 50) u53 53) u56 56),(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R Z1310 u28 28) u58 58) u154 154)⟩,⟨(R u78 Z1546 78),Z3158,(R u78 Z1546 78),(R u78 Z1546 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1560,(R (R (R Z3184 u58 58) u64 64) u190 190),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨(R u78 Z496 78),(R u37 Z1959 37),Z3661,(R u78 Z496 78)⟩,⟨(R u115 Z980 115),Z2346,Z4132,(R u115 Z980 115)⟩,⟨Z1328,(R u120 Z2794 120),Z1328,Z1328⟩⟩,⟨⟨(R u65 Z71 65),Z1609,Z3263,(R u65 Z71 65)⟩,⟨(R Z538 u15 15),(R u120 Z2045 120),Z3773,(R Z538 u15 15)⟩,⟨(R u21 Z1081 21),(R u78 Z2375 78),(R u21 Z1081 21),(R u21 Z1081 21)⟩,⟨Z1389,(R u120 (R Z2906 u116 116) 120),Z1389,Z1389⟩⟩,⟨⟨(R u36 Z150 36),(R u114 Z1755 114),Z3323,(R u36 Z150 36)⟩,⟨Z615,Z2117,Z3923,Z615⟩,⟨(R u85 Z1157 85),Z2420,(R u85 Z1157 85),(R u85 Z1157 85)⟩,⟨(R u85 Z1482 85),(R u121 Z2941 121),(R u85 Z1482 85),(R u85 Z1482 85)⟩⟩,⟨⟨(R u65 Z450 65),(R u37 Z1879 37),Z3501,(R u65 Z450 65)⟩,⟨(R (R (R Z906 u17 17) u20 20) u50 50),Z2220,Z4049,(R (R (R Z906 u17 17) u20 20) u50 50)⟩,⟨(R u57 Z1242 57),(R (R u114 (R Z2588 u113 113) 114) u116 116),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z1530,(R u57 Z3106 57),Z1530,Z1530⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R Z1574 u15 15),Z3208,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨(R u78 Z502 78),(R u37 Z1972 37),Z3668,(R u78 Z502 78)⟩,⟨(R u84 Z1020 84),(R u78 Z2359 78),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1338,Z2806,Z1338,Z1338⟩⟩,⟨⟨(R u1 Z92 1),(R (R (R Z1632 u28 28) u64 64) u160 160),(R u120 Z3298 120),(R u1 Z92 1)⟩,⟨Z547,(R u57 Z2070 57),Z3816,Z547⟩,⟨(R u85 Z1104 85),Z2387,(R u85 Z1104 85),(R u85 Z1104 85)⟩,⟨Z1393,(R u120 (R Z2911 u116 116) 120),Z1393,Z1393⟩⟩,⟨⟨(R u84 Z181 84),(R (R Z1760 u97 97) u100 100),Z3412,(R u84 Z181 84)⟩,⟨Z795,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3939,Z795⟩,⟨Z1180,Z2450,Z1180,Z1180⟩,⟨Z1496,(R u121 Z2978 121),Z1496,Z1496⟩⟩,⟨⟨Z463,(R u37 Z1907 37),Z3521,Z463⟩,⟨(R u114 (R u84 Z924 84) 114),Z2256,Z4063,(R u114 (R u84 Z924 84) 114)⟩,⟨(R u121 Z1265 121),(R u115 Z2639 115),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u78 Z1538 78),(R u57 Z3118 57),(R u78 Z1538 78),(R u78 Z1538 78)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1583,(R (R (R Z3232 u59 59) u64 64) u191 191),(R u1 Z39 1)⟩,⟨Z515,(R u101 Z1997 101),Z3703,Z515⟩,⟨(R (R u84 Z1038 84) u116 116),Z2366,(R (R u84 Z1038 84) u116 116),(R (R u84 Z1038 84) u116 116)⟩,⟨Z1353,(R u120 (R u115 Z2839 115) 120),Z1353,Z1353⟩⟩,⟨⟨(R u65 Z115 65),Z1654,(R u120 Z3305 120),(R u65 Z115 65)⟩,⟨Z565,(R Z2086 u33 33),Z3823,Z565⟩,⟨Z1128,Z2399,Z1128,Z1128⟩,⟨(R u84 Z1428 84),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R u84 Z1428 84),(R u84 Z1428 84)⟩⟩,⟨⟨Z403,(R u115 Z1808 115),Z3427,Z403⟩,⟨(R (R Z801 u14 14) u15 15),Z2168,(R (R Z3970 u15 15) u79 79),(R (R Z801 u14 14) u15 15)⟩,⟨(R u120 (R u84 Z1215 84) 120),(R (R (R Z2461 u44 44) u64 64) u176 176),(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩,⟨Z1507,(R u121 Z2982 121),Z1507,Z1507⟩⟩,⟨⟨Z475,(R u37 Z1913 37),Z3545,Z475⟩,⟨Z936,(R u37 Z2281 37),Z4070,Z936⟩,⟨(R u121 Z1277 121),(R (R u115 (R Z2644 u113 113) 115) u116 116),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u78 Z1543 78),(R u121 Z3143 121),(R u78 Z1543 78),(R u78 Z1543 78)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1592,Z3252,(R u65 Z64 65)⟩,⟨Z528,(R u36 Z2022 36),Z3752,Z528⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u78 Z2371 78),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R (R (R Z1366 u28 28) u59 59) u155 155),(R u115 Z2850 115),(R (R (R Z1366 u28 28) u59 59) u155 155),(R (R (R Z1366 u28 28) u59 59) u155 155)⟩⟩,⟨⟨(R u65 Z127 65),Z1658,Z3318,(R u65 Z127 65)⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u121 Z2102 121),Z3866,(R (R (R Z590 u28 28) u44 44) u140 140)⟩,⟨(R u21 Z1140 21),Z2411,(R u21 Z1140 21),(R u21 Z1140 21)⟩,⟨(R Z1443 u124 124),(R u121 Z2934 121),(R Z1443 u124 124),(R Z1443 u124 124)⟩⟩,⟨⟨(R u65 Z434 65),(R u36 Z1822 36),Z3491,(R u65 Z434 65)⟩,⟨(R u78 Z817 78),(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R Z3980 u15 15) u79 79),(R u78 Z817 78)⟩,⟨(R u120 Z1223 120),Z2486,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z1518,(R u121 (R u115 Z3039 115) 121),Z1518,Z1518⟩⟩,⟨⟨Z488,(R u101 Z1936 101),Z3608,Z488⟩,⟨(R u115 (R u84 Z969 84) 115),Z2332,Z4115,(R u115 (R u84 Z969 84) 115)⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),(R u120 (R u114 Z2790 114) 120),(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R Z1311 u28 28) u58 58) u154 154)⟩,⟨Z1553,Z3178,Z1553,Z1553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1562,Z3205,(R u65 Z19 65)⟩,⟨(R u78 Z497 78),(R u37 Z1961 37),Z3663,(R u78 Z497 78)⟩,⟨(R u115 Z981 115),(R Z2351 u14 14),Z4139,(R u115 Z981 115)⟩,⟨Z1335,(R u120 Z2795 120),Z1335,Z1335⟩⟩,⟨⟨Z88,(R (R (R Z1628 u28 28) u64 64) u160 160),(R u120 Z3292 120),Z88⟩,⟨Z541,(R u120 Z2051 120),Z3774,Z541⟩,⟨(R u21 Z1083 21),Z2382,(R u21 Z1083 21),(R u21 Z1083 21)⟩,⟨Z1390,(R u120 (R Z2907 u116 116) 120),Z1390,Z1390⟩⟩,⟨⟨(R u36 Z154 36),Z1756,Z3325,(R u36 Z154 36)⟩,⟨Z616,Z2135,Z3924,Z616⟩,⟨(R u85 Z1159 85),Z2425,(R u85 Z1159 85),(R u85 Z1159 85)⟩,⟨(R u85 Z1488 85),(R u121 Z2944 121),(R u85 Z1488 85),(R u85 Z1488 85)⟩⟩,⟨⟨Z455,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3505,Z455⟩,⟨(R u84 Z920 84),Z2222,Z4050,(R u84 Z920 84)⟩,⟨(R u57 Z1245 57),(R (R u114 (R Z2589 u113 113) 114) u116 116),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u78 Z1532 78),(R u57 Z3111 57),(R u78 Z1532 78),(R u78 Z1532 78)⟩⟩⟩,⟨⟨⟨Z35,(R Z1577 u15 15),Z3209,Z35⟩,⟨(R u78 Z503 78),(R u101 Z1985 101),Z3670,(R u78 Z503 78)⟩,⟨(R u84 Z1029 84),Z2361,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1339,(R (R (R Z2829 u51 51) u53 53) u56 56),Z1339,Z1339⟩⟩,⟨⟨(R u1 Z102 1),Z1636,(R u120 Z3299 120),(R u1 Z102 1)⟩,⟨Z548,(R u57 Z2074 57),Z3817,Z548⟩,⟨(R u85 Z1106 85),Z2388,(R u85 Z1106 85),(R u85 Z1106 85)⟩,⟨(R u84 Z1422 84),(R u57 Z2924 57),(R u84 Z1422 84),(R u84 Z1422 84)⟩⟩,⟨⟨(R u84 Z184 84),Z1765,Z3415,(R u84 Z184 84)⟩,⟨Z796,(R (R (R Z2143 u44 44) u58 58) u170 170),(R (R Z3964 u15 15) u79 79),Z796⟩,⟨Z1182,(R (R (R Z2456 u44 44) u64 64) u176 176),Z1182,Z1182⟩,⟨Z1500,(R u121 Z2979 121),Z1500,Z1500⟩⟩,⟨⟨Z469,(R u37 Z1908 37),Z3522,Z469⟩,⟨(R u114 (R u84 Z925 84) 114),Z2262,Z4064,(R u114 (R u84 Z925 84) 114)⟩,⟨(R u121 Z1268 121),(R (R u115 (R Z2641 u113 113) 115) u116 116),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u78 Z1540 78),(R u121 Z3132 121),(R u78 Z1540 78),(R u78 Z1540 78)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1584,(R (R (R Z3233 u59 59) u64 64) u191 191),(R u1 Z43 1)⟩,⟨Z520,(R u101 Z2000 101),Z3742,Z520⟩,⟨(R (R u84 Z1039 84) u116 116),Z2367,(R (R u84 Z1039 84) u116 116),(R (R u84 Z1039 84) u116 116)⟩,⟨(R (R (R Z1363 u28 28) u59 59) u155 155),(R u120 Z2840 120),(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R (R Z1363 u28 28) u59 59) u155 155)⟩⟩,⟨⟨(R u65 Z116 65),Z1655,Z3306,(R u65 Z116 65)⟩,⟨Z566,(R u121 Z2093 121),Z3824,Z566⟩,⟨(R u21 Z1130 21),(R Z2404 u15 15),(R u21 Z1130 21),(R u21 Z1130 21)⟩,⟨(R u84 Z1431 84),(R u121 Z2930 121),(R u84 Z1431 84),(R u84 Z1431 84)⟩⟩,⟨⟨Z405,(R u115 Z1811 115),Z3473,Z405⟩,⟨(R u78 Z814 78),Z2169,(R (R Z3971 u15 15) u79 79),(R u78 Z814 78)⟩,⟨(R u120 Z1217 120),Z2483,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z1511,(R u121 (R u115 Z3036 115) 121),Z1511,Z1511⟩⟩,⟨⟨Z479,(R u101 Z1932 101),Z3546,Z479⟩,⟨(R (R (R Z959 u17 17) u20 20) u51 51),(R u37 Z2287 37),Z4077,(R (R (R Z959 u17 17) u20 20) u51 51)⟩,⟨(R u121 Z1280 121),(R u115 (R Z2646 u113 113) 115),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z1544,(R u121 Z3144 121),Z1544,Z1544⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1597,Z3258,(R u65 Z65 65)⟩,⟨Z532,(R u36 Z2024 36),Z3756,Z532⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2372,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨Z1372,(R u115 Z2851 115),Z1372,Z1372⟩⟩,⟨⟨(R u65 Z129 65),Z1712,Z3319,(R u65 Z129 65)⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u121 Z2106 121),Z3868,(R (R (R Z591 u28 28) u44 44) u140 140)⟩,⟨(R u21 Z1142 21),Z2413,(R u21 Z1142 21),(R u21 Z1142 21)⟩,⟨Z1447,(R u121 Z2935 121),Z1447,Z1447⟩⟩,⟨⟨(R u65 Z441 65),(R u52 (R u36 Z1824 36) 52),Z3495,(R u65 Z441 65)⟩,⟨(R u78 Z819 78),(R (R (R Z2194 u44 44) u59 59) u171 171),Z4034,(R u78 Z819 78)⟩,⟨(R u120 (R u84 Z1226 84) 120),Z2487,(R u120 (R u84 Z1226 84) 120),(R u120 (R u84 Z1226 84) 120)⟩,⟨(R Z1524 u14 14),(R u121 (R u115 Z3040 115) 121),(R Z1524 u14 14),(R Z1524 u14 14)⟩⟩,⟨⟨Z489,(R u101 Z1937 101),Z3609,Z489⟩,⟨(R u84 Z970 84),Z2335,Z4123,(R u84 Z970 84)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R u120 (R u114 Z2791 114) 120),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨Z1554,(R (R (R Z3179 u58 58) u64 64) u190 190),Z1554,Z1554⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2599273 ok2599273)
