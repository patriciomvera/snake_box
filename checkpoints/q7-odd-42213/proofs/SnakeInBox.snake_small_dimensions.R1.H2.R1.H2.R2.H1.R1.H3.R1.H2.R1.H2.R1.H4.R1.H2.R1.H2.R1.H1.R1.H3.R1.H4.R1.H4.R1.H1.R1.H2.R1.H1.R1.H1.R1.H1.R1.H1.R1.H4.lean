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
private def s2723430 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227987) (lf 57349) (lf 57349)) (lf 2751782949) (lf 47834057990151) (lf 495452590436827174)) (node (node (lf 92919001391241) (lf 1884262) (lf 92919001391241) (lf 92919001391241)) (lf 35737416622121) (lf 6375989263) (lf 132507192107217)) (node (node (lf 12147925125) (lf 138553901154406) (lf 12147925125) (lf 12147925125)) (lf 34088551759894) (lf 1761367) (lf 68727731888189)) (node (lf 990895282853150860) (lf 12685058221) (lf 16980353229) (lf 3293461))) (node (node (node (lf 4630814725) (lf 3342691) (lf 4630814725) (lf 4630814725)) (lf 828759099802173576) (lf 14564335815) (lf 1621357445350457384)) (node (node (lf 113261375774854) (lf 105565196386356) (lf 113261375774854) (lf 113261375774854)) (lf 132504104607919) (lf 53331750395921) (lf 1007667)) (node (lf 100615582834835) (lf 101717107875993) (lf 123709622509721) (lf 2089087)) (node (lf 123708011454617) (lf 11732696719620923899950) (lf 140202833862871) (lf 3227941))) (node (node (node (lf 4764852231) (lf 3342715) (lf 4764852231) (lf 4764852231)) (lf 4094009357) (lf 181425459019852) (lf 1080994217999302828)) (node (node (lf 3025491222364862709779) (lf 139650191573046) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 3691405331) (lf 132506252353681) (lf 2056371)) (node (lf 88520954929301) (lf 4501284810151336230938) (lf 14967070931) (lf 9408965512754617893054)) (node (lf 125906229469349) (lf 35738289143840) (lf 141302345474257) (lf 3309873))) (node (node (node (lf 22541129293831) (lf 116558433779736) (lf 22541129293831) (lf 22541129293831)) (lf 7449468967) (lf 15906513101) (lf 132507191861423)) (node (node (lf 46732801122309) (lf 123159664394326) (lf 46732801122309) (lf 46732801122309)) (lf 99517816152213) (lf 1744981) (lf 16577650871)) (node (lf 155037179789339) (lf 68723570810925) (lf 12839492372788973043788) (lf 3162371)) (node (lf 10847144907794660253702) (lf 9445602263833815416992) (lf 59930162274341) (lf 3227973)))) (node (node (node (node (lf 1106053) (lf 3277149) (lf 1106053) (lf 1106053)) (lf 216195324652584968) (lf 15503843527) (lf 1108016365720846502)) (node (node (lf 1207006484530044932) (lf 98967321215016) (lf 1207006484530044932) (lf 1207006484530044932)) (lf 35737416605737) (lf 14966989007) (lf 141303419347153)) (node (node (lf 7822230218758660702340) (lf 139654889193596) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 105015642742935) (lf 47834259308566) (lf 68727664771132)) (node (lf 53330676293657) (lf 9298023808194401697964) (lf 69825498701915) (lf 3277079))) (node (node (node (lf 13221568645) (lf 3342697) (lf 13221568645) (lf 13221568645)) (lf 483375) (lf 14027366537) (lf 68727060930605)) (node (node (lf 6493974569610265067656) (lf 126455917625396) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 106114751766673) (lf 15101206735) (lf 67076786634802)) (node (lf 118209782161559) (lf 106115288604825) (lf 14564368537) (lf 69827176546366)) (node (lf 29140078370853) (lf 106115691372719) (lf 1008928926708973774) (lf 3211559))) (node (node (node (lf 10134560903) (lf 117657408552976) (lf 10134560903) (lf 10134560903)) (lf 15906250925) (lf 14631420108) (lf 69826572574823)) (node (node (lf 10403111059) (lf 125357211287616) (lf 10403111059) (lf 10403111059)) (lf 12148170899) (lf 6107603027) (lf 9224480056518695862450)) (node (lf 119307817394327) (lf 12819325083) (lf 9224371956933029675162) (lf 141304358904033)) (node (lf 125905692565637) (lf 106115691389105) (lf 9445746397716005126304) (lf 3178813))) (node (node (node (lf 22541666230281) (lf 126454038577176) (lf 22541666230281) (lf 22541666230281)) (lf 11879702695) (lf 15906611405) (lf 1144046262788341966)) (node (node (lf 10268876947) (lf 138552827412566) (lf 10268876947) (lf 10268876947)) (lf 103915996881045) (lf 46734747664404) (lf 8389615675)) (node (lf 119859250946194) (lf 106115557187765) (lf 139103053766869) (lf 3252619)) (node (lf 100616656707719) (lf 55531042021381) (lf 1099008066820260036) (lf 3260743)))) (node (node (node (node (lf 1089541) (lf 3277151) (lf 1089541) (lf 1089541)) (lf 101716168335497) (lf 15503777927) (lf 9076870067985174806694)) (node (node (lf 13758472325) (lf 117659019165736) (lf 13758472325) (lf 13758472325)) (lf 62126769446953) (lf 13893165199) (lf 1153054011731837136)) (node (lf 30238247673863) (lf 9076626847213796245654) (lf 9076798002144061571222) (lf 141304224522429)) (node (lf 1297089473536073744) (lf 35738356211759) (lf 69825364451415) (lf 3244315))) (node (node (node (lf 13221666949) (lf 3211631) (lf 13221666949) (lf 13221666949)) (lf 1532079) (lf 972891882010476680) (lf 139104396091621)) (node (node (lf 7674638256168252850312) (lf 105565330604086) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 132503030800529) (lf 15101206733) (lf 2007251)) (node (lf 963870385950048390) (lf 864792845495894168) (lf 6376104027) (lf 141304358756543)) (node (lf 55528894341157) (lf 140200551833775) (lf 53332690051153) (lf 3195179))) (node (node (node (lf 11208351879) (lf 131951059927056) (lf 11208351879) (lf 11208351879)) (lf 15906349229) (lf 7315529805) (lf 69826438291503)) (node (node (lf 7748434236364146507923) (lf 139650862661696) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1482805) (lf 12470404365078758055954) (lf 16443547861)) (node (lf 6789122479188201341064) (lf 9224227824150620029082) (lf 68725718605909) (lf 141304224686273)) (node (lf 1026919682631049348) (lf 141300197744801) (lf 194620404039779) (lf 3211583))) (node (node (node (lf 92919001325703) (lf 1376296) (lf 92919001325703) (lf 92919001325703)) (lf 12819226791) (lf 1695823) (lf 1974385)) (node (node (lf 14295408787) (lf 131956428636256) (lf 14295408787) (lf 14295408787)) (lf 9002839869819446395028) (lf 117112149942421) (lf 17114833147)) (node (lf 10403094669) (lf 139100906021045) (lf 139103322218709) (lf 3326211)) (node (lf 127005338427527) (lf 15369674949) (lf 9003074083391570215076) (lf 3195211)))) (node (node (node (node (lf 4630585349) (lf 3162467) (lf 4630585349) (lf 4630585349)) (lf 6789194545579406164104) (lf 1035945575865442438) (lf 843817)) (node (node (lf 96216999387271) (lf 131952670539816) (lf 96216999387271) (lf 96216999387271)) (lf 106114751783081) (lf 1712209) (lf 1153054011731607728)) (node (lf 47832446984199) (lf 101717107974313) (lf 123709622509781) (lf 9445872513900345000124)) (node (lf 12953329809) (lf 69823216672815) (lf 12913288357382577635406) (lf 3293473))) (node (node (node (lf 1543577607) (lf 3342703) (lf 1543577607) (lf 1543577607)) (lf 4094042157) (lf 118761216049288) (lf 139104396091565)) (node (node (lf 3422724115) (lf 125356540198966) (lf 3422724115) (lf 3422724115)) (lf 3691421747) (lf 123709085556881) (lf 2023635)) (node (lf 17593863946260) (lf 4094124083) (lf 4501428942933745877018) (lf 9445881521099734106302)) (node (lf 99517413531813) (lf 1581121) (lf 53332622934048) (lf 3326251))) (node (node (node (lf 13356032135) (lf 92369177608216) (lf 13356032135) (lf 13356032135)) (lf 4228259887) (lf 7315628109) (lf 132507192058063)) (node (node (lf 46732801122323) (lf 126458065109076) (lf 46732801122323) (lf 46732801122323)) (lf 32988906012708) (lf 14698602707) (lf 17114783959)) (node (lf 7969822190145161576584) (lf 68723570860085) (lf 68725718556749) (lf 1157564759124345024)) (node (lf 56628540153895) (lf 9445602264933595545776) (lf 6778806341) (lf 3326271))) (node (node (node (lf 9731907717) (lf 1736788) (lf 9731907717) (lf 9731907717)) (lf 16040583343) (lf 6375989319) (lf 62129856716849)) (node (node (lf 14295441557) (lf 131956697071716) (lf 14295441557) (lf 14295441557)) (lf 34638307680279) (lf 9003002018649834406036) (lf 17114816699)) (node (lf 846764701211852940) (lf 139101174472885) (lf 16980386013) (lf 3260685)) (node (lf 1035927981531652230) (lf 125908377182341) (lf 7449927719) (lf 3342667))))) (node (node (node (node (node (lf 155653) (lf 3277139) (lf 155653) (lf 155653)) (lf 3288670247) (lf 56630687883271) (lf 131407143297191)) (node (node (lf 10268844169) (lf 1966192) (lf 10268844169) (lf 10268844169)) (lf 35737416622097) (lf 7449731087) (lf 132507192107185)) (node (node (lf 14295408773) (lf 139653412798566) (lf 14295408773) (lf 14295408773)) (lf 105015777091751) (lf 52232641372183) (lf 68726792364093)) (node (lf 1318945) (lf 139100905971885) (lf 9298167940976811344076) (lf 3326229))) (node (node (node (lf 9463472261) (lf 3178857) (lf 9463472261) (lf 9463472261)) (lf 828759099802157192) (lf 14027382921) (lf 1941613)) (node (node (lf 44533509398537) (lf 116560312827956) (lf 44533509398537) (lf 44533509398537)) (lf 106114751766697) (lf 62128917192721) (lf 811091)) (node (lf 118207768879251) (lf 106115288703145) (lf 14564384921) (lf 69827243532351)) (node (lf 123708011454609) (lf 11732696719070832541742) (lf 140202833862863) (lf 3309861))) (node (node (node (lf 2617434119) (lf 83572547584016) (lf 2617434119) (lf 2617434119)) (lf 7315365933) (lf 1695949) (lf 1135039063399170220)) (node (node (lf 10134659219) (lf 116561118134336) (lf 10134659219) (lf 10134659219)) (lf 11289668611578937106450) (lf 8855446076609906966672) (lf 1859795)) (node (lf 119307280507029) (lf 12819341499) (lf 16846151899) (lf 141304359002353)) (node (lf 125905424130181) (lf 35738289045536) (lf 9445746397716005191888) (lf 3277107))) (node (node (node (lf 22541666164743) (lf 117657945423896) (lf 22541666164743) (lf 22541666164743)) (lf 4228243471) (lf 14832738501) (lf 140203773452495)) (node (node (lf 10182836929063844724740) (lf 125358687682646) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 103916265447589) (lf 51132995510293) (lf 2056315)) (node (lf 12550627475) (lf 11658630518499585720364) (lf 123709890978005) (lf 3187075)) (node (lf 100617059377319) (lf 1613893) (lf 486444291670442020) (lf 3293509)))) (node (node (node (node (lf 1204357) (lf 3293533) (lf 1204357) (lf 1204357)) (lf 97318121824421) (lf 13893165191) (lf 1071983720075411622)) (node (node (lf 9731940485) (lf 100066832859176) (lf 9731940485) (lf 9731940485)) (lf 35737416605713) (lf 16040730831) (lf 141303419347121)) (node (lf 1237015) (lf 7010591510958326464662) (lf 51682885550102) (lf 68726725247036)) (node (lf 53330676293649) (lf 1564735) (lf 53332690001999) (lf 3293463))) (node (node (node (lf 11074117765) (lf 3178861) (lf 11074117765) (lf 11074117765)) (lf 163831125229612) (lf 14564237449) (lf 68726792429645)) (node (node (lf 7674566190327676371080) (lf 131953475846196) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 132504104607917) (lf 16174948559) (lf 2023669)) (node (lf 118209782145171) (lf 864792845495992488) (lf 15101272217) (lf 69827176415294)) (node (lf 29139809902597) (lf 140200686117047) (lf 1144037465621479630) (lf 3227943))) (node (node (node (lf 11208302727) (lf 123154966773776) (lf 11208302727) (lf 11208302727)) (lf 12684992677) (lf 1679437) (lf 69826572574799)) (node (node (lf 12013723795) (lf 126456722931776) (lf 12013723795) (lf 12013723795)) (lf 12550856883) (lf 5704933395) (lf 16980549861)) (node (lf 101715094462601) (lf 16845889723) (lf 1810525) (lf 141304358904001)) (node (lf 125906229436549) (lf 106115691389089) (lf 9445746397715736690848) (lf 3244349))) (node (node (node (lf 9740061023700435124228) (lf 131951596797976) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 12819243183) (lf 14832738445) (lf 1080995317645164718)) (node (node (lf 99516071190675) (lf 139652339056726) (lf 99516071190675) (lf 99516071190675)) (lf 6936804533563976614036) (lf 50583239688212) (lf 8523833435)) (node (lf 10805797013) (lf 12953559227) (lf 14832853205) (lf 3260675)) (node (lf 127005875314855) (lf 1459221259950268420) (lf 1099008066820260004) (lf 3293511)))) (node (node (node (node (lf 872488965) (lf 3293535) (lf 872488965) (lf 872488965)) (lf 101716705222821) (lf 127008023109831) (lf 843877)) (node (node (lf 13758734477) (lf 123156577386536) (lf 13758734477) (lf 13758734477)) (lf 62126769446929) (lf 16040845519) (lf 1153054011731837104)) (node (lf 47830433718279) (lf 9076653869361651826838) (lf 9076770979996205891734) (lf 139104127525053)) (node (lf 10805780625) (lf 69823350956087) (lf 69825364418639) (lf 3293467))) (node (node (node (lf 13221798021) (lf 3244399) (lf 13221798021) (lf 13221798021)) (lf 12483674284) (lf 114362498449544) (lf 132507057823949)) (node (node (lf 7674638256168252833928) (lf 116560447045686) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 132504104607889) (lf 16174948557) (lf 2007219)) (node (lf 1253401) (lf 864792845361676440) (lf 6241869907) (lf 140204578824383)) (node (lf 55528894275589) (lf 864796144299327662) (lf 53332690051105) (lf 3244331))) (node (node (node (lf 13355835527) (lf 138548129792016) (lf 13355835527) (lf 13355835527)) (lf 15906218125) (lf 6241755205) (lf 69826438094895)) (node (node (lf 1220629) (lf 117661971955796) (lf 1220629) (lf 1220629)) (lf 33538661834773) (lf 14430150867) (lf 16443547829)) (node (lf 7969714099905612644488) (lf 1548349) (lf 53332555767885) (lf 141304224555201)) (node (lf 1368103) (lf 141300197695665) (lf 15504023779) (lf 3244351))) (node (node (node (lf 10268778631) (lf 1474612) (lf 10268778631) (lf 10268778631)) (lf 11745419407) (lf 5436465223) (lf 7584211053)) (node (node (lf 117110136283283) (lf 138553498501216) (lf 117110136283283) (lf 117110136283283)) (lf 9002857884217955877012) (lf 121510599237781) (lf 16980599003)) (node (lf 10805747853) (lf 16980091067) (lf 15101305045) (lf 3350935)) (node (lf 127005875298439) (lf 14295801989) (lf 1099008066820014244) (lf 3244363)))) (node (node (node (node (lf 2483134469) (lf 3195235) (lf 2483134469) (lf 2483134469)) (lf 828759099802173604) (lf 14027382981) (lf 925797)) (node (node (lf 113811198713999) (lf 138549740404776) (lf 113811198713999) (lf 113811198713999)) (lf 97318524493969) (lf 62128917192783) (lf 1153054011597390000)) (node (lf 10256632912558071889926) (lf 101717107974297) (lf 14564384981) (lf 9445872513899808129212)) (node (lf 15100813457) (lf 11732417495893935570990) (lf 123710025195735) (lf 3326241))) (node (node (node (lf 2617319431) (lf 3252619) (lf 2617319431) (lf 2617319431)) (lf 7315267629) (lf 647245) (lf 132507057627309)) (node (node (lf 5570207763) (lf 126456051843126) (lf 5570207763) (lf 5570207763)) (lf 3959857203) (lf 16175079633) (lf 2023603)) (node (lf 13745371906056) (lf 8254890043) (lf 14967087323) (lf 9445881521099733975230)) (node (lf 95119098552453) (lf 35738356260897) (lf 53332622835744) (lf 3178801))) (node (node (node (lf 7305658333200028598407) (lf 98966247473176) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 7449485359) (lf 3984911095072614285324) (lf 132507192058031)) (node (node (lf 29138736029701) (lf 131955623329876) (lf 29138736029701) (lf 29138736029701)) (lf 32988906012692) (lf 14430134419) (lf 17114783927)) (node (lf 7969822190145161560200) (lf 35738221977645) (lf 12839366271999406669900) (lf 1157564759124213952)) (node (lf 30239724199943) (lf 9445602264933595545760) (lf 55531981545509) (lf 3350935))) (node (node (node (lf 92919001325701) (lf 1753174) (lf 92919001325701) (lf 92919001325701)) (lf 16040452239) (lf 7449731143) (lf 7583965233)) (node (node (lf 99516071190661) (lf 138553766936676) (lf 99516071190661) (lf 99516071190661)) (lf 34088551858214) (lf 9002984002601856041108) (lf 16846119099)) (node (lf 990879889287708812) (lf 12953559213) (lf 139103053717709) (lf 3293455)) (node (lf 1384489) (lf 1026937276964839556) (lf 6912794663) (lf 3211601))))) (node (node (node (node (node (lf 155655) (lf 3178845) (lf 155655) (lf 155655)) (lf 26940786647049) (lf 1468229558850871302) (lf 135805189808295)) (node (node (lf 11342585993) (lf 2064508) (lf 11342585993) (lf 11342585993)) (lf 62126769446959) (lf 4058707078566841466894) (lf 141303419363505)) (node (node (lf 14295670933) (lf 138554572243056) (lf 14295670933) (lf 14295670933)) (lf 105015777091735) (lf 51682885648454) (lf 68727664902236)) (node (lf 35736342700049) (lf 16980091061) (lf 1826911) (lf 3211543))) (node (node (node (lf 10000343173) (lf 3211625) (lf 10000343173) (lf 10000343173)) (lf 385069) (lf 14564253833) (lf 68727060930661)) (node (node (lf 2951695233922430500872) (lf 123157382692916) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 97318390276241) (lf 12396716473473078771788) (lf 811059)) (node (lf 100615582834823) (lf 106115288703129) (lf 15101272277) (lf 69826438225983)) (node (lf 1008911880453030032) (lf 106115691405495) (lf 140202699612375) (lf 3326245))) (node (node (node (lf 4764917767) (lf 1179664) (lf 4764917767) (lf 4764917767)) (lf 11879686309) (lf 1794253) (lf 1135037413527748780)) (node (node (lf 12013707411) (lf 117660629778496) (lf 12013707411) (lf 12013707411)) (lf 12282405043) (lf 1728595) (lf 1859763)) (node (lf 88520954929289) (lf 12685107355) (lf 14967070875) (lf 141304359002337)) (node (lf 99517413499013) (lf 35738154827808) (lf 8302034753247350751392) (lf 3309875))) (node (node (node (lf 13745036271621) (lf 123155503644696) (lf 13745036271621) (lf 13745036271621)) (lf 7449600047) (lf 15906480325) (lf 140203773452463)) (node (node (lf 10182981044251920580612) (lf 126458199326806) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 103916265447573) (lf 50583239802948) (lf 8523849851)) (node (lf 14698111123) (lf 11658900736126696767532) (lf 139103322218715) (lf 3195139)) (node (lf 96218610196615) (lf 55531042086981) (lf 130307497681061) (lf 3342661)))) (node (node (node (node (lf 1204359) (lf 3342685) (lf 1204359) (lf 1204359)) (lf 101716168335525) (lf 15503909063) (lf 1108012517094375590)) (node (node (lf 11611021453) (lf 105564391079976) (lf 11611021453) (lf 11611021453)) (lf 62126769446957) (lf 14966972615) (lf 132507057660081)) (node (lf 30238247673875) (lf 9076653869361651925158) (lf 9076798002144061571270) (lf 141304224653533)) (node (lf 1297071879269580816) (lf 35738356244535) (lf 69825498701911) (lf 3326231))) (node (node (node (lf 13221601413) (lf 3309933) (lf 13221601413) (lf 13221601413)) (lf 1433773) (lf 14564335753) (lf 68726792429613)) (node (node (lf 7674638247921714299016) (lf 138550545711156) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 106114751733905) (lf 132506252353743) (lf 2056437)) (node (lf 118209782145159) (lf 864792845495992472) (lf 1008925627905638552) (lf 69826371108926)) (node (lf 55528894308389) (lf 140200686117039) (lf 1144036915530088654) (lf 3309863))) (node (node (node (lf 13355786375) (lf 125353990062096) (lf 13355786375) (lf 13355786375)) (lf 11611185293) (lf 5436448837) (lf 69826572574767)) (node (node (lf 14161207443) (lf 131954281152576) (lf 14161207443) (lf 14161207443)) (lf 12282388627) (lf 6107619411) (lf 16980549845)) (node (lf 119307280507017) (lf 12550824091) (lf 53332555817045) (lf 141304358772929)) (node (lf 810742502202318980) (lf 106115691323553) (lf 9445746396616225063072) (lf 3277117))) (node (node (node (lf 9740061028098481635332) (lf 138548666662936) (lf 9740061028098481635332) (lf 9740061028098481635332)) (lf 11879702671) (lf 15906480269) (lf 1144046262788145326)) (node (node (lf 117108257235091) (lf 125359358771296) (lf 117108257235091) (lf 117108257235091)) (lf 9002857885867424759972) (lf 121510599237843) (lf 8523833403)) (node (lf 12684894363) (lf 139101174472891) (lf 16980353243) (lf 3293443)) (node (lf 127004935774343) (lf 14295867589) (lf 1062975421309026468) (lf 3342663)))) (node (node (node (node (lf 1409359877) (lf 3318163) (lf 1409359877) (lf 1409359877)) (lf 97318121808009) (lf 118211393151111) (lf 6913040425)) (node (node (lf 918828891648401540) (lf 125355600674856) (lf 918828891648401540) (lf 918828891648401540)) (lf 91882494649641645491191848) (lf 16040714383) (lf 1085498367919390896)) (node (lf 47832447000599) (lf 9076653868811560468630) (lf 9076798002144061472918) (lf 9445872513900345131228)) (node (lf 12953329817) (lf 69823350956079) (lf 12913153249393756520526) (lf 3326235))) (node (node (node (lf 7231862348606289805445) (lf 3285391) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1417261) (lf 118760544960648) (lf 132507057823917)) (node (node (lf 1204243) (lf 117659958689846) (lf 1204243) (lf 1204243)) (lf 8855301943827497320616) (lf 14027432081) (lf 2056439)) (node (lf 18143619768341) (lf 1531963) (lf 8255152219) (lf 140203773386943)) (node (lf 10773348923201055662084) (lf 1144019871287689390) (lf 53332555735073) (lf 3260715))) (node (node (node (lf 11208417415) (lf 139647641436176) (lf 11208417415) (lf 11208417415)) (lf 1433647) (lf 7315497029) (lf 13503521126143398363182)) (node (node (lf 29138736029715) (lf 123159530176596) (lf 29138736029715) (lf 29138736029715)) (lf 29140480991253) (lf 14698586323) (lf 16443416757)) (node (lf 7969822190145161576596) (lf 35738222026805) (lf 68725987057749) (lf 141303419248833)) (node (lf 30239724216359) (lf 141300197695649) (lf 15436906723) (lf 3277119))) (node (node (node (lf 11342520455) (lf 1490998) (lf 11342520455) (lf 11342520455)) (lf 16040452263) (lf 6376005711) (lf 62129856946257)) (node (node (lf 10268876933) (lf 139653010145376) (lf 10268876933) (lf 10268876933)) (lf 9002857885867424645268) (lf 9003002018649834406084) (lf 16980598971)) (node (lf 14832378005) (lf 106115557138605) (lf 139103322218701) (lf 3178761)) (node (lf 819750800968704134) (lf 15369543813) (lf 1892455) (lf 3260747)))) (node (node (node (node (lf 2483200005) (lf 3228003) (lf 2483200005) (lf 2483200005)) (lf 792726454291169416) (lf 14564253893) (lf 827433)) (node (node (lf 95667176464518) (lf 139649252048936) (lf 95667176464518) (lf 95667176464518)) (lf 132503030849705) (lf 53331750412305) (lf 1007715)) (node (lf 10256777027746147745798) (lf 106115288719529) (lf 119311441764505) (lf 9335178535360133824700)) (node (lf 15101075617) (lf 11732696719620923932726) (lf 140202833862875) (lf 3178789))) (node (node (node (lf 4764803079) (lf 3187075) (lf 4764803079) (lf 4764803079)) (lf 4094009381) (lf 745549) (lf 139104127590605)) (node (node (lf 3422740499) (lf 131953610063926) (lf 3422740499) (lf 3422740499)) (lf 3557187603) (lf 15101206673) (lf 2056419)) (node (lf 17593863946248) (lf 4228341811) (lf 16846135515) (lf 9445881521099197104318)) (node (lf 125905692598437) (lf 35738221944865) (lf 53332488618016) (lf 3211569))) (node (node (node (lf 1122313) (lf 100065759117336) (lf 1122313) (lf 1122313)) (lf 4228243495) (lf 14027432133) (lf 140203907735759)) (node (node (lf 46730922074117) (lf 138552693194836) (lf 46730922074117) (lf 46730922074117)) (lf 29140413874196) (lf 14698569875) (lf 16577781975)) (node (lf 155035032051730) (lf 68723839311925) (lf 12839492374438441861204) (lf 1157564758318907584)) (node (lf 56628540203047) (lf 9445602264933595480224) (lf 7315693637) (lf 3178821))) (node (node (node (lf 10268778629) (lf 1835104) (lf 10268778629) (lf 10268778629)) (lf 8781505959783715618958) (lf 5302181903) (lf 508967238280806448)) (node (node (lf 117108257235077) (lf 139653278580836) (lf 117108257235077) (lf 117108257235077)) (lf 34088551858198) (lf 9003002017000365523092) (lf 1144052860663316666)) (node (lf 990895282853200020) (lf 139101174472877) (lf 14832804045) (lf 3178773)) (node (lf 26940786663461) (lf 1630279) (lf 56631493189671) (lf 3293521))))) (node (node (node (node (node (lf 141838207991812) (lf 3244381) (lf 141838207991812) (lf 141838207991812)) (lf 3288670217) (lf 14430101703) (lf 1108016365720846534)) (node (node (lf 11342651529) (lf 2080894) (lf 11342651529) (lf 11342651529)) (lf 62125695688721) (lf 14027448519) (lf 132507191877809)) (node (node (lf 117110136283269) (lf 139654083887216) (lf 117110136283269) (lf 117110136283269)) (lf 101717107859607) (lf 51682885648406) (lf 68727664902204)) (node (lf 53328528744465) (lf 16980091053) (lf 53332690034775) (lf 3227927))) (node (node (node (lf 11074084997) (lf 3228009) (lf 11074084997) (lf 11074084997)) (lf 483373) (lf 14564335813) (lf 68727060930637)) (node (node (lf 114910844690577) (lf 125356405981236) (lf 114910844690577) (lf 114910844690577)) (lf 132503030833321) (lf 12396716465226540220432) (lf 679987)) (node (lf 118207768879239) (lf 101716973658265) (lf 123709622493337) (lf 69827176546398)) (node (lf 1351717) (lf 140200686117051) (lf 140202699579599) (lf 3162407))) (node (node (node (lf 4765048839) (lf 100065222246416) (lf 4765048839) (lf 4765048839)) (lf 12685025453) (lf 1794255) (lf 1957999)) (node (node (lf 14161191059) (lf 123158187999296) (lf 14161191059) (lf 14161191059)) (lf 12550840499) (lf 5839167571) (lf 1728691)) (node (lf 101715631349911) (lf 16845873339) (lf 14698569883) (lf 141304359002305)) (node (lf 125906229502117) (lf 141300197744829) (lf 9445746397716005191840) (lf 3326259))) (node (node (node (lf 22541666164741) (lf 125354526933016) (lf 22541666164741) (lf 22541666164741)) (lf 4058562945784431820814) (lf 13758931085) (lf 140203773255855)) (node (node (lf 10182981059645083369476) (lf 131955757547606) (lf 10182981059645083369476) (lf 10182981059645083369476)) (lf 101716973625493) (lf 50583239802900) (lf 8389615707)) (node (lf 14698373275) (lf 11658900734477227950124) (lf 15101305051) (lf 3227907)) (node (lf 127005338443943) (lf 46734412128261) (lf 130307497435301) (lf 3227975)))) (node (node (node (node (lf 9798992004) (lf 3211615) (lf 9798992004) (lf 9798992004)) (lf 101716705222823) (lf 14430036103) (lf 1108016365720617126)) (node (node (lf 13758505101) (lf 116559507521576) (lf 13758505101) (lf 13758505101)) (lf 35737416572945) (lf 16040714439) (lf 141303419117745)) (node (lf 47830433718291) (lf 9076653869361651925142) (lf 8191327264458147414166) (lf 141304224653501)) (node (lf 1297089471455625232) (lf 69823350956091) (lf 69825498701903) (lf 3162395))) (node (node (node (lf 11074183301) (lf 3342701) (lf 11074183301) (lf 11074183301)) (lf 1532077) (lf 118761216065732) (lf 13429734148748914294828)) (node (node (lf 7674638256168252850316) (lf 139650057355316) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 132504104607913) (lf 123709085573265) (lf 2007267)) (node (lf 963853893275631750) (lf 833265998702641304) (lf 1794139) (lf 141304358887615)) (node (lf 29140078338053) (lf 140200551866551) (lf 1843297) (lf 3162411))) (node (node (node (lf 10134610055) (lf 126453501706256) (lf 10134610055) (lf 10134610055)) (lf 15906218149) (lf 6241787981) (lf 69826438291535)) (node (node (lf 14161240211) (lf 138551351017536) (lf 14161240211) (lf 14161240211)) (lf 12550824083) (lf 5839151123) (lf 16980549813)) (node (lf 119309428007063) (lf 16845856923) (lf 68725987057755) (lf 141304224686305)) (node (lf 1026915284316102788) (lf 141300197744817) (lf 1859683) (lf 3162431))) (node (node (node (lf 9731907719) (lf 139648178307096) (lf 9731907719) (lf 9731907719)) (lf 16040468655) (lf 8707854109071898083468) (lf 1144045712428351662)) (node (node (lf 12147925139) (lf 126458870415456) (lf 12147925139) (lf 12147925139)) (lf 9002857885867424759956) (lf 119311307530389) (lf 13946306041455445753914)) (node (lf 14832378011) (lf 12685107381) (lf 123709890928845) (lf 3318163)) (node (lf 127005875364007) (lf 15369609413) (lf 1099004218327990436) (lf 3162443)))) (node (node (node (node (lf 2483101701) (lf 3342687) (lf 2483101701) (lf 2483101701)) (lf 101716168319113) (lf 127008023044231) (lf 925799)) (node (node (lf 1216014783430647814) (lf 126455112319016) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 91882494582086001678942224) (lf 8781650092566125265038) (lf 9445818464107209818288)) (node (lf 47832446984211) (lf 106115288719541) (lf 9076798001593970114710) (lf 9445872513900345131196)) (node (lf 15100813465) (lf 69823216705591) (lf 12913288357932669026382) (lf 3244321))) (node (node (node (lf 1105927) (lf 3309935) (lf 1105927) (lf 1105927)) (lf 3288703013) (lf 118761216065672) (lf 139104396091597)) (node (node (lf 1543675923) (lf 123157516910646) (lf 1543675923) (lf 1543675923)) (lf 1466419) (lf 132506252353741) (lf 2023651)) (node (lf 13745439023113) (lf 4228358203) (lf 6376087635) (lf 9445881521099734106334)) (node (lf 10773348927599370608644) (lf 1144019321196298414) (lf 53332622934096) (lf 3309867))) (node (node (node (lf 13355901063) (lf 1245208) (lf 13355901063) (lf 13355901063)) (lf 3288719399) (lf 5167947789) (lf 140203907735783)) (node (node (lf 46730922074131) (lf 125358553464916) (lf 46730922074131) (lf 46730922074131)) (lf 33538661720085) (lf 14295916691) (lf 17114783975)) (node (lf 7969822186296669536392) (lf 68723839311931) (lf 68725987057741) (lf 1157564759124345056)) (node (lf 30239321546759) (lf 7121298999747529801888) (lf 1876069) (lf 3309887))) (node (node (node (lf 84122371432581) (lf 1572928) (lf 84122371432581) (lf 84122371432581)) (lf 12819226767) (lf 7449747535) (lf 62129856946225)) (node (node (lf 12147957909) (lf 126459138850916) (lf 12147957909) (lf 12147957909)) (lf 1499191) (lf 8117540287063797563540) (lf 17114816731)) (node (lf 14832607393) (lf 12953559221) (lf 15101305037) (lf 3293449)) (node (lf 1035923583082487942) (lf 125908377247941) (lf 7449927751) (lf 3293515)))) (node (node (node (node (lf 4630683653) (lf 3309923) (lf 4630683653) (lf 4630683653)) (lf 828755251310133384) (lf 13356277897) (lf 925737)) (node (node (lf 113259362508934) (lf 100067638165556) (lf 113259362508934) (lf 113259362508934)) (lf 106114751783057) (lf 62128917192781) (lf 1007699)) (node (lf 10256777044238822162438) (lf 106115288719513) (lf 15101272279) (lf 9445872510601273245884)) (node (lf 123705863905425) (lf 11732696719620923932718) (lf 123710025162959) (lf 3195173))) (node (node (node (lf 2617368583) (lf 3219847) (lf 2617368583) (lf 2617368583)) (lf 7315234853) (lf 745551) (lf 139104127590573)) (node (node (lf 5570224147) (lf 138550679928886) (lf 5570224147) (lf 5570224147)) (lf 3959873587) (lf 16174948497) (lf 2056403)) (node (lf 17593863929864) (lf 4228341787) (lf 14832853147) (lf 9445881518900173848766)) (node (lf 99517145063557) (lf 35738289143856) (lf 141302345490653) (lf 3260721))) (node (node (node (lf 13745036271623) (lf 105563317338136) (lf 13745036271623) (lf 13745036271623)) (lf 3154436111) (lf 14832771277) (lf 140203907735727)) (node (node (lf 46732801155093) (lf 139652204838996) (lf 46732801155093) (lf 46732801155093)) (lf 32988905898004) (lf 981902380739747986) (lf 16577781943)) (node (lf 155037179535378) (lf 68723839311917) (lf 12839492374438441861196) (lf 1157563658807279808)) (node (lf 56628540137479) (lf 9445602264933327044768) (lf 6778560549) (lf 3195205))) (node (node (node (lf 11342520453) (lf 1867876) (lf 11342520453) (lf 11342520453)) (lf 1450033) (lf 7449862223) (lf 141303419363565)) (node (node (lf 117110136316053) (lf 131956831289446) (lf 117110136316053) (lf 117110136316053)) (lf 30239925518358) (lf 9003002018649834291348) (lf 2072701)) (node (lf 990895282853200012) (lf 16980123837) (lf 16980353237) (lf 3227925)) (node (lf 22542605918217) (lf 56630687948871) (lf 61029808136231) (lf 3162451))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x242e1ff858b0a09 0x243645d86171179 0xc2e18586bb0625 0xbd2189c0df0271) (w 0xe04175c2eb0d66 0xc3a487c101038a 0x6fc1754911858a 0x1b9439549138202)) (q (w 0x245e2638506922b 0x2466125824d02f1 0x246e382869f09c9 0xe9e1d383ad0465) (w 0x25248ec69f0e55 0x1ab438d491f88ce 0x37c16d471b8e3e 0xbba490c2b90e3f))) (q (q (w 0x24961bb8923864a 0x249e36c85a70a19 0x17b62f686af0be5 0x1aec2f9c6c50c11) (w 0x24ae08a81389253 0x24b635c86bf0e6d 0x5ec0c0834502d1 0x24c635082fc925f)) (q (w 0x13da499c6a70a0d 0x13e227bc4ff0d62 0x13fe36687150d7e 0x1c5249ac2b905f9) (w 0x139a49bc6cd0de2 0x1b642884939898e 0x24f637287089277 0x143e28786b90a29)))) (q (q (q (w 0x13ea28ac59f080e 0x229a49fc10707e6 0x250645588ad0c62 0x236c46e863111ad) (w 0x251635a87149287 0x251e19383251119 0x252637887470e31 0x1fc24a5c0ff09f1)) (q (w 0x68443e494d907e 0x25463788718929f 0x254e1bc86cf1291 0x2556295852911a9) (w 0x255e295852311c1 0x16a4acc1a110ed 0x195c39c405b881e 0x220c36f86f10756))) (q (q (w 0x21d44408885110e 0x257631885e892b7 0x22c24afc5291185 0x222a4b0c88d0642) (w 0x25864b0831f0652 0x217442c831d10bd 0x7ac306496192c2 0x232c458840d0dba)) (q (w 0x18324b1c8c5111a 0x10342894965881a 0x25a6372872692cf 0x1c9a4b5c2b905b9) (w 0x25be282896d8d3e 0x217a4b8c58d0b75 0x25ce4a388590646 0x1ca24bac3ed09e9))))) (q (q (q (q (w 0x1bc438b49778dca 0x252e36a894a92f3 0x1caa4bdc40f0a1d 0x1d144a8497d8726) (w 0x260630988ec92ff 0x5644c1c19510ed 0x261e0dc8232930b 0x4724c4c6bb05dd)) (q (w 0xa8c119498b8f0a 0x263e1948870931b 0x97c17d499190ee 0xfb427b425f84c6) (w 0x265615783e09327 0xf0a4cbc4bb0b99 0x18c438d49998716 0x1dbe3b7878a9337))) (q (q (w 0x251c45083291111 0x251e371872a8f17 0x11043db88150fed 0x197c119499d8456) (w 0x26860f48310933f 0x3cc4d1c2c905dd 0x11f4241896e934b 0x269e15783d888fb)) (q (w 0xbaa4d4c40f001d 0x197c34949ab8372 0x26be1c5830e935b 0x26c636783790e31) (w 0x1ee611587730f71 0x13e24d9c6b10a25 0x1b6c18749b589a6 0x26e60f4830a936f)))) (q (q (q (w 0xf624ddc4c709d1 0x26f61bc81b9074e 0x26fe1c286cf0e31 0x1e1a4e0c6f50465) (w 0x3e445147879076 0x1b3427c48a381ee 0xc8444f49c38afe 0xc6c44549c59112)) (q (w 0x10da4e2c9c5064e 0x1e324e3c43508ba 0x914119478d8ee6 0x272e31b871a9393) (w 0x3c427b49cd8b02 0x219a4e7c3ed0afa 0xf0a4e8c86b0c36 0x15142d549d38726))) (q (q (w 0x275e166800e93ab 0xc2a4ecc38505dd 0xebc11949db83c6 0xbcc36384fc93bb) (w 0x277e36a81c107e2 0x21f24f0c55510d9 0x166c4bd49e3832e 0x27960cb815292f7)) (q (w 0xc424f3c6eb0e55 0x15224f4c6b90d8e 0x15d42e149eb8de6 0x27be36d831093db) (w 0x8aa4f8c6a709d1 0x7b411047b78f6e 0x27d62bc89be93e7 0xc424fbc48f0cdd)))))) (q (q (q (q (q (w 0x7ac36f841113ae 0x14ec231844893f3 0x27ee2e585cd091a 0x59626e81650a91) (w 0x27f615181b90445 0x27fe31c82a70d35 0xc42500c91d0a0d 0x1b3c4ec4a038dc2)) (q (w 0x48400749d9858a 0xabc1104a05824a 0x282650288c0940f 0x282e0ca837f07c1) (w 0x264a506c53d0d91 0xe4c17d4a0f8afa 0x284e07a815a9423 0x1b2250ac3f10bdd))) (q (q (w 0x1a9c16d4a178df6 0x11044a688309433 0x28761ca8a1b8caa 0x1cda50fc6a112f9) (w 0x20ec3b34a218de2 0x289600387b31447 0x17a42f7824f0c85 0x9241278222944f)) (q (w 0xe0c1194a298c86 0x288c3f94a2b86e2 0xb62511c441000e 0x20ec3f94a2d8572) (w 0x28c62c68504945f 0x1b22519c63d0bd1 0xbea51ac2cf0dea 0xe1c1194a378572)))) (q (q (q (w 0x1dcc3b84a3986e6 0x1dce16480d08ee3 0x17a251dc2cb0d91 0x268a51ec4e507c6) (w 0xe2c4a349a381de 0x28fe1658232928f 0x1412520c10113b1 0x1b943824a43898e)) (q (w 0x291e1c98a36948b 0xf6a524c6f30d91 0x189445e4a4b874a 0x18ec2244a4d9172) (w 0x293e34c8693090e 0x294634c82490d21 0x7d2529c6910c8a 0x8ca107c269041e))) (q (q (w 0x4542854a558df2 0x296613f83c494af 0x139a52dc4990b79 0x1d9c0034a5d8d3e) (w 0x9a41ec47678ed2 0x1a9c273476984e2 0x11843224a5f85ba 0x285a530c6930d32)) (q (w 0xd743844a1789b2 0x29963dc883894c7 0x1c12533c10b0271 0x28fc1874a6988aa) (w 0x34c2754a6b83de 0x29be16282ec94db 0x29ac165834b0d91 0x8ca538c1ef0466))))) (q (q (q (q (w 0xe2c3944a7383ce 0x29de06f896a94eb 0xb6a512ca250455 0x298c1ae8a798d42) (w 0x1b2253dc0df14c7 0x1ecc1154a7d859e 0x139c34f87048f67 0x1fce3f9844094ff)) (q (w 0x8ca540c3690465 0x1c22541c38106de 0x2a1e2728a858d3e 0xb72544c24b05dd) (w 0xadc1794a8b81be 0x2a3e31f85ea951b 0x1caa548c3e309d1 0x1d840034a938d42))) (q (q (w 0x163452147618ec6 0x2a56085850a8ec7 0x4f254bc3e309c9 0xb2c1a84a998222) (w 0x2a7637887389537 0xbfa54fc58d120d 0x1a9c17f4aa18572 0xfe42f74aa38a12)) (q (w 0x2a9e3128704954b 0x1c22554c0db027d 0x1e3a555c2db0d42 0xfe427b478f907a) (w 0x22442c6889c87f3 0x135c16686c8955b 0x22c40f5888c955f 0x2ace04080b09563)))) (q (q (q (w 0x139a55ac57f09f1 0xd343644ab781a6 0xd84383434d869e 0x2534407434f8c52) (w 0x2ae62cc894d8882 0xe2255dc2730151 0x21c0ad4345868a 0x2af608585088713)) (q (w 0x2aca540c3751501 0x134c27d4ab38562 0x2b060c183c0957f 0x2b0e34c84610d25) (w 0x2b16116822f0769 0x2b1e1d283a90465 0x2b260058009025d 0x1432565c6650465))) (q (q (w 0x166c2864acd8b3e 0x136c2894acf89b2 0xbaa568c6e10256 0x8ca569c3e1048a) (w 0x17c256ac36b06f6 0x20fc3ef4ad787c6 0xb1c0e782ec8fbf 0x6741f04ad9845e)) (q (w 0x15c02c831095b7 0x2b7e247866c95bb 0x2b8632786511339 0x1822571c54b0b85) (w 0x12c0ac4ae58ba6 0x56c01382f095cf 0xa841ef4ae981f6 0xf841d48ad495d7))))))) (q (q (q (q (q (q (w 0x2b545254aed87be 0x2bb415582a10466 0x15d425885cc9497 0x12b42cf85ca95df) (w 0x166c2b385c695e3 0x9a409281f695e7 0x284a57ac30d061e 0x18943834af780fa)) (q (w 0x191c1fe861095f3 0x2bf6085831095f7 0xbba57fc0f705d5 0xaac1194b018d82) (w 0xf6c1f083a50752 0x2c161fe860c9607 0x1c9a583c1ef0619 0x15e438c4b098c8e))) (q (q (w 0x1b6c1d5830c9617 0x9401382ea961b 0x2c463238606961f 0x2392589c6310e2d) (w 0x272258ac8d9098e 0x13430649c984d6 0xbd416389c8962f 0x13ea17ac3e105de)) (q (w 0x1af439c4b1981fe 0xbb258dc6d70c22 0x183258ec6af0d8a 0x1b141784b1f8dae) (w 0x134c58c4b218d5e 0x12ec34c4b238daa 0x1dc63b88006964b 0x143a593c59b0a1d)))) (q (q (q (w 0x1b743064b298b42 0x187c30e88f89657 0x2cbe0f98310965b 0x2772598c3430769) (w 0x72c17849dd8762 0x9d41864b338da6 0x1bc41d88739166b 0x9c41884b378db6)) (q (w 0x2c1a59cc2c51222 0x1b7c4884b078dbe 0x2cf61fe85049677 0x2cc64888b391661) (w 0xbc259fc411086d 0x168449d4a899512 0x2c00481309277 0x2d0e4ee89109683))) (q (q (w 0xbba5a2c02b0301 0x2d0a598c2c51662 0x1b6c4884b438db6 0x2cdc5154b478756) (w 0x295439c4b37858a 0x2d2e1f881ce9693 0x13e25a6c4bb086d 0xfbc2f44b4f8ae2)) (q (w 0xdb41194b518c66 0xff45884b5386fa 0x2d5636087389623 0x13ea5abc5d30c0d) (w 0x10445a64b598052 0x1cec32f8a5496b7 0x28bc3f04b5d8e7e 0xf82517c3eb0882))))) (q (q (q (q (w 0x17c25afc3750556 0xf6a5b0c7150d7a 0x1cfa17ac37905ea 0x4c239ec73d0d6a) (w 0x73a39fc2c50592 0x247a5b1c02b049a 0x147c28a491f805a 0x2d1e18b8b468a2b)) (q (w 0x2492591c51d1645 0x1d44f9492581ee 0x27f619189fc93e7 0x2a3a50ac6d11429) (w 0x1b445524a8f8d96 0x2c6636a8b18954b 0x29aa5b0c6cb16c1 0x164c23e4a6b8dbe))) (q (q (w 0x29c636f8a7088fb 0x1a3b6c76d000d 0x1dac00347658eca 0x1dae3d7822a800f) (w 0x8aa3d7c7b10455 0x1f0c161422b8f6a 0x1ed63e282c28f63 0x1102161c7c70585)) (q (w 0x1fc422047c38fde 0x1f1e3fa84408f8b 0x11023f7c7f70881 0x200426844418ff2) (w 0x1fd640184d08fe3 0x1742268c7ff09a1 0x20842e847f7903a 0x1ffe40d85d08ff3)))) (q (q (q (w 0x1742400c81f0ba1 0x210437745d19032 0x1f3e41e87ce8ddf 0x1daa3d3c83d0f4d) (w 0x20f43e1476b907a 0x134641e84d08f87 0x1e7a2e8c83d0ba1 0x20fc3b2479f907e)) (q (w 0x1ebe41f87ae8ecb 0x1ffa3e2c83f0f89 0x20ec3bf47ff907e 0x1e8641d87a08eff) (w 0x1f823d5c83b0f55 0x20ec3f347e19076 0x200e41d88268fcf 0x1fda3f8c83b0fe1))) (q (q (w 0x20d43bc47f79076 0x1efe41a87be8ef3 0x1a3f4c8350fd1 0x20d41154007906a) (w 0x1f1e41a87c68457 0x1dea3bbc8150eed 0x20543c0477b902a 0x1e4e40a87928f03)) (q (w 0x1f8a3ccc8150f31 0x20543f547e3902a 0x1ff640a87fc8fd7 0x204a405c8151015) (w 0x20543b64813902a 0x1fbe40a87ee8edb 0x1e923ecc7db0fb1 0x1f6c3ca47a58fb6)))))) (q (q (q (q (q (w 0x1e0e3ed87828f2b 0xb0a3cdc7db0f35 0x29ac18542c38fb6 0x205619189bc8fb7) (w 0x112240cc65d0891 0x1cc5ad481b8b46 0x207e1f9800e903b 0x15c427c84f709ae)) (q (w 0xaec51248218d9a 0xb6c0d58827857a 0xfd421c483585be 0x1b7c306483b8976) (w 0x206a41fc1eb107b 0x94438c48418b3a 0x1afc535c641137b 0x1b3427c84f708ca))) (q (q (w 0x74227fc57109fe 0x7b44f9821f048a 0x2d9e15c82da96cb 0x2da60e082c905e1) (w 0x3a5b5c9dd136d 0xeca5b6c0ed01fa 0x1bc4510873b04f2 0x2dc6092800e96df)) (q (w 0xb145b9c1bf05e1 0x186c4534b758d9e 0x186c4834b779156 0x186c45e4b7991fa) (w 0x186c4824b7b9172 0x186c47f4b7d91f6 0x29ac38a4b7f8c26 0x2e0625685c294d7)))) (q (q (q (w 0x135c0074b838b46 0x13d42328a6a970b 0x15c436689370de2 0x2e260f58608970f) (w 0x2e2e36d85d30cae 0xf7a5c6c1ad05b1 0xea41ef4b8f875a 0x184432387289723)) (q (w 0xbb25c9c6bd0dc6 0x2b641638b95805e 0xbac5b1818095b3 0x132c2648a22972f) (w 0x2e6e24f85bc9733 0x2e76234824f0c81 0xb6a5cfc5850a2d 0x9244e04ba193e2))) (q (q (w 0x1cea4e0c71b0e32 0x93c0e74ba38de2 0x1b0417682ef005e 0xbba5d2c71b0e32) (w 0x8ca56cc2c715b2 0x1d9a154c2a9053e 0xe2c1eb4ba7821a 0x279e2c489e69753)) (q (w 0x2eae24d849f0881 0x3a29cc6eb0a71 0x1dc45d54bad81de 0x2ec635f8512975f) (w 0x2ece0038789023d 0xe8e3d787d10745 0x221a5dac0070f11 0x2640074bb78e8e))))) (q (q (q (q (w 0x2ee609a82fc8133 0x1dc25ddc45509d5 0x4f406e80d70222 0xb0417e4bbd827e) (w 0x13a25e0c10d177f 0x60c5334bc381a6 0x2f1e2a684e4978b 0x2f262a685890b71)) (q (w 0xe825e5c6d91745 0x13aa1cec39d0452 0xeac44343a18042 0xc5c5374bcd90ea) (w 0x2f462348640979f 0x21da5e9c6a705f9 0x1bd438c4bd58312 0x1f3611587cc97af))) (q (q (w 0x154c5cd436786ce 0x2f6e12281ce97b3 0x3a5eec5850e55 0x11a438c4bdf820e) (w 0x2f8e203892697c3 0xbea5f2c57b12e9 0x75c17f4be78d42 0x22c03c80b297d3)) (q (w 0x2fae3a38ba280f3 0x21125f6c317061d 0x4445d34bef8332 0x29125f8c2ff174f) (w 0x15542de4bf38aaa 0x2be63728af897eb 0xd8a5f9c62517e5 0x1f525fbc76b0f92)))) (q (q (q (w 0xcdc5fcc39f0456 0x2ff628d84f897f7 0x1c225ffc2bf0d51 0x1db43d14c018dd2) (w 0x24fe36a893e9807 0x301612c825b0e51 0x1cb2603c7511105 0x25e2604c25904b6)) (q (w 0xc5c4ec4c0b8e8e 0x303e3e287fa981b 0xbac17982c50661 0x304e31c83a69823) (w 0x3012607cc0f094d 0x2f9e12c825717ce 0x143260ac76b0f75 0x112260bc6dd081a))) (q (q (w 0xc5c1774c19880e 0x1df40734c1b858a 0x1d0c51040e78ec2 0x4b4095800e983b) (w 0x96412b8300983f 0x308e11c870a9843 0x4fa612c3571801 0x2caa613c06701ba)) (q (w 0x195c34c4b2b881a 0x1b3c1bc8a6e9853 0x1d4445e4c2b862e 0x2ff2616c8bf1162) (w 0x1b0438c4bfd89a6 0x1bb43954c2f85e6 0x2332619c38f1863 0x241a61ac7430e8e)))))))) (q (q (q (q (q (q (q (w 0x30d661a88d10ea2 0x2414467874b1211 0xddc1754c35986a 0x30be3678c2e986f) (w 0x181a61cc6570e79 0x30f632b8c3b881a 0x1eca61fc3530781 0x11dc3934c41871a)) (q (w 0xf02621c58f0b76 0xb145f64c45871e 0x311e019800e97db 0x2a62624c639039d) (w 0x8ec6114a9980c6 0x1d0432b875e9847 0x146c4b3475f8e76 0x7fc17f4c4b89a6))) (q (q (w 0x313e3708bec989b 0x1caa628c2a10465 0x163c3954c538716 0x315e376872898ab) (w 0x288262cc57f10f1 0x18e44bc4c5b8cba 0x112262ec6cf0706 0x1d0c4a84c5f88d2)) (q (w 0x1134228891a98c3 0x1fbc416862e98c7 0x1952633c45118cb 0x187443f4c699072) (w 0x31b62aa85b898d7 0x1822637c6e70e11 0xd5c6224c718cae 0xa0414487b6988b)))) (q (q (q (w 0x31d61ca83c298e7 0x31de32d81ef0c11 0xf6263cc74318b9 0x1af43a04c7b8752) (w 0x103c096851298fb 0x277439d4c7f8dc2 0x3206378874318ba 0x1392641cc331339)) (q (w 0x1bd438e4c858992 0x287e50f82fc990f 0x32263a583a716b9 0xaac15083a71691) (w 0x41460d4b498e96 0x1952645c6d506ee 0x195c5614c8d906e 0x323e3a586571692))) (q (q (w 0x305e28d84d3182d 0x10da648c6830e2d 0x1bd438b4c93881a 0x13942ee8704992b) (w 0x326632d860e992f 0x326e2c785890fdd 0x32762c785890fe5 0x1cb25e3c4c9178d)) (q (w 0x12842de4c9f8c8e 0x31461558c509943 0xf8262ecc5d074d 0x1b0c3064ca38332) (w 0x155445f4ca58a2e 0xbcc5b18178994f 0x32ae269893e9953 0xf12656c6e70e09))))) (q (q (q (q (w 0x10342874caf86be 0x271c1fd84349963 0x2f7e0798bde9967 0x7d250fc393143d) (w 0x32d6306860704ea 0x32de21b8029085d 0x13ea65cc3fb085d 0xd4c3854cbb81e6)) (q (w 0x2e565ca82ee997b 0x288465fc2790cd5 0x1242184bcb9796 0x14f629e86fc9983) (w 0x330e207812d0a1d 0x294a662c4db001d 0x197c39c4a538cba 0x18dc2bd8936998f))) (q (q (w 0x41454182ee9993 0x3336245866c9997 0x20b2610cc210785 0x333e31783eb0fc6) (w 0x33462738243003e 0x334e31583e51235 0xbea66ac05d0439 0xbfa66bc39103ba)) (q (w 0x1ecc3b68ba703be 0x8c0574cd98f6e 0xa2c1e240238162 0xa2e2d2850c815f) (w 0x13aa61ec6d91879 0x1c1a66dc3e901ba 0x158c2244cdd86ba 0x3240b44cdf8ade)))) (q (q (q (w 0x1dac415862e99c3 0x1c3c4811a99c7 0x1e2625485ca800f 0x1062248c4910831) (w 0x1cc0074ce5891a 0x1f407d815a99cf 0xe9c1ba8ad299d3 0x1b3c17a4ad38e9a)) (q (w 0x33ae36d8a9c85eb 0x13da676c74f0e29 0x18c438a4cef8ae2 0x2d4c6288b9099e3) (w 0x2cba581cb0306da 0x195c5a44b2f8dbe 0x12c58b4b498dae 0x33ce319869a962f))) (q (q (w 0x226267ac1290a21 0x302a67bc8950c36 0x197c5a983d90d06 0x180c0fb4cf9953a) (w 0x2a7267dc05904ea 0x1d445814cfd8e8e 0x4a44f485129607 0x128e25185bc99ff)) (q (w 0x34065af83a707b5 0x340e0aa804902b5 0x325a5a5c3f31695 0x42c48b4c978dca) (w 0x1d843ee83ea9a0b 0x34260c185b89a0f 0x13f2685c63f0e39 0x1b541774d0d89aa)))))) (q (q (q (q (q (w 0x34461a9893c9a1f 0x344e31a81c70bd5 0x2e7a68ac5551279 0x3d40074b9f898a) (w 0x174c2f54d1781d2 0x2cd613c8b349a33 0x13da68dc4d30a25 0x317467c4b4b9696)) (q (w 0x347602a81f699f3 0x347e1bf857f1291 0x30c690c055001d 0x1c9a691c30f061a) (w 0x44c3b84d258c96 0x11f42424d27821e 0x121626984f488fb 0x1cf439d8b3514a9))) (q (q (w 0xfc427a4d2993ba 0x14945a54d2b8a4a 0x34b628c89b49697 0x7da697cb4b05e1) (w 0x15c438d4d3184d2 0x34d625d869a9a67 0x16e269bc1011759 0xf1269cc54f0b0e)) (q (w 0x172a69dc35f1846 0x34fe28f8d3d8976 0x3506298853709cd 0x25da6a1c1150a11) (w 0x26526a2c6470716 0xd244e449958646 0x13e26a3c3e107b6 0x311a6a4c4f50062)))) (q (q (q (w 0x352e17582ef0592 0x13f26a6c1890271 0xae43544d4f9a96 0x12ec28f85c29aa3) (w 0x40c1f984f69aa7 0x355e20486069aab 0x1cda6acc6d70cc6 0x86a6adc6d70cae)) (q (w 0x2444974d5d8382 0x357e36e8c3a8123 0x358632e85a30e79 0x144a5b4c6d316d1) (w 0x93c0e64d638dba 0x359e1bf871a9acb 0x259a6b4c08702ad 0x351c17549678dba))) (q (q (w 0x70419182ea9a8f 0x35b62f384fc9ad7 0x1c726b7c3f109f5 0x32e26b8c6cd0afe) (w 0x147c31b8cb9996e 0x1c5a6b9cd350976 0x18fc36586f106fa 0x35de3d081b49aeb)) (q (w 0x17b26bcc5d31429 0x1b345a74d7b87e2 0x14442468512969f 0x35fe0c485b89afb) (w 0x17226c0c6e512f9 0x15c2884d83833a 0x10542874d858a1a 0x361e1ae8920882b))))) (q (q (q (q (w 0x144a6c4c6310bd5 0x32fc39d4d8b80aa 0xac434c4cbf8e6e 0x363e2c68d809b1b) (w 0x364603883290441 0x2f926b7c6d11add 0x134c28d8be58d9a 0x36560e983009b27)) (q (w 0x2ad636680f91569 0x271a6cbc4ab0871 0x1b2c6784d99881e 0x174c0f68b1e99e3) (w 0x12c42e24b1f8822 0x12c41f784309b37 0x367e1bb8d6a9b3b 0x26ea6d0c2af0d35))) (q (q (w 0x9bc3484da381a6 0x369e034813e9b4b 0x3426d4c3f109ed 0x48c07582c909b6) (w 0x14544bd844881a3 0x36ae26b84f892f7 0x1a5a64ac6311929 0x49c20a4dad84d6)) (q (w 0x20ee03e883a882b 0x49c2078d9d12f5 0x94c321497b80e6 0x36be26b8d6e9b3b) (w 0x27aa6d8c5d30bdd 0x1b2c58949eb8b36 0x36ce1c983be9627 0x3a68fc6cd1a3d)))) (q (q (q (w 0x1afc38a4db59b0a 0x36e603e84309b6f 0x36ee36e840d0c1d 0x36f615c839305f9) (w 0x259a6dfc35d05b1 0xe144cd4dc189b6 0x1bc41c28b129b87 0x371e25586989b8b)) (q (w 0x17a26e4c08b02f1 0x37361f88dcb8ba6 0x1a4a6e7c1a70bd9 0x12242184dd18cc2) (w 0x374e093850f00e6 0x37560ca80f702f9 0x13926ebc1ed043d 0x14744da4dd98aaa))) (q (q (w 0xfc424249b581fe 0x376e26c8510890b 0x1b0c2f78d650bd1 0x12ec21c4d658d62) (w 0x377e0f5821e9bbb 0x5626d7c0ed1b5d 0x378e0928de180e6 0x266a6f2c19702a9)) (q (w 0x1b8418a4de78e9e 0x37ae18f8b029bd3 0x1bc431887430e29 0xeac1854ded8d96) (w 0x37c604384389bdf 0x37ce2b886cd09e9 0x37d62b88745126d 0xbc26fbc1eb0621))))))) (q (q (q (q (q (q (w 0x55a6fcc0ff0daa 0x16aa6fdc0290062 0x152c38e4dfd888a 0xb1436982f09bff) (w 0x316e2d18c5a9c03 0xbba701c24d0399 0x7047004e058632 0x58c1a84e078632)) (q (w 0x38261ae83c082c7 0x10bc65b846507f5 0x110c2568a529c17 0x24cc17f4a538e92) (w 0x3ac07d800e9c1b 0x144420b8cc49c1f 0x5ea662c6dd0a1e 0x19b2047c577011e))) (q (q (w 0xb1c1764e1184de 0xa644c64e138382 0x196c14e8692931b 0x88270ac71b1472) (w 0xc3270bc1e7053a 0x131c2844e198dbe 0x123c02684189c37 0x181a70ec42f0872)) (q (w 0x14c42204e1f8dae 0x1b746254e2188b2 0x28ee36f8a3a9897 0x388e32b86d70c1d) (w 0x38961cb83991339 0x20fa713c0330399 0x62c4224e298ba6 0x38b60c488569c57)))) (q (q (q (w 0x321e1198a39190d 0x38be06c80e10ee1 0x27aa718c555150d 0x11224f5c56509b2) (w 0x33aa719c4a90962 0x24cc17e4ceb93ba 0xd0c1194e35822a 0x38de38c871504a2)) (q (w 0x15f471cc56b0891 0x209e41382da9c77 0xa2a242c6d10909 0x1c22145c6d909b2) (w 0x14a40ad4e3d86c2 0x20c0a84e3f810e 0x4a4290850e9c83 0x1af41bf87169c87))) (q (q (w 0x15bc4ba4e458d5e 0x4645f481b492eb 0x1edc3d9876d0f42 0xb6411f870a9c8f) (w 0x11c2844e4986c2 0x1012725c11905fe 0x16345004e4d88e6 0x5cc0564a018726)) (q (w 0x41c5b940ad8162 0x4b44d041738daa 0x2dce28d8caa9343 0x2dd2655c5a11c85) (w 0x16ea727c31901f6 0x9ac10d4e51830e 0x3956064812e9ca7 0x14a449f4e5783d2))))) (q (q (q (q (w 0x2b960f78ae4927f 0x139272cc7e71065 0x25b42834e5b9bfe 0x39762e98c3c92db) (w 0x2a3a72fc6c705e1 0x146c6b74e61838e 0x1b5c54e4e6389a6 0x174c61d4e658cae)) (q (w 0x399e0dc821a9877 0x1c9a734c26f1251 0x24e2735c6e50b1a 0x18bc38349398aaa) (w 0x39be36b873a9cdb 0x384a64cc1e71931 0x39c619186d306d2 0x2d7c54083a715d5))) (q (q (w 0x4d42854aeb9a02 0x1b441f884fc96bf 0x371e32e8dc69a03 0x7b4739c4110c19) (w 0x39de165830c9ceb 0x265a73cc54b152d 0x94c32049978a56 0x14ac1c44e7b88da)) (q (w 0x39f604381508713 0x2d4a73fc57f0e31 0x21c0a94e818cbe 0x3a162c685b89d07) (w 0x35fa743c44f0ac1 0x1a7c5184d7f8b1a 0x2b92744cc4308e6 0x12642dd4ae58dbe)))) (q (q (q (w 0x142c57d896c9d17 0xc2c186810b0d8a 0x1902746c58d0dbe 0x6241e24e8f8492) (w 0x3a4e1fe84349d23 0x1a6a6e0c1231b81 0x259a74ac637096e 0x13042e54e978a46)) (q (w 0xdfc4e6419f833e 0x292e18f8a4a8983 0x35d26cec46d1b39 0x1d0c7324d758e8e) (w 0x121628d84849ccb 0x26d26d7c5291b5d 0x148c6e049b58daa 0x13063a884c09b83))) (q (q (w 0x20725bac31916e9 0x1d245c1481d8a56 0x34ae3688d2a9707 0x20ea64ac6cb1929) (w 0x1b844d0483b8a56 0x37163a18dc49343 0x23a6eac3771ba9 0x1b4c709408f8336)) (q (w 0x208629288209c27 0x33fa669c55919a5 0x148c4bd4cff8dc2 0x20563a3881492f7) (w 0x2e1a5b2c00916c9 0x1b6c6404b878e8a 0x323e36b8c8e9903 0x2f2a665c6d51995)))))) (q (q (q (q (q (w 0x1b3c5d24bcb8db2 0x2bae3a58aea974b 0x353a62ec74b18b9 0x1ad45c94d4f8daa) (w 0x34a636d8d289727 0x33e23afc6d70ebd 0x2a246974cf98e96 0x35ce3a78d729a5f)) (q (w 0x182e30586b70c1d 0x318a307c07516c9 0x1b3c67c4b658ab2 0x33e636a8d2e98c7) (w 0xc621a80311965 0x34be30c861d11ed 0x3a664268613109d 0x5fa74dc1ad12d5))) (q (q (w 0x30aa233c46308ce 0x154c2204c2b8372 0x15e46e14e9d8a9a 0x30bc35f8d6c9b87) (w 0xe142bf87190e36 0x19842244d6d820a 0x190410984270d32 0x8cc0198465039e)) (q (w 0x93c27c84fd05de 0x1afc36086f50de6 0xe144df8c2f0e36 0xce366857f020a) (w 0x1c6c213ce7b0301 0x3a7e0d982dc9cf7 0x26fa750c7451441 0x20b2751c6f30ada)))) (q (q (q (w 0x12f42e6482d8ffa 0x133c08785089d4b 0x3aa625d85c89d4f 0x3aae19b833905f5) (w 0x3332756c1150275 0x1b6c3644eaf84de 0x1c6a759c6f11d63 0x112275ac6390706)) (q (w 0x170a75bc5650aea 0x141a75cc4bb0a4a 0x6742e64ebb821e 0x12ec29285731d7b) (w 0x7a410f4ebf8eaa 0x187444e4ec180e2 0x288e1ff8a229d87 0x3b163e2880f0b2d))) (q (q (w 0x13f4763c41d09f1 0x136428b4ec997be 0x15442724ecb8db2 0x3b363b88d070882) (w 0x3b3e08b82c105fd 0x3b462ac8a6909c9 0x3b4e3b0877d01c5 0x3b5609180eb02a9)) (q (w 0x56a76bc1151c19 0x30da76cc5270342 0x30de19280ff037e 0x21ec76dc58d110d) (w 0x3b7e332860a9dbb 0xbbc1648d91001d 0xa6419280ff0daa 0xb240f2800e9b23))))) (q (q (q (q (w 0x1b5407f832505de 0x8cc1bb8c371b22 0xbac0dc82ef058e 0x1b5407f8377064a) (w 0x364662983d6986f 0x3b8636b8acb0c21 0x45408b81191da5 0x12dc2bb85c89da7)) (q (w 0x14cc29b85b69dc7 0x349634f8d249dcb 0x381229bc5370fe9 0xd7c38447f5858a) (w 0x2be0c280ae9c0b 0xbf417d80430239 0x15402c850e9dcf 0x124026850e9dd3))) (q (q (w 0x1b742068ace9dd7 0x1bac2c887269ddb 0x3bc649887289ddf 0x2672779c7ed0809) (w 0x1c7a77ac5910b26 0x12bc224471f8576 0x1b0c27e44af8972 0x113c2dc44b98d5e)) (q (w 0x14ec2d4444f8b76 0x3be6078800e9def 0x3bee03881e90441 0x3bf63b687ad03c1) (w 0x3bfe45c86131175 0x2392780c7c71011 0x2e22781c8e31af2 0x78c1194b898ba6)))) (q (q (q (w 0x1ad436086f50622 0x93c12286949e0b 0x300e60181b49e0f 0x1cb2784c5930e59) (w 0x12cc3484f0b8b1a 0x15b42244f0d8c6e 0x2b6a788c5811e1f 0x14ec2244adb95aa)) (q (w 0x7741cc8a369e27 0x1b8409585109e2b 0x6b416e4f1789b6 0x3a067408cfc9e33) (w 0x86a78dc07f001d 0x60278ec221004e 0x2ce278fc25304a2 0x3bac0a94f218636))) (q (q (w 0x3bac02d4f23824e 0x156a02dc1271dd2 0x300a402c7c3100a 0x300e16c82db003a) (w 0x3bae128824907b9 0x33a20e4c1c90bd9 0x98451b4f25864a 0x1544712899d12ee)) (q (w 0x3c9e1b083590ab2 0x29ba794c1b105b1 0x161c3f94f2b8632 0x96c32a4f2d8b16) (w 0x2dac0f18a3e9e5f 0xc6c5994f318616 0x27743a04f3381f6 0x37de36f8df69e6b))))))))) (q (q (q (q (q (q (q (q (w 0xfcc07e852909ed 0x13dc01284309e6f 0xc640b94f3987e6 0xae408a82fc82e7) (w 0x3cf636f8b889e77 0x245279fc55509cd 0x1b1c58c4f418b1a 0x3fc68182ef1a96)) (q (w 0x1f9c2024b198daa 0x30c0ad4f438fe6 0x61c2514f4582b2 0x3d1e06f813a8947) (w 0xc3a7a4c6291339 0xc0268ec30d1a3a 0xd645b34f4b8e4a 0x3d3e07e815a9e9b))) (q (q (w 0x182a7a8c6d70e71 0x1dc47794f5387fa 0xc541fe8a949de7 0x3d5636f8611152b) (w 0x3d5e17f86a71a85 0x389e2f58e270bd1 0x5427acc4cf0d51 0x45c2834f5b81ea)) (q (w 0x33f636b8cfc9ebb 0x2b9a7afc0ed001d 0x45450f4ae780aa 0x2a4c17d4f618b1a) (w 0x4545e98d429ec7 0x1b342698d4897a7 0xd6c7944f658ae2 0x3d9e2a584e49e53)))) (q (q (q (w 0x1ee27b4c2c50619 0xc327b5c35506b6 0x20c21b4f6d8d66 0x1d944c540838a46) (w 0x3dbe0c483c29317 0x1c127b8c7a10f65 0x1a7b9c6e70aa2 0x1646c54f7581b2)) (q (w 0x3dde10585ec9b17 0x1c1a7bcc55514f5 0xe4c3964f7b8dca 0x3dfe2a78ae09efb) (w 0x16da7c0c1a705bd 0x13142734f838b1a 0x3e1e5d387b29f0b 0x295a7c4c02f0399))) (q (q (w 0x2fc3544a578b1a 0x3e3615d82d89f17 0x1c9a7c7c2bf05f5 0x32127c8c58f0c9e) (w 0x37c16f4f938aa2 0x3e5e2c984409f2b 0x315a5fec6cd17f9 0x12f42e24f99871e)) (q (w 0x1ecc0eb87669f37 0x3e7e08a89169f3b 0x16e42dd854f1755 0x1ba41ac87069f43) (w 0x3e9618c89109f47 0x38227d3c3e31375 0xec7ab4e098312 0x17227abc115007a))))) (q (q (q (q (w 0xcfc0b04fa9897a 0x1ebc3d4433f8182 0xe3c3db4fab83c2 0x131c7684fad872a) (w 0x1d4c2bc8d669f5f 0xfe608183f89f63 0x3d6a7d9c18318d9 0x155c6504fb580f6)) (q (w 0x3ede08c87669943 0xefc51b81fd05b1 0x2ed477341fd8572 0x35a62918d68976b) (w 0x28da7dcc4990861 0x8727ddc38b03a6 0x3843b34fbd83a2 0x18c089813a9f7f))) (q (q (w 0x3f0e3a28ba29f83 0x349c3b884030a11 0x3f1e7d68f089f8b 0x1ed419e8339077d) (w 0x1d3c1c28b0a9f93 0x14d629a86a89617 0x25a27e5cf010abd 0x164c2828fcd88f6)) (q (w 0x10cc25d852c9f9f 0x10fc2024fd1886a 0x349c3f6880d0abe 0x3f4402e813b0226) (w 0x3f46099850107fa 0x31ba7e9ce4d0a09 0x18b43834c6f8aa2 0xcf619e87b49fab)))) (q (q (q (w 0x159c7ebc5770891 0x3f6e6938e9c9fb3 0xe7a031c0630275 0xb0419f4fdd8fa2) (w 0x11043ca87711782 0x350422983e91eae 0x11e427384e91d5a 0x45448b84c71a86)) (q (w 0x15e47548e7a867f 0x370a3cac19d0ea6 0x25fc43e4ea98e9e 0x20ac3748e6c9fbf) (w 0x3f8637487069cdb 0x21f27f1c75310f9 0x16442204fe5833a 0x3fa600c8d069fcf))) (q (q (w 0x4ec23c8019145d 0x6409f4feb8a12 0x245c6a08fea9fdb 0x131c27384e908a6) (w 0x3bc42ff83009fdf 0x3bcc40785970726 0xb7a407c4790eca 0x1b6c4814ff18e06)) (q (w 0xd927f9c3110dbe 0x37c43947cd8f9a 0x3fde132839a9feb 0x11223cac37f0f29) (w 0x172431e86f30952 0x3ec41bf86cb0e32 0x3fe60ce87530af2 0xb7a7fdc44d1a0d)))))) (q (q (q (q (q (w 0x3f527fec35b0362 0x277439c4fd586be 0x3f2e2298fca9fff 0x3a800c4bb085d) (w 0x65c4cb500381d6 0x40162ce8448932f 0xc9407b8377172d 0x4026318869aa00f)) (q (w 0x402e07b831b13b1 0x27ba64fcc9f0c15 0xd5c7f049ef8636 0x37be18f8dee9fc3) (w 0x28bc3c680030235 0x46e2a684531d3a 0x401a806c47b1e85 0xeac1875007832a))) (q (q (w 0x6541eb500f863e 0x404e0f9860ca023 0x1ad43718c53061d 0x405e563830ea02b) (w 0x1a80cc2c513dd 0xd6c16f501b808a 0x3847ba501d8352 0x407e37584409eeb)) (q (w 0x4086396872b08f6 0x30c2811c52b2001 0x18fc2f84c31872e 0x1bb419b872a8be3) (w 0x195c2e98e1ea04b 0x403e36d900ea04f 0xc52400c7ef1001 0xdfc45850298db6)))) (q (q (q (w 0x15642a887f2a057 0x40be2bc88eca05b 0x3e32818c6310bd9 0x2dc0034f8d86b2) (w 0x13a42298d06a067 0x6ac4b5503589ce 0x98c04b503781c2 0x40e61928872812f)) (q (w 0xbec81dc6a10e09 0x292e0ca8a4aa07b 0x16da81fc32505d5 0x3e045b050419c9a) (w 0x2d86318899b06a6 0x2d745108343133d 0x40c42f4824b0d6e 0x1bc458986310d96))) (q (q (w 0x34f62958d3ca087 0x23d2822c6f30891 0x15e44cb50479dba 0x1d3c3a888c6932f) (w 0x380e0158e02a093 0x2fae36d83ab17d5 0x3d4218fc31f1415 0x16447cb504b8cae)) (q (w 0x1b5c2e98c709f2f 0x1b6c1d5873aa09b 0x41463f187a2a09f 0x1af42f4505387d6) (w 0x415e35b85e8a0ab 0x416645b874f1179 0x3bca5dfc117177d 0x2b4c1ed505b803e))))) (q (q (q (q (w 0x732569c3250342 0x254c439505d8c7e 0x41865228884a0bf 0x215a5ffc6e917fd) (w 0x1b4c492494f929e 0x419623c8ec4a0c7 0x1c1a833c3910f6d 0x1d2c47850698d42)) (q (w 0x6744ca506b8e9a 0xa6456a506d86ee 0x1d341ef83db20df 0x41c60ce831d0756) (w 0x38bc839c2b91c95 0x41de0438ddca0eb 0x367e0698d9f11d9 0xe9a7facff510ad))) (q (q (w 0x41e61ed83e10546 0x41ee0de86350bd5 0x17b2143c2870319 0xbca83ec1bd0c6a) (w 0x17b43628623197a 0xa1c3d94cbd8bde 0x27745ae42878f2e 0xc8c4394b5d8db6)) (q (w 0x34c3ca88a4a0ff 0x2054163898ca103 0x1b3c1bc82eb05de 0x317662e89a6902b) (w 0x420e1d3898d07bd 0x1d1c83c837d06da 0xde43a38c5ca10b 0xf6c1d2898c98bb)))) (q (q (q (w 0x26345c8508787c2 0x2e46843836d16a6 0x2cde3678b370fe9 0x422635d82c716dd) (w 0x2cde59b86cf05de 0x1d024c4c6ab1311 0x422e36082c7133e 0x227c846c0df10b9)) (q (w 0xd4472b830ca11f 0x1b6c79882330596 0x3cc626390749caf 0xb6283ac35d0e15) (w 0x100c40750918d42 0x3a0e2958e82a127 0xb646018237077d 0xd541ad87b6a12b))) (q (q (w 0x42660cb8388a12f 0x426e43280df1149 0x178484ed0910e11 0x14ac0438b4ca13f) (w 0x428e31e8448a143 0x41da4ecc0d313b1 0x79410f50778a56 0x410e3a19042a14b)) (q (w 0x429e43580df1155 0x229c854c0df10cd 0x53c7498508a157 0x64c422414f8216) (w 0x42b61ad899c9d27 0x882857c4c71a85 0x7046d850b18562 0x42c70d50b38da6))))))) (q (q (q (q (q (q (w 0x277454189aaa16b 0x244c00749ab8762 0x27be0f489eea16f 0x41e41b5837b2105) (w 0x17c09e436b8e9a 0x26e609289b880bf 0x420e14e82a70465 0x3fba85cc2d11fe9)) (q (w 0x21da19fc33f022a 0x1e740da50bb833a 0x42fe71488caa17b 0x226c4458beb1119) (w 0x1b4c0e08f2aa183 0xc740ce8b90a187 0xa641518e56a18b 0x3ee272bc3ab07b2))) (q (q (w 0x3ee609f85bb00ba 0x1064246848f0e6d 0x2a7424985a8a18f 0x9bc51550c99746) (w 0x420c32f8696a197 0x1c5c22f83711456 0x1b3c37886370e2a 0x433e2aa8884a19b)) (q (w 0x3eee7118fbb1cc9 0x27ba868ca5113b9 0x8481a49ef858a 0x23bc71488eca1a7) (w 0x3dd606f8f74a1ab 0xb346fb50d7808a 0x195c1538692a1b3 0x43761628df6a1b7)))) (q (q (q (w 0x437e1c882850785 0x43866fb86c5107d 0x2efc871c25d03c1 0x11cc22050e59d9e) (w 0x16ec5e4844f1a4e 0x439e2c6813501ba 0x21d2874c1eb1c31 0x3fe484050eb9256)) (q (w 0x2c044d85081914a 0x4312580c6cf06f2 0x1d5483650c58ea6 0x39c44c68222a0db) (w 0x341473e50ed8382 0x22ac4a08692a1df 0x43c613081e09283 0x43ce06b80dd0ee1))) (q (q (w 0x1ca287ac2370789 0x1ec00750f78c9a 0x28ac1358218a1f3 0x38a456f8b88a1f7) (w 0x8fc16c4b898dbe 0x1ca433b83bea1fb 0xd74383834f1f5a 0x3eb44bb50ff8dca)) (q (w 0x1ca479783bea203 0x441660283bea207 0x4152883cc991c6d 0x442667886310d96) (w 0x442e3d787d10735 0x21b4435910910cd 0x27e64fc90e0a213 0x3a0a886c4ab0cdd))))) (q (q (q (q (w 0x8f40da510f832e 0x1cb2889c2db2223 0x4082878ca3721e2 0x1dc43b387b30732) (w 0x40868128021047a 0x34c3cacff90f29 0xb6c22990209ff3 0x408615c84e905ba)) (q (w 0x90612082390149 0x205284cc0f72131 0x2bb240ac54b156e 0x182255bd08720de) (w 0xf8c2194aed95be 0x44566ce8034a0df 0x91c4ee51178bda 0x446636d830d0432))) (q (q (w 0x24a4185827915bd 0x43860f590e11bee 0x131c48b90e70a09 0x2a2480b8b30a1cf) (w 0x90c5fb511b858a 0xba487d511d84ca 0x447e0de8a8ea1f7 0x1822858c0852161)) (q (w 0x79411051218cb6 0x198434b5123853a 0x44965158713053a 0x33c2893c58d122d) (w 0xe1457f51298e9e 0x44ae31f823295ff 0x16b2547ca8f0465 0x170c1fd848d088a)))) (q (q (q (w 0x1d3c83b90a10976 0x44b42ba83faa25b 0x43341fd512da0ee 0x2a3a897c74520ee) (w 0x9a45158e13163a 0x704043821f0446 0x6660cc83d6951f 0x384e07b8a8305d5)) (q (w 0x1822898ce110c0d 0x3bca899c7290c8e 0x1d48525135808e 0x375e03a8dd6a14b) (w 0x10ca89bc2550465 0x3334221913987f6 0x1044305826f1c22 0x44ee03a81ed13e6))) (q (q (w 0x44f670b84251931 0xbbc17582c7130d 0x3d2289fca83130f 0x2da40074f498c4e) (w 0x45061bf88a096d3 0x32f627283e31979 0x449255bc19d156d 0x2d046fd5125895a)) (q (w 0x197c14e8b249bf7 0x18cc1f785eca287 0x451e2e98d88a28b 0x197c11082710e79) (w 0x2cdc1b88a2b2106 0x197c4a04b37864e 0x1bfc1b98a392106 0xe5488249418ce2)))))) (q (q (q (q (q (w 0x4526323860aa20b 0x17b28a5cd270881 0x44548a6c1c307ea 0x2e8288ac1c307ea) (w 0x1adc2f7514f8042 0x11e489a51518d56 0x131c284891705fe 0x3cb48208a42a2a7)) (q (w 0x455656e800ea083 0x87c8abc26903f1 0x74c17f51598446 0x15642a8899ca2b7) (w 0x176e2ed84e8a2bb 0x2fea5d4c3531751 0x458617f915f84ba 0x34c73e51639e76))) (q (q (w 0x26341e78e76a2cb 0x42844fd9076a2cf 0x3f4c2db51698976 0x45ae259869a9fa7) (w 0x2dc255bc31d156d 0xdaa5b8c1591e8a 0x2b5483c436b833a 0x65456a83e0a0f3)) (q (w 0x41e60ca9078a2db 0x41e41d6829907bd 0x45be7f283daa0f3 0x288a83cc19520f1) (w 0x77c5124a238806 0x45261fe9148a2e3 0x3cf45c482790615 0x84274517383d6)))) (q (q (q (w 0x3bea8bac2dd206a 0x24a21e7c9b9079e 0x26e670c82cb1596 0xc565c553145d) (w 0x45de8ba84e909ce 0x15340b0878f0f39 0x3041ad8355036a 0xb742738003022e)) (q (w 0x131c15c917505b6 0xb741ad81b48183 0x4565416185b6 0x1cb42ff90f08f1f) (w 0x6d2565ca470ec6 0xfa47ed4f719ee2 0x3f6e26384e909ce 0x157c325880b1f8d))) (q (q (w 0xff47dc4fc79f96 0x3f2e8b382209f73 0x25fa833c38d20cd 0x3622878c5791472) (w 0x44a636591290d7a 0x27028bcc3530301 0x45ee505837f0532 0x12b48bec4b70891)) (q (w 0x2e8486982dea2ff 0x460611e87cca1a7 0x2b1c1ec5183866e 0x461618e82af0c72) (w 0x395e18e86f11cad 0x461e0d383e31b61 0x27028c4ca390e31 0xff4284518b84d6))))) (q (q (q (q (w 0x35d41d3518d8c0e 0x463e1bf89489aeb 0x1bc439c84931745 0x369e0c38da6a323) (w 0x182a8c9c35305bd 0x177c27451958cb2 0x399431c89dca32f 0x466e0c1892aa333)) (q (w 0x3cec1a9838b07b6 0x467606f82b905b6 0x467e7328c1312f1 0x6028d0c6590d31) (w 0x17bc2f4802b0e1a 0x65407b82f4a347 0x3d6e03e8f5a85eb 0x1b2c1fa80f52345))) (q (q (w 0x10440f8860ca347 0x41742f751a58466 0x7ac7e5505d8bd2 0x1b2c82e4fcb8dbe) (w 0x5542158150a0bb 0x39946098692a34f 0x45ea609cb490cae 0x72c2f7517b8af2)) (q (w 0x196422451a987ea 0x46b614c83d8a357 0x139c7e98e2f0fd9 0x1abc3034fd3898e) (w 0xf7438c86830d56 0x16ec1c586e30306 0x11ec2398f090e4e 0x154c2a6871b1e86)))) (q (q (q (w 0xff40228fd30a96 0x131c2c68a31122e 0x18742bc8892a35f 0x18744c851b1a05e) (w 0x12ac34d51b390fe 0x1bcc62883ef0892 0x2c4c64a91b58bd2 0x46cc36585d30c62)) (q (w 0x187447651b390ae 0x2d4a8dcc893236f 0xdfc8d951bb8cb6 0x21fc30e8870a367) (w 0x46fe6288c95237b 0x282a6c4c6cb1b11 0xdfc8d98857237e 0x1aac3579130a367))) (q (q (w 0x1b8c0c1871907ba 0x3c2439385bb0716 0x3d0c238847b08e6 0x3f4c2a585530a9a) (w 0x28c448b83fd008a 0x44c639084c70b1a 0x264267bcb2d19ed 0x21c28dfc8830c3e)) (q (w 0x46cc8e0c8830c3e 0x7ac0438220a367 0xf848d7894ea387 0x7424a7c329055e) (w 0x86c78e86930c62 0xdb45a98a730cb6 0xb44157894f06fa 0xb2c70c494f8652)))))))) (q (q (q (q (q (q (q (w 0x21fc365917aa38b 0xca443e88830c36 0x215c8d9894f2262 0x471e4c68220929f) (w 0xdb453991c9810e 0xca44a791cb86fa 0x46d24a7c8572366 0x1b2c5898c950d7a)) (q (w 0x23fc1bf91b38c62 0x46d644b8d2f0c3e 0x23f24a7c94f1101 0x46cc6098ec39d86) (w 0x473e30f8906a39b 0x464478951d1913a 0x25e42348d751746 0x1b2c8e886d71292))) (q (q (w 0x23f28e9d1cd19ee 0x196c30e86930c62 0x31446098b53113a 0x199467e51d586da) (w 0x47446ba8b5319fb 0x474e8e991d519ee 0x23b28eacc13110d 0x2de28ebc8f10c36)) (q (w 0x43228ecc32920f2 0x35d44a48ba30a76 0x221c5d1c6cb0dae 0x23d2864c5010b5e) (w 0x2e8a8bdc32922f6 0x2e8e19490850342 0x476436590c922f6 0x1822842d1d50a02)))) (q (q (q (w 0x472c84250c98cca 0x26b2842d1d30652 0x2c4c1b68b5318a2 0x34bc30f88ff0c62) (w 0xca483c49ad8de2 0x421448189ad112e 0x219a4a7c857129e 0x21648d990798c3a)) (q (w 0x1e2c30e88a6a10b 0x1874444478b864a 0x11ec82d517b914e 0x2b646288a0aa0b7) (w 0x46cc3c5917b0d9e 0x21aa3c5c94f210a 0x2222505c8590c3e 0x4702842c8ab0c3e))) (q (q (w 0x196c349478b8f16 0x42145a9863118a2 0x1e2c1b6837922f6 0x34dc580478b929e) (w 0x26c2742ce850a96 0x8cc22486f50aca 0x2c944ff86590cb6 0x3a1443284bb1d2a)) (q (w 0xabc4ca818313e6 0x3c07582ee9d0b 0x88c1db81bf058e 0x470c04389f31c2e) (w 0x1b3c4b983d91d0a 0x7ec390894f10e6 0x451a742c78b055e 0x86a8a3c6d30382))))) (q (q (q (q (w 0x70488f898d14e6 0x21fa738c5d31ce2 0x470e441917b8c36 0x7ec43989731ce2) (w 0x3a163c5894f1d0a 0x29cc42d83292391 0x3a141be836d06f2 0xdb6440894f0f16)) (q (w 0x1e2e48189ad112d 0x2e8c5bb49ada3a6 0x14048ea82f5115e 0x2dfc47b42f58652) (w 0x240c4548a8f18ba 0x472c17a4ba38652 0x215c4d683291746 0x1f6a17ac94f06da))) (q (q (w 0x46fa1b6cac70242 0x2f0c8d3494f8ea2 0x6548d1905d07c6 0x2e8e2c689170216) (w 0x1d4c3a884c711e2 0x2e8c4494bc385a2 0xb444a78bc30c3e 0x474467b8753098e)) (q (w 0x3a4a7c7470ea2 0x268c35d82c7234a 0x46a47308325124a 0x1d4467b86cb0ba6) (w 0x33dc2e9894f210a 0x187c47f49258ea2 0x1c3c713494f912e 0x174c492837d06f2)))) (q (q (q (w 0x33dc50586cb129e 0x36c2492c2f50ea2 0x3ed25d1c3f50386 0x40825e1c00f1a0a) (w 0x3f4c085811722ca 0xae47258a31122e 0x2dea682c58d098e 0x23b40ca8d051f96)) (q (w 0xca404388830c36 0x654682887c9d0b 0x43ba7dac3290ea6 0xf3c0074fcb81d2) (w 0xca42c68fcb10ea 0x3f2e0ca86cb1746 0x22dc1e7836d001d 0x2e8c7da8fcb0652))) (q (q (w 0x174c88f86cb0ea6 0x21cc3a987511d0a 0x44ec801436d976e 0x471a5dbcb9505de) (w 0x27f45db82c714e6 0xdb43678e71010e 0x1d4427088570652 0xdb649282f50e8e)) (q (w 0x2f0c07481211cf9 0x65468288bb079e 0x23dc2c690ed1152 0x23bc4818329010e) (w 0xdb21e7c86916fe 0x1d4449283cf06fe 0xbd617a87470ea6 0x219a1b6c0d31521)))))) (q (q (q (q (q (w 0x22521e7c86b2366 0x21fa492c8992366 0x2f0e4418bb7a366 0x185c603c613180e) (w 0x28f217ac37f05ea 0x266c589854b0d7a 0x2b9251ec6cb0c62 0x2bb43064d0584de)) (q (w 0x39f6204860a95db 0x7ac6158ac71c31 0x33f2742c323058a 0x33f65a9837d074e) (w 0x4022615cc2b158d 0xaf481a4fb58976 0x22f48d988b89f97 0x15348068726a007))) (q (q (w 0x139c3508a3107ce 0x131c4dd9175206a 0x187c30e8bc287cf 0x461445d4bc386fe) (w 0x400a804d1af236a 0x40243098925230a 0x152c08a871b1106 0x21cc26384e7122e)) (q (w 0x2f0c4385009a1ce 0x461469a887ca043 0x3e7c877c2af10ea 0x2f0c80488832042) (w 0x44ee7cf9002a013 0x9e48908b2511dd 0x1b1416382330ed2 0x262417582ef0372)))) (q (q (q (w 0xabc1ec86cf01a6 0x45443a51658646 0x30ac8d2c9172347 0x408419182af07b2) (w 0x341a804c8832012 0x114c089810f0022 0xf8c273891720ba 0x253c06f85d31376)) (q (w 0x40862638889112a 0xc745c483a92359 0x37c855908f1152 0x44c448651a78266) (w 0x60c09c5131913e 0x26ec7f68d06a35b 0x46d608991af821e 0x60c2dc8553235a))) (q (q (w 0x469c898831d1722 0x19c430b861b1f3e 0x3f945c851318e42 0x44c48d291ad863a) (w 0x186c30b86712042 0x39845638d22a263 0xc5c60682c52352 0x253c44585d30dbe)) (q (w 0x2dea691c6cf112a 0x46fe191890d1ce2 0x46fc8618e8511ed 0x19c489891c99a46) (w 0x40247cf861b0c2e 0x184c3c550099786 0x22ea3c5c925239a 0xf62898c8c11826))))) (q (q (q (q (w 0x3e7c898831d179a 0x23f28e5c2af0c26 0x395c89d51cda366 0x4cc28091cb239a) (w 0x3e7c45e513b8f16 0x44ec44c89071cae 0x248289dc1330a02 0x3c4a888ca772222)) (q (w 0x25e439d919108d2 0x1b5c3658d751292 0x23044868b7b0de2 0x469c5e290e09e27) (w 0x395c18e8b911206 0x14044d68f9f1e26 0x186c30b86710266 0x39c448149ada276))) (q (q (w 0x395c738c32316f2 0x26b47cf8d23237e 0x185c33881330a02 0x2f0c804913b0c36) (w 0x402606f9080935b 0x42064b585df1375 0x16142c6900910e6 0x43bc438513b935a)) (q (w 0x26b42c68bc32276 0x45948cd8994a1df 0x2656309858d10e2 0xc8c43a8c2b07b1) (w 0x43bc4ca8871055e 0x220c4d68bc3176e 0x21c48d68874932b 0x16145e19009067e)))) (q (q (q (w 0x3fba804c9ad0b1a 0x2c027fcc8931ff2 0xc8c0698d6b205e 0x2c0608a8ff9067e) (w 0x35ae8df90c310fd 0x186c8048b012391 0x2f0c4ca86710c2e 0x26564d6858d0b0a)) (q (w 0x43045f5832f2339 0x4cc37f889d1112 0x26544d685851786 0x37c19f4b0185ea) (w 0xf627fcc2f510e6 0x40261579131063a 0x40be4838e5716f5 0x395c8c28d35208d))) (q (q (w 0x3fe481782af2262 0x14042eb86130c36 0xbd44ca89ad0266 0xa645c4502f9602) (w 0xc745bc890307b2 0x40268048f131cae 0x400c72b91cd120d 0x240c5c488fca007)) (q (w 0x3c4c8048e570752 0x3fe480186710c2e 0x26540998501205e 0x33da580cb0105ea) (w 0x1e2e30d85d70f16 0x152c11986f51361 0x2c9427389ff0cb6 0x3b6c47a91650976))))))) (q (q (q (q (q (q (w 0x131c1578c5d1206 0x20544a94edb8646 0x131c76d8907102b 0x184c30d878b0646) (w 0x35d4737894e8f17 0x225437886710c2e 0x4732492c89d124a 0x39c262ec32318ba)) (q (w 0x2054737c9070c2e 0x1e2c492832318ba 0x26545808585098e 0x1e2e17a8bc3135a) (w 0x1e2a40ac65b1649 0x43c1f3478b86fe 0x429c2c689171f82 0x187c30c908511e2))) (q (q (w 0x249609981fb0c3a 0x175c30b858d2041 0x249467b88991126 0x265630d8882924b) (w 0xcfc7cf858d2135 0xb3418649ad8266 0x7ac1d48411001e 0x2e8c5c48e290dbe)) (q (w 0x185c365831d1152 0x429c855908f1603 0x22da5e1c13301be 0x1c9c2fb83e721aa) (w 0x43c1fe91750d42 0x131c48b85050226 0x42c87088ee87cf 0x23c47f5831d0c2e)))) (q (q (q (w 0xf9c2c68591116e 0x131c4dd84e708a6 0x227c58088aa87cf 0x24945e183e716ee) (w 0x1d4417a8995135a 0xf9e3c587470ea6 0x30b2492c61f1105 0x23c4742858d1f3e)) (q (w 0x175c30d8b7f19ee 0x1d4c3a882f50dfe 0xcfa4d6c3e70f16 0x3e7c2c688931b3e) (w 0x226430b8d229603 0x23e430b88f69787 0x2c046b58bc298bb 0xbd41f38925135a))) (q (q (w 0x26b63c587530ea2 0xc74870810b1fdd 0x22bc06f833f1182 0x185c30d8e6f1206) (w 0xbd437f8c3523a2 0xbd63c587470ea2 0xbd41f383791359 0xf9e8dd869285eb)) (q (w 0x25aa3c5cc9518a1 0x21da4d6c9bb230e 0x10248ca42f585ea 0x2f0e31c90da9603) (w 0x1b5c1198a732191 0x28ce1f78a32986b 0xc52691c4ab2341 0x18e41194d6ba16a))))) (q (q (q (q (w 0x1bd463b871b1b3f 0x31da737c7190d7a 0x1b7c38e8c870d7a 0x59e0b385489ce3) (w 0x355a76dc6b10d5a 0x9a43494d578cb2 0xe1c32f8cea9e27 0x19843484feb9472)) (q (w 0x3c4e13a8f129ff3 0x400e71382450bd5 0x4026379856d0e39 0x8ca810c1d32291) (w 0x40be35e86f518ee 0x197c22484890d21 0xdcc2c0856d16de 0xdce31888c11472))) (q (q (w 0x160667586651471 0x434a823c66519d5 0x9b415a5085821e 0x4fa136c0b30156) (w 0x425a860c069030a 0x1bd489550c98eda 0x139c3c784e8a1ab 0xaec4ce478fa2ee)) (q (w 0x29ae2308a6aa1b7 0x28e438c90d50e35 0x43be2a58e36a1ab 0x425a535ca6b0e29) (w 0x15e486a512b850a 0x44c63328ae4a1ab 0x5a289dc1a905b1 0x151c26f45458a8a)))) (q (q (q (w 0xb2c51d8351019e 0x137e28f8eec819f 0x5ca2a3c5a51d95 0x1b7461d4173858a) (w 0x3b2e1628f329877 0x4372776c5191ec9 0xc847604f338632 0x316e3a28c5a9d83)) (q (w 0x3a526b6c6d31ad9 0x148c02d4e958e9e 0x3bee1908efa80b7 0x265a585c6cf1615) (w 0xc9c84c49978e9e 0x426636991a89ecb 0x31da7dac74f1f69 0x1b6c79a4c778dbe))) (q (q (w 0x329636e8ca49e6b 0x421a86ec32321d9 0x1d0c8665087863a 0x2a3e1938a8ea19b) (w 0x2e42876c07f2229 0x1d248a14b91863a 0x450e2959168a22b 0x3faa609c74b1825)) (q (w 0x1b2c86a4feb8e86 0x3b2636a8ec8a1ab 0x4222569c74d15a5 0x1aec8455089858a) (w 0x26ae18c89aaa117 0x46128b2c3d322cd 0x3ed46b951678ea2 0x405636090149ae7)))))) (q (q (q (q (q (w 0x439287dc2e521f5 0x1d1c72b50e5800a 0x25063a189409caf 0x53a892c74f2249) (w 0x14ac896414b8296 0x3b365cc8ecc829f 0x44b636783851345 0x119421591230c81)) (q (w 0x73c163823309f2 0x179c6a78009049e 0x1b0438e86c709fa 0xbac367857f05de) (w 0xca2f3c385020a 0xf47f440339ada 0x25061c289409a9f 0x367a4dfc54b137d))) (q (q (w 0x35b638c871b0dea 0x198434c4d9f9472 0x102c2194fe98956 0x387670e8690a247) (w 0x3a3e38b8e8f07c1 0x45a635a86c10629 0x152c1f190550e39 0x396672c8654a0ab)) (q (w 0x41da5f0cbe112f1 0xb72897d12f1bf6 0x432c34851778356 0x41dc6fd814ea197) (w 0xc9c547912e9bf7 0x46160258432a25f 0x10ca893c115224d 0x465609e918780ba)))) (q (q (q (w 0x174c06791310465 0x3cb42dc519d93ba 0x44d418051a18ece 0x131c06e81151a86) (w 0x100c3005135977e 0x2302003c0070086 0x78c110460193b2 0x1fd41b88a2b2106)) (q (w 0x28ac4c347f58d9e 0x37ee8978dfaa34f 0xb8c804d0090891 0x174c68c8d571466) (w 0x240c47e86df0c62 0xcc444e86190c3a 0xbd41dc83330d9e 0x17a473c8e70a25f))) (q (q (w 0x46f431885d3038e 0xee41c28c11098e 0x225a738c6cf05ea 0x225669788950c26) (w 0x131c4dd905509cd 0x224c30c88eea0ab 0x216430c8868a353 0x46a42c690e72377)) (q (w 0x39c444a863120aa 0x3ee2738c6cf070a 0x3ee62c68a310312 0xee41988e710665) (w 0x371444a4e7185ea 0x46fe63c89dd1cca 0x46e47dc907910b1 0x41e43189054a0f3))))) (q (q (q (q (w 0x34c17289bb07c6 0x131c8df912f1ce2 0xee419986cf0662 0x1384280852d05ea) (w 0x185c30c889885cb 0x44c4515919c9ce3 0x398436791d10de2 0x33dc738894f0ba6)) (q (w 0x439e2c690e6a0f3 0x44be449861f11e1 0x4e40228553235d 0x28c46bf818921ce) (w 0x282c2eb9079225e 0x138428082e519ee 0xee41988333098e 0x9ac6b542e585ea))) (q (q (w 0x196c305869907fa 0x46c2505c6df03de 0x12ec5054d6b8b5e 0x1b7c6b58e6f1456) (w 0x1d3c16286cf112a 0x227430c89029417 0x1d3c6e18a0a9ad7 0xbd41dc83310666)) (q (w 0x29e2172d1c105ca 0x1cb47ba8a0b8776 0x11cc23d85bb0e4e 0x16342838a31008a) (w 0x15347a14a79898e 0x141c0228fd30aa6 0x28c453c8dc3898e 0x1cb27e9c4c70b1a)))) (q (q (q (w 0x16345188f632042 0x355c5199008a0f3 0x34642e98e270496 0x1b7c8d7c6cb0c62) (w 0x46c68de82e50636 0x1bcc8dccd570891 0x1b2c72d51bf8d6a 0x106c34a4e5b8c62)) (q (w 0x448430381f1041e 0x1ad437a82330cb6 0xcac73082e31cb6 0x34642f483e32362) (w 0xbd41dc84c70ba6 0x7c68de86310d96 0x1bc43a18feb1625 0x265c8d44e61a37a))) (q (q (w 0x46c617a88a91fa6 0x1c9c3508f750f1d 0x245c02285f71dde 0x131c2c68a3114f2) (w 0x1e3c4cb88928f1f 0x35ac8d88619138a 0xbd417b831b1cc2 0x7c48de85d705ca)) (q (w 0x396c82d90549127 0x45c1c2872d0dc6 0x1b2c45d839312fa 0x141c51880450c62) (w 0x265e26382f50b1a 0x18642fb8f7d1389 0x131c2c68a31132e 0x28f24e2c2f505a2)))))))))) (q (q (q (q (q (q (q (w 0x1d3c25d8fb52196 0x37146b589c52352 0x18c40f888930656 0xbd41dc84c7237a) (w 0x18fc80441f185ca 0x1bc43658a39233a 0x2cf470f42e5a262 0x7c48e048938b0a)) (q (w 0x271630f88bc83e3 0x187445c4b3d9116 0x41e2804c88b1cc3 0x1ad472d505b8726) (w 0x131c71391af0496 0x174c2f483e31a32 0x432e8de86310d96 0xe1472d8a33237d))) (q (q (w 0x174c2f483e32196 0x46f431886cb098e 0x2dc0228ffaa197 0x161428385050b6e) (w 0x139400f83e32086 0x35ac6f6854b09ce 0x175c26390cb2352 0x370c4544ffba37a)) (q (w 0xc3a6e1c47b0bee 0x396a8cec6b70d8a 0x17ac71383e30496 0x1b2c80a919d0bd2) (w 0x186444551af8c62 0xe2c8d783931176 0x46f40f88dc30e5a 0x1634283810b1462)))) (q (q (q (w 0xbd47fd90cb2352 0xba482a4dc3898e 0x17a435b911b01a6 0x18c436581f12062) (w 0x141c0858721237a 0x3fec86591a90b1a 0x396a174cdc3098e 0xba472dc3e3070a)) (q (w 0x42c8de81f1202a 0x432c8d4858d0a0e 0xba66e184c71ff6 0x18642fb8f7d1115) (w 0x28c46e182e9132e 0x3fec86591a90b1a 0xba68de82f5098e 0x1a442b285751031))) (q (q (w 0x18c46b584bb1bda 0x15948d548198e9e 0x12ec8df869119da 0x20642e985e907de) (w 0x1d3c8de86310d96 0x92c713481985d2 0x21d24cbc5d31a32 0x1adc362838b1a3a)) (q (w 0x400c13783bf1b66 0x12ec7da869104fe 0x1d3c31886cb132e 0x36947da4ced86a6) (w 0x28f46768a2b0976 0x18c4174874f1032 0x7c417a84c7237a 0x416c7e941f1a382))))) (q (q (q (q (w 0x42d43ed42e9898e 0x2b94306827907fa 0x20662e986df03de 0x44d251ec411001d) (w 0x4547f78ced8b26 0x2f0c4ee4da59f3e 0x30d25e1c7431cca 0x356a6e1d083149e)) (q (w 0x1bc43a186571126 0x3bca449c4c7110e 0x16a405b801f08e2 0x152c29d84e709ca) (w 0xff40228c991c6e 0x356c2c285070a0a 0x1abc44387431cca 0x140444986b70d7a))) (q (q (w 0x224e2fa81f1098e 0x38da713c3fd1c35 0x387c64c86af1d6e 0x316c2c2850507fa) (w 0x399432b8d5b0dae 0x224c3a788870de2 0x240a449c1f1098e 0x22a27bec8fd0c26)) (q (w 0x2202453c8a70c26 0x3fee43f8fd38c26 0x260447748939126 0x14146938f969303) (w 0x114c1f48fd11c36 0x37c4dd84e707c6 0x1cb27cbc4c709c2 0x1b1432383150716)))) (q (q (q (w 0xff4085860d0c16 0x163436f8a310a0e 0x7ac26388a51fa3 0x139471085e2a007) (w 0xb5c220869d07ca 0x3bbc3968f090e52 0x3bf45f382611b66 0x41cc5df80e11c5e)) (q (w 0x22dc1c98a472102 0x178e2fa84c705d2 0x1a7644f905b1149 0x178c476905b1171) (w 0x21f22f1c4c70d3a 0x178a710c5f505d2 0x7c444981fb2006 0xbd44498e2105ea))) (q (q (w 0x13942c28ae28bc7 0x41dc1fe83e30a0a 0x3e5c42b852b2142 0x2b8e2d784c70976) (w 0x224c0f886ff10e6 0x21fc2f1874f0bea 0x28c42fd8a468bc7 0x131c47b88ed0f1e)) (q (w 0x224c2f188a71fa6 0x184c571478f85ea 0x21fc3a781f10dfe 0x224c2f188a70f1e) (w 0x28c480d85068bc7 0x221a3c7c58d20b6 0x131c272854b1bda 0x18c42e985e907c6)))))) (q (q (q (q (q (w 0x21f2449c5e30d96 0x36407080df0f1e 0x27e23c7c4c71376 0x21ca571c321140a) (w 0xf8c17a88930f1e 0x1b2c31885d30bd2 0x15e470a478f8bc6 0x1e3c449c74f0c62)) (q (w 0x42123c7c5e303e2 0x4fc09c83530072 0x131c06f818920aa 0x388617a86cb0bae) (w 0x23044858f311d39 0x13942a58ded1206 0x1e3c2f184c71376 0x36407090c89e13))) (q (q (w 0x25ac8398cd705b2 0x131c48188c10572 0xd4c51683729f2f 0x3e5c3a18ded12f2) (w 0x40c42f481a70d6e 0x1b2c1dc8f0907c6 0xbd43c785e30c62 0x1d0c7f5897886e7)) (q (w 0x178c31886cb110e 0x3c241b9887c9e13 0x9fc52d869a86e7 0x25044bc4a5b878a) (w 0x175c1b988af0e86 0x7c42f186310d96 0x139c08d84e886e7 0x29e428380451eea)))) (q (q (q (w 0x131c2c68e211462 0x40c208dc2f50bae 0xd4c1f182df034e 0x1b2c263905509d2) (w 0x17dc28249418c62 0xbdc08d887c94f3 0x17ec1308efc9c43 0x1141c98a470e5a)) (q (w 0x1634518811b143e 0xbd40f881fb098e 0x77486490948237 0xe4c52382b920e6) (w 0x388408d88ef116e 0x131c4a080d901c2 0x18c42eb81f103f6 0xbd41b9878f0bc6))) (q (q (w 0xa7486a411b90e6 0x178c08d874f1f6a 0x41cc84a411b83e2 0x28221b9c3930572) (w 0x4e22f1c2f71c9e 0x62c2f1886f0c02 0x42c47a90b110aa 0xbdc79981eb1786)) (q (w 0x1504224478f8632 0x32048668ceb0926 0x3df47598c790e86 0xb143c789418baa) (w 0x3dc89f478f8d9e 0x282619380871c2e 0x287e460833f10de 0x14142a583fd220d))))) (q (q (q (q (w 0x1b3c0f884c709ce 0x161436b8e650236 0x287c37887431ab6 0x7c408d878f0d9e) (w 0x3d5c7794a1f85ea 0x4546a1813d0b16 0x35c06e81891f3e 0x385c8d34c79898e)) (q (w 0x31e44378327010e 0x1e3c36788f51182 0x17d417a81f10236 0x4692640ca1f01a6) (w 0x469a675c8570b0a 0x21c70b4e218d9e 0x3c261938eb39c42 0x34c08d81f119d6))) (q (q (w 0x320437887431ab6 0x7c408d878f143e 0x1bc44df4a1f85ea 0x184c68349bf8e86) (w 0x16f401e8c79089a 0x62408a8d43027a 0x139c272801f01ae 0x184c4344c81898e)) (q (w 0x20459b4ceb90ce 0x16dc0c585851d32 0x197c34c84990b7a 0x33ac1938e21053a) (w 0x26fc27380d31902 0x3df43a189811dfe 0xee4263878f143e 0x1e3e08d81f105ea)))) (q (q (q (w 0x7c40f584c71fa1 0x287e0c28138937f 0x287c4328e4f1409 0x1e3c4df90b11096) (w 0x42c0f5831905ea 0x26fe08d81f11e66 0x34c7108e271931 0x3ccc36f810b137e)) (q (w 0x26fe08d81f10632 0x416c1f18fb910b9 0x1384280852d1376 0x10ca296ca09098e) (w 0x27cc20889c10d1e 0x388407d80eb001e 0xc9c0438e171456 0x139c19f854b10ca))) (q (q (w 0x14b445b89bb07c6 0x46c36781f1098e 0x14b64df82f50f1e 0x131c82d90e710b9) (w 0xbd408d81f11e12 0x33b47cf468f81a6 0x282478488649413 0x34c34788b70726)) (q (w 0x7c42fa89bf0a5a 0x14b617a878f0236 0x16ec6a784731fb5 0x43c2a9813f1462) (w 0x6244dd81390b72 0x33aa239c58d098e 0x260417a84732016 0x46c0f8831913b2))))))) (q (w 0x2202347c52d0f1e 0xe4c7b18a310bf6 0x26042c6868f1dfe 0xbd4263878f0a5a) (w 0x40c435e8e5a8a5b 0x131c29681c11b12 0x296c11b03e2 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,2231320101671669092205642664525828),(17,7674638256168252850309),(24,8412688191692588884104),(25,140754468642997),(45,999917325045055623),(47,144128933447737351),(49,184661330094096391),(60,936845490254913669),(65,968388282382753937),(71,1013422626436186257),(72,66498963782546636447826053),(75,1216014784571498502),(76,788210208870621316),(86,7674638250120938897544),(87,292766964148019217),(96,16617317556470261530976146540778913798),(103,41543324348218522390642658449754120375),(104,968373436022988947),(115,3099287203109908037636),(141,1139543208956190805),(165,7231956926947981451346),(167,42208120912556818846583179231943139460),(176,722987208486467894123423760388),(177,9224227824150620029075),(178,1126021967399051411),(179,9224371956933029675195),(185,959367338091946117),(204,7121298999747529801873),(207,77380144799411771630887057),(228,1062975419295572101),(248,139099495915605),(254,2398355985748178935849),(263,833265998501306502),(277,220455974060076),(288,2951753796110950449160),(303,30239925592079),(310,4868293345967529398097962876371080),(323,980482665629869768148489871384),(325,1148538315999994054),(340,106115355779217),(353,15089697890763104739346),(370,5172640916414970015943124164640951),(372,571966685308191139514756374581),(373,846777897163456660),(378,139094060081216),(389,855785096552431766),(393,382835107532316694),(399,9445872482560169607321),(414,14905252968024146075666),(415,391859900516605972),(418,9298023808193998979227),(422,9076897086833086128283),(423,563017031214342189),(435,4575067281746565644332),(437,1148541612991119529),(438,108311895253074),(441,21103522889472256862695575337618964498),(452,8301863588420205617300),(462,1432213955031851062),(464,414377897445457925),(465,4648863265240792809516),(467,140200686117036),(487,633901771793495298795885068312),(499,633901773564598946090261651632),(508,1031445275444158597),(522,8191327264457945718919),(531,72544293960510362747142292),(544,224306412503116),(551,53332622811168),(563,923346238124064922),(569,38386973832974677137629204),(574,38387453479846891496267846),(578,125908847091925),(584,1035945575395221638),(593,508960090381033489),(599,123709689569425),(604,1022438075987951764),(608,139104395829441),(616,14351972260597132320786),(623,127008694296791),(635,990910679573102740),(639,633901773527669425848832401556),(647,999917878962077846),(650,123709488226454),(662,1139543211908980821),(666,441403896880578610),(667,14757823148216879308818),(668,4685896383670841393178),(670,1144052860663341242),(674,122608030015634),(675,1148538315932745878),(704,77380661434351571055337644),(744,213861857525859),(749,3726688205987186515988),(753,628950011267387380373306663038),(755,139102516609205),(758,129757741613220),(760,76473561133181838197891236),(761,1108016365720461478),(768,76776124426792095321604117),(773,130857387475110),(775,8523422683936004055175),(846,4685791270593901910632119677755444),(887,15053110685878018850874),(909,1153060608667254972),(911,382838957635182617),(926,1153061708313116862),(927,963869838073323654),(943,631425591586592153365460287678),(944,213856219611140),(945,572010484829167686),(946,216055242866692),(947,218254266122244),(948,9445602263833815408807),(949,213858904293420),(950,222652312633348),(951,3318039),(952,224851335888900),(953,7748447747163028619411),(955,3318025),(956,3285261),(957,3318031),(959,3252501),(960,3318037),(961,3350805),(963,3252503),(964,9445746397715736682656),(965,77380587593330981445533873),(966,3350807),(969,3318043),(970,1139534415682609300),(972,3318049),(973,3350817),(975,3219749),(976,3252517),(978,3350821),(979,3186983),(981,3252519),(983,216057927548972),(984,14757656497436332810258),(985,217707194990636),(986,14905230450026009223186),(987,222105241501740),(988,224854020571180),(991,3285297),(993,213861052039244),(994,216060075294796),(995,220458121805900),(998,4575080794195117850668),(999,3187007),(1004,3350847),(1005,8523251547150365327510),(1007,3219781),(1008,3252549),(1009,3318085),(1011,3252551),(1012,3285319),(1013,3318087),(1015,222657145061452),(1016,14647120165776485146642),(1017,217709342736460),(1018,626470504448260277880801624200),(1019,218259904036963),(1020,224307217989731),(1022,3318097),(1023,216060880781411),(1024,3763586205431351590988),(1025,3252585),(1026,3542193746401240399948),(1029,3318109),(1031,15952663001182005286527008519512702980),(1033,3318111),(1034,9445818460258180661423),(1036,571997515942244698599381983317),(1037,1148541615004664012),(1038,1085494518890045575),(1039,117111210000518),(1040,1139534415078260870),(1043,18135842856281024290144260),(1046,2990417),(1050,18135842856281025699545094),(1053,1085493419378417797),(1054,1040455772025577638),(1055,1040455772025577641),(1056,140202833862860),(1097,9335137995816192188585),(1098,15436906664),(1105,84122639433780),(1107,126459139489844),(1157,463924093772251215),(1158,131956831862838),(1159,101167217877125),(1160,9076653869361651949718),(1161,846777897163497605),(1162,69827377741886),(1163,51682885672982),(1164,779213455983067284),(1165,563009333223923780),(1166,69825297276990),(1167,108313439240333),(1168,382838957366747161),(1169,73751596286481079238598804),(1170,1966121),(1171,9408812373322977894598),(1172,130857387319462),(1173,391843406298685460),(1174,1153061708313116883),(1175,8117549265121833009292),(1176,67624126308374),(1177,51682885394454),(1178,34088551882774),(1179,9445881522748330311893),(1180,563003285574426644),(1181,9408852906269715611798),(1182,69827377725500),(1183,959382181498790021),(1184,42041784871397876070887030950716579966),(1185,8744711522236567945300),(1186,9445872512251077689564),(1187,138001528119390),(1188,9408979022452780179644),(1189,8117540287063797440665),(1190,192970331111500),(1191,131956831748198),(1192,9445881522748867182780),(1193,1148557007965921461),(1194,119307280056404),(1195,119307280056406),(1196,123705863905344),(1197,77378373466070449354752054),(1198,9335151512112632447172),(1199,977386682524008512),(1200,833201119059836952),(1201,68311392817365298125914152),(1202,1108012517094514854),(1203,1040450275608510614),(1204,69827377872990),(1205,30240126828564),(1206,572017632124526614),(1207,572017632124526662),(1208,572010484829126688),(1209,833265441161150488),(1210,9003024536647971258573),(1211,69827377872958),(1212,9445881522748867313852),(1213,1031448024155627655),(1214,572024229194113079),(1215,9408979022453115945148),(1216,126459139850336),(1217,10805780544),(1218,7969822186296669438016),(1219,73751411801025943365296276),(1220,1112492474403037332),(1221,3172948079714691497988),(1222,106115355779241),(1223,106115288473640),(1224,101715093749800),(1225,990910679573176468),(1226,1966181),(1227,73753182900152591254454440),(1228,105007722922016),(1229,9445872508951536042172),(1230,3320765255823988736044),(1231,1148550412171165868),(1232,7932928714643804070023),(1233,1098981675520925843),(1234,9002970478057333629075),(1235,77380144655278989490192553),(1236,118210855846020),(1237,9408699765738161119380),(1238,604184563086348964645103378452),(1239,9076626847213796114495),(1240,9445872513898734166197),(1241,9076901584935490994326),(1242,990910129817165977),(1243,9408695262688423854230),(1244,77077544251979760252846246),(1245,47834460618772),(1246,77380587633871627382128813),(1248,77380587606836832189685934),(1249,1139529467276443796),(1250,131953609588777),(1251,118761014739080),(1252,105015844151461),(1253,9445872508950931939516),(1254,1153060609002676412),(1255,118761551667347),(1256,131956697399320),(1257,571992890495336480),(1258,1144037465621381275),(1259,100617327526020),(1260,1139511873076895765),(1261,7010591510958125162646),(1262,140200551833772),(1263,69219120699700039325655188),(1264,9297843613625530097688),(1265,10805780576),(1266,8302007694811517321352),(1267,69825498669118),(1268,950360688727212182),(1269,1139534415481462938),(1270,77380587521269540660576461),(1271,77075773324008039138902151),(1272,46733808001044),(1273,1040432680804884615),(1274,1153060609606820021),(1275,1144045712428294318),(1276,8523224525001905586308),(1277,77379554463061318557016224),(1278,869294245496037512),(1279,9445872508950126370985),(1280,4685909891719199383574),(1281,7932928714643804045462),(1282,100615582834820),(1283,8892199939422498898056),(1284,314467600797003071750672687125),(1285,4538191810746502094868),(1286,74357940935342691024781490),(1287,118761551667348),(1288,571992890495352870),(1289,7969822190145161461893),(1290,125909249728676),(1291,74357940935341591244529842),(1292,45633759518740),(1293,33854018585810625662386222),(1294,2576143351784017104486727181410367),(1295,292747721150988305),(1296,9445881522749001547998),(1297,31133160660864922755940356),(1298,2140029502323630850052),(1299,76171329727819428086251716),(1300,76171182140342292813521032),(1301,139100905971886),(1302,32989040255012),(1303,3689754181594427990020),(1304,572010484829143110),(1305,1139544861513105613),(1306,76473634987712128386293907),(1307,34088551882790),(1308,16980091054),(1309,75566866777478066511241399),(1310,127006948868228),(1311,100617327853740),(1312,1139511873076895877),(1313,51682885673030),(1314,69827377856604),(1315,571992890495377446),(1316,76473634987712128990462130),(1317,1153054008711504025),(1318,8855464076159572877366),(1319,77380144857956366622785709),(1320,1153054011731607725),(1321,9408974517204422500559),(1322,140204578291884),(1323,4685909891719534927897),(1324,97311141625888),(1325,633898146602046584692788396064),(1326,67626139820052),(1327,414377898519330836),(1328,77380550699847784177467564),(1329,563000535318700052),(1330,201764276387884),(1331,83015275585556),(1332,563017029805252677),(1333,633901773896676373164203933905),(1334,81919790981188),(1335,9002857885867559002276),(1336,4949479939901214698630587385962646),(1337,1040433780048076967),(1338,105011884277870),(1339,382836208453320729),(1340,499956189795901522),(1341,4612100396326712680473),(1342,75566940623001156505264275),(1343,563009333223923732),(1344,106115557138606),(1345,12685058222),(1346,68725651431484),(1347,563000536661000252),(1348,9002839869819446468756),(1349,382835108740366361),(1350,9002857884217016221747),(1351,1139536611954204825),(1352,108307600261140),(1353,69825297104947),(1354,609126650398519927660924878935),(1355,108308070047826),(1356,247720521641435143),(1357,9224227824150620070042),(1358,9445881522749001547966),(1359,9372026914934182633559),(1360,30240126844950),(1361,391851654179504150),(1362,1031448573777313925),(1363,563017031214735452),(1364,238708374114467845),(1365,563000534983155732),(1366,9371909852130196578344),(1367,75566940623001156706558099),(1368,8523260544995784310824),(1369,72845455238512379174199438),(1370,1139529467276443801),(1371,1153045212618481833),(1372,4649007398023202455628),(1373,53199193175658590463164552),(1374,83018967040070),(1375,9002984003701568995476),(1376,88515048620092),(1377,1153054011731583152),(1378,139650863194285),(1379,106115691372716),(1380,117657945956485),(1381,3278382423745193649367297104037357828826267654),(1382,74357239914028594649227462),(1383,9076811514592278274246),(1384,972895730301067411),(1385,77077322904563873509220500),(1386,12953559214),(1387,9003074083391569952837),(1388,73752887558569537844977832),(1389,9445746381770670342318),(1390,9076694401758298259591),(1391,1144046262788087982),(1392,38387490413869084560539692),(1393,1040432130579177604),(1394,1071983720276615343),(1395,7969822193993922060423),(1396,604180027954741832651149353093),(1397,9408924951217289207968),(1398,76775866424604137023193254),(1399,9445872500154570481824),(1400,77380144799408473029337248),(1401,9445746396066469306528),(1402,4990042272347147856988088550359193),(1403,972878685320454277),(1404,572025879736918076),(1405,9076838540034976899143),(1406,9076626847213796245527),(1407,1139511872942538905),(1408,132506654990502),(1409,9335137974922451017888),(1410,1108012517094113351),(1411,8523251547150365376687),(1412,131400163344478),(1413,1139548160853287093),(1414,9408708773487305965734),(1415,846777897163235461),(1416,1108012517093662791),(1417,9445872513900143747260),(1418,1035945576267300947),(1419,1108012517093875847),(1420,65289853418943272866545817),(1421,77380661366797577248817318),(1422,1022420481855627428),(1423,1148544913941799047),(1424,1022418282630906004),(1425,968391031027835033),(1426,1153054011731746992),(1427,8302021240249378193558),(1428,9408852906269715513494),(1429,127008761372838),(1430,16107995177),(1431,8523224525002509566087),(1432,5152341179578412069757485218709652),(1433,8449437547608159715461),(1434,9076874545743393079471),(1436,9076626847213997645974),(1437,8523251547150365401238),(1438,131953610522678),(1439,1040450275138142343),(1440,117659959222405),(1441,9408668240540769550486),(1442,8117414159882596286597),(1443,1148524020133961878),(1444,1148550411634352305),(1445,68010194880076613185478804),(1446,1085491219751551112),(1447,9335065929974743187604),(1448,1099010815599329485),(1449,139101174472878),(1450,9445881518900173586611),(1451,1108016365720871110),(1452,73752444949314401467441285),(1453,8892371098751481217159),(1454,9445881516150320717996),(1455,3468379737510098706453),(1456,633901773564567414845756317716),(1457,125355601207437),(1458,68725181653069),(1459,32989040254996),(1460,69217792390001096586739844),(1461,9408668240540568223894),(1462,117108257235078),(1463,633902378470275642222282490038),(1464,65288783485255803556921476),(1465,118211795656837),(1466,9334876759545986842757),(1467,131956697628724),(1468,139654084722814),(1469,131956697645110),(1470,138554573095036),(1471,16108011621),(1472,77380144799411771899838671),(1473,9408924968811891458255),(1474,117112149426308),(1475,631425893449098665299034153170),(1476,76775645023141753464930473),(1477,9408924972111030050985),(1478,454896551270432809),(1479,77380661164109754017374368),(1480,9445872482560169549984),(1481,9261305965378909757502),(1482,9002857885867424759941),(1483,564567155771016743521914978452),(1484,3136320334185749331972),(1485,508960090381459488),(1486,1080994217999442085),(1487,9076766467046702309459),(1488,382843355748802580),(1489,1099005318040723589),(1490,633901773084911518939671339176),(1491,1787959290313760772),(1492,7121271971551084273725),(1493,1837530776884428881),(1494,99515802632324),(1495,34155733477832071730741252),(1496,9261373529272213880982),(1497,3173083187703512612868),(1498,212944427136656475319624056836),(1499,9445872508949119860836),(1500,2287643990609495269397),(1501,490942942623146004),(1502,15089819488501457166344),(1503,47832917008403),(1504,34088551653395),(1505,9408979020804250853545),(1506,88520819679252),(1507,53332421550148),(1508,572010485097603104),(1509,633902378470248625024578281678),(1510,106115690905654),(1511,9002880406064719110308),(1512,1080994217999442092),(1513,391851654649405465),(1514,105559626096665),(1515,9445872510600199241915),(1516,508960089911697440),(1517,1026918033095172228),(1518,122604070322238),(1519,117110136283270),(1520,77380661434362020106969276),(1521,1148536666665402575),(1522,1139529467276443853),(1523,69822679752751),(1524,247725470047715335),(1525,1148557008100139191),(1526,9076667383459068944534),(1527,12953329680),(1528,14646962519995230396420),(1529,4686036006804833181781),(1530,563003285440167968),(1531,2361457992901419450412),(1532,4648867771589467684908),(1533,4648867771589669011500),(1534,1139531666433941652),(1535,563003834994483255),(1536,68725651243067),(1537,247606143699950350403966746630),(1538,69827176046639),(1539,1139516821214199911),(1540,69825296998447),(1541,9408979022453853921468),(1542,1139516820879220884),(1543,4132476041012858945552),(1544,604172774547398091968487817364),(1545,1148557009375518913),(1546,167679415926828),(1547,127008492937429),(1548,119861197504711),(1549,9002880406064719110292),(1550,9408979023553701462238),(1551,118209782145156),(1552,2398355982998862823446),(1553,68725651152941),(1554,68725651284027),(1555,382828510462550021),(1556,9445881516150924902576),(1557,9334921801040758481065),(1558,9482446177196128600118),(1559,77380587498732848476881044),(1560,69825297080375),(1561,69825297129531),(1562,9408879933363091505321),(1563,959372835650085017),(1564,9445881516150925017278),(1565,130857387729111),(1566,1148550411634622679),(1567,103908211408928),(1568,14610114074992051601452),(1569,572024229395554336),(1570,572025876515348512),(1571,108312969494662),(1572,76473450488747290592059524),(1573,127008023158934),(1574,2029367050631890780169),(1575,7932969250889076744342),(1576,132504104681649),(1577,105011884277854),(1578,572024229395554366),(1579,69826370846779),(1580,16980353108),(1581,9408979023553701355727),(1582,131956832239716),(1583,130306960736462),(1584,9408979022454189686972),(1585,77078356160951919358443701),(1586,33853944789827131569438764),(1587,33853944789827131770781740),(1588,15053047628335000698926),(1589,1867817),(1590,563003286044188704),(1591,68725584339004),(1592,9408947495606859612326),(1593,1819489987478298665),(1594,571992890025566240),(1595,1085494518957400239),(1596,252569087675459541368515534869),(1597,77378373745326616365891759),(1598,9408947493957323702462),(1599,972895731106373767),(1600,29319845718424221232062489),(1601,314465183056012789434441646124),(1602,50583642480708),(1603,9335151509363248971948),(1604,9408947495606255362220),(1605,117110941868213),(1606,14905473675745324285998),(1607,1148550411634450625),(1608,633901773896676373714697683121),(1609,1040450275608494216),(1610,9445872508951535780027),(1611,4686036000207159337042),(1612,9076883578782177681577),(1613,1824027674583752780),(1614,1783495277937418316),(1615,8523287566048020906046),(1616,563003284902903825),(1617,9445602263833815416977),(1618,8523395679381877997718),(1619,9297978721614351212598),(1620,4949472500775113761823840770670740),(1621,9408852905718818726041),(1622,68726725247067),(1623,562985690770808864),(1624,1040453574210543766),(1625,8412688191692588777604),(1626,74357461319984127709347974),(1627,118761216065669),(1628,8412688191693260423366),(1629,73752444949314404689027219),(1630,4949474974538944823828650503348306),(1631,633902378359595187678180262094),(1632,7969930297429825085575),(1633,999917878961954951),(1634,8523395679932774531204),(1635,77380661420849022000152751),(1636,9445881522748665798861),(1637,959367887847833774),(1638,1144046262788169902),(1639,33853944789819434383802372),(1640,2271899776764091374508365482336317),(1641,68726255427661),(1642,792726454291169289),(1643,463906499438460975),(1644,2089231806845254059076751080964100),(1645,454914145603756037),(1646,563017030878896181),(1647,123709890928846),(1648,119859250946199),(1649,33853944789819433645621292),(1650,1035950524204638342),(1651,84122438541444),(1652,7969822201690503454853),(1653,126459139260440),(1655,9335065929974743072916),(1656,9445872513900143747292),(1657,9445818459157528420528),(1658,74357129233564152391721113),(1659,16107995304),(1660,557139516457641665558668968084),(1661,131404995559591),(1662,1148557008704118973),(1663,65289927250955564112724121),(1664,1031445275242807444),(1665,7969822190145161560199),(1666,1040457420286337199),(1667,3689691126247949647876),(1668,88517196365916),(1669,76473782561666368001245357),(1670,9003002020299101733012),(1671,7859159753297432559764),(1672,103912372674652),(1673,9003096601389706944685),(1674,572025878663045180),(1675,10268876934),(1676,1099008066954502308),(1677,9076770979996407218326),(1678,609136019573626447386241253544),(1679,140204712829121),(1680,91819355553924),(1681,1153054011261837488),(1682,572019281391935567),(1683,1842020078028251140),(1684,77380661294714143680905388),(1685,1031448024491663570),(1686,9003024538847128756372),(1687,15436906537),(1688,1035925232349929606),(1689,9445872506202488479932),(1690,1153054011597529264),(1691,12147925126),(1692,563003285842878496),(1693,563000535318634528),(1694,9445818456959444320409),(1695,9445818456959444770976),(1696,52232909922324),(1697,391858252256043033),(1698,131404458352765),(1699,633883637721715640168799756436),(1700,9003002018649834406021),(1701,73751743860435318383739014),(1702,436884899660742676),(1703,3689691127350883926025),(1704,549493036112338997),(1705,9445818456959444811991),(1706,120960776315013),(1707,1108018014988288207),(1708,140203236540623),(1709,9445881521099398504670),(1710,8449437547608025669798),(1711,130857387704535),(1712,9445881516150522241214),(1713,8523368657784919343254),(1714,8449559153044570308740),(1715,1153060608667254977),(1716,7932928706945544798356),(1717,139653413142654),(1718,77380587606848379209351342),(1719,1031443076219551892),(1720,1139548160517644476),(1721,76473450434696951191093424),(1722,1148557008569901247),(1723,14647165178680061501444),(1724,127008962683044),(1725,129757741752484),(1726,9076770979996205965462),(1727,4685909894469454929945),(1728,572025878461554743),(1729,9445746397716005126337),(1730,9076798002144061571207),(1731,4612068860133533720601),(1732,1139543212245663908),(1733,9076770979996205637767),(1734,9445818464105330450577),(1735,4686035998007800373303),(1736,477901681466873214311259390046),(1737,139102651064525),(1738,91813382119446),(1739,1085486271345229960),(1740,972895730770444423),(1741,8302034753247350726816),(1742,138554573168781),(1743,9445872510601608790190),(1744,9445818463005819019433),(1745,81919455436868),(1746,314467601276627437511229497369),(1747,436871705521192977),(1748,1031445275444158612),(1749,9003002018649833898131),(1750,77380144857966262831538351),(1751,125908376821907),(1752,1099005318040944804),(1753,571992890830938160),(1754,74357129233564152391417988),(1755,9445872510601273245907),(1756,7969930297429825101957),(1757,130857387614374),(1758,571992890495377430),(1759,562985691106394148),(1760,127008022667411),(1761,42540468476325277654113990845044048041),(1762,1148557009375502517),(1763,1153061708514320560),(1764,6936696432327499325573),(1765,1099008066954502340),(1766,1099008066954502357),(1767,129757741613093),(1768,9445818463005751771311),(1769,65289927291495658212761735),(1770,990898033041555609),(1771,1040432680335081607),(1772,563003285440184388),(1773,9076798003793396162710),(1774,1085491219751534728),(1775,8523224525001905701000),(1776,7969822190145161576583),(1777,7969822202790015082631),(1778,8302007711854148894868),(1779,9335137994716412084412),(1780,7932955736241568268438),(1781,9335137974922383720601),(1782,1148557009375502556),(1783,9408708772936409096342),(1784,972891881876037785),(1785,9335065929974743187652),(1786,1148557009039925461),(1787,8523224525002509721750),(1788,7859141737249454194841),(1789,2821372337703397568968753383097382373852258457),(1790,1144037465621381325),(1791,9335178535360133562461),(1792,8449437548707872800916),(1793,98967322140813),(1794,563017029805154349),(1795,1031424932129874068),(1796,4612122903329531928601),(1797,8744783630414852522182),(1798,423386197419933718),(1799,99516071190662),(1800,1144046262788145329),(1801,828761848916770969),(1802,77380587593334832286630057),(1804,8523251547150365376678),(1805,47834460635158),(1806,633898146602645631622950027460),(1807,1148548762367180998),(1808,9334881263145949929620),(1809,1148550411634393254),(1810,38386715538020300621275180),(1811,109407246131222),(1812,1040457421293019305),(1813,79171347292193),(1814,83569393803297),(1815,1842018980395655174),(1816,563003285440069692),(1817,15101280465),(1818,423386197889835033),(1819,77380587633871626241040558),(1820,121510330745036),(1821,14832804046),(1822,563017029805056045),(1823,7859141730651176378516),(1824,6789122479188201341073),(1825,8302034750497363517593),(1826,1153060608667312321),(1827,16617114660564635238629881849370001412),(1828,563000534513369133),(1829,391858251249369095),(1830,1468229559052197894),(1831,9334876759545986883717),(1832,436900846270357521),(1833,7047484994707095077028),(1834,963855542610223238),(1835,631425892489710327135999434904),(1836,12064675088394053337134),(1838,1148550411634647255),(1839,9002961468658854166676),(1840,125356539822121),(1841,125908511531156),(1842,1148557009375518910),(1843,6789217067426303516838),(1844,1040429932092973222),(1845,572025879535558743),(1846,960679253549839124742575448108),(1847,5192923330552647033851778346483895),(1848,16107503719),(1849,1108012517094113415),(1850,1108012517094137991),(1851,9076653871010986516646),(1852,121509256011858),(1853,633901773527669423098173849748),(1854,130857387548838),(1855,9445872513900344942780),(1856,77078356160951919358492861),(1857,8301796029477522948244),(1858,9335092938926110187689),(1859,12839492372788973043793),(1860,4685909891720273322016),(1861,114905475432480),(1862,571985728915503451014106456151),(1863,348491185633614272747026863485177120096416),(1864,436884902009765913),(1865,10805780496),(1866,1139543211977056432),(1867,1040449725516685462),(1868,126459139194896),(1869,454893802491289620),(1870,1837521980522930254),(1871,454892702778163205),(1872,9408979023553500029150),(1873,140754468692149),(1874,9445746396616224669841),(1875,47833453633555),(1876,1139543212245655733),(1877,33539064520742),(1878,391843405828882440),(1879,1144046262788169905),(1880,77078245471472032650027186),(1881,626470506182258724409126887572),(1882,9445872508950931742893),(1883,139103322218702),(1884,9445818456959444811989),(1885,423386199231766547),(1886,9445746396616225063105),(1887,132506252386497),(1888,824251651548455047),(1889,139653278924926),(1890,4649011904371877331020),(1891,73752592523266994566897812),(1892,8117526774614909689990),(1893,1031424932129742981),(1894,309515236103133249538357248004),(1895,47832447107091),(1896,563017029335531597),(1897,3209981195393813356548),(1898,65289927187903518518485139),(1899,423386197419933721),(1900,68009936535594184767340680),(1901,1103503969262198971),(1902,139652338819167),(1903,1148544911861473446),(1904,77077544414117043620905126),(1905,9445818456959444689056),(1906,53332421533776),(1907,84023517582450822507331602),(1908,999917878961823879),(1909,9445800424966601416864),(1910,1139534415213011077),(1911,69826371084375),(1912,572017629976780822),(1913,3763487110841554223108),(1914,38386900045993434027507756),(1915,1008928926910300366),(1916,117107988676740),(1917,824255500174696583),(1918,30829305680793252013326340),(1919,126459139506230),(1920,191870819483724),(1921,7896165820435117408342),(1922,76473819184913245789298838),(1923,1085498366040055973),(1925,572017632325853246),(1926,1153060609002946765),(1927,139103053660364),(1928,16980353230),(1929,1153054011597119655),(1930,572013781216305199),(1931,999917878961954963),(1932,454892702778335252),(1933,92918531563654),(1934,828759099802173573),(1935,1067474069577007252),(1936,9076622342514455814294),(1937,67103352950413652806238343),(1938,7969862734087149789317),(1939,314474552341826793549437788213),(1940,454899300049502253),(1941,9002857885317668872356),(1942,1783478785128718412),(1943,13503521126143398363185),(1944,15089828512194930057237),(1945,1040432131384615062),(1946,9408965508355497320620),(1947,120960574496901),(1948,8117540287063663362181),(1949,391847256133115929),(1950,1071983720276615337),(1951,563003285440184340),(1952,572025878663061566),(1953,3763541157889266212870),(1954,7969822190145161552008),(1955,382835107062530056),(1956,37783101318059662709833774),(1957,4685972946511357853718),(1958,562982392705753108),(1959,65289853400915678338285701),(1960,9445881521099197178046),(1961,130857387212871),(1962,4827785482278566801817606686490711),(1963,391843405828792327),(1964,549493036447842323),(1965,828750302635278469),(1966,423386199232012307),(1967,959350843269759108),(1968,4685909891719199383577),(1969,572008833883758630),(1970,123707206213785),(1971,121501739794500),(1972,9076653869361651949734),(1973,1842007985816510510),(1974,9076901570639759335590),(1975,436884902143983641),(1976,30225285519868054475153412),(1977,68726725238869),(1979,8707894634869595381927),(1980,4612122914324849532953),(1981,69827377856572),(1982,139653413634174),(1983,2576175538225075449395465706487852),(1984,90713736257556),(1985,572010485164728400),(1986,116004651442196),(1987,17531453733450004876681220),(1988,810742502202318997),(1989,549493033964593171),(1990,68723436593188),(1991,34088820334630),(1992,572024229798355023),(1993,68725584339012),(1994,382838957232390169),(1996,69826370871355),(1997,8302034753247350358161),(1998,143617668984422448746939432964),(1999,423386199433338905),(2000,15053106176229332729888),(2001,68726724976693),(2002,9076653868811761819798),(2003,108307734503444),(2004,9445746397716004733073),(2005,30829748429675369062522886),(2006,1819524072808636460),(2007,563017029469773901),(2008,139104060448961),(2009,725148265993715797),(2010,1139543212245655728),(2011,14647106637931078631428),(2013,77078356138428423997939765),(2014,564555066070044689668406050948),(2015,14647097629632178044934),(2016,391835709247488007),(2017,9408979023552627589310),(2018,123616465476733266517180420),(2019,172884047721921403446451972331942309273644),(2020,122103906101030099490308114),(2021,247613700556247612757293187076),(2022,572025878461669447),(2023,572025877991931983),(2024,69822218338743176177311826),(2025,1884261),(2026,563017030409134125),(2027,123709890969806),(2028,15101305038),(2030,14462814842529937571886),(2031,9408979022452780138592),(2032,68726725025851),(2033,141304224292960),(2034,12953329760),(2035,15053115173532311601228),(2036,1153054009650970799),(2037,1148557009375174839),(2038,310765968152494085),(2039,3689740674640413638676),(2040,4612176961917619044372),(2041,55617340012335922936791142),(2042,98966247743509),(2043,11732629165626513375286),(2044,9445818463005819134127),(2045,1884388),(2046,454899300049461268),(2047,77380661420849021798768812),(2048,1085491219751551172),(2050,1148541615004565708),(2051,8412706195644597207193),(2052,125356540756022),(2053,139100503318681),(2054,4095636601008636354566),(2055,9408708772937214402710),(2056,7121298999747529801881),(2057,9076838540037124972679),(2058,9261094287949012394078),(2059,74356059178275094828253334),(2060,9408663735840623763606),(2062,292763115857453076),(2063,1837538475210555468),(2064,127001042673703),(2065,1085491218543575193),(2066,69825297096763),(2067,1148550411634647238),(2068,9408695262138332397718),(2069,1139514621787897910),(2070,1783494178157273166),(2071,76473819464168312483012780),(2072,1139543212245418148),(2073,1992356458997481521156),(2074,30226281806164425760096260),(2075,382836208453361669),(2076,106115288473652),(2077,68726725247027),(2078,4612172457768839995430),(2079,7121289988698641997972),(2080,8032641370782863038724689525047302),(2081,9408979020804116955332),(2082,139105066926284),(2083,77380661434351570652618924),(2084,1157564208629153856),(2085,9445881521099398504638),(2086,1148550411634647206),(2087,9445881521098123124919),(2088,2662693),(2089,1319609671501783044),(2091,1112523264218669252),(2092,9482765964655509372982),(2093,69820151992636555179597879),(2094,76473007717332334281031812),(2095,1148557007965921332),(2096,138546988810332),(2097,1031430429688086681),(2098,4649011904371877314631),(2099,1819489987813892140),(2100,68726724984883),(2101,1157565304919687264),(2102,1085491218207908009),(2103,114362497957957),(2104,1148541612991111337),(2105,391858251249393671),(2106,563009333223759925),(2107,1085491218409136281),(2108,69820151992636555179573303),(2109,9003096601389706879145),(2110,1085493417432424617),(2111,106115288604724),(2112,3726634162789846261780),(2113,132503634845865),(2115,9445602263833748250784),(2116,77380661434346623454322867),(2117,77077913330979720920457388),(2118,6715299436706505596949),(2119,6715425574331791884309),(2120,67623992074276),(2121,140212287834427833788121549711947713363972),(2123,1819489987679658030),(2124,125909249466501),(2125,8264952076524132671509),(2126,563000534983155748),(2127,37782953708079374922121269),(2128,1085491218543354009),(2129,1139541013222342862),(2130,828758550046343303),(2131,8855247886883912065045),(2132,8412399899736201928725),(2133,8412526029114077519893),(2134,222852783929048801469377454126),(2135,391859901523484697),(2136,1085468676608802961),(2137,1040457421158785193),(2138,83018967064646),(2139,6936804533563372486790),(2140,83568588398613),(2141,15100813376),(2142,14315123785353289572356),(2143,69218308948382454345678912),(2144,292756517445337105),(2145,1031427681043259561),(2146,1139534413736370345),(2147,633902378359595182179548192902),(2148,19647295310230786880356356),(2151,138544975421525),(2152,77380661380312225092722871),(2153,247613700556279139054196506630),(2154,1153060608197533870),(2155,3136266277794537988117),(2156,8523224525001905586323),(2157,27203708975707367282163756),(2158,1031430429688012936),(2159,508942495712141344),(2160,76775645023117014453264534),(2161,10847144917140509089798),(2162,10847144930335655264275),(2163,4685909891720541315093),(2164,8523251547150365376681),(2165,819702963084926996),(2166,9298240002965606924421),(2167,77380587633871624294744157),(2168,1148557009576796334),(2169,1842018978516606982),(2170,292766964148117536),(2171,572024230469156911),(2172,761192459464155270),(2173,626455393059973521956687487112),(2174,490925348289396781),(2175,14905541237437054328885),(2176,14905541237436853002284),(2177,7423676388582859890083266424193084),(2178,572024227247915055),(2180,633891798266001797567702925336),(2181,2361467000100808409132),(2182,9372031488361724780718),(2183,1013402835159793812),(2184,722987209224346665920328048644),(2185,722987208043732520057752944644),(2186,1148550411231551657),(2187,623994323798500117755466940549),(2188,5172482445883365844188034225176712),(2189,628947897897719350262158770324),(2190,33551713172779043142451252),(2191,1139536614974136489),(2192,9076883578784056729766),(2193,936862535100989575),(2194,626470505961064443005818544297),(2195,4685909891720541560857),(2196,9335137994716412084388),(2197,14905478154053432549425),(2198,139100570427539),(2199,131956429095008),(2200,1148544913941913775),(2201,74357461319966531831939134),(2203,12483657775),(2204,68916594074382001775902852),(2205,270245118056177705),(2206,74357830277394045531971753),(2207,9002839869819178000532),(2208,1139514621653680180),(2209,9445818456955887550617),(2210,132506520756388),(2211,9335137995816191828137),(2212,127004733988935),(2213,27204041026120535947534340),(2214,129757741392005),(2215,3136216737647807332357),(2216,135805055565988),(2217,252566065286988412263367589892),(2218,74356280539203979342659716),(2219,1035927981732978822),(2220,69520023849408354581545094),(2221,91812912316438),(2222,37782363340203724858834988),(2223,4648867771589668995111),(2224,311980235037594166445973274646),(2225,20937105661722705870220209271324483606),(2226,77682560577619534850367654),(2227,76473450488728050480898217),(2228,1130507972356915350),(2229,1153054011597365424),(2230,9445602261634255274137),(2231,9445602264933595545696),(2232,255033179546521786635035754500),(2233,628946084029577244935070228630),(2234,247613700556247612207537471494),(2235,238718270792957957),(2236,990879888884990013),(2237,1867889),(2238,1085491219885859022),(2239,132506252427473),(2240,4575080794195117850661),(2241,4575080795294830805029),(2242,936857587298918535),(2243,114362498449417),(2244,9445872513900345000110),(2245,77380587606836832391102641),(2246,74357719596934544566665238),(2247,1148557009576755393),(2248,9445881522749001294014),(2249,103907405889556),(2250,7674737355143680040982),(2251,454910297111830548),(2252,9408979020804653899959),(2253,725127372453650452),(2254,1022421581367271574),(2255,633902378470266645471005515964),(2256,240188176125290669791984533508),(2257,100061396803607),(2258,819706815067103257),(2261,1085498917339742412),(2262,9445872482560169549920),(2265,9445872508951535820988),(2266,247614305129941456860542590996),(2267,125359358738473),(2268,9076883578784057082060),(2269,126455112728600),(2270,1867944),(2272,1966248),(2273,1966308),(2274,8523251548799699968166),(2275,7121280983148990349448),(2279,139654083887145),(2283,131956697989216)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2723430,get4 s2723430 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2723430 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x42c8588a1f10a9 0x2f0c79981eb10de 0x46c0f8831905ea 0xb1436789408d1f) (w 0xc64300868e8f1f 0x46c17b878f1786 0x2f0c79985e303e2 0x178e08d81f10f1e)) (q (w 0x32645c990ef09cd 0x1b3c2638e1b07fa 0x42c36f852d0e9e 0xb1470c838b1e66) (w 0x7c408d831903d6 0x34c64c8e208c03 0x42c70d860107fa 0x46c18c8f330dbe))) (q (q (w 0x8ca300c5e303e2 0x1a3e3678a2b17ae 0x4ec0858f0513e9 0x78c14e822100ba) (w 0x1d3c75a83190d1e 0x33ac4ec84e70a96 0xc6429684c70c02 0x53a300c1f10236)) (q (w 0x178c39086011c9e 0x46c0f884e10a02 0xa7440a414f8a5a 0x12ec4ff85790d1e) (w 0x14b43a7811b03e2 0x53c19f8efe8bc7 0x2c2a300c5e319d6 0x424a3c7cf7d0de2)))) (q (q (q (w 0x245c70d8a090b22 0x35c06e878f0726 0x33ac77f81150c02 0x16bc08d82f50bc6) (w 0x37ea2f1c14f0a5a 0x53c2f183270a56 0x46c0f884e10a02 0x4494224414f8a5a)) (q (w 0x15942ba86bd1626 0x53c0e091291b12 0x7c408d852d0e9e 0x53e5bf8c5c8237) (w 0x1c62296c11b2385 0x3022f1c6bd0d5e 0x306263908120e6 0x386436282cb1869))) (q (q (w 0x3a0a300c1eb13ba 0x16bc8a989e30216 0x205613c8b888f1f 0x7ac36f831505ca) (w 0xb967148f3d091e 0xb2c16e8c35115d 0x69c31e82e5056e 0x42c7e88db10bd2)) (q (w 0x14044dd8e1b07c6 0x1b2c08d84c709c2 0xff42e9911f03d6 0xb9629681f11c52) (w 0x21a47f781892369 0x26ec26384e708a6 0x28bc0c48fec9283 0x250430b890b10d6))))) (q (q (q (q (w 0x175c08d82e50a9a 0x131c27384530a5a 0xb9643e82f51376 0xb924a0c0df10d1) (w 0x46c44142e59fea 0x276630b8880937f 0x185c45449bf937e 0x18045c449f59156)) (q (w 0x46c2e9911f1032 0x20660f883210a5a 0x23c2172c2e5137e 0x3a4ffc8ef0c2e) (w 0x2c7c364844909ba 0x230437886d71ab2 0x25ac16e82b705d2 0x70c0d385f505ea))) (q (q (w 0x17a431e81f11b62 0x1b2c2e989bb07c6 0x18f617288730a5a 0x112400784dd14f9) (w 0x356461a8a1f963e 0x28cc46086f10dae 0x1b2c17a82e91746 0x7c42e9911f0bea)) (q (w 0xd5460142e98a5a 0xfac6424a7d844e 0x1536377843d0a9a 0x1f943fc8d5114fa) (w 0x416c15c90731e62 0x1bfc06c80e105d2 0x175c0f881fb098e 0x17d417a82e50a5a)))) (q (q (q (w 0x356450f42e98c7a 0x1b5c61a8ba31466 0x131c34e88af0de2 0x447c17a82e50d96) (w 0x18f629681f10ba6 0xba631e82e910f9 0x17bc37785cf1aa1 0xf8c68381a7087a)) (q (w 0x425c272837305b2 0x131c4858cd71d3a 0x1db42eb82b914fa 0xdce06080d901c2) (w 0x15341c9858d1595 0x1ea41b987f91aa2 0x3cc453e87650fca 0x175c06080d901c2))) (q (q (w 0x27fc26382b920e6 0xb9417489f5121a 0x7c40fd82f50dfe 0x30629686cb0236) (w 0xadc4bf88150629 0x69c16f82dd06a6 0x139c1f1854b1b62 0x1b2c08d84c71376)) (q (w 0x42c0f586df1e7a 0x7c471483fd1c36 0x206406090b90a5a 0x1012172c9bf10e6) (w 0x1147d682e98fd6 0x164448b85051526 0x25fc4608fc7087e 0xb7c16e835306b6)))))) (q (q (q (q (q (w 0x152c2298db1034e 0x26b427383e3117a 0x46c26386ff1376 0xb942fa80c10b5e) (w 0xdce17a852d0d96 0xae43c7454da172 0x17d4060854d10ea 0x36406982e503e2)) (q (w 0xdce439837301c2 0x2efc1f587e320cd 0x45d4010835b08a6 0x26ec4b58b6709ce) (w 0x153626382b920e6 0x220a31ec78f10d1 0x38431e869d8c2e 0x153406980df01b2))) (q (q (w 0xdcc4fa890d0572 0x14b42eb811b03e2 0x30617a82e50182 0x14b40608fa72165) (w 0x394c18642e583e2 0x1c3c389868f03c6 0xb140e085ed22a2 0xbd686183830632)) (q (w 0xbd21b9c08710d5 0x14b40f884c71522 0x2a3c43542f58182 0x14b408d81f1067e) (w 0x3f1474e43838182 0x242c64080d701ba 0x131c47888ff10d6 0x23bc63c88688a9b)))) (q (q (q (w 0x39ca2a6c54d0c2e 0xb1c164800f14e6 0xe141798ba30d76 0x174c88f81c10d96) (w 0x7c429680c101a6 0xadc1c282f28c7b 0x35c08a80dd22a6 0xb9631e82e48ddf)) (q (w 0x185c19f8a8f10d1 0x30417a890d0706 0x46c17281f10a5a 0xe1454682fe85eb) (w 0x21ac08a8d430bf6 0x70436584c711fe 0xbd40698e07121a 0xb940f8852d0182))) (q (q (w 0x1bbc43443838236 0x70436583830c2e 0xbd40698e07121a 0xb940f8852d0182) (w 0x14b40f88a8f0236 0x310c50e40c18182 0xb7208dc91d0e4e 0x3eb41e141f1857a)) (q (w 0xbd6087813885cb 0x209a1c1c35b05c9 0x14b67fe82df0366 0x1fbc72685330a09) (w 0x44ac1c1463d8fd6 0x1bbe08985068707 0x1c3e3f7863d0a66 0xbc677478f8936))))) (q (q (q (q (w 0xfc450a852520ba 0x265c6f348198ba6 0x15ec22449978c62 0x270a4dfc569135b) (w 0x2ab24ffc0f109ae 0x359a50ec58517d6 0x33f44a44a1f8afe 0x2a3632d869894fb)) (q (w 0xbc5a24a8f96a6 0x15fc1f88a1520ba 0xa7c4e04a918ba6 0x2884443429f87ba) (w 0x15ec44186df2356 0x16e42c288790ad2 0x15ee060854b1afe 0x21e2172cc7305c9))) (q (q (w 0x81416f4aad8182 0x1b7c7374acb878a 0x2cde2c690149617 0x1bc459b8b0b120d) (w 0x1b3456583530e32 0x4e4085857b155a 0x15ee30f8873027e 0xe542bf89511181)) (q (w 0xd5463990970786 0x2b2c087876d06a6 0x3f0409f813900ce 0x15ec44f88b30d9a) (w 0x26f449b457b8182 0x21c249bc6cd0de2 0x15ee1dc83330af6 0x1bfc2dc858d12b5)))) (q (q (q (w 0x127c8d049518bea 0x4e42de8067021e 0x21dc4a88fc1027e 0x17d437f895a92a3) (w 0xacc5478e6e92b7 0x220c43c88450d9a 0x16ec24c86df0182 0x256e6d3895b0b1a)) (q (w 0x3bcc51884cd175d 0x26f62c685bb0936 0x221c67e86cd1291 0x43c4de894990f2) (w 0x3f0409f813900ce 0x21dc2fa80c112b6 0x15ee2bd89510a96 0x21c24a8c4cd1461))) (q (q (w 0x31622bdc8750af6 0x251c38c495b8182 0x1b342c6837f053e 0x256c43c8949108a) (w 0x61c0c180c117aa 0x1d0c8e0429f8af6 0xa041e18fad110e 0x40743b68acb212e)) (q (w 0x19c087887710e6 0xa7c7e0813f0272 0x26f446f457b90e2 0x2a4467b494791b6) (w 0x251e06085f5128e 0x251a4a4ce890b75 0x19c087837f17de 0x369c7e0813f0272))))))) (q (q (q (q (q (q (w 0x1c9a4a3c7470ea2 0x40943508a931fee 0x5c3eb82df05ba 0xe424d89bd0c7a) (w 0x4e42dc844f0b76 0x226444e82f5027e 0x1d1c4a38889143a 0x14042bd83b90ea2)) (q (w 0xbd643a829f0bea 0x3bca2bdc2b70629 0x1d448e0463d88f6 0xbd414f8bd51133) (w 0x2b1c0f7857a853f 0xd4c1be8b5305b6 0xa7c42b42f58dbe 0x251e1408c74853f))) (q (q (w 0xc3c1c582070785 0xd4c36f87190d82 0x1b342bf88771596 0x42c19980c110f2) (w 0x23d2103c871027e 0x221a4adc74f0e86 0x26f62bf86cd1fbe 0x2b2c3b6835505c9)) (q (w 0xe0a172d049203a 0x21dc56588830eda 0x30443c89bd05ca 0x6b440c88c885cb) (w 0xd4c56582df118e 0x304033887905ca 0x81c09f8113021e 0xf0489583c2840f)))) (q (q (q (w 0x81c43842e59f5a 0x4e443a8873053e 0x18e431f8cf6840f 0x1afc360831114e2) (w 0x1b7c69985e30e32 0x209a1c1c5710d9a 0xc3c1c583bf0502 0xb6c16f82b70356)) (q (w 0x407443e838306a6 0xccc43c88770dbe 0x21f43a791c08707 0x3047e0829f0706) (w 0x3a921c1c8730216 0x11e477949bd8a4a 0x1a9c15e89330a12 0x6b440c887e943b))) (q (q (w 0x2ab443e8a1d05ba 0x4ec0338fc1053e 0x21c443985f50706 0x29c62b889bc8707) (w 0x211c538861f20b1 0x22cc45b88b1030a 0x81c0c183831116 0x45a2103c0c1053e)) (q (w 0xf7438c89c103de 0x270614f887c8707 0x31aa1c1c2f50705 0x2d4c1198d330c7e) (w 0x42c1c183a9074a 0xe0e3a985710d9a 0x6b44de88191099 0x1a40338a1d05ba))))) (q (q (q (q (w 0x15c42fa83830276 0x21c44398fc10ea6 0x21c403488448707 0x60c0d18069827e) (w 0x81c55689c10706 0xe0e1dc902a8347 0x26f61ed918b07c1 0xe0c4de818321d5)) (q (w 0x22dc36685710ea6 0x81c0d188b3065e 0x68e42b829f0182 0x86c78e824f03a1) (w 0xa7e708821c840f 0x18221c1c26b0465 0x93c10d49c1999a 0x1b041e68ac70e2e))) (q (q (w 0x7ac18e8df70616 0x459c34d43cd9722 0xe548564a1d855e 0x133448e82db1886) (w 0x30cc22786a70d3e 0x39ba538c58d1fa2 0x2ab4547c6df0afe 0x4fc13f8cd49523)) (q (w 0x62443e4acb878a 0x2c2e16f81a71596 0x28647e84b4583d6 0x2dfe45088c711a2) (w 0xd4c5bf8b4510e5 0x2a460f58bc31522 0x6241dd872911e9 0x9e48b4810b0272)))) (q (q (q (w 0x182441f864715be 0x15fc38c85e30dc6 0x39fa5a2c1eb0dbe 0x2c2c5568b450de2) (w 0xd4c5854b4583d6 0x3eb2585c1eb168a 0x2c2c4394b45851a 0x221a548c8771522)) (q (w 0x29c60f5818914e2 0x21f2565cf811595 0x46a538c74314e2 0x113c7e8869f099a) (w 0x229445781890b1a 0x17d4338874314e2 0x26fc38e411b83d6 0x198c0d3821d0492))) (q (q (w 0xb2c49482dd186a 0x1bc40f582b70d8a 0x93c124821c94e3 0xc544ee8d711617) (w 0x1bc40f586df14e2 0x29c41a98aca94e3 0x4fc085805d10f2 0x21f40f581890272)) (q (w 0x70c5524a718182 0x21ca5c9c5d316ff 0x2a4408d875d14e2 0x24a454a411b8346) (w 0x1c9c1c586470c16 0x16347e8869f123a 0x46c43b4a718dbe 0x2a4636688788237)))))) (q (q (q (q (q (w 0xed208dc0c10236 0x1bd48b4860904f2 0x7ac36f87190bc6 0x123c14f4a958af2) (w 0x24a416e883f034e 0xa7e0f582b70d8a 0x19e433b855d08b5 0x3bd42c880190026)) (q (w 0x2a4c405876d0e52 0xb7417282850d42 0x8740d38883110e 0xc541c583c304fe) (w 0xd5454a874f053e 0x174565835306b6 0x4fc085810f0226 0x16bc06086ff0272))) (q (q (w 0x1722009c6df03d6 0x142c2c285c70842 0x178c085883f07fa 0x3aba087c579152a) (w 0x8742e4860b0d0e 0x142402e858507fa 0x116e353813b1266 0x9e42968f3d10fd)) (q (w 0x221c1da83bf180a 0x44c18a838b0686 0x1a840d3845b0216 0xd4c16d82df056e) (w 0x1b7c0f58579021e 0x2cc35e89c0821f 0x874127824d0e3a 0x2ce15281eb0dbe)))) (q (q (q (w 0xb3414f8b171e35 0x3cf214fc6df0d8a 0x220c8bd82a5902a 0x4bc02780aa88b7) (w 0x1904064817108c2 0x321c37a8351084e 0x7ac18a80b30466 0xa6c7de40ab8dbe)) (q (w 0x2b24055822d0167 0x2ae36f81eb062a 0x341425e80ad1041 0x3cf45c4805704f6) (w 0x2cc51c40ad9c52 0x17405680ab070e 0xc540858ac90276 0xa7c43c884508b6))) (q (q (w 0x60c0c2810f0e9e 0x7ac2bc85010026 0x1602009c0c10dbe 0x1bc43a2871504a2) (w 0x21cc2bc801312fe 0x2a4408d81a310ee 0x2d141e240138182 0x133429c40ab8782)) (q (w 0x1acc1e640ad8b22 0x4e40858df705ea 0x2ce5c88183063a 0x4ea087c75310e6) (w 0x88402e829f15fa 0x2cc3a8874722ca 0x2ce18e81eb0dbe 0x22ba08dccfd1cad))))) (q (q (q (q (w 0x7ac05988a514e2 0x1404009811b021e 0x89484b40138346 0x21d2055c2e50156) (w 0xb6a009c8570026 0x1b1470c40b38576 0xff4323838b0c22 0x141c285896d123a)) (q (w 0x3d4c5e9410f8dbe 0x365408a8ef10c8e 0x133c77e411b822a 0x8f419b8faa82e3) (w 0x3ab45b3825d1eae 0xae44b58f3b05fe 0x40844b641a3822a 0xb9652b8e0d053f))) (q (q (w 0xae44b58c4d0345 0x17d47568873022a 0xe640b840138026 0x45471a8e0d0a0e) (w 0xd6c87a82de82e3 0x163408a82e485eb 0x4e009885685cb 0xf362c6891d20f1)) (q (w 0xbfc213c0470a15 0x15fc8c4445b8232 0x79c6cf452d8d9a 0x1af437191328a73) (w 0x420c74a455d8d6a 0x1bcc30486590892 0x160635a86bd0dea 0x3ae433cc52509fd)))) (q (q (q (w 0x15c42c280d30bae 0x182424784488d0f 0x13f453983f70c1a 0x1ad435f86f50de6) (w 0x21fa40ac5d30d9a 0x14946d448939126 0x25fe2b88679114b 0x4c06986871126)) (q (w 0x2c247aa468790fa 0x314c35e86c10dc6 0x34c33c48938dc6 0xff4323896e8cf3) (w 0x19e443a8e291e7a 0x15c440a46798026 0x270c26a85ac902b 0x15c42928eb91602))) (q (q (w 0x19e429c85010e42 0x1b3400980d30ae2 0x33da33cc68710fa 0x265c8de46879032) (w 0x1a1e34385710d9a 0x367a1fbc3f70891 0x1a1c43e496f83de 0x19e606088790cf2)) (q (w 0x1a1e227878f0155 0x29c23c7cd7f0b76 0x6243c7499783d6 0x17d44cb88b1117a) (w 0xa74103478f8b1a 0x38546cf85390c62 0x265c366832d0afe 0x220a103c6790f1e)))))))) (q (q (q (q (q (q (q (w 0x6246bf85bb0d0e 0x1a1e43b858d0bea 0xd4c43b81890781 0x224c74687190716) (w 0x40223c7c58d12de 0x196c24c86910c62 0x22c46cf81890b76 0x1b342c6857f0f1e)) (q (w 0x19e410383330d0e 0x20fa103c0c110f2 0x20844e184110d86 0x1d7443a80d30a4a) (w 0x19e600982070e42 0x7cc7798abd13d1 0x1a1e26285f5006e 0x1a1a3c7c0d31041))) (q (q (w 0x13543c7844908e2 0x149427b8b4f07da 0x15e406a80db01a6 0xccc00987210eba) (w 0x2ab433c8207167a 0x19e43a7887c8cf3 0xf47794679840e 0x142c4b6847b0d0f)) (q (w 0x163406a80db026e 0x39344a88e868f1f 0x44c69387ed101a 0x21d24a8c78f027a) (w 0x18c48de496f932e 0x4f40858b370e3a 0x28e42fa878f0312 0x29c40f7857f10ee)))) (q (q (q (w 0x1c842d7875d0d9a 0x16ec4a88d7e8f1f 0x1bfc3c788b10312 0x163406d85f50182) (w 0x25bc199887912de 0x4c06082070cf2 0x39ec31f8814840f 0x15fc7d8819d0e32)) (q (w 0xee48d688b72056 0x206427f46798d9a 0x26f227fd12f0a4a 0x40ac197857f033a) (w 0x19e427f478f916e 0x13fe103801301a6 0x15fc38c85390b01 0xee48d688b72056))) (q (q (w 0xdfc54745398d9a 0x1e3c10384ff0d9a 0x81c1dc84ff0a72 0x107430344ff8d9a) (w 0x13f44e187270c8e 0x1c6435a86bf0dc6 0x16341bf857f0bc6 0x4c06986cd09fe)) (q (w 0x13fe0608879040e 0x3c7a29cc2071fc6 0x3a346b88ac707a2 0x16340f5831d1126) (w 0x34c8e0857f06fe 0x14e443c88750ea2 0x81c27f80130182 0x36f443b420790e6))))) (q (q (q (q (w 0xe4c1e643d1822a 0x14e61c9811a89ff 0x81c1e885819142 0x16143ca887c87a3) (w 0x3bf40238a570a16 0xae408a82ff03f6 0x391a33ccf3b0732 0x45ba3c7c1ad0352)) (q (w 0x1e5643e85af0ea6 0x295c4b6845b0c79 0xcbc1bf87950b1a 0x34c79d838b0cf2) (w 0x36c15c82f7022a 0xf442fa832f81aa 0x5c2103c013040e 0x5c608a8e0d084e))) (q (q (w 0x1422103c20710e5 0xf4626286c3160a 0xf141e0838f18e5 0x1e3e15c878e884f) (w 0x15fc49b90470a59 0x59422447958de2 0x20664528b78902b 0x15fc40c874512fd)) (q (w 0x4c069820710fa 0x401240cc0c110f2 0x37d46ad8c5b0c6e 0x221a449c6f10dae) (w 0x256c4498937840e 0x224e43e82071032 0x22cc4a8cfeb1399 0x16142ce8e350892)))) (q (q (q (w 0x39946ad8c5b0716 0x237c46a86f10dae 0x30440c895b1126 0x3d5c77e4819840e) (w 0x224e09e82ff0722 0x141c284858b0d0d 0x35c458586408d0f 0x10741f68edf1472)) (q (w 0x1b3427e89c31a02 0xf444adc57f0de2 0x1b5c0c4813d00ba 0x256a1e8cd1f10ee) (w 0x1b3427e89c30856 0x1cbc304495b8afe 0x256c36386c32052 0x1e540f586d70216))) (q (q (w 0x34c8e081eb07a2 0x25be49b80131032 0x256c0e982ff10e9 0x4f434386a7098a) (w 0x456a343c1890bea 0x1a1c45883d10572 0x25bc8e091a31a3e 0x206406a80db01a6)) (q (w 0x30443c89370026 0x221c3a187948027 0x21d21e8c013040e 0x221c732838b1e76) (w 0x21e4009820707a2 0x11142d440138182 0x4c43942078886 0xf4626685068027)))))) (q (q (q (q (q (w 0x1df407245a98b22 0x4c42b46878ec2 0x20662678f5c8f2b 0x1a1c81984cf0a0d) (w 0x74c8a48a30926f 0x1634508891d0e5a 0x75451b495b8726 0x2bec282496f8732)) (q (w 0x26f607c879492ff 0x2706190812121b1 0x54c00786df162d 0x2d3c26b86c3032e) (w 0x2a3c01489e4951f 0x3cdc00749e599de 0x135c2b889e5024a 0x1e540608955169e))) (q (q (w 0x1cb24f2c87d137a 0x54a4bfc91d12fe 0x149c03d8a8f93c6 0x3c0388a8e9523) (w 0x149c5a784d71522 0x279419589bd0f2a 0x3e46f24a918772 0x2a463ca85271522)) (q (w 0x33bc0a98029001d 0x2c5c2938b4f09ae 0x2d3c36186b902a6 0x2a444de89590a4e) (w 0x140409849598f2a 0x149c07c8b4f09ae 0x122c22441318f2a 0x278c2e2445d88ba)))) (q (q (q (w 0x11742838585137b 0x4c402b80550c22 0x1ae426286c309aa 0x279407c8b4f19de) (w 0x42c3ca85270ae2 0x4645f4413192b2 0x4c6098887c92b3 0x2b5a4f2c7b918d1)) (q (w 0x1b2c68c4a918c46 0xf841388b52952b 0x3b427c4aad87be 0x15a426a84f4957b) (w 0x6c0da4acb8d9a 0x2bee67e919e95af 0x281a57ecd1f10ed 0xc32582c329010e))) (q (q (w 0x1122584c6b90d8e 0xde44394b0b9b8e 0xabc19183d8966f 0x8b411783b6967b) (w 0xdf41d38e80968b 0x2a7432f852c9713 0x8bc1d9452d8de2 0x1a9c5184b91845a)) (q (w 0x2ebe35e8b129747 0x2d822b4c5690891 0x2d8636684fd01a6 0x248a5ebc59d1ab5) (w 0x1b1c67c492381fe 0x35b25f4c571169e 0x12ac21b4beb96a6 0xabc6e88b5297df))))) (q (q (q (q (w 0x2f962948be4989b 0x316643881ad10fd 0x37ca62dc1e316a5 0x1b341fb90a31b6e) (w 0x3ad434743f78ae2 0x31760d091428d1f 0x39fa634c3970f6d 0x31e637886cd06a6)) (q (w 0x221a643c03310e5 0x39642024cd595fa 0x28c42ff826108f6 0x24743968a9305f6) (w 0x163450083930232 0x1afc1f88b609403 0x15fc019887319e2 0x378c0074033a37a))) (q (q (w 0x33b61c2914096c3 0x3862677c8190d0d 0xcc8e041f383e6 0x33c62948d6e8067) (w 0x419a67ccf4b1dad 0xa361e283c1051a 0x33f615b810b136d 0x1582682c75110ed)) (q (w 0x3fc43945619e02 0x19e0338aa89a67 0x32326b3c743110d 0x16344a4470f8e1e) (w 0x35b663b8a2a991b 0x195639382650ca9 0x3d0a6cac69f123a 0x1162828507008a)))) (q (q (q (w 0x232a6d4c0f909ed 0x1b343a886311b9a 0x14a42bf8da89b63 0x22640194da987e2) (w 0x18646d888cc9133 0xcc44c888d0c3e 0x140c8ca4899a37a 0x36a48de450387fa)) (q (w 0x4141c381cc9b63 0x1af425c8d710206 0x15fc1f890310bd2 0xe1e8de86cd0c62) (w 0xb8636482e11a01 0xb846b8c4d50891 0x28cc2f48d590e1a 0x174c36b8d790f2a))) (q (q (w 0x1d744a783f10de2 0x1b346d883871ce2 0xee48de85af0066 0x196c5f540339132) (w 0x16e424c854b0d32 0x2342170c7510b76 0x25f443b438795fa 0x30437f85610dd6)) (q (w 0x21d436d852c8e1b 0x15fc6cf4899910e 0x1b3443a88990762 0x3fc3fa48998e86) (w 0x36c62f3887292fb 0xb6a6dbca0502ad 0x1d446d04dcda1b6 0x30de61b88729b43))))))) (q (q (q (q (q (q (w 0x37c26e8d0bf1161 0x18c46d0895f07e2 0x379629484389bc7 0xdce099837307e2) (w 0x379e1f885291be1 0x3d1407e8b6110e9 0x60c29480871c7e 0x37c608b8fb696c3)) (q (w 0xbfc1c8838d1f55 0xc9c2f34df3926a 0x152c1a98a5a8bcf 0x1bc46f687431626) (w 0x1b0c5194a5b8c62 0x1fbc84b828c9beb 0x27fc04c8d9e9bef 0x12fc03c80b10afe))) (q (q (w 0x38ac29480870562 0x1dc203cc1830d9a 0x68a04cc0db01aa 0x11ec2ff8ef301b6) (w 0x25b444340b1808e 0x206401981fb0162 0x1eb2058c1150a16 0x1eb620287718fd6)) (q (w 0x14b26fdc3f10865 0x1d478d452d8716 0xf426780e69c2b 0x4e4283850b002a) (w 0x1d4459e4e17827a 0x281a615c3791856 0x18c45a980871e26 0xcc194887f176e)))) (q (q (q (w 0x15a271ac7510c26 0x368462691090966 0x33ac1e7863107e2 0x17d437f87511c6a) (w 0xf3e01986130c2e 0x21ac0a78e8b06e5 0x11221b9c6170bea 0xfc425584b31596)) (q (w 0x217c4af88c91bc6 0xcc0608373079e 0x163466a43738c26 0x1e54434437386e6) (w 0x3b741708880879f 0xcc3668501055e 0xb861b98d1f1106 0x36bc1f88a3d0869))) (q (q (w 0x28f65c98529010e 0x220430d803310fe 0xb861b983cf05c2 0x23221b9c721070d) (w 0x1c321c3c61b147a 0x163422785b91292 0xb84458837311a2 0x4540588e0c85c3)) (q (w 0x1a643238eee8163 0x16e422784990ac2 0xdce2c689490b76 0x1bfc1578751110e) (w 0x2c2386c0330182 0x27d448680b18b1a 0x4c30b870d120e 0x1c3668f82e10266))))) (q (q (q (q (w 0x34c06d80d50cf1 0x22ec45481a31206 0xcc0fd8d1f0e1a 0x21dc17081330026) (w 0x19e6309887e85c3 0x220c386c2e114b6 0x3a2c34c4a5b8c2e 0xe2c2c283c304fe)) (q (w 0x220432b8e651ab6 0x313637882e10e86 0x162c2c3844b1bed 0x2b2c24385bb0892) (w 0xfc486f8499086a 0x23fc29480871bce 0xcc45d88a9029e 0x135c55e444b85c2))) (q (q (w 0x3cdc21b8411001e 0x335651e91c2957b 0x28f45bb4de38066 0x31346f1844a9bef) (w 0x3bfa52dca5b079e 0x185c2fa8f7d1402 0x378e1708da9189b 0x38d642e8a0110dd)) (q (w 0x296c17086171bc6 0x22ec50089029bc7 0xae44ad88869c7f 0x12642a58abc92b7) (w 0x14a404385bb0b72 0x38fc4ad88c10b1a 0xf3c52d80330d9a 0x2af633882e11bc6)))) (q (q (q (w 0x227c45784ff1151 0x378c52d82e1157a 0x256c51e8b7a957b 0x112c52d82e10066) (w 0x37dc6f183cf157a 0x378c1e78abd0896 0x12e42f443cf8066 0x35342bf83f101a6)) (q (w 0x28c2225c6cd022a 0x15842668eef0bee 0x16346468d7f089e 0x3134318844b1182) (w 0xf3c17080c10dfe 0x354449444b8e1a 0xae40d1893501b6 0x1c3645d88a9022a))) (q (q (w 0x34c68084c51a85 0xbfc6a6857f0bf6 0x22f447c81150572 0x185c309844b1156) (w 0xf3c09980130e1a 0xb8601981fb05c2 0x7041e7c3f12061 0x184c019887f0897)) (q (w 0x224e3a88bb68e1b 0xcc22588c906f2 0x1c34170444b8c26 0xc9c07f8eb28e1b) (w 0x22044adc8571157 0x296e38682e10066 0x133c87287ad1a85 0x547ab858b01ce)))))) (q (q (q (q (q (w 0x45409c813d1c2e 0xcc0fd80c10f5b 0xb8452d887505a2 0x2c7450a470d8e1a) (w 0x296e0e083790646 0x17d430b814f119a 0xe1e1c388cc957b 0x2af44658a5b029d)) (q (w 0x2af60e08d7894b7 0x17d43d64bb794b6 0x3042f389d1029e 0x1eb6168803303f6) (w 0x3136434861710d5 0x378e70685fb0a15 0x35e434ec69d1101 0x1eb601987ad0382))) (q (q (w 0x1eb44868abd16f5 0xb8601982e10e1a 0x1d441948aad1609 0x184c464470d855e) (w 0x33aa556c8cb0f5b 0x347c3868f7d0162 0x2c601988a7155a 0x18c443b8751143d)) (q (w 0x2202058c1830162 0x2c617080b10896 0x30b477f8631143d 0x19c437f80b11162) (w 0x1e5438688768163 0x2c417081830066 0x112e058803312b6 0x2bf444382e510e9)))) (q (q (q (w 0x1242058c0b10896 0x12fc559843700a6 0x33ac74c8529010e 0x38d42bf8dec8897) (w 0x62c22586711b52 0xcc17081830312 0x1e2225c0b10a02 0x19c40198a011ace)) (q (w 0xb8405888750f2a 0x179c71640798896 0xb8401980b100f2 0x11246fa8be480f3) (w 0x379c5658435090e 0xfc43668529010e 0x378c57e8a9e8163 0xcbc481444b8c2e))) (q (q (w 0x112c46581a31a3e 0x27d40588c4d022a 0x7ec0a7890d14b6 0x470a197c0790066) (w 0x28f43ca444b80f2 0xcc197844b176e 0x2c4626432f80f2 0x62466a80b1829e)) (q (w 0xcc03c82e1065e 0x1e5455e89d08897 0xcbc0c480b10896 0x1e601982e100f2) (w 0x2c0c7be818306e5 0xc7415787511a3e 0xcc06086ff155a 0x316c8d940b180f2))))) (q (q (q (q (w 0xc743a88ac7061a 0x133453c8eee85c3 0x16e42278560865f 0x21da1b9c58d1292) (w 0x17a435b86c505c2 0x2c431883f120fa 0x2c603c80330d9a 0x311c79b8acb1359)) (q (w 0x2c046ef860f001e 0x270429480871156 0x2a32170c1eb0642 0x2342225c68f053a) (w 0xb843ca8c2b132e 0xcc03c80b11786 0x451c571879485c3 0x2c417084919726))) (q (q (w 0xf02058c0790066 0x31e43a186db0a5a 0xa9c0e842e18e86 0x3b40078efb1d82) (w 0x16e42a58f371b6e 0x2c41708f7d0b1a 0xc845b080870a52 0x25f4019807905ee)) (q (w 0x1e40198321010e 0x1e417b889885c3 0xe54387452d8e42 0xdcc4f38eef065e) (w 0x32346bf85bb089e 0x1bfc2968f7d0b1a 0x33ac0c486710182 0xc52170c0b105c2)))) (q (q (q (w 0x1b1435b919d041a 0x1c740699192865f 0xdce35e86cd0972 0x17a40d388730afe) (w 0x18c436683f12062 0x78c10d452d85c2 0x430c1b88a2b2106 0xb8429683190382)) (q (w 0x3cda170c0790066 0x2704307800f0afe 0x1e417087950642 0x1a14648452d8066) (w 0x8843fa90fb205e 0x15c0248ac50c16 0x3ccc5e186df001e 0x7ac18c82c51c32))) (q (q (w 0x326420f84fa8ac3 0x3cc3fa8e21227a 0x1b7c366856109ae 0xee429681730632) (w 0xcc03c82e10162 0x1e401982e10922 0x233430b88ca8163 0xb860d3837282e7)) (q (w 0x471220fc0b10d39 0x21c248d1c7074a 0x7ec4b089d1070e 0x23221c3c1eb05ee) (w 0x3a1427dc8cd0c36 0xcc1c381330026 0x4e058841f00f2 0x6ec300899716f1))))))))) (q (q (q (q (q (q (q (q (w 0x21c3078ddf001e 0xcc19089c10bce 0xe1e058841f00f2 0x3cac10d826b1455) (w 0x19ec441452d8632 0x18045bc89710786 0x38641c5852d0372 0x274418c82c50312)) (q (w 0x1b3400983870f2a 0x1e420f81eb0162 0x7043ca40138066 0x4c03ccd79147a) (w 0x16b2009c033083e 0x254c15086f31fd2 0x4c43e40339362 0x18c41f88e1c8163))) (q (q (w 0x1d3c29284bb112a 0x10e21c3c5010162 0xe1c738441f9c66 0x12cc22443879102) (w 0x100c285452d8956 0x133c75d45618226 0x18060cd8f9a8bcf 0x107a33dc1c110e5)) (q (w 0x34ac56584d71c2a 0x2c42b8852507e2 0xe1e44083870cf2 0x2a6a20fc27f1b65) (w 0x4c0984685874a 0x1ae473a4013870e 0x35b461741318d86 0x2fa45a586c30662)))) (q (q (q (w 0x15c475a8525169e 0x12ec22543318e9e 0xd4c560444b8e9e 0xc6436f8f688e1b) (w 0x4c4410470f83d6 0x8723fac525169e 0x2e1c70889f305ce 0x4c421b860b0952)) (q (w 0x112c20881ed00ea 0x1fd40798107001e 0x2082083c5250ae2 0x3cdc67b881d1ebe) (w 0x3e43fa444b8ae2 0x2c41c387950896 0x182c2088bde8feb 0x196c198869904d2))) (q (q (w 0x3ae425d868f0066 0x15c467b844b0e9e 0x2c428087f5020e 0x2dc3434033870e) (w 0x24a4137821c820f 0x3c5398233162e 0xcc635d82c9058e 0x3c7198411085d)) (q (w 0x14945a58acb01e6 0x4c0e580b10ae2 0xfc42f480790c7e 0xe1c01985d31af2) (w 0x305414b40138d9a 0xa6c55d82188067 0x64c04581bf1c26 0x3a5a03cc3270102))))) (q (q (q (q (w 0x147c28640818252 0x293c11940b18b42 0x1bdc37c8c770c0e 0x195c5a48f510d7a) (w 0x86a0c9c3ab0e96 0x1cd4305429b8632 0x15543844387994a 0x1a1e32c8b568897)) (q (w 0x143235dc7551b05 0x32dc00747358d62 0x208650c84e68feb 0x110c259866f1e0d) (w 0x18d40e64899845a 0x22ae0ea8f9c914f 0x18ba4a4c62319b9 0x22ac5f8495b88aa))) (q (q (w 0x25c615c80d501b6 0x1824303805903e9 0x265e3a28bca92fb 0x94c127816b0069) (w 0x190420d8423001e 0x1aac365850d1b0a 0x3240b687190e36 0x12ec6958a6a806b)) (q (w 0x1b3426a85650de6 0x94e060887a82d7 0x1c6401a86ab0a21 0x94c26c89eb02da) (w 0x12ec2e386f3088a 0x21e201ac5650b86 0xd42b285c302d6 0x5ae0098878806b)))) (q (q (q (w 0x5b635382bd21a5 0x21dc320c1851089 0x26c602c8314935b 0xdf631c837d0e35) (w 0x166c3a9851f0069 0x28063558f6c93d7 0x413a0b5c0c102d5 0x27ac43d4a198b3a)) (q (w 0x101c28649eb82d6 0x3064568800e943f 0x14647768d9318fe 0x238a51ec9eb09a6) (w 0x28f4527c8910c3a 0x223c30e88d6947b 0x36d2447c16b147a 0x3bb41fb859f1e2e))) (q (q (w 0x21ec37084d30a32 0x223c43c875313d6 0x11221fbd0c502d6 0xfda230c48708c2) (w 0x147c50f43f784a6 0x3c5c3fa488f8b3e 0x147c25484071986 0x167c3c44a1f8b3e)) (q (w 0x2bbc22487898a3e 0x147c4f58753033a 0x18421fbc3f713d7 0x28f636e850d0d86) (w 0x112252dc6d91d41 0x1aac4a24a6b964e 0x29ce2cd8034928b 0x2c239ac6ab0e69)))))) (q (q (q (q (q (w 0x1ad45d840b18db2 0x25144d987149537 0x2f1428a49459536 0x15042d549b38f12) (w 0x387a2a0c50f0a26 0x14122d5c6630826 0x4e254dc9692292 0x3bd254fc13d002a)) (q (w 0x1eca559c35f06ae 0x3f0a55dcd3b184a 0x413255ec6d90b42 0x44ea560d02700b2) (w 0x33bc49b4acb86c2 0x2b8e311870a926f 0x2e6257ec54f0881 0x13ac27380390032))) (q (q (w 0x34b2593c139027e 0x28925a5c6d5020a 0x2a7c09e82bf0076 0x2f0461082fd0602) (w 0x22d406088b2969f 0x2d86061812e96af 0x69c35089490bd9 0x25261ae82df05b6)) (q (w 0x7ac10f8ec121f1 0x23525c3c9c10642 0x1fd25ccc0c10026 0x1b746e085231b16) (w 0x24b40584bb1881a 0x18c454a4bb78b42 0x2f0e29085ca952b 0x16525e2c4591009)))) (q (q (q (w 0x168452d494d929a 0x2f2e1c98ef094b7 0x2f9637887431625 0x366a5f4c35d1a29) (w 0x3845da4bf18aee 0x3efa5dac2b901b2 0x132c2734c1581b2 0x1d342d08bc2985b)) (q (w 0x30be1cb8c569787 0x29fa62dc54f1959 0x15cc27b4c798aaa 0x2d2e2b98b4a9923) (w 0x1bba656c80b0ab5 0x156c3b684cd0b22 0x202c06d80df01aa 0x335606f81a28ddf))) (q (q (w 0x188c6ce91790e0d 0x34561a990c299df 0x347e06b80dd0ed9 0xf82553c6e5154d) (w 0x4242696c3db1392 0x359e1a783610362 0x32426b6c2c51d61 0x166c6c24c918a4e)) (q (w 0x1be46e18e1e9b07 0x356c32b86bd0dee 0x1a7c2844d858e92 0x343636a8d0c9b17) (w 0xf0a01ac7450069 0x1545864d93a0ce 0x2d1e1628317168e 0x343a4f7c12513dd))))) (q (q (q (q (w 0x3543b24d0f81fe 0x2efc79d80e69b37 0x36d62aa89089b53 0x39a44c34dc38182) (w 0x155c2de498785de 0x1a1e20986869bcf 0x405a6fac2b91b7d 0x16642db4a3f947e)) (q (w 0x1b742098acc8b33 0x37de28a8448959b 0xf1265dc6d51975 0x20f2708c2430476) (w 0xb2c8744e158ba6 0x385e18e81eb238e 0x387606180c902f1 0x32ea29fc53f02d1))) (q (q (w 0xd644554cbb89ae 0x44c02f82969c3f 0x1edc3d7876d0f7a 0x1ef61e283c104b2) (w 0x16f42dc8475094d 0x38d629285c49c43 0x5ee0bd83450301 0x376a1a2d16105f9)) (q (w 0x177c47e4e3f8b36 0x26ec1f182df1292 0x4002723c35d01be 0x15ac27c4e4d881a) (w 0x324607c8c909c9f 0x13e271ac5731c69 0x394e36a84d701e6 0x31601780c5001d)))) (q (q (q (w 0x56c27c80291709 0x65c2b98c911a06 0x2e163a48c288053 0x32462aa8b650b79) (w 0x144a72bc63b22d5 0x12242614e598246 0x152c45184f88987 0x15dc04848a389c2)) (q (w 0x9ec0504091888a 0x9ee325915c8143 0x396e39685b30785 0x19ba734c19b0b99) (w 0xf72337c6910542 0x2e3c8b64e6f95aa 0xe645fb4b8f832a 0x19bc34d4e73872e))) (q (q (w 0xdec32d8a608cdf 0x191c4b44a6195aa 0x182402c820e9cf7 0x2c44282420f8c0e) (w 0x12cc6794b1192d2 0xa845a9878a99e7 0x1a1e36e86868f17 0x28273fc6331b95)) (q (w 0x1b8467a40a1892a 0x1b6c6444cf58a46 0x132c45582fe9d03 0x1d2c6ad44cb8d4e) (w 0x24b649689269d0b 0x24b2739c3931ce5 0x1ca2243c48b090e 0x18d46e5492d8726))))))) (q (q (q (q (q (q (w 0x1d445a991b29d13 0x1c7433f87189d17 0x30645f784489d1b 0x1e2e3a8878a97df) (w 0x464274bc01f145d 0x139a6bac6d91aea 0x35d274bc4e51d2e 0x9d43064d758e8e)) (q (w 0x19b436e840d0ba6 0x311c21a42758cd2 0x265e2d089968cd3 0x37f2673c07d19cd) (w 0x1b6460e4dfd8886 0x363625f8d8c983b 0x307632e85a71839 0x25a232ac6550e55))) (q (q (w 0x24f419b8705223a 0x322274cc6e5122a 0x105c6b14ea18db2 0xb3409583109ac7) (w 0x102c6fd4ea58dc2 0x3c427e4eaf80ea 0x13f636883f109ae 0x144207ec0fd16b1)) (q (w 0x40c77c4b598dba 0x16e40c48e989d63 0x26741af839a9d67 0x1cac4b48265204a) (w 0x3ad63f787d70dca 0x32fa75dcad507ad 0x1d2c61c4ec18dee 0x2d3e11c8b4e9873)))) (q (q (q (w 0x2882664c7431991 0x1bc439d8e3704f2 0x267e4cf8f349c6f 0x312a76fc2790cd9) (w 0x366a1f9c3f3183e 0x1240074d9b81b6 0x370420686689ddb 0x91c1c146698a46)) (q (w 0xe0e10c82478686 0x31c635786ab18e1 0x2aa406d801712d5 0x40941328a649553) (w 0x164477789150caa 0x10448094a658dca 0x13745064ef18dbe 0x277476f8608941b))) (q (q (w 0x1b7c06782ef0606 0xc1c3b94ef5858a 0xc5277dc2c505de 0x1b7c0f78ae504f2) (w 0x11245a88ef495cb 0x20f418a848f0686 0x1b4c16285d30dbe 0x136c26b86bf045e)) (q (w 0x3bd626e80cd018e 0xb141a1830305dd 0x11948dc86428607 0xb8c780c5ef0bd6) (w 0x1b7c0678b3b06e2 0x1afc11786d30ba6 0x137406684db09ae 0xc0c77a8608819f))))) (q (q (q (q (w 0x174c36f80c7019e 0x2d4422440cf8da6 0x18242478adf05c7 0x1b2452a86fb107a) (w 0x1b7c2e982c5019e 0x8c611782310da6 0x30c59d82e71e01 0x1bec1a582311df6)) (q (w 0x1b241a686f5068e 0x174c36f822f019e 0xbca067c6d3058a 0x71c2f5825101de) (w 0xb142e981ef0466 0x3b7a118c0cf0da6 0xb9c39985eb0c6a 0xc5418886c90466))) (q (q (w 0xb1406180c715ca 0x20f424780cf0da6 0x1b7c2e982310c12 0x17ac12882f2818f) (w 0x4112173c6d3038e 0x142c47543039466 0xd1e43e8edd12d2 0xd1c46e8e1b11d1)) (q (w 0x289c20d841d0b86 0x14f422285431d92 0x1b2418187590dfa 0xc5c085812b019a) (w 0x44c48908b3515ca 0x191c06382e70466 0x20f430483fd091e 0x1b7c00680cf0462)))) (q (q (q (w 0x31e36982c50ba6 0x31c00785d31de1 0x344a063c5d32132 0x2a9400740cd8da6) (w 0x404a067c00f0396 0x2922118c6df082e 0x3a94007430389b2 0xd2e37c8ee0868f)) (q (w 0x2b1c54081c7179d 0x494597434d8da6 0x13760968b2e882f 0xb145448b6b1661) (w 0x94e12988788a7b 0x150e36981c70be1 0x256a2f8c57d0891 0x380c23746f5905e))) (q (q (w 0x6960d2892e8dfb 0x63a399c0df10f1 0x26742208e110f36 0x21a40f58a9a831f) (w 0x131c28289690bee 0x24be11d83be8bef 0x1f0c394847f0e55 0x1b94497862f1056)) (q (w 0x3dec2ac855106ba 0xd7449e892f86ba 0x11fc2988a1a944f 0x1cac394825b0cee) (w 0x1b9466e8459077e 0x272212dc35d127a 0xfc47444a498596 0x12cc21c4a898da2)))))) (q (q (q (q (q (w 0x2672572c3ed15bf 0xf04385825908a2 0x2cbe69d8c25078a 0x2a8e01e803b1545) (w 0x1dc6202877121c5 0x2cc635e86f91869 0xc0454f80471b51 0x24ae08a8bd31256)) (q (w 0x4545e985fb0601 0x2cee5a58872966b 0x2d2e17e90e305fd 0xd7c1df823b0e0d) (w 0x245413289689a27 0x14413981f49b53 0x181c30584970dbe 0x253e738894e80a3))) (q (q (w 0xd24d2c6d51349 0x1b2c51940358b3a 0x248e36a89229467 0x25d262ec75518b9) (w 0x6845e149758a4a 0x286637b8a189787 0x39626c1c4d91b05 0x147c7264e5989b6)) (q (w 0x121e2d384869c9b 0x2bea1a6c3a90699 0x1d448d94afb8e8e 0x2fae3a88bea9ce3) (w 0x2420c9c6db0325 0x1af41a540918016 0x1dc602387708697 0x7c2744c6b5205d)))) (q (q (q (w 0x1d4450e41f181aa 0x30861c88c20943b 0x3b7e043852b086d 0x3b86480861311f5) (w 0xe94563898d1ccd 0x10d24c6c1eb0e1e 0x34c00780571f4e 0x5647a2815b01ea)) (q (w 0x68429580870652 0x41bc4dd4329a382 0x1d4069836b199a 0x1abc3064ccd801e) (w 0xda466689871312 0x27cc8e3860b0532 0x43740a7841103da 0xda6191800f00ea))) (q (q (w 0xc041c5819d07ad 0x2a04175820b022a 0x26345bd81d303ce 0x470a4c3c323029e) (w 0xda4006832316d2 0x27ce30b8900931b 0xda61b480ef1319 0x43744e88d37130d)) (q (w 0x240df807f043e 0xda6194832306d2 0x30c8b28f1d001d 0x7ac36f90e1156e) (w 0x17d430781a316f6 0x7ec4e8814f16ee 0x10ca4c3c36b01a6 0x1f942588d271c4e))))) (q (q (q (q (w 0x1fc8a683eb1452 0x175c1f180c10022 0x4ec6a78e1a931b 0x26ec26384e708a6) (w 0xdac8b9869c9453 0x30c51491a316d3 0x114c4c68109016a 0x34c4dd84c709ce)) (q (w 0xda427089870bae 0x45c8ba41098652 0x45cc42e82b920e6 0x31342eb84c70216) (w 0x28bc0008f42931b 0x263470d891708f2 0x313442d85510bea 0x261c2eb810910da))) (q (q (w 0xdac4dd84e708a6 0xca406984c70182 0x11e4712410986d2 0x114c70d825d17f6) (w 0x2efc40c8f7306c2 0x2d9c27381171d9e 0xf8c2f691750c46 0x25ac4dd8e4b034e)) (q (w 0x216c4b085d70572 0x131c060886d13a2 0x261e8d18a2886d7 0x114c517898d8006) (w 0x131c06989bb09ce 0x175c069898c97f7 0x11e448b498d96f6 0xfac3f28d271c36)))) (q (q (q (w 0x22fc2a88bfb131a 0x114c19f8b7b0bae 0x131c06089bb09ce 0x34c084831d06d6) (w 0xee419481fb06d2 0x21b419f88be8213 0x11e4517436b8182 0x386c51489170006)) (q (w 0x2dec2eb91a3131b 0x15442748453067e 0x131c273832906d6 0x1c0467785ec97f7) (w 0x6744b58b67034e 0x2fec4e8885b10ba 0x139c1f1854b06d6 0x42419480c109d2))) (q (q (w 0x22b21b5c4c706d2 0xdaa380c86d01be 0xdae1b483291fea 0x3bc400780cb1c31) (w 0x174c8b981eb054a 0xa944a089f4854b 0x186c30b90ab21da 0x250618e90a720e2)) (q (w 0x2da618e810b16d1 0xc23c8d41145d 0x2da470d8a29122e 0x131c27484e708a6) (w 0x32c5864b698bae 0x7ac1528ef1001e 0xa9618e85d313f2 0x25041528b691899)))))))) (q (q (q (q (q (q (w 0xca41b4810906d6 0xf1c0be42a58182 0x32c70c819d156e 0x27e40f5800f0192) (w 0xc74152814f0c1e 0xdac4a084e70a96 0x30419483690212 0x6ec56340cb898e)) (q (w 0x43b40a78ddf1c2e 0xdac18e80cb00fe 0x68a065c1090182 0xae417f896b0402) (w 0x4702084c11501be 0x3e9c4a440cb8196 0x341a194c0df054b 0x188c6e7436988aa))) (q (q (w 0xf8c2719075213a 0x3c7c0bd436b86ba 0x247c0bd43c79b3a 0x183e6ac900482f7) (w 0x2c7c5c8866b0e81 0x1aac3568815001e 0x41cc407466b845a 0x243448fc0d901c2)) (q (w 0x245c263817313ea 0x6f43358d189283 0x247c5bd466ba1da 0x250433584fb16ee) (w 0xf1c2e3817b0eb2 0x152c29884a9097a 0x26ec2728edf138e 0x245c1f183fd0b0a)))) (q (q (q (w 0xc84085814b1c36 0x131c2d783891d06 0x21c29580c10196 0x24120a5d1c11eca) (w 0x53c152817b93e6 0x10d4208817313ea 0x3d44dd800f07c6 0x3d940a580d301d2)) (q (w 0x21c29580c10196 0xc9c439414ba382 0x52e0cb814a8713 0xb9e17382b722a5) (w 0x21da1e3c0c11109 0x52c1e390b9054a 0x44c4c644a98196 0x26ec22985df02da))) (q (q (w 0x29ec63782df05b6 0x13ec4e8835d01be 0x32c0a583c70952 0x4547998b7a82db) (w 0x3d0a254c14f0216 0x114c2a8813b007a 0xf1c26389bb09ce 0x245c23c814f0bea)) (q (w 0x5b45bb84a91c36 0x171e8e0814b13a2 0x3ea476287210eb1 0x13942a5866b8aa2) (w 0x21425e843307c6 0x16bc30d8cd310a2 0x156433547598b0a 0x10cc1f184e50a96))))) (q (q (q (q (w 0x1d644268085097a 0xf409e8183030a 0x171c06e80d71de6 0x245c1fe858508f2) (w 0x2ddc2fa84a91c36 0x16bc27d89d1029e 0x52c1e380c1098e 0x12a60b680cb2382)) (q (w 0x20442cb853910e9 0x13942ac85510f8e 0x245c23c84c70b5e 0xeec38445c79c36) (w 0xf43508301027a 0x138c7799153008e 0x227c19f80dd01ae 0x11e42e383e32166))) (q (q (w 0xff471485f5122e 0xb9c32144e39c36 0xfbc06980dd01ae 0x704859833f0bd6) (w 0x138c4508dd10da6 0x47041e385f50ba6 0x386c1fe84a902da 0x165a173c0c10196)) (q (w 0x11c40883010726 0x15642a88ecd0f8e 0x381c4868cbd08f2 0x131c06980dd01ae) (w 0x1b4c48b8e1b0bae 0x114c4c644e38382 0x138c4dd84e71a82 0x245c173817313ea)))) (q (q (q (w 0x47041e384c70b5e 0x12a42eb816d0196 0x2a0c8528d368197 0x70486183191c0e) (w 0x468a173c9f5121a 0x5b408a82e7018e 0x32c43984a92382 0x52c42b40cb82da)) (q (w 0x14e448440cb8196 0x139481688cf117e 0x386c1fe8401204e 0x2a0a0a5c4c70182) (w 0x52a0b6c909222a 0x43cc1788d270646 0x200c41480d301ba 0x175c33881fb0c42))) (q (q (w 0x33419880c70bea 0xf8c2e990990196 0x26ec36981c12166 0x83a0a5d0b307c6) (w 0x21bc32b8b850dae 0x368c178420f864e 0xd4c7bd42e787c6 0x21b44dd80d305e6)) (q (w 0x52c1738327041e 0x34641f183310c46 0x42cc06380cd2132 0x12ec06086d30382) (w 0x26ea0a5c5d30196 0x217442d820f9e62 0x164c816888485cf 0xff41f184e50a0a)))))) (q (q (q (q (q (w 0x131c06090a120ee 0x1b946a843238196 0xc8c436885d10b6 0x1f12193c4c70182) (w 0x3ebc29783318b26 0x102437284490bee 0xc9c5c38e2910da 0x20943ff88030182)) (q (w 0x175c33881fb0c42 0x32c8a2814b0bea 0x12a63078d848803 0x16746c244e390de) (w 0x22bc10788c08b8f 0x10241f184490b8e 0x138c8509077170e 0x20a42e991450802))) (q (q (w 0x32c33881fb0c42 0x83e0a585f50bae 0x24244608df511a1 0x31744e08323115e) (w 0xcc2191c0cb0182 0x1b9419385f71f5e 0x1006060886d10de 0xc9a271c81d001d)) (q (w 0x138c437800f1de2 0x16442fb44e38196 0x21b44378401064e 0xc8e06084e30646) (w 0xc9e5c2820b2099 0x83c0d381c30646 0x1ffc40185d30976 0x19c40fd8621104a)))) (q (q (q (w 0x52c2fa85d70196 0x22bc08488c0841f 0x37c2eb89868647 0x3ebc2c883308803) (w 0x22b444f86e51f3e 0x2d400743318182 0x7ac19183310802 0x7ec310882503da)) (q (w 0x52c2fa85d70ce2 0x12ec19381c3041e 0x164c54d44018196 0x29dc45f8a5f205a) (w 0x131c060833101be 0xc543508a7489c7 0x386c085811322ea 0x43a22e3c0df098e))) (q (q (w 0x21ca2fbcac7063a 0x191c16580b50b8e 0x3bc411983fd001e 0x31dc71486df1e7a) (w 0x200c41285d309c6 0x175c33881fb0c42 0xb2c2fb40b58bea 0x391c63b88d10466)) (q (w 0x2d445789090646 0x6f40e183270802 0x32c25d80c1034e 0x83c0a585d30bea) (w 0xabc18e821a816b 0x22bc4848e4711a2 0xc9e0608b8b03d6 0x17d419384a90645))))) (q (q (q (q (w 0x4514107814b0ba6 0x4632191c0cb016a 0x164c2824327822a 0x1b942978faf0f8a) (w 0x180c19388bf0892 0x3041fe84090c0a 0x8442194327898e 0xf8c3aa82af15b6)) (q (w 0x22fc19489bb1162 0x79c06f84bb0182 0xc8c0a58331064e 0x209410780b5228a) (w 0x32c33881fb0c42 0x68c2e985f50bae 0x52c191833101be 0x19c40fd8621104a))) (q (q (w 0x83c2fa85d70196 0x3ebc01083ea816b 0x335445f86e51376 0xcc406f80b509c6) (w 0x20943ef88030182 0x32c33881fb0c42 0x83c0a585f50bae 0x15ec35440b58646)) (q (w 0x25dc70d838b0216 0xf1c0a5c4c70dca 0x1b7c79e83fd0c8e 0xc8c05a8e2903d6) (w 0x7ec31088250ffe 0x17d42eb80cb0ce2 0x52c7d78800816b 0x14142c98eef0dca)))) (w 0x175c0608885098e 0x191c70a83fd0bea 0x52e36f85d30c12 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,2231320101671669092205642664525828),(9,16980287575),(17,7674638256168252850309),(20,73752777004220178804973716),(24,8412688191692588884104),(25,33852062992223840661471248),(26,1148557008301678808),(34,30831076793430702073430092),(40,589329282504851990483918438568),(45,999917325045055623),(47,144128933447737351),(49,184661330094096391),(51,238713322386694149),(52,756683904383131668),(60,815244451555451013),(64,1040449725516931225),(65,968388282382753937),(71,1013422626436186257),(72,1013422626838839429),(75,1216014784571498502),(76,1842001386330562566),(80,16040190086),(85,14905541230836763238432),(86,572007736318550042),(87,292766964148019217),(88,1148541614467727558),(89,32989308690452),(90,8523427210074880925781),(96,16979255381),(98,98417364869254),(99,127008962437301),(101,131956495540309),(102,1085493419445756077),(103,8449626716384896630918),(104,968373436022988947),(115,3099287203109908037636),(126,73752444949314401802985605),(131,3099161103420054618116),(132,3763527650937265365017),(135,571983915489803958286568579094),(141,8522967767039405907993),(152,127007754363015),(165,69823915515780593611366485),(167,16108011748),(176,722987208486467894123423760388),(177,9224227824150620029075),(178,1126021967399051411),(179,9224371956933029675195),(181,2072663),(182,623994625882349552972950651004),(184,314467601055266492132563820548),(185,131956831944768),(189,138554573111420),(199,18112678776744213257723869951747620880),(201,1148550411634352311),(204,7121298999747529801873),(207,77380144799411771630887057),(209,30830818381368988665061396),(210,4543804510728801145635251411878028),(228,1062975419295572101),(248,29139474259987),(249,8523251547150365376647),(254,2398355985748178935849),(259,123160269340877),(277,220455974060076),(280,1040455773166428295),(288,2951753796110950449160),(291,12819341489),(297,16980295892),(301,4686036000755103023157),(303,30239925592079),(310,4868293345967529398097962876371080),(314,9372026984762030350542),(317,2576175538829833489089161882615852),(323,980482665629869768148489871384),(325,1148538315999994054),(326,14905478154053365456928),(333,6752323579278615953572),(335,69820151979125755559075862),(338,69215615250815848827756564),(340,106115355779217),(353,15089697890763104739346),(368,626468994877572400713565511733),(369,9003096601389707247822),(370,8522967772538641768473),(371,1012689964901745992008192262168),(372,1824013929413140486),(373,846777897163456660),(378,292763115857379348),(385,76473634987712128990503090),(389,855785096552431766),(393,382835107532316694),(399,9445872482560169607321),(404,69215615250815848827756569),(407,8375677594009993519254),(414,14905252968024146075666),(415,391859900516605972),(418,38083524775852071021019158),(419,7932928714642998476932),(421,9408970008105223291046),(422,1031430430359216309),(423,563017031214342189),(435,4575067281746565644332),(436,4021840605965778468868),(437,69215615241799853479993365),(438,108311895253074),(441,626468994877572400713564594212),(446,9445872508950931841197),(449,57733181584613656612864136),(451,77077544364577448055324822),(452,101716168220724),(462,1432213955031851062),(464,414377897445457925),(465,4648863265240792809516),(467,140200686117036),(483,8322211925),(486,8522967772538641825847),(487,1139543212245557412),(488,51683154124822),(499,633901773564598946090261651632),(505,1040449725718372535),(507,139103321989303),(508,1031445275444158597),(522,8191327264457945718919),(523,8523224525002509590663),(527,797206957395509303),(531,14905541204448148529184),(544,224306412503116),(549,563017030140862524),(551,53332622811168),(557,423386197420032007),(558,131406270963909),(560,130306759336135),(563,923346238124064922),(569,38386973832974677137629204),(574,38387453479846891496267846),(578,125908847091925),(579,9445881502405955821775),(584,69822587354720234819076232),(593,508960090381033489),(599,123709689569425),(604,1022438075987951764),(608,139104395829441),(609,8855446084306689687696),(613,210474894029341685010047090692),(616,14351972260597132320786),(622,8523364137141049639047),(623,127008694296791),(635,990910679573102740),(637,131956697727040),(638,125908847075475),(639,8522967772538641850423),(641,62871374171527409349951513),(647,999917878962077846),(650,123709488226454),(662,16175022289),(666,441403896880578610),(667,14757823148216879308818),(668,8522967767039607234585),(670,609140250887782074883392061588),(671,121508518387858),(672,628947897159993720095716720790),(673,9335083949869669720237),(674,122608030015634),(675,1148538315932745878),(678,4868347824999926277151336580964373),(686,1130530511204114494),(688,463922444504342535),(692,1139532216055480524),(704,571986333230587060724343144473),(716,866596112242166784197556568142),(724,69825095983126),(725,1148544913740849359),(744,213861857525859),(749,3726688205987186515988),(753,1153060608063275196),(755,51682885181459),(758,129757741613220),(760,121510666346702),(761,1108016365720461478),(768,1013431976714764433),(773,130857387475110),(798,4095636590559383044100),(800,79169199546393),(810,110621398517234025747955790),(820,8523364126693675565190),(823,633902075796053849198806286529),(828,1867879),(829,125905424130100),(834,9224241334949502181530),(835,1085494519158989007),(839,9445872508950931742894),(846,1966310),(861,8892344075504718577857),(887,8214690355266556165292223898001429),(890,15053047627235354779692),(894,584374197137547174708000391333),(896,9297969744653746610197),(902,103914653884478),(903,1040435979809628329),(909,1153060608667254972),(911,382838957635182617),(921,116551789518869),(922,1103503968993730758),(926,1153061708313116862),(927,963869838073323654),(943,631425591586592153365460287678),(944,213856219611140),(945,572010484829167686),(946,216055242866692),(947,218254266122244),(948,9445602263833815408807),(949,213858904293420),(950,222652312633348),(951,3318039),(952,3763487110844574400551),(953,7748447747163028619411),(955,3318025),(956,3285261),(957,3318031),(959,3252501),(960,3318037),(961,3350805),(963,3252503),(964,1153045214095073440),(965,1139543212245393585),(966,3350807),(967,1764713253186938012756388855562244),(969,3318043),(970,1139537711398584407),(972,3318049),(973,3350817),(975,3219749),(976,3252517),(978,3350821),(979,3186983),(981,3252519),(982,125357211312192),(983,216057927548972),(984,14757656497436332810258),(985,217707194990636),(986,14905230450026009223186),(987,222105241501740),(988,224854020571180),(990,152460957053539787164830354272960368492548),(991,3285297),(993,213861052039244),(994,216060075294796),(995,220458121805900),(998,4575080794195117850668),(999,3187007),(1004,3350847),(1005,8523251547150365327510),(1007,3219781),(1008,3252549),(1009,3318085),(1011,3252551),(1012,3285319),(1013,3318087),(1015,222657145061452),(1016,14647120165776485146642),(1017,217709342736460),(1018,972891882010067078),(1019,218259904036963),(1020,224307217989731),(1022,3318097),(1025,3252585),(1026,3542193746401240399948),(1029,3318109),(1031,15952663001182005286527008519512702980),(1033,3318111),(1034,9224371956932157210771),(1036,51682885427219),(1037,1148541615004664012),(1038,1085494518890045575),(1039,117111210000518),(1040,414377898989232148),(1043,18135842856281024290144260),(1046,2990417),(1050,18135842856281025699545094),(1053,1085493419378417797),(1054,1040455772025577638),(1055,1040455772025577641),(1056,140202833862860),(1095,1108009217821393103),(1097,1139543209829433444),(1098,15436906664),(1100,9372031483412244439205),(1105,73752444949314401802625076),(1106,1031448024491663508),(1107,72846525419895628093497476),(1109,17531453724441157293981700),(1157,463924093772251215),(1158,131956831862838),(1159,101167217877125),(1160,9076653869361651949718),(1161,846777897163497605),(1162,69827377741886),(1163,51682885672982),(1164,779213455983067284),(1165,563009333223923780),(1166,69825297276990),(1168,382838957366747161),(1169,7859182273494592667801),(1170,1966121),(1171,9408812373322977894598),(1172,130857387319462),(1173,3210111805282712813593),(1174,572024230267854903),(1175,2576175538527196205815883448696885),(1176,67624126308374),(1177,51682885394454),(1178,34088551882774),(1179,28412966872728175315566596),(1180,563003285574426644),(1181,9408852906269715611798),(1182,69827377725500),(1183,959382181498790021),(1185,8744711522236567945300),(1186,633901773380059439514267467926),(1187,571992889958408224),(1188,8449491560009778503700),(1189,8117540287063797440665),(1190,3542202753600629358668),(1191,16108011688),(1192,9445881522748665733303),(1193,1148557007965921461),(1194,119307280056404),(1195,119307280056406),(1196,391843407506776071),(1197,13429734148748914237484),(1198,9335151512112632447172),(1199,977386682524008512),(1200,833201119059836952),(1201,68311392817365298125914152),(1202,1108012517094514854),(1203,1040450275608510614),(1204,69827377872990),(1205,30240126828564),(1206,572017632124526614),(1207,571987392802971689),(1208,982941922646356913473246666773),(1209,833265441161150488),(1210,1099002018432434381),(1211,69827377872958),(1212,9445881522748867313852),(1213,1031448024155627655),(1214,74357719596934550942761128),(1215,609136323133165828765366542398),(1216,126459139850336),(1217,10805780544),(1218,7969822186296669438016),(1220,1112492474403037332),(1221,3172948079714691497988),(1223,106115288473640),(1224,101715093749800),(1225,990910679573176468),(1226,1966181),(1227,77078356133924276428005582),(1228,105007722922016),(1229,9445872508951536042172),(1230,3320765255823988736044),(1231,77078245457959033134047404),(1232,7932928714643804070023),(1233,1098981675520925843),(1234,959370087072440467),(1235,77380144655278989490192553),(1236,118210855846020),(1237,9408699765738161119380),(1238,105562780213273),(1239,9076626847213796114495),(1240,74356280566225577106915463),(1241,9445746393866840514580),(1242,990910129817165977),(1243,9408695262688423854230),(1244,77077544251979760252846246),(1245,47834460618772),(1246,68010268698602297355346016),(1247,139103053717710),(1249,1139529467276443796),(1250,131953609588777),(1251,118761014739080),(1252,105015844151461),(1253,9445872508950931939516),(1254,1153060609002676412),(1255,118761551667347),(1256,131956697399320),(1257,571992890495336480),(1258,1144037465621381275),(1259,100617327526020),(1260,1884273),(1261,7010591510958125162646),(1262,140200551833772),(1263,69219120699700039325655188),(1264,9297843613625530097688),(1265,10805780576),(1266,33854018585804027250196524),(1267,69825498669118),(1268,950360688727212182),(1269,139103322169537),(1270,77380587521269540660576461),(1271,9408663735840825090183),(1272,46733808001044),(1275,1144045712428294318),(1277,77379554463061318557016224),(1278,869294245496037512),(1279,139102718173331),(1280,1103486374659940518),(1281,7932928714643804045462),(1282,100615582834820),(1283,8892199939422498898056),(1284,314467600797003071750672687125),(1285,4538191810746502094868),(1286,74357940935342691024519315),(1287,118761551667348),(1288,571992890495352870),(1289,7969822190145161461893),(1290,125909249728676),(1291,74357940935341591244529842),(1292,9445881507354026451127),(1293,33854018585810625662386222),(1294,76473450358123661287153833),(1295,123709488226487),(1296,9445881522749001547998),(1297,31133160660864922755940356),(1298,2140029502323630850052),(1299,314474553042870626193370497077),(1300,30226355606654268528033810),(1301,139100905971886),(1302,32989040255012),(1303,3689754181594427990020),(1304,572010484829143110),(1305,139103590695117),(1306,76473634987712128386293907),(1307,34088551882790),(1308,16980091054),(1309,75566866777478066511241399),(1310,71939609662750368669941926),(1311,74356059178275094559817878),(1312,1139511873076895877),(1313,51682885673030),(1314,69827377856604),(1315,571992890495377446),(1316,860288146155643045),(1317,1153054008711504025),(1318,8855464076159572877366),(1319,125358688239702),(1320,1153054011731607725),(1321,9408974517204422500559),(1322,140204578291884),(1323,4685909891719534927897),(1324,97311141625888),(1325,1148557009174143191),(1326,67626139820052),(1327,414377898519330836),(1328,633901471333121522785563680944),(1329,563000535318700052),(1330,2576175538527269983786079416197164),(1331,83015275585556),(1332,563017029805252677),(1333,68010047315149916877668502),(1334,81919790981188),(1335,9002857885867559002276),(1336,8523220012053610373207),(1337,9445872500154771898583),(1339,382836208453320729),(1340,499956189795901522),(1342,9408979022453518598337),(1343,563009333223923732),(1344,106115557138606),(1345,12685058222),(1346,68725651431484),(1347,563000536661000252),(1348,1085494519158972589),(1349,382835108740366361),(1350,9445818460257039810735),(1351,7969682573058819293280),(1352,9003042556540749717573),(1353,69825297104947),(1354,1139543212379906212),(1355,108308070047826),(1356,247720521641435143),(1358,9445881522749001547966),(1359,17593863946245),(1360,30240126844950),(1361,391843405627465735),(1362,1031448573777313925),(1363,572025879736918108),(1364,247727118711201797),(1365,563000534983155732),(1366,126459139588160),(1367,75566940623001156706558099),(1368,8523260544995784310824),(1369,314474552415622775944287592494),(1370,1139529467276443801),(1371,1153045212618481833),(1372,4649007398023202455628),(1373,14610384306913283522592),(1374,1148557008301646014),(1375,9002984003701568995476),(1376,1148550411634647175),(1377,1153054011731583152),(1378,139650863194285),(1379,106115691372716),(1380,117657945956485),(1381,562979093835259945),(1382,8523409190731657134287),(1383,9076811514592278274246),(1384,972895730301067411),(1385,77077322904563873509220500),(1386,12953559214),(1387,10773348923201055662093),(1388,73752887558569537844977832),(1389,9445746381770670342318),(1390,9076694401758298259591),(1391,1085486271211012232),(1392,38387490413869084560539692),(1393,130300517253180),(1394,1085486271747956872),(1395,7969822193993922060423),(1396,604180027954741832651149353093),(1397,9408924951217289207968),(1398,76775866424604137023193254),(1399,9445872500154570481824),(1400,77380144799408473029337248),(1401,9445746396066469306528),(1402,4990042272347147856988088550359193),(1403,972878685320454277),(1404,572025879736918076),(1405,9408979022454189777089),(1406,15053106167432971141196),(1407,1139511872942538905),(1408,132506654990502),(1409,9335137974922451017888),(1410,1085473624411127961),(1411,8523251547150365376687),(1412,950363987329343654),(1413,9445881516150052454576),(1414,9408708773487305965734),(1415,846777897163235461),(1416,609136323132990187280387465298),(1417,9445872513900143747260),(1418,1035945576267300947),(1419,1108012517093875847),(1420,65289853418943272866545817),(1421,77380661366797577248817318),(1422,1022420481855627428),(1424,1022418282630906004),(1425,968391031027835033),(1426,1153054011731746992),(1427,27808430148951556166459412),(1428,9408852906269715513494),(1429,127008761372838),(1430,16107995177),(1431,309512818435974972918651650080),(1432,1148555909192319145),(1433,8449437547608159715461),(1434,463918594536169497),(1435,139101174472756),(1436,9076626847213997645974),(1437,123709488275508),(1438,77380144655278989490167977),(1439,1040450275138142343),(1440,117659959222405),(1441,9408668240540769550486),(1442,139650796011693),(1443,1148524020133961863),(1444,1148550411634352305),(1445,88859811125191751070040070),(1446,1085491219751551112),(1447,160950945708053964401347338262),(1448,1099010815599329485),(1449,139101174472878),(1450,9445881518900173586611),(1451,1139528367697477686),(1452,8523395679932775022742),(1453,8892371098751481217159),(1454,9445881516150320717996),(1455,3468379737510098706453),(1456,963853893275656326),(1457,125355601207437),(1458,68725181653069),(1459,32989040254996),(1461,9408668240540568223894),(1462,117108257235078),(1463,633902378470275642222282490038),(1464,65288783485255803556921476),(1465,118211795656837),(1466,9334876759545986842757),(1468,139654084722814),(1469,131956697645110),(1470,138554573095036),(1471,1031448573777354885),(1472,77380144799411771899838671),(1473,9408924968811891458255),(1474,9408924972110761820336),(1476,9408979023553701093565),(1478,454896551270432809),(1479,9445881489759491457177),(1480,105565935550637),(1481,1040457422299537541),(1482,9002857885867424759941),(1483,564567155771016743521914978452),(1484,139103254085719),(1485,508960090381459488),(1486,1080994217999442085),(1487,9076766467046702309459),(1488,382843355748802580),(1489,572010484829044787),(1490,633901773084911518939671339176),(1491,1787959290313760772),(1492,7121271971551084273725),(1493,1837530776884428881),(1494,99515802632324),(1495,9445872508951536099516),(1496,8523364151436378431641),(1497,3173083187703512612868),(1498,212951378718396210410770571270),(1499,9445881514501254865094),(1500,2287643990609495269397),(1501,490942942623146004),(1502,15089819488501457166344),(1503,47832917008403),(1504,34088551653395),(1505,9408852905719489896601),(1506,4021822604766240997454),(1507,53332421550148),(1508,572010485097603104),(1509,572017630178107414),(1510,106115690905654),(1511,9002880406064719110308),(1512,1080994217999442092),(1513,391851654649405465),(1514,105559626096665),(1515,77380661420846272550281435),(1516,508960089911697440),(1517,1026918033095172228),(1518,122604070322238),(1519,117110136283270),(1520,77380661434362020106969276),(1521,1148536666665402575),(1522,1148557009375502524),(1523,69822679752751),(1524,4686035998007666155573),(1525,9335151512112028197038),(1526,9076667383459068944534),(1527,8892312547008456523912),(1528,1013431976446238880),(1529,4686036006804833181781),(1530,563003285440167968),(1531,2361457992901419450412),(1532,4648867771589467684908),(1534,1139531666433941652),(1535,563003834994483255),(1536,68725651243067),(1537,247606143699950350403966746630),(1538,69827176046639),(1539,1139516821214199911),(1540,69825296998447),(1541,9408979022453853921468),(1542,1139516820879220884),(1543,4132476041012858945552),(1544,604172774547398091968487817364),(1545,1148557009375518913),(1546,1787975784867209222),(1547,127008492937429),(1548,119861197504711),(1549,9002880406064719110292),(1550,1148557009375387855),(1551,118209782145156),(1552,292764215503224854),(1553,68725651152941),(1554,68725651284027),(1555,382828510462550021),(1556,9445881516150924902576),(1557,9335137974922383892649),(1558,50583239294995),(1559,69826370822199),(1560,69825297080375),(1561,69825297129531),(1562,9408879933363091505321),(1563,959372834844647476),(1564,9408924972110560370878),(1565,130857387729111),(1566,1148550411634622679),(1567,103908211408928),(1568,14610114074992051601452),(1569,572024229395554336),(1570,572025876515348512),(1571,108312969494662),(1572,76473450488747290592059524),(1573,127008023158934),(1574,131956831617048),(1575,7932969250889076744342),(1576,132504104681649),(1577,105011884277854),(1578,572024229395554366),(1579,69826370846779),(1580,125355600289829),(1581,68726725288027),(1583,130306960736462),(1584,9408979022454189686972),(1585,77078356160951919358443701),(1586,33853944789827131569438764),(1587,33853944789827131770781740),(1588,14905541203348301398060),(1589,1867817),(1590,563003286044188704),(1591,68725584339004),(1592,1148552611329007782),(1593,1819489987478298665),(1594,571992890025566240),(1595,1085494518957400239),(1596,563009333559468052),(1597,77378373745326616365891759),(1598,9408947493957323702462),(1599,972895731106373767),(1600,29319845718424221232062489),(1601,314465183056012789434441646124),(1602,50583642480708),(1603,140754468642868),(1604,9408947495606255362220),(1605,117110941868213),(1606,572010484829118496),(1607,1148550411634450625),(1608,563003285440143392),(1609,1040450275608494216),(1610,9445872508951535780027),(1611,4686036000207159337042),(1612,9076883578782177681577),(1613,1824027674583752780),(1614,1783495277937418316),(1615,8523287566048020906046),(1616,563003284902903825),(1617,9445602263833815416977),(1618,8523395679381877997718),(1619,9297978721614351212598),(1620,4949472500775113761823840770670740),(1621,9408852905718818726041),(1622,14942295096402295554124),(1623,562985690770808864),(1624,1040453574210543766),(1625,8412688191692588777604),(1626,74357461319984127709347974),(1627,118761216065669),(1628,8412688191693260423366),(1629,972894630655205523),(1631,633902378359595187678180262094),(1632,7969930297429825085575),(1633,999917878961954951),(1634,8523395679932774531204),(1635,77380661420849022000152751),(1636,1148557009375371469),(1637,959367887847833774),(1639,33853944789819434383802372),(1640,2271899776764091374508365482336317),(1641,68726255427661),(1643,463906499438460975),(1644,2089231806845254059076751080964100),(1645,454914145603756037),(1646,563017030878896181),(1647,123709890928846),(1648,119859250946199),(1649,33853944789819433645621292),(1650,1035950524204638342),(1651,10268852361),(1652,7969822201690503454853),(1653,126459139260440),(1654,139100905013300),(1656,1031441426750316692),(1657,1153054011127603376),(1658,999917328870596761),(1659,16107995304),(1660,38387490341792246518718486),(1661,131404995559591),(1662,9408695262688422813719),(1663,65289927250955564112724121),(1664,1031445275242807444),(1665,7969822190145161560199),(1666,141304224686144),(1667,3689691126247949647876),(1668,88517196365916),(1669,76473782561666368001245357),(1670,8117553797861740028052),(1671,7859159753297432559769),(1672,103912372674652),(1673,563017027993190445),(1674,1031424932129873981),(1675,10268876934),(1676,1099008066954502308),(1677,9076770979996407218326),(1678,609136019573626447386241253544),(1679,1824004580007124998),(1680,91819355553924),(1681,1153054011261837488),(1682,572019281391935567),(1683,1842020078028251140),(1684,77380661294714143680905388),(1685,1031448024491663570),(1686,77378373745327715944538272),(1687,15436906537),(1688,1035925232349929606),(1689,117108257234996),(1690,1153054011597529264),(1691,12147925126),(1692,563003285842878496),(1693,563000535318634528),(1694,9445818456959444320409),(1695,9445818456959444770976),(1696,52232909922324),(1697,391858252256043033),(1698,131404458352765),(1699,633883637721715640168799756436),(1700,9003002018649834406021),(1701,73751743860435318383739014),(1702,436884899660742676),(1705,9445818456959444811991),(1706,120960776315013),(1707,1108018014988288207),(1708,140203236540623),(1709,9445881521099398504670),(1710,8449437547608025669798),(1711,130857387704535),(1712,9445881516150522241214),(1713,8523368657784918950023),(1714,8449559153044570308740),(1715,563012082606710829),(1716,7932928706945544798356),(1717,139653413142654),(1718,77078245471472032650027189),(1719,1031443076219551892),(1720,117112150016204),(1721,76473450434696951191093424),(1722,9408979014206107541697),(1723,14647165178680061501444),(1724,127008962683044),(1725,129757741752484),(1726,9076770979996205965462),(1727,4685909894469454929945),(1728,572025878461554743),(1729,9076811514592278274183),(1731,4612068860133533720601),(1732,1139543212245663908),(1733,67625804152854),(1734,1153054011731288209),(1735,4686035998007800373303),(1736,477901681466873214311259390046),(1737,14905261975772888137760),(1738,110621398472192531379150926),(1739,1085486271345229960),(1740,972895730770444423),(1741,1769943792292634630),(1743,9445872510601608790190),(1744,9335137998563561709737),(1746,314467601276627437511229497369),(1747,436871705521192977),(1748,69827377741871),(1749,9003002018649833898131),(1750,77380144857966262831538351),(1751,125908376821907),(1752,139102516609076),(1753,571992890830938160),(1754,9372080965826292457557),(1755,65288783485251954930679940),(1756,7969930297429825101957),(1757,130857387614374),(1758,571992890495377430),(1759,562985691106394148),(1760,127008022667411),(1761,9371513496330056687701),(1762,1148557009375502517),(1763,1153061708514320560),(1764,6936696432327499325573),(1765,1099008066954502340),(1766,222852783929026279072388710420),(1767,129757741613093),(1769,65289927291495658212761735),(1770,990898033041555609),(1771,1040432680335081607),(1772,563003285440184388),(1773,9076798003793396162710),(1774,1085491219751534728),(1776,7969822190145161576583),(1777,463922444504588310),(1778,959381082993795208),(1779,563003285104599072),(1780,7932955736241568268438),(1781,9335137974922383720601),(1782,1148557009375502556),(1783,9408708772936409096342),(1784,1787976884513071108),(1785,2068966728402263082455494190874630),(1786,562985691240636452),(1787,1013429777355866262),(1788,7859141737249454194841),(1789,1031441426616467592),(1790,139653010940109),(1791,9335178535360133562461),(1792,8449437548707872800916),(1793,98967322140813),(1794,563017029805154349),(1795,1031424932129874068),(1796,4612122903329531928601),(1797,8744783630414852522182),(1798,423386197419933718),(1799,99516071190662),(1800,59927746158624),(1801,828761848916770969),(1802,1040457421293019302),(1804,8523251547150365376678),(1805,47834460635158),(1806,846764701010518156),(1807,2535452245765937192140834678652932),(1808,101553901355201108105232400),(1809,1148550411634393254),(1810,38386715538020300621275180),(1811,109407246131222),(1812,1040457421293019305),(1813,79171347292193),(1814,83569393803297),(1815,1842018980395655174),(1816,563003285440069692),(1817,15101280465),(1818,1013431976244936864),(1819,77380661434359821083853020),(1820,121510330745036),(1821,14832804046),(1822,563017029805056045),(1823,9076811514592278274198),(1824,6789122479188201341073),(1825,8302034750497363517593),(1826,1153060608667312321),(1827,628911625732368918796334178329),(1828,563000534513369133),(1829,391858251249369095),(1830,1085494518890553540),(1831,9002997515050207035540),(1832,436900846270357521),(1833,990910679572979859),(1834,963855542610223238),(1835,1153054009516753069),(1836,9076770979995400216723),(1837,38387453493360987906490416),(1838,1148550411634647255),(1839,9002961468658854166676),(1840,125356539822121),(1841,125908511531156),(1842,1148557009375518910),(1844,9445746396616225063057),(1845,572025879535558743),(1846,960679253549839124742575448108),(1847,9445602264932790157472),(1848,1139543212245393596),(1849,4685756755037546512428),(1850,1108012517094137991),(1851,9076653871010986516646),(1852,121509256011858),(1853,131400163369054),(1854,130857387548838),(1855,9003096602489420095684),(1856,9408924967160811806892),(1858,9408965510005369061569),(1859,12839492372788973043793),(1860,9335183037310157906092),(1861,1139543212245393582),(1862,76473782561672966346342588),(1863,348491185633614272747026863485177120096416),(1864,436884902009765913),(1865,10805780496),(1866,1139543211977056432),(1867,30226540096645993136242764),(1868,4686035996358868467764),(1869,454893802491289620),(1870,1837521980522930254),(1871,454892702778163205),(1872,9408924967162288283820),(1873,140754468692149),(1874,968375087236694163),(1875,47833453633555),(1876,1139543212245655733),(1877,33539064520742),(1878,391843405828882440),(1879,8449568166842706763911),(1880,14295408774),(1881,38388006895683750760710169),(1882,314474552378742799696000426038),(1883,139103322218702),(1884,9445818456959444811989),(1885,7121298997547969659040),(1886,9445746396616225063105),(1887,132506252386497),(1888,633902378211994207992644591822),(1889,139653278924926),(1890,4649011904371877331020),(1891,73752592523266994566897812),(1892,8117526774614909689990),(1893,1031424932129742981),(1895,47832447107091),(1896,563017029335531597),(1897,3209981195393813356548),(1898,65289927187903518518485139),(1899,423386197419933721),(1900,68009936535594184767340680),(1901,1103503969262198971),(1902,139652338819167),(1904,138553902006396),(1905,9445818456959444689056),(1906,53332421533776),(1907,84023517582450822507331602),(1908,999917878961823879),(1909,9445800424966601416864),(1910,83022926913668),(1912,127008761110663),(1913,3763487110841554223108),(1915,1008928926910300366),(1916,117107988676740),(1918,30829305680793252013326340),(1919,126459139506230),(1921,7896165820435117408342),(1923,1085498366040055973),(1925,572017632325853246),(1926,1153060609002946765),(1927,139103053660364),(1928,16980353230),(1930,572013781216305199),(1931,999917878961954963),(1932,454892702778335252),(1936,9076622342514455814294),(1937,67103352950413652806238343),(1938,7969862734087149789317),(1939,314474552341826793549437788213),(1940,454899300049502253),(1942,1783478785128718412),(1943,13503521126143398363185),(1944,15089828512194930057237),(1945,1040432131384615062),(1946,9408965508355497320620),(1947,120960574496901),(1948,8117540287063663362181),(1949,391847256133115929),(1951,563003285440184340),(1952,572025878663061566),(1953,3763541157889266212870),(1955,382835107062530056),(1956,37783101318059662709833774),(1958,562982392705753108),(1959,65289853400915678338285701),(1960,9445881521099197178046),(1963,391843405828792327),(1964,549493036447842323),(1965,828750302635278469),(1968,4685909891719199383577),(1969,572008833883758630),(1971,121501739794500),(1973,1842007985816510510),(1975,436884902143983641),(1976,30225285519868054475153412),(1977,68726725238869),(1979,8707894634869595381927),(1980,4612122914324849532953),(1981,69827377856572),(1982,139653413634174),(1983,2576175538225075449395465706487852),(1985,572010485164728400),(1986,116004651442196),(1987,17531453733450004876681220),(1988,810742502202318997),(1989,549493033964593171),(1990,68723436593188),(1991,34088820334630),(1992,572024229798355023),(1993,68725584339012),(1994,382838957232390169),(1996,69826370871355),(1999,423386199433338905),(2000,15053106176229332729888),(2001,68726724976693),(2002,9076653868811761819798),(2005,30829748429675369062522886),(2006,1819524072808636460),(2007,563017029469773901),(2009,725148265993715797),(2010,1139543212245655728),(2013,77078356138428423997939765),(2016,391835709247488007),(2020,122103906101030099490308114),(2021,247613700556247612757293187076),(2022,572025878461669447),(2023,572025877991931983),(2025,1884261),(2026,563017030409134125),(2027,123709890969806),(2028,15101305038),(2030,14462814842529937571886),(2032,68726725025851),(2034,12953329760),(2035,15053115173532311601228),(2037,1148557009375174839),(2040,4612176961917619044372),(2041,55617340012335922936791142),(2042,98966247743509),(2044,9445818463005819134127),(2045,1884388),(2046,454899300049461268),(2047,77380661420849021798768812),(2048,1085491219751551172),(2050,1148541615004565708),(2051,8412706195644597207193),(2053,139100503318681),(2054,4095636601008636354566),(2055,9408708772937214402710),(2056,7121298999747529801881),(2059,74356059178275094828253334),(2060,9408663735840623763606),(2063,1837538475210555468),(2065,1085491218543575193),(2067,1148550411634647238),(2070,1783494178157273166),(2072,1139543212245418148),(2074,30226281806164425760096260),(2075,382836208453361669),(2076,106115288473652),(2077,68726725247027),(2078,4612172457768839995430),(2079,7121289988698641997972),(2080,8032641370782863038724689525047302),(2081,9408979020804116955332),(2084,1157564208629153856),(2085,9445881521099398504638),(2086,1148550411634647206),(2088,2662693),(2089,1319609671501783044),(2091,1112523264218669252),(2095,1148557007965921332),(2096,138546988810332),(2097,1031430429688086681),(2098,4649011904371877314631),(2099,1819489987813892140),(2100,68726724984883),(2101,1157565304919687264),(2102,1085491218207908009),(2105,391858251249393671),(2106,563009333223759925),(2107,1085491218409136281),(2109,9003096601389706879145),(2110,1085493417432424617),(2111,106115288604724),(2113,132503634845865),(2115,9445602263833748250784),(2116,77380661434346623454322867),(2117,77077913330979720920457388),(2118,6715299436706505596949),(2119,6715425574331791884309),(2120,67623992074276),(2123,1819489987679658030),(2124,125909249466501),(2125,8264952076524132671509),(2126,563000534983155748),(2127,37782953708079374922121269),(2128,1085491218543354009),(2132,8412399899736201928725),(2135,391859901523484697),(2137,1040457421158785193),(2138,83018967064646),(2139,6936804533563372486790),(2140,83568588398613),(2141,15100813376),(2142,14315123785353289572356),(2144,292756517445337105),(2145,1031427681043259561),(2147,633902378359595182179548192902),(2148,19647295310230786880356356),(2151,138544975421525),(2152,77380661380312225092722871),(2154,1153060608197533870),(2155,3136266277794537988117),(2159,508942495712141344),(2162,10847144930335655264275),(2163,4685909891720541315093),(2168,1148557009576796334),(2169,1842018978516606982),(2171,572024230469156911),(2174,490925348289396781),(2175,14905541237437054328885),(2176,14905541237436853002284),(2177,7423676388582859890083266424193084),(2178,572024227247915055),(2181,2361467000100808409132),(2182,9372031488361724780718),(2183,1013402835159793812),(2184,722987209224346665920328048644),(2185,722987208043732520057752944644),(2186,1148550411231551657),(2187,623994323798500117755466940549),(2188,5172482445883365844188034225176712),(2189,628947897897719350262158770324),(2193,936862535100989575),(2195,4685909891720541560857),(2196,9335137994716412084388),(2198,139100570427539),(2200,1148544913941913775),(2203,12483657775),(2204,68916594074382001775902852),(2207,9002839869819178000532),(2210,132506520756388),(2213,27204041026120535947534340),(2215,3136216737647807332357),(2216,135805055565988),(2217,252566065286988412263367589892),(2218,74356280539203979342659716),(2219,1035927981732978822),(2220,69520023849408354581545094),(2222,37782363340203724858834988),(2223,4648867771589668995111),(2225,20937105661722705870220209271324483606),(2230,9445602261634255274137),(2232,255033179546521786635035754500),(2235,238718270792957957),(2237,1867889),(2238,1085491219885859022),(2239,132506252427473),(2240,4575080794195117850661),(2241,4575080795294830805029),(2242,936857587298918535),(2243,114362498449417),(2247,1148557009576755393),(2251,454910297111830548),(2252,9408979020804653899959),(2253,725127372453650452),(2254,1022421581367271574),(2257,100061396803607),(2258,819706815067103257),(2267,125359358738473),(2269,126455112728600),(2270,1867944),(2273,1966308),(2279,139654083887145),(2283,131956697989216)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2723430 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x83e31986fd2289 0xc8e3aa81a11a79 0x222442d8c27145d 0x42ec7fa89bb054a) (w 0x17242958183064f 0x32c25d85d70b86 0x60c4f183268663 0x25da193c5d70b5e)) (q (w 0x386c797810b135e 0x1aa47a18209056e 0x401080190c42 0x28bc41187f71062) (w 0x131c3e187f30f8a 0x63a15bc6e51f5e 0x31cc1ca820900c2 0xb5442f892f1ef6))) (q (q (w 0x37c15d8e2f05a6 0x63e3f784410b5e 0x1ec47e48f2f1f31 0x1aa405c818f1142) (w 0x1fdc41889bb0c42 0x1f143f782b71046 0xccc3e187c70fe6 0x1aec19385c50a56)) (q (w 0x16442c98e970a96 0x1b947d78b110b0a 0x1b7c0a581d3078e 0x19c426382f7018e) (w 0x17d42eb80cb0976 0x16020a5c0b50ba6 0x14ac84782e70572 0x1fdc19386a90b8a)))) (q (q (q (w 0x114220902d0b0a 0x17d42eb80cb0976 0x52c3728faf016a 0x13942a8854b1376) (w 0x188c6e5418f898e 0x1143558f73056f 0x3f3c2e985f51622 0x229c6e542d3898e)) (q (w 0x82216ac6ab22a2 0x9540e987b90472 0x3dec4be86090672 0x22c2173c6230cfe) (w 0x191c4bb82f91f5a 0x17b40e682351e0e 0x3d0c70d82d505ce 0x6419886210d52))) (q (q (w 0x1fdc00880010042 0x1fbc517854b1046 0x3a5c3e184410fe6 0xf8c16985850b22) (w 0x32c25d8671031e 0x2d42e985f50bae 0x3f3c0a586e51f5e 0x152c35d418f898e)) (q (w 0x131c2c285911d2e 0xb4c2a88a9685ab 0x3f3c0c782d5008a 0x12ec26386e51f5e) (w 0x22142fa85d70196 0x1024028418f8182 0xb4e1f78e7e80a3 0x3c65a86b502c9))))) (q (q (q (q (w 0x16141fe8f43006e 0x17d42638f9f1a86 0x1b947d788570a5e 0x26ea173c4c71f9e) (w 0xc9e00180b9145e 0xcc619e83392205 0x20c435483270f62 0x1f1c3e287ef0fee)) (q (w 0xb9c458833d8fe6 0x152c2fa80cb0ce2 0x3ebc7e7852f1d2e 0x26f2173c4c70dca) (w 0xb5417384018a56 0x3a5c2a580450b0a 0x32c25d85af0a5e 0x3f3c3728faf0bea))) (q (q (w 0x16bc20042e7898e 0x112432c80508803 0x32c25d80450b0a 0x3f3c3728faf0bea) (w 0x90c5324051898e 0xb9c0288c6f1ee6 0x426416983c71f9e 0x52c0c782d10da6)) (q (w 0x175c0658671098e 0x14605a85d30bea 0x31bc7b98cd11909 0x52e263843d0aa2) (w 0x174c2248d59110d 0x9a44be418f80a2 0x83a173c6950c12 0xfbc16986d30aee)))) (q (q (q (w 0x2d406584bb031e 0x1d2437b8bd6816b 0x2d4107c887031f 0x43ca028c0510196) (w 0x205c27386a11c96 0x3b142cb85591da2 0x16bc7cf8e1b08f2 0x4540608909098e)) (q (w 0x2a3a05ac86f1182 0xf8c02b89bb01a6 0x21c85090770832 0x32c28085af0a56) (w 0x3ebc7e78e968953 0x15ee30c888089c7 0x111c254858190e2 0x43ca254c05110ae))) (q (q (w 0x232c220833f0806 0xe4c59a8da48b8f 0x164c16a85c70bef 0x1b947cf8e1b1f5e) (w 0x12a443a8115078e 0x175c06584bb110e 0x3b42301c52f00a2 0x171c17f86058d42)) (q (w 0x11e426388cb0bf6 0x171e7cf81151c36 0x3b3c40780dd1451 0x386c7cf85fb0806) (w 0x16bc440860f822a 0x19ae29780510bae 0x19ac2e385670d75 0x14bc02880cb0976)))))) (q (q (q (q (q (w 0x8ca335c6030b3a 0xbcc36282c7019a 0x215c4f18d3c8cff 0x19ac2ce87490b5e) (w 0x170a335c6030196 0x131c29590771cf2 0x70433f46fd8976 0x34c380816d0da6)) (q (w 0x152c8cd85c882db 0x1bf4436816d09ce 0x240430c889b222a 0x12ec26380c10cd6) (w 0x32c3a4872100a2 0x5b643a86030b3a 0xf0c0c18f670b91 0x232c30c888c8b93))) (q (q (w 0x17b41f185c90c07 0x34d413f82a7048a 0x1cec1c589dd0c6a 0x1b6c50c86f70b3a) (w 0x152c20045c98e92 0xc9c19882c28803 0x20c446586a90652 0x1f143f782d50fee)) (q (w 0x3f3c02284410fe6 0x131c48186e51f5e 0x175c06584bb0ce2 0x5b417b852f00a2) (w 0x2acc73642c38952 0x440432887c315c2 0xdb42f643318fde 0x21cc1b6c1c11c0e)))) (q (q (q (w 0xd7c7bd862310e2 0x175c33883290662 0x3f3c3728faf0c32 0x188c7bd466b898e) (w 0xdb6861836d06a6 0x12ec16a866b10ed 0x12a4161816d0196 0x14bc3728faf1f9e)) (q (w 0x25a2254c4c70bae 0x131c254866b94f2 0x30444288870586 0x12ec263816d0b92) (w 0x39da0b6c0510196 0x37d442f42c393ba 0x22c2254d0af10b6 0x12a4847889f054a))) (q (q (w 0xabc10a843307fa 0x45140e081a707de 0x1d240a580b48953 0xf1c2eb80cb0ce2) (w 0x234483688ae816b 0x240c19f860f01be 0x52c02885af1182 0xf1c06586710bae)) (q (w 0x33cc0b68b0b0b93 0x2c2c437467f8196 0x32c679867f0dfb 0x22c233fc0b502da) (w 0x40b455d45c78b8e 0x18840c288031842 0x350c3078479109e 0x52c26381151f3e))))) (q (q (q (q (w 0x6144cc873c8c1f 0x1124423865d0b46 0x16bc2e485c70c1e 0xf1c0a5816d00a2) (w 0x215c06586710bae 0x9fc15782b10952 0xf1c06584bb0cfe 0x181451142b1816a)) (q (w 0x17ec06e80d705fe 0x131c0a58e1b067e 0xf2439e40d7822a 0x225a1e4cdc70cba) (w 0x222c42c80d781ae 0x175c06586710562 0x222a158c3c700a2 0x39ec59240d781ae))) (q (q (w 0x12ec3aa82af05aa 0x171c2fb88748953 0x52c02880d70952 0x3ebc06586710bae) (w 0x131c1e38fcf0dca 0xe4c689833081af 0x2164254885f1b02 0x3f3c06b885d10d2)) (q (w 0xac4372814b1f5e 0x175c0658671098e 0x180a06bc3c700a2 0x1b942fb8faf05aa) (w 0x1442eb80cb0976 0x386c7cf8479078e 0xf2422442b1822a 0xf260ce8aeb1dc6)))) (q (q (q (w 0xcd438281d522b9 0x8cc4988d130602 0x29441c5826b0c46 0x140a254c73d0d22) (w 0x12ec1f78ee30306 0x197425445c78b0a 0x180c2e384491b8e 0xac405a8d6b0792)) (q (w 0x3e7c70d858508f2 0x7ec0b680cb0976 0x4541e381091152 0x35c30c88691176) (w 0x14444040b580a2 0x9148a2844881af 0x18d45288d350cba 0xac65ae81098976))) (q (q (w 0x391c1e28d15115d 0xabc42a88d1030a 0x32c5928d8d04fe 0x2a0c86143c9878e) (w 0x2342254ce47115e 0x171e1e384a9156e 0xa743308cf30891 0x227443785c70792)) (q (w 0x186405a816d0196 0x39dc84143c981ae 0x4514679820b0426 0x21c415886db1036) (w 0x32c1e4810913ba 0x35c30c80b502da 0x78c18c8d5c8213 0x391c25488af053a))))))) (q (q (q (q (q (q (w 0x1d5444e886f11a2 0x35c30c81090e92 0x42605a83c70196 0x2d41b6832910e5) (w 0x21dc26383c70212 0x386c35280068417 0x36411f84031b7e 0x33743928e2f01c2)) (q (w 0x216c1988a27054a 0x19ac220820b10be 0x52c7d78fcf05ee 0xdb42eb80cb0ce2) (w 0x42437284c7016a 0xca44544007878e 0xdb400388691196 0x42405a8051098e))) (q (q (w 0xca419e4007878e 0x3ebc2eb814b10d2 0x82e2638fcf0dca 0x180c105861910e1) (w 0x2d417b8051000e 0xf1c06586710212 0xb543358044800f 0x52c7d78fcf000e)) (q (w 0x19c426381090dca 0xf1c2eb80cb0976 0x11242a58b82800f 0x35ac1f183ef09ca) (w 0x19ac1fe90a12046 0x14406584c70a0a 0x1c29583c702da 0x32c25d840080a3)))) (q (q (q (w 0x21c205ac585000e 0x2d427283e320ee 0x1c06584c700a2 0x34c88740078c32) (w 0xf8c70d89bb0216 0x32c850907707fa 0x1e00380d680a3 0x26ec09d83e3230d)) (q (w 0x3fea05ace1b07fa 0x177464240d7800e 0x4262a88f730296 0x96c66e862d1f59) (w 0x14442b414b8dca 0x5b664b8e9680a3 0x226a105c0072379 0x82a152c8fb0c3a))) (q (q (w 0x2d245c2405180a2 0x2adc1db8eea8563 0x2e14322822f033a 0xca632d82af0d36) (w 0x29840bf834907b9 0x11b42348233033a 0x2c9432d83290c76 0x12ec06082af0d36)) (q (w 0x5fe06b80070196 0x11a422285ad0d75 0x25dc45f43298d36 0x421c775838b0236) (w 0xca4322411b84a2 0x1c06085010236 0x348c25d869b0e42 0x2c943238fe501ae))))) (q (q (q (q (w 0x1440658755055e 0x152c64b411b8b5e 0x1142c282d50d76 0x4243728fcf1f5e) (w 0x131c060811b054a 0x1c06584bb0ce2 0x1ed208dc0d70bea 0x1b947bd8cdd06ae)) (q (w 0x8fc7ca8fc884a3 0x944381862f0476 0x1fdc41586a9064e 0x17dc81687c30fde) (w 0x1b947d7816d1192 0x5b626381091f9e 0x3f2405c80bd0169 0xff441f88748173))) (q (q (w 0x26ec06e914b1c36 0x3f3c35485cf0bb2 0x1b9429c84c719a6 0x2e47978976817b) (w 0x1fbc418814b1f5a 0x131c7e781090f8a 0x2f43728fd519a6 0x2e608485f50a72)) (q (w 0x349c87983e91375 0xc6489f40bd8226 0x1b7c41f8c990d5e 0x18b41208f7a8297) (w 0x52c4588a091c4a 0x10409e88a10322 0x3d0c01e80d301be 0x2f470d80b507fa)))) (q (q (q (w 0x1f143cd87fb094a 0x3f3c66980b90882 0x19c426385af0212 0x35c2fa80cb0976) (w 0x2214105811b00a2 0x5b447d403d8182 0x19c4060811b007a 0x35c2fa80070196)) (q (w 0x9a4304403d80a2 0x10636b86bd14aa 0x16144ee8f9f1171 0x29440208d5b1ea2) (w 0x23f432b8749170a 0x14400380cb0976 0x469205ac0d7007a 0x356c7a8858513ba))) (q (q (w 0x195c3a48b850082 0x35c02880cb0976 0x350a05cc03d110e 0x16bc4608f9f20ca) (w 0x19c40848051098e 0xf44848cd30196 0x5fa05ac0b50182 0xa6a05ec0cb0eaa)) (q (w 0x234472388af0372 0x2d415381eb017a 0x32c0608ec31212 0xf402880d7000e) (w 0x1d2452840078172 0x35c05c80070cae 0x125a003c0cb0976 0x574056403d895a)))))) (q (q (q (q (q (w 0x20e47f3865480a3 0x8fc51640ada03e 0x112205ac3611ef6 0x393434384df07de) (w 0x1b9c29887088173 0x32e06088d6817b 0xc3206bc63b08dd 0x231208dc317158e)) (q (w 0x17ba0a5c8c3000e 0xcdc17e415d87ea 0x174c4b2416d8672 0x3ec81f417f8dba) (w 0x9060788daa8417 0x181c0e0841b05cd 0x372c68c85d30dba 0x17ec8a941c18da6))) (q (q (w 0x30400988d884a3 0xa966a0894c8537 0x3f3216ac29b11c9 0x11d44b442e788f2) (w 0x41ec119432788ee 0xc3c165919d13b6 0xcc62c68c6c8653 0xce621784631971)) (q (w 0x355219ec9fb1bb9 0x2fc460c436d8ae6 0x13542b18d2a8793 0x106e0c388528803) (w 0x32c2222c5ff12d9 0x17ec3b844638a46 0x45c7678bbf1c36 0x33ec8c281f6822f)))) (q (q (q (w 0x3f43638ae888db 0x11de01c8aa288df 0x20a252c74b1851 0x15ac6804083881a) (w 0x34047648f888953 0x14e67198cb68a63 0x9c72f456389be 0x3f636a80ff01fa)) (q (w 0xb1407d80eb22a9 0x49c2918de081ff 0x171e1628a028b5b 0x3a2e4c027001d) (w 0x3c942d6c5ad1daa 0x48c26d893a8bb3 0x102c21b45f78a42 0x12460f584908bf7))) (q (q (w 0x379a301c289195d 0x162c2c384411756 0x3e40ad46059f42 0x18ee2c68da88c1f) (w 0x2fd2322c7491d71 0x316c5d546618312 0x111c2c1467f8c4a 0x9c50a45838886)) (q (w 0x1bd235dc6c31aca 0x18bc7b946e78f72 0x3dea37ac82f0882 0x167c72147019c22) (w 0x1c961ca876a8e07 0xe1a3acc6cb1a15 0x295451d4387881a 0x2cbc2de47b18466))))) (q (q (q (q (w 0x16dc22887048f6b 0x2146fd47c38aae 0xe443b547c5897e 0x126c2c585b68f8f) (w 0x111e2238ec08fef 0x33e21e4c51f0791 0x2b6462847fb822a 0xabc1bc86cf0f16)) (q (w 0x20064cd8ba48fff 0x10d2407cedd1229 0x2baa230c5e908c2 0x25f2192c873064a) (w 0x204636b86570ba6 0x239240dca8110e5 0x186c47148239cca 0xac625d82b0904b))) (q (q (w 0x2212417c45314d1 0x43466c483f8026 0x191c305890090a3 0x25b41fe81d303b2) (w 0x216e08a8a571dae 0x27b2066c5d30199 0xc6c29e48898e9e 0x3102445c6b10d72)) (q (w 0x1e040728bbf0722 0x740da87a30f42 0x223622d89368f03 0x2fb2065c0130195) (w 0x225e18b83771312 0x227648e8d251c49 0x232244fc3f30869 0x358a450c873018e)))) (q (q (q (w 0x51423748a7824e 0x37e20a2c6d5029a 0x3a0a6c2c50636 0x112237ce531a92) (w 0xf82022c58d1f9e 0x24e2454c3790ffe 0x9c40fc48ad81be 0x1a6c8868692915f)) (q (w 0x24be5548ba6923f 0x19440ee8be704cd 0x236a133c39904be 0x26a249bc0130182) (w 0x59637b85a502ca 0x1f5c06d8f4d073d 0xffc3e187ef1446 0x179c285869f099a))) (q (q (w 0xbfc0ee8f3b0a0e 0x300249dc2b9022a 0x9748c0494186b2 0x259617f82fd02da) (w 0x17844bec455199d 0x1394724909d0e16 0x112c555869f01c2 0x333a4c3c2b90aaa)) (q (w 0x29fc27580210bc2 0x9748b8498d92d6 0x266615c893505fe 0x26be1338f911339) (w 0x26ee36c85a51bb5 0x16b22b7c56f1325 0x102c21745ad99d2 0x1b546a58abe9327)))))))) (q (q (q (q (q (q (q (w 0x254c5ce82ea937b 0x24124a9c3791816 0xaf47ac4905926e 0x16402584309383) (w 0x278e2d08b5c93b7 0x125e203859f092d 0x2bcc5788fd70b99 0x12ec28f8755033a)) (q (w 0x27ce003887893db 0xdb24fac2ab1cad 0x14ec2e6436d8a4a 0x37c52f49f98b96) (w 0x23ac00388de93f7 0x28264f9887a9407 0x27b644189ed06da 0x286631183e31b9d))) (q (q (w 0x289e02580490615 0x2822034c0d300d1 0x28ee4418a299d7e 0x3062530ce3f0891) (w 0x147c0958ad11c7e 0x360c6fb4a658dc2 0x29a6370851f025a 0x28ec5348a65001d)) (q (w 0x11a475e4a3b93da 0x147c22184bb0cde 0x278e3aa89f513c6 0x1b1c007804b1bd1) (w 0x10344b38c9315a2 0x1d544fa8ac713c6 0x278e60f851f0976 0x23622b7c5250add)))) (q (q (q (w 0x281a532c8e5000e 0x278c5144a69863a 0x278e44189ed1476 0x31924f6c2e713c9) (w 0x28a6275882f0992 0x28ee0bc853f0301 0xde4400437b86f6 0xde63a883171856)) (q (w 0x25a2400c31d134d 0xb7a329c58f0ca6 0xd847bd823f847e 0x313c09590b694eb) (w 0x29e618b82c51342 0x1144253882d0c5d 0xf5c159884488a3 0x90c22885bd0306))) (q (q (w 0x34c1a68a451b4e 0x175c36983531836 0x220c4388c6b0e12 0xace2c786e5062e) (w 0x4ac4fe84250a2d 0x3c5638f1709b6 0x26841bb891314f2 0xb1418b8edd0dc2)) (q (w 0x3acc39082b30b0a 0x322c43c42b390e6 0x146c63f846e884b 0x1092237c6d509a6) (w 0x221443982b30aaa 0x35a46e081f68567 0xfea212ce0f001e 0x109466189db1bfa))))) (q (q (q (q (w 0x4a41888f210a46 0x82a253c2c50dc2 0x12ac2a041c5838a 0x148c21284a7081e) (w 0x1b8409483111e42 0xd3449181c5058a 0x3c845f68a3f1502 0xb1418b86e10252)) (q (w 0x314c44b41c58e42 0x82e3908edd0dca 0xd3648a8ba91279 0x215c0e280f70415) (w 0x82e44189e310e6 0x21c11181bf1409 0x3a62212c317055e 0x109483190070a96))) (q (q (w 0x215c0e2820b1dba 0x220c1dc82b3110a 0x1c8443982c513c6 0x82e2a58d00838b) (w 0x7164f181c510f9 0xf6459e8b491a61 0xeac3a58b47161a 0x220c0e28377110e)) (q (w 0x71643982c5062e 0x3034454817506f1 0x21cc18b81c50ea2 0x1ca45e641759106) (w 0x1bcc29686970c8e 0xe2c17b87170dc6 0x2b1c31c83a518a2 0x1d4418f41c58ea2)))) (q (q (q (w 0x37c62c8a5e8567 0xacc18bc87910ae 0xe9462883a91d16 0x1b340ba854b1106) (w 0x2b1c31c871b038a 0x20f20e2c8830ea2 0x12440f584231c8a 0x71418e8a1d123e)) (q (w 0x1d445638c510c72 0x2d4c1d483a51106 0x301c44041c58752 0xc7e009887a8567) (w 0x37aa1bccb9911c1 0x1a0c30343a5832a 0x5bc206871b0bc6 0x1a1406481f3025e))) (q (q (w 0xaac62887db0596 0x1b7c3a88b0307b2 0xc1c4ea851682df 0x355c527840d0c1a) (w 0x20045f585e30d62 0x1e5436f8e710ea2 0x5be1d2816f05a2 0x1d444008e71062d)) (q (w 0x5bc2bf854b074a 0x3c3c38d416f8d0a 0x8cc691863913ea 0x5be3a8816f18a2) (w 0x3a246ab89f50891 0x1b7c0b786bd0de6 0x7140ba89e30566 0x27a0b7c8830ea2)))))) (q (q (q (q (q (w 0x1a6418a804f097e 0x7bc69186c504fa 0x225436f8c770cb6 0x2004738816f0542) (w 0x13e0e288830ea2 0x13a04fc0cb11c5 0x155c7bf404f86fe 0x5be1aa871e8197)) (q (w 0x7164a39097084d 0x7be16d80d51805 0x33720f9d1310f61 0xd7c3dc42b38d42) (w 0xace15982da862f 0xcf21d2c3b1160d 0x104c305433d8976 0x307c4b344238cb2))) (q (q (w 0x109e0858b4a884b 0x124606089391109 0xf42253c5791cd1 0x439407243d18b0e) (w 0x182c22e84368af3 0x10c5da445d886a 0x36f452382dd0c0f 0xbea317c2b90726)) (q (w 0x181e15c82fd0c0e 0x291c08581d31949 0x26f443946839b7a 0x1a5e1b08e1e8d0b) (w 0x1a5a2ecc1950bb1 0x393a34bc0d901c2 0x2c5c59f47db89aa 0x20b608a887a9003)))) (q (q (q (w 0x20f62088b170869 0x1176024805508b9 0x225e46180c11189 0x2f0454c8c271449) (w 0x22a61c98c45128e 0x247e33185a71441 0x11224deceb70b99 0x2e9c49a49d58516)) (q (w 0x328a4fece2513b7 0xd745b34a1d855a 0xd8487e8706944b 0x25c64b887b2949f) (w 0x90252fc1970b95 0x38cc2fd4a798ae6 0x131c6ec45fb8892 0x1f1e1c687c694f7))) (q (q (w 0x111a540c57f1aa9 0xddc43944478db2 0x2f8c2d08cbe86ef 0xbb2358c6b10d5a) (w 0x21ca547c1c706ea 0x123c5104a979632 0x249e36c85a7124e 0x457a510c0f9141d)) (q (w 0x177474b4a9b9c92 0x2a8e2638faf0e0a 0x2a8c350825105fd 0x124408b8e1b003e) (w 0x21ca08bc55514f6 0x25cc4394251972a 0x2ace2f084ea92e7 0x2ade48a8e251d69))))) (q (q (q (q (w 0x1712402c5931009 0x2afe20085251c66 0x2a2a56cc4071ba5 0x37c35286a30bb6) (w 0x1a963808fac8bb7 0x2222082c10510e5 0x36b439c4701896e 0x3dc43948898cbe)) (q (w 0xb26164887281ef 0xf1412c82f51b99 0x153c2dc4ae18782 0xaec57c81ee95e3) (w 0x7be372834f06b2 0x28c215dc75106f9 0xdf6785891d0bfe 0xf1466e82372121))) (q (q (w 0x121a48ec35b1c22 0x312a3a6cbc30e9a 0xe044394af3824e 0x6e60dc88728703) (w 0x21ca176c2ed10e5 0x243c43942f185e2 0x24464888872921f 0x21ca177c2ef10e5)) (q (w 0xbcc439437586ea 0xbae175887285e7 0x21ca489c91310e5 0x3bc43941018202) (w 0x3ae075887281df 0x21ca079c0f310e5 0x1b3c43940fb81f6 0x1b5636a88728d9f)))) (q (q (q (w 0x21ca369c6d310e5 0xc6443941bf837e 0xc6e18d88728633 0x21ca162c2c510e5) (w 0xdbc43942c7858e 0xdc61b8887286df 0x21ca0e3c1c710e5 0xb4419941cb8396)) (q (w 0xcb6168832c8667 0x732195c2d10655 0xb440e841cd85a2 0xe161c2887283a3) (w 0x21ca4a5c94b10e5 0x29bc43949df93be 0x2a0e541887294df 0x21ca520ca4110e5))) (q (q (w 0x2c8c4394b03961e 0x28ae51588729617 0x21ca587cb4310e5 0x2ba44394b119672) (w 0x2c5e599887295d3 0x21ca58ccb1d10e5 0x2dd44394b1d9642 0x1cfe39f8872963f)) (q (w 0x21ca590cc0d10e5 0x30444394b23979e 0x2cbe5ef8872964b 0x21ca599cccb10e5) (w 0x2e5c4394b3598c6 0x2cf665488729673 0x21ca575caeb10e5 0x352c4394b3f9a6e))))))) (q (q (q (q (q (q (w 0x2d1e6a388729687 0x21ca068c0d110e5 0x37544394b499b8a 0x1dce3b9887296a7) (w 0x21ca5b4c2d11ac9 0x24fc4394b7396e6 0x2dd67038872927f 0x21ca5bbce0110e5)) (q (w 0x3aa443949b5936a 0x2e2e7518872970f 0x21ca5caced510e5 0x3b2c4394b979e42) (w 0x2e767d288729733 0x21ca5d2d00b10e5 0x40644394ad395a6 0x2ed688d88729753))) (q (q (w 0x21ca5dfc2d12135 0x422c4394bc3a112 0x2f5e8318872979f 0x21ca5efcf3310e5) (w 0x430c4394beba166 0x26ae4d5887297db 0x21ca4c4c98910e5 0x2bfc4394bf19c26)) (q (w 0x2eb65d6887295ff 0x21ca4d1c9a310e5 0x42644394bfba25a 0x248e49188729803) (w 0x21ca387c70f10e5 0x1e4439468f8d1e 0x1e56168879480f3 0x21ca603d03f10e5)))) (q (q (q (w 0x394c4394c0d9a1e 0x306e6b688729823 0x21ca4f7c9ef10e5 0x26944394c219976) (w 0x30a61688e02934b 0x21ca615cd0d10e5 0x33c439453d8a7a 0x150e2a18872819f)) (q (w 0x21ca063c0c710e5 0x704439411b8236 0x171e2e388728383 0x21ca168c2d10d75) (w 0x3f443940ff81fe 0x5360a6887281fb 0x21ca2d6c5ad10e5 0x222c439446f88de))) (q (q (w 0x5160a288728d77 0x21ca3ffc7ff10e5 0x254c43940cd819a 0x17662ec88729117) (w 0x3a7a439ca8f10e5 0x2a2a1f4c3e913e2 0x5c4a9c4e90d4e 0x4c400749f18032)) (q (w 0x444031413189ae 0x5762e9815c80c7 0x1ca448a847f1299 0x2e9c09d4a8f8dca) (w 0x3848a782de9883 0xbfc4b78f86989f 0x36c8bb4c538572 0x28dc1cb8c5298b3))))) (q (q (q (q (w 0x43c2629c1ab0352 0x1d1436c851f0d62 0x1ac655e8a5b04f2 0x348262ec9ab0e1d) (w 0x2e7418689130192 0x1b6c4d582c50632 0x31de28f8c9298c7 0xdbe163836f05e5)) (q (w 0x34fc71984df088d 0x35ba223c5a10b96 0x13459780cf0d86 0x136610842f0872) (w 0xc5a014c5270051 0x1b0c6ac40cf86ae 0xc5e20686dd0a1a 0x172e269851b17c5))) (q (q (w 0x3be2597c31b1221 0x2b3c7194c859aaa 0x2202567c51f1e72 0x2b344404c8b89be) (w 0x1122566c4d30a3e 0x10c2566cacd1916 0x103456780c31dda 0x25d435588811896)) (q (w 0x2b3425883ed0ade 0x346a218c4d30a3e 0x2b3e2078acd9982 0x1aac5678c850add) (w 0x12c41f684d312ea 0x145453544b18a3e 0x53a4bac40f0a3e 0x2d3424284310bea)))) (q (q (q (w 0x147c20789750092 0x147c6aa800f0962 0x15224bac0f10863 0x11242cd8ddb0192) (w 0x1aac356888f0862 0x147c258897509f2 0x3062218c57309a6 0x142a258c5650aea)) (q (w 0xbaa14fce0d053e 0x1cda2a4c0fb0712 0x159636c86f70b4a 0x21da4bacb371ce1) (w 0x221443e887507ee 0x31aa535c3950732 0x9d461d4acf818e 0x324e118800e9917))) (q (q (w 0x263264bc9ad0279 0xdea4c6ca7f1776 0xac04a437b845e 0xd742bf88e894ff) (w 0x3266621899c9777 0x3dca651c67b0bd9 0xf6221ec43d199e 0x10e2652c74b0542)) (q (w 0x1f1c85e4ca98a5a 0x32be0708607145a 0x2a7654e82470d25 0x298c1ae836b1c61) (w 0x99451b436b8aaa 0xb24177426584c2 0x32d607b815a9963 0x394265bc6f70891)))))) (q (q (q (q (q (w 0x363434c88490932 0x32ee07c8cf09973 0x37925ddcbbb1189 0x32f61f88daf19ce) (w 0x14a41f886d108c1 0x36bc67384d50d86 0x35ba230ccbb197a 0xfc403f802505a2)) (q (w 0x110c169841885a3 0x1d46cb84488887 0x13545b4800f16a2 0x13d41fc82410d86) (w 0x3aba120c3f10da2 0x11245b4800f0956 0x264a1fcc3f109ae 0x35ba4c9c4490956))) (q (q (w 0x15ac4c983f91df2 0x2da61f882410afa 0x15ac5b482d11951 0x3a120c3f10482) (w 0x1f6c36189931802 0x1b440828a0f1ade 0x9061f882411842 0xb4642b81871089)) (q (w 0x112426a81050951 0x118416885bc8953 0x12fc23082d09327 0x13540348d0085a3) (w 0x264c16888570a96 0x11242308499097e 0x412034c4ab0966 0x152c680802f039a)))) (q (q (q (w 0x25ac55842d18b7a 0xd4c68083e101a6 0x29147bd8cdd0a96 0x264e6bc81a70dca) (w 0x23a443682e5117d 0x16344b588b496d3 0x60c68085bb01a6 0x2da452289930a96)) (q (w 0x1a24098860b041a 0x188c318868d0d02 0x38a45c981a7110e 0x2fac6bc90271b96) (w 0x146c23083f10da2 0x7ec12084210932 0x1c8476e413180d2 0xf844d6885e8843))) (q (q (w 0x126421085bb0306 0x3374344868d097e 0x188c7bd83530dca 0x32e47e78ab68843) (w 0x22d418e88c49327 0xb7435389930b1a 0x34c4b5842112c2 0x155c2a783611a02)) (q (w 0x29147bd8cdd0a96 0x90428d81fb08c2 0x1b94034867b034e 0x1a24340868d0c46) (w 0x213c53a80ca8843 0x16ec25c818701a6 0x3e0c2c68e6b0a96 0x29d24c9cf8d10f6))))) (q (q (q (q (w 0x15ac06584b901a6 0x218c4348f831cd6 0x17a42248f8d1326 0x146c23086d10842) (w 0x12ac25984bf0932 0x69c120813107e2 0x415a210c0690cf6 0x1d2c39e8c890d02)) (q (w 0x213c49d88468e7b 0x1cf42c285bb030e 0x41f424c83a7063a 0x1cf6368887b10ee) (w 0x82e84e80d30415 0x1cf44c9c35d1292 0xfc425f846110ae 0x69c120851b0262))) (q (q (w 0x108444380690cf6 0x264e1f889928e7b 0x269a105c20b05bd 0xd4c43b874b074e) (w 0xfc483e89930416 0x221c034867b034e 0x12a2105c73d0842 0x1ce44ee83a7065a)) (q (w 0x414680442188c2 0x1cf652288868953 0x21ba254c4a90a96 0x29142de8855030e) (w 0x3b5c0c3884690ab 0xae44d749a79972 0x21bc42e86e514ea 0x155c2d989a710d2)))) (q (q (q (w 0xc744d68960934f 0x25242dd89a705ee 0x340406988551dba 0x10842548fa30ad6) (w 0x14bc10e822303a6 0x188c34686810d12 0x28542f686bd0892 0x1264230820b22a2)) (q (w 0x10b425584b3097e 0xfc4034907d03f6 0x4c6120851b0262 0x2122105c41b10d9) (w 0x82c0098863030e 0x328c17085e88417 0xfc436886312062 0x12642de854b110a))) (q (q (w 0x12fc098820b00d2 0x21f423082410a36 0x149425984ab1ae2 0x149443e40698482) (w 0x1d489141318482 0x4562170c00f0417 0x12346448f35065a 0x106e32e820b0866)) (q (w 0x1086157874b19e5 0x32221e9c3d30619 0x12418a442d8b0a 0xb8a254c4330096) (w 0x26c2171c6bd0dee 0x71c2f6452f80ae 0x17fc50d41c78c6a 0x3b5c52b896d05ce))))))))) (q (q (q (q (q (q (q (q (w 0x29141cc85570a9e 0x1a2608a858d1e82 0x19c4344885b1135 0x1a362c686310c46) (w 0x340406982dd0209 0x1140d382f9098a 0x46ec30c8d79053e 0x152c2ab854f122a)) (q (w 0x1a344368859148a 0x18c431181310b1a 0x25ac08242f988c2 0x11c46b88d0101a6) (w 0x175c7818a1b034e 0x1a36120851b0ce2 0x25a448a83990c32 0x1ae46ab8d7090ab))) (q (q (w 0x239478185d305a2 0x18d431981310bae 0x16cc30c82410a36 0x155c2a788550b62) (w 0x23a44488a450a96 0x4c4120851b05f2 0xb4631886330c46 0xae405a8fa3135d)) (q (w 0x29142a785570dca 0x16c608289de85f3 0x32742d98aa913f9 0x194c34648558b1e) (w 0xbe442a8ab712d2 0x3dec1a985b1016a 0x29142a585570a9e 0x146c230886311d2)))) (q (q (q (w 0x18cc31181310482 0x215a168c2d10c62 0x188c33884610d12 0x240217cc13105a2) (w 0x3b5c52b896d0bfe 0xbe4436811505ca 0x118431882d10b1a 0x11140b842d18262)) (q (w 0x163408a8ed714ae 0x23a46d08bba85cb 0x111606d82e485f3 0x7ec17c801310da) (w 0x239478a8cd885f3 0x16c615c80db05ca 0x13347c887c3156d 0x16c443188690b1a))) (q (q (w 0x2d47c686a90176 0x340416c82f90dca 0x328c15c896b01a6 0x90428d846103f6) (w 0x1b0c6e5813100d2 0x69c36885e90b9e 0x2ee1f882d10bda 0x116c4b681d90c79)) (q (w 0x45476b8a5705ca 0x186447242e58b1a 0x35417282f99122 0xae44b591bb01b6) (w 0x372c09882410a36 0xb442f681a70da2 0xb9623080bb07e2 0xf444b681d72019))))) (q (q (q (q (w 0x1b9470687c314ae 0x4542c686191202 0x12e20ebc01310e2 0x363c74c854b020a) (w 0x4c2c681d710da 0x372c05d82e505f2 0xfc436882d10bd2 0x4c4120851b08c2)) (q (w 0x350c2d985028177 0x3b5c17f86a72076 0x2f3c36441d7822a 0x11246df86e30a76) (w 0x75c81d870510be 0x9a4138854b094a 0x41346b8853103a6 0x2b0481388110dae))) (q (q (w 0x69c44386231ab2 0xb4c6e58a89110a 0x1b442c085d31af2 0x2ec098806907e2) (w 0xb46009846105ee 0x37b434884930ad1 0x18c466490430e86 0x1adc63e42e587e2)) (q (w 0x146c168887a8a07 0x37d433d42d18482 0x146c43d4531834e 0x45464b45698482) (w 0x1f1402e85b190ae 0x1ce4672874b0866 0x90428d84610a06 0x174c35e86b70ad2)))) (q (q (q (w 0xfc403482d10416 0x2142d8463d8cba 0x41f41d3846100ba 0x16c62b483f105a2) (w 0x10cc10e868b218d 0x82c31e88af0b62 0xbdc03482410a36 0x174c35e86b705a2)) (q (w 0x215a105c3f10bda 0xabc10e45b1905a 0x4ec6a6887700ba 0x15ac25c463d81a6) (w 0x22140eb81d30c7a 0x82c22485b110ae 0x1a48a285ed0c46 0x4c416885690026))) (q (q (w 0xfc423082410a36 0x21dc216893a83af 0x1adc44288810a62 0x2a6a105c67b0ba6) (w 0xae40d382d90a62 0x82c42b442d8cf6 0x2ec098846103ae 0x4c16883f120fa)) (q (w 0x2ec44341d78ad2 0x13541fc41d783ae 0xd6c6cd8fdc8417 0x10b44808cd903be) (w 0x74c8268d010a96 0x2a8416c825d066e 0x34c06a80db1e76 0x221c0d3801312d6)))))) (q (q (q (q (q (w 0x19ec10582b90176 0x2d441688b7f142a 0x15a408a86d103ae 0x34042b586fc87f3) (w 0x217c06982af0e96 0xfe4436853112d6 0x69c443867b0416 0x75c50a8b5116fe)) (q (w 0x2ec16885690026 0x17b205dc4610da2 0x264c1ae81a715c6 0x21b4276854b07e2) (w 0x90428d88630026 0x108437e41d788c2 0x1184390856b0e96 0x60c1a642d1855e))) (q (q (w 0xb44437858d0b72 0x75c42f8961055e 0x1184431801310da 0x2ec09882410a36) (w 0x21ea0ebc1fb0a96 0x188c34a86471cd6 0x221c44282af148a 0x4c403482410a36)) (q (w 0x10846e38e3885a3 0xabc2a582d10e96 0xb443188da085a3 0x27dc21942d180d2) (w 0x1a6c3488215053a 0x264c45842158eb6 0x84c186434d917e 0x19742f842139eee)))) (q (q (q (w 0x27742b582130d2a 0x1b140d38215069a 0x17a46e585ed0d6e 0x2ec03485250da2) (w 0x15fc1f8907d09da 0x2212109c24105a2 0x152c10ac6e30e0a 0x2abc1708e3887f3)) (q (w 0xd341fc85e50da2 0x70c05d84ed034e 0xb4410986230c66 0xfc412080690afe) (w 0x23a46bf88ce85c3 0x1b6c4438a4507f3 0x2ec28d834d05c2 0x75c12084ed0a96))) (q (q (w 0x188c16881310afe 0x16e2170c1a70426 0x21479a8585135a 0x15ac224841b0cba) (w 0x16e21a6c6bd0a96 0x146c1a68edd17aa 0x41d4458434d8a96 0x35e450a834d117e)) (q (w 0x188c31982e122a2 0x75c168857f0426 0x90423083f120fa 0x152c05d813100d2) (w 0x1ce43a5887683af 0x27742b584490cba 0x291483a88870d7a 0x18d443a88850a96))))) (q (q (q (q (w 0x40c450a85ed0c46 0x2ec1f89151228a 0x1d6c56383d28427 0x1a4435b86c51a62) (w 0x4182168c5e90d2a 0x102424782d10c46 0x9c21980090da2 0x75c03483f1039a)) (q (w 0x149410988870a96 0xc3a168ce3b0482 0x1d0419986c11592 0x1124247848d1d02) (w 0xb444ee86db0ad6 0x2401384330886 0x146c1f886d1039a 0x84c120846100d2))) (q (q (w 0xccc68e42d183ae 0x21ea170c74b0e5e 0x3a1a6c38b1e16 0xc541ea80491c3a) (w 0x1d6c219834d1a3a 0x1b14170888713ee 0x17a434d86470d6e 0x914783824b08da)) (q (w 0x8b454486350392 0x146c1f886d105a2 0x118409880690a4a 0x75c1098c290482) (w 0x72605d88750afe 0x4c2c68eb3117d 0x118445a885d1182 0x152c05d81310a36)))) (q (q (q (w 0x25a20ebc1c90482 0x188c34886471dba 0x21b2109c54b148a 0x221c2a5821307f2) (w 0x75c0ba831f0eb6 0x149428d867108c2 0x724120813100d2 0x1b4410a8c1a83af)) (q (w 0x72412084ed0a96 0x188c03481d705ca 0xd4c38588848427 0x5d410985e5164a) (w 0x1a417284f316ea 0x9042a581c903ae 0x188c36884610ce2 0x16e42c285028427))) (q (q (w 0x15ac2248e2d0cba 0x17a42a588770afa 0x71c4ee86d10426 0x19c40ba846107e2) (w 0x21d40eb81310392 0x2ec43a41c98176 0x339432e85028177 0x3c1c170869a83af)) (q (w 0x17a42f686c5048a 0x8b483e8a890c6a 0x1a423083f10da2 0x12a2109c0bb0db6) (w 0x14c21942158a5e 0xa740f1807504fa 0x285411981cd0cbe 0xfc410a86c50596))))))) (q (q (q (q (q (q (w 0x84c4ee86db00d2 0x31418a40538176 0x1b440e68329041a 0x2ec10989dd0db6) (w 0x90428d805316c2 0x75c20c40c588c2 0x7dc3a58cc683af 0x75c21982110666)) (q (w 0x1af4362919d062a 0x14c5b080c5142a 0x90428d846107e2 0x84c4ee86db00d2) (w 0x75c21940538176 0x240178025142a 0x90428d83f100a6 0x2ec10989dd00d2))) (q (q (w 0x14c2e981f280a7 0x13bc05d86d10426 0x2e8c16e40538482 0x28540178ef8818b) (w 0x264c53488c483af 0x10cc1fe80c511d2 0x7340eb81e900ea 0xbc44386310c6a)) (q (w 0x1b4450a85e9034e 0x2ec098806907e2 0x146c02984ef01a6 0xe2c40740c58482) (w 0x23a4078800f042a 0x1b1435b80bb00d2 0x4c44438373005e 0x69c120851b00a6)))) (q (q (q (w 0x3142f281c907e2 0x3c1c19781cc83af 0x24cc323838b0216 0x75c2c687270e56) (w 0x2ec03482dd0d42 0xbc0d380c501a6 0xbe0988053110e 0xe2c563880f11a1)) (q (w 0x75c10a8ef883af 0x18d408188851292 0x1b1401790310bda 0x34c02980c50d6e) (w 0x1a4120851b07e2 0xbe2017c0bb0262 0x123c79a88871462 0x9c21983fd19ca))) (q (q (w 0x70c31a8d570012 0x1afc2628d710416 0x28542f48b510d72 0x1b4401784b91a02) (w 0x1a4120851b07e2 0xbe05d81c90262 0x10cc03780950349 0x135c6b8800f0816)) (q (w 0x34046158b511802 0x149423086d10972 0xfc40e381c900d2 0x2ec017867102ea) (w 0xbe01781050482 0x14e3888ff91455 0x398c5b980f3001d 0x1be25d8e3480d3))))) (q (q (q (q (w 0xf0205dc02f1129 0x1d246b040c58d4a 0x141c08a839a81e7 0x286c05684cd0fb2) (w 0x8ec6228c98815b 0x44141e285570a9e 0xd7449e8cdd0312 0x162457841318dca)) (q (w 0x71e1328728834b 0x6020e4ce330b85 0x28b20c0c08b0202 0x11d437a41d7846e) (w 0x37c7f889fa83e7 0xf8c0d389528417 0x83606f85e90bd6 0x1122108ca9109d5))) (q (q (w 0x37c30342138826 0x8b63288976842b 0x5b418081db17ed 0x10c49a416d8222) (w 0x39246574043946e 0x76e1ae8a630572 0x28ba11bc6a11c91 0x1394273844d01ba)) (q (w 0x13ac2268b268477 0x99653682f28483 0x9f600783f51b71 0xd7483a909f1c61) (w 0x222451c42d18aaa 0x11242598637139a 0xb9607083e885c3 0x3b4c48b858b022d)))) (q (q (q (w 0x72208bc3c70922 0x147c2d08745006a 0x7262ba89ca806b 0x94a179c16b10f5) (w 0x27ac18f42f993d6 0x312438b42f985f2 0x6fc17543299626 0x2dc6f9432fa0fe)) (q (w 0x1c62002c2b9000a 0x71a199c71717a2 0x1db40e241c78732 0x26ac186434d80ce) (w 0xc321b9c2c50db6 0x164c23e43838706 0x18021cdc3270c9e 0x2fb443843d38a3e))) (q (q (w 0xfa67ec881487ab 0x30d459882cf02c5 0xe4c12d4163874e 0x4340888760859f) (w 0x3d1c01d8b4a87f3 0x1e743d383f91542 0x2d4634441ba222 0x329c45944218732)) (q (w 0x237c06088ea885b 0x22cc00388b48867 0x10340584443916e 0x113615c841a8163) (w 0x3140678c0518e9 0x32840d287ef0882 0x222a062c6e50316 0x21c2236c6cf166a)))))) (q (q (q (q (q (w 0xddc17542238446 0x1b3c59b82ee88fb 0x417c2348c0a891f 0xbba234c6cf166e) (w 0x21c2254c6af0d8a 0xa841f044d58cf6 0x40e42ec42a18eaa 0x370444044d78a46)) (q (w 0xddc60344ed801e 0x370400744ef81ee 0x3ac16482f089e7 0xf8c31185ec8a5f) (w 0x21ea298ca870e16 0xb1c4e444d789ae 0x13bc5eb83e107b6 0x32c21f0d039032a))) (q (q (w 0x4a45cb44ef81d6 0x15d64d485128ad3 0xd422d8c5851861 0x741044351858e) (w 0x176653d83c68b87 0x179635686c105dd 0xcbc0b18e75001d 0xc940a78cf70372)) (q (w 0x301c2548989032a 0x58e81c82ef0da6 0x5e448c82a914fd 0x1cc4103854507ae) (w 0x9341bd42079a5a 0x6541038741074e 0x17944c484d70a02 0xb1c6038ad32072)))) (q (q (q (w 0x4042103c1630592 0xb1c81c823304de 0x4042126c20702c6 0x301c81c824d048a) (w 0x2724397916c849b 0xb1c103824d075a 0x58e603903902c6 0x2d8c2358a1d0129)) (q (w 0x8bc5a981790056 0x40e41f08d2d168e 0x1d5a015c195180e 0x21e2015c02b02c6) (w 0x40e401580c11b62 0x27cc26b402b89ae 0xf5a103c527012b 0x1b4c5ed81cf168a))) (q (q (w 0x1cfc00782ef0242 0x340c0ad8155004e 0x301c26b85012072 0x81c01581a102c6) (w 0x303404a42078056 0x3b6404a424da072 0x934164800f00e2 0x40e40158207065e)) (q (w 0x340c2e4815a8057 0xe2c7d983d6812b 0xabc61b8879122a 0x135c2808edd2072) (w 0x81e0b1802b10fa 0x2f5c5ed8b411eb5 0x140481c8c51058e 0x40e47d98d9109ae))))) (q (q (q (q (w 0x228c684426f8dca 0x248c29486c7152e 0x81c13788790daa 0x21f476e8c072072) (w 0x135c28081630056 0x19c40ba8163110e 0x24fc43c42078056 0xedc3b48b050652)) (q (w 0x123c1ec86c7058e 0x1b3c3a887ff1642 0x135c1038885078e 0x58c60390390bca) (w 0xb1c12641638056 0x58c0d087551a5a 0xddc81c8c070056 0x2ee05d894e8057))) (q (q (w 0x21c2015c0f70055 0xb1420b407180e2 0x81e23088b882c7 0x21c2014c0f90051) (w 0x281c438421f843e 0x16ac35e8e84849b 0xcdc62b426f8b4e 0xc9632d8dba8553)) (q (w 0x1ee2194c9c70891 0xf041e2838f0512 0x1d32197c9471ed6 0x11fc4f2437b8a42) (w 0x1a84549892d071f 0xf1653590f6876f 0x10c083c01d020d 0x78c1c143e1926a)))) (q (q (q (w 0x2c7c12880251456 0x6fc18c82c50d9e 0xc340f18a82804b 0x2a3a1c1c319058a) (w 0x24f420bc5510ab2 0x21f44438885000e 0x22c03b80a888d7 0x4940908273001e)) (q (w 0x2c3c1c18af5061a 0xb141c08a8313ba 0x3fea03bc31b0db6 0xb1403b82ef0da6) (w 0x38b407b88450636 0x28ea03bc1830316 0x8bc1c0808d1c3a 0x123e2928a78811b))) (q (q (w 0xe0a03cc079001d 0x15240a891190612 0xb1407d81bf00f6 0x12a618d86db0306) (w 0x4845ce80eb1355 0x27bc36d84a9001e 0x149c50444a990ae 0x7dc02c8ae71956)) (q (w 0xc6c36d8b971752 0x2e6430a887e89af 0x135c0928121001e 0x12a4438887d1102) (w 0x1de0c1807710ae 0x26ac0f4890f1759 0xc645ce8311161e 0x12a636d82c50b02)))))))) (q (q (q (q (q (q (q (w 0x41459981e306e5 0x160418c800710f2 0xf4a1b9c2c510f6 0x199c24b43d38b42) (w 0xad4011409b8136 0x5e43a08c630142 0x3cc04d8a8314aa 0xf4c2b38fd9095e)) (q (w 0x404045808d13ba 0x1684095812d001e 0x21f436d864106e6 0x60c03b81890952) (w 0x31c59640238772 0x3ffa03bc8710046 0x5e42f28ce1045e 0xe945f88a8316c6))) (q (q (w 0x1b6c162831b01ee 0x12dc06b409b818e 0x210423385770126 0xebc39b838119c2) (w 0x184458d86bd13ba 0x26c097805500ae 0x1dc32b818f0e92 0x15e01186db0306)) (q (w 0x277459f81b91bad 0x15c18c870f1356 0x246417540578046 0xc141d889dd1506) (w 0x38745b182ea80ef 0x31c16283a51506 0x1d02049c0c318ba 0x1ab47ec86630b46)))) (q (q (q (w 0x182204dcb3d02fa 0x26b442b40a18a06 0x16742d18449011e 0x26c54186650142) (w 0x317403b8093060e 0x15c06181210192 0x1b6c0c183b9058a 0x9b202bc023018e)) (q (w 0x1d2459c8b030b82 0xb141d28d291506 0x1de0458c5d018e 0x14fc33186f90e81) (w 0x22c0c081791fb2 0x1bdc109834a811f 0x23c54186650e82 0x2344ee8077060e))) (q (q (w 0x3c32081010122 0x1684095812d10ae 0x60c1dc80570252 0x21f202bc0230db6) (w 0x23609480779c5a 0x14fa047c05700ed 0x3bdc0bc875f075e 0x179459c858316c6)) (q (w 0x31745418b3317e2 0x4845d280f7074a 0xee4162808f0636 0x23401180c70306) (w 0x31c8de405780ae 0x8c02b8bdf011b 0x15e715887c8047 0x55429385211411))))) (q (q (q (q (w 0x23e07b831b0306 0x4a450281451411 0x2822047c31b011e 0x56c29381510252) (w 0xc6c07b8183011e 0x15c03c91bc811f 0x494090800f1732 0xc6c7204079811e)) (q (w 0x23c0c180f700ae 0x26842c0407980f2 0x36c4007825309ba 0xb144428bfb1482) (w 0x457468f8f84811f 0x11fc32887b70a2e 0x25dc68983350b0a 0x2c441c583b5122a))) (q (q (w 0x4b456e88811222 0xee4162803709ba 0x7da01bc8870dca 0x136c3b9408d811a) (w 0x234489800f01de 0x236003887b0b8e 0x4ac00781011b91 0xee41da8349011a)) (q (w 0x1c43d86410306 0x1bfc2d7846b06a6 0x1e442b808f0716 0x2c0c054408d8046) (w 0x9ac095800f0116 0xd4c0468b1104ee 0x16bc0c1838b08d6 0x21ec01b86ff0c82)))) (q (q (q (w 0x1e442b808f000e 0x2c1c7fd408b8046 0x2a0c48991bc811b 0x3c0808b17011a) (w 0xdc04589110256 0x23c162800710f6 0xde011807910ae 0x2ccc58383830175)) (q (w 0x1b5408282c505de 0x2012045c03710f2 0xe2c48a808d8b22 0x24f47bd84590116) (w 0x2cec177887b06a6 0xdc43c86d5020a 0x221c04785af058a 0x149427c40238046))) (q (q (w 0x1c43c8573020a 0x1aac35c86e110f6 0x62442540238046 0x62c43240379086) (w 0x8c03b408b830a 0x31c440402380f2 0x1e64388619237a 0x1652011c0230632)) (q (w 0x10c443c408f9a82 0x175451a82328123 0x28ac5378bed0372 0x4ac26d8b1117be) (w 0xc644d08025001e 0x5ac43d86e100f2 0x9616288850d9e 0x2f8203cc74f0391)))))) (q (q (q (q (q (w 0x4c5ab40938de2 0x1b2c4ae409b916a 0x310c0d28c828143 0x2ee01588568153) (w 0xda064c31b02c5 0x22b41e340378116 0x35e01586ba8117 0x2b62077c6d7123d)) (q (w 0x1b4c43941018a46 0x5162d38316825f 0x32920b1c51f088d 0x31b41e3417d875a) (w 0x62e7d783c68303 0x3fa08dc2c50235 0x148c2d640ff8636 0x7265f983c6834b))) (q (q (w 0xf1a109c4311ae5 0xd7415941098212 0x9ae3729104845f 0x14a136c7431539) (w 0xffc1cd40538e26 0xace003854c84ef 0x27c20d5c1ab0f1d 0xa8c43842b581ba)) (q (w 0xa9e15388708547 0x21c20ddc1bb10e1 0xa6443841b98372 0xab615688708533) (w 0x21c2157c2af10e1 0x41fc4384305863a 0xa7614e8870860f 0x21c2042c08510e1)))) (q (q (q (w 0x1ec4384087810e 0x1d603a887080f7 0x21c20dfc1bf10e1 0xc6443843178642) (w 0x78e0f188708633 0x21c20f2c1e510e1 0x7b443841e783ce 0x7ae0f5887083db)) (q (w 0x21c20dec1bd10e1 0x1fc43841c38386 0x85e10b887080ff 0x21c20f4c1e910e1) (w 0x86c438431d8712 0x86610c88708437 0x21c2110c22110e1 0x7ec0fa421d843a))) (q (q (w 0x7de0fd81f683eb 0x7320e7c1fb039d 0x7ec19541cd83f6 0xc8655183c683f7) (w 0xcae1e18b4f0781 0xcd628f8e33085d 0x17ba1a5c6232075 0x18321b9c6d309aa)) (q (w 0x21c21a438183d6 0x3a1c4c5230707 0x2b1c75d439b83d2 0x2d5418643a5832a) (w 0x263c5c743ad8db6 0x9c613881f4875f 0x2b521c0c6df0701 0xc141ef43b583c6))))) (q (q (q (q (w 0x29d488543d3855e 0xce6028032888f 0xc0415f8261076d 0x2f43da42bf85fa) (w 0x2ae205ec5bd08ea 0x2b21dbcc5b148a 0x295c3e18c3108f6 0x363c7a0863b1cd6)) (q (w 0xafa233c6e50b1a 0x1b941c9892d1faa 0x4ec00b82dc857f 0x85c1a3446b81b6) (w 0x1ec1a34027804e 0xc141264217862e 0x11ee3538fca868f 0x125e274845307d5))) (q (q (w 0x87a254c0870441 0x307a257c317010e 0x12ec63b44b780fe 0xde01b813e89af) (w 0x87c70c81bb158d 0x30b43b644f9860a 0x107428845039a3e 0xc1c1ec441d8a2e)) (q (w 0xa9c14e82328a23 0x1e7400181b48a7f 0xd6c3b7876b023a 0xb6c16e909706aa) (w 0xbec10a82fd03be 0x155483a411d8572 0x15160f48cfe85fb 0x5540a981fb010d)))) (q (q (q (w 0x70c1fa911682a7 0x153604384368a93 0x2c322c0c74312a1 0xc322c1c1eb060a) (w 0x41423e459d860a 0x350c2fe8aa088fb 0x21822d1c6a3022a 0xb522d6c86d0026)) (q (w 0x25fa2e0c5010f2a 0xc2c188838b0d8a 0x1b7c0f5810f0216 0x2dc4038800e821f) (w 0x17a600e81b48b93 0x1fd22f8c1bb0431 0x174c13a848b1002 0x122e20686dd1876))) (q (q (w 0x3c29d80c309ed 0x12ac03a807f0892 0x30e21784350966 0x592217ce3b1aa9) (w 0x172c217828b0ad6 0x26dc1d881f682cb 0x3c6e082cd1d4a 0x55c03e808700e6)) (q (w 0xa2c19444b38252 0xe2c3af4145828a 0x5360df814c8653 0x3ec0a086c70ae9) (w 0x13be27782eb05da 0x14ee09281e91bdd 0x15ae2e981c31549 0x7322bac40d113d))))))) (q (q (q (w 0xb2c27c45fd9132 0xa8c14c81d10466 0x7460f58221043e 0x4a404081eb13d1) (w 0x26a42a24081862e 0x15161f78ade89f3 0xbaa306cf4f16e1 0x85a308c0fb037e)) (q (w 0x1c468b421783d6 0x87a30ac15502b2 0x88231ec22322ae 0x190618583111492) (w 0xb2c18581e30465 0x88a165cb6b13ba 0x13545bb4653854e 0x19ee0f582208ccf))) (q (q (w 0x17c2344c2cd201d 0x1ec400782a300f6 0x1acc36286c7059a 0x263c2c1853b03d6) (w 0x8400f896a8a77 0x359c7d18bf88be3 0xd640d5468b8c4a 0x2ca0d5c96b16ce)) (q (w 0x11e4283468d86b2 0x19942f944798a12 0x1b5c29d858303d6 0x17ce09086888a77) (w 0x3e3a161c6db0585 0xa261448c7320ce 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,252559415088166876883751968787),(3,15100207189),(9,16980287575),(17,100609676443681),(18,12281937972),(19,64986515060305552884154408),(20,1099002018432221337),(21,12953264180),(23,16175112405),(24,8412688191692588884104),(25,314473646348316744244521140240),(26,1148557008301686999),(27,67705454357171723634376712),(30,72846562295392469364818062),(32,9408970011955728621740),(33,34088551882759),(34,314474552673922236670552981580),(38,8449581680390435274804),(39,1144053406526529648),(40,85233956170207278378991634),(41,76473450416678704055296052),(43,123154966519841),(45,999917325045055623),(47,144128933447737351),(49,247720521171632135),(51,238713322386694149),(52,1031442526463115316),(55,1085491220154327200),(56,84121834545192),(58,9195020328),(59,123155503390753),(60,1139543211977056444),(61,84121834528808),(63,9195003944),(64,1040449723704746024),(65,1040449725382467729),(66,9731907624),(67,10268778536),(69,436896998315434009),(70,38386936975519726260879436),(71,105784551419031454325784596),(72,15101255764),(73,9445881522748867059900),(74,65288783404191010264350866),(75,1216014784571498502),(76,1842001386330562566),(77,139102583701558),(79,139103523487844),(80,1139543212245663940),(84,21104030036372685446239567487525290016),(85,14905541230836763238432),(86,11601918239147480104742537701976965884848447537177),(87,292766964148019217),(88,1148544913673740498),(89,32989308690452),(90,572025875844210733),(92,1085494519159070935),(93,12952436760),(94,37782510959200007860224032),(96,16979255381),(97,596754504519949623505829683240),(98,4686035998007196393489),(99,127008962437172),(100,1040432129505288244),(101,314474553005990655443782287404),(102,1085494519158644788),(103,1842040971433844782),(104,968358592548855860),(107,7785350241959946649652),(115,3099287203109908037636),(117,84122639949876),(119,9445881522747994726607),(121,1148550411231813822),(123,10268876852),(125,84122639835188),(126,65289853400911828973822004),(127,9076694401206528942132),(128,968387732492722311),(130,14295408692),(131,3099219650765100589062),(132,61578758774869),(135,69822255308792517060386856),(139,240187571662421407520709214212),(141,9076667379610039926836),(142,140212952265871653763376019686322193367064),(151,8449478081654073696308),(152,4686035998006323879961),(162,9408879927867479736456),(165,1013427578131185728),(166,7859137218253643218984),(167,16108011748),(169,534848132125961283850170695733),(174,1099005318040682629),(176,722987208486467894123423760388),(177,1153061707440644256),(178,1148538315999994069),(179,9224371956933029675195),(181,2072663),(182,158475065629483205501621837831),(183,382841706414252057),(184,314467601055266492132563820548),(185,131956831944768),(186,106115153920052),(189,138554573111420),(190,9408924951217557668015),(191,127008962699430),(192,436900846740611104),(197,67076048461901),(199,1148550411634614491),(201,1148550411634352311),(204,7121298999747529801873),(207,77380144799411771630887057),(209,30830818381368988665061396),(210,968375085693083700),(213,309511305987302251089151295506),(220,95118829191208),(221,95118829854760),(222,125905692565544),(223,90718635196456),(224,596759038729724023150615117876),(225,125905155432488),(226,14905541204447678767136),(227,572024226576769071),(228,4685981957011966451797),(229,125905155432500),(230,774709854475821097),(231,1026915284114505769),(232,571997214042835696264117919784),(235,270246217769164845),(237,20771215902906637951035321897233743896),(241,100617059360808),(242,96218475716648),(243,127005338427432),(244,100616522227752),(245,127005875298344),(246,127004801294376),(247,314474553079579449162203340806),(248,29139474259987),(249,8275532637153315603952261388664876),(250,819750800901324841),(251,1035923583015108649),(253,864792845494951977),(254,2398355985748178935849),(259,959366786456518710),(261,4612176957519572533273),(262,73753182891143735751909401),(263,1085494518890586238),(264,604183958513105483256189067284),(265,9335137992516717559984),(266,3173222820734921252885),(267,69823399006939383589814312),(268,6789194543930004275240),(269,828759099600830504),(270,792724804889280552),(271,828753601908244520),(272,828759099600601128),(273,828759099466383400),(277,220455974060076),(278,572025879065509935),(279,563009331411722260),(280,1040455773166428295),(283,563017579560869933),(285,247615816471723975772302065689),(287,490925348289355796),(288,27808430162463454560198676),(291,12819341489),(294,8892199939422297325608),(296,9002857885867223064628),(297,16980295892),(301,4686036000755103023157),(303,30239925592079),(306,604171565252566992884712636468),(307,572013781216280623),(309,572025876515356719),(310,77078356160951922378768573),(311,9408924972110090723521),(312,860287595594170409),(314,9372026984762030350542),(315,572025879065714767),(317,2576175538829833489089161882615852),(318,69218973103234947191292038),(323,980482665629869768148489871384),(324,14905261975772955222054),(325,1148538315999994054),(326,14905478154053365456928),(332,106114751782952),(333,139103656788055),(334,132503030849576),(335,8522967770889374326806),(336,72846082535912671599255712),(337,106114751766568),(338,29017724939481407440912404),(339,132503030833192),(340,69826370838587),(342,106114751537192),(343,132504104607784),(344,1148550411634614465),(345,594280737699812431438016864277),(346,382835107062423557),(347,1099005318040944749),(349,1139543211641413805),(351,314474553042879642188718202902),(353,9408681751889541693606),(354,12282388532),(355,12550823988),(356,12013690932),(357,9408668240540165390376),(359,4686036000755102965813),(360,4612140935321771057205),(361,1099010815733571789),(362,139103657705574),(368,633902378470293669818220101838),(369,9408970015254935019726),(370,55531041890309),(371,69827377619015),(372,1824013929413140486),(373,846777896022474804),(374,9002857885867223318580),(375,9002857885867223187508),(376,9002839868169239298100),(377,2072790),(378,292763115857379348),(380,16980385985),(382,4612172460519162650677),(385,76473634987712128990503090),(386,106115288719400),(387,106115287646248),(389,855785096552431766),(393,382835107532316694),(395,101717107744808),(396,101717106917416),(397,101717107744820),(398,101715093651496),(399,16980295893),(400,36875632104527553310081093),(401,1085491220154163353),(402,1085494518219137190),(403,69827377635407),(404,631425591586592153365460287551),(405,2398355982997856133142),(406,864792845495762997),(407,15090008645184774283296),(408,4686035998007800537120),(409,633901773896676373164203671724),(410,1013429777355817156),(412,8412710711890688999622),(414,77380144799408471955210376),(415,391859900516605972),(418,38083524775852071021019158),(419,8892199938872541511720),(421,130300517253171),(422,314456416978594864540265103366),(423,563017031214342189),(424,9224227824150619832372),(435,4575067281746565644332),(436,4021840605965778468868),(437,8449171789044414685237),(438,15101239429),(439,1098981124422664244),(440,139100906020916),(441,1031448572635545640),(442,106115557072948),(443,12953559092),(444,139103255052384),(445,9408852905719422787737),(446,38387195238944507204976679),(448,1040455772025577512),(449,972886384317767720),(450,16980090932),(451,9408879927316113047702),(452,968382784690397224),(455,33854018585813373099032620),(461,824250550828695592),(462,1432213955031851062),(464,414377897445457925),(465,4648863265240792809516),(466,58337460022480483304964249),(467,140200686117036),(470,77380661366775036320866470),(471,9445881489758954397736),(474,869298644213620776),(475,309517654397570906560058212428),(482,4686031508153813434415),(483,8322211925),(484,8302034752147771941024),(486,8522967772538641825847),(487,1139543212245557412),(488,53332421566486),(489,77380144655278989154451496),(490,1031427681042202664),(496,25389729855899471699968021),(499,633901773564598946090261651632),(500,9224385468830550950035),(505,1040449725718372535),(507,139103321989303),(508,1751930493294796804),(512,125909182669013),(522,8191327264457945718919),(523,38388006891179600975142974),(525,2069053393272030506674848195092484),(526,9076798001593970106518),(527,797206957395509303),(528,14905541237433698803765),(529,1085494518219399334),(530,8523368657784919220356),(531,88861619117782906542817286),(534,9298113876332685008950),(535,118761551675525),(536,15101255893),(537,1144053407936053374),(542,309518863434052967383548919812),(544,224306412503116),(545,963886880704430134),(546,314466089639593440526574231573),(547,2576175524018721153735848651767828),(549,563017030140862524),(550,252569994295902161458660843524),(551,53332622811168),(552,33853944789822183766851600),(557,423386197420032007),(558,8523377665533124206727),(560,15369674905),(561,1040453574142926998),(563,314474553042879639991171342361),(564,1148557006959288372),(565,238718269719232517),(566,631425893670459576589214711860),(567,990910129817182260),(569,38386973832974677137629204),(571,47832446869511),(572,47834259382294),(573,30226281675577079130800132),(574,959372835851370548),(578,125908847091925),(579,9445881502405955821775),(581,76775645023141755679858834),(583,134155519828115),(584,53332153114644),(587,97926681156481205154250756),(593,508960090381033489),(594,9408924972109620846768),(595,9445872500154570506385),(596,828759099600740392),(599,824250002281013288),(600,1139534415615680711),(601,77076990962247539650404500),(603,968374535333158952),(604,1022438075987951764),(608,139104395829441),(609,8855446084306689687696),(613,210474894029341685010047090692),(616,14351972260597132320786),(618,125905154768936),(619,1085494518890553480),(622,8523364137141049639047),(623,127008694296791),(625,2576175541549510750351607013744722),(630,968358041517850726),(631,40878710313184537770268599524483342388),(633,1040449721691324548),(635,990910679573102740),(636,4381532844222993424825749030862888),(637,131956697727040),(638,125908847075475),(639,8522967772538641850423),(641,14942277077601376845828),(647,999917878962077846),(648,77378373754336014173110312),(650,123709488226454),(662,16175022289),(663,9002839860471919697972),(664,8449347444823514849340),(666,441403896880578610),(667,14757823148216879308818),(668,1013429777422925957),(669,9408879915220948164648),(670,609140250887782074881311670324),(671,132503634845736),(672,628947897159993720095716720790),(673,9335083949869669654580),(674,1085493418774864008),(675,1148538315932745878),(676,76171182104282706247458856),(678,972891882010124328),(686,1130530511204114494),(688,463922444504342535),(689,8523409190731657035909),(690,1153061708313092311),(692,9076766458802043297844),(693,1040457422299242536),(695,123709353992340),(698,8523368657785120546952),(700,48854727042712331440346837525182193668),(701,1884201),(704,1148557009375305911),(705,9408879915220948369448),(716,866596112242166784197556568142),(718,74356059205296692592427048),(721,3800475183379724541977),(724,69825095983126),(725,1148544913740849359),(726,684615318920396824),(728,122604069806135),(736,1139494275454263349),(737,1771072099552969424901),(739,7932928714642998607924),(740,534845714311215542738971820072),(741,140202162692303),(744,213861857525859),(748,53332153114692),(749,454917993894682649),(753,1153060608063275196),(754,1130506872912248884),(755,51682885181459),(756,10773348923201055662101),(758,129757741613220),(760,37936842579973),(761,1148524020133732499),(763,1148541614467260563),(765,8302016736649012117639),(766,628946386224030563605103943721),(768,1013431976714764433),(769,562985690569449504),(770,15053106176229332672544),(771,25995041347460474903658517),(773,130857387475110),(774,65289853400928323191906440),(775,7969952807728964640904),(776,6936804518167793008680),(778,7969822190145161576488),(791,314462765019847561098163421208),(797,572025878663061551),(798,69520023849405603923410984),(800,609122116668365387428021731368),(802,9408924968812025708757),(809,8892159400978202820648),(810,110621398517234025747955790),(816,4612122914325856264217),(819,8449437548705657290792),(820,8523364126693675565190),(821,4686036001306805198930),(823,633902075796053849198806286529),(828,1867879),(829,8523224525002375233576),(831,15053106176229601189969),(833,571995401465826033167269027893),(834,534855084593248318369779728436),(835,1085494519158989007),(837,311998673001197845845612339246),(838,68723436593172),(839,9445872508950931685428),(843,309510701745762383706624155669),(846,1966310),(856,9408979020254428274903),(871,16980549684),(873,16443547700),(874,16443416628),(883,33853944789815585354924076),(887,8214690355266556165292223898001429),(890,1010196855121254340687550840876),(896,9335137992517187469517),(897,8302003220901925413017),(902,103914653884478),(909,1153060608667254972),(911,382838957635182617),(914,14352138882237063446572),(921,116551789518869),(922,1103503968993730758),(926,139646366220380),(940,9335178527112722612397),(943,631425591586592153365460287678),(944,213856219611140),(945,572010484829167686),(946,216055242866692),(947,218254266122244),(949,213858904293420),(950,222652312633348),(952,3763487110844574400551),(955,3318025),(956,3285261),(957,3318031),(959,3252501),(960,16617114724940539780477124055878795285),(961,3350805),(963,3252503),(964,1153045214095073440),(965,1139543212245393585),(966,3350807),(969,3318043),(970,1139537709519003701),(972,3318049),(973,3350817),(975,3219749),(976,3252517),(978,3350821),(981,3252519),(982,125357211312192),(983,216057927548972),(984,631423173033954123608812273836),(985,217707194990636),(986,309514329667076999896604573728),(987,222105241501740),(988,224854020571180),(990,152460957053539787164830354272960368492548),(991,3285297),(993,563017030140936269),(995,1751935993403334700),(998,4575080794195117850668),(999,3187007),(1005,1098998720098902164),(1007,3219781),(1008,3252549),(1009,3318085),(1011,3252551),(1012,3285319),(1013,3318087),(1015,222657145061452),(1016,14647120165776485146642),(1017,217709342736460),(1019,508960090381541455),(1020,224307217989731),(1021,4685972942113311342617),(1022,3318097),(1025,3252585),(1029,3318109),(1033,3318111),(1036,51682885427219),(1037,106115557081140),(1038,1085494518890045575),(1039,117111210000518),(1040,414377898989232148),(1041,77078356138419077612617814),(1042,125358687789142),(1043,18135842856281024290144260),(1046,117651435364375),(1047,68727664648261),(1050,18135842856281025699545094),(1053,1085493419378417797),(1054,9076838540038333038727),(1055,14295203927),(1064,2089231806845254059076751081005060),(1092,633902378359595188228338614447),(1094,232759024621528839717696741380),(1095,1108009217821393103),(1097,1139543209829433444),(1099,1139528367697559616),(1102,314470925601283958557255327788),(1104,8523260553794293334068),(1106,1031448024491663508),(1107,8523368657784918974599),(1108,2576175530365655480172649411510297),(1109,17531453724441157293981700),(1110,4612122915425703338009),(1154,131949717749847),(1157,463924093772251215),(1158,131956831862838),(1159,101166680678452),(1162,69827377741886),(1163,51682885672982),(1165,563009333223923780),(1166,562985691106353184),(1168,382838957366747161),(1170,1966121),(1171,77380661434343326463181007),(1172,130857387319462),(1173,3210111805282712813593),(1174,572024230267854903),(1175,14646962521644095184919),(1176,67624126308374),(1178,34088551882774),(1179,139104327958615),(1180,563003285574426644),(1182,69827377725500),(1184,68725651234869),(1185,8744711522236567945300),(1186,633901773380059439514267467926),(1188,8449491560009778503700),(1189,8117540287063797211188),(1190,3542202753600629358668),(1194,119307280056404),(1195,119307280056406),(1196,391843407506776071),(1197,13429734148748914237484),(1199,977386682524008512),(1200,833201119059836952),(1201,68311392817365298125914152),(1202,37479061866044756433608726),(1203,1040450275608510614),(1204,69827377872990),(1205,30240126828564),(1207,571987392802971689),(1208,143617669242685874627529613333),(1209,833201118925619224),(1210,1139543212245393460),(1211,69827377872958),(1212,9445881522748867313852),(1213,1031448024155627655),(1214,4132561619850535206916),(1216,126459139850336),(1217,10805780544),(1218,7969822186296669438016),(1219,37783064370525569775231029),(1221,3172948079714691497988),(1222,309518863138878024112683712532),(1223,106115288473640),(1224,101715093749800),(1226,1966181),(1227,77078356133924276428005582),(1228,255033179546553311831286497284),(1229,9445872508951536042172),(1230,3320765255823988736044),(1231,77078245457959033134047404),(1233,1098981675520647220),(1234,959370087072161844),(1236,118210855846020),(1241,9445746393866840514580),(1242,990910129816936500),(1244,77077544251979760252846246),(1245,1148538315999994006),(1246,77380587521266241588805792),(1247,139103053717710),(1248,549493036447866899),(1249,1139529467276443796),(1250,131953609588777),(1251,118761014739080),(1255,118761551667347),(1256,131956697399320),(1257,571992890495336480),(1258,9408812373322709434566),(1259,100617327526020),(1260,1884273),(1261,14646994047942407692292),(1262,140200551833772),(1264,9297843613625530097688),(1265,123708011634800),(1266,33854018585804027250196524),(1267,69825498669118),(1270,2576175538527602074710204653879340),(1273,15101231191),(1274,1153054009516892333),(1276,9445746396066469249184),(1277,414377898519330841),(1279,139102718173331),(1280,1103486374659940518),(1281,1144038014773264510),(1282,100615582834820),(1284,15101247700),(1285,4538191810746502094868),(1286,74357940935342691024519315),(1287,118761551667348),(1288,571992890495352870),(1289,7969822190145161461893),(1291,74357940935341591244529842),(1292,125901396811813),(1293,33854018585810625662386222),(1295,123709488226487),(1296,118761551667353),(1297,31133160660864922755940356),(1298,562985691240636436),(1299,855785096552194183),(1300,170161456459304728462840461282468753145876),(1301,139100905914420),(1302,32989040255012),(1303,3689754181594427990020),(1305,139103590695117),(1306,76473634987712128386293907),(1307,34088551882790),(1308,16980091054),(1310,71939609662750368669941926),(1311,74356059178275094559817878),(1313,51682885673030),(1314,69827377856604),(1315,571992890495377446),(1317,1153054008711504025),(1318,8855464076159572877366),(1319,563017027187785773),(1320,1153054011731607725),(1321,9408974517204422500559),(1322,140204578291884),(1323,4685909891719534927897),(1324,97311141625888),(1325,1148557009174143191),(1326,67626139820052),(1327,9445746397715736690841),(1328,74357239914028594380767382),(1329,563000535318700052),(1330,1035951623716372582),(1331,83015275585556),(1335,9002857885867558862900),(1336,8523220012053610373207),(1337,9445872500154771898583),(1338,572025875709927444),(1339,382836208453320729),(1342,9408979022453518598337),(1344,139102718173317),(1345,12685000756),(1346,68725651431484),(1347,563000536661000252),(1349,382835108740366361),(1350,9445818460257039810735),(1351,38388006891177951707627582),(1354,1139543212379906212),(1356,247720521641435143),(1359,17593863946245),(1360,30240126844950),(1363,572025879736918108),(1364,247727118711201797),(1365,563000534983155732),(1366,126459139588160),(1368,8523260544995784310824),(1369,4021845122214286106644),(1370,1139529467276443801),(1371,314474552378742799696000426028),(1372,4649007398023202455628),(1373,14610384306913283522592),(1374,1148557008301646014),(1375,8449622217735689380000),(1376,1148550411634647175),(1377,1153054011731583152),(1378,139650863194285),(1379,106115691372716),(1381,562979093835259945),(1382,609131789255725618004038811783),(1383,127005874356265),(1384,972895730301067411),(1386,12953559214),(1387,10773348923201055662093),(1389,9445746381770670342318),(1392,222852783929048800919285923860),(1394,1085486271747956872),(1396,604180027954728311956192665652),(1397,9408924951217289035828),(1398,76775866424604137023193254),(1399,9445872500154570481824),(1401,1040449725718012039),(1403,972878685320454277),(1404,572025879736918076),(1405,9408979022454189777089),(1406,15053106167432971141196),(1407,1139511871801598004),(1408,132506654990502),(1409,846777894210412596),(1411,8523251547150365376687),(1412,950363987329343654),(1413,968391031027605556),(1415,9408668240540165390388),(1418,1035945576267300947),(1420,1022420481855488052),(1422,1022418281489924148),(1425,9002880406064718970932),(1427,27808430148951556166459412),(1428,9408852906269715513494),(1429,127008761372838),(1431,9076653868809882615860),(1433,959367887646474292),(1434,77078356160951919358443572),(1435,139101174472756),(1437,123709488275508),(1439,10000318516),(1441,73751743860435316169031732),(1444,1148557009375502388),(1446,1085491219751551112),(1452,8523395679932775022742),(1453,8892371098751481217159),(1454,9445881516150320717996),(1455,3468379737510098706453),(1456,963853893275656326),(1458,68725181653069),(1459,32989040254996),(1462,117108257235078),(1463,633902378470275642222282490038),(1464,65288783485255803556921476),(1468,139654084722814),(1469,131956697645110),(1470,138554573095036),(1472,77380144799411771899838671),(1473,9408924968811891458255),(1474,9408924972110761820336),(1475,1139543212245655604),(1476,9408979023553701093565),(1477,140754468692020),(1478,454896551270432809),(1480,105565935550637),(1482,65289927187891973176582196),(1483,9076622339214444511284),(1485,508960090381459488),(1487,9076766467046702309459),(1488,382843355748802580),(1490,139100503089204),(1491,1787959290313760772),(1492,9408663727593414115380),(1493,1837530776884428881),(1495,9445872508951536099516),(1496,8523364151436378431641),(1497,3173083187703512612868),(1498,628947897897719350260078379060),(1499,9445881514501254865094),(1500,2287643990609495269397),(1502,15089819488501457166344),(1503,8264825944947502260245),(1504,34088551653395),(1505,77380661434346623454306356),(1506,4021822604766240997454),(1507,53332421550148),(1508,572010485097603104),(1509,572017630178107414),(1510,106115690905654),(1513,391851654649405465),(1516,508960089911697440),(1518,122604070322238),(1521,1148536666665402575),(1522,1148557009375502524),(1523,69822679752751),(1524,4686035998007666155573),(1527,8892312547008456523912),(1528,828757999954894900),(1530,563003285440167968),(1531,2361457992901419450412),(1532,4648867771589467684908),(1533,139100570148916),(1534,1139531666433941652),(1535,563003834994483255),(1536,125909249073204),(1537,247606143699950350403966746630),(1538,69827176046639),(1540,69825296998447),(1543,4132476041012858945552),(1544,990910679572701236),(1545,1148557009375518913),(1546,1787975784867209222),(1547,127008492937429),(1548,119861197504711),(1550,1148557009375387855),(1551,118209782145156),(1553,68725651152941),(1554,68725651284027),(1555,382828510462550021),(1558,50583239294995),(1559,69826370822199),(1560,69825297080375),(1561,69825297129531),(1564,9408924972110560370878),(1565,130857387729111),(1566,1148550411634622679),(1567,103908211408928),(1568,14646962506250126950404),(1569,572024229395554336),(1570,572025876515348512),(1571,108312969494662),(1573,127008023158934),(1574,131956831617048),(1575,46733271146501),(1576,132504104681649),(1577,38385424153325907137044505),(1578,572024229395554366),(1580,238718270792998917),(1583,130306960736462),(1584,9408979022454189686972),(1586,33853944789827131569438764),(1587,33853944789827131770781740),(1589,1867817),(1590,563003286044188704),(1591,68725584339004),(1592,1148552611329007782),(1593,1819489987478298665),(1595,1040455223410819208),(1596,563009333559468052),(1597,77378373745326616365891759),(1599,972895731106373767),(1600,29319845718424221232062489),(1602,990910679572717702),(1603,140754468642868),(1604,9408947495606255362220),(1605,9372026980363983839438),(1606,572010484829118496),(1607,1148550411634450625),(1608,563003285440143392),(1609,8523413693779380682884),(1610,9445872508951535780027),(1613,1824027674583752780),(1614,1783495277937418316),(1615,8523287566048020906046),(1621,9408852905718818726041),(1622,14942295096402295554124),(1625,8412688191692588777604),(1626,7969822190145161461812),(1627,140204578554060),(1633,999917878961954951),(1634,8523395679932774531204),(1641,68726255427661),(1643,463906499438460975),(1644,2089231806845254059076751080964100),(1645,454914145603756037),(1646,563017030878896181),(1647,123709890928846),(1649,33853944789819433645621292),(1653,126459139260440),(1654,139100905013300),(1658,999917328870596761),(1662,9408695262688422813719),(1666,141304224686144),(1667,3689691126247949647876),(1672,103912372674652),(1673,563017027993190445),(1679,1824004580007124998),(1681,1153054011261837488),(1682,572019281391935567),(1687,15436906537),(1689,117108257234996),(1690,1153054011597529264),(1692,563003285842878496),(1693,563000535318634528),(1695,9445818456959444770976),(1696,52232909922324),(1698,131404458352765),(1702,436884899660742676),(1705,9445818456959444811991),(1707,1108018014988288207),(1708,140203236540623),(1709,9445881521099398504670),(1711,130857387704535),(1720,117112150016204),(1722,9408979014206107541697),(1723,14647165178680061501444),(1725,129757741752484),(1726,9076770979996205965462),(1727,4685909894469454929945),(1728,572025878461554743),(1731,4612068860133533720601),(1732,1139543212245663908),(1733,67625804152854),(1735,4686035998007800373303),(1737,14905261975772888137760),(1738,110621398472192531379150926),(1740,972895730770444423),(1741,1769943792292634630),(1743,9445872510601608790190),(1748,69827377741871),(1752,139102516609076),(1753,571992890830938160),(1754,9372080965826292457557),(1755,65288783485251954930679940),(1757,130857387614374),(1758,571992890495377430),(1760,127008022667411),(1761,9371513496330056687701),(1763,1153061708514320560),(1765,1099008066954502340),(1774,1085491219751534728),(1777,463922444504588310),(1782,1148557009375502556),(1784,1787976884513071108),(1786,562985691240636452),(1790,139653010940109),(1791,9335178535360133562461),(1794,563017029805154349),(1796,4612122903329531928601),(1797,8744783630414852522182),(1798,423386197419933718),(1802,1040457421293019302),(1804,8523251547150365376678),(1808,101553901355201108105232400),(1809,1148550411634393254),(1811,109407246131222),(1815,1842018980395655174),(1816,563003285440069692),(1817,15101280465),(1818,1013431976244936864),(1819,77380661434359821083853020),(1821,14832804046),(1822,563017029805056045),(1828,563000534513369133),(1829,391858251249369095),(1834,963855542610223238),(1836,9076770979995400216723),(1837,38387453493360987906490416),(1838,1148550411634647255),(1840,125356539822121),(1841,125908511531156),(1842,1148557009375518910),(1845,572025879535558743),(1847,9445602264932790157472),(1848,1139543212245393596),(1849,4685756755037546512428),(1854,130857387548838),(1858,9408965510005369061569),(1859,12839492372788973043793),(1862,76473782561672966346342588),(1863,348491185633614272747026863485177120096416),(1864,436884902009765913),(1865,10805780496),(1866,1139543211977056432),(1869,454893802491289620),(1870,1837521980522930254),(1871,454892702778163205),(1872,9408924967162288283820),(1874,968375087236694163),(1875,47833453633555),(1877,33539064520742),(1878,391843405828882440),(1880,14295408774),(1883,139103322218702),(1891,73752592523266994566897812),(1895,47832447107091),(1896,563017029335531597),(1897,3209981195393813356548),(1901,1103503969262198971),(1902,139652338819167),(1904,138553902006396),(1906,53332421533776),(1907,84023517582450822507331602),(1908,999917878961823879),(1912,127008761110663),(1913,3763487110841554223108),(1918,30829305680793252013326340),(1919,126459139506230),(1921,7896165820435117408342),(1926,1153060609002946765),(1928,16980353230),(1930,572013781216305199),(1931,999917878961954963),(1932,454892702778335252),(1937,67103352950413652806238343),(1939,314474552341826793549437788213),(1940,454899300049502253),(1942,1783478785128718412),(1943,13503521126143398363185),(1944,15089828512194930057237),(1947,120960574496901),(1949,391847256133115929),(1951,563003285440184340),(1952,572025878663061566),(1955,382835107062530056),(1956,37783101318059662709833774),(1963,391843405828792327),(1968,4685909891719199383577),(1969,572008833883758630),(1975,436884902143983641),(1976,30225285519868054475153412),(1977,68726725238869),(1980,4612122914324849532953),(1981,69827377856572),(1982,139653413634174),(1989,549493033964593171),(1990,68723436593188),(1992,572024229798355023),(1993,68725584339012),(1999,423386199433338905),(2001,68726724976693),(2005,30829748429675369062522886),(2006,1819524072808636460),(2010,1139543212245655728),(2013,77078356138428423997939765),(2016,391835709247488007),(2025,1884261),(2026,563017030409134125),(2028,15101305038),(2032,68726725025851),(2034,12953329760),(2037,1148557009375174839),(2041,55617340012335922936791142),(2045,1884388),(2046,454899300049461268),(2048,1085491219751551172),(2050,1148541615004565708),(2059,74356059178275094828253334),(2067,1148550411634647238),(2074,30226281806164425760096260),(2075,382836208453361669),(2077,68726725247027),(2078,4612172457768839995430),(2080,8032641370782863038724689525047302),(2084,1157564208629153856),(2085,9445881521099398504638),(2086,1148550411634647206),(2088,2662693),(2089,1319609671501783044),(2095,1148557007965921332),(2099,1819489987813892140),(2100,68726724984883),(2101,1157565304919687264),(2105,391858251249393671),(2106,563009333223759925),(2118,6715299436706505596949),(2126,563000534983155748),(2132,8412399899736201928725),(2135,391859901523484697),(2138,83018967064646),(2140,83568588398613),(2144,292756517445337105),(2148,19647295310230786880356356),(2151,138544975421525),(2152,77380661380312225092722871),(2154,1153060608197533870),(2155,3136266277794537988117),(2159,508942495712141344),(2163,4685909891720541315093),(2169,1842018978516606982),(2171,572024230469156911),(2175,14905541237437054328885),(2181,2361467000100808409132),(2185,722987208043732520057752944644),(2195,4685909891720541560857),(2196,9335137994716412084388),(2203,12483657775),(2204,68916594074382001775902852),(2210,132506520756388),(2222,37782363340203724858834988),(2223,4648867771589668995111),(2225,20937105661722705870220209271324483606),(2237,1867889),(2238,1085491219885859022),(2239,132506252427473),(2241,4575080795294830805029),(2247,1148557009576755393),(2251,454910297111830548),(2252,9408979020804653899959),(2257,100061396803607),(2267,125359358738473),(2273,1966308),(2279,139654083887145),(2283,131956697989216)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2723430 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x87a344c1eb1c29 0x91c10d46918c82 0xe5411646a3861a 0xe562c68560845b) (w 0x260430b802f11e1 0x174c05046a591de 0x28fc02a81f68143 0xabc62882ab0586)) (q (w 0x1561d583d902fa 0xdd440d81e30235 0x28ac22f88888237 0x1bc431b80930e2a) (w 0x3b6c71b40938d9e 0x1b642d2856d16de 0x30747888dec83ef 0x15618280548557))) (q (q (w 0xaea161c4c110ed 0x11242d28ea10ada 0xaee60e88770586 0x44e2161c1b9074d) (w 0x151c75080490c6a 0x244d484490b4a 0xd1a006c681001a 0x88a1bac07503d2)) (q (w 0x79402582330372 0xf662b284488097 0xeb632f81e30759 0xb2a22fc02f1dc1) (w 0xf9c73841498292 0xcca1f3c78b0c62 0xcce1d98b910686 0x16e26d805b04f9)))) (q (q (q (w 0x27213ec59f1701 0x67c20a8a3d04e6 0x167c209803d0a42 0x67e17c88c2813b) (w 0xdec655805b0665 0x249c24382790de2 0x1cd452d8eb7092a 0xd4258851f0b42)) (q (w 0x2ebc6c44035957a 0x702029c4d500a6 0x1a6a02dc631018e 0x3a13cc635054e) (w 0x2eda199c83b12f6 0x159c2248c190cba 0xd0e2d08d530aee 0x1065c28a510081))) (q (q (w 0xc1c097437b8cae 0x3cc65b873a825f 0x39ba1d9c6d90b42 0x12c10d4415833a) (w 0x2c8c0dc8ac68097 0x46e157811b0a22 0x1e244fc8c5f0b99 0xf2c10d44878a3e)) (q (w 0x93c00683b303f2 0xac42d08ea113ea 0x1a6432f8dc71a6a 0x17aa006c4bb055e) (w 0xac6365863f037a 0x1c41d9c07b001d 0x92412782228797 0x19040dd839a8493))))) (q (q (q (q (w 0x93e16683ca8377 0x125609080eb0a79 0xb1418e8ae90b91 0x2ea407d839a8b93) (w 0xc7436d84950a7a 0x7a409685c68737 0x6e45f8412d8632 0xb442aa81da8b8f)) (q (w 0x1404099888503b7 0x3741f58f928c6b 0x50c0a085c88c6f 0x1b4c333839b092a) (w 0x21420a0c3170db6 0x78c541414385ea 0xc6416283d50d46 0x114481d439b89aa))) (q (q (w 0xf0c141825705f6 0x11d437a87b90722 0x16e46488d3b0b7a 0x14d212bc555184a) (w 0xecc11142838a66 0x2fc41b7829d0096 0xc74369852f01ee 0x2864275445189aa)) (q (w 0x37c29ac9fb18f2 0x1c43d45c98aaa 0xb2c0dd82228c7f 0x1541d68ad48377) (w 0xee44b0885d0756 0x284a1d6c6d90e96 0xdac45c4641832a 0x7dc170465d85a2)))) (q (q (q (w 0x7de3788743183a 0x3a407a84f9001d 0x148c18b84b301d3 0xaac45f42e190ea) (w 0x22dc77f890d06d6 0x396400744f99162 0x7de36c81f68cbf 0x1a0615c8e491319)) (q (w 0x1aae085898302a5 0x364070810b1331 0x392434083591376 0x15142aa898717de) (w 0x18d44658aad119e 0x19c415c8523010e 0xb8434e82f703ee 0x18e45ae42e190fa))) (q (q (w 0x3c44224871b0b4a 0x16047f58743183a 0x18d642e886d0b03 0x154c010905302c1) (w 0x18d231cc4e709d2 0x221231acceb06d6 0x1a7431a8f790b02 0xaac46744f989f2)) (q (w 0x2ab40b9885f0b92 0x13e6170887d09f2 0x88c3b6827f1b25 0x69c02e8039021a) (w 0x29dc09f813905ea 0x18d60c480df1552 0x31340ed81f710d9 0xcb431a82f70a02)))))) (q (q (q (q (q (w 0x155434041db85ee 0x76e0ed887683ef 0x21f231ac92f0271 0x76e17084f903b6) (w 0x152201ac7450069 0x297a07ac00f01ea 0x3d2170c4bb0e92 0x21c01a814f12f6)) (q (w 0x147c2d082e10bee 0x41440da403583b6 0x287c7ec40f587d6 0xd0e3a4834285c3) (w 0x265c1fa894902f5 0x330c78b8a1f001e 0x13e60a7851f0b42 0x1ac44868d8702f5))) (q (q (w 0xd0c62680df09f2 0x21e443b81db006a 0x1a34671822e806b 0x239c1b583c683b7) (w 0xdac48044f991e2 0x13e430b88ef05aa 0x115451744f9829e 0x4242ec82fd1216)) (q (w 0x19c443d83c7098e 0x2f944714549989e 0xd4c1ae83c7110a 0x152630985490bef) (w 0x2404168836b11ed 0x13e443e854905aa 0x2bdc5b844f9806a 0x14ac0cb8087062e)))) (q (q (q (w 0xd431f84f88a93 0x16cc724403590ee 0x18ac83a44f9923a 0xd601a88788c57) (w 0xae43c084f91119 0x13e65128df5003a 0x11242d28bc30605 0x1d0c5a480930baa)) (q (w 0xc0e36c86cf183a 0x48c31e81bf001d 0x55a2eac31d024e 0xc22eac5d501ee) (w 0x148c0a084b301fe 0x50618c86d9010e 0x2962259c1b90ca5 0x13bc111818306a6))) (q (q (w 0x21c291831d034a 0x21c29185d489df 0xf22329c85f12e6 0x18040cd84370ace) (w 0x66e28f84bd010a 0x17ac1f186c504c9 0x188c132c6d30bda 0x12f60cb8cb48793)) (q (w 0xfbc21582490c85 0x1b4c26a83730bd6 0x5cc36c84ee8857 0xd40a786d309aa) (w 0x5042ea4173989a 0x13be0438523063a 0x175642e807704ad 0x21a467586130736))))) (q (q (q (q (w 0x276436c84ef10ca 0xd40b98303110a 0x217c0a0865282e7 0x21f20a0c03502e6) (w 0x5ce099807704ae 0x2ae41db85dd1f25 0x15542dc866108ea 0x175c66989810312)) (q (w 0x1c84442887502e6 0xe6c7fd41738a02 0x1a7436c830302e6 0x5060a0803513b2) (w 0x5ce2aa8a851e7d 0x1a720a0c14110ed 0x18f20a0c1410686 0xc745f8821f03ca))) (q (q (w 0x185c4734303810e 0x32021dbc0c105aa 0x13be47788e50aaa 0x185c47382b3067d) (w 0x24341818c4d09de 0xe6a159c14f09aa 0x22140a782b30db6 0xace0a08035076e)) (q (w 0x2d24181c61311c5 0x21921dbc0c105aa 0x19c42eb84510baa 0x124400f81168bab) (w 0x23922eec1090bb2 0x260477f85dd0606 0x31b423a823a8607 0x62433084c70212)))) (q (q (q (w 0x8ee45b88b50aaa 0x165a12bc18904ad 0x100c1ff90f3102e 0x3e7c857833f0212) (w 0x8ec277825711c2 0x1c8418185d70baa 0x171c587423b8ce2 0x95e18c86db172e)) (q (w 0x2fc4181c29d0445 0x494090800f037e 0x49618c808704ae 0xc341a881e91ca9) (w 0x6e44ee82cb133e 0x90406985e505d6 0x161405e847506a6 0x4946758c6d17ea))) (q (q (w 0x8c1cd89810aaa 0x8ec36d82c50632 0x50401a83b7110a 0x50431f88770566) (w 0x91c10c403590f2 0x16431e40bd8612 0x10b429a4059843e 0x3c448c74125917e)) (q (w 0x21740928d750d96 0xab40cc4141a11a 0x26a45f189d48333 0x300421586c707de) (w 0x2c644d182ed06e6 0x1b4c26a830706ee 0xab404282228433 0x95e1a983c88477))))))) (q (q (q (q (q (q (w 0x6660dc83a70331 0xace16d8cfd0271 0x215a165c5571735 0x1a743a582af075e) (w 0x1d40fc4309806a 0xabc0be82230436 0x7e61dc82ba82fb 0x19c40fc81f71109)) (q (w 0x1a7443a887d01be 0x110a0fbc309006a 0x7dc43d808b067e 0x6ea0fbc30901be) (w 0x1b6c04385f30252 0xbdc15783ad060a 0x92c0a483828377 0x21c2f98223188e))) (q (q (w 0x1d2c1d583df06ea 0x32220a4c305055e 0x2fd42c2849904f2 0x33ac432874b0302) (w 0x21ec20c88850292 0x2e241ba8dc70376 0xf7c0c186db00aa 0x1a74157874b0756)) (q (w 0x52601a81f7060a 0x60c0a480df0565 0xc1402a83df06a6 0xabc0fb86db0756) (w 0x15601a869d0e96 0x18fc4f1800d02c5 0x1a743a5867100aa 0x2d32006c879006a)))) (q (q (q (w 0x21c29581a1067a 0x1444161817c80ab 0x5d4183874b055e 0x1a7400683770ce2) (w 0xf1c43d400d806a 0x13ca0a4c36b006b 0x7b4206838907ea 0x70c0ae416382fe)) (q (w 0x8cc26c8a35001e 0x28cc36582b10892 0x5fc0f381ed0ba6 0x21c291814482bb) (w 0x5f642b8145881a 0xde02e8085006d 0xe441dd86350f65 0xdc10f81d3146e))) (q (q (w 0x24844b5823d034e 0x5f406f816f10ea 0xc5201bc145065a 0x18e20bec6d7070e) (w 0x299c0be41bba32e 0x1b1403b885701be 0x103401b81eb0702 0xde0068877028a)) (q (w 0x1de01b814910f9 0x52606c80e106d1 0x12442ec82fd20e6 0x5f647183c7098e) (w 0x186c168890511cd 0x21f403b8b7b02fa 0x27744dc417d806e 0xc5c2578221048a))))) (q (q (q (q (w 0x27420f6c1eb010e 0x340be81ed00ee 0xf1c41288e682fb 0x5f403b91d71ef2) (w 0xa1c0524077806e 0x115c036825f031a 0x1b63db8bd9093e 0x341c3cb877506b2)) (q (w 0x30543b08c030eda 0x39242f8849101b2 0x22c415c907309ca 0x1554263885f03da) (w 0x186c27d88cf0b92 0x23344638897118a 0x1de006803700ee 0x14e426d845d001d))) (q (q (w 0x137c20680b11652 0x3443d80b18a3e 0x1de03b817d800e 0x1d0c8cc826d12f1) (w 0x14b20fbc6570dae 0x36ec2918bb10516 0x30f4361840d0cae 0x7ac63881f683f3)) (q (w 0xd4c3038b66848b 0x11242b68c61105a 0x3eec0e9840918e2 0x91445a8935146e) (w 0x1d0c7328f0d0716 0x3432b83c7110a 0x7b416890a8848b 0x15541b58a630cba)))) (q (q (q (w 0x9141ae887d130e 0xdc03b8671001a 0x7b4045885e848b 0x91446388c51162) (w 0x410212fc00d006e 0x1fb4414862107ca 0x13943408f31182a 0x131c2aa825f20e6)) (q (w 0x231c44b88c5119e 0x342fa8037048a 0x45f201bc0770ce2 0x356c35e837b0b56) (w 0x9160c787490b42 0x3403b80370c7e 0x1b2c7888a7c806f 0x113203bc74701de))) (q (q (w 0xe0212fca8b0742 0x2212136c5830d8a 0x45ec006803700ee 0x50452642799106) (w 0x1034136908d18f2 0x5060068145006e 0x215a143c5f10835 0x175c15c90b904be)) (q (w 0xa1a12fc5550bea 0x37c63c84eb0c4a 0x2744143c2b90aaa 0x17d413c814104be) (w 0x21f400681451106 0x21d212fc0350283 0x9e601b800d0a76 0x423442e812516f5)))))) (q (q (q (q (q (w 0x1fc1518220824b 0x1044332800f0f62 0x2c2436282cd1252 0x7ac2c1826d1402) (w 0x3409283ab060a 0xe02092c6ff006e 0xc2c362810b1c4e 0xeac18281eb0b06)) (q (w 0x9e409288b711c2 0x97c0a08037001a 0x3bcc85a8150824b 0x17c40ca80d301b2) (w 0x392c2ec84910fee 0x21c441887b098e 0xae44c7887d0aaa 0x239c143886284db))) (q (q (w 0x2ffc3ba806c84f3 0x1e5c3b0876d1a0e 0x17c406c861b0ff2 0x12444358e2f182a) (w 0x131c4568e4b0bb2 0xae42aa8e4904f2 0x2efc0d188e080db 0x494136806d10ca)) (q (w 0x342fa814104be 0x1122036c0370772 0x195c3a5856504de 0x50606f8c78824b) (w 0x16dc37185851d09 0x188c44285550e0a 0x12943498c130932 0xabc3a5865710fa)))) (q (q (q (w 0xde01b800d00da 0x3401b80b10c7d 0x174c6ac815c806f 0x243c4ee406d8dae) (w 0x3a940968e19001e 0x21d4162831903d6 0x246a058c037001a 0x17ac2f7862307c6)) (q (w 0x5762e984d50da6 0x30743a1809307b1 0x1d403f800e8127 0x34036917a84bf) (w 0x419c05183c280db 0x127422087ef177a 0x220a051c4a10312 0x18da036c88500da))) (q (q (w 0x9044ce87e10cfe 0x34ec24d8abb0f72 0x62433090df1922 0x220c2aa8c2513a2) (w 0xdc006815d028a 0x1e843e541458aaa 0x57427d426d86c6 0xdc0068555028a)) (q (w 0x1b643e806d0162 0x1b5c32b80931109 0x3dbc52a83288163 0x1a5413f82a7053a) (w 0x11d455c8f730c46 0x16e464884990b0a 0x195c39081890cc2 0x7e442b41458aaa))))) (q (q (q (q (w 0x195c0498501028a 0xdc43b80b10dae 0x882036c00d00da 0x21f2049c29d03ce) (w 0xd601a806d80da 0x87c175807516c1 0x38644ee81b90d46 0xc640f581ed0622)) (q (w 0x2dea058c6d7058a 0xf4408b414582ba 0x1764248801f1da6 0x1774473411791c6) (w 0x15540ae81170c36 0xd42aa80b1028a 0x21f40368037001a 0x45e1298884806b))) (q (q (w 0xdc00680b110e9 0x177443d40b180da 0x19c403680370162 0x221201ac87d006a) (w 0x1dc10c406da0be 0x1de01b8035001a 0x8ea036c54b00d9 0x214c1bb80b18332)) (q (w 0x299c2a34145860e 0x3bc22480d30306 0x2cdc367846d1d1e 0x5143a386f108d2) (w 0x2ec03b806d0946 0x103401b83070dae 0x1b601a8883001a 0x10ac6ac846513a9)))) (q (q (q (w 0x135436985eb0bde 0x1bfc8bd840d0ba6 0xd4183888300da 0x492036c00d006e) (w 0xabc3a586571586 0x1dc036887c80ef 0x2c2036c00d006a 0x212203bc377060e)) (q (w 0x417c2a580770946 0x1de44283c70176 0x4bc12482c904bd 0x17ac2f784650c86) (w 0xc1c2e984d50da6 0x1bfc30d887f0163 0xdc01a888300ee 0x475a03bc06d001a))) (q (q (w 0x3403b83790162 0x1b60368035006e 0x60c442849917e9 0x21f45758b35094a) (w 0xd4183806d055e 0x5f401b800d0dae 0x1f1c3be403590f2 0xde00e80e507c2)) (q (w 0x3e3434686250bd1 0xa143d287b91fc2 0x6247488605123a 0x1401b406d86ba) (w 0x187c01a40058362 0x36461640379106 0x220430c803480ef 0x3660ff896a8163)))))))) (q (q (q (q (q (q (q (w 0x3961ac86e90895 0x1dc3b389410f65 0x4962e98a3281df 0x31e2097c02b10ed) (w 0x285a0a2c5550422 0x1f0c511417d858e 0x142c008869f099e 0x42c50283d10a0e)) (q (w 0x66601183c28023 0x22120d8c3eb09d1 0x399447d41ed9046 0xd430e80371a5e) (w 0x22142c0887483f3 0x8461e3803710f6 0x7e472e82ab1201 0x7e601b80350c32))) (q (q (w 0xb4417e81a912f9 0x38454284e5213a 0x6a61ae85551556 0xbf210cce5d1171) (w 0x6a2110ce4912fa 0x84401a80370ce2 0x86445d41a990fa 0x8ee56788808433)) (q (w 0xdc30c861d0432 0x8ea124c1a9006a 0x6a401a88750c32 0x21a43a58a4a8353) (w 0x3974464423b9196 0x4a4597426f8326 0x1874137888084f3 0xdc01a88750c32)))) (q (q (q (w 0x232a142c1a904df 0x822143c1751142 0x2b2c03082d722be 0x1154350818d0e16) (w 0x30541f5818b1922 0x22c24885d901c2 0x21d2030c61d0aaa 0x1f7c3cc8061050e)) (q (w 0xe743e887d70fa6 0xa1443d86190c3a 0xdc33880350e42 0x18643e81a90422) (w 0x1b9a0c6c38b03f1 0xb4417e8e311596 0x1c2a0d4c35d0572 0x8462aa8e3112b6))) (q (q (w 0x32442dc81f30b79 0x1ee441582110776 0x15541c8838d0f8e 0x220432b8dba83e7) (w 0x38c05b82ff03a6 0xfac3f287831d22 0x1c2c350801f08aa 0xd7c70281731c62)) (q (w 0x6a430c861d03e6 0xdc338818d0aaa 0x1841c8838d006a 0xf1c30c81ec831b) (w 0x63401a838b006e 0x239482688e2850b 0x2dc17f847903a6 0xfac3f2878301c6))))) (q (q (q (q (w 0x1a7c00f8455145e 0x38c4637870b0d42 0xd7c7028e9102e6 0x6a430c861d03e6) (w 0xe440c682850aaa 0xd401b8671071a 0x7e443d40e380c2 0x1a020c6c38b078e)) (q (w 0x40dc01c898b01be 0xb5c34041a980ee 0x2a840d48209130e 0x39403b8acb1156) (w 0x3962aa90370572 0x31e20d4c26d036d 0xbfa0dbc5551566 0x166205bc2c1016e))) (q (q (w 0x7ce1f5843b16ca 0x38c4385801f12f9 0x6a20fcc55502e6 0x25f427541a98c3a) (w 0x262a136c55518f2 0x40ea09bc039026e 0x132c17f84e512fa 0x82413680b7026e)) (q (w 0x3942aa915f0352 0x2de30e81f9066e 0x6601080190411 0x6427580150b85) (w 0xcdc05b8bf703aa 0x1874072855503f2 0x1f743e7839e802b 0x38c4385845507d6)))) (q (q (q (w 0xd430e85550e42 0x1f7c40981f28033 0x246c1cf87d10fae 0x1c8400c82431ee6) (w 0xd430e85010aaa 0x38c200cc225044e 0x246a05bc173003e 0x2dc1218c79003e)) (q (w 0x1c8428080150032 0x18401a80370ce2 0x560c6855501c6 0x16144408e850ebd) (w 0x25646838b650b6e 0x3b3c382903b0dc6 0x1c840fc915f12fa 0x15541c580370ce2))) (q (q (w 0x7c30e86190dfe 0x6601a84910bb2 0x62c20286a112b1 0x37c41f584790a12) (w 0x1f543e987df0fd2 0x89c112839f0fa2 0x186430e801f0032 0x21ec26384910bb2)) (q (w 0x1c84071818d002a 0x5643e8061006a 0x1d2432b80412095 0x1ab417140418976) (w 0x1684122873b1a5e 0x3cc3a480350db2 0x1045324061806e 0xdc01a861900c2)))))) (q (q (q (q (q (w 0x561c5801500c3 0x2de8268ac104e1 0x38e38482430e09 0x23ec61e86af03ed) (w 0xd430e80371cba 0xdc2fb83be81cb 0x3ce01a861d002a 0x924079819910e9)) (q (w 0x22c11d40f3802a 0x23bc45d88cb02ea 0x9bc43d80350c32 0x32da09bc0370ce2) (w 0x323c813904b091a 0x22c445c874b1872 0x1d7c371832082e7 0xff428285850b16))) (q (q (w 0x23242aa85d9204e 0xf1c0b98193118e 0x22e20b9c0c1098e 0x64c43b418d816e) (w 0x18740848173031a 0x19c4137887b006a 0x3cc09bc137006e 0x40ec7688ce281e7)) (q (w 0xbec12a86a10d4e 0x413456081d303ea 0xd20b9c2f70ce2 0xd7c0b9419398d6) (w 0x74c4428eab0aaa 0x2c40c9904d17ca 0x5401b83bf06a6 0x3cc01a887d0c3a)))) (q (q (q (w 0x1a5c57d888482e7 0x28b44b588c90d5e 0x74c100904d0c12 0xd430e8015146e) (w 0x195c36b817301e6 0x31aa0b9c0370162 0x64e01a80371cba 0x74c6e5834b05f5)) (q (w 0xf8c43f904d0da6 0x21ec1e385d90aaa 0x21f405881730326 0x187400a803701e6) (w 0x38cc8684015806a 0x2c432b818f031a 0xdc3a480350c3a 0x238a079c01500c2))) (q (q (w 0x2c412280b7816e 0x1c03080f305ee 0xdc01a861d002a 0xef46488e20802b) (w 0x1dac3fe882b0422 0x1862aa8c250f6e 0x1db468f810d1a99 0xa3c140806081e7)) (q (w 0x40f2030c5551846 0x176400c801f12fa 0x7da00cc87b0922 0x31043d941738d96) (w 0xdc0728218831b 0x39601a861d0bea 0x22d4442817311c5 0xd430e803701ca))))) (q (q (q (q (w 0x17d405b81ec81cb 0xf1c07282f70326 0xd430e80b1006e 0x20e25f8082816f) (w 0x187401b867100c1 0x4dc05b8035002a 0x1840c9801881cb 0x2dc2aa80e51846)) (q (w 0x187405880370ce2 0x21f401a80150406 0x541a18036802b 0x5643c80150c7e) (w 0x353200cc3e11be9 0x62415c8cd70286 0x6600c8a24806b 0x2aa45b383550069))) (q (q (w 0x135410e40358312 0xf2c320800e806f 0x1fc0e1822280c3 0x26a44e78c1880ff) (w 0x172c28d842f02ca 0x2de28d850d0163 0x2da072cba71541 0x2de00a84d30db2)) (q (w 0x5442b851b1441 0x2dc2d385a50892 0x50e0438ae4826f 0x4e408580b10a25) (w 0x16e42a584f701a6 0x4dc2c284d30db2 0x169422483ed0a36 0x59600a80b70b4e)))) (q (q (q (w 0x283c64284b51599 0x146c1f6857d0162 0x112436c8187108a 0x4dc0b285a70b4a) (w 0x168443e80b7002a 0x2de44380b1816e 0xce62280c50065 0x1e1427585f10ec9)) (q (w 0xae40218ee7042a 0x6f4111413780ee 0x1c9c505872c82cb 0x6544c783d682e7) (w 0x64e15487cc831f 0xe4c0fe80432191 0x460c16e419992de 0x1a3422341a985b6))) (q (q (w 0x70e0948856837b 0x7562e986310419 0x1c04539827d0891 0x155446741ed8e9e) (w 0x7de46181f3918e 0x7e6480855511b1 0x237a0fec9e110c1 0xc1463d42039b6a)) (q (w 0x193413d42098532 0xd641b087b2841b 0x1a9c62c897c8423 0x37c27384eb0e0a) (w 0x298210cc0df14ba 0x84a112c51f0a2a 0x1d3c5398e951832 0x12c419c42278a3e))))))) (q (q (q (q (q (q (w 0x90e20685628477 0x272076c0ed0795 0x1f42fe409d8cb2 0x1532122c545228a) (w 0x92629184ab080e 0xa64583807f13ad 0x174c7788aed0752 0x442a03fc6df03d6)) (q (w 0x9b62c889151b52 0x9be08a82b922c5 0x9c6182825f03a1 0x182213dc583059a) (w 0x336213ec5d303d6 0x61c02f42819382 0x1d54546841480bf 0x15fc1048d9e830f))) (q (q (w 0x2f14383420986fe 0x1912142c6e5127a 0x3b1c25c42878ae6 0x388c63886090d86) (w 0xa2e36d865703d6 0x43a147c5290c1d 0x93c34842a3862e 0xc5c36f81eb0622)) (q (w 0x2a1c1688220849f 0x155453180e106ba 0xa9e3318e7c8443 0x152090c1210795) (w 0x153c4a040558eaa 0x11ac1e88a228553 0x179c15c811514ae 0x22c47a42ab8b1a)))) (q (q (q (w 0x16346f142b191be 0xaee13588348567 0x3aaa160c4450345 0xd943d4822903c2) (w 0xfe408687c90eca 0x392114c23d12ca 0x3eaa072c7b31f56 0x274c5f382c38086)) (q (w 0xb260c48393148e 0x24d40af8ba70f21 0x30c41cb83410b12 0x354516801d0dda) (w 0x13420afc2b905b6 0x1e742e886a91dca 0x163c39342d1836a 0x1b7c13e42d78c96))) (q (q (w 0xb5616a890085bb 0x39243d98bf913b5 0x662171c2b91282 0x6320cccdbd021a) (w 0x67c46e418d8d1a 0x1c7c7b882de833f 0xbf60f1830c85f7 0x7ba17fc5c11109)) (q (w 0xd3c2d4826d0226 0x41a416d41ef8dca 0x24541c7897684db 0x2dc43d4309a216) (w 0x22d405888c0862b 0x8c436284dc8643 0xc141a3821b004e 0x2392013c1eb055e))))) (q (q (q (q (w 0x752118c9030162 0x23cc47681d58d96 0xcb60f58a708653 0x36c06a85b505a1) (w 0x1b945b38a2d127a 0x3652168c0b50572 0xcde3f88537087e 0xcf61b0862d1ef5)) (q (w 0xcfe4198c9d0ca9 0x1d5434c8d45030d 0x29d43468308830f 0x3e8c5e289408613) (w 0xd0e098887c8683 0x21d43a886cd0411 0x15c40f64209910a 0xd640af41ed8a32))) (q (q (w 0x204c327808e8697 0x442c3db8977122a 0x2ce1aa80b2811f 0xd4615c8cd710a1) (w 0x9b21acc09b117d 0x25aa11fc361047e 0xf9a11ecb67047a 0x75c6d9426d8ea2)) (q (w 0xb3480b41d786b6 0x22e2095c6e10256 0xd8e45d88b51876 0x21244278c3b1099) (w 0x1b7c13e887e86cb 0xfdc47d427d86c6 0x1a2443f436991da 0x19d433b80a486e7)))) (q (q (q (w 0x67e0cf88d486eb 0x2ff2138cea504e1 0x23ac46f837b8afe 0xe1e32381928707) (w 0xb0e1c982c3148d 0xe2626f8e3318ed 0xd8c16e88e311da 0xb74042836485bb)) (q (w 0x15ac27e800e810b 0x826104887685bb 0xd8e43a804f10ed 0x9e4638027116d) (w 0x16e4069854b17f9 0x305c08585850272 0x10c443e43659896 0xe467888e8c871f))) (q (q (w 0x1e4786865b1471 0x28e41c8439b8e9e 0x236a1c8c6bd0d5e 0x16cc44e439d8862) (w 0x2f1c27484eb0aa6 0x37c22685f11552 0x7c405f81ba8743 0xe415a8bb3057a)) (q (w 0x74c0bf887e8377 0x307c5bd43a99542 0xea42bf8a81090a 0x19c4625851b0216) (w 0x1a2445943ab8c36 0xebe1d08878875b 0x21d21d5c3ab0c36 0x9c21dbc40d0d12)))))) (q (q (q (q (q (w 0x13ec5bd81eb060a 0x9c633883ab076e 0x124c1d08c1711b9 0x30ec3448275117e) (w 0x186c1388b7d081a 0x2ff2138c0b10ce2 0x74c0698423137e 0x24d455083990352)) (q (w 0x312c08582090572 0x9b40ea88c28413 0xe86691844884db 0x44411482e510fd) (w 0x21e44908a7712ca 0x21d2114c26d0572 0xe421d5c0b1009e 0x258c3058423064a))) (q (q (w 0x82411483ab1562 0x9c4442840d1106 0xd540af42099102 0xeb446b415f8592) (w 0x9c61b288848453 0x37c18981bb027d 0x9c40ddc8790312 0x2204104818902be)) (q (w 0x145c2d887cc82bf 0x42c34f84c5078a 0x11342f8846b09d2 0xe3c0cf80df1242) (w 0x82620686dd0572 0x22dc8eb8ad10915 0x103405884310a36 0x13ec1b48b7a84e3)))) (q (q (q (w 0x22dc3a989b28593 0x30ec13a868912c6 0x67c06f82c90ba6 0x19c430d820904e2) (w 0x2322104c40d0162 0x357a13ac32905f2 0x152c0e385e3070e 0x177c27484eb0d3e)) (q (w 0x248453b835304ea 0xe3c0cf826d01be 0xabc43b426da092 0x220c13680270426) (w 0x259a104c40d0412 0x1742628f470216 0x37c1f18c7709d2 0x137c0cf83351c66))) (q (q (w 0x824479851f0862 0x161464f419f881a 0xe4c523868303a6 0x1e7439283c28413) (w 0x1ac23d81610526 0x4fc3bb8039056a 0x5bc06f80ab0272 0x22dc0cd884680d7)) (q (w 0x191c0b9858506e6 0x37c0358185010a 0x19c430d82710452 0x30a035c40d0412) (w 0x146c13888b707e6 0x10346258431182e 0x287c1cd84488157 0x235445980c389be))))) (q (q (q (q (w 0x23b406188b882c3 0x7c405f91968187 0x4e409f80391766 0xfea0b7c2e501be) (w 0x40043a78aef0a72 0x60c43e851f09be 0x5840ea80c302de 0x2214055840d1106)) (q (w 0x10340cf820900d6 0x21ec18a888102be 0x174c77882dc80d7 0x1ae17f806a8157) (w 0x174c0558d591c75 0x37c1bd88d88187 0xdec43c415f81a6 0x58611e80d301be))) (q (q (w 0x15d443a416f80d6 0x42c28d813b00ba 0x34c4e141739896 0x616269851b02e6) (w 0x1b1443b8ac70b39 0x8d443a81eb0702 0x66e440840d0dba 0x35042af87e1100d)) (q (w 0x191c393845307d6 0x1a840d788211742 0xb7c0c48229010a 0x220417a8ffd05b6) (w 0x1ccc1ad80af0a02 0x220420681850336 0x140418a816f00d6 0x1e5443d406b910a)))) (q (q (q (w 0x2214035808585aa 0x25ac1008c5280d7 0x2be280823102be 0x57e15c8c590331) (w 0xea461887cd1719 0x312c60b810b0b0a 0x314a0b7c96f0572 0x40d20bfc17f03a6)) (q (w 0x42c0868c31173e 0x5fc46b89650f9a 0x3a6c4b5806305b6 0x31644b7840d0dba) (w 0x5bc399816f0572 0x1ac0af806b015e 0x18e0b08501062a 0x13a057c57f09e9))) (q (q (w 0x21d443b80b10c3e 0x57e0c48364821b 0x57c45b83f3015d 0x134c218851b0d9a) (w 0x16e40d88e86815f 0x1bac39185bb089e 0x8143fc8f6f0d52 0xaf40f880bf1e32)) (q (w 0x4e409f8039069a 0x202c3f1832f00ce 0x2bc3998189038a 0x18c440806b021a) (w 0x38cc3a784a680cf 0x2114441851f09be 0x1ccc860861f10fa 0x220408680af00ce))))))))) (q (q (q (q (q (q (q (q (w 0x221405b806300d6 0x3ab2031c885010a 0x19e08a8aa101b2 0x220c035c02f0cf1) (w 0x185c03140858c2e 0x18a057c0b106c6 0xdfc44940d9810a 0x64c2fc8a36821b)) (q (w 0x37c490823d0352 0x99c309810d1186 0x36430b88830572 0x21ec057831500c6) (w 0xd541a840af82d6 0xe4c6de81d70782 0x34c06f838281b3 0x62455480d9006a))) (q (q (w 0x22e201ac0b10a02 0x27fc242800f18fe 0x134c28d857f1502 0x18c05780350c26) (w 0x2bc01a85010376 0x10ca01ac2f300c6 0x186403140af802a 0x444c5454035806a)) (q (w 0x125a06cc0df08f6 0x1d843f18503017e 0x37c06c879d0f46 0x36635288d4817f) (w 0x89c086c29d21a9 0xe743a7843111ae 0x184c01a85f501b2 0x2fa06cc0630c2e)))) (q (q (q (w 0x4e409f82b50072 0x26cc4de40bf81be 0x147c441874f0976 0x37c05f818310fa) (w 0x185c309803501b2 0x4347da40d980c6 0x27c43d89370e9e 0x184c30b80d906f2)) (q (w 0x18c30c8063006a 0x117c0bd4035910a 0x2e9c01d8aa080c7 0x84434680e5031a) (w 0x312c440409f96ce 0x11ac74f810b1e06 0x71c15c8a75013e 0x25ac0d380350dca))) (q (q (w 0x3a7c1d7862081b3 0x364108809f1006 0x1b9415c8b67038e 0x21ea06cc03514ea) (w 0x364086c88102e6 0x25f42c78d2481b3 0x6dc4178021145e 0x50410584c909d6)) (q (w 0x36443c8f3f0aaa 0x8601a86e514ea 0xf741a98af905a1 0x16bc37f86710eae) (w 0x231442482ad0e42 0x60c021838b00be 0x444550803b027a 0x17c731917a80bf))))) (q (q (q (q (w 0x2204595887a80bf 0x17c19b86a90b9e 0x4444188aa103a6 0x3943d7822b0f66) (w 0xd2c05a82b901aa 0x37c06d86e5038e 0x21e401a802101a6 0x15d202fc02101be)) (q (w 0x21d428d8c4b096e 0x21e406cc88110f6 0x8601080df00be 0x1fcc57c8d771f19) (w 0xb5c0f78ab72216 0x36c37287c3069e 0x18ec2c68915037a 0xb9c5af8c8c80bf))) (q (q (w 0xaa405641618b1a 0x6f402f81611436 0x18ec73589150f86 0x1b9401082c10b1a) (w 0x8601a8131006a 0x17e5fc804301c9 0x9ea056c0210629 0x16cc17140c38186)) (q (w 0x3bf47ab845b027a 0x36c06a8aa104ba 0xae40d18f3b022a 0x21dc061887482df) (w 0x22040b780c3910e 0x5be01a8021015a 0x5bc0b9c01511bd 0x5be01080ad0116)))) (q (q (q (w 0xe3406a806d0f79 0x38241ae81a31552 0x220a0bdc189123a 0x21d4036817f8516) (w 0x34c2a58881110e 0x5ec1d1868d1282 0x3824748891d04b2 0x5cc0b7835d0312)) (q (w 0xd401080ad0116 0x28a2036c0850043 0x15540a0820b036e 0x29d430b88791e7e) (w 0xd43728f910e66 0x1b618a802100da 0x1104108854f1279 0x6f406d80990ece))) (q (q (w 0x179c48a87c30556 0x3e4431d858d0262 0x2bf2042c6e5072a 0x185c01040ad8aae) (w 0x21403581728263 0x38f2035c8830116 0x4c4035408b846e 0x86010806d006a)) (q (w 0x1b94035c1c7013d 0x2aa4035406d847e 0x3e2a035c23f0dca 0xad42ed8bb3057a) (w 0x1ac0868879017e 0x1b9409c813f0072 0x291201cc315006a 0x14cc4b4809706ea)))))) (q (q (q (q (q (w 0x28dc3f88537087e 0x1eac0f086a90322 0x6c3fc877b0f32 0x8ac0018001002e) (w 0x3a7c3dc87b70f66 0xae44b581c700da 0x1ae346823f0dca 0xe418a84e101b2)) (q (w 0x21ea04bc0350042 0x11c4440887f1916 0x1ac74f84eb1e4e 0xae45b3806d0be2) (w 0x1ae33883150e42 0x19f40528ad70415 0x98c6a08595064e 0x193487b819112d2))) (q (q (w 0x1ebc40b8797180a 0x1e143c687870f3e 0xb9415a813b023e 0x8fc37280030002) (w 0x19b413e40018d1a 0x25340de847104aa 0x8342ac897712d2 0x1a3411f87210aa2)) (q (w 0x19c444083150c36 0x13ac31380f4813f 0x186c04f8a4513f6 0x25c03588790002) (w 0x8418a8035047e 0x120c4b440018072 0x3c9c19380a50902 0x64414a83370d02)))) (q (q (q (w 0x1fe43cc87bb0d52 0xc00b801b1072 0x1edc3d9876b0456 0x71c0368e9f0f72) (w 0x1b9415c8b6712d6 0xe18a868d047e 0x12ec43b82af030d 0x220443d8003004e)) (q (w 0xd401c80011106 0x21ea000c021062a 0x5e43e80038122 0x5a00dc09110f9) (w 0x600080df0042 0x21dc157875507b9 0x2a3c0c1838b10fa 0xd4c2a885590c6a))) (q (q (w 0x99c49086810f66 0x6c346823f0572 0x9e30b888310f6 0x17143aa82e11161) (w 0x21f425d851f1a7e 0x161430980bf0306 0x9c047865112d2 0x21ec11f868d0036)) (q (w 0x6e18a86171106 0x400d80df002d 0x2aa000c021006a 0x220443a887f0ae6) (w 0x1c30d88790346 0x278c43a401790fa 0x9e43e801b90ee 0x21fa00bc0170346))))) (q (q (q (q (w 0x29140c1854b157e 0xec7a4861b027a 0x2a8407285850b26 0xe5c43c81710b52) (w 0xd3c79d8115038e 0x10a471a40398dca 0x43c0e884f70b0a 0x21d418285730156)) (q (w 0x21dc2928fe51102 0x34c43e803910f2 0x400b80db01be 0x1e8a01cc0350042) (w 0x1c1c0da8627195a 0x1a7c1a7826f145a 0x1a2c1718e4b0a66 0x454550825d1dfa))) (q (q (w 0x2202035c2b91e76 0xe40b9806b0186 0x5c06a80db01be 0xe601a80210002) (w 0x4f40c1806f10f9 0x2a847d585850076 0xe5c1cc887902e2 0x37c79d8115016a)) (q (w 0x642035c01701b6 0x1e6c0448295014a 0x202440687790f7e 0xd0422c84750ab6) (w 0x293c137805f0e0e 0x4f4299869f0a16 0xfc1718e4b008e 0x2a8412e8efd0076)))) (q (q (q (w 0xae479d811500d6 0x35401c8883004e 0xd400b80df01b6 0xa0200bc0010042) (w 0x3c5405a839708d6 0xae479d81150b46 0x185c01340398dca 0x9bc5b340278072)) (q (w 0x10ec1a04039847e 0x1f44406839f0ab6 0xe406f8d9b0132 0x77c0ee82e30506) (w 0x4542d1846b1542 0xf4a01cc2b91e76 0x22dc5e68fe520d6 0x220c00d88c711ea))) (q (q (w 0x5c01380390c2e 0x601080350002 0x1d5434d819d090d 0x101200bc4bb055e) (w 0x13342d485050226 0xbea013c43f0b22 0x9c2ad80df189e 0xd3c31387eb1016)) (q (w 0x24f457c8f7b21fe 0xe61ae86e504d6 0xee2b988a522f5 0x18940d38d7b10fd) (w 0x34c11782df0c46 0x1c0b9835d0076 0xe630b803910fa 0x96c3778fd51f59))))))) (q (q (q (q (q (q (w 0x3dec22c86e510fe 0x152c452835d127a 0xee069835d127a 0x156a01fc00710f2) (w 0x1ee43f6880d004e 0x1c01f80b3047e 0x24f47bd845904d6 0x221a01fc34306ba)) (q (w 0x21d42b9888102fe 0x3cec1c58040808f 0x11c44088871106 0x106003817301a6) (w 0x3c4418b5b1101 0x11c08180f104be 0x5cc02081a30a4a 0xe401f887d000e))) (q (q (w 0xfe01a80210002 0x34c2a588a50cf1 0x4d448e8fac8083 0x1bbc2c885a9122a) (w 0x3dec22c8277050a 0x11e003835d127a 0x26742c88561104d 0x8fc16f8ce30366)) (q (w 0x116413b822d0166 0x17e1ae893d1ef6 0xe402f804710f9 0xa1c5c19004808f) (w 0x15bc2928573110e 0x5cc069805f9106 0x1bec0b3406b800e 0x1414224853f0b0a)))) (q (q (q (w 0x13c41fe840b043a 0x2b946ee843703d2 0x3c425d825f001e 0x21d4292836d1106) (w 0x152c35381a700be 0x289453182db05be 0xd74003817300d6 0xe401f804710fa)) (q (w 0xe601a80010042 0x21ea01fc0df0006 0xfc43e40478862 0x9ac17d403f8042) (w 0x8bc5d082df0bc2 0xc1ae8c4f047e 0xd4000803f0072 0x337a000c02110fa))) (q (q (w 0xe017864514a6 0x601c80010629 0x76a010c015110d 0xb7c13581ad0c3e) (w 0x37c5318559047e 0x6a01cc87906ba 0x402380390c3e 0x7fc629401b806a)) (q (w 0x40dc0e38a77031a 0x21e406f823f0036 0xd400080470dca 0x220c0178c6a8037) (w 0x86201fc61f0073 0x21e406f8555047e 0xfc43e861f0c3a 0x6e00d80350002))))) (q (q (q (q (w 0x232201fc35d0575 0x220c01788b913c6 0x17e11f81da808f 0x116402f80410075) (w 0xd7449e8cdd04d6 0x16bc372861d008e 0xe5c4b8403b8c3e 0x3cec033896f016a)) (q (w 0x8fc01f403b8076 0xec4f9403f9f82 0xee01a80010036 0x21f431d80850611) (w 0x46da01fc067007e 0x37c47888d5005e 0x286c3f380268083 0x2140b087c3067e))) (q (q (w 0x1b9431d8e6b0b1a 0xec30f803f0082 0x6e00080350036 0xe40b94027862a) (w 0x400d8027000e 0xd430f8000806b 0x21fc30e8000806b 0xac201cc883005e)) (q (w 0x9c01a8039002a 0x215c000861f0036 0x37745ad881e8003 0x19aa00dc52504be) (w 0xd61e38027898e 0x223a01cc3c70b59 0x1b74645848b09b6 0x135c43e403b8a3e)))) (q (q (q (w 0xfe000808710f6 0x137c21885391965 0xfc47388f1081a 0x2204000808712ae) (w 0x1060b1887a807f 0xfe440803f0002 0x475c47180870711 0x11e30d86710002)) (q (w 0x1854091812700c1 0x104023405f931e 0xfe4408001007e 0x1e474a8353083d) (w 0xd7457c887e8083 0x17e02f8000808f 0x21d40008a05049d 0x220c43e801b0016))) (q (q (w 0xfc43e800710f2 0x4c16788848017 0x15443b401b807e 0x2c43e801b0002) (w 0x21f400388791106 0x11c442400b807e 0xa3a00dc03f0026 0x26440d08047810e)) (q (w 0x6c000887d10ee 0x21f400388790016 0x83c224400b807e 0x21c5a681430812) (w 0x400381730a4e 0x220c01f887d0016 0x6e07c80008017 0x562005d17b0015)))))) (q (q (q (q (q (w 0x156000815501da 0x21e400584610001 0x220401f887d000e 0x4a410b81568017) (w 0x229c5b68875062e 0x443d851d09a6 0x1861968874807f 0x221c79b82a71c75)) (q (w 0x7ac36f8691140a 0x40438875062e 0x17d4005803f00c2 0x409984f8807f) (w 0x4cc6fa8a25000a 0x2214002c00b0002 0xfc27085f50026 0x41c16d4061862a))) (q (q (w 0x19e000813305b2 0x3b7428e84d316b1 0xb0c130872d0b0a 0x2844021806706aa) (w 0x449a810b03ae 0xae427085f50016 0x18401f83930e42 0x21ec28e805e807f)) (q (w 0x1dfc3d585788087 0xae408c806680c3 0x4099888c80cf 0xae416d82d9003a) (w 0xe7c2ab894080d7 0x2a8412e806b1e5a 0x1843e98067126a 0x4cc16c82db003a)))) (q (q (q (w 0x7600582b90002 0xd12030c03f10ed 0xae417b801b0d56 0x741b080010a52) (w 0x42c4c2406789c2 0x1b615c8001068a 0x1b2037c195051d 0x741b08067131e)) (q (w 0x4043852909c2 0x17d418a8013110a 0x14ec443401d807e 0x400e806110ea) (w 0x42c4af8152803b 0x2d47d589831c1a 0x4467801b0c76 0x116c17b801309c2))) (q (q (w 0x2c2c68c310572 0xf6c15787568037 0x6541c5835307ae 0x1c842d7891500d6) (w 0x19e000898f0b1a 0xfc270801b110a 0x4c2fa800b003a 0x163408788b08037)) (q (w 0x25842fa800b003a 0x4099803f0036 0x21c0e88874803b 0xfc00d896108c2) (w 0x6e00e80010266 0x200ec19500bd 0x18400d81950086 0x884468401b8002))))) (q (q (q (q (w 0xfe15c801511be 0x131c084818b0089 0x1b9416788c3118a 0xdac5bc403f807e) (w 0x10e00a88df11a2 0x1dc83980e11de5 0x231426387630922 0xb3c16b88c303ee)) (q (w 0xfc33880430dca 0x396a01fc5af0dfe 0x874161827f04c2 0x85409b81a70166) (w 0xf340e988d30c5e 0x10cc1c981d71422 0x21c01f8885112e 0x17d400580010266))) (q (q (w 0xfe15c801b002a 0x82443b4043816e 0xfe021803f081a 0x290a021c01b0041) (w 0x39ac0338c3113da 0x2d437f800b0b1a 0x109a022c6e5038e 0x3843b281510f52)) (q (w 0x41cc03b819501a6 0x23ac2638dc30922 0x263c15c801511be 0x6c2fa800b007e) (w 0x3ba02fc001010e 0x464248855501c2 0xfc2c68067053e 0x1b940e380b50dfe)))) (q (q (q (w 0x21ec02f85f50016 0x32ca02fc01b022e 0x58c043840d0c82 0xfc4c7805f0a46) (w 0x22ca01fc01b0002 0x415188b117d2 0x2c2c6801b007e 0x21ec02188850bea)) (q (w 0x1fa021c01b04a6 0x21c02fc1d1068e 0x6c00a88c103d6 0x4021898f007e) (w 0x540f5805e80c3 0x4043898f0036 0x124486b891680bf 0x22cc036c7630b1a))) (q (q (w 0x17d4005805f00ef 0x184021803f0036 0x20443a401b90f6 0x6e000803f0036) (w 0x6c002c0051195 0x1fbc056862a807f 0x419c2c585870f72 0xd7400c806b071a)) (q (w 0x4cc66b84f91e52 0xfc43b82b90002 0x14480401989c2 0x294c80240058036) (w 0x3df40a780030286 0x14a400d801910fa 0x2214009800108c2 0x263c03740038026)))))))) (q (q (q (q (q (q (w 0x404380030033 0x48402a400390f6 0x21d201fc0010c1a 0x34c6db40038006) (w 0x152c2ab8f3715c2 0xd7400085290f6a 0x16ec24e8e928087 0x21c69c80430b16)) (q (w 0xc5c294803f0306 0x152443e40438002 0xc43b804300ab 0x62001c83f0002) (w 0x21ec0008003010e 0x245422c808c8007 0xe4c1ae8f7b127a 0x2adc3c9805080bf))) (q (q (w 0x30c42108f910196 0x1405a881900d6 0x1634372872b1cd6 0xcf4065893c800b) (w 0x22c4103835d1866 0x39ac3e180051176 0x138400d80010b1a 0x21da028c6e50026)) (q (w 0xc02884e100be 0x4043801910ea 0x260a001c013110a 0xc5c294803f0086) (w 0x400180550002 0x63c1da830a8007 0xc4424019862e 0x2212001c87b0026)))) (q (q (q (w 0x34443403f82d6 0x232a021c01b0006 0x22ca028c8bb059e 0x1f0c0288035000a) (w 0x1bfc001801b0b1a 0x52a002c0430dca 0x21f4221800700be 0x160218003000a)) (q (w 0x163401ac37d1ec5 0x27cc1bc40558726 0xb541ac889700aa 0xc00d8005110a) (w 0x52452240058086 0x72449c907309ca 0x11446c8b1503f2 0x10c001801b1176))) (q (q (w 0x19a022c6ff000a 0x1562c686ff004e 0x11402a80271165 0x10c00280030b1a) (w 0x10e4f9887c800b 0xc08b8003000a 0x78c0b283a4800b 0xdac4688347055e)) (q (w 0x21f40438f7d120e 0x280c48183c70c2e 0x6c001800d11be 0x1160008005062e) (w 0x230a02ac06d11b1 0x21e2013c58d004e 0x154013835d0896 0x1417b80030036))))) (q (q (q (q (w 0xc02180450dca 0x2a013c003022e 0xbdc001801b00aa 0x62005c045000a) (w 0xabc7a0838b0022 0x142c686171106 0x9c00580450002 0x13a005c0030086)) (q (w 0x2c44282d50c2e 0xc0068005004e 0x2dc001c87b0036 0x134c55a8062800b) (w 0x2e001801b0002 0x2c43c82670239 0x409986130a46 0xc28083930572))) (q (q (w 0x21dc43a801b1102 0xe4c2fc89768017 0x2c00d8a4700a2 0x107435a83e8801b) (w 0xccc6ee859b0246 0x11241b584d9116e 0x11842a282491166 0x3bfc4868523010e)) (q (w 0x6c0018001001a 0x1600288770016 0xc00085230039 0x3a40ab4005800a) (w 0x4a418b8523010e 0xc00080050017 0x1603980008007 0x2202006c5230001)))) (q (q (q (w 0x10dc24485410dba 0x1864058840f0a1e 0x1400081270006 0x340ac81970023) (w 0x360008127000a 0x6621a83f510fd 0x186430e8881081a 0x1f4276401b8006)) (q (w 0x7600186190002 0x13ca013c07d09e5 0x186400e88810036 0x400181fb001a) (w 0x6e12184f2801b 0x3600085230019 0x1502021c57b0005 0x103423184370912))) (q (q (w 0x4008801d0086 0x146cc40118162 0x34bc12288fe800b 0x2c411280050036) (w 0x1b8400186190c3e 0x1b8400880010252 0x148c00680010252 0x30ec1fd40058002)) (q (w 0x15046fe84930202 0x240938af3198a 0x2620686dd0a46 0x2400780270031) (w 0x2c40218dc1081a 0xc30e80010a46 0x19bc40e801a801b 0x1d5425d859f090e)))))) (q (q (q (w 0x3429181a10646 0xc000861f1106 0x21ea002c0050162 0x363c43b400d907e) (w 0x66002887a8023 0x45a00dc46110fd 0x187400d401d800a 0x74000c0030002)) (q (w 0x1ecc60a88788037 0x256440c8c310356 0x2d44b7858d0572 0x64000800300ee) (w 0x400a88870036 0x6c504887c8037 0x1c7200dc001000a 0x92c16686f3141a))) (q (w 0xfd40e68c470892 0x250c0508a951aae 0x187430f83c7126e 0x444281250d96) (w 0x6c2e98ef10dbe 0xc30c800505aa 0x1d8032 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1744949),(1,434216),(2,1761333),(3,15100207189),(4,9371986444118106775687),(5,118209782161448),(6,14363041916),(8,7084121750183130882103),(9,16980287575),(10,2089172),(11,1085491219684401192),(12,704565),(13,1490997),(14,15368945717),(16,1736830),(17,100609676443681),(18,12281937972),(20,1099002018432221337),(21,12953264180),(23,16175112405),(24,8412688191692588884104),(25,172884214058002178283541249954970136281120),(26,38387195238944507204976695),(27,8449401510561984184360),(28,83571205922840),(29,9372026980363983921367),(30,72846562295392469364818062),(31,1015895),(32,76473450434691447927611447),(35,959367886438342696),(37,56221839806623085169639464),(38,8449581680390435274804),(41,5192923329040936266926642786893864),(43,123154966519841),(44,69520577260744911948415016),(45,76473450493252543580921908),(52,1031442526463115316),(54,4685909891720541552693),(56,84121834545192),(58,9195020328),(60,1139543211977056444),(61,84121834528808),(65,1085494518218956945),(67,10268778536),(69,68725651185709),(72,15101255764),(73,8892371076208741384232),(74,65288783404191010264350866),(77,139102583701558),(78,77380144826435018595885209),(81,1967616586453945731687391428812817),(84,21104030036372685446239567487525290016),(87,139102583947390),(88,2089175),(91,1761406),(92,1085494519159070935),(93,12952436760),(94,472950223541218124266982146088),(96,16979255381),(98,4686035998007196393489),(99,127008962437172),(100,1040432129505288244),(102,1085494519158644788),(103,1842040971433844782),(104,968358592548855860),(107,7785350241959946649652),(113,68727664771117),(115,3099287203109908037636),(117,84122639949876),(121,1002760751408522934170427637764),(123,10268876852),(125,84122639835188),(126,65289853400911828973822004),(127,9076694401206528942132),(130,14295408692),(132,61578758774869),(141,633899658055117582038206939176),(149,7932969247590541787283),(150,968374534258720808),(151,10268180532),(161,8892303538159262834728),(162,604183958513105492052617633812),(166,7859137218253643218984),(174,69823915254531130474790952),(175,76473081454778373496119321),(177,1040457422433624104),(182,158475065629483205501621837831),(185,14228111444),(186,106115153920052),(190,74357940935341591244529716),(192,436900846740611104),(210,968375085693083700),(220,95118829191208),(223,90718635196456),(224,596759038729724023150615117876),(225,118209782145048),(229,125905155432500),(231,1026915284114505769),(241,100617059360808),(242,96218475716648),(243,127005338427432),(244,100616522227752),(245,127005875298344),(246,9335137992517187461333),(249,9298167925025503092800),(250,819750800901324841),(251,9298167936027263213632),(254,9298113859840010592280),(257,9372081013107238641757),(269,828759099600830504),(271,828753601908244520),(273,828759099466383400),(285,626466576952150700410548158672),(288,27808430162463454560198676),(289,1040455223477985413),(291,12819341489),(292,1085485721589063720),(294,8892199939422297325608),(296,9002857885867223064628),(297,16980295892),(299,69217054195936639607873588),(303,9799016488),(306,71335072812815776356147252),(316,9076766462650870865972),(324,14905261975772955222054),(326,14905478154053365456928),(332,106114751782952),(333,139103656788055),(334,132503030849576),(336,72846082535912671599255712),(337,69822218280196380820168744),(338,29017724939481407440912404),(343,132504104607784),(345,4685936918815998140438),(347,1099005318040944749),(351,314474553042879642188718202902),(354,12282388532),(355,12550823988),(357,563012082338471968),(361,1099010815733571789),(372,1824013929413140486),(373,846777896022474804),(374,9002857885867223318580),(375,9002857885867223187508),(376,9002839868169239298100),(377,2072790),(380,16980385985),(382,74355948497810652570968104),(385,8892159402077714448424),(387,106115287646248),(394,1032278),(396,101717106917416),(397,101717107744820),(398,101715093651496),(399,16980295893),(400,100064014549046),(405,2398355982997856133142),(408,4686035998007800537120),(412,8412710711890688999622),(428,117659959001142),(435,4575067281746565644332),(438,15101239429),(439,1098981124422664244),(440,139100906020916),(443,12953559092),(450,16980090932),(464,9445818460257711128752),(467,140200686117036),(473,689131016531525672),(483,8322211925),(486,8522967772538641825847),(487,1139543212245557412),(488,53332421566486),(490,1031427681042202664),(500,9224385468830550950035),(512,125909182669013),(523,38388006891179600975142974),(530,8523368657784919220356),(534,9298113876332685008950),(536,15101255893),(542,309518863434052967383548919812),(549,563017030140862524),(552,1085493414545752104),(560,15369674905),(563,314474553042879639991171342361),(567,990910129817182260),(569,38386973832974677137629204),(571,47832446869511),(572,47834259382294),(574,959372835851370548),(583,134155519828115),(584,53332153114644),(586,609140250887782074881512988724),(596,828759099600740392),(601,8892159400976323084328),(606,8302007711854148780084),(608,139104395829441),(609,8855446084306689687696),(618,125905154768936),(625,2576175541549510750351607013744722),(639,8522967772538641850423),(648,77378373754336014173110312),(663,9002839860471919697972),(664,8449347444823514849340),(670,609140250887782074881311670324),(673,9335083949869669654580),(678,972891882010124328),(686,1130530511204114494),(692,9076766458802043297844),(701,1884201),(748,53332153114692),(765,8302016736649012117639),(769,562985690569449504),(770,15053106176229332672544),(773,130857387475110),(776,6936804518167793008680),(797,572025878663061551),(798,69520023849405603923410984),(815,74356907868122318575288452),(816,4612122914325856264217),(819,8449437548705657290792),(820,8523364126693675565190),(829,8523224525002375233576),(834,534855084593248318369779728436),(835,1085494519158989007),(839,9445872508950931685428),(871,16980549684),(873,16443547700),(874,16443416628),(897,8302003220901925413017),(902,103914653884478),(926,139646366220380),(940,9335178527112722612397),(947,218254266122244),(952,3763487110844574400551),(981,3252519),(982,125357211312192),(993,563017030140936269),(1005,1098998720098902164),(1015,222657145061452),(1021,4685972942113311342617),(1038,1085494518890045575),(1054,9076838540038333038727),(1055,14295203927),(1099,1139528367697559616),(1107,8523368657784918974599),(1108,2576175530365655480172649411510297),(1158,131956831862838),(1162,69827377741886),(1170,1966121),(1173,3210111805282712813593),(1174,572024230267854903),(1176,67624126308374),(1179,139104327958615),(1182,69827377725500),(1186,633901773380059439514267467926),(1189,8117540287063797211188),(1194,119307280056404),(1210,1139543212245393460),(1211,69827377872958),(1213,1031448024155627655),(1214,4132561619850535206916),(1226,1966181),(1229,9445872508951536042172),(1230,3320765255823988736044),(1233,1098981675520647220),(1234,959370087072161844),(1242,990910129816936500),(1250,131953609588777),(1251,118761014739080),(1257,571992890495336480),(1260,1884273),(1262,140200551833772),(1266,33854018585804027250196524),(1267,69825498669118),(1273,15101231191),(1281,1144038014773264510),(1284,15101247700),(1287,118761551667348),(1288,571992890495352870),(1296,118761551667353),(1299,855785096552194183),(1301,139100905914420),(1308,16980091054),(1314,69827377856604),(1330,1035951623716372582),(1335,9002857885867558862900),(1337,9445872500154771898583),(1351,38388006891177951707627582),(1354,1139543212379906212),(1356,247720521641435143),(1359,17593863946245),(1363,572025879736918108),(1372,4649007398023202455628),(1378,139650863194285),(1384,972895730301067411),(1389,9445746381770670342318),(1407,1139511871801598004),(1408,132506654990502),(1409,846777894210412596),(1413,968391031027605556),(1420,1022420481855488052),(1422,1022418281489924148),(1427,27808430148951556166459412),(1433,959367887646474292),(1435,139101174472756),(1437,123709488275508),(1439,10000318516),(1441,73751743860435316169031732),(1475,1139543212245655604),(1477,140754468692020),(1482,65289927187891973176582196),(1490,139100503089204),(1493,1837530776884428881),(1498,628947897897719350260078379060),(1500,2287643990609495269397),(1502,15089819488501457166344),(1504,34088551653395),(1507,53332421550148),(1508,572010485097603104),(1509,572017630178107414),(1513,391851654649405465),(1518,122604070322238),(1523,69822679752751),(1528,828757999954894900),(1533,139100570148916),(1536,125909249073204),(1540,69825296998447),(1543,4132476041012858945552),(1544,990910679572701236),(1551,118209782145156),(1555,382828510462550021),(1559,69826370822199),(1560,69825297080375),(1561,69825297129531),(1567,103908211408928),(1569,572024229395554336),(1571,108312969494662),(1578,572024229395554366),(1586,33853944789827131569438764),(1587,33853944789827131770781740),(1589,1867817),(1590,563003286044188704),(1591,68725584339004),(1593,1819489987478298665),(1600,29319845718424221232062489),(1603,140754468642868),(1608,563003285440143392),(1609,8523413693779380682884),(1610,9445872508951535780027),(1613,1824027674583752780),(1614,1783495277937418316),(1641,68726255427661),(1645,454914145603756037),(1653,126459139260440),(1654,139100905013300),(1658,999917328870596761),(1666,141304224686144),(1672,103912372674652),(1673,563017027993190445),(1679,1824004580007124998),(1689,117108257234996),(1693,563000535318634528),(1702,436884899660742676),(1705,9445818456959444811991),(1720,117112150016204),(1726,9076770979996205965462),(1727,4685909894469454929945),(1728,572025878461554743),(1732,1139543212245663908),(1733,67625804152854),(1735,4686035998007800373303),(1752,139102516609076),(1760,127008022667411),(1761,9371513496330056687701),(1765,1099008066954502340),(1791,9335178535360133562461),(1797,8744783630414852522182),(1804,8523251547150365376678),(1817,15101280465),(1821,14832804046),(1829,391858251249369095),(1836,9076770979995400216723),(1840,125356539822121),(1849,4685756755037546512428),(1870,1837521980522930254),(1875,47833453633555),(1877,33539064520742),(1880,14295408774),(1883,139103322218702),(1895,47832447107091),(1896,563017029335531597),(1897,3209981195393813356548),(1908,999917878961823879),(1921,7896165820435117408342),(1937,67103352950413652806238343),(1943,13503521126143398363185),(1947,120960574496901),(1963,391843405828792327),(1968,4685909891719199383577),(1975,436884902143983641),(1977,68726725238869),(2025,1884261),(2032,68726725025851),(2041,55617340012335922936791142),(2045,1884388),(2077,68726725247027),(2099,1819489987813892140),(2151,138544975421525),(2159,508942495712141344),(2163,4685909891720541315093),(2169,1842018978516606982),(2195,4685909891720541560857),(2196,9335137994716412084388),(2203,12483657775),(2222,37782363340203724858834988),(2237,1867889),(2239,132506252427473),(2257,100061396803607),(2273,1966308),(2279,139654083887145)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2723430 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x1cf2013c00110f1 0x176404580e112fa 0x6401385550922 0x54001861d0c3e) (w 0x6200ec01d0002 0x400e887d13e6 0x1c036887c8033 0x6446b88e311fa)) (q (w 0x400a801b05ee 0x600180050c3a 0x1b7445384130cbd 0x163ae8c868007) (w 0x10d200cc00102f9 0x1a428d840f00ea 0xf3a00dc00107e2 0x36c200ec00109aa))) (q (q (w 0x16bc0024027860e 0x2cec00080048087 0x7400083b90162 0x40214005910a) (w 0x9e00080b1004e 0x9c43e82f910ed 0xc7c0028885003a 0x174c41e4005910a)) (q (w 0xfc4034851b0dba 0x430f861911fe 0x160068005005e 0x3600084d52251) (w 0x7600083711929 0x17aa013c00108a1 0x10e1a986231632 0x132022c0010175)))) (q (q (q (w 0xfc420085251c66 0x4097404d8002 0x1462308856809f 0x156017801b11cd) (w 0x175c30b801b1e05 0x6e000805509aa 0x3dba02ac30708f9 0x6246898c550066)) (q (w 0x152019c6e50726 0xacc23340558002 0xbc441405f822a 0x1fbc067828c80c3) (w 0x39c26784790c0a 0xb2c09e8a9f1eae 0xf440c48d4d21be 0x21da031c001022a))) (q (q (w 0x1354270806300aa 0x184028801b000a 0x16026887d0002 0x21d4002861f00c1) (w 0x87c1238a26800b 0x40f483190436 0xc6408286668037 0xbc47f404d8002)) (q (w 0x31c026861f0c32 0x992002c001000a 0xe1400086d31bfe 0xbe3188d890d7a) (w 0x95c522404d8002 0x7f4030c53100a3 0x54437804d110a 0x1354002831d10c2))))) (q (q (q (q (w 0x12c59f40638002 0x2c745158371053a 0x426a8d891632 0x3c03d863c80cf) (w 0x2914021853080d3 0x9c430886f03fa 0x221426a80050da6 0x54000806300ce)) (q (w 0xc7442b4043800a 0x29c26140638002 0x135457f888480cf 0x10dc4e3806680d7) (w 0x88c10f80591dd2 0x58c04381a500d2 0x426a86d30a5e 0x403040598a46))) (q (q (w 0x10c031805880c3 0x10e42b85af10f6 0x37046008009001d 0x16bc2bd80010ba6) (w 0x10e00280150086 0x21ea02cc00115fd 0x21e2021c8570086 0x1442254067800a)) (q (w 0x16bc00288c303ee 0x28aa028c0010dca 0x1a458c80710606 0x1b4c2978a951b12) (w 0xa6a036c00109aa 0x22141c98619079a 0x424271406f9b1e 0x26c21684c70dca)))) (q (q (q (w 0x175c03788b306b2 0x1be3388501000a 0x24c423c82e920cd 0x3b4c6c5835f1c96) (w 0x7c382870b2076 0x240c6e584910c46 0x131c272861907c6 0x237c4608dc3110a)) (q (w 0x1b4c013806f015e 0x10c00280150a02 0xc74035401f8002 0x79c10f406b8002) (w 0x363c043890d17e2 0x418e84d500d6 0x185c0ae890280d7 0x237c4838dc3110a))) (q (q (w 0x54280806b015e 0x24da035c001000a 0x473c6c788850c3e 0x10c00f806b138a) (w 0xe200fc005002a 0x7c42e886f1b1e 0x7e0218005002a 0x140444b84d500a1)) (q (w 0x230c1e3801511a2 0x14600080050056 0x291446583e3056d 0x1b4c028861909ca) (w 0xf1c263801511a2 0x225c2d788c303e6 0x400285010056 0x7e00f804310ae)))))) (q (q (q (q (q (w 0x1742de8bbd1d39 0x74c34c80370932 0x30bc7558c430c8e 0xcc3ad83670676) (w 0x13413f8be70472 0x16bc1c989d30782 0x19c40c483b9002a 0x4002806709aa)) (q (w 0x426a802e806f 0x37421e8bc6805f 0x34ec23a8b271572 0x80c3308c6d1922) (w 0x19c01b802f1212 0x62400280150bae 0xbc21640378ce2 0x22fa021c0051166))) (q (q (w 0xc840218061005e 0x7c00280371166 0x237a017c00109aa 0x80a01bc0151ec2) (w 0xdc0608c81224e 0x439c2394037802a 0x5401b88b31182 0x7646218f2e806f)) (q (w 0x31cc144833b185e 0x6241c989d30782 0x3cc18a8043906e 0x6240338a99184e) (w 0x1401b802f0ce2 0xa5a017c875003e 0x2ef40f080650c92 0x3a743d587670f82)))) (q (q (q (w 0x3aac6218c9d1936 0xd9c19d8c31185e 0x411c85550aa6 0x2eac3e08296809b) (w 0x90405190f31a3e 0x1342dc85bd0b1e 0x2f045f382390222 0x274c5e4832b0782)) (q (w 0xc54026c1890726 0xa44021405180ce 0x3cc8e7818913a6 0x19c0288a99184e) (w 0x21d40c48005002a 0x1400f8037005e 0x16f42c48c66805f 0x266a01bcc430b72))) (q (q (w 0x152c8678ced1a0a 0x10e000802f00ce 0x3b4427586a71771 0x279c62a8c6508aa) (w 0x38c5228e73006e 0x175c44286e50896 0x10c00f80670ce2 0xbc43b401f8002)) (q (w 0x7e000801f12ea 0xbac58c80d30289 0x436984d5060e 0x860028020806f) (w 0x2c0c007401f803e 0x10e00083771346 0x25da00fc01f10e9 0x29143148e730ce6))))) (q (q (q (q (w 0x7cc46788cd127a 0x1400a85af11a2 0xdc44240518002 0x19c028800106ee) (w 0x7c492802f003e 0x426a804a806f 0x12e1198299167e 0xbb436082c70eb2)) (q (w 0x33b443b830705d6 0x426a86d30a96 0xf8c2a1804a80a3 0x2c6406982c709d6) (w 0x2cdc18382eb05da 0x1354369805110ee 0x7c01b89250002 0x7e43a8067005e))) (q (q (w 0xc1c11180750085 0x426a86d3055e 0x2bfc07b8094805f 0x186422840378002) (w 0x10e000800510c2 0x4002845110c1 0x196c02d82f28097 0x22143a7801d0466)) (q (w 0x171200ec001019a 0xe4c4aa84bb17ba 0x5cc372802b1186 0x400288d5032e) (w 0xae002801f11b6 0x9a401e85bf0d31 0x102458081f504e6 0x112432c84ad103a)))) (q (q (q (w 0x235401585770ace 0x1446d88d9003e 0x10c46c804b003a 0x1443088db11aa) (w 0xc74036401d803e 0x12b4029402b8002 0x21943a7800d1d6e 0x36000801f0056)) (q (w 0xbc2015c00105d9 0x4177403d8002 0x12e00082ea8087 0x3aa028c0010209) (w 0x407d40538002 0x19600086ce80b7 0x1b4a033c0010da9 0x4162406b8002))) (q (q (w 0x1be00082c680db 0x252a038c0010395 0x453740738002 0x1ee0008b0a80ef) (w 0x39a03ec00106cd 0x4599407f8002 0x21600082508103 0x342044c0011685)) (q (w 0x44da408b8002 0x23e0008b86811b 0x2e5204ac0011715 0x45d240978002) (w 0x26e0008bb48133 0x268a04fc001167d 0x45fd40a18002 0x296000868e8147))))))) (q (q (q (q (q (q (w 0x39ca053c0011821 0x44d240ab8002 0x2be000853c815b 0x702058c001018d) (w 0x407f40b38002 0x2ee00080fc816b 0x11ba05fc0010d09 0x40ba40c18002)) (q (w 0x31e00080d68187 0xc6a065c0010199 0x407b40cd8002 0x3460008d32819f) (w 0xdba069c00106ed 0x40b640d58002 0x36600084d481af 0xc1a06dc0010639))) (q (q (w 0x401240dd8002 0x32600080c8804b 0x8a06fc001037d 0x418c40238002) (w 0x39600081b881c3 0x14ba073c0010ad1 0x41ea40e98002 0x3b6000866681d7)) (q (w 0x1442077c0010c21 0x425e40f18002 0x3d6000849481e7 0x46a07bc0010965) (w 0x409640f98002 0x3f6000814c81f7 0x1a2000c00104f1 0x1ac06d80e912f6)))) (q (q (q (w 0x36c02c406981b2 0x221406c800d10d6 0x31947f0400d8c32 0x1842ac855122ba) (w 0x25dc328864f1a26 0x5443786e50bae 0x21bc06c8393000a 0x340138005002a)) (q (w 0xbc42f400d803a 0x21f2006c027001a 0x18640064027803e 0x23c42fa8068801b) (w 0x74003887b003e 0x34435801f11e2 0x6489b400d8c32 0x9c05c88808033))) (q (q (w 0x74003887b001a 0x644ce400d804e 0x3dcc7f084490ab2 0x188c319847f148a) (w 0x191c0598d131b02 0x174c035839312ee 0x1b7434386e50196 0x3600688828033)) (q (w 0x9c00ec08f1109 0x21e420b806080b3 0x1861c9801f000a 0x2dc02c80d90a02) (w 0x21e400c857a80b3 0x9c02c801d000a 0x141294019816e 0x10441f4800e803b))))) (q (q (q (q (w 0x166305855d1602 0x1a9c09a8ed10549 0x74c034ca110602 0x186453282d300b2) (w 0x18403880d91152 0x21e4003801f00d6 0x16143728d130c8e 0x22144bb8d8108fe)) (q (w 0x545018393003a 0x640068027000a 0x340178876801b 0x9c05c857a801b) (w 0x14504400d801a 0x220c013800d000b 0x664ec800d90ea 0x19c401387210075))) (q (q (w 0x8ca006c019001a 0x14013401980de 0x27a002c021001a 0x38407680d90036) (w 0x15ea006c00501d6 0x16002800d0162 0x3540b48d1102f1 0x3964623802d028e)) (q (w 0x229c00184131afa 0x38ec442857b0dba 0x134c033857f0fb6 0x36c28e807b01a2) (w 0x3642b808d0a96 0x38ea00dc17702b5 0x6a00ec08d0492 0x229c00180bf0176)))) (q (q (q (w 0x134c71d801d0af6 0x215c046851d01a2 0x21e443d8883001a 0x3601988748007) (w 0x22140af80051ff5 0x21e40028c6b001a 0x21f4001887710f6 0x2b4042800e8007)) (q (w 0x152c060400d80ce 0x341a98025127a 0x1b463580e101f6 0x21ec0018879000a) (w 0x36002917a8007 0x30fc02540038006 0x36c334803100ae 0x21c004840d0106))) (q (q (w 0x21fc7fd861d0a46 0xe4c00288571106 0x21d400184e10e42 0x13443a4009801a) (w 0x2443e800518d6 0x8e403e40098006 0x2600488768037 0x2ac64e80d70ecd)) (q (w 0x1b9449e8cd301c6 0x2ac5e0401d99b6 0x1b9449e80e3003a 0x2454604801a803b) (w 0xe2c1e183c11866 0x1b8403681c3061e 0x394119401b8046 0x14c045804b0692)))))) (q (q (q (q (q (w 0x215a00fc0ef001e 0x21fa00dc01b019a 0x31c67a4021800a 0x6c2c28857019e) (w 0x2b140e7401b8386 0x2bc51c805b00ee 0x1b84066800101ce 0x92013c00500ca)) (q (w 0x303a016c02318da 0x198464880c5154e 0x163c012887f0aaa 0x140118bc9005a) (w 0x21f400480030036 0x932001c87b10ee 0x37c025400981ba 0x6e0568eb1001e))) (q (q (w 0x265403a81e50011 0x1bc072823310fe 0x37c00780510086 0x37406980a100aa) (w 0x3a004c00500ce 0x37407280df0256 0x2443c402d81f6 0x260028c6b0006)) (q (w 0x2452017c0450005 0x112c00e80e30156 0xe8200ec6e50aaa 0xabc3a884c1012a) (w 0x221430d8ffb1106 0x141dc887f003a 0x26004802f0006 0x3ec016809f0095)))) (q (q (q (w 0x7606e80d310ea 0x72016c0c310e9 0xe43e80030012 0xc004c00518d5) (w 0x28e400f400390f6 0x607d800101ce 0x3a00ec1290135 0x1cc0538d710816)) (q (w 0x14a40a18f370a9a 0x225c1c98034803f 0x4c001858d0a02 0x1eb2017c003110a) (w 0xbc6c78031800a 0x13fc46c402f8006 0x4c0018501112e 0xc1e38885005e))) (q (q (w 0x3dc00c80808027 0x4400140198126 0x2641ac40118026 0xc44280390a02) (w 0xa7425440138022 0xbe036808103c6 0x235c00280db1172 0x22e4011833110ce)) (q (w 0xce002861311f2 0x1b7c07e80f5001d 0x21c00c40358192 0x36c01780db1176) (w 0x23fc01a88bc8033 0x6606d80670032 0xa8c2c6818111b1 0x6443a858d0046))))) (q (q (q (q (w 0x232a00cc03310ae 0x217c45880310546 0xc009858d0032 0x941ac40138022) (w 0x4600180110a02 0x16ec062854f181d 0x6243e18c431afe 0x21dc37280030b1a)) (q (w 0xa008c0110026 0xc1e38879107e 0x18ec30180a88027 0xc2c686e50f86) (w 0x640118e608033 0x6600280031b1e 0x64002861d1191 0xb2008c0110026))) (q (q (w 0xc009804500be 0xe43e800d0022 0x354a008c0410891 0x1d3c28f84bb0476) (w 0x1e2009c00503da 0x11248bf85cd0e1a 0x1c0c75b40199d6e 0x39c00e80a5016a)) (q (w 0x1d3c0328721019a 0x251200ec6e10006 0x90c7058339183e 0x1d3c28f84bb081a) (w 0x1a41e14025800a 0xc2d78be704c2 0x24b46c0847f0726 0x36c014402d8dca)))) (q (q (q (w 0xc033843110c6 0xda017c0210c3a 0x148406d80a3032e 0xc644288570006) (w 0x29cc440809d0031 0x186444185210e9e 0xc442b83930006 0x21d200cc87b110a)) (q (w 0x1b84000401d803a 0x606d801d117a 0x21ac42e802519d5 0x600280030002) (w 0x7445e8129004d 0x442b83b90e42 0xbc442887b0032 0x3c8c04b83b28003))) (q (q (w 0x36c067819701e6 0xc48a85850a42 0x2c43a40198726 0x2443d80010032) (w 0x642b804f10ae 0x2212005c0131109 0x2c2cf859b0022 0xd5c4f2400b8006)) (q (w 0x344c547843f18de 0x16bc4bb8cd3005a 0xe4c01080010006 0x2c30980910dca) (w 0x324a000c0210006 0x10342128ad10d86 0x21d47fd851f0486 0x600280010006)))))))) (q (q (q (q (w 0x67406982a115b5 0xc15780dd0eaa 0x187400b88768017 0x21ec01080030002) (w 0x17413f867a8003 0x42c011813d0786 0x7ac186838b0622 0x4603680e10dbe)) (q (w 0xa2000c0011105 0x1c031887900ce 0x4e42b80010006 0x1fec15f85ff17a5) (w 0x8443a8bcb0726 0x21dc01f80012346 0x447e940178002 0x4601083b9002e))) (q (q (w 0x3e2005c00b002d 0x21dc44087550dbe 0x84001800b0c26 0x1c43c80670022) (w 0x2400980010006 0x11a000c00d1106 0x418a400381b6 0x260008886800f)) (q (w 0x10e40bb840b0111 0x1124255801f0a9a 0x288400180870fb6 0x14403380db0a52) (w 0x2e30980208007 0x38403683b105f9 0x1b404040118db6 0x3a008c01101c2)))) (q (q (q (w 0x283c1b6825f0bf6 0x3e028848f0fb6 0x215c00280032385 0x3a001c009002a) (w 0x11e43b8400580ce 0x1fc2678ea71d9e 0x4f454f892b08ee 0x3e08a81891a9a)) (q (w 0x3c43e85250009 0x2c43a801509c2 0xe0018009000e 0x448180110029) (w 0x2f40248eb0800b 0x19c072802b007a 0x3864004801513ba 0x2c00281eb1fe6))) (q (q (w 0x400180e100da 0x3dc1d3400390ee 0x34c00d80f100ea 0xc157874b01ba) (w 0x444181730012 0x138400a4001801a 0x8430e80090002 0x0)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H4 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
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
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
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
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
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
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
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
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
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
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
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
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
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
  have u53 := (R (R Z3975 u15 15) u79 79)
  have u117 := (R (R Z3976 u15 15) u79 79)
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
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2723430 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3701,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u52 Z993 52),Z1783,(R (R Z2620 u59 59) u179 179)⟩,⟨⟨Z184,(R (R Z3974 u15 15) u79 79),Z184,Z184⟩,Z1187,(R u37 Z1973 37),Z2888⟩,⟨⟨(R u78 Z502 78),Z4152,(R u78 Z502 78),(R u78 Z502 78)⟩,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2170,Z3168⟩,⟨(R u78 Z723 78),(R u78 Z1543 78),(R u78 Z2375 78),Z3418⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3774,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1040 u116 116),(R u100 Z1849 100),(R u52 (R Z2670 u36 36) 52)⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4035,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,Z1217,Z2026,(R u57 Z2925 57)⟩,⟨Z541,Z1428,Z2256,Z3211⟩,⟨Z822,(R Z1578 u15 15),Z2414,Z3491⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3872,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u21 Z1084 21),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R Z2802 u117 117)⟩,⟨⟨(R Z429 u137 137),Z4064,(R Z429 u137 137),(R Z429 u137 137)⟩,(R u57 Z1251 57),Z2057,(R u121 Z2941 121)⟩,⟨Z592,(R Z1470 u157 157),(R u101 Z2313 101),Z3263⟩,⟨Z924,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2475,Z3550⟩⟩,⟨⟨⟨Z147,Z3929,Z147,Z147⟩,(R u21 Z1142 21),(R u101 Z1934 101),Z2842⟩,⟨⟨Z479,Z4124,Z479,Z479⟩,Z1322,Z2117,(R u121 Z3041 121)⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),Z1518,(R Z2354 u14 14),Z3317⟩,⟨(R Z959 u17 17),Z1658,Z2560,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3746,(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R Z1010 u28 28) u148 148),(R u100 Z1797 100),(R Z2642 u116 116)⟩,⟨⟨(R (R Z272 u5 5) u14 14),Z4017,(R (R Z272 u5 5) u14 14),(R (R Z272 u5 5) u14 14)⟩,Z1193,(R u101 Z1986 101),Z2899⟩,⟨⟨Z509,Z4167,Z509,Z509⟩,Z1384,(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z796,Z1548,Z2385,Z3427⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3800,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1050 21),(R u100 Z1857 100),Z2768⟩,⟨⟨Z400,Z4043,Z400,Z400⟩,Z1222,(R u100 Z2042 100),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨Z548,Z1437,(R u100 Z2264 100),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z894,Z1584,(R Z2430 u79 79),Z3500⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3908,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1106 85),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2811⟩,⟨⟨(R u65 Z443 65),Z4071,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u121 Z1271 121),(R u57 Z2070 57),(R u121 Z2945 121)⟩,⟨Z598,(R u85 Z1487 85),Z2325,Z3298⟩,⟨Z928,Z1637,Z2485,Z3598⟩⟩,⟨⟨⟨Z158,Z3933,Z158,Z158⟩,(R u85 Z1156 85),(R u101 Z1939 101),(R Z2853 u117 117)⟩,⟨⟨(R u78 Z486 78),Z4131,(R u78 Z486 78),(R u78 Z486 78)⟩,Z1331,(R (R (R Z2141 u44 44) u58 58) u170 170),(R u57 Z3112 57)⟩,⟨(R (R Z670 u69 69) u79 79),Z1527,Z2361,Z3322⟩,⟨Z970,Z1732,(R Z2588 u116 116),Z3647⟩⟩⟩,⟨⟨⟨⟨Z35,Z3754,Z35,Z35⟩,Z1023,(R u100 Z1801 100),Z2646⟩,⟨⟨(R u78 Z291 78),Z4024,(R u78 Z291 78),(R u78 Z291 78)⟩,Z1200,(R u101 Z1997 101),(R Z2906 u116 116)⟩,⟨Z520,Z1391,Z2219,Z3200⟩,⟨(R (R Z801 u14 14) u15 15),Z1558,Z2394,Z3445⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3820,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1066 85),(R u100 Z1866 100),Z2790⟩,⟨⟨Z404,Z4050,Z404,Z404⟩,Z1227,(R u100 Z2048 100),(R u121 Z2933 121)⟩,⟨(R Z564 u79 79),(R Z1445 u124 124),(R u37 Z2278 37),Z3247⟩,⟨Z901,Z1597,Z2437,Z3519⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3914,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1111 85),(R u37 Z1908 37),Z2824⟩,⟨⟨Z455,Z4078,Z455,Z455⟩,Z1288,(R Z2086 u33 33),(R u121 Z2980 121)⟩,⟨Z612,Z1496,Z2335,Z3305⟩,⟨(R Z934 u81 81),Z1642,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3608⟩⟩,⟨⟨⟨Z175,(R (R Z3963 u15 15) u79 79),Z175,Z175⟩,(R u85 Z1166 85),Z1958,Z2859⟩,⟨⟨(R u78 Z492 78),Z4137,(R u78 Z492 78),(R u78 Z492 78)⟩,Z1338,Z2152,(R u121 Z3132 121)⟩,⟨(R u78 Z702 78),Z1533,Z2367,Z3327⟩,⟨Z981,(R u100 Z1752 100),Z2592,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3765,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1036,(R Z1817 u97 97),(R u60 (R u52 Z2656 52) 60)⟩,⟨⟨Z332,Z4030,Z332,Z332⟩,Z1213,Z2011,(R Z2910 u116 116)⟩,⟨Z532,Z1422,Z2250,Z3207⟩,⟨(R u78 Z817 78),Z1571,(R Z2408 u15 15),Z3473⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3825,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1078 21),(R (R u100 Z1870 100) u116 116),Z2794⟩,⟨⟨(R u1 Z414 1),Z4057,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u57 Z1239 57),Z2052,(R u121 Z2937 121)⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u21 Z1452 21),(R Z2299 u173 173),Z3259⟩,⟨Z920,Z1606,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3525⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3922,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1131 21),(R u37 Z1913 37),Z2838⟩,⟨⟨Z469,Z4117,Z469,Z469⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u121 Z2102 121),(R u121 Z3037 121)⟩,⟨Z616,Z1507,Z2346,(R Z3312 u124 124)⟩,⟨Z945,Z1654,(R u52 Z2544 52),Z3612⟩⟩,⟨⟨⟨(R u100 Z180 100),(R (R Z3970 u15 15) u79 79),(R u100 Z180 100),(R u100 Z180 100)⟩,(R u85 Z1170 85),(R u37 Z1969 37),Z2869⟩,⟨⟨(R u78 Z498 78),Z4144,(R u78 Z498 78),(R u78 Z498 78)⟩,Z1353,Z2166,(R u121 Z3144 121)⟩,⟨(R u78 Z718 78),Z1539,(R u78 Z2371 78),Z3376⟩,⟨(R Z988 u81 81),Z1758,(R u52 Z2601 52),Z3670⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3703,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u52 Z996 52),Z1785,Z2639⟩,⟨⟨(R u100 Z185 100),(R (R Z3977 u15 15) u79 79),(R u100 Z185 100),(R u100 Z185 100)⟩,Z1190,(R u37 Z1974 37),Z2889⟩,⟨⟨(R u78 Z503 78),Z4153,(R u78 Z503 78),(R u78 Z503 78)⟩,Z1372,Z2188,Z3178⟩,⟨Z777,Z1544,Z2376,Z3420⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3793,(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z1041 u116 116),(R u100 Z1851 100),Z2753⟩,⟨⟨Z372,Z4039,Z372,Z372⟩,Z1219,Z2031,(R u57 Z2926 57)⟩,⟨Z542,Z1431,(R u100 Z2258 100),Z3227⟩,⟨Z823,(R Z1579 u15 15),Z2416,Z3495⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3895,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1085 21),(R u101 Z1889 101),(R Z2803 u117 117)⟩,⟨⟨(R u65 Z434 65),Z4068,(R u65 Z434 65),(R u65 Z434 65)⟩,(R Z1256 u17 17),Z2061,(R u121 Z2942 121)⟩,⟨Z595,(R u85 Z1475 85),(R u101 Z2316 101),Z3292⟩,⟨Z925,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2482,Z3559⟩⟩,⟨⟨⟨Z149,Z3930,Z149,Z149⟩,(R u21 Z1143 21),(R u101 Z1936 101),Z2849⟩,⟨⟨(R Z480 u14 14),Z4125,(R Z480 u14 14),(R Z480 u14 14)⟩,Z1325,Z2135,Z3105⟩,⟨(R u78 Z650 78),(R Z1521 u14 14),Z2356,Z3318⟩,⟨Z967,Z1712,(R (R Z2566 u58 58) u178 178),Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3747,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1016,(R u100 Z1798 100),(R Z2643 u116 116)⟩,⟨⟨(R u78 Z284 78),Z4018,(R u78 Z284 78),(R u78 Z284 78)⟩,Z1196,(R u101 Z1987 101),Z2900⟩,⟨Z512,Z1388,(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z797,Z1553,Z2387,Z3428⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3810,(R u65 Z67 65),(R u65 Z67 65)⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u100 Z1859 100),Z2770⟩,⟨⟨Z401,Z4046,Z401,Z401⟩,Z1223,(R u100 Z2043 100),(R u121 Z2930 121)⟩,⟨Z554,(R Z1442 u124 124),(R u100 Z2267 100),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z897,Z1586,(R Z2432 u79 79),Z3501⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3909,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1107 85),Z1905,Z2814⟩,⟨⟨(R u65 Z446 65),Z4072,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u121 Z1274 121),(R u57 Z2074 57),(R u121 Z2977 121)⟩,⟨Z599,(R u85 Z1488 85),Z2329,Z3299⟩,⟨Z929,Z1638,Z2486,Z3601⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3936,(R Z164 u36 36),(R Z164 u36 36)⟩,(R u85 Z1157 85),(R u101 Z1940 101),(R Z2855 u117 117)⟩,⟨⟨Z488,Z4132,Z488,Z488⟩,Z1335,(R (R (R Z2143 u44 44) u58 58) u170 170),(R u57 Z3117 57)⟩,⟨(R u78 Z698 78),(R u78 Z1529 78),(R u78 Z2362 78),Z3323⟩,⟨Z971,(R (R Z1735 u33 33) u36 36),(R Z2589 u116 116),Z3649⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3755,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1026,Z1808,(R u60 (R u52 Z2649 52) 60)⟩,⟨⟨(R u78 Z293 78),Z4025,(R u78 Z293 78),(R u78 Z293 78)⟩,Z1202,(R u101 Z1998 101),(R Z2907 u116 116)⟩,⟨Z521,Z1392,Z2220,Z3204⟩,⟨(R u78 Z814 78),Z1560,Z2399,Z3447⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3821,(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R u100 Z1867 100) u116 116),Z2791⟩,⟨⟨Z405,Z4054,Z405,Z405⟩,Z1228,(R u100 Z2049 100),(R u121 Z2934 121)⟩,⟨Z565,(R Z1446 u124 124),(R u37 Z2281 37),Z3252⟩,⟨Z903,(R Z1600 u79 79),Z2439,Z3521⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3916,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1112 85),(R u37 Z1910 37),Z2826⟩,⟨⟨Z459,Z4114,Z459,Z459⟩,Z1294,(R u121 Z2093 121),(R u121 Z2981 121)⟩,⟨Z613,Z1500,Z2340,Z3306⟩,⟨Z936,Z1650,(R u121 Z2516 121),Z3609⟩⟩,⟨⟨⟨(R u100 Z176 100),(R (R Z3964 u15 15) u79 79),(R u100 Z176 100),(R u100 Z176 100)⟩,(R u85 Z1167 85),(R u37 Z1959 37),(R u52 Z2860 52)⟩,⟨⟨Z495,Z4139,Z495,Z495⟩,Z1339,Z2156,(R u121 Z3137 121)⟩,⟨(R u78 Z708 78),(R u78 Z1536 78),(R u78 Z2368 78),Z3328⟩,⟨Z982,(R u100 Z1753 100),(R Z2593 u116 116),Z3665⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3767,(R u1 Z41 1),(R u1 Z41 1)⟩,(R Z1037 u116 116),(R u100 Z1845 100),(R u60 (R u52 Z2658 52) 60)⟩,⟨⟨Z336,Z4032,Z336,Z336⟩,Z1214,Z2019,(R Z2911 u116 116)⟩,⟨(R Z533 u15 15),Z1423,(R u100 Z2251 100),Z3208⟩,⟨(R u78 Z818 78),(R Z1574 u15 15),Z2409,Z3475⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3854,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1080 21),(R u37 Z1873 37),Z2795⟩,⟨⟨(R u1 Z415 1),Z4058,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u57 Z1242 57),(R u100 Z2054 100),(R u121 Z2938 121)⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u21 Z1456 21),(R u101 Z2304 101),Z3260⟩,⟨Z921,Z1609,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3545⟩⟩,⟨⟨⟨Z139,Z3923,Z139,Z139⟩,(R u21 Z1133 21),(R Z1931 u166 166),Z2839⟩,⟨⟨Z473,Z4120,Z473,Z473⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),(R u121 Z2106 121),(R u121 Z3038 121)⟩,⟨Z617,Z1511,(R Z2351 u14 14),(R Z3313 u124 124)⟩,⟨Z953,Z1655,Z2551,Z3613⟩⟩,⟨⟨⟨Z181,(R (R Z3971 u15 15) u79 79),Z181,Z181⟩,(R u85 Z1171 85),(R u37 Z1970 37),(R u52 Z2878 52)⟩,⟨⟨Z499,Z4146,Z499,Z499⟩,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2167,(R u121 Z3150 121)⟩,⟨(R u78 Z719 78),(R u78 Z1540 78),Z2372,Z3388⟩,⟨Z989,(R Z1763 u97 97),(R u52 Z2604 52),Z3690⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3742,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1001,(R (R Z1788 u33 33) u36 36),Z2640⟩,⟨⟨(R u100 Z186 100),(R (R Z3979 u15 15) u79 79),(R u100 Z186 100),(R u100 Z186 100)⟩,Z1191,(R Z1983 u167 167),Z2894⟩,⟨⟨(R u78 Z504 78),Z4163,(R u78 Z504 78),(R u78 Z504 78)⟩,Z1373,(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z794,(R u78 Z1545 78),Z2382,Z3424⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3794,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1044 21),(R u100 Z1853 100),Z2764⟩,⟨⟨(R Z376 u136 136),Z4041,(R Z376 u136 136),(R Z376 u136 136)⟩,Z1220,(R Z2032 u36 36),(R u57 Z2927 57)⟩,⟨Z546,Z1432,(R u100 Z2260 100),Z3231⟩,⟨(R Z828 u79 79),Z1580,Z2420,Z3496⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z3897 u15 15) u79 79),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1103 85),(R u101 Z1891 101),(R Z2804 u117 117)⟩,⟨⟨(R u65 Z440 65),Z4069,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u121 Z1265 121),Z2064,(R u121 Z2943 121)⟩,⟨Z596,(R u85 Z1481 85),(R u101 Z2317 101),Z3293⟩,⟨Z926,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2483,Z3560⟩⟩,⟨⟨⟨Z152,Z3931,Z152,Z152⟩,(R u21 Z1144 21),(R u101 Z1937 101),Z2850⟩,⟨⟨(R Z481 u14 14),Z4126,(R Z481 u14 14),(R Z481 u14 14)⟩,Z1326,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u57 Z3106 57)⟩,⟨(R u78 Z651 78),(R Z1524 u14 14),Z2358,Z3319⟩,⟨Z968,Z1729,Z2574,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3749,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1017,(R u100 Z1799 100),(R Z2644 u116 116)⟩,⟨⟨(R u78 Z287 78),Z4019,(R u78 Z287 78),(R u78 Z287 78)⟩,Z1197,(R u101 Z1995 101),Z2901⟩,⟨Z515,Z1389,Z2217,Z3198⟩,⟨(R (R Z798 u14 14) u15 15),Z1554,Z2388,Z3430⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3816,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1060 85),(R u100 Z1862 100),Z2771⟩,⟨⟨Z402,Z4048,Z402,Z402⟩,Z1225,Z2045,(R u121 Z2931 121)⟩,⟨Z558,(R Z1443 u124 124),(R Z2272 u124 124),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z898,Z1588,(R Z2434 u79 79),Z3505⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3910,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1108 85),(R u37 Z1906 37),Z2815⟩,⟨⟨(R u65 Z447 65),Z4075,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u121 Z1277 121),(R u57 Z2076 57),(R u121 Z2978 121)⟩,⟨Z600,(R u85 Z1490 85),Z2330,Z3300⟩,⟨(R Z930 u81 81),Z1640,Z2487,Z3602⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3938,(R Z165 u36 36),(R Z165 u36 36)⟩,(R u85 Z1158 85),(R u101 Z1941 101),(R Z2856 u117 117)⟩,⟨⟨Z489,Z4133,Z489,Z489⟩,Z1336,Z2144,(R u57 Z3118 57)⟩,⟨(R u78 Z700 78),Z1530,(R u78 Z2365 78),Z3325⟩,⟨Z972,(R u100 Z1749 100),(R Z2590 u116 116),Z3651⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3756,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1027,Z1809,(R u52 Z2651 52)⟩,⟨⟨(R Z296 u69 69),Z4026,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1204,(R u101 Z2000 101),(R Z2908 u116 116)⟩,⟨Z522,Z1393,Z2221,Z3205⟩,⟨(R u78 Z815 78),Z1562,(R Z2404 u15 15),Z3449⟩⟩,⟨⟨⟨Z87,Z3823,Z87,Z87⟩,Z1076,(R (R u100 Z1868 100) u116 116),Z2792⟩,⟨⟨Z406,Z4055,Z406,Z406⟩,Z1230,(R u100 Z2050 100),(R u121 Z2935 121)⟩,⟨Z566,Z1447,(R u37 Z2284 37),Z3257⟩,⟨(R Z906 u17 17),(R Z1603 u79 79),Z2450,Z3522⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3917,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1129,(R u37 Z1911 37),(R Z2829 u53 53)⟩,⟨⟨Z462,Z4115,Z462,Z462⟩,Z1296,(R u121 Z2096 121),(R u121 Z2982 121)⟩,⟨Z614,Z1501,Z2341,Z3310⟩,⟨Z941,Z1651,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3610⟩⟩,⟨⟨⟨(R u100 Z177 100),(R (R Z3965 u15 15) u79 79),(R u100 Z177 100),(R u100 Z177 100)⟩,(R u85 Z1168 85),(R u37 Z1960 37),Z2862⟩,⟨⟨(R u78 Z496 78),Z4140,(R u78 Z496 78),(R u78 Z496 78)⟩,Z1340,Z2164,(R u121 Z3138 121)⟩,⟨(R u78 Z710 78),Z1537,Z2369,Z3351⟩,⟨(R Z983 u81 81),(R u100 Z1754 100),Z2594,Z3666⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3769,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1038 u116 116),(R u100 Z1846 100),(R u60 (R u52 Z2662 52) 60)⟩,⟨⟨(R (R Z347 u69 69) u79 79),Z4033,(R (R Z347 u69 69) u79 79),(R (R Z347 u69 69) u79 79)⟩,Z1215,Z2020,(R u57 Z2923 57)⟩,⟨(R Z534 u15 15),Z1425,Z2253,Z3209⟩,⟨(R u78 Z819 78),(R Z1576 u15 15),Z2411,Z3488⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3866,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1081 21),(R u37 Z1875 37),Z2796⟩,⟨⟨(R u1 Z420 1),Z4061,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u57 Z1245 57),(R u100 Z2055 100),(R u121 Z2939 121)⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u21 Z1458 21),(R u101 Z2310 101),Z3261⟩,⟨Z922,Z1620,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3546⟩⟩,⟨⟨⟨Z141,Z3924,Z141,Z141⟩,(R u21 Z1140 21),(R u101 Z1932 101),Z2840⟩,⟨⟨Z474,Z4122,Z474,Z474⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u121 Z2109 121),(R u121 Z3039 121)⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),Z1513,(R Z2352 u14 14),(R Z3315 u124 124)⟩,⟨Z954,Z1656,(R u52 Z2553 52),Z3632⟩⟩,⟨⟨⟨(R u100 Z182 100),(R (R Z3972 u15 15) u79 79),(R u100 Z182 100),(R u100 Z182 100)⟩,Z1180,(R u37 Z1971 37),(R (R Z2883 u64 64) u184 184)⟩,⟨⟨Z500,Z4147,Z500,Z500⟩,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2168,(R Z3155 u117 117)⟩,⟨(R u78 Z720 78),Z1541,(R u78 Z2373 78),Z3412⟩,⟨Z990,Z1765,Z2610,Z3694⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3745,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R u52 Z1008 52),(R u100 Z1796 100),(R Z2641 u116 116)⟩,⟨⟨(R u100 Z187 100),(R (R Z3980 u15 15) u79 79),(R u100 Z187 100),(R u100 Z187 100)⟩,Z1192,(R u101 Z1985 101),Z2895⟩,⟨⟨Z505,Z4164,Z505,Z505⟩,Z1375,(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z795,(R u78 Z1546 78),Z2383,Z3425⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3795,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1046 21),(R u100 Z1855 100),Z2767⟩,⟨⟨Z399,Z4042,Z399,Z399⟩,Z1221,(R Z2034 u36 36),(R u57 Z2928 57)⟩,⟨Z547,Z1434,Z2262,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z883,Z1583,Z2425,Z3498⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3902,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1104 85),(R u101 Z1895 101),Z2806⟩,⟨⟨(R u65 Z441 65),Z4070,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u121 Z1268 121),(R u57 Z2067 57),(R u121 Z2944 121)⟩,⟨Z597,(R u85 Z1482 85),(R u101 Z2320 101),Z3294⟩,⟨Z927,Z1636,Z2484,Z3561⟩⟩,⟨⟨⟨Z155,Z3932,Z155,Z155⟩,(R Z1154 u151 151),(R u101 Z1938 101),Z2852⟩,⟨⟨(R Z484 u14 14),Z4129,(R Z484 u14 14),(R Z484 u14 14)⟩,Z1328,(R (R (R Z2140 u44 44) u58 58) u170 170),(R u57 Z3111 57)⟩,⟨(R u78 Z654 78),(R Z1525 u14 14),(R u78 Z2359 78),Z3321⟩,⟨Z969,Z1730,Z2586,Z3645⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3752,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,Z1020,(R u100 Z1800 100),(R Z2645 u116 116)⟩,⟨⟨(R u78 Z288 78),Z4023,(R u78 Z288 78),(R u78 Z288 78)⟩,Z1199,(R u101 Z1996 101),Z2905⟩,⟨Z516,Z1390,Z2218,Z3199⟩,⟨(R (R Z799 u14 14) u15 15),Z1557,Z2390,Z3441⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3817,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1062 85),(R (R u100 Z1865 100) u116 116),(R Z2776 u53 53)⟩,⟨⟨Z403,Z4049,Z403,Z403⟩,Z1226,Z2046,(R u121 Z2932 121)⟩,⟨(R Z560 u79 79),(R Z1444 u124 124),Z2276,Z3246⟩,⟨Z900,Z1592,Z2435,Z3517⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3911,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1109 85),(R u37 Z1907 37),Z2823⟩,⟨⟨(R u65 Z450 65),Z4077,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u121 Z1280 121),(R u57 Z2080 57),(R u121 Z2979 121)⟩,⟨Z601,(R u85 Z1493 85),Z2332,Z3304⟩,⟨(R Z932 u81 81),Z1641,Z2488,Z3606⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3939,(R u100 Z174 100),(R u100 Z174 100)⟩,(R u85 Z1159 85),Z1957,(R Z2858 u117 117)⟩,⟨⟨(R u78 Z491 78),Z4134,(R u78 Z491 78),(R u78 Z491 78)⟩,Z1337,Z2147,(R Z3129 u53 53)⟩,⟨(R u78 Z701 78),(R u78 Z1532 78),Z2366,Z3326⟩,⟨Z980,(R u100 Z1750 100),(R Z2591 u116 116),Z3661⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3757,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1029,Z1811,(R u60 (R u52 Z2652 52) 60)⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z4027,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,Z1205,Z2009,Z2909⟩,⟨Z528,Z1421,Z2222,Z3206⟩,⟨(R u78 Z816 78),Z1566,(R Z2406 u15 15),Z3471⟩⟩,⟨⟨⟨Z88,Z3824,Z88,Z88⟩,(R u21 Z1077 21),(R (R u100 Z1869 100) u116 116),Z2793⟩,⟨⟨(R u1 Z408 1),Z4056,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1235,Z2051,(R u121 Z2936 121)⟩,⟨Z567,(R u21 Z1449 21),(R u37 Z2287 37),Z3258⟩,⟨(R Z908 u17 17),(R Z1605 u79 79),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3524⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z3919 u15 15) u79 79),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1130 21),(R u37 Z1912 37),Z2837⟩,⟨⟨Z463,Z4116,Z463,Z463⟩,Z1305,(R u121 Z2100 121),(R u121 Z3036 121)⟩,⟨Z615,Z1504,Z2343,(R Z3311 u124 124)⟩,⟨Z944,Z1653,Z2541,Z3611⟩⟩,⟨⟨⟨Z178,(R (R Z3966 u15 15) u79 79),Z178,Z178⟩,(R u85 Z1169 85),(R u37 Z1961 37),Z2863⟩,⟨⟨(R u78 Z497 78),Z4141,(R u78 Z497 78),(R u78 Z497 78)⟩,Z1341,Z2165,(R u121 Z3143 121)⟩,⟨(R u78 Z713 78),(R u78 Z1538 78),(R u78 Z2370 78),Z3357⟩,⟨(R Z985 u81 81),Z1755,(R u52 Z2600 52),Z3668⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3773,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z1039 u116 116),(R u100 Z1848 100),(R u60 (R u52 Z2665 52) 60)⟩,⟨⟨(R (R Z348 u69 69) u79 79),Z4034,(R (R Z348 u69 69) u79 79),(R (R Z348 u69 69) u79 79)⟩,Z1216,Z2025,(R u57 Z2924 57)⟩,⟨(R Z538 u15 15),Z1426,(R u100 Z2254 100),Z3210⟩,⟨Z821,(R Z1577 u15 15),Z2413,Z3489⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3868,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u21 Z1083 21),(R u37 Z1879 37),Z2797⟩,⟨⟨(R u1 Z421 1),Z4063,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u57 Z1248 57),(R u100 Z2056 100),(R u121 Z2940 121)⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u21 Z1461 21),(R u101 Z2311 101),Z3262⟩,⟨Z923,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2464,Z3548⟩⟩,⟨⟨⟨Z146,Z3925,Z146,Z146⟩,(R u21 Z1141 21),(R u101 Z1933 101),Z2841⟩,⟨⟨Z475,Z4123,Z475,Z475⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),(R Z2112 u97 97),(R u121 Z3040 121)⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),Z1515,(R Z2353 u14 14),(R Z3316 u124 124)⟩,⟨Z956,Z1657,(R u52 Z2557 52),Z3633⟩⟩,⟨⟨⟨(R u100 Z183 100),(R (R Z3973 u15 15) u79 79),(R u100 Z183 100),(R u100 Z183 100)⟩,Z1182,(R u37 Z1972 37),Z2887⟩,⟨⟨Z501,Z4150,Z501,Z501⟩,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2169,Z3158⟩,⟨(R u78 Z721 78),(R u78 Z1542 78),(R u78 Z2374 78),Z3415⟩,⟨Z992,Z1782,Z2613,Z3697⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
