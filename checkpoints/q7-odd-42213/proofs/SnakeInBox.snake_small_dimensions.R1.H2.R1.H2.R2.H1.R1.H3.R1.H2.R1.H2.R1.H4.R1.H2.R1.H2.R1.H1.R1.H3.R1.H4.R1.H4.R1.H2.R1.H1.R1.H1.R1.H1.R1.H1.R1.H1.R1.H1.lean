import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s1968701 : Store4 := (node (node (node (node (node (lf 57349) (lf 15906218125) (lf 9076798002144061571270) (lf 3277117)) (node (lf 1171471) (lf 9076653869361651826838) (lf 123710025097375) (lf 86871619387416)) (node (lf 118207768879239) (lf 1630403) (lf 139104127590605) (lf 13087604776)) (node (lf 303139) (lf 15906480325) (lf 1139548161054703836) (lf 16107724912))) (node (node (lf 13221568645) (lf 132503030849705) (lf 977398781112287384) (lf 3293515)) (node (lf 10403111059) (lf 1531963) (lf 123709823844560) (lf 10201579544)) (node (lf 1261025489527668744) (lf 7822338331541218279556) (lf 132507057660081) (lf 109963242962996)) (node (lf 125906229502117) (lf 1712209) (lf 1024113) (lf 123159530176596))) (node (node (lf 13355835527) (lf 3691405331) (lf 68725718556701) (lf 3514795)) (node (lf 86321931657349) (lf 1564735) (lf 6912794663) (lf 100066161770526)) (node (lf 120407194820755) (lf 7896134315035445444742) (lf 2056439) (lf 123157516910646)) (node (lf 127005875298439) (lf 14698586323) (lf 3383707) (lf 15772418144))) (node (node (lf 92919001325701) (lf 1098979476296319124) (lf 139103053717661) (lf 3277179)) (node (lf 30238247673875) (lf 1581121) (lf 925737) (lf 12885426211)) (node (lf 1302559) (lf 972891882211819656) (lf 16443416757) (lf 138551351017536)) (node (lf 828755251310133384) (lf 121510330671253) (lf 3309863) (lf 16912449643)))) (node (node (node (lf 1106053) (lf 11879702695) (lf 9076798002144061472918) (lf 3178821)) (node (lf 927837190414786694) (lf 101717107974297) (lf 1004422578034032798) (lf 100065759117336)) (node (lf 118209782145171) (lf 55531042054213) (lf 9298226494919463764140) (lf 123156577386536)) (node (lf 1351717) (lf 8707854109071898083468) (lf 1139548161054703836) (lf 1597566))) (node (node (lf 11074183301) (lf 132503030833321) (lf 14967087323) (lf 3424597)) (node (lf 14161240211) (lf 4228341787) (lf 1876069) (lf 105563585773596)) (node (lf 828746454143238280) (lf 47833655336967) (lf 1085498367919390896) (lf 125356405981236)) (node (lf 1026915284316102788) (lf 123709085573265) (lf 925761) (lf 131955623329876))) (node (node (lf 1122313) (lf 12550856883) (lf 123709890977949) (lf 3178857)) (node (lf 117110136316053) (lf 69823216672815) (lf 1108016365720846502) (lf 109961766567966)) (node (lf 981871590655615122) (lf 40136939708425) (lf 2056419) (lf 138550679928886)) (node (lf 2751782949) (lf 14698569875) (lf 3408153) (lf 126459138850916))) (node (node (lf 110512261243017) (lf 1499191) (lf 69825498701911) (lf 3506559)) (node (lf 47830433718279) (lf 106115624272048) (lf 1007723) (lf 14362001443)) (node (lf 855771350710796430) (lf 1695949) (lf 16577650871) (lf 14227767363)) (node (lf 10994736881380318609442) (lf 9002984002601856041108) (lf 3309867) (lf 16107159664)))) (node (node (node (lf 1597575) (lf 12819226791) (lf 123709622509769) (lf 3211591)) (node (lf 936845489248256140) (lf 106115288703145) (lf 12986944728738600452128) (lf 116558433779736)) (node (lf 118209782145159) (lf 125907840344261) (lf 132507191861423) (lf 15771959336)) (node (lf 55528894341157) (lf 14966989007) (lf 8523604031) (lf 125357748158536))) (node (node (lf 1105927) (lf 132504104607913) (lf 14967070931) (lf 3359063)) (node (lf 46731190542357) (lf 16845856923) (lf 125909316706469) (lf 117658213859356)) (node (lf 972878684850651272) (lf 113812943986823) (lf 1007667) (lf 138550545711156)) (node (lf 30239321546759) (lf 123709085556881) (lf 3195139) (lf 125358687682646))) (node (node (lf 22541666230281) (lf 1482805) (lf 123709890928845) (lf 3359091)) (node (lf 117110136283269) (lf 106115691405471) (lf 843877) (lf 125354929586206)) (node (lf 1286173) (lf 114912455614661) (lf 1859763) (lf 109964048269376)) (node (lf 92919941079177) (lf 1531274456545771540) (lf 3522845) (lf 138553766936676))) (node (node (lf 7379454317793767399558) (lf 1396149973036613654) (lf 52232909938719) (lf 109960827043856)) (node (lf 47832446984199) (lf 106115624272048) (lf 2056427) (lf 1925155)) (node (lf 53328528793629) (lf 1794255) (lf 16980599003) (lf 15033172035)) (node (lf 128655344124076) (lf 1540282755446358086) (lf 3424565) (lf 128655344124076)))) (node (node (node (lf 4630585349) (lf 16040452239) (lf 123709622493337) (lf 3408201)) (node (lf 10134659219) (lf 864792845495992488) (lf 1013431976714764496) (lf 126454038577176)) (node (lf 1253401) (lf 125907571875973) (lf 1974385) (lf 100067638165556)) (node (lf 125905692598437) (lf 16040714439) (lf 1040497) (lf 131954818023496))) (node (node (lf 10134560903) (lf 1466419) (lf 9224371956933029675162) (lf 3539287)) (node (lf 117108257235091) (lf 33538661785629) (lf 1062975421309026468) (lf 138548935098396)) (node (lf 120407194837147) (lf 127008023109831) (lf 2056437) (lf 13087719478)) (node (lf 127005875314855) (lf 132506252353681) (lf 3326211) (lf 138552827412566))) (node (node (lf 92919001325703) (lf 1387141674136010772) (lf 123709890863261) (lf 3449251)) (node (lf 7822230218758660702340) (lf 105015911309471) (lf 925797) (lf 10604232734)) (node (lf 120956816408724) (lf 972891882211819716) (lf 16980549845) (lf 125357211287616)) (node (lf 97318121808009) (lf 121510599237829) (lf 3260709) (lf 138553901154406))) (node (node (lf 95118293082253) (lf 7010591510958326464662) (lf 123710025195735) (lf 131951059927056)) (node (lf 87421443301511) (lf 581699) (lf 132507057823917) (lf 98967321215016)) (node (lf 18143888220177) (lf 14027432133) (lf 2072701) (lf 15435874371)) (node (lf 11879686309) (lf 122610110881991) (lf 3408183) (lf 11879686309))))) (node (node (node (node (lf 286725) (lf 1062946280693858444) (lf 8191327264458147414166) (lf 3277119)) (node (lf 113810124972175) (lf 9076653868811560468630) (lf 122610245099679) (lf 10200834072)) (node (lf 118209782161559) (lf 1728707) (lf 139104127590573) (lf 109962437656616)) (node (lf 319523) (lf 13758931085) (lf 139105000128748) (lf 16912449603))) (node (node (lf 10000375941) (lf 106114751783057) (lf 6376104027) (lf 3342667)) (node (lf 12013723795) (lf 4228358203) (lf 106993846205060452603936802) (lf 10469269532)) (node (lf 84122774184073) (lf 8412634141899923931268) (lf 132507124990160) (lf 116560312827956)) (node (lf 125906229436549) (lf 123709085573321) (lf 1024097) (lf 125358553464916))) (node (node (lf 11208417415) (lf 12282405043) (lf 105181121531399715726917660) (lf 3539297)) (node (lf 117108525703317) (lf 35738356211743) (lf 135805726941383) (lf 105563719991326)) (node (lf 120409073901723) (lf 8486430125394151096454) (lf 2023651) (lf 125356540198966)) (node (lf 819750800968704134) (lf 14295916691) (lf 3326217) (lf 131956428636256))) (node (node (lf 110511187370117) (lf 9002839869819446395028) (lf 139103053652125) (lf 3416479)) (node (lf 47830433718291) (lf 4362592317) (lf 598057) (lf 1597475)) (node (lf 52231030448159) (lf 972891882211803272) (lf 1135041811574325428) (lf 12885934144)) (node (lf 828759099802173576) (lf 9003002018649834406084) (lf 3326247) (lf 1032299)))) (node (node (node (lf 1204357) (lf 12819243183) (lf 9076798001593970114710) (lf 3227973)) (node (lf 927837191354310790) (lf 106115288719529) (lf 1843297) (lf 105563317338136)) (node (lf 100615985488007) (lf 55531042021381) (lf 1957999) (lf 125355600674856)) (node (lf 29140078370853) (lf 1695823) (lf 139104597410012) (lf 116561655005256))) (node (node (lf 13221666949) (lf 106114751766673) (lf 14832853203) (lf 3473749)) (node (lf 7748434236364146507923) (lf 12819325083) (lf 6778806309) (lf 10469531676)) (node (lf 972861642219094152) (lf 98531217785703672605851654) (lf 132507124760752) (lf 126455917625396)) (node (lf 1026919682631049348) (lf 123709085556937) (lf 794689) (lf 138552693194836))) (node (node (lf 22541666164743) (lf 12282388627) (lf 139103053766869) (lf 3211625)) (node (lf 99516339626117) (lf 69823216672799) (lf 1071983720075411622) (lf 116558836432926)) (node (lf 981886983952629915) (lf 4899528713) (lf 2056403) (lf 12214845494)) (node (lf 2751782921) (lf 8043744303020015894674) (lf 3490073) (lf 15301697636))) (node (node (lf 6198790635083801870468) (lf 1396149973036711974) (lf 53332690001951) (lf 3539327)) (node (lf 47832447000599) (lf 106115624272048) (lf 1941739) (lf 15033172003)) (node (lf 999903581552459918) (lf 1679555) (lf 2056315) (lf 14228676692)) (node (lf 1433773) (lf 9003002017000365523092) (lf 3457327) (lf 16912466044)))) (node (node (node (lf 1597587) (lf 11745419407) (lf 123709622509721) (lf 3293511)) (node (lf 936845489248256136) (lf 106115288703129) (lf 123710025212113) (lf 117657945423896)) (node (lf 6715326495144419672198) (lf 112713432342661) (lf 131407143362735) (lf 131952670539816)) (node (lf 88255274378863047984037892) (lf 16040730831) (lf 14093884496544365527102) (lf 126457259802696))) (node (node (lf 2617319431) (lf 132503030800529) (lf 14967070875) (lf 3408215)) (node (lf 46732801155093) (lf 1126004372998078618) (lf 130307497435301) (lf 123155772080156)) (node (lf 1269787) (lf 127008023060679) (lf 679987) (lf 12080627764)) (node (lf 56628540203047) (lf 132506252353737) (lf 3227907) (lf 126458199326806))) (node (node (lf 40133852274697) (lf 1387141674136125476) (lf 139103322218709) (lf 3391859)) (node (lf 6641530511650192507012) (lf 106115691372719) (lf 925799) (lf 126454441230366)) (node (lf 85837127537679366701088780) (lf 119310502125765) (lf 1728691) (lf 116561118134336)) (node (lf 101716705222823) (lf 1531270608053633044) (lf 3178789) (lf 15301853284))) (node (node (lf 7379454317793767399556) (lf 105015777091751) (lf 69825364418639) (lf 117657408552976)) (node (lf 87421443301523) (lf 12953518256) (lf 1941613) (lf 16107044899)) (node (lf 18144022437905) (lf 1794243) (lf 16980598971) (lf 15033983072)) (node (lf 1417261) (lf 1540282755446358038) (lf 3506485) (lf 1417261)))) (node (node (node (lf 9463472261) (lf 8781505959783715618958) (lf 119311307448473) (lf 3457353)) (node (lf 10403094675) (lf 833265998702641304) (lf 123709958095064) (lf 10201423896)) (node (lf 1261025489527685140) (lf 125908377247941) (lf 132507192107217) (lf 105565196386356)) (node (lf 99517145063557) (lf 16040845519) (lf 1040481) (lf 138551887888456))) (node (node (lf 11208302727) (lf 3691421747) (lf 1810525) (lf 3277149)) (node (lf 99516339626131) (lf 68723570810925) (lf 1099004218327990436) (lf 10470015004)) (node (lf 120407060603027) (lf 118211393151111) (lf 2007267) (lf 109963377180726)) (node (lf 127004935774343) (lf 8855378520966094717072) (lf 3350935) (lf 14362329174))) (node (node (lf 110511187370119) (lf 101716973625493) (lf 139103322218653) (lf 3162491)) (node (lf 7822230220957683957892) (lf 105015642808479) (lf 827465) (lf 11274616867)) (node (lf 120956816408716) (lf 7969930299079227113608) (lf 16980549813) (lf 126456722931776)) (node (lf 101716168319113) (lf 121510599237781) (lf 3326245) (lf 15436071014))) (node (node (lf 918828891648401540) (lf 9076653869361651925158) (lf 123710025195679) (lf 138548129792016)) (node (lf 100615985504407) (lf 680003) (lf 139104396091597) (lf 100066832859176)) (node (lf 35736342732825) (lf 14832771277) (lf 8389615677) (lf 15436636262)) (node (lf 15906250925) (lf 119311441649815) (lf 3506487) (lf 15906250925))))) (node (node (node (node (lf 548869) (lf 4228243495) (lf 9076798002144061571222) (lf 3350935)) (node (lf 113810124955783) (lf 106115288719541) (lf 122609976598687) (lf 92369177608216)) (node (lf 100615985488019) (lf 1859779) (lf 8855504637150434525356) (lf 116559507521576)) (node (lf 417827) (lf 15906611405) (lf 139105000128732) (lf 16913031292))) (node (node (lf 11074117765) (lf 132504104607919) (lf 8255152219) (lf 3375445)) (node (lf 14161207443) (lf 4094124083) (lf 15504023779) (lf 92369446043676)) (node (lf 101715094462613) (lf 8412670172895966150788) (lf 132507124990128) (lf 117659824472116)) (node (lf 810742502202318980) (lf 132505178595529) (lf 1024065) (lf 126458065109076))) (node (node (lf 13355901063) (lf 12550840499) (lf 123709890978005) (lf 3342691)) (node (lf 99516071190661) (lf 34638576148511) (lf 131407143297191) (lf 10603749406)) (node (lf 120409073868947) (lf 8486466157489704943750) (lf 2023635) (lf 126456051843126)) (node (lf 1035923583082487942) (lf 14698602707) (lf 3490067) (lf 138553498501216))) (node (node (lf 110512261111941) (lf 1098977826827436180) (lf 9298167940976811278492) (lf 3441021)) (node (lf 30238650343447) (lf 4362575905) (lf 13282160192310947151912) (lf 13422362659)) (node (lf 122606218076311) (lf 745539) (lf 16577781975) (lf 13422362691)) (node (lf 828759099802157192) (lf 8117540287063797563540) (lf 3244331) (lf 1925246)))) (node (node (node (lf 1597573) (lf 11879702671) (lf 123709622509781) (lf 3260741)) (node (lf 792713258540826760) (lf 106115288719513) (lf 6510338141) (lf 10201096216)) (node (lf 118208171532423) (lf 97926681079912863791333380) (lf 132507192058063) (lf 126455112319016)) (node (lf 29139809902597) (lf 6375989319) (lf 8523833439) (lf 117661166649416))) (node (node (lf 13221798021) (lf 132504104607917) (lf 16846135515) (lf 3490133)) (node (lf 1220629) (lf 16845889723) (lf 6778560549) (lf 109961632350236)) (node (lf 972878684850667668) (lf 118211393167559) (lf 132506990543024) (lf 12080472116)) (node (lf 1368103) (lf 132505178579145) (lf 3162371) (lf 14228111444))) (node (node (lf 40133852209159) (lf 12550824083) (lf 121510733455517) (lf 3285391)) (node (lf 117108525670533) (lf 96114251527134608856825886) (lf 1108012517094375590) (lf 117658348077086)) (node (lf 981886983818403986) (lf 4899512329) (lf 2056371) (lf 12885450816)) (node (lf 2751766537) (lf 1744981) (lf 3522841) (lf 15772450916))) (node (node (lf 7379382255801213173892) (lf 1396149973036711958) (lf 69825498701855) (lf 92368640737296)) (node (lf 47832446984211) (lf 12953567416) (lf 1958123) (lf 15301640227)) (node (lf 999903581552427150) (lf 1794253) (lf 8523849851) (lf 14362001475)) (node (lf 1532077) (lf 9003002018649834291348) (lf 3375413) (lf 1532077)))) (node (node (node (lf 106662426886276) (lf 16040452263) (lf 119311441666201) (lf 3342663)) (node (lf 936845489248239752) (lf 101716973658265) (lf 123710025179345) (lf 123155503644696)) (node (lf 7895918115861830975622) (lf 125908377215173) (lf 1080995317913600174) (lf 138549740404776)) (node (lf 99517413531813) (lf 14027448463) (lf 1040509) (lf 13422649416))) (node (node (lf 4764803079) (lf 132504104607889) (lf 14698569883) (lf 3473751)) (node (lf 46732801187861) (lf 33539064504349) (lf 1099008066820260036) (lf 125354795368476)) (node (lf 10404369013426501156891) (lf 118210990497927) (lf 1666398938913718322) (lf 105565330604086)) (node (lf 88859811084653856798556166) (lf 123709085524113) (lf 3252619) (lf 15772336214))) (node (node (lf 79791760605864921497911300) (lf 1387141674136125460) (lf 123709890928797) (lf 3506547)) (node (lf 7822122132367603810436) (lf 106115691372703) (lf 843849) (lf 131951999451166)) (node (lf 85837127663781805736280084) (lf 119311039013061) (lf 9224480056518695862450) (lf 117660629778496)) (node (lf 101716168335497) (lf 12544200348022960848916) (lf 3195173) (lf 15435915366))) (node (node (lf 42333143965709) (lf 105015777091735) (lf 52232641437727) (lf 123154966773776)) (node (lf 100615582834835) (lf 1597507) (lf 139104396091621) (lf 16912449571)) (node (lf 35736342749209) (lf 1053962173398220994) (lf 16846119099) (lf 15301640259)) (node (lf 4094009381) (lf 1540278906820018198) (lf 3522869) (lf 4094009381)))) (node (node (node (lf 10000343173) (lf 1450033) (lf 123709622395033) (lf 3244363)) (node (lf 12013707411) (lf 864792845495894168) (lf 123709958095056) (lf 131951596797976)) (node (lf 1261021641035644936) (lf 125908377182341) (lf 132507192107185) (lf 12080144436)) (node (lf 125906229469349) (lf 16040714383) (lf 1040449) (lf 13422805064))) (node (node (lf 13355786375) (lf 3557187603) (lf 68725987057749) (lf 3318163)) (node (lf 117108525670547) (lf 68723570810909) (lf 1099008066820014244) (lf 10603487262)) (node (lf 120409073885339) (lf 127007486173319) (lf 2007251) (lf 116560447045686)) (node (lf 127005875364007) (lf 5839167571) (lf 3416479) (lf 125359358771296))) (node (node (lf 110512261111943) (lf 828761849185206420) (lf 139103053717709) (lf 3187075)) (node (lf 7822230220957885309060) (lf 864796144299262110) (lf 827433) (lf 12080021539)) (node (lf 990878240020267148) (lf 936859236700815496) (lf 16443547861) (lf 15772155968)) (node (lf 828759099802173604) (lf 119311307415701) (lf 3162407) (lf 16107044971))) (node (node (lf 918828892453732493) (lf 9076653869361651925142) (lf 123710025162959) (lf 9664708624)) (node (lf 118208171548823) (lf 811075) (lf 139104396091565) (lf 105564391079976)) (node (lf 53328528777241) (lf 15906513101) (lf 8389369917) (lf 1925187)) (node (lf 11611185293) (lf 122609976533143) (lf 3522871) (lf 11611185293))))) (node (node (node (node (lf 9518817198302440767492) (lf 91277957943850287122137102) (lf 9076770979996205891734) (lf 3547567)) (node (lf 113811198828687) (lf 101717107974313) (lf 1008928926708908190) (lf 98966247473176)) (node (lf 118208171532435) (lf 1613893) (lf 9298240007368015970476) (lf 117659019165736)) (node (lf 811043) (lf 15906480269) (lf 139105000063196) (lf 1032259))) (node (node (lf 13221601413) (lf 106114751766697) (lf 6376087635) (lf 3391829)) (node (lf 12013756563) (lf 8254890043) (lf 1053968771944571074) (lf 98966515908636)) (node (lf 119309428007061) (lf 1630279) (lf 1085498367919390896) (lf 123157382692916)) (node (lf 1026919682631073957) (lf 132506252353743) (lf 925793) (lf 15772319828))) (node (node (lf 13356032135) (lf 12148170899) (lf 139103322218715) (lf 3457381)) (node (lf 117108257235077) (lf 34638307647519) (lf 1108016365720846534) (lf 13087522846)) (node (lf 837756402579759250) (lf 1646665) (lf 2023603) (lf 131953610063926)) (node (lf 1384489) (lf 14430134419) (lf 3375385) (lf 15033417824))) (node (node (lf 110512261177481) (lf 1098979476296204436) (lf 1826911) (lf 3383707)) (node (lf 47830836387863) (lf 106115691389105) (lf 876643) (lf 14227767331)) (node (lf 122608365592731) (lf 12175328519692063703106) (lf 16577781943) (lf 13423370312)) (node (lf 483363) (lf 9003002018649834406036) (lf 3260715) (lf 138554572243056)))) (node (node (node (lf 1204359) (lf 16040468655) (lf 119311441764553) (lf 3342661)) (node (lf 936828446616682632) (lf 101717107875993) (lf 6510338081) (lf 109961363914776)) (node (lf 118209782210711) (lf 117111747322053) (lf 132507192058031) (lf 11275165736)) (node (lf 55528894308389) (lf 14027448519) (lf 8523735135) (lf 123158724870216))) (node (node (lf 7231862348606289805445) (lf 106114751733905) (lf 14832853147) (lf 3539285)) (node (lf 29139004497941) (lf 12550824091) (lf 13134568224772871192612) (lf 116558702215196)) (node (lf 972878684850667656) (lf 127007486189767) (lf 1007699) (lf 131953475846196)) (node (lf 30239724216359) (lf 132506252353741) (lf 3187075) (lf 123159664394326))) (node (node (lf 22541666164741) (lf 837769598330101906) (lf 139103053766813) (lf 3482023)) (node (lf 117110136348821) (lf 106115691405495) (lf 1108016365720617126) (lf 123155906297886)) (node (lf 981886983952621714) (lf 12101424440460528091144) (lf 1859795) (lf 13087801408)) (node (lf 97318121824421) (lf 1531274456545771588) (lf 3326235) (lf 131956697071716))) (node (node (lf 7379454313395251101828) (lf 1396146124410372118) (lf 69825364451415) (lf 9664225296)) (node (lf 47832447049751) (lf 12953567408) (lf 1925347) (lf 15435874339)) (node (lf 18144022470681) (lf 1695939) (lf 114248139091603012690067514) (lf 14362894422)) (node (lf 1532079) (lf 1761367) (lf 3391797) (lf 1532079)))) (node (node (node (lf 1089541) (lf 16040583343) (lf 123709622493385) (lf 3375433)) (node (lf 82814444134824463330082835) (lf 106115288604825) (lf 1013431976714764496) (lf 125354526933016)) (node (lf 7896026205551422750854) (lf 117111478853765) (lf 1076488969238724782) (lf 11275321384)) (node (lf 95119098552453) (lf 14966972615) (lf 8523849825) (lf 15772221512))) (node (node (lf 4765048839) (lf 8855234388183685070992) (lf 16846119067) (lf 3490135)) (node (lf 99516071190675) (lf 35738221977629) (lf 1099008066820260004) (lf 131951865233436)) (node (lf 102815008792731) (lf 127007083520135) (lf 2023669) (lf 12214362166)) (node (lf 127005338443943) (lf 132505178546321) (lf 3293443) (lf 131955757547606))) (node (node (lf 110510650499207) (lf 1387137825643986964) (lf 139103322218701) (lf 3252619)) (node (lf 7822230220957885309074) (lf 106115691307167) (lf 843817) (lf 138549069316126)) (node (lf 121506572230805) (lf 119310502109321) (lf 16980549861) (lf 123158187999296)) (node (lf 101716705222821) (lf 1531274456545656852) (lf 3227941) (lf 131956831289446))) (node (node (lf 86321394720901) (lf 101717107859607) (lf 69825364418591) (lf 125353990062096)) (node (lf 118207768879251) (lf 565315) (lf 132507057823949) (lf 1032227)) (node (lf 53328528793625) (lf 6241755205) (lf 1135045110511911098) (lf 15302418532)) (node (lf 4094009357) (lf 1540282755446259734) (lf 3359031) (lf 4094009357)))) (node (node (node (lf 11074084997) (lf 106114751783081) (lf 1008925627905638552) (lf 3260747)) (node (lf 14161191059) (lf 864792845361676440) (lf 123709958062288) (lf 138548666662936)) (node (lf 1261025489527685128) (lf 8412670172896167502018) (lf 132507191877809) (lf 13087703092)) (node (lf 125905424130181) (lf 8781650092566125265038) (lf 8523620417) (lf 117661971955796))) (node (node (lf 11208351879) (lf 3959873587) (lf 53332555767837) (lf 3375457)) (node (lf 117110136283283) (lf 95509714830349899919622172) (lf 1892455) (lf 92369580261406)) (node (lf 102815008776339) (lf 127008023044231) (lf 2007219) (lf 117659958689846)) (node (lf 127005338427527) (lf 14430150867) (lf 3547567) (lf 126458870415456))) (node (node (lf 92918464454789) (lf 1098979476296319140) (lf 121510330736797) (lf 3219847)) (node (lf 1237015) (lf 860289795624386718) (lf 925769) (lf 12214255651)) (node (lf 120956816359564) (lf 972888033719779464) (lf 16443547829) (lf 131954281152576)) (node (lf 792726454291169416) (lf 134705007206597) (lf 3227943) (lf 16108052592))) (node (node (lf 918828892453707908) (lf 9076626847213796245654) (lf 123710025162911) (lf 85772107743256)) (node (lf 100615582834823) (lf 1614019) (lf 132507057627309) (lf 11274838056)) (node (lf 35736342700049) (lf 14832738501) (lf 14020088513050138345532) (lf 16107044931)) (node (lf 15906218149) (lf 135804653068439) (lf 3178813) (lf 15906218149))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa022b7c4e90add 0x99a13cc2790a8e 0x9f212ec25d0a7e 0xef41f942818486) (w 0x1fbe1c1807a8fdb 0x161e2c585390b0d 0x9522c5c46b07ed 0x18c23f8c23b0166)) (q (w 0x199c2fb47f38cce 0x9b43fac5c70bef 0x1fde059823b0236 0x12e625c853b0979) (w 0x7a416481af04d5 0x16d42e985e50326 0x1c2d685b30b5e 0x86610c8088835f))) (q (q (w 0x12f62a385510991 0xc8a2a3c0eb0235 0xf8c1f384f50056 0xf042ac85710b02) (w 0x16d63f985c68b67 0x14cc1f945d387e6 0xfb429e83e48ff3 0x3bc11d826c87cb)) (q (w 0x1fee07783f487db 0x151420447fd877a 0x11f419684038806 0x34418b83e88813) (w 0x200605782548fff 0x1e8a2c5c0e70b15 0x200e3d487ab09ea 0x201614a82930df9)))) (q (q (q (w 0x201e16882d703e1 0x18c631886670c49 0x20261f8866787a6 0x194429a480b877a) (w 0x19642f845c18b82 0x1e3c20a87ae8be3 0x104c20e878c8ca3 0x17dc2f646518ca2)) (q (w 0x203e3318626901b 0x1cd2408c4f50969 0x1bea409c6fd051e 0x204e409828d052e) (w 0x1a24342828b0d15 0xccc20346899026 0x18a632c8628902b 0x201434282910d15))) (q (q (w 0x205e18783e28cb3 0x20663a8841d0ead 0x206e3ce841d0f8d 0x2076364841d0d9d) (w 0x7c240fc4d10f79 0xa5c35f4821844e 0xc3c1f248238d86 0x209e11882f2904b)) (q (w 0x95a414c3b30941 0x13d42c3482b8476 0x161c2ac8802905b 0xa5c37c482f8b0a) (w 0x1882402c8050e36 0x7a41b385e90c7a 0x2fc12382608c43 0x20ce2ad85849063))))) (q (q (q (q (w 0xf9a41ac57303e1 0x7c241bc4610ab2 0x198c2f7483983f2 0x20f627d85869077) (w 0x19042f9483f88c6 0x18b2421c62d1083 0x8c40f2462d8c82 0x7ec0f84845833a)) (q (w 0x21262b88438908f 0x7a2425c53307a5 0x10bc24d45e98bd2 0x213e0dd81e2909b) (w 0x148a428c45b1065 0xdfc1ba48538702 0x127c25083970852 0xf2409d843890ab))) (q (q (w 0x2166118852a90af 0x216e27e82290a59 0x17bc13685bd0bf1 0x5242ec82b0476) (w 0x156c13046c78d8e 0x3d400a485f8486 0x21863c4874b01fe 0x218e19c832f0f19)) (q (w 0x20922f8c5f10cc9 0xc5425d486588be 0x21a62ba855490cf 0x1872435c23b04a5) (w 0x113c21c461d8cae 0x140425a486d8272 0x9342b9855490df 0x21ce11d826a90e3)))) (q (q (q (w 0x2aa2dcc5bb0b71 0x9242aa40ab848e 0xf3c18384b48b77 0x18de320863690eb) (w 0x9240f848778bf6 0x21ee2b8855490f3 0xfc243ec2cf05d9 0x7ec291487f877a)) (q (w 0x21dc1fb48818a56 0x148c440850887ef 0x8240e981c29103 0x17362df85cc9107) (w 0x1992353c0b10d4d 0x82417546298c52 0x82417746658422 0xe8429548858422))) (q (q (w 0x22261e28868910f 0x21e60de887904f9 0x1552445c24304bd 0x7c443c8249055a) (w 0x16fc2fe488d837a 0x223e0db81f08bfb 0x17d2448c0b31055 0x17940f445bf8b7e)) (q (w 0x1c0c0dc873a8bcb 0x21c61e388708beb 0x17be2f786630b91 0x1fda449c0b304ad) (w 0x186a44ac0e50596 0x2cc353461b8c9e 0x93e053824e8d4f 0x16f62de862707ad)))))) (q (q (q (q (q (w 0x1722313c503096d 0x16b40034897901e 0x225c08d45ad8b5e 0x61444945af87a2) (w 0xf242aa48998302 0x227618383ce9137 0x9c244fc2490565 0x8ec13742c38586)) (q (w 0x228e18e84ba9143 0x21062e5884104a9 0x1552452c31d07c9 0x1bf2453c3c30496) (w 0x1552454c7350372 0x222455c2b1055e 0x1a409848ad8426 0x1fd63fa811a915f))) (q (q (w 0x22c6295837d0a49 0x97a459c2130115 0x7ec2c1854d03f2 0x22de22083d0916b) (w 0x45245cc41106bd 0x100245dc00b0012 0x11e420048bd88fa 0xf1c20348bf878a)) (q (w 0xf42460c5690212 0x97a461c7ed0c62 0x23160f682450352 0x231e022804704fd) (w 0x1322464c3990a29 0xec09748cb894a 0x89443e81f0919b 0x1282467c2f3045a)))) (q (q (q (w 0x234e22b88d18756 0x201a314c6290afd 0x235617682f3045a 0x127a46bc3a7093d) (w 0x164a46cc3a708fa 0x11dc36b48db8a62 0x191a46ec7b90fd6 0x7409646478c9e)) (q (w 0x8ac40348df825e 0x982470c2ed05e6 0x9ea471c5850a9a 0x165434f48e5837a) (w 0x114c22d80d491cf 0x23a6004800f0b0a 0xaca475c2cf03e1 0x166434e48ed826e))) (q (q (w 0x23c647386a091df 0x23ce27184d70f25 0x1eaa47ac4f50b05 0x16543e848f78b2a) (w 0x23ee2ca87d891f3 0x20e247ec5950e95 0x91417988398416 0x1332133c26104ce)) (q (w 0x3241f448ff807a 0xba616f82e89203 0x240e29d855104bd 0x14aa482c37d0941) (w 0xe1c03f49078766 0x16e62dc80069213 0x1f3a485c4790805 0x1eb2486c4e109ba))))) (q (q (q (q (w 0x70413f490f8b2a 0x244e2cc87ea9223 0x24563a380ef0da9 0x245e2af81a304c5) (w 0x1d8248cc3a70a55 0x159c140491b8b2a 0x24762cc875e8503 0x247e0058009022d)) (q (w 0xbc2490c3b306c1 0xef445b4923900e 0x249e22983e6924b 0x12d2494c5990e65) (w 0x1cca495c4f70622 0x1654398492d8b2a 0x24a6494872e925f 0x131a45bc0b5116d))) (q (q (w 0xef44614931894a 0x24ce19b89209187 0xc341b3861d0c15 0x16742d487e88c17) (w 0x16942d487e68c3b 0x138c2708798926b 0x24e611682f2926f 0x99c2a684eb0b05)) (q (w 0x244a133c2ed04c2 0x7f40d449138b42 0xe7410c493b804a 0x1fbe01387ee8433) (w 0x22b2459c03f1165 0x13c42bb48ad807e 0x145e27685168aef 0xd0a1a2c3010689)))) (q (q (q (w 0xc1425343438602 0xd061808340894f 0xf2a18fc2ff063d 0xbfc19243cb8606) (w 0xc8617f8320864b 0x1022191c2ff0645 0x13b428a44098822 0x141627585048a2b)) (q (w 0x1422283c4eb0a0d 0xabc127450989d6 0x232627688c8849f 0xc320dac1830369) (w 0xbe4195430d85ee 0x128e27384a28657 0x213a0c9c1810325 0x1574433484f80ba))) (q (q (w 0x189e2ab862690cf 0x2402451c55d1145 0x3bc16149018ac2 0x215617f88548587) (w 0x21e2417c579105d 0xdcc2d948798ace 0x22362b3888c8b67 0x1a0d7c181035d)) (q (w 0x16c400345b78b6e 0x25e2e28096800f 0x81a0f4c5e703d1 0x187c1b342078bd6) (w 0xd9e31183668b63 0x14d2251c6450945 0x195429a45c58ca6 0x179e330856e8a6b))))))) (q (q (q (q (q (q (w 0x17122b7c65b0add 0x193c10345c58cc6 0x172e32085ca840f 0x174204bc641012d) (w 0x19742ee45d18c0e 0x15be32e856e8bbb 0x1a2eac65f0ba9 0x195c2eb40078cbe)) (q (w 0x177e32b85de8baf 0x18322ecc64d0bb1 0x19340f445eb8c9a 0x16c632685b083d3) (w 0x16da303c63d0c25 0x18142ed45b78c7a 0x173e30285ce8bb7 0x170a2f1c6050bc5))) (q (q (w 0xdbc00a45c38c0a 0xc0e181801486df 0x5217fc2ff0029 0xbd400a46058dc6) (w 0xc06180801485eb 0x52182c3050029 0xdcc00a436b86d6 0x1836380801486e7)) (q (w 0x52309c7770029 0x1dac00a461f8ece 0x18f63a780148c47 0x52320c7850029) (w 0x1e0400a46458f12 0x193e3b780148c9b 0x52329c7390029 0x1dcc00a46558ef6)))) (q (q (q (w 0x5638f80148caf 0xdd2009c01306e9 0x441ba400d801a 0xdd60c384a28023) (w 0x9e2251c55b1169 0xdb42d9465b90f2 0x197602d89328b67 0x197e27184dd0f21)) (q (w 0x19861d9831506c5 0x198e1d9831906c5 0x6e4371c5670999 0x1c7e2fe826c8e03) (w 0x98a39cc54b0b09 0x98a3a7c19d048e 0x98e2ad82430336 0x1d9e39784d90e51))) (q (q (w 0x1dae3e984d90fd1 0x1dbe3a184d90e8d 0x1dce3ce84db0fa5 0x1dde36884db0d91) (w 0x1dee26c84df0f21 0x1e063a184db0e75 0x1e163d184db0f15 0x16943c4c59d0fd5)) (q (w 0x134426c87d690f3 0x1c8426d8728916b 0x1f4426d879a9267 0x88c11588ea927b) (w 0x97a475c2f305da 0x2314122893f8052 0x128c10581f1118b 0x250613382f305da))))) (q (q (q (q (w 0xf5a49dc93b02bd 0x9524a1c121112e 0x212e41d880f1096 0x161c2c281fb1069) (w 0x25062ad8940906b 0x231612288c504c1 0x88e115822303e1 0x21b24a2c0490129)) (q (w 0x21b62b88483078a 0x386070824104d9 0x251e3a582d50db1 0x9b24a4c2851115) (w 0x203c2fb83d10a66 0x39408d85c90b8e 0x25362b985849297 0x253e05f80d105e9))) (q (q (w 0x205a4a8c33106b5 0x4c31e495388ba 0x2524aac00d0022 0x6c4137407780ee) (w 0x3400886448363 0xa1413e49578fca 0x256e072826c92b3 0xa8c16681e90c05)) (q (w 0x180e16082ee859b 0x1ffa4aec0270645 0xbdc1e747ff8ac2 0xcec008495f85f6) (w 0x1594199840092c3 0x90c142826092c7 0x1faa4b3c55b12cb 0x25ae2cd89698b46)))) (q (q (q (w 0x222e142855b1115 0x16124b6c4fd100d 0x156c132896f8a9a 0x25ce2b087aa92e3) (w 0xd724bac333098d 0x90c4ac4977876e 0x25e601682fe92b3 0x1f4a4bdc1bd0505)) (q (w 0x44309497d8b36 0x20524bfc00d0026 0x25ca4c0c3bf081e 0x15a44ac49738ab6) (w 0x260e2cd876292b3 0x1eb24c2c59b0f39 0x24ec4b849878b36 0x262611281f09277))) (q (q (w 0x262e14180470815 0x260a4aac75d12a9 0x168c3b049838b56 0x8d43f4498d8b56) (w 0x394137498f8cfa 0x264e00983009323 0x25b6177896d0a59 0x13224cac4dd12f9)) (q (w 0x193a4cbc50f037a 0x1ed4009800d0022 0x26662cd87ba8f6b 0x15a419a8111080d) (w 0x267611a82ee9337 0x25b611a83b712d9 0x267e20783bf12c5 0x1334263821503e1)))))) (q (q (q (q (q (w 0x161427e85490ae6 0xccc1b049a18b0e 0x14c428585929347 0xfa41bf8322934b) (w 0x2c05f89a787ce 0x26ae2b985829353 0x25e24d6c50f099d 0x3419149af8022)) (q (w 0x26ce40783d29363 0x255e3f2801312ad 0x264a4c4c22d1311 0x19324c9c32d066a) (w 0x26d63ef80130022 0xd8a4dbc0bf0601 0x8540e149b98626 0x129a4ddc4cd098e))) (q (q (w 0x841ac44a789de 0xc941ac44ef86c2 0x26fe05f83e8937b 0x100a49fc93f04c1) (w 0xc0a4e0c3350222 0xb6c47249c3878e 0x27161c9851491cb 0xc8a4e3c95f0ed1)) (q (w 0x6c04849c98702 0x2840a7401b8126 0x27361d1849e9397 0xe5c1a249cf8902) (w 0x274e48f80da93a3 0x1602133c55b04cd 0x3c03749d589ea 0xbb24ebc12f01b6)))) (q (q (q (w 0x159c48849d985aa 0x23fe01d88fe9223 0x1c5a4edc4f70a59 0x136438949dd8b36) (w 0x13140e249df8e16 0xc0a4f0c047042a 0x3bc3f649e380b6 0x1c0c26a870c93cb)) (q (w 0x4b401c813093cf 0x16b4304830c93d3 0x18261e083ea8b5b 0x27ae27c81a1096d) (w 0x12da4f6c4df0e25 0xefc20349ef894a 0x27ce1df83e293e3 0x27d620b831507c5))) (q (q (w 0x7124fbc4771185 0x114c2c349f98412 0x27f61d9852c93f7 0x27fe23e83a3092d) (w 0xf42500c3b3093d 0x9aa211c423084e 0xfd2135c183030a 0x14c337442781d6)) (q (w 0xbe41d083b9069e 0xa44413466f85ee 0xbb415588389407 0x16143c14a0585e6) (w 0xf8c01583e6940f 0x98412389789413 0x2bc08d4a0b84ba 0x2c421f83d6941b))))) (q (q (q (q (w 0x10fe04d82f487af 0x283e17d82f9084d 0x952508c44112bd 0x166c3c34a139086) (w 0x10fe063843e942b 0x1bfa2b6c56d0f0d 0x16343c34a17852e 0x1fcc2e0887f1433)) (q (w 0x21fe17e82fb05f2 0x4e409d81170251 0x2d437f86ab052e 0xf4c2718049015a) (w 0x21fc30b8625069e 0x1da43b2849d0742 0x104c20c841d0eda 0xbec17c823b0936))) (q (q (w 0x10bc50a877105ee 0x1dfa09dc7370866 0x12437f8775108a 0xd3c27184db09be) (w 0x1aaa1a7c2f705f2 0x99c09c87831422 0xf4c3fe80ad0d8a 0x186430b880f0fe6)) (q (w 0x1db43b48765069e 0xe842098419083a 0xbec17c849d0936 0xa4c217843305ee) (w 0x28543b8813b0e3a 0x16543c341398e6e 0x1e0a1a7c7830277 0x10bc21b813b1066)))) (q (q (q (w 0xecc20884968743 0x136426d877f0eca 0x1db42c285570eea 0xf4c31287f3141e) (w 0x185e17b82fb0166 0x161230cc4270ed9 0x185c3b487fd8ab2 0x10cc21b813b0f06)) (q (w 0x1a341d0871d085e 0xf9209cc7370272 0xf9a1d0c0cd062e 0x1dc2422c4050a6e) (w 0x4e609c887f942a 0x284627a84db0ee9 0x127250dc59d0f0d 0x286c3a64a1d8772))) (q (q (w 0x28861d98764943f 0x1fea09cc139143d 0x131a3fdc2fb05f2 0x21c0b64a23865e) (w 0x25d62b28974810f 0x289603084e30dfd 0x18c63fd863112bd 0x289e009800d05e9)) (q (w 0xe540b64a29874e 0x12040928127093e 0x1e0c22b800d05da 0x1c7411d8255057a) (w 0x18bc06282ab0b7e 0xbd40a4814d0d56 0x2b404d815707aa 0x10ec17b82fb0efa)))))))) (q (q (q (q (q (q (q (w 0x13d4270877e824b 0x1dd42ab8583024f 0xbb414b86ff031e 0x20ac12a82bd0f06) (w 0x2d41ea862f0b7e 0x10ec17b82fb0476 0x1c7414982ec87ab 0x53415882ab07aa)) (q (w 0x281412e43d58d56 0x11f44e64a058526 0x18942b685c0939b 0x281438e823b12be) (w 0x1df41ea845b0f06 0x49421d82fd05f6 0x1db431886c487ab 0x138c3b28409139e))) (q (q (w 0xfc22b6c12d142e 0x15b4209876d1432 0xbec3be82f90026 0x15b605087690876) (w 0x1aac15e80b504a9 0x15b422b84590f06 0x18942df87f30b82 0x1da417e82fb0c5e)) (q (w 0xbdc17d83cf0476 0x1d3a2b6c7690876 0x1bc3ba874f8abe 0x18c436288e109b6) (w 0x107420987650eda 0x1c741498129025a 0xf5400580a10ada 0x1da421d877d024a)))) (q (q (q (w 0x137437f406f90fe 0x68c0cd8775024b 0xa4c21f82f504ba 0x4a405382608253) (w 0x4a621f85610526 0x4b41eac41910fd 0xf54037456d8142 0xf5639b8139143e)) (q (w 0x18c318ca250ec9 0x15b41ea82f50262 0x287c39b806f087e 0x12944dd43d58272) (w 0x1de43ba85650666 0x138c26b84dd0eca 0x7fc0d2456d8dfe 0x219c25a8063142f))) (q (q (w 0x12942ae83150cc2 0x13743bf87790eea 0x286637f84e109ae 0x12d42d184f50f05) (w 0xc54252855d0ee2 0x1d943bc87751432 0x138c26b84dd0efe 0x4e4037812909c2)) (q (w 0xf5414b86ff0e6e 0x138c3b24129943e 0xa5c37f81290836 0x1cdc09c806f07aa) (w 0x18c098406f943e 0x28417a863105ea 0x2052094c12d0262 0x15641a743d58aca))))) (q (q (q (q (w 0x2056209887e8c63 0x30446f80fd0291 0x2054094809b05ea 0x287c09c856d052e) (w 0xde41c88a268183 0x1064250849b07ca 0x3f621f887f0efa 0x13842718a210efd)) (q (w 0x128409482970dfe 0x13dc1cd80128253 0x59c296852b029e 0x28a20b3c2ab092a) (w 0x59c24e843f875e 0x1dfc14b823105e2 0x136c26f86ff0eea 0x1df420e876509c6))) (q (q (w 0x119c056880a82cf 0xbe40b3849b0252 0x3f43b4887f05ee 0x287c09c80c10eda) (w 0xa4412e406f80de 0x12cc1f540c1833a 0x534428887e81fb 0x9942a68245048e)) (q (w 0x492094c55b0272 0x4920b3c2f50336 0x59c05382610522 0xfa20b3c55b0eea) (w 0x12040434247862a 0x52c00981f1100e 0x160c22d84570ae6 0x21e050877d0b0e)))) (q (q (q (w 0x21fa093c1270dfd 0x68417a8127010e 0x4a40b380c10346 0x21e1a781390ab6) (w 0xa4449f855b069d 0x1fcc213876d0ada 0xf4c0a68625055e 0x253c17a87690196)) (q (w 0xbe404380ad0136 0x1a3409c82f705f6 0x35a043c73700de 0x1dc2065c09b0c62) (w 0x166c006835d074e 0x1de42b7883f0666 0x13442ff877f0eca 0xafc3b684d909b6))) (q (q (w 0x9542138191054e 0x1fcc2e08647095e 0x189431584f30b7e 0xf4c2bc85870c5e) (w 0x55c06687690ac6 0x1df417c80cb02a2 0xd9417e82f705f6 0x1dd438e823b0d1a)) (q (w 0x32e00e802b015a 0x9542b5857b140d 0x18bc31285bf0b82 0x55c066876907a6) (w 0x2b417e82f705f6 0x1614229887e824f 0x35c158813b0f06 0x1c7411d8127029a)))))) (q (q (q (q (q (w 0x1cdc17080cb0136 0x1bc09c809b05ea 0x59408940cb810e 0x103c4cf83d50142) (w 0x136c26887650ef2 0x1d92093c3bf00de 0x4e620b812989b6 0x1dc420b8a110ec9)) (q (w 0x16642cd83e70efe 0x16142c387870a96 0x4ec3c1855908c2 0xf9c2a58a068297) (w 0x15642bc84530272 0x186209cc77510fe 0x9542f687f3024e 0x2bc09c8783057a))) (q (q (w 0xbec17c814b0d56 0x1cdc11d806f0d1a 0x32c3ba80870e3a 0x49e27789bc8197) (w 0x27f41d9841109f6 0x8c4199887f0273 0x1e0c3bf87650ef2 0x1bfc26c84db09a2)) (q (w 0x283c26e857b0eda 0x16fc3f985c10fe2 0x2cc1e9862f0c4a 0xbec3ba80cb0ed2) (w 0x1bc34682fd05ee 0x21c38e87370476 0x1704312895e80df 0x27ec21d856b0ed2)))) (q (q (q (w 0xbf417d882d0b06 0x16543c184f50aae 0x1c7439b823b0f0e 0x1bc50a8771010e) (w 0x21e2cc878680df 0x1be03780cb8efe 0x18e20a5c66f1441 0x1bc50f41578e3e)) (q (w 0xbec2b585c080df 0xe5c203416585fa 0x82c4234167880a 0x6463be82ed05e6) (w 0xfa217ac23b12b5 0x10fa24ac3e706fe 0xb04178443f8efa 0x15b616582f4895f))) (q (q (w 0x15be20080450809 0x100a2ffc3810a09 0x524008810d0676 0xcee007845b08ae) (w 0x131c0df839b0a29 0x13d425b4619899a 0xbec05983d28c63 0x3e40b6464785ee)) (q (w 0x1c7e14b81e28cdf 0x1574123481580b2 0x211e2ac8952848f 0x5324a7c3bf081e) (w 0x1dd24a9c573086e 0xe941b1495b905a 0x1ff622987fc92bf 0x3c4a98a150ee2))))) (q (q (q (q (w 0x199c50749bd80de 0x199e17b82fb0162 0x1dfc4eac55713a9 0x1d9426d84df0eea) (w 0x19ba503c49b083a 0x53400882ab010a 0x1b14503842f08ae 0x189423387f30ff6)) (q (w 0x1df417c83d31016 0x3c4a982f705f6 0x19be35586670d1a 0x2b405a8a050e39) (w 0x199c346877d0cde 0x26f43b48a1f0d56 0x28543b8873700de 0x64415582ec8cdf))) (q (q (w 0x1dfc26e895a8323 0x64414b80870dfe 0x116c50d874d0b0e 0x64650a87710cde) (w 0x13741cd88590dfd 0x12743ba84330022 0x1df40a5882d107e 0x16643bf47fb88b6)) (q (w 0x286c3a687870ff6 0x1a3421386350c36 0xbec17c866f0322 0x28543b8873700de) (w 0x102c1be89608323 0x53c23f810d093a 0x15042a58573086e 0xe1c008414f801e)))) (q (q (q (w 0x185c0af843308fa 0x1c742ac876901b2 0x161c0a788510b0a 0x24007877d08b6) (w 0x11fc0a4414f8d1a 0x185c38e44378866 0x16142ac87690ab6 0x185e007843712a6)) (q (w 0x434155808502d9 0x115c0a4814d0022 0x53c21b8617085e 0x1db4346800f0efa) (w 0x1dc439b806f0322 0x24142c34085942a 0x10dc008845b0293 0x3c3be843308fa))) (q (q (w 0xcec24d414d8826 0x53442684130efa 0x6443b680850826 0x1be50a877100de) (w 0x52c042c4df0efd 0x8ec12a414b8eca 0x1be037834e829b 0x53e21d8455138d)) (q (w 0x53c1e980ad02b1 0x199c31986ab101e 0x105c3b68769084e 0xbdc17d82f90822) (w 0x1aaa0a7c73700de 0x10ec05680b102b2 0xbdc17d89c707a6 0x8c429641918ed2))))))) (q (q (q (q (q (q (w 0x1dfc37f8a110677 0x186c0a584df09c6 0x10de3b2862b0297 0x1db4213814b0c69) (w 0xbe421b8191081a 0x1d9439b806f05f6 0xd3c50d874d029e 0x53e14b88268297)) (q (w 0x1d9404284e30dfe 0x52c3468a1f083a 0x52e008843e810b 0x1e0c27a85810ae2) (w 0x12841d783a70276 0x4ee2af80850efa 0x20a20c8c3c307cd 0x4ec3ba8129010a))) (q (q (w 0x4ee2ca87828253 0x23d409d44378ae6 0x1df44c4855f086e 0x44513413b8f0e) (w 0x14ac1c2839b086f 0x4ec214877d0a5a 0x1bfa094c1290926 0xecc3b284e31406)) (q (w 0x4a60428129093e 0x52a09dc4f51355 0x287a0a5c3a70efa 0x280c09241298252) (w 0x4a43ba8a1b0e9a 0x4a63be8436824b 0x1e0a21bc0630cc5 0x494065443f8b42)))) (q (q (q (w 0x124e1e18246824b 0x126230bc4a50975 0x11e4424461b8902 0x198e2ab88f48c6b) (w 0x137c26d877f0eea 0x248442a83628ccf 0x1dd426e86ff00d2 0x1d943be86630766)) (q (w 0x17642f3466f8cce 0x136427085990326 0xc92002c365000a 0x741ac80dd107e) (w 0x1de43b689a30666 0x1dd434684d1084e 0x1dfc33183b30cde 0x1e0c3338765000a))) (q (q (w 0x15ac15381f50af6 0x1fcc2e0882b04aa 0xf4c31786250b7e 0xbdc17d82f9015a) (w 0x1da438e823b05fa 0xd64469832486cb 0x1db44d1833300ca 0xbe4337868d084e)) (q (w 0x1bfc268877905f6 0xecc331877509ba 0x5622ecc6670eca 0x199e05a86ab08b6) (w 0x18943f981650bb1 0xbdc17d866707a6 0x1da438e823b00de 0x1cdc042812506ca))))) (q (q (q (q (w 0xbec50983d282cb 0x5941a745d985ee 0xd94037815882cb 0x1be39b8085024a) (w 0x1dfc037845b087d 0x14415406f82ca 0xad415c85bf0b82 0x17643178625057a)) (q (w 0xbdc17d80b507a6 0x1aaa002c23b05fa 0x5943bf800500de 0x49438e87370ed2) (w 0x1e0c41485b2800b 0x1404287870b2a 0x125c1cd852a80df 0x161c1c0814b0252))) (q (q (w 0xf8c2c285731312 0x1282092c5590efa 0x152c2c084fb0296 0x1e0c3a68559024a) (w 0x1bc3c385950b3a 0xd3a037c005010a 0x32c002806f08a6 0x1be2b78300800b)) (q (w 0xf8c042c54b0b01 0x32e2ac837906fa 0x21fa092c1f90c4d 0xe4c2924005800a) (w 0xc541ac41298a5a 0x14920a5c32d074a 0xe441ad41658a22 0xad6080840300b6)))) (q (q (q (w 0x287a17dc31513e5 0xf14202434f851a 0x10fe2a784b486cb 0x153c25d8a170969) (w 0xd3c00245d98a7a 0x199e1d98362869f 0x287c002877d119d 0x21e1a780870efe)) (q (w 0x4ba1a7c0b90925 0xa0a249c0ff00b6 0xa34467466f8ad2 0x114c2ac83e28d57) (w 0x1cde0dc827e8e3b 0x1d9620e8069025d 0xaca3b4c1fd0349 0xa1c130476d827e))) (q (q (w 0x1de605682608ee3 0x9ba3bec231109d 0x4c31147fb8ff2 0x1e9e3d38011001a) (w 0x100c202833f1385 0x91412f48498aca 0x87c410484d833a 0x6dc11081e29043)) (q (w 0x21fe2b3827a90b3 0xf8601583e10649 0x132426585650681 0x24162b2898091eb) (w 0x6922ddc5670b75 0x1294380495b805a 0x111c1e2863492c3 0xe8c1d580108c6b)))))) (q (q (q (q (q (w 0x135426f87d69303 0x3ac3fc826c9357 0x26d23fcc7f30bee 0x28324dac7df001a) (w 0x157417d49bd82de 0x1a420d813085f7 0x205e22888169387 0x175c07881b10325)) (q (w 0x16de2f485e50b6e 0x1bda2ebc103080d 0x166c37b45e98b2a 0x27ce2ce86f6938f) (w 0x3141314a058dc2 0x166c3754263850e 0x28362f486f4940f 0x232a507c4db0dc9))) (q (q (w 0x13d44f748cb837a 0x135437686ef033a 0x160a508c55b09b6 0x181250ac4570a0a) (w 0x181600680110026 0x284626f8a110de5 0x284650884e30db5 0x7c441081b703b9)) (q (w 0x1bbc148819d109a 0x1bcc27084d30db6 0x156c37884f50a06 0x1bcc11289fc9433) (w 0x6740f886db09c2 0x15242b984b70342 0x156c3788a190b06 0x284437289f30dc2)))) (q (q (q (w 0x1b6c50186f29423 0x284437684dd09b2 0x9ba508c9f30dc2 0x6843134a1981d6) (w 0xefc20782469437 0x28864e386ea943f 0x18644dd4a119422 0x26ee0ca81dc8c33)) (q (w 0x2832512c3810641 0x6dc4d64a0d9422 0x132c1c788f4935b 0x21362af884c91eb) (w 0x5e40904a118522 0x13241cc8340944f 0x11542504a298e02 0x792515c3b3082e))) (q (q (w 0x60c50c4197832e 0x233c3704a19830a 0x136437986f70b3a 0x17dc50c86df0de2) (w 0xc342f585e6945b 0x13d437984df0b32 0xc37685570b02 0xe2b586f503ce)) (q (w 0x1b7c516828b1409 0x1b6a0f3c5f71432 0x109400181e709ba 0xf441e9843b06ee) (w 0x6142e085e90166 0xef450686dd030e 0x12d421d889c83cf 0x155c27a84a50b02))))) (q (q (q (q (w 0x135c37686f30dde 0x9aa2f3c4dd09c2 0x1bd22f5c6df0582 0x17042b585e90bce) (w 0x179e1de8187030a 0x1b8436f82e310e5 0x1b740c18297051e 0xbb437046ef941a)) (q (w 0x208244ec2c105c6 0x21f637882f310fa 0xa5c43e85eb05d9 0x28b620e88288bd7) (w 0x199a517c6e50de6 0x1b94518c069083a 0x1094183800309b6 0xf441e9843b06ee))) (q (q (w 0x136c41686ec8007 0x1a8c22d8a2d0dca 0x1bcc3758003016a 0x17ac37085a90b56) (w 0x17a437a85e70db6 0x61c0c285c10bee 0x1a0c1de8a0d0dba 0x2d4351400383ce)) (q (w 0x1b7421d845b07a2 0x80428241e7941a 0x10744574425870e 0x13842718a2e8bcf) (w 0xbb415588208bd7 0x17ac36d829705e6 0x271c37581e702b2 0x27cc05686e10de2)))) (q (q (q (w 0x95c34180b50d46 0x61400185ed1132 0xef42f486f50302 0x1bb2001ca0d0dba) (w 0x137437981e78cc6 0x283c37645eb89c2 0x1bcc37586630bce 0x21f437085a90b56)) (q (w 0x1bbc44e826b0dbe 0x1a0c05685eb0db6 0x61444c825704a6 0x15ac50686dd0302) (w 0x18942fe85bf0b82 0x61c0c280030c5e 0xe1de85e90dea 0x18120c3c29705d9))) (q (q (w 0x126c065848108f6 0x1bc420c84530942 0x9bc07786bd1442 0xc37381850306) (w 0x60e34185e90dea 0x10642298739124d 0x20ac0568a210ab2 0x6040c185f91076)) (q (w 0x17a437a80030dce 0x60e3418a0d0dba 0x94e24d83910941 0x1224135c5710b09) (w 0x126c4ec84a10722 0x114c20c8559051a 0xfbc4e386eb140a 0xc37385e90dea))))))))) (q (q (q (q (q (q (q (q (w 0x60e0c186df0d06 0x15ae1d984170941 0x138c467828b0db5 0x17b42fb8a190dbe) (w 0xfaa2d4c1830de2 0x20fc0af854b12ba 0x2bc3518585105a 0x1b942d48257015a)) (q (w 0x6142cc86f30ad6 0x283436e85590302 0xc37384530306 0x1b8450385e90dea) (w 0x159c46540038b3a 0xe00186f68303 0x18614b80610261 0xc820c1c6f10c09))) (q (q (w 0xebc2964185805a 0x14440f845a989f6 0xe9c296852b09fa 0x1b844c485a90306) (w 0x1bc42cc859d0de6 0x20a22f4c5710ae6 0x1bb426d86e50822 0x17a400186e913aa)) (q (w 0x1664379859b0dd6 0xc46c86e88bd7 0x1b9426d81e68c0b 0x111c0c186050822) (w 0x166437985eb08ae 0x1ba42cd86eb0bd2 0x522001c6f70006 0xebc250414988ae)))) (q (q (q (w 0x1bd20f3c4570307 0xe37b85950006 0xdd2043c0870d19 0xdfc1f042fd85fa) (w 0xf86323808686eb 0xd3a17dc40f05f5 0x105c330434f8836 0x17ae20e865c8bd3)) (q (w 0x27d2302c56711c9 0xdec06546478aba 0x4ee2ab813a8197 0x52a21bc41d086d) (w 0x112c2d9414b881e 0x19762b089a88b67 0x233a330c41113fd 0x240394683850a))) (q (q (w 0x2c06e407180e2 0x150c267407381ae 0xf0c32e40d78996 0x135c26e87c881bb) (w 0x133e0ca888a8997 0x161c4b8854b01f9 0x3f606784610b0a 0x144432ec013135d)) (q (w 0xc8c0eb83550a56 0xb41c081a90a0a 0xf9c1f5826103e2 0x15342b9857103fe) (w 0x25c42c384f10a96 0x156423080cf1066 0x75e47989e68353 0x161c212c42502bd))))) (q (q (q (q (w 0x16b600185ac89e3 0x1aa2346c84304b1 0x113c41946a388b6 0xe042c346bd8ae2) (w 0x17dc3f987fa8db7 0x6161bf81848dbb 0x126c24e83b30841 0x46c2da87ec8dbf)) (q (w 0x1b86075811c8b6b 0x244c3f385950fd1 0x1b9e4be87bc8dcb 0x161a374c7cd12fd) (w 0x105c24b46eb89fa 0x3dc32246ed8766 0x137438b46ef8202 0x1bce2d387e88de3))) (q (q (w 0x9ba068c0d1136d 0x4c2076c0ed0482 0x16544ab46f58832 0x1ce611886e48def) (w 0x1eea3e6c5950de5 0x1b62235c46d08d6 0x11ae23586cd08d2 0x11b63e685a70fcd)) (q (w 0x1e623e6c5a70fbd 0x1dee3bd87cf09b6 0xbca3f3c59b0fd5 0x7c23fdc293043e) (w 0x98412287fb0f9a 0x32412e81950ac2 0xbca3e6ca030526 0x158413082451042)))) (q (q (q (w 0x1f343e082930192 0x1fee2ca87c68f9b 0x103438e48298f8a 0x1dc612187709087) (w 0x37605f874f01b9 0x2c23f81071091 0x159419988be8e9f 0xb2c077827090fb)) (q (w 0x185630a832a84e3 0xc23784730c41 0xec41d4800c88df 0x14ec2a783ea88e7) (w 0x1e00180068c43 0x17922dcc0030b71 0xc0f445e58006 0xb3600182cc83d3))) (q (q (w 0x121a001c0030b6d 0x6e426445b78852 0x4432b4899894a 0x22763e08013001a) (w 0xf1c2b481090809 0x232e27a852c915f 0x77236dc37f0db5 0x2252472c1e3003e)) (q (w 0x1e743c588f382de 0x1cec39086c90d5a 0x249e20984a09227 0xbba4aec88f01ad) (w 0x39c2da41fb83f6 0xcfc266497182ea 0x4c24bec5650376 0x8619080210056)))))) (q (q (q (q (q (w 0xf9239bc5670e6d 0x25fe18b80c70836 0xc5c1f2801d06b5 0x15242a882b29353) (w 0x8ec075826c935f 0x11dc07383f2936f 0x1f7c1188710938f 0x13b41d985228e23)) (q (w 0x137c38849e789d6 0x159c44c471189c6 0x27d601e834093e7 0x2402502c5990fc9) (w 0x27a41308a0b0aa6 0x4c2064c5610192 0x47a503c12f0132 0x2cc08e4a0b82e6))) (q (q (w 0x283e2e6811c941b 0x17cc50cc5cb1379 0x1b7607586dc9443 0x109a30ac5b90c29) (w 0x1f02517c26f0a66 0x16642cd87df13ce 0x1c4638887e50f2e 0x1e5e25b895b0969)) (q (w 0x23323e0c0b90601 0x16743f248cd8086 0xac04d83008fcb 0x210e1df88428137) (w 0x114c2ac83bf1411 0x23e03f808e93cf 0x1a420e80fb025d 0x28ce121827a81f7)))) (q (q (q (w 0x1c4638887e50eb9 0x14923aec9cb02b9 0x1f7c38884eb09da 0x11fc206849889d7) (w 0x281427544ed88aa 0x1c46022834089d7 0x28ba3efc28b05e1 0xce07580350066)) (q (w 0x161a09ac2a90269 0x33445242a988b6 0x16c431d8442819b 0xd741d9841e8887) (w 0x1b7c3e3441f86be 0x18ee1dc84a08b63 0x1f9621d84670dbd 0x22963b085950ec5))) (q (q (w 0x5e40b98135012d 0x16e402a80e10482 0xcc1b385cf0b86 0x108c1bb83090616) (w 0xf441e985470dc2 0x1fb41de8427071a 0x1b7c278403381d6 0x165438b405588b6)) (q (w 0x4d62cc8746812f 0x182a120c5a50ec5 0x4741c680190692 0xddc3f6842307ea) (w 0xc2e1de83d107a6 0x7a615f81e90c01 0x1c6c15fc59d0e65 0xd9e2cc872e8693))))) (q (q (q (q (w 0x1ea211c92d0e61 0x10841d183b5001a 0x126c10085010ae2 0x155c2c2849d02be) (w 0xed6275845b0552 0xa0a278c59b0e65 0xbbc2a08835110a 0x170e27585570b0a)) (q (w 0xbca2e7c3b306b1 0xa9c2e046018526 0x182e0e084cc854f 0x13a627484e70b81) (w 0x173a48dc59d1235 0x155c4b7492d883a 0x1aac3e745c38b86 0x6ba355c4eb0e86))) (q (q (w 0x62e0c7823b0316 0x1ad20d7c28d0259 0x1d5a4b7c7bd08b6 0x1a0c3e746a38d46) (w 0x281627587290e86 0xf441e983770b59 0x1d6435586968b5b 0x28be20e8a008d57)) (q (w 0x28b251ac5ab0f8d 0x943b44a3788b6 0x1da622d849a804b 0x69251cc5490969) (w 0x111c4ab4a3b8a06 0x28fe25284b4947b 0x21520f8c4eb03e1 0x13ac403485589d6)))) (q (q (q (w 0x196e275865a900f 0x2202446c4eb1119 0x13ac46a488189d6 0x1a0e275868291ab) (w 0x233a41cc4eb1071 0x13ac47048cf89d6 0x248e275892291c3 0x2502006c4eb0019)) (q (w 0x13ac475494189d6 0x20d6275883491d7 0x42111c4eb0445 0x13ac009401189d6) (w 0x25b6275896c8027 0x26c24d0c4eb1341 0x13ac4c449b189d6 0x264e27589929313))) (q (q (w 0x2602410c4eb1041 0x13ac239498189d6 0x1976275865c88e7 0x223a4aec4eb12b9) (w 0x8fc15344eb89d6 0xa9e0068014847f 0x194a447c0ad04b9 0x1902520c00d0026)) (q (w 0xe8c4ab4a438026 0x4432a4a458756 0x1fa2523c00d0026 0x1b92524c79d145e) (w 0x16843e24a4b8d06 0x8c449c8922949b 0x293e50187e89273 0xa9e0098011054d))))))) (q (q (q (q (q (q (w 0x1fa2528c5fd07d9 0x1a9a413c297104e 0x2b41e6872700aa 0x34009860c94a7) (w 0x28442b98a1494ab 0x87c2518821106a 0x128e2ad82f31406 0xbcc17682cf1041)) (q (w 0xd601a83f4942b 0x290e00680111485 0x295e34a80b30e4d 0x248620e80691241) (w 0xfd242fc0ad10bd 0x2cc3974a598652 0x2d43434a5b8d3a 0x26d233fc6a70cfe))) (q (q (w 0x3c452c46a78106 0x44006860c94b3 0x8ce11981e294bb 0x297e2af819d0c2d) (w 0x2986110822903e1 0xce01980eb0615 0x7c24dec0e71379 0xb640f84a63826e)) (q (w 0xa2c50a42d985b6 0x230a532c76305b7 0x113c4aa4a6781be 0x156c27d858294d3) (w 0x29560088a5494d7 0x7c2520c0111481 0x2c44924a6d859e 0x29be16d874a924b)))) (q (q (q (w 0x1c02538c2430e6d 0x6d2380c7370aa2 0x6e443f4a73840a 0x19fc1da8a5294eb) (w 0x1a1c39383cd015a 0x238e2ad88e294a7 0xbcc113c227100d 0xb4c5364187830e)) (q (w 0x29de2cd872694db 0xc2a249c41d0925 0x1cea184c3d30612 0x226253cc7410bce) (w 0x22662b389611192 0x28e253dc3a70939 0x29f64ea84f50aae 0x64a53fc28b119d))) (q (q (w 0xed402a4a8183ea 0xed614b818680ab 0x128a541c98905dd 0xaf43144a858522) (w 0x1f1a314c8b70882 0x2c43504a8788d6 0x2c434a4a898d76 0xddc2214a8b8d66)) (q (w 0x2407f80d48887 0x27d40f140d58132 0x27d60cc862681ff 0x5aa119c0670465) (w 0x1322108c2130422 0x225c2a34a8d8a1e 0x29ea2a3c3bd07a6 0x18dc1854a8f8902))))) (q (q (q (q (w 0x17e42fd880f0b96 0x2a4e28181f09523 0xc8254ac62703e1 0xdb42444a9786fe) (w 0xecc24b8325072e 0xc9254cca311242 0x2a665188a9908ae 0x82442689031529)) (q (w 0x67403481e103ca 0x213602c864483c3 0x35a54aca25096d 0x283c31c4a9b841e) (w 0x2c40bd8546941f 0x12dc0158a24953b 0x6540f84a258976 0x976130825d048a))) (q (q (w 0x2a7e22484590025 0x27da550c19f0641 0xc4425c49f78876 0x240c5124aa389ee) (w 0x5e42d740c18182 0x7c42758a8c9207 0x111c22b82a6954b 0xe6453080fe954f)) (q (w 0x1cdc3808249097a 0x18b418540ff8372 0x17b42f987f30b96 0x1c0607587f10617) (w 0x2aa629b85430975 0x3e607c80f30c89 0xb32555c8c70601 0x21545184aad840a)))) (q (q (q (w 0x16ba557c3b31242 0x14b2558c44102de 0x58c5284ab3875a 0xf4446185af0c5e) (w 0x294607380b3077a 0x1c0255ac1750235 0x13e429647018166 0x8140fa82cc956f)) (q (w 0xc1c4044ab984de 0x55c3f64809864e 0x18cc01a811c9577 0x5b201ac0e90b92) (w 0x87c41a439d873a 0x4a255fc2f3157b 0x4a627a813b14c2 0x15441248a8d03e1))) (q (q (w 0x15462b382d90506 0x14041888a390b01 0x7d40f44a398aae 0x13f453682ea83d3) (w 0x26ca560c28b0462 0x46c2d785c90886 0x16e62dc82fc8887 0x1aea4d9c0e71569)) (q (w 0xc1c2a34ab5816a 0x29a62318a688a8f 0xbb2561c80705d9 0x62a113c2f3044e) (w 0x82c41a418b831a 0x17f411f818a958b 0x6342dc862f0c4a 0x18bc2df825504ae)))))) (q (q (q (q (q (w 0x201c177418b8476 0x20ec0c78890847f 0x1fb20c7c5f91522 0x178c17e4257941e) (w 0x16e64ec86c885fb 0x39c23b816f0b69 0x11dc1658aba8bc7 0x8ec0c7826e941f)) (q (w 0x15c44aa418f81d6 0x63e059818e958f 0x2552564c50d01ad 0x7c2534ca6904d6) (w 0x12b41e948ed91da 0x18cc2df880f1122 0xef407587ed0c72 0x17bc08e4acb8166))) (q (q (w 0xc2c0e48890823b 0x63e05980eb031e 0x160c17584fd100d 0x2b36286852a8bdf) (w 0x283a567c50d0a45 0x1b6c1904a0f81de 0x12d425b802d15a3 0x2b4e252855709ea)) (q (w 0x283a092c12514d9 0x4941794ad58476 0x2b5e252812585da 0x155c25a8a3b0975) (w 0x2afe22d8abe9477 0x12ea56cc1890c2d 0x2b4256dc3190346 0x143432e4add8346)))) (q (q (q (w 0x8b433185250ae2 0x12dc25a831112b6 0x1a742ab84a509ea 0x1a1426e84e10d2e) (w 0xecc42d823e92b7 0x1a042cd869515bf 0x8c40e3868915aa 0xbaa340c23105e6)) (q (w 0x2b8644c8a6d043e 0x1a3c4ad868111dd 0x1a0635082510d32 0x1374352845b0e11) (w 0xb2400148ef92de 0x7240c680ed10e6 0x208a001c23b09ba 0x10742238a55139e))) (q (q (w 0x9540fa80030e12 0x18bc2fe85bf1056 0x13ec47780b507a2 0xa842b9843b0b06) (w 0xef41128989106a 0x27f2001cad50476 0x1ef40c6c80709fa 0x63438442c98da2)) (q (w 0xbbc16484dd1046 0x115c4e786e8831b 0x1ef40a1841d145a 0x273c52e48738da2) (w 0x50c20e8a2d08ae 0x13744118709027e 0x15cc29f82b310e6 0x63417389890006))))) (q (q (q (q (w 0xe94296400395aa 0x15c44c483110cba 0x4ec0c6c4b7096a 0x155c25284f50cc6) (w 0x2b3a001c0870006 0x111c3a18a4109ea 0x137451683b308ae 0xa3400186890e82)) (q (w 0x1c0c569865e8007 0x1a042cd8002810f 0x1ef2001c3cd010e 0x1b42344c70909ba) (w 0x1aae56186ab15aa 0x233c35f8ad50df5 0x4ec35584dd1586 0x1aae28c822d1312))) (q (q (w 0xbca439c5570c61 0x277a001c0030d56 0x111c2c246ab921a 0x273c4da890d8ae2) (w 0x2b5420e86d511a6 0x29524adc7470f86 0x208c46989cf121a 0x204c3848ad5083a)) (q (w 0x1aac2ab895b09c2 0x208e49b87029027 0x256a409c28d1025 0x204c2cc855715ae) (w 0x208c35586810b36 0x138435b40038006 0x155c55f48138d4a 0x281c48f86d101b6)))) (q (q (q (w 0x207409785e709b2 0x1a40c386cf0daa 0x2afc06d481d852e 0x1d942ab8a07123e) (w 0x1d0453c876f083a 0xf3450a881d15aa 0x1a40c3825107de 0x2b5439d476f852e)) (q (w 0x1dbc0c386c9142a 0xc0a782970b36 0x15240c640038d02 0x13d42ab86630276) (w 0x20762cd87be831b 0x132c270818d0fad 0x1d124adc70d0997 0x61c3698ad5142a))) (q (q (w 0xc3c9895b052e 0x1bc43e940038d02 0x21c4adc18d0da7 0x1c5c27087e892df) (w 0x1ef24b7c96f13bf 0x274a520c7c309b2 0x1d9455f8a07142a 0x61c3e3881b0bce)) (q (w 0x1bcc3ce8069052e 0xfbc1e6876b0aae 0xf344b7814f04a2 0xe34080030fb6) (w 0x1a140c684dd0d2d 0x137439445e78d1e 0x1be2340c293100a 0x25043b2c72909ba)))))))) (q (q (q (q (q (q (q (w 0x2b7439046818d02 0x13d40c684b7096a 0x179c3408557094a 0x1a722f3c003079a) (w 0x1be2340c68509c2 0x20d2342c72f09c2 0x1b54056891513ee 0x99c1768ad70416)) (q (w 0xa4c2ab86011586 0x1aac2cc84a51436 0xc2f386810d0a 0x99e14b82f28417) (w 0xc50182310d0e 0x13ac0ee45e78416 0x28440ce89f51042 0x166c5204681894a))) (q (q (w 0xd9c32c86810946 0x82c00185e7038e 0x1c34251881c8417 0x1e4c39582930996) (w 0x82e001820b0d32 0x277c1b3c95b0f39 0x1a1e4b787da8bcf 0x53c39986810ed5)) (q (w 0x1a8434387db052e 0xe1e680030416 0x1c2a105cadd0969 0x20160eb871315a6) (w 0x13d40cf8ad10969 0x18c62ab84a50c62 0x8c431882670d2d 0x2b843a3481b879a)))) (q (q (q (w 0x61c4fa86d515aa 0x1dec34e84a5052e 0x166c3de481b9036 0x18c439482910946) (w 0xa4434044a3879a 0x206c251872f0ef6 0x206e31887728947 0x128e1e684a30fd2)) (q (w 0x128c4d5814f0d31 0x138c26f84db100a 0x196a251c3cd068e 0xa07aca6d01ea) (w 0x67c30b40038946 0x6343ee43198632 0x128e26e84e10f96 0x1f8c396859b0edd))) (q (q (w 0x1f7426c87cb0d02 0x128c3878297029e 0xc3ca87d50d36 0x1f7431887ca8d37) (w 0x138c26f84db0e1e 0xc3ea869b068e 0x63434b4003879a 0x1c2a34dc68f0d3a)) (q (w 0x1cb63818713031a 0x1b46364818d0da1 0x1cbc56a8a150e8d 0x1e643e786d503c2) (w 0x209c14b8187029e 0x134c268869b0e5a 0x21d20c3c00309ae 0x20b4331843b0a92))))) (q (q (q (q (w 0x61a0f0c55709ea 0x602001c00309aa 0x9dc1ce4187841e 0x2a6a34dc4cd098e) (w 0x26432d476f910a 0xa0c0de88ec8f2b 0x133c53647cb8ace 0x1f561d988ca899f)) (q (w 0x224c1f0823d0b59 0x12c0e685bf101e 0x95c31c8633009e 0x2cc26e83bd0fda) (w 0x1d1c0c68742847b 0x6343de43e18e76 0x16b240ec7c30f1e 0x5e400b8121112e))) (q (q (w 0x1f2c0e086b50c26 0x924159813f0aa2 0x262411680510ae6 0xb544b682ef0cee) (w 0x131a090c18d0da2 0x26d41978481073a 0xb542e18457088e 0x4843e786d5094a)) (q (w 0x138426e84cb0ace 0x21c49b412189ae 0x21e26b81c70f26 0xbde17c82f71015) (w 0x137417cc1211039 0x166c17c439d89c2 0x21c26582f712de 0x3a407180e707c2)))) (q (q (q (w 0x2cc11e80df01d6 0x13740e383bd079a 0x1d9211ec4d709c2 0x71c390872f031a) (w 0x24ec35a42f989c2 0x184e26e81c711de 0x15044da832f0c31 0x15422d88511472)) (q (w 0x12940c686b70d7a 0x135c27081c70996 0x78449b461992ce 0x166c40e86130c32) (w 0x13741de83ef079a 0x18cc40785e709c2 0x259c1f080eb0fda 0x71c08c80ad0162))) (q (q (w 0x8f417c84e109ba 0x2814142812483c3 0x16b42a480ed07c2 0x72c2fe880f1066) (w 0x18cc21d804f0096 0x1fb446182570c72 0xbe427084dd077a 0x16e2025c2f7047a)) (q (w 0xbe4142859b073a 0x138407583e1047a 0x3a407180e709ba 0xef417b804b01be) (w 0x12e0e381e10bce 0x184c356818d1025 0x13740e3881d00aa 0xd9c3f4404f89c2)))))) (q (q (q (q (q (w 0xbe4027846900ab 0xf3405680b10166 0x13840e3811907de 0x63c1f041e188ce) (w 0x240c477418f800a 0x1b7c33b823d8876 0x16b60c686d112da 0x119c08c83bd07de)) (q (w 0x11a440e847703c2 0xf3404384cb12de 0x138402584d7038e 0xcbc34d45b989ba) (w 0x20d422b8447136a 0xb5409282ef030e 0x1f3c36a8557094a 0x38c09041258ace))) (q (q (w 0x16e43ba80df01d2 0x20740c78125031a 0x128c4b7847708d2 0xef41e680870996) (w 0x135c27084dd038e 0x21e02581e108ce 0xef41f783cd0b59 0x78423381c70232)) (q (w 0x12c234881d08ee 0x12ea090c4dd09c2 0x1da412d849d06aa 0x156c35b804f08b6) (w 0x1f3c2528a1b1586 0x138440e84d70996 0x111c353404f89ba 0x83441a823708ae)))) (q (q (q (w 0x8dc4e2808e824b 0x20cc3b780d708ae 0x254c19b80390086 0x5ac0b680a10c9a) (w 0xbbc0278151024a 0x129450d8adb100e 0x132c09087cf0daa 0x71c08c83ef079a)) (q (w 0xbe42ad846709ae 0x11a440e8477010e 0x13e26e84e10096 0x4ec047c8071505) (w 0x24dc36484a51436 0x48626b87930cbe 0xe7414289d90d89 0x3ac07480e307c2))) (q (q (w 0x11a4090804f01be 0x138426e83bd08ee 0x21c17c804b03c2 0x12e27081c700aa) (w 0x29542b984330565 0xbbc19782391312 0x12b4536835d1126 0xf4c27e84fb060e)) (q (w 0x16fc40785870dbe 0x18e4319843b0092 0xf343f688c304ae 0x2cc08c83bd07de) (w 0x1bec268870d0766 0x18541f8404f9596 0x2954312838b0fe6 0xef421d845707a2))))) (q (q (q (q (w 0x21e27d8a5480ab 0x5c02a8587151e 0x50c2a881c10c1a 0x15cc12482b3027e) (w 0xb541778989045a 0x3a407180e70d7e 0x1c3437d804f01be 0x1cb438484d11596)) (q (w 0x2cc17b804b0e06 0x224c4d28906809f 0x2b0416084ad0e82 0x19a42c382ef07a6) (w 0x18dc21d85bf101e 0x1fb446186390c66 0x2b2c11880b3077a 0x1d0456f86c080ab))) (q (q (w 0xb5436740e38462 0xa2c56082eb13fa 0x8c402a80e701c6 0xe403640559596) (w 0x23ac07f81e311ca 0x1e4c2fa87810516 0xfbc2548acb00aa 0xbba02ac2310232)) (q (w 0x2b041f08ad50592 0x2074118818d13fa 0x1e4c318879080db 0x1561e6805500da) (w 0x4c00680110c3d 0x14b422383a70243 0x16a43c884f5105a 0x154268881d00da)))) (q (q (q (w 0x13e025804f0462 0xb042ab8abd05dd 0x230c55d87cf0876 0x1d1c075823b1596) (w 0x2cc027871305b6 0x236c55d404f8096 0x18dc33482ef0582 0x142c38c80eb0fda)) (q (w 0x8c44fe89071582 0x1be4390872f0e4e 0x13e025859b009e 0x2c435288ef1275) (w 0x15c40434055815a 0x107c4198587065e 0xf4c024843b060e 0x173440786e11186))) (q (q (w 0x3ac3f686390c66 0x4641de83ef079a 0x1b434186fa80db 0x634268870d00aa) (w 0x13c2cd87030e5a 0x1b60278a030096 0x1b43898a850f85 0x1664025804f0b36)) (q (w 0x1b626887da809f 0x21e3998acb14dd 0x4963e9818d0f39 0x1fa41b38a03010e) (w 0x4fe0598732810f 0x1ccc4488a810fe1 0xddc186860f0bb6 0x95c46183d30032))))))) (q (q (q (q (q (q (w 0x18cc2df880f027e 0xef407587ed0c72 0x1a1c537808709b2 0x6604384d3079a) (w 0xa443b586810fb5 0x134c28c8717027f 0x12c02780870032 0xa6c46a86be8033)) (q (w 0x4640598a52809f 0x17e425585c4810f 0x16442c689b710ba 0x5461de823b01d6) (w 0x241c36f850d154d 0x544390872b0e4e 0xf34134804f0462 0x21c23b804b0232))) (q (q (w 0xfbc00c846708d2 0x81c237404f89a2 0x7dc03a85910b1e 0x54c0d6808102aa) (w 0x174406b839f0266 0x18ac197850d0566 0xa842b982490c5e 0x26241e8817914aa)) (q (w 0x115c4778447043a 0x127433682ef0876 0x1afc1d9896d05aa 0x1bfc38687090df6) (w 0x119c1de870f0e06 0x1cea03ac46908ee 0x1d453f808181c6 0x12c25484d1009e)))) (q (q (q (w 0x119c234808708ee 0x1ba2027c3ef0032 0xecc29285170c62 0xb5c42d84fd074e) (w 0x1b7c1778447100e 0x207436882310b52 0x8f433640e38e5a 0x1541d9896d093a)) (q (w 0x280c38187090d7e 0x11dc23383bd01d6 0x1d2099c4a908d2 0xbaa02ac46900aa) (w 0x8c41488081099e 0x1344027813300aa 0xfbc1e680e30952 0x11dc233804b0232))) (q (q (w 0x26da027c01908d2 0x1cbc0a88a910b22 0x1d1c14880eb14b6 0x1dfc36a82db044e) (w 0x46402787dd0e26 0x166400c84770096 0x13c0258716809f 0x123c2d740558006)) (q (w 0xef439980b3091a 0x2b7c36c407581d6 0x206118879d0f8e 0x4641f783cd0b61) (w 0x204528843b08ce 0x6403a87e90e66 0x136402a8003009e 0x8c43ef874a8103))))) (q (q (q (q (w 0x1e744fe8a8681c7 0x1d2c0718ac105aa 0x136404087e90462 0xc027801907de) (w 0x4943f4408180aa 0x13c03a80188267 0x13c09240758006 0x26da0a9c0030102)) (q (w 0x2a4438088911572 0x9a400280eb0616 0x185a0aac7330476 0x155c0c481630a8e) (w 0x1dac3ed8891136e 0xc2c54881550e66 0x1400180eb0fc6 0x134c3f4415584d2))) (q (q (w 0x1d4043815302aa 0x13c00c846707de 0x226200cc0810006 0x1dac3ed82eb043e) (w 0x1d6071874b0516 0xb4c3ed88990fa5 0x1464269874b00ea 0x13c04080190266)) (q (w 0x1aaa00cc0550006 0x136452784a906ce 0x1fa4269813e80ab 0x6402a8717024a) (w 0x66001804b009e 0xca025c50f120d 0x1fcc27485cb0c5a 0x1fc42f685f30bee)))) (q (q (q (w 0x1f22019c3bd0476 0x202a027c7cf09a6 0x3ac12b834d0696 0x2a4427385c480ab) (w 0x16442c689b70bf2 0xef4059823b00aa 0x9a400280eb09b6 0x1cbc318872a80ab)) (q (w 0x18c43a240759266 0x2061e682db0e86 0x135404082db0e8d 0x137c26d84e3100a) (w 0x1d402a83cd068e 0x137c26d84d5100a 0xd1c00183cd09c6 0x4ec4c440038032))) (q (q (w 0xa440ce80c080ab 0x1d450187ce80eb 0x156c1a383cd100a 0xc26d84df09c6) (w 0x206c3ed40038032 0x136c40284d50fd2 0xd1c26f84e30006 0xca001c3cd0032)) (q (w 0x660598269000a 0x14942b8850d12a9 0x12d40fc86db0cc6 0x13d425284b70f2e) (w 0x1d643af875b0aae 0x71c26e84e109ae 0x1d5c40c8aae8067 0xcc37e859b0ea2)))))) (q (q (q (q (w 0xc48e80030d16 0x2cc0a88aca8103 0x161427d8ac6810f 0x230c21d8587151e) (w 0x306001855101be 0x20fc4d0832f14d1 0x1b0c2f186a90d46 0xc3ab85670182)) (q (w 0x5140a181148183 0x13ec14182b312aa 0x10ec2c985870582 0x19a444983d10a62) (w 0x18cc31b85bf101e 0x202c1f884ad0c72 0x1434193833703e2 0x13242668a8d0a16))) (q (q (w 0x30429c853b0a7e 0x2cc08c83bd07de 0x13443ad85670b36 0x30600180870e6a) (w 0x2552071c32f1591 0x38c36f844708ae 0xecc42d80c108ce 0x21c454859b0eae)) (q (w 0xfbc1e684d10eb6 0x1d4401986fd0e36 0x20604081190006 0x29842cd87d50ead) (w 0x1bf404087590276 0x247400187510066 0x18c43ad40818006 0x136c26a875f0eb2)))) (q (q (q (w 0xf34040834709be 0x20600180330dfa 0x212c043c4ad04b1 0x30631c86330b7e) (w 0x1d8a08ac31110dd 0xd72040c0030102 0x35c28f883506ea 0x18f419b81bb109e)) (q (w 0x216412e80c5016e 0x156c345865900d2 0x73c44740c58dfa 0x1434071852b03a6) (w 0x1af441f8955074a 0x2b32099c0b10d52 0x13ec296413f874a 0x298409f8955075a))) (q (w 0x1a0a8c5710ae6 0x18440708325002e 0xe341958591083e 0xd44618049064e) (w 0xf3407586e1084e 0x17342fe811907de 0x203c31287f30c5e 0x3c3bd07a2))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1139516814435983424),(2,1491011),(3,180358438706816356626264943021038072477479399573364756),(6,119860593524869),(8,119860593524871),(9,119860593524883),(10,810728206269186100),(12,26297272793356932942725145),(13,936845489248256133),(16,65289816597521516652331161),(18,98967322140813),(25,1139516270921121833),(37,8892371098750474911919),(39,131956832239716),(42,1139543212245393585),(48,7969862727489610219653),(54,15436071013),(55,609133602681357536394053042308),(56,900812294652559497),(57,954862087519273109),(58,73752924560151223750533289),(59,7674638254518985359493),(64,1139509667610402880),(66,1139544861982818515),(67,11363649250904626339860),(71,1085473625552027807),(75,11275313192),(77,896324638145159302),(85,7748447747163028619411),(96,12654921344860387975188),(98,42041723999409658871174698705071964184),(100,972894629849899161),(101,1139529467276435661),(102,8449599696438547423365),(104,959376134184804486),(106,7822243731756700311687),(107,130857387475110),(110,65289853472986468395065491),(113,1085494517682479270),(118,1396163716931960851),(122,69822587354720235020296339),(124,716156463525953662),(125,68009493773203470409785497),(126,9335151505514488570013),(127,596756922297743321976731410582),(138,9335151505515361181897),(142,1391626030229389320),(144,981897982156275784),(146,9335137974918558023752),(147,68916741666351189388239046),(148,1139543212245508265),(153,344405803003097073990052744722918678929429),(154,131953610186806),(156,5132046385739881891808669817422000),(157,139104396026043),(159,1085494517682479280),(164,139103322177741),(165,8892362086054467592393),(166,1387141674270367764),(167,132504104542361),(168,626473528865954322635401011264),(171,1544768760739938326),(178,1085497266461343919),(179,9076770979996205965462),(192,1071983720276615343),(193,1085491220020134093),(194,995412079304810661),(197,31149669887231648398653689182141701081080587763718),(198,1139543212245459137),(200,9003002018649833898131),(201,10773348923201055662084),(203,6789194547778630516869),(212,1139536064345972893),(215,7969862735186191630484),(216,11437229051169969717255),(218,10847144907794660253702),(235,15436677288),(243,1139543211977146573),(244,307041168638452088749129244700),(248,12483674284),(253,130305081458861),(261,5132053815798116866811763071819941),(264,999895335752163482),(268,131401304367238),(273,106115355779217),(275,106115221495967),(281,8892235968219517862033),(287,106114684649631),(288,12885934205),(291,8449581680390569533588),(295,100067639189659),(297,123709823844559),(305,9334876759545986883717),(307,106114684625049),(309,139104597278939),(312,11437553330685045162015),(316,855785096552431766),(320,8523251547150365401238),(339,981897982156111924),(340,139104060448925),(346,534855084371945943980223701127),(351,12080128052),(353,11437373174605322436639),(358,311992928795602618697247981598),(364,105015642783903),(365,12953510057),(372,58337533813963676439658654),(378,11437260579116945760281),(381,1031445275377049801),(382,162184811020387),(383,108311694327940),(384,109411205955716),(385,116008275722372),(386,124804368744580),(388,3813890259492879036830220177704968389874860052),(396,9003051565391755419781),(399,1026937276964864197),(400,954875284611965060),(401,1026932878649892996),(402,1026937276964839556),(405,12027736546106405347334),(413,1085497266528592041),(416,963883583378350214),(417,1035941177416278150),(418,1035945575865442438),(420,12886376500),(423,1031441426146336915),(434,9076798003793396162710),(435,9335137974921376809032),(437,112709740839044),(439,113809252466820),(441,120406322233476),(464,8117540287063193264261),(474,106114214781081),(485,981902380739747986),(490,8523368657784919367830),(491,12544222866020157857817),(498,990910679573102740),(502,11437373172956055117855),(507,1400671166997774358),(513,999917878962077846),(516,1013428127551529110),(527,596751784289227494804981743752),(529,16912908340),(530,8855504633851362386068),(531,12617964804669589348377),(539,8892362091551219982469),(543,1099008066820137156),(545,11327819759493404175905871173449046082901741060116),(565,117658348167263),(566,16913399905),(569,1013429776952729733),(585,8301940157861751627911),(586,9002984002601856114836),(595,15436906723),(599,106115221553215),(604,129757741613220),(606,130857387319462),(629,1040433780048076967),(630,8302003224201131188381),(631,972891882211819653),(632,12080390196),(642,1080994217999302828),(643,1135039063399170220),(644,1135037413527748780),(650,131957436039342),(651,131407076245678),(666,1927607717301207090),(680,72846303851796762539057302),(693,1085491220020109513),(694,11437553313092724842521),(695,9076798002144061571207),(699,138555311210682),(707,16980476124),(709,12618009843414641926169),(724,1139543211977056432),(727,27808430166941764950343700),(729,9335137989218249908424),(730,28412966877236173258014740),(731,1008928926910234782),(733,75566866777478066511241399),(734,1878051627853185044),(735,3547445),(736,1860053722890649650),(737,76473007690309087920578710),(741,3514649),(742,3547417),(743,8892344072204908544196),(745,1265563178176757782),(746,3219749),(747,74356907868128918665355417),(748,8449559153044570308740),(750,3186983),(751,3252519),(753,38386604889056314461986836),(754,1783483730447679532),(756,8892362091552025682056),(757,8892371098750474723463),(759,626473226745224915018055024799),(760,3121461),(763,3383607),(766,3547447),(767,1080994217999245484),(768,106115020226713),(769,12953452607),(770,8523224525002509770911),(771,3318087),(772,9003002020299101733012),(773,9076838540037124972679),(781,8302025743848535875743),(782,1966145),(784,1022438075987951764),(785,954843394345042004),(787,1139536614974136484),(788,37783433354946641343717405),(790,3514709),(794,1139534415481462938),(795,3514711),(797,1085491220020134033),(798,864771401797632064),(800,1134987379439861884),(802,80273342496894),(803,8449622216635707965641),(806,1080944183911415920),(807,963850593599782998),(808,977365238222078024),(809,819735405523927094),(810,1035908187637710950),(811,1008886589873487968),(813,8523251547150365327510),(814,981897982156251301),(815,15302459433),(816,1013430876867518665),(817,139105000104165),(818,106115221545127),(819,8892344072204908527752),(823,7932955736241568268438),(831,810733705034899477),(833,132504104657077),(834,131953476304948),(836,125359359328352),(838,1535760461839237140),(853,16107995304),(867,711649014467035166),(873,15302197374),(877,16980222149),(878,15237433991081509568537),(879,72846082666534654992613528),(880,10330568524683177787400),(881,1040455772025577638),(882,2064624),(883,15302656100),(884,1026940575633997924),(885,139104395952301),(886,8892344075504718618825),(887,968358042658701438),(888,11275321445),(889,16107159649),(890,8301994201055266766984),(891,119860593524861),(904,963883583378350231),(910,9335065929974743187652),(911,7121235938906178003080),(923,8523224525002509721750),(924,138551418560681),(935,8523409190731656716435),(942,544759510605636768728511316108),(946,125356406538292),(947,131956697628724),(949,16107995262),(950,9224227823600260079763),(952,1098978926540431508),(953,15302459518),(955,125357748633630),(956,1098979476296318997),(957,16107995336),(958,72846303932873101911859335),(960,125357748830262),(962,125358554284116),(964,16912449601),(970,69822476674255792762953875),(971,73753182891143742128226472),(979,981901280825409620),(986,981902380337037398),(992,7859209275848755560580),(998,8265100717857529208985),(1002,9335137994716411928752),(1007,869299193969508521),(1010,72846082630501455765430365),(1011,16912449633),(1014,1540282755446382614),(1015,108313439240333),(1016,11363577188362450542617),(1017,3383639),(1018,1400637077976170516),(1019,25691961310803128658108438),(1020,15237433991081979469849),(1021,15033409632),(1022,139104999973077),(1023,7969952822025367494789),(1024,11363464594523139842073),(1025,8744711522236567945300),(1026,76472380410924840117895208),(1027,106115691282591),(1028,60151327966379042438529044),(1030,2548021),(1031,3416405),(1032,9335151512112632447172),(1034,7121235938906178003079),(1035,73752777004220180550230217),(1038,76472823101226624624623688),(1039,125359358795872),(1040,106115355779241),(1041,131954818482248),(1042,8117540287063462060180),(1044,16913268832),(1045,1387138925356941332),(1046,139104396026076),(1047,9335178522157671809108),(1048,1098995419416273043),(1049,139104999932085),(1051,9335025395928627650708),(1052,105015844151461),(1053,3416373),(1054,139104395952333),(1055,139104395829405),(1056,1265544484197122068),(1057,1139534415213011140),(1058,549711876332749477534313398420),(1059,9335025395928628043977),(1060,8523395679932774531204),(1062,6235688627930359955582),(1064,1139548159779184797),(1065,1085498366040318149),(1066,1013428677374435525),(1067,9224371956933029240979),(1068,8892371076208741654664),(1069,1139543210835943593),(1070,2287643992258964013076),(1071,1139511873076895765),(1072,689133764974985270),(1073,1040445326731427912),(1074,7969952819276588228756),(1075,1031448573777617060),(1076,74357940935341590908985522),(1077,1387141674270367780),(1078,1139531116677685405),(1080,76473634987712128721838227),(1081,1139543212245663908),(1083,2810167),(1084,2064449),(1085,76473634987712128990462130),(1086,8523409192380991725769),(1087,8523251547150365376678),(1088,9298244511516996534476),(1089,833265998501306502),(1090,12953444519),(1091,132507124498513),(1092,74357940935341591244529842),(1093,1139516820879220900),(1094,4949479939901214698630587385962646),(1096,11363577185613537116185),(1098,38386530966984125631946777),(1099,2793753),(1101,75566940623001157109170323),(1102,1008926177124515936),(1103,1126004372998119578),(1104,1396146124611698710),(1105,1031448573777313925),(1106,16913006656),(1107,75566940623001156706558099),(1108,8523260544995784310824),(1109,9076897086833086128283),(1110,113260906021007),(1111,999917878961954963),(1112,132507124736176),(1113,113260906135695),(1114,16108011621),(1115,12544348966810663952413),(1116,8302003217603390636168),(1117,963857191877664901),(1118,74357239914028594649227462),(1119,9076811514592278274246),(1120,972895730301067411),(1121,3468402264857574031380),(1122,9003038031501988372648),(1123,9076694401758298259591),(1124,131957435981998),(1126,972878685790216327),(1127,132504104665271),(1128,1013430876934611145),(1129,1139534415280054473),(1130,132504104665247),(1131,1085491220154351823),(1132,1085491219751690447),(1134,1135024764445753439),(1135,972878684850667653),(1136,106115221414033),(1137,1139531664353304724),(1139,138548666687512),(1140,76473782561664164414267527),(1141,106115221610641),(1144,16912678936),(1145,38386530966984125564821529),(1146,71939609680760917881831558),(1147,138552693219412),(1148,138553766961252),(1149,138553901178982),(1150,12214837302),(1151,1108012517093875847),(1152,7969952822025031950489),(1154,1040449725718405270),(1155,1085498367181136048),(1156,1067447680156934276),(1157,8302021240249378193558),(1158,139104597319899),(1159,14228103252),(1160,8523224525002509566087),(1161,524947029663407545651055624217),(1163,8449437547608159715461),(1164,1085498367181185200),(1165,16913006719),(1167,963870386419851397),(1168,8892344063958369771673),(1169,869295894964830367),(1170,12544348967910376710169),(1171,1013430876867526809),(1172,16107601972),(1173,9003096601389707141321),(1174,8892344063958369992857),(1175,138550545735732),(1176,1108016365720871110),(1177,125357748813876),(1178,16913399873),(1179,16107765801),(1180,1085473625417785503),(1182,138553767559292),(1183,1098979476296319109),(1184,9335079428127295185064),(1185,27808430103891370167140360),(1186,936845489248239625),(1187,869299739899117598),(1188,1098984424232886436),(1189,227806659189820762165157765140),(1190,139104597278907),(1191,1139528917520589001),(1192,65289669037080275546341511),(1194,981897982156210240),(1195,119860593524862),(1196,7932969250889076744342),(1198,8781690619463803961513),(1199,8892303534860459868296),(1200,1040457421293019305),(1201,8523395679932775022793),(1202,1098984424232886420),(1203,1139516820879220884),(1204,16912466017),(1205,2064481),(1208,28412966877254315602550804),(1209,134702322122836),(1210,1071983720075550921),(1211,8892235975917911023752),(1212,108312969494662),(1213,74357461157846294518423702),(1214,1040455773166313607),(1215,990909029500002437),(1216,1013429776953188487),(1217,1572961),(1218,13422567496),(1219,14227873876),(1220,132504104681649),(1221,4990022472863264925714901640593543),(1222,16913006689),(1223,869292043318198288),(1224,11437229051169768464409),(1225,8043748802220925706372),(1226,15301615657),(1227,9076883578784056795311),(1228,14362091606),(1229,7969961829224622252167),(1230,132504104714385),(1231,1040453574143418569),(1232,76473634987720376133058758),(1233,8523368657784785150088),(1235,604183655912936430039030988932),(1236,66498890031625530464845957),(1237,16108011593),(1238,9076883578782177681577),(1239,124807321968794),(1240,8412697195593711812805),(1241,10330568530181138620436),(1242,1080983771162443888),(1243,11437373172956055117849),(1244,7969930301278451204229),(1245,6789217067426303516838),(1246,10330568523584068886553),(1247,73752444949314404689027219),(1248,8191327264457543311495),(1249,7859218300091782865044),(1251,12618144951404268347417),(1252,1067478469435760772),(1253,981886983952621719),(1254,1013428677844263113),(1255,1013428677307343007),(1256,1035950524204638342),(1258,1139548160853319900),(1259,2408769074122888558802038028300305586097094788),(1261,1085493418237993136),(1262,11275083816),(1263,16107503742),(1264,131404995559591),(1265,7785431306752970793092),(1266,12617996332616766644255),(1267,9335065929974877429893),(1268,972878684850651271),(1269,9003096601389706944685),(1270,131952670220328),(1271,1099008066954502308),(1272,9076770979996407218326),(1273,1071983720276615337),(1274,1139536614974136489),(1276,1035925232349929606),(1277,139104060448981),(1278,1085497267669508272),(1279,8302025743849005637833),(1280,1085491220154351817),(1281,132504104640681),(1284,9003002018649834406021),(1285,10330316306611169271816),(1286,10330559516384411435016),(1287,4685864854622742921247),(1288,1031430430090764457),(1289,1535760461839351828),(1291,1067452079008948356),(1292,15827545123067422515222),(1293,1139536614974202029),(1294,1085491220154384529),(1295,1031442526463664276),(1296,11400326545377130127382),(1297,9076870067985174880457),(1298,73752924623208216073109653),(1299,10330307299411780313096),(1300,4990044759108665685488665401540742),(1301,1085491219550249117),(1302,1085491220020011161),(1303,1085491220154228889),(1304,8892344063958235553945),(1305,9076653869361651949734),(1306,15033417793),(1307,9335137992515777699993),(1309,76473007717332334281031812),(1310,9335065932723052445822),(1311,1099008066954502340),(1313,1135026966690889852),(1314,1013429776953188478),(1315,1035947774888738918),(1316,8302034716407670636616),(1317,138551418609845),(1318,138553498411104),(1322,981897982156013608),(1323,8264952076524132671509),(1324,12617964804669790674951),(1327,1040457421158785193),(1328,132503634845865),(1329,783720903834050715),(1330,100616656371776),(1331,5571340099208631459860),(1332,76473561029586951871897664),(1333,1139548160853123253),(1334,106115691372716),(1336,8523224525002711048342),(1337,10847144917140509089798),(1338,8523251547150365376681),(1339,123157382946868),(1341,1085491220154384591),(1342,1139543212245614788),(1345,132504104714426),(1346,1139534413736353961),(1348,702645113209921557),(1349,8264843990133075779605),(1350,9076883578784056729766),(1352,6308091860250353609142682482032660),(1353,1139541013222080686),(1354,604183958513321706073128992900),(1355,995412079304810628),(1356,2821372337703397568968753383173936419148341380),(1358,26297272829391227653955609),(1359,1013431426018943123),(1360,69218825511269061470003365),(1361,1085493418036633764),(1362,74357830277398993468489897),(1363,9335065932723052249140),(1364,135805055565988),(1365,74356280539203979342659716),(1366,311992928795602618697113722910),(1367,8892344072204908306585),(1368,309510702520417535216155017236),(1369,1085497266327330992),(1370,702630816807034901),(1371,1085493418237755565),(1376,9335137999112310808745),(1377,106115221520543),(1378,1139544860908839089),(1381,30528845325015144573870105),(1383,1085497268072218831),(1385,9335137995816192082120),(1386,4685864854622742945823),(1388,1099005318040944677),(1389,9003042556543233335429)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1968701,get4 s1968701 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1968701 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x29a404c80d506e5 0x38c13f893f12aa 0x90c14387710ace 0x10ec00387351152) (w 0xf3406281330b0a 0x29ac254855b0e9a 0x1bf4268875b02a2 0x136c3a8808109ba)) (q (w 0x1e00187630006 0x255428783a50a45 0x198c09d857103e2 0x286c25a831109ea) (w 0x135c3a8875b094a 0x5e27a855b09c6 0x12dc01ac5490cc5 0x13d400b86fd033a))) (q (q (w 0x156c00180070eb2 0x16643b140078102 0xc00380178ebe 0x1e22785848007) (w 0x7c2040c50d12ad 0x4f421c40c589fa 0x288a06ac53d0a72 0x7e425b40e18a1a)) (q (w 0x265c0f841338f2e 0x186a0a8c5490ae6 0x15cc54941538746 0x1404231858082ab) (w 0x63e43b83f2830f 0x116c2c281550b0d 0x2a421a83ca82ab 0x2a612485bb0566)))) (q (q (q (w 0x279a0e7c41110f9 0xa1c53841d3881a 0x3f62af80fc83c3 0x2b6a07dc28f01f5) (w 0x159c4cb41f78abe 0x61e2ab818683f3 0x552103c41d155d 0xa4449c41558aae)) (q (w 0x1d62af8074841b 0x2a6209cc7d50271 0x3f40d4421d883a 0x3d614680f481fb) (w 0x3120d4c0b10bc5 0x3162c285870ae6 0xe9410fc5110a55 0x8f61d486708473))) (q (q (w 0xef449088091461 0x3fc1cc871084af 0x286a07fc9f312c2 0x4ec33181f10a92) (w 0x27ba107c523041e 0x13d42ad84a50416 0x4fc10481c28417 0x83c3ea420981c6)) (q (w 0x97614688ce841f 0x140c2c185490c4d 0xbb41678a6d1072 0xa3e2ab828d05e6) (w 0x11dc077818f04e1 0x9c655a8732831f 0x1d2a150c2931281 0x28d400142c990be))))) (q (q (q (q (w 0xbe632f870285ef 0xc2e001859d05ed 0x1c2a186c59d13bd 0xbe632f82f909b6) (w 0xd36001859d0da5 0x129450d81510cc5 0x135c3ed43758ace 0x83a1c5c71706ef)) (q (w 0x13d41ba81d70766 0xb8414e829f069a 0x208a107c30b0006 0xc3214ec93713da) (w 0x1c2a107c003041e 0x28d214fc4db09c6 0x1c5c271879d0faa 0x13d425281330006))) (q (q (w 0xa242ce81338aae 0x83e1a6820f0006 0x15042b880e112ad 0xd441bc8320861b) (w 0x131c0df88830a4e 0x15cc0f8850f151a 0xa6450d86630a82 0x27bc25a802d041e)) (q (w 0xc17083cd094a 0x6fe1a684f50aae 0x6fc001859d0715 0x83e30e8002837f) (w 0x4cc1a641bf837e 0xa662a08a8c8267 0xd4638484e30f1d 0x148c2c084470101)))) (q (q (q (w 0x82c18883b3061a 0xe2c2528133096a 0xd3427a8557079a 0x83c001859d0616) (w 0x2cc51b86a08267 0x46a105c73304e2 0x18e406085cd05ca 0xd360a184388183)) (q (w 0x153c1898957088e 0x26b4266841f03e2 0xfcc1fa8467064e 0x1a8432280650182) (w 0x38c06f81050216 0x6e42a880fb02a2 0xef41e683ef0ace 0x4cc1d9885b0006))) (q (q (w 0x95c56586a08183 0xb8c17287f681f7 0x292435080eb0032 0x3043a580fb08ce) (w 0x146409981c70006 0x25c435040c189b6 0x21c1e940fb84ae 0x110c41d880f056e)) (q (w 0x39c4d981750b92 0xc4c51e4087877a 0x28c410e8497065e 0x21c350841d1242) (w 0x3ec233847508e2 0xecc10580c10db2 0x1f8c3c387730e66 0xf342bc83ef0fa6)))))) (q (q (q (q (q (w 0xbdc00181330b56 0x1b603687d2810f 0x30639484d10e55 0x1b207dc81f0f7d) (w 0x21e001859d010e 0xc8432e83b3159d 0xc2c416844708ae 0x12944f784b5033e)) (q (w 0x13d42ab8133079a 0x4ec5304105810e 0x1f6c26a879d0faa 0x4cc04381050616) (w 0x2182043c0030b3a 0x16ba082c26904c6 0x19f40bf85b50fca 0x1dcc35080df0466))) (q (q (w 0xf341f781e10372 0xa1c1858003077a 0xa1c16480870266 0x4cc043826900da) (w 0x4cc03681e1020a 0x25340f84105810e 0x1674082410b8ab6 0x13443c941058006)) (q (w 0x13543e4417589b6 0x1aea0bac1750f22 0x10ec22d85af02f6 0x42c110804a82ff) (w 0xecc075885b02fe 0xc1de87730e96 0x41418580870266 0x12e001859d0d42)))) (q (q (q (w 0x21442a4883f0619 0x12c2ce87731512 0x1b4001830b010e 0x2482025c0030b3a) (w 0x115c3b98957065e 0x12c1858133088e 0x1641d38340820b 0x21644ae89070a56)) (q (w 0x42c0f782210a1e 0xc2c1f781050dd6 0x21c099804b052a 0x81c0ba80030b3a) (w 0x12e18581330096 0x44009800d0609 0x67401a8872820b 0xd609980870096))) (q (q (w 0x1612025c8b5009d 0x83a027c5490a76 0x134c3954035806a 0x134c3c940878e5e) (w 0x174c08d41338f32 0x7862b8858082ff 0x82e05e83c3106d 0x228c107c02907c9)) (q (w 0x115c3d3421d863a 0x12944334233888e 0xbb456282f284af 0x6e42b38a2884c7) (w 0xade23d86de852b 0x21442342c98f4e 0x92414142e389f6 0x86c531816a85cb))))) (q (q (q (q (w 0xbfa10dc3930722 0xc7418d80110026 0x6c607881b085ef 0x4c18182ff0e39) (w 0x16cc1d78011001a 0x114c51684a104a6 0x13f4047430b8832 0x23e2c285870ae6)) (q (w 0x27ba189c3230e39 0x10fc123431b8aae 0xc762ac84f5062a 0x156422583c107c5) (w 0xe762cd86f286eb 0x26dc13782b91559 0x171c41d85f7029a 0x3ac11d811b0b92))) (q (q (w 0x118404742b9815e 0x1354092408f8ab2 0x99c350412589a2 0x166c09287da84cf) (w 0x1244040888687c3 0xfce21d844b08ba 0xfcc2c285411341 0x1fcc321858b064e)) (q (w 0x15644de85c70b9a 0x99e118826702e2 0x161402781b70531 0x99c35d8461018a) (w 0x138c1b342678ab2 0xf8413382998e2e 0x166c1f7846b0db2 0x1d2c4a387de84cf)))) (q (q (q (w 0x23c35d817d0572 0xb841da82310d42 0x99c14c81610fc6 0x23e4c1839d0b36) (w 0x3bc4db8a190bf5 0xa6626a879c84cf 0xfb215cc4e30f39 0xd9e16580ef07ee)) (q (w 0xf86118829105d5 0x46c1f980ad11c5 0xb043fc85c70c7e 0x8c414883e10d42) (w 0x7c21f9c48b0f9a 0x4ec2928a1b0a1e 0x1f4c27a84a500aa 0x1f6c1f9871709ba))) (q (q (w 0x1aec0b880ef024a 0x1d2a07ec73301fa 0x11ac36c80fd0d06 0x23c1f78733073a) (w 0x97a07ec9830b36 0x201c2a68291032a 0x8c414883e10bde 0x112c22e808082e3)) (q (w 0x13d441680550a4a 0x4943ed86f10fa6 0xe742ac873302e2 0x260c07e859b011e) (w 0xc0c06983ea811f 0xbdc009800d0022 0x99a07ec5590a02 0x15c417b41258596))))))) (q (q (q (q (q (q (w 0x27520b8c9d514fa 0x15c44da41958ae2 0x99e22e895684bf 0x1a221f9c45304c5) (w 0x29b454143f7811e 0x27ec2c284fd0ae6 0xc2c14d84530ab2 0xfcc1fb441f87ee)) (q (w 0x20721f9c559083e 0x107e254851909c6 0xfcc27a89fb0e12 0x16743e343f3811e) (w 0x23c21fc757086b 0xcc37e444387e6 0xce1f986d30b3a 0x110c01984531059))) (q (q (w 0xfdc20f843e8067 0x87a1f9c08f0e12 0x42c4c4821f874e 0x15cc3758a5507ef) (w 0x13ec26e88330ae2 0x5fa20fc45313f6 0x1ba20bfc47702de 0x15cc375841f07ee)) (q (w 0x13ec22988330ae2 0xce1f9803313f6 0x167437e84dd0eb1 0x114c41680330da6) (w 0x8e43c7403387e6 0x13ec2b8889d09b6 0x31411885870b0a 0x1e3a1f9c5590f7a)))) (q (q (q (w 0x1ef426d80fb027e 0x107e30189b687ef 0x112c22e83f71139 0x23c019823107e6) (w 0x22721f9c08f087e 0x5c41fbc44b08ba 0x29840b281f0887f 0x13d42a4857313ea)) (q (w 0xfcc094843e82cb 0x9aa1f9c033011e 0x53221fc4530ab2 0x9ac090414d815e) (w 0x114c2ac84db0ad6 0x20ba221c2310b52 0xd422186e90ae2 0x8c42d484530a32))) (q (q (w 0x312221c03307e6 0x8c42ac8453043e 0x87e1f980330886 0x1a821b3c47706cd) (w 0x15ac3b94443840e 0x136c3a8446388a6 0x114c2b5846b8eb2 0xc4a231c4630b3a)) (q (w 0xc4e22985591412 0x87e1f9821f08c5 0x5c64ea816502e1 0xcc1f98453043e) (w 0x1f0c2cc87c68067 0x23e019808f043f 0x1aaa12fc25f0b09 0x187400b43f38066))))) (q (q (q (q (w 0x118e28089fa802f 0x255a21fc43f136a 0x16643fe857108c6 0x191c14e443f887e) (w 0x114c2ac85850a96 0xfce047803307e6 0x97a099c9ab0265 0x1dec2cc841711a6)) (q (w 0x23c22985590ed6 0x23c019843f0066 0x131c1cd849684bf 0x1dec19784170746) (w 0x6dc264404b8096 0x191c0f881330a26 0x152c2b9804b0a06 0x27ec2c2804f0a82))) (q (q (w 0x114c019855904be 0x34a019c3f3011e 0x32c250404b8132 0x15642c2854b0626) (w 0x145c294408f88a6 0x3f4042871c84bf 0x216229855905ee 0x152c0c380110605)) (q (w 0x21438e820b019a 0x261a042c45305ee 0xcc3d080350066 0xd43c240fd806a) (w 0x16743d641878066 0x16643d6420b8ea6 0x1bac08543138f52 0x143428782330217)))) (q (q (q (w 0x10fe271878a87e7 0x118e01980350e0a 0xe9c11981e10f4d 0x13d411885a90a5a) (w 0xd418981e18aae 0xcc23180fd030e 0x61e01980350416 0x118e3d184dd0e09)) (q (w 0x61c0c68033006a 0x82c01980350626 0x1e8a237c0350066 0x11c601a803309a2) (w 0x56c1ae80930fdd 0xbcc09e81d51166 0x49419386af099a 0x1cf416486cb06ce))) (q (q (w 0x314560804f0a6e 0x1c8c11987a703e2 0x1e941f9813f0a1e 0x216c103869108e2) (w 0xecc4fe89070b52 0x16643a987a90462 0xcc1f787ad0b3a 0x11bc07e8187006a)) (q (w 0xc4c0f0820a824b 0xd407e846f024a 0x7ec28240338066 0xc5420d83e281fb) (w 0x61e0e0887e824b 0x3220eac41b048d 0x181c2f040c98526 0x82e18a835c83c3)))))) (q (q (q (q (q (w 0x12d2164c4df0f39 0x1fa21f9c37d06f2 0x137c35b42c98592 0x34181446f8d5a) (w 0xa6614c87da88e3 0x11d639584d50e41 0x105c229855905c5 0xd8c01e835885c7)) (q (w 0x123e05c884c891b 0x32248c8df025e 0x5c2251c3a5075a 0xb3c44f417188a6) (w 0x133e0f7810a8997 0x6e414385671465 0x139e19984cc89b3 0x13a61df840d0801))) (q (q (w 0x46a288c50d1261 0x17a43cd45278166 0x14f63e287ab0fa2 0x110412a85f10afd) (w 0xc2212ac2bd016a 0xef42e5862d0c6e 0x2d450988b68613 0x1536223849a8a8f)) (q (w 0x15fe3db85990f75 0x22c0464581806a 0x1edc4ea87b08117 0x162e2cc87a8811b) (w 0x16142c3855701f9 0xdcc088898a8b1f 0x155c18f81a7005e 0xaac157807d0b0a)))) (q (q (q (w 0x15c41b6814703da 0x7c2017c3c50ad2 0xd0c3758a6d12f6 0x2840a280a70816) (w 0xeec038802f001e 0xf142b4836d06e2 0xbe2b8883300e6 0x3c13988f50685)) (q (w 0x14540a3804f05de 0x1c60f581ed0456 0x29b42c385c301f9 0xdb41b883fb00e2) (w 0xb6c0178a1d11d6 0x104c2068411093a 0x11e422386350a9a 0x102c13a858e80e3))) (q (q (w 0xbc4758a1d00e2 0x15a431a857106da 0x10442068413078a 0x11e4223849d0a9a) (w 0x88c177402f85b6 0x86425e866e80e3 0x1041a18071115a 0xb54087816d0816)) (q (w 0xf142b483710286 0x1c653682ee8083 0x22a039c98909fa 0x36400e82d30012) (w 0x3f428280790446 0x155c03983bb084a 0x215c154813d0b0a 0xdb41b88041005e))))) (q (q (q (q (w 0x104c31a85711066 0x12742a68411081a 0x5fa017c479088e 0x1374046404181ce) (w 0x1c1c2b8844709c2 0xbe019802f05b6 0x1ce16d82851281 0xa140d08a6d05d9)) (q (w 0x23a432740799116 0x9e42a085690132 0x15411b866504f6 0x90c0d08a6d05d6) (w 0x23ac4b3888b0052 0x15e44b98073050a 0xcb420040738066 0x264c46082fe80fb))) (q (q (w 0x74c047894f1336 0xbc1df840d1086 0x1c1c26e87b08117 0xcc231808b011b) (w 0x23e28085868117 0x104404789ff0f4d 0x152c331858a811f 0x8cc23e832d0802)) (q (w 0x15a40178411011e 0x1e7c382843f0f5a 0x1ba047c08b0066 0x21423e84e9115e) (w 0x15a41df840d03a6 0x138441687b680df 0x114c017806f0e0e 0xcc039808b011e)))) (q (q (q (w 0x6343d8406f85b6 0x138426e878d0f6e 0xb6c01a870709c6 0x104403e407380de) (w 0x13bc181407d88fa 0xcb403e89c1115e 0x11f42b484110746 0x23e16d82f88117)) (q (w 0x56c0ac802300f5 0x1e742cc87988047 0xa7456981d6814f 0xb6c1e6808f01b3) (w 0x10444e6406f80de 0x3f60288a0a811f 0x26d417f89930b9d 0x10440088013001a))) (q (q (w 0x104427088d3021f 0x5b44698a5482db 0x104416d802f0116 0x234a037c07300de) (w 0xa3c03740738822 0x237c00980da8117 0xa34081808f035e 0x160418940db883a)) (q (w 0x116c06d825d02db 0x114c017841d11a6 0x1bc146808b1282 0x15a42eb408b85b6) (w 0x1c743d380350f6a 0x3417f83010606 0x234c04582530026 0xa34017841d0926)))))))) (q (q (q (q (q (q (q (w 0x5241dd402f80de 0x97401782530942 0x22e037828d11d6 0x36e3da80350f4d) (w 0x974045841302d9 0x1064045416d80de 0x1602045c06f02da 0xa820b6c06f04ba)) (q (w 0x1e603782db00f2 0x114c019816d0f3d 0x237c4eb416d8116 0x5b42098103035e) (w 0x116c16d88eb00f2 0xa34017808b08a6 0x153c200402f80de 0x1be2ab84bb1552))) (q (q (w 0x1e9a03cc1350e95 0x126c23c82530292 0x36417c408b8826 0x40e2cc895681b3) (w 0xf3406c4135936a 0x36622980d882db 0x4c0bfc2ff1085 0xec423987a70022)) (q (w 0xc2c06583ba834f 0x94c23c81a70116 0x5b406c89270936 0x11e42a6408b8826) (w 0x3660a4800c8197 0x26d20a4c4130291 0x191417982310b32 0x3640a480130022)))) (q (q (q (w 0x104c04582970196 0x84037877a81b3 0x22c14b825308a6 0x127c1c788d906d2) (w 0xa420980d908fa 0x404045836f00c2 0x127c1c7840301ee 0x8620980d908fa)) (q (w 0x104c06588d30269 0x43a037c021011e 0x234c047806f0a32 0x8620980cb0042) (w 0xf54200847f0225 0x26d2037c4110aca 0x32c26983590766 0x8403786550822))) (q (q (w 0x264c17f836f005e 0x42037c4110196 0x32c037808b811e 0x22c181406f8822) (w 0x1cc20880cb00de 0x10440658013001a 0x1ce004811280df 0x22e088810905fd)) (q (w 0x1db206cc2bd0299 0x11441f140f78ae6 0x4840a6c2f70293 0x1674322416d8aba) (w 0x8660198724834f 0xc8a111c4f50635 0x1144468422b85ee 0x11e4222849a8467))))) (q (q (q (q (w 0x9e62ca8640846f 0x133426382150a29 0x9ee2b083e2842b 0x15ba147c5990c89) (w 0x11e42b742a188fa 0xbae2b08608855f 0x151a176c0c707d1 0xce4288430b857a)) (q (w 0x83e016820e8627 0x12d218dc3150bb1 0xc6c123431f89ee 0x4bc247812c8637) (w 0x7c09840f981f2 0xba2063c0f9018e 0x191207cc1eb03da 0x2882083c107021a))) (q (q (w 0x436057882b01ca 0x2642b480390225 0x102403e835b020e 0x11144c98957148a) (w 0x4be20783bf102e 0x138c252897d0e2d 0x255a098c79d0532 0x11f423c82f70292)) (q (w 0x19120a4c55d077e 0x138c0988717033e 0xdd413341318f3a 0x168c1ce87eb0296) (w 0x99e17d8315081e 0x11144ab86ef0811 0x103c1df8817025e 0x4bc13387c6825f)))) (q (q (q (w 0x287c18a82fb0052 0x4c2097c7ad0aba 0x99e09787ad017e 0x115402588490531) (w 0x59a174c3db0292 0x11842a089570096 0x1fac33185b308ba 0xba43e385a3073a)) (q (w 0x1faa0b3c3bf07b6 0xba62d1839d105a 0x1f1c20681490935 0x99c014816705d2) (w 0x4c20a4c12f0f5a 0x4bc3d681490172 0x10a41cb82f68293 0x15941df8849080e))) (q (q (w 0x10b418982f682cf 0x15940b380a30aaa 0xefc14c82c90262 0x28e258802d0aba) (w 0xf9a098c5a30f8d 0x15741df83e90146 0x28e09781490f5a 0x10343e383d905d1)) (q (w 0x25a2097c7ad0146 0x28c20687c709ea 0x198c3f541498f5a 0x28c20687c70b46) (w 0x52425a85490f5a 0xe743d6812f0aba 0x1eb4051840d0f8e 0x4be2ac89688147)))))) (q (q (q (q (q (w 0x5262b283391179 0x83c22884450019 0x83e05186d282cf 0x2112133c4090cb9) (w 0xb261df8479088a 0xe5c32e830f0ee5 0xefc29b8407080a 0x99c4d342e98592)) (q (w 0xefc16482e9092a 0xf540364267805a 0x4bc4d342c9877e 0xefc13387c70592) (w 0x1d7435d412f805a 0x1ccc0d5810d03da 0x15841ef836d0706 0xb40c489a70646))) (q (q (w 0x43435d42678db2 0x6244e582c982ba 0x1bbc350808b0e96 0xba601681070db2) (w 0x284219856f0c89 0x7b40fe82e90592 0x15841ef87330356 0x1a8436c81890a6e)) (q (w 0x41c045874b0dde 0x1f1a0fec3bf005a 0x111422582c992d2 0xd840e880d685d3) (w 0x1b44cf83910736 0xf9c17489930cba 0x1a84133830f03fa 0x22c37781070e96)))) (q (q (q (w 0x4be01683bf025e 0x1cdc337828b05b9 0x4bc207877283fb 0x1d2c0dc81fc825f) (w 0x1aec0f581ed021a 0x27439981ab0d42 0x191406880b9017a 0x6242b28407067e)) (q (w 0x4bc1ee802d077e 0x28c107806d0db2 0xcec1ce409d8f5a 0x1d3c19187c706f2) (w 0x19144c1806d120a 0x272423f833f0f8e 0x15944828849080e 0xb41df809d00da))) (q (q (w 0x28c107812f07ba 0x13440da409d8f5a 0x17942fb85df1322 0xb1416385ed03e6) (w 0x2174415823b0356 0x35a0dac18904a2 0x1b40f183610a3e 0x1ccc12d87730ed6)) (q (w 0x1140218039036a 0x1a8436c86450062 0x1bbc08380990e96 0xf7404e80df0116) (w 0x1f8c016812f015a 0x71c05187d30f5a 0x2643104031841e 0x255c32284e70852))))) (q (q (q (q (w 0xeb400f803903a2 0x267c1ac835f074a 0x103c2b289050666 0x22e3b9876b00da) (w 0x60a04ec561137d 0x280c399410788a2 0x6d643c8762825f 0x28c10780310115)) (q (w 0x12440d740318f5a 0x1eec0198a4a8117 0x6be25286e28147 0x74605782bd04b1) (w 0x129400f88ff00d5 0x267436985e90ace 0x138c4a3879d0716 0x7442f985cb137a))) (q (q (w 0x46401987eb0312 0xae20e8c71704d2 0x1c5c0e886bb1456 0x1b943e382db0e66) (w 0x1eec01987eb0b46 0x28e01887ad0146 0x1dcc3b5877d00d9 0x1eb42b088310c8a)) (q (w 0x66e148819b033a 0x59a04ec3c30139 0x4fc2d187c7082e 0x74611880330fd6) (w 0x7fc2d189fd0f8d 0x1b411881d10356 0xcc3f587730ed6 0x22c41dc807a83a3)))) (q (q (q (w 0xaac0f8850f0a56 0x2174056815f02b2 0x1aec22a82ef0582 0x17dc20f407b857a) (w 0xa6403d886b0bda 0x1ee07580330fd6 0x1aec491810d0db1 0x1ec2f48a2b03b6)) (q (w 0x62411885a30f8e 0x6640cf80330fd6 0x1ccc01981d10dca 0xc43dd87ad0336) (w 0x285a03dc0a30e96 0x17a42ae8a3f003e 0x1b9436987c7062a 0x1f6c27185a30f3a))) (q (q (w 0x1c5c01987eb09ae 0x34422282ea8147 0x13dc197833712ae 0x105c18a84b50b9e) (w 0x1b4c3e3879d094a 0x168c372838b09c6 0x158438b80330fd6 0xcdc02b835c81a3)) (q (w 0x28e06880a280af 0x3463dd80330591 0x1eb403d80a30f75 0xc5451f407b8062) (w 0x15741c584e30f3a 0x28e38b86d3038e 0x1eec019807b0369 0xcc43c407b8062))))))) (q (q (q (q (q (q (w 0x182086c0310f76 0x218404540618052 0xfb2045c2970e96 0x21ac2f685f7095e) (w 0xf9c22a86bb057a 0x1ccc07c81ab0aba 0x76408b83c301ba 0x62437a89c313d2)) (q (w 0x1b643dd80330fd6 0x22c1348297018e 0x1c7a045c41900c2 0x22c09640c78e72) (w 0x31a045c419052e 0x2e43228059119a 0xcc20c80610116 0xa5c01887bb0f5a))) (q (q (w 0x1ec350810d0ec6 0x1eec01987eb0262 0xc406840598062 0x1064064873280c3) (w 0x4343b180610f5a 0x28a045c07b0d42 0x944051c1a503fe 0x120446b86e4818f)) (q (w 0x4ac37a828d123e 0xcc063801f02ce 0x28a063c4190f76 0x22c12880c70052) (w 0x4343b1805900c2 0x1eb4018807b0d42 0x88c5508a3e8053 0x11e41b240318aae)))) (q (q (q (w 0xa4411881dc80b3 0x1ee19985ce80c3 0x1b62045c31705d9 0x11341f340a38906) (w 0xf0c05f83e6818f 0x14cc31440c98ac2 0x14bc12a40d18a62 0x250a06ec0d10616)) (q (w 0x13fc55940f98cfe 0xda41b88464821b 0x264c196800c822f 0x5443884ea8257) (w 0x25f42b289f509ce 0x21c2ab84a50632 0x1c8200ac7670d0a 0x146426f8087133e))) (q (q (w 0x57e22282a68263 0x34a0b3c12b080d 0x60c153419b8012 0x60e06588d9154e) (w 0x6ae1d383af054d 0x3e621d845b01f1 0x126c25084790355 0x74610c892e8357)) (q (w 0x41c0af41e387de 0x57e20681ab11b2 0x14b429182250a2d 0x7ae01a892e8357) (w 0xb920f9c3ad13b5 0xa9a0fec569059e 0xc4a0a6c55d029a 0x13dc51f420f8aca))))) (q (q (q (q (w 0x52423c814c84ab 0x1cbc04387670262 0x13c4393840d02be 0x15944984087877e) (w 0x52627887268263 0x1c6c118813914ed 0x1d940438015057e 0x30439982190666)) (q (w 0x30610c8015031a 0x5439384110305 0x30438d85ab0432 0x18e03189e2802b) (w 0x25f202fc05f00ed 0xcc41054077894a 0x5449740c180ba 0x25611a8094802b))) (q (q (w 0x10e209cc00f0335 0x145204dc3e30136 0x12944fa414d842e 0x9c1c1832082bf) (w 0xa0c45681688307 0x290a09bc249026e 0x54e0a9816988f6 0x66e2b383370c15)) (q (w 0x141c21680e11485 0x12d40d083eb070a 0x95c1e180bf114e 0x19042af8567062a) (w 0x82e252819b03ee 0x13e44a489350ec1 0x157c25281a1096e 0x7c41e488688433)))) (q (q (q (w 0x141c07081f91486 0x53426442598ace 0x159c054826104e6 0xf1c04f82678486) (w 0xa9e12185670aaa 0x90c13082770155 0x2ac12d87948157 0xab415885150992)) (q (w 0x159c0f882a70a96 0x15540528282854f 0x6f40c08577042e 0x13dc25d82a703de) (w 0x9641b4836d0622 0x82c2af82430ace 0x12940cd81f70c82 0x85c141420b8432))) (q (q (w 0x6062b381bd0302 0x4c1a0892b04cd 0x157c25286e30732 0xf1c1e1854b001e) (w 0x98212cc3c9013e 0x4a130c24304e6 0x2a2133c50701c2 0xf0c2a5855f094a)) (q (w 0x9642644273878e 0x159c04f827304c2 0xd0204fc55f094a 0x232408480131256) (w 0x1b8c26482830732 0x15541568575001e 0x159c2528243013e 0x99a12cc1ef0abe)))))) (q (q (q (q (q (w 0x289425d84b70702 0x2fc04c828104b6 0x15d415682590156 0x27c2aa88ab0ae6) (w 0x90c252856703da 0x13e4372409f8abe 0x7c40d08a1b096e 0x27c2af84a5037a)) (q (w 0x12dc27c814c8157 0xa0c13f81f104b6 0x157c12180990302 0x13243718399013e) (w 0x2fe2b384a50156 0x5362af81a104c9 0x1b9408a85710025 0x42405283410aaa))) (q (q (w 0x5340f88a8d0302 0x1b8c2648399017e 0x159c007809f0156 0x27e2af8243094a) (w 0x68c0fb8a25122d 0x7041b740a58abe 0x29455584cd042a 0x27c12184a50ace)) (q (w 0x19142cf86568157 0x168c1a840bf8c7a 0x96648d87ea822b 0x7dc12dca2504c9) (w 0x99e2af82618346 0x99c05f819b0229 0x964252809f0486 0x10c4884115850e)))) (q (q (q (w 0x29455580bf099a 0x27c12184a50ace 0x12d205fc1150087 0x13d40a88585152e) (w 0x11419e81810a2a 0x66c0e086e30992 0x286c2af82430ace 0x6fc3274115894a)) (q (w 0xa1c04f81150c46 0x90c25281bf84c2 0xbfc25a42678abe 0x294055811509ea) (w 0x157c12184a504ce 0xae438b4115813e 0x2fe08a80be84cf 0x1904139c5950c89))) (q (q (w 0x1904536818684ff 0xa14052809f0432 0x299a10cc4a50486 0x2b44468477087a) (w 0x191432b86c70342 0x2594311864f0606 0x2aac26681c11292 0x29404f855f0ace)) (q (w 0x8642528243050a 0x230a05fc0bf022a 0x290c234843d0ef2 0x191432b80df0006) (w 0x188c1b5864f06e6 0x61c14080a506de 0x129417082d5050a 0xe04f855f0486))))) (q (q (q (q (w 0x2fc00185791235 0x66c0fb8644814b 0x29438b84e30f3a 0x10c04f84a5050e) (w 0x2a2021c0bf0006 0x181405581f102a2 0xb642af82430ace 0x12940df84a51436)) (q (w 0x10c12c855f0486 0xc02001c0bf0006 0x132426381c104c2 0x157c12184a50ace) (w 0x66c17f4043813e 0x53425d802b144a 0x157c12184a50342 0x146c24b40a5813e))) (q (q (w 0x10ac1b68321096a 0xab42aa83cb0862 0xa2414184210006 0x1b8c46380451192) (w 0x12942b3819b0382 0x10c04f855f0486 0x7c408a809f04fe 0x90c2528261014a)) (q (w 0x7dc1a040038abe 0x60437180450602 0x129400181bd0a26 0xe021809f0486) (w 0x42021c55f13d5 0x15541e082f7063e 0xd040228283055a 0x7c42af8243098a)))) (q (q (q (w 0xc25281f90086 0xa2054c50d0ace 0x2ae0e081a304f2 0x2fe25d88a305fd) (w 0x2fc1e684f50155 0x27c05484cd0382 0x159c00184a50abe 0x70405f8979096a)) (q (w 0x157c25280a9099a 0x2a62b38003013e 0x70418081a3017d 0x157c25284c9098e) (w 0x2ae2b38003013e 0x68c08ac28f0c99 0x23220a6c55f017e 0x70437180450302))) (q (q (w 0x27c12184a5029a 0x195a022c0ab0006 0x82c1ac84170b2e 0xc0425a84f50a36) (w 0x7dc18a82570052 0x2ac02280a90336 0x157c2528003079a 0x9e40404003813e)) (q (w 0xdac1b98151098e 0x5340d181a10602 0xefc2aa809f017e 0x159c25282430006) (w 0xcfc30540458abe 0x25e413240a98ace 0x2ae2af82ff0056 0x193404084f504f1))))))))) (q (q (q (q (q (q (q (q (w 0x12d40d1828f06d6 0x7c444480ab0976 0x133426381bd014a 0x27c2af82430ace) (w 0x129400180a9008a 0xc040d1825a814b 0x11404f855f0486 0x29419984a50152)) (q (w 0xf1443d40038006 0x1a4401a8692808b 0x11b452687c2813f 0x157417b84b4814b) (w 0x9601283888153 0xfa41f1844d0271 0x78453940ab8782 0x2bc51340bf8656))) (q (q (w 0x28fc0c28222829b 0x29cc137415189ea 0x84c0e1418184da 0x35c1cf8567007e) (w 0x114c1fb403f898e 0x61e20e89ce830b 0x205a092c55d0249 0xb4407b41a1882e)) (q (w 0x68e1e282ae81ef 0x98a03dc41100f5 0xdc05f41bd88b6 0x2fe2a4830c806f) (w 0x86a018c4f50061 0x46407c41bf872a 0x1e6c26a87d881f3 0x1f6426887d08383)))) (q (q (q (w 0x29b441089ba83c3 0x82e0dc84d9059e 0x84e39d84d50e89 0xda10cc0350dc9) (w 0x2cc3984037871a 0x72c01b421b8d3e 0x18cc37084270fda 0xde07583bd0b92)) (q (w 0x203c3f8857d07a1 0x9bc13680371076 0xef4059823b1522 0x246c0da41cb81d6) (w 0x284427580608487 0x96e2528043033a 0x86412d80350485 0x98e103821884c3))) (q (q (w 0x864221803511ce 0x1fac0e5874a84cb 0x1401a87330fc6 0x164401b86dc8397) (w 0x224442e85ed1076 0x1d2201bc0b301d6 0x7ac01b82798b2a 0x29d2140c4bf006a)) (q (w 0x246c142ca6d0516 0xa040fc81f10492 0xa1e1a384a5006a 0x1d8c0f882490509) (w 0x1fac0e585a503f2 0xd40c48199050e 0x12fc2548219068e 0xa161328261094a))))) (q (q (q (q (w 0x776118828b03b9 0x6e43f585a50ec6 0x12a41a381cb006a 0xa141328261097e) (w 0xd413c42878432 0x454881808513 0x7d42ca81930fc2 0xd407580190476)) (q (w 0x7ac14082790166 0x192c2ea8035000a 0x71c27286490bba 0xd1c25482190a32) (w 0xa1c1328261097e 0x6e40ee891a8003 0xd414282870002 0x97410d40018432))) (q (q (w 0x13dc0128aa28327 0xacc0a188ba804b 0x69453684370506 0x14e429f822d1312) (w 0x6e625c84b513fa 0x6e427c851d00e1 0xc1c21d80251486 0xfbc40783d307a2)) (q (w 0xd40c983b3077a 0x15441168ab680e3 0xfd41f880df11ba 0x246c2ca80710c66) (w 0xfbc0d784c9064e 0x41d983bd006a 0x12942b380e10006 0x4dc36b40718432)))) (q (q (q (w 0x53450686b901ce 0x196c146869f00a2 0x39e01a867b0ace 0x9dc3f68ac311b9) (w 0x172431980e701be 0x39e536803507de 0xd7425c801f00d5 0x203c1e98307125a)) (q (w 0x8b411a898901ce 0x148c296819313c2 0x66c1d983bd1236 0x864252856701c2) (w 0x1cc4000871500e2 0x246a038c0350006 0xadc36b40e7806a 0x15d409e84ca826f))) (q (q (w 0x64e2ba82b2827b 0x19040d484370d3d 0x64c0a181450dae 0x39c536813d0d72) (w 0xd427b8a430336 0x7c4124856701c2 0x8640fc807109f2 0x3d41b94071894a)) (q (w 0x165403840e7886e 0x3d60a9849880e3 0xf3c10d843b1459 0x724076414587a6) (w 0x6c42df882b0316 0x3b611d862f0bfa 0x86c0c38169145d 0xc1c188814501da)))))) (q (q (q (q (q (w 0x1f842548219077a 0xd43988ad50dae 0x128454f8640828b 0x10dc2f586b9139e) (w 0x3b410d80b5083a 0x12a410c83b3077a 0x438a8005097e 0x1d2456a86d70fc2)) (q (w 0x165401a873100e2 0x2a7c01280f481db 0x24b435c8641065e 0x2d420e84370bd6) (w 0x1b5c39883b30436 0x2a440e4826e816b 0x54e11d80eb006e 0x54c34f841d01e9))) (q (q (w 0x2d41e8843b004a 0x2b5436b814501da 0x1c543f087490e62 0xd1c1de80350b2a) (w 0x12fc25482190766 0x2d603880050002 0x3cc09682931235 0x122205bc0b7083a)) (q (w 0x38c5178a2d0852 0x2dc36b818f035a 0xd41f785eb0c82 0x241a05bc219077a) (w 0x164c33d850b046a 0x18dc2e3866901fa 0x1d843f685310ff2 0x167423b8a0f0596)))) (q (q (q (w 0x3b60758219006a 0x1434240832f007d 0xc4412a40f38766 0x70c0a0821081eb) (w 0x35c1ae803b0c82 0x894044412d88f6 0x201c0b58907133a 0xcdc18082590282)) (q (w 0x290c23d83b3025a 0x1b5c079855f01ea 0x7dc05b869f01da 0x2d410c84a50086) (w 0x438a80710e92 0x130c44d4089806a 0x1b82096c3370602 0x1ae405883d1112e))) (q (q (w 0xef401a843b0892 0xd7402481370283 0x7c41228575025a 0xf341f780890a1e) (w 0x157c07a8a430766 0x1a7c07686d701e6 0x129402181f7016e 0x1c43a480b50432)) (q (w 0x22601a80010e2a 0x1241ab8141092d 0x1272096c2190766 0xd436b814588f6) (w 0x19ec04a876082a7 0x1ae403f8051153a 0x4b40a984490282 0x11ec34f82190766))))) (q (q (q (q (w 0x22418380350dae 0x3b436b80f31486 0x1c543a480b70d3e 0x10c0388001006a) (w 0x157c07a84a503ee 0x1462ca8219016a 0x263c2f580fd0d41 0xb0c3b189070412)) (q (w 0x3bc31c85fd0b9a 0x6b423386d913ca 0xfc07987170e96 0x2044ab832f01c6) (w 0x129410c83b30a32 0xc2a01fc0510002 0x1d2c39986bb0476 0x157c01284590fd6))) (q (q (w 0xd401f831101ea 0x410c83b3077a 0xaf4346403f80a2 0x1ccc13886bb07a2) (w 0x10ec22c80718fd6 0xc4455180250312 0xc2b380e112ae 0xecc1de8035007e)) (q (w 0x14400084a50432 0xfe068830a804b 0x4f40f88989156d 0x1fac1d985a50ec6) (w 0x9425281f9006a 0x1a82044c0510432 0x8b44c780e7029a 0x13cc2e681cd13fa)))) (q (q (q (w 0xfc3b1862f00e2 0x1aec2d288b70882 0xc0cd87330112 0x1c5c2528519077a) (w 0x86401287eb0002 0x2512001c03500a2 0x1b843b1867d131e 0x17340bd817900fe)) (q (w 0x18bc2d7804303ee 0x2a2449280eb0396 0x14641a383bd0d42 0x1d2c25284bf0952) (w 0xd43f586bb0882 0x28bc2148a2c807f 0x941b683b3007e 0xfe02880030432))) (q (q (w 0x10e2248a2d0431 0x15a038c4490289 0x19f41e98645060e 0x56407e80ad0176) (w 0x18e431985cd101e 0xef423384330fda 0x1a8407584490766 0x1b6424e82190086)) (q (w 0x1a840e581f700e2 0x1d2c01f84490086 0x14401287170006 0xd1c25f84a50002) (w 0x625482190766 0x64059857d1185 0x280c24e873308ce 0x1fac10c83b30892))))))) (q (q (q (q (q (q (w 0x2ac2001c1c7006a 0x1d8c00186bb1512 0x1fac1de811910f2 0x110c3a580ef006a) (w 0x83439940038432 0x5ec2df876301b2 0x110449285af0c5e 0x1a8435d8a8901d6)) (q (w 0xecc1de820700e2 0x1b6401a87eb0432 0xe1c5874b0006 0x1f62012c03511cd) (w 0x98c2ca871509ae 0x960008035004a 0xfe00082890005 0x246c38a819d00c1))) (q (q (w 0x2b5407681ad0e62 0xef401a8595031e 0x164446140438432 0x8ec21d8a9104da) (w 0x8340f181370cfe 0xf341f7891b00e2 0x46425482190766 0x10c36b87e101d6)) (q (w 0x43ec84d70e2a 0x9401f8595006a 0xe00280010006 0xe2a012c4490939) (w 0x16543ed403f8b2a 0xe2c43c8a6480a3 0xc00080350b2a 0xd416d876080af)))) (q (q (q (w 0x135c38a887900c3 0xd402b807f8fb2 0x1fa001c0030002 0x290a02bc0350002) (w 0x8c424e81f30902 0x1a7c02186d71236 0xf4c21d83071462 0x8641d983bd07a2)) (q (w 0x1f6426b87150006 0xd402b87490002 0x86c501891a8087 0x81c01a84d70e2a) (w 0xd426b87150432 0x8ec260826e80ff 0x1a7c39880eb084e 0x1fcc48d82071406))) (q (q (w 0x10c31786250bfa 0x1c5410c83bd00fe 0x1d2400087d909ae 0xd43f5803500ae) (w 0x58c0d982cc8087 0x16bc46189b704de 0x2cc2be82bb1522 0x2844399823b0032)) (q (w 0x1d8c075823903e2 0x1d2c3ed87e312ae 0x7cc27c86a10b4a 0x8641d983bd0a5a) (w 0x10c00180010952 0x8c41204003800a 0xe2c00182190086 0xe02185950002))))) (q (q (q (q (w 0x400181c7007d 0x43ed40038086 0x299401a8878807f 0xfc26b80030e2e) (w 0xe2a001c0430b2a 0x410c8595040e 0x1b2000c0030086 0x401a81e10b2a)) (q (w 0x2a44301826c8007 0x10e075803f8476 0x15e3e884dd0e29 0x1b4a03fc8531101) (w 0x81c02b4089840e 0xd447880890b2a 0x7ea044c0010432 0x7b403882db05be))) (q (q (w 0xf8410582de80e3 0x374399820d0522 0x14240f680710d76 0x14b427987eb0102) (w 0x4ba04ac50f0462 0x2b601a87eb01ba 0x1aec0ad82ab05dd 0xe1c1c281f1015a)) (q (w 0x13cc287809509fe 0xd4118852d120e 0xc00082190766 0x401a86d3036a) (w 0xbbc4038488812b 0xe1427f836d093a 0x4fc1d983ef0a5a 0x15c001891b0462)))) (q (q (q (w 0x2542ca82190002 0x12ac2e040ad806a 0xdc11d86250b1a 0x10ec39883d11186) (w 0x10436b8137041a 0x142403886b90162 0x143c07580ad1486 0x14b4483813f0e92)) (q (w 0x1f4402b823100c2 0x2542ca891b0b3a 0xef401a83cd07de 0x410c83b3068e) (w 0x22408c8003097e 0x297c0ce8a948003 0x902001c4a50abe 0x1fac3a580ff0516))) (q (q (w 0x246a01bc03507de 0xd41f780ff0516 0x86401a803704f2 0x86c021869e806f) (w 0x1f8448d8231102a 0x12a410c80350b2a 0xf3400480030376 0x401b8269000a)) (q (w 0x3ac059803e8083 0x8c440a86a1007f 0x1410c8035036a 0xdc02087e304d2) (w 0x108c0dd84a90002 0x401a83cd0006 0x138c38a40038012 0xc2ca80058f36)))))) (q (q (q (q (q (w 0xc13380350002 0x16543b940038002 0xd40018037927a 0xd401b40038002) (w 0xb040ab40378002 0xbc40788a590476 0x8c414b874b0e66 0x138c38b829504b6)) (q (w 0x16543b1879d0d42 0xef401a83ef10f2 0x129400180010432 0x2cc3704041806e) (w 0x18e43a587330b9a 0x1c5c1fa829504b6 0x1e742718329009a 0xfbc43c85950ec6))) (q (q (w 0x3a425283bd006a 0xc00082190082 0xbf429a4041806e 0x2a44184857b0302) (w 0x3ac05980190476 0xa5412d874b0e66 0x1f8c3c384e30e2e 0x21e42ca87630f3a)) (q (w 0x8641de803507de 0x12a400184bf0002 0x660208037094a 0x1a84271814f0e2d) (w 0x21e42ca87630f3a 0x410c80350032 0xfc1da869e8033 0x8c43988ad50dae)))) (q (q (q (w 0xa543a4891b04b6 0x1f843c187eb000a 0xdc25484a50032 0x86401a83ef0006) (w 0x16540e040038002 0x400180058532 0x8c417c4001806a 0xaf440040038ef6)) (q (w 0xa94151826c8033 0xfe05e8190806f 0x10e2020c5990fad 0x111432340438892) (w 0x1f9c3e2404d8782 0x186032819680af 0x79202bc00100ad 0x1944dc4071833e))) (q (q (w 0x176400f88668113 0x15744f740958a9e 0x2c60c18202815b 0x2422038c06500e1) (w 0x5439940b58402 0x2de1d789da802b 0x24ba05dc1d10e65 0x2dc05d80870062)) (q (w 0x24cc27186f90462 0x5241a4872108ea 0x5649480150e66 0x21e02a88c51311) (w 0xa4c2ad8601150a 0x8c42ad80868177 0x2ec4cc87ae810f 0x34622381948177))))) (q (q (q (q (w 0x2340c684e30f19 0x13143d940dd8e0e 0x14ac192835d03be 0x17c02484d10842) (w 0x19cc506863b0772 0x5cc2e581890d62 0x22542fd885d02de 0x201c366856d01ca)) (q (w 0x161c3d884fd09f6 0xb04017873f105a 0x1a4c3cf80b305de 0x37411882f3052e) (w 0x14ac28687b280bf 0x4a43d840e389a2 0x115c06d83a701c6 0x374118805f088e))) (q (q (w 0x1ec426d878c80bf 0x17c22981710ad6 0x85c48c405f81ba 0x15c41128a830f6a) (w 0x20cc08584cf09f6 0x23206ec45313f6 0xe6c24f408d950a 0x115c06d83a70a52)) (q (w 0x198c41684210ae2 0x23427a8055031a 0x17c00a80bb01ba 0x16543aa87af0f72) (w 0x15fc3dd859d0b36 0x68c150801080bf 0x2ee2068236811b 0x15e3dc80570f55)))) (q (q (q (w 0x26d2043c08705e5 0x104406588d3011e 0x166c3e180330f6e 0x36e3cc87e90dca) (w 0x7a206ec4550935 0x9bc1368037040a 0x38e2288824806f 0xd6a073c33106b1)) (q (w 0x1422023c0470076 0x27f4038808900c2 0xecc017828b0462 0x1c619984ee80c3) (w 0x145c00683850a51 0xb9c20480590942 0x1c42b4827505a6 0x233c17783b30822))) (q (q (w 0x7f41fe84ee8113 0x2244c489f9093e 0x104403880610012 0x8b408640618766) (w 0x17c000890e80e3 0x15e017800180ae 0x11442b5408980c2 0x199a044c08901d3)) (q (w 0x3422283e5003a 0x173a076c317082e 0x274424f40ef865e 0x3bc00480f18766) (w 0x13bc20b831701da 0x1282076c3b3082e 0x15a077c49f0852 0x36c030808901da)))))))) (q (q (q (q (q (q (w 0x22637b8a4280c3 0x105c2e740ed805e 0x3cc18a807e81e7 0xbc24f839b072e) (w 0x15c07684170766 0x15c20b83b301de 0x164095407f81b6 0x15a420881091182)) (q (w 0x68c204801081db 0x3ce2b484110222 0x3cc01780ed04fd 0x8ca03fc06100fe) (w 0xdfc25040f38822 0x4441d9866f008e 0x11e208899b0aa6 0xb4c4c484ff04bd))) (q (q (w 0x11c07ac2cf14da 0x3d2023c3690766 0x3cc2b140f586d2 0x7cc2bb84a70aaa) (w 0xbc0e289f903de 0x3d44ac866f06da 0x92c08483b3078e 0x15a425f804706d6)) (q (w 0x42407a827d0516 0x12fc023836b0496 0x1f62023c5690766 0x19ba028c02f00a2) (w 0x23042a982ff0076 0xccc1ea807b1346 0xecc0388a6d00a2 0x4241b5403b8822)))) (q (q (q (w 0xee023803b0222 0x24a023c41701c5 0x3a402b4051846a 0x36c030807f0076) (w 0x1e6c2ca879c8077 0xee01d802f00af 0x18601d89850f1d 0x13d4038c0550a59)) (q (w 0x38e019805e80ff 0xec344859b0da5 0xb6c06d8061031a 0x3a601987ae80c3) (w 0x1ec2079c9dd0e11 0xf0406340f58066 0x3f60088470818f 0x3fe225845d0269))) (q (q (w 0x62084c3ab0269 0xd3200cc0af023a 0x362057c3c50906 0xad2085c2f5101a) (w 0x83c17c410d865a 0x33c00a411183ae 0x23640f38a54819f 0x166438a87130196)) (q (w 0x20f208ec7170b2a 0x275414f412988ae 0x44452a8571088e 0x1c0c2cc87130252) (w 0x1c1c38b811d0822 0x3cc04b87150066 0x34e12880d2812f 0x52079c55b0029))))) (q (q (q (q (w 0x94414d411d8522 0x4ae12881a48253 0x52096c251049d 0x1ffc00a412f9202) (w 0x4f64198014826f 0x244a0a0c2510bb1 0x94452b414584a2 0x53e54280148293)) (q (w 0x520a9c2511475 0x7dc00a407580ea 0x216128808482af 0x52025c2510095) (w 0x9ec00a40c98192 0x27604e801482b7 0x2aa07cc25101f1 0x94409c40ab84a2))) (q (q (w 0x25612880948273 0xc6a00ac0870029 0xe8c084408784a2 0x1ba417188f88213) (w 0x1f4c376847d08f2 0x253c452416385f6 0xd1c2cc803a82d3 0xd1c2d0803a82d7)) (q (w 0x42201dc02f0fd6 0x5ee20889a9117e 0x5a201dc16b0075 0xec076894f10f2) (w 0x5a44a7878881db 0xec0b485a50076 0x3423c849a8077 0xefc2b4807d0822)))) (q (q (q (w 0x5fc320403b8076 0x266c01d86450b2a 0xee0768411077e 0x102076c103021d) (w 0x73c23c87db0dda 0x1f6c4a788fa8083 0x198402080ec8207 0x452076c1030083)) (q (w 0x5ec04c835b0072 0x3b403d89050666 0xc3c02381a10a6e 0xefc20880410756) (w 0x1064a786e48073 0x1f02023c8fd0e91 0x13440b140ed92fe 0x4a01cc0390082))) (q (q (w 0x34c20484030136 0x14dc2a08a090096 0x10601c83bf0822 0x234089805902cd) (w 0x242c008404b8822 0x16619a84110812 0x7b42ff85890dc9 0x198409a409b828e)) (q (w 0xffc376809b0872 0x28241f182ff00b2 0x104402585370a82 0xe401d82fb077e) (w 0x11e402083648137 0x32404c84090026 0x3e01c8411001e 0x3c04d847f0935)))))) (q (q (q (q (w 0x48c45c400f8822 0x23407682ff13e2 0x25fc01c83bf0822 0x40402c40418172) (w 0x10429b83e305fe 0xefc208897f0172 0xffc06e40418072 0x104007803900b2)) (q (w 0x28ac08a40598822 0x2f420883a100b2 0x13b202cc041001e 0x23402581150766) (w 0x3c1d080bd00b2 0xec1df84110082 0xc5c17f400f8072 0xf9c29b808d07ca))) (q (q (w 0x104401c83bf001e 0xd9405084388077 0x1f401d801308f2 0x3c1f385370a72) (w 0x3e1df84110072 0x280400784530dc9 0x1144044841108fa 0x3e0078453088a)) (q (w 0x32c12986db0455 0x210c007845303a6 0x210408d4039881a 0x10611880b68077) (w 0x752025c4a306c5 0x106c1b140598186 0x1f618a834f00c6 0x3f2044c37b08c9)))) (q (q (q (w 0x12d41af837d071e 0x153c20d83150aba 0x1f41a780630782 0x26044a8813480c7) (w 0x49418a804d08a2 0x22c1a7811500b6 0x1f62ae841b00c6 0xd6c07f84290111)) (q (w 0x40419a810d0806 0x292044c05b0836 0x1f4044805f0066 0x106c045834f022a) (w 0x18c02c81250aba 0x16c180407d862a 0x14f2044c36306b2 0x44225896b0ff6))) (q (w 0xf341a384a900b6 0xe941d9812506f6 0xd3c2ae808b0112 0xc5420d806300fa) (w 0xb7 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,138553566347476),(1,125357748920497),(2,16913318088),(3,1139548161054564509),(6,119860593524869),(7,123709488275657),(8,119860593524871),(9,119860593524883),(10,1139543209829400628),(11,1966272),(12,37780887443024900887068680),(13,936845489248256133),(16,1139534415212847257),(17,8117486221324723634320),(18,1013431976647590045),(20,11073994836),(23,139103321989303),(24,626470506182461403437137985705),(25,2072663),(26,16979255381),(27,51510100117918976274520047852777078806),(28,139103322169557),(29,18135842874288826065534996),(31,9003002018649833971859),(32,8892362091551488745641),(33,75566165760667020611002522),(34,76473634987712128990503090),(35,16912924726),(37,72845824385085578725621893),(38,1031448024424554697),(39,16980402396),(40,8892267498363100971144),(42,1139543212245393585),(43,16913072200),(44,8449568167941815640217),(45,1031441426146336903),(47,1753174),(48,1139516820878655560),(49,1031441426817818777),(54,15436906622),(55,76472860093845647872565441),(56,9335137998564971118785),(57,6715326495144419672197),(58,8449563658844093358132),(59,1040457422433755271),(60,16107618358),(61,8892371098751414640836),(62,1080989818946134169),(63,1139543212245516481),(64,8892407130847169839230),(66,5132016674271986428058218142040117),(67,567041827846181647173513412661),(68,65289669010055926117449860),(69,73752444949314405024342149),(70,74357239914028594649202823),(71,123709488226505),(74,567040921078029975301299183669),(75,1376296),(78,972894630654926900),(79,1139528367697231896),(81,1004423127856300062),(83,16107765832),(84,8707894651365021622478),(85,604180935829842289423585173557),(86,1062976521022120100),(87,9224362949183750496415),(88,71334445677578613339562148),(90,130302598029444),(93,123709756727509),(95,76473819441644814976229502),(96,69218862422775455957721223),(98,1139544862318362798),(99,9002997515050206601364),(100,990910679572701236),(101,1139534415481471191),(102,8449599696438547423365),(103,117108525670452),(104,1139543212245655771),(105,5756068780064155664437),(106,9039904516195933970589),(107,130857387475110),(108,11363757329598631878681),(109,16107044936),(112,9076883578784056991945),(113,2072790),(115,7969930302377963323527),(116,139103255052384),(119,123709756735696),(120,596756620472188862028968419462),(121,16980549684),(122,139103523487844),(123,9334921798841399500947),(124,5132006769537838824857065574572040),(125,126459139850336),(126,981900731069595794),(130,124809201172684),(131,1085491219751674061),(132,1080987620258488521),(133,37781219506949420338094105),(136,1085485721589448872),(139,1135030266232430748),(142,106115288604724),(144,981897982156275784),(146,8449599694789079015577),(147,68916741666351189388239046),(148,833265997897203765),(149,774711505958502453),(150,100067571884085),(151,7969952822025031721012),(152,1071983720276877510),(153,16108011720),(154,131956026753228),(155,7969952822025367101492),(156,702645114753835061),(157,139104396026043),(158,139104999931956),(159,1085494517682479280),(160,8449559153043764707381),(162,524947029663308465354104545305),(164,8264825944947502260245),(165,8892362086054467592393),(166,10330415388002196004872),(167,1139534413736255540),(168,626471413245770012429454573768),(169,76473007717332333475430453),(170,1139536614907035805),(171,1031448572971753524),(173,8117540287063797563444),(175,1139537714687090857),(178,9335183037310023884969),(182,4645228938148338070026940875079752),(184,9335137994716412027049),(186,15436906696),(193,116561655931021),(194,1139532216055480416),(198,1139543212245459137),(211,80273342496833),(213,8892393619497860841665),(222,9335151503314123161757),(223,517521505343009488080813154461),(233,1139534415213011077),(248,12483674284),(249,1085493418036633776),(263,1085494519158989007),(265,126457260458038),(266,9076879075184429613254),(270,8449626720235536687237),(271,16107962464),(273,1139543212379906212),(275,106115221495967),(281,1013428677710029001),(286,8301976199304294498320),(287,106114684649631),(289,2064576),(291,8449581680390569533588),(297,123709823844559),(299,1040457422299799716),(309,139104597278939),(313,80273342496893),(332,15436677246),(334,16107765928),(340,139104060448925),(348,13422805033),(380,15302459560),(383,108311694327940),(384,109411205955716),(385,116008275722372),(386,124804368744580),(398,76473450452711899523522708),(402,1026937276964839556),(413,1085497266528592041),(418,1035945575865442438),(423,1031441426146336915),(435,4685864846376405737503),(437,112709740839044),(439,113809252466820),(441,120406322233476),(442,1139531116745236676),(443,15436070953),(491,12544222866020157857817),(498,990910679573102740),(505,1099004218328096973),(538,15033172033),(565,125357748912192),(567,131954818383900),(582,972891882211803271),(604,129757741613220),(644,1135037413527748780),(659,10330559516384881221654),(694,11437553313092724842521),(707,16980476124),(724,1139543211977056432),(731,1008928926910234782),(734,1878051627853185044),(741,3514649),(756,8892362091552025682056),(763,3383607),(766,3547447),(782,1966145),(794,1139534415481462938),(795,3514711),(797,1085491220020134033),(798,864771401797632064),(800,1134987379439861884),(802,80273342496894),(808,977365238222078024),(809,819735405523927094),(811,1008886589873487968),(817,139105000104165),(877,16980222149),(882,2064624),(883,15302656100),(884,1026940575633997924),(885,139104395952301),(953,15302459518),(955,125357748633630),(957,16107995336),(960,125357748830262),(962,125358554284116),(1011,16912449633),(1018,1400637077976170516),(1019,25691961310803128658108438),(1021,15033409632),(1025,8744711522236567945300),(1026,76472380410924840117895208),(1027,106115691282591),(1031,3416405),(1032,9335151512112632447172),(1040,106115355779241),(1044,16913268832),(1045,1387138925356941332),(1046,139104396026076),(1053,3416373),(1057,1139534415213011140),(1066,1013428677374435525),(1070,2287643992258964013076),(1073,1040445326731427912),(1074,7969952819276588228756),(1075,1031448573777617060),(1078,1139531116677685405),(1081,1139543212245663908),(1088,9298244511516996534476),(1089,833265998501306502),(1090,12953444519),(1096,11363577185613537116185),(1098,38386530966984125631946777),(1102,1008926177124515936),(1104,1396146124611698710),(1113,113260906135695),(1127,132504104665271),(1129,1139534415280054473),(1130,132504104665247),(1132,1085491219751690447),(1136,106115221414033),(1144,16912678936),(1145,38386530966984125564821529),(1146,71939609680760917881831558),(1147,138552693219412),(1158,139104597319899),(1164,1085498367181185200),(1173,9003096601389707141321),(1179,16107765801),(1182,138553767559292),(1189,227806659189820762165157765140),(1191,1139528917520589001),(1195,119860593524862),(1199,8892303534860459868296),(1201,8523395679932775022793),(1205,2064481),(1210,1071983720075550921),(1211,8892235975917911023752),(1222,16913006689),(1226,15301615657),(1231,1040453574143418569),(1239,124807321968794),(1240,8412697195593711812805),(1243,11437373172956055117849),(1251,12618144951404268347417),(1286,10330559516384411435016),(1315,1035947774888738918),(1341,1085491220154384591),(1349,8264843990133075779605),(1350,9076883578784056729766),(1362,74357830277398993468489897),(1364,135805055565988),(1369,1085497266327330992),(1388,1099005318040944677)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1968701 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0xd7c232806902a5 0x16c1808373060a 0x1f4044837b0766 0x4bc02c81250116) (w 0x15741a7841b00c6 0x13d40544059862a 0xa202dc465020a 0x25ac41440638b36)) (q (w 0xe9402d844b00fb 0xc541ac837b0766 0xd1403182568113 0xf341f78033022e) (w 0x16a031c48b0112 0x52c18a894f06ea 0x122c2d187e70117 0x3a2031c06300be))) (q (q (w 0x266031882908a6 0x4c0ec83990a55 0x7c0ff80d30256 0x151455484b5048e) (w 0x16418a855d0a86 0x17a4228804d0766 0x7c00983008137 0x3c4252825701c2)) (q (w 0x17a402684510136 0x91a00fc0890132 0xc54032801d012a 0x1f1400787fa803b) (w 0x18c00f800f0116 0x24ac2f48464801f 0xc74043854f00ba 0x2409c80ab048e)))) (q (q (q (w 0x16418a855d001e 0xf0c10e80d28013 0x241f183e50a9e 0x2602c83150aba) (w 0x24ac02e895f0021 0x153c1e081410606 0x15741f180cd007e 0x302007c009062a)) (q (w 0x3f40a08303074a 0x39a00fc3150786 0x263201fc011074a 0x148403581db05e6) (w 0xd6443384b5076e 0xc04182865706be 0x157400f8247017a 0xfc230845500b2))) (q (q (w 0x24007845f089a 0x74025401f862a 0x24007844d003e 0x55c1b74009862a) (w 0x31c2a780fd007e 0x15740678865048e 0x3e18a8009013a 0xd640ad83b300b5)) (q (w 0xc041b5836f0606 0x3c18a8009013a 0xfc1d6848c801f 0x55c2a78136803b) (w 0xc5400e800e803f 0x1f2004c009003e 0xc540048375009a 0x2420b807c8013))))) (q (q (q (q (w 0x26004840f01c6 0x1f2007c4f50675 0x138c04b401d89ea 0x23c4698956803f) (w 0x17a01fc4110196 0x2c039404b806a 0x1362cc80da8017 0x104404788d300dd)) (q (w 0x114c129405981c6 0x16c20680e280b7 0x18e14b809680b7 0x1a72035c02101c5) (w 0x137c34b8699041e 0x1a3c04f84db09aa 0x1ae02d805900d6 0x76c22d80b50971))) (q (q (w 0x24c24e801b0306 0xea4041822f0122 0x1be0b285828037 0x1ea440183a700e1) (w 0x4a2038c7a30af2 0x6e24088e10036 0x22140948821037d 0x127428181ef05ae)) (q (w 0x1ce1548155037a 0x16c26d84df00e1 0x155c22d807280e3 0xe3c098813280e7) (w 0x11f453d849d0726 0xc1c56c88908107 0x172407c883b0266 0x19e4029814d02f2)))) (q (q (q (w 0x1ac03880590d6e 0x1bc09440538aae 0x1be2ab88d509ea 0x20c037801b00a5) (w 0x164134807309be 0x11f4035811900b6 0x1fa00dc0710096 0x1b642cc86d5074e)) (q (w 0xe9c007401b8036 0xc2868918801f 0x6c029c1750ef6 0x6dc0aa401b80b2) (w 0x12940b784cd08de 0x4cc44a85650672 0x2014029800f0fd2 0x16427184db09be))) (q (q (w 0x1c4025806b00b6 0x220c177400f8036 0x57c11384cd100e 0x159443184a500ee) (w 0x14c0378133053a 0x5cc11e849c8037 0x1b240a2889508b6 0x12c23e879d0036)) (q (w 0x464007878b006a 0x164134805b00d6 0xee44598050801f 0x25c3cc822f03be) (w 0x283402481cd0b32 0x217433885cb0312 0x15b416581730bf6 0x1b2407280b3112a)))))) (q (q (q (q (q (w 0x6e02c800f0f3a 0x8fa028c059014d 0x16a409084470dd6 0x14446a81290462) (w 0x16400782690036 0xc2d4401b8232 0x5b409080038ef6 0x1e341df840d0196)) (q (w 0x6c34740518066 0x1e2c01a878d0042 0x6e007805900a2 0x85442a83f90939) (w 0x115c1f98501096a 0xd62b284a50aae 0x11631a812d0089 0x159402280350269))) (q (q (w 0x1dec0998557094a 0xd6007805904d2 0x16a426d890d0dd1 0x6c27180970462) (w 0x23cc3bb4045801e 0x2a9406a81430d6a 0x1dcc37580450a76 0x1ba422384790c6a)) (q (w 0x3c02c85650062 0x25c11885a909b6 0x11600d803509c6 0x1140ba80d1148d) (w 0x16401a82310b52 0x138c04b84d5001e 0x10401840458036 0x10634c86970d3a)))) (q (q (q (w 0x1e143d285a90061 0x10401a80450462 0x136c26a80590042 0x6c271809709be) (w 0x5c43db403181c6 0x26c201ac03301ea 0x103406580850006 0xc401a80211086)) (q (w 0x138c26d84df012e 0xe00d800f00b2 0x138c04b80750f09 0x3e02c80030f16) (w 0x1b6c064808d05fd 0x38c42181d3081a 0x114c09e85410a96 0x482007c003001e))) (q (q (w 0xc0a7401b89c6 0x24da00fc01f0007 0xc04b80590222 0x16422b84470036) (w 0x13200dc003012e 0x7c3ce82f909ea 0x164001801b0b0e 0xea001c00f0096)) (q (w 0x79404b400f8166 0x7e2cd86448037 0x8624284831139 0xc624385b704d5) (w 0x18f201ac3b90a55 0x155c408403b834e 0xbc00186528083 0x190400f86570076))))) (q (q (q (q (w 0xee1d98108803f 0x2ba022c24d01ed 0x11fc010404b8aea 0x13620b82328043) (w 0x25a028c55702a1 0x8c404b40598452 0x1ae145809680b7 0x25a037c11d012d)) (q (w 0x19c04b40718442 0x1a6034809680cf 0x25a02ec05d012d 0x66404b4073836e) (w 0x196032809680eb 0x7a03bc1df012d 0x1a41af401f84e6 0x19c4bb4069882a))) (q (q (w 0x102c1a9840480cf 0x1e2b880068107 0x16602c807103e1 0xebc27b805b0a59) (w 0x159402784c680e3 0x146c2c3404f8666 0xcc03e404f809e 0x22540b786b2810b)) (q (w 0x10a421986cf02ba 0x10ec2de40878042 0x2c450804b0bf2 0x524043808301be) (w 0x6c03b806f035a 0xd5c013802b0d2a 0x1e8409383250ca2 0x1d041e28307068e)))) (q (q (q (w 0x6e01080308017 0x7c4005899f0ab2 0x1f444e806109fa 0xccc09f850f0f8e) (w 0x17c00e80fb0aca 0xd1c28c8757010a 0x2e29683810a56 0x267c2ac813f0035)) (q (w 0x17c19280fb0a12 0x21401684b303fe 0x10d429683810016 0x2e21a875700b6) (w 0x13743de807f00f9 0x5200dc4350eae 0x5cc3fb801580de 0x11436782cb01ca))) (q (q (w 0x19402e87a1003e 0xd7434a8675081e 0x7c4034806706b2 0x1d0407d850f0666) (w 0x3a403084f509fa 0xd1c28c87c700fa 0x16c296852b0016 0x2e21a87570036)) (q (w 0x10200dc18d01f5 0x146c2c1401d894a 0x201c4a586ce8043 0x1e844d78a8b0582) (w 0x31421d8185085e 0x35c27e807303e2 0x1acc0bc80210a4a 0x15c402d853b000e))))))) (q (q (q (q (q (q (w 0x1fd445040078d2a 0x102c35980df02f2 0x1e840a48429089e 0x842ac80f30b0e) (w 0x13344ba81ad0a36 0xccc0348695000e 0xf143a0801b0aca 0x1f407480610ae2)) (q (w 0xd1c28c84350eae 0x19d41d283ad113a 0x1f2003c00b076e 0x13743df87bd003a) (w 0x13a003c00709ae 0x3a41e289630852 0x1f41d283ad113a 0x1c1aa807d0036))) (q (q (w 0x1e21a87570016 0x149444e85710041 0x13d42ab820f07e6 0x129403e80e900fe) (w 0x136c02d87bf0f7a 0x1c3c784e309aa 0x1e10f84350eae 0xbca005c05b05dd)) (q (w 0x14200dc05b00c6 0xbca00ec82d031a 0x2414c402180b6 0x1eb426e87d30446) (w 0x743e940278052 0xf3426b84dd0fb6 0x1d8c03e801b004e 0x9e003859b0b56)))) (q (q (q (w 0x24015c4dd0dcd 0x166c3d684e30f3a 0x4fc036402d800e 0x13ec22589570ee6) (w 0x156433185830b0a 0x1f43d6802d00b6 0x1c2cd85ab0ec6 0x1b44a780be805b)) (q (w 0xc62a488730ee6 0x255c0408339098d 0x1eb4018802c8083 0x166c03e80e30052) (w 0x1cc546402d800e 0x1dcc00e82988063 0xf3427d805b1566 0x16ac3b1807d005a))) (q (q (w 0xae2022c0070b36 0x1144ca805503e6 0x166c03e85ab0ec6 0x166c1bb4045800e) (w 0x16ac3b1802b003a 0xf3403e80070b36 0x15c4331402b805a 0x1494296839312ae)) (q (w 0x1f4036805b09ea 0x16ac3b1802b008a 0x233a025c0070b36 0x28c205404f80d6) (w 0x1561e280df01ca 0x20ac25683d7006d 0x171c41d880f0bee 0x2cc293800f0b92))))) (q (q (q (q (w 0x21b436c400f8476 0x3c0be81770d76 0xccc3a5895700aa 0x136c3ce8061027e) (w 0x159400e86e7002a 0x114015805b0096 0x9c350802d079a 0x1d8c03e87e301c6)) (q (w 0x168c2d385ab0b36 0x166c2d387e9000e 0x4c00f4007800e 0x111c006c00d0022) (w 0x4ec02c400f88ae 0x20b400783a70a5a 0x4630e84f5000e 0xfc008859d0571))) (q (q (w 0x1674019805f000e 0xfc2ce87728023 0x17c003859d0022 0xbc03c40118066) (w 0x4e00380170006 0x443a884d50eb5 0xc0178212802b 0x1d6200ac007002a)) (q (w 0x1d44009882d09b6 0x743c040178022 0x1c00b8003005e 0x11aa001c0150026) (w 0xc007805100a6 0x4c0038011002a 0x17c20884a08007 0x1c00183b30066)))) (q (q (q (w 0x23c00740118026 0x17c00380030022 0xcc02f80390066 0x3e1218003800e) (w 0xc372401185de 0x1600180048027 0x60018001000d 0x5600188f70f59)) (q (w 0x3a00bc00300ad 0x4a00ec0130016 0x23c200dc00f0036 0x41c006401f8006) (w 0xae0018046804f 0x8603780210025 0x103446c80bb004d 0x7c271801a804f))) (q (q (w 0xee4012401b802e 0x5cc0b7867b0d72 0x2c425c401f912a 0x96403807509f2) (w 0x11e4008801f0dae 0x24f4038820f001a 0xc3f5801b000e 0x16c0028001002a)) (q (w 0x1d22008c00f0026 0x4c0018011009e 0x4600b84e3001e 0x5cc28580350cf5) (w 0xd2c297811f0b26 0x3ac1b38477138e 0x19ac2fd86370b96 0x2b200ac9b70bfa)))))) (q (q (q (q (w 0x1b5c403807509f2 0x24f400e82c1002a 0x5c003802700be 0x4400187eb0036) (w 0x3c009805b000a 0x5603582f28023 0x3c02d80110e92 0x5c27180030026)) (q (w 0xaac02186ba8023 0xb0416f810b055a 0x3c003816105de 0x7200fc02b0b2a) (w 0xf1400f86d9004a 0x1294020803108f2 0x42b2877300e2 0x442ca801b000e))) (q (q (w 0x3c009805b000a 0x1dc0d688a0803b 0x642f680490bee 0x1da00cc23b01b2) (w 0x14ac47a80d7007a 0x16c002850f00e6 0x18ea00fc00f0026 0xaac0ac802307ba)) (q (w 0x1154005801f03e2 0x12ec27c80190d76 0x1c42ae84a5015a 0xa402f80eb0ee6) (w 0x1c00e83cd004e 0x1400885950036 0xac007801300b6 0x4c007805b002a)))) (q (q (w 0x3c010801709c6 0xea002c01709c6 0x105c24f849b088a 0x12841c2800c8017) (w 0x46208808f01de 0x341bf807b0355 0x23c00880ef0942 0x1b941d980010822)) (q (w 0x3c00280070006 0x341cd88808003 0x134005800901de 0x1b941d98001082e) (w 0x28003000e 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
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
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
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
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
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
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h44 h58 h59 h60 h64 h80 h81 h94 h127 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u52 := (R (R u60 (R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59) 60) u188 188)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u116 := (R u52 Z2647 52)
  have good : Claims4 f s1968701 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u85 Z1112 85),Z2217,Z3602⟩,⟨Z300,Z1392,Z2417,Z3919⟩,⟨Z547,(R u101 (R u65 Z1698 65) 101),Z2796,Z4021⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1937 101),(R Z3205 u128 128),Z4096⟩⟩,⟨⟨(R u65 Z65 65),Z1215,(R Z2273 u124 124),Z3668⟩,⟨(R u65 Z443 65),Z1447,(R (R Z2487 u80 80) u128 128),(R Z3939 u127 127)⟩,⟨(R (R Z591 u28 28) u44 44),Z1760,Z2901,Z4038⟩,⟨Z927,Z2011,(R u64 (R u60 Z3275 60) 64),Z4115⟩⟩,⟨⟨(R u65 Z127 65),(R u57 Z1251 57),Z2348,Z3763⟩,⟨Z496,Z1553,(R u52 Z2604 52),Z3965⟩,⟨Z657,Z1813,(R u121 Z2935 121),Z4056⟩,⟨Z982,(R u121 Z2096 121),Z3341,Z4136⟩⟩,⟨⟨Z181,(R Z1337 u94 94),Z2374,Z3870⟩,⟨Z515,Z1606,(R u60 (R u52 Z2665 52) 60),Z3987⟩,⟨Z724,(R Z1869 u116 116),(R u121 Z2982 121),Z4077⟩,⟨(R Z1039 u116 116),Z2161,Z3505,Z4158⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u85 Z1156 85),Z2221,Z3632⟩,⟨(R Z349 u69 69),Z1423,(R Z2434 u127 127),Z3924⟩,⟨Z554,Z1726,Z2804,Z4025⟩,⟨Z883,Z1957,(R Z3209 u94 94),(R Z4102 u127 127)⟩⟩,⟨⟨(R u65 Z69 65),Z1221,(R u101 Z2304 101),Z3710⟩,⟨(R u65 Z450 65),(R u21 Z1461 21),Z2541,Z3946⟩,⟨(R Z612 u80 80),Z1774,(R Z2909 u128 128),Z4042⟩,⟨(R Z932 u81 81),Z2046,(R u64 (R u60 Z3282 60) 64),Z4120⟩⟩,⟨⟨Z141,(R u121 Z1274 121),Z2359,Z3793⟩,⟨Z501,Z1571,(R Z2642 u116 116),Z3969⟩,⟨(R Z666 u69 69),Z1822,(R u121 Z2939 121),Z4063⟩,⟨(R u52 Z993 52),(R u121 Z2109 121),Z3433,Z4141⟩⟩,⟨⟨Z187,Z1341,Z2388,Z3885⟩,⟨Z521,(R (R Z1653 u80 80) u94 94),(R u37 (R u21 Z2720 21) 37),Z3997⟩,⟨(R Z771 u80 80),(R u101 Z1889 101),(R u121 Z3041 121),Z4081⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2167,Z3524,(R Z4164 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u85 Z1166 85),Z2254,Z3644⟩,⟨(R Z403 u80 80),Z1431,(R Z2457 u44 44),Z3929⟩,⟨Z558,Z1750,Z2842,Z4029⟩,⟨Z901,(R u101 Z1986 101),(R u64 Z3221 64),Z4106⟩⟩,⟨⟨Z88,Z1226,(R u101 Z2313 101),Z3716⟩,⟨Z472,(R u85 Z1493 85),Z2577,Z3951⟩,⟨(R Z617 u80 80),Z1798,(R u57 Z2925 57),Z4048⟩,⟨Z944,Z2052,Z3319,Z4125⟩⟩,⟨⟨Z158,Z1288,Z2366,Z3833⟩,⟨Z505,Z1582,(R u60 (R u52 Z2649 52) 60),Z3973⟩,⟨Z671,Z1845,(R u121 Z2943 121),Z4067⟩,⟨Z1018,(R (R Z2140 u44 44) u58 58),Z3458,Z4146⟩⟩,⟨⟨Z192,(R (R Z1366 u28 28) u59 59),Z2395,Z3906⟩,⟨Z532,(R (R Z1657 u80 80) u128 128),(R u101 (R u85 Z2746 85) 101),Z4006⟩,⟨Z781,(R u101 Z1895 101),(R u121 Z3137 121),Z4085⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),(R (R Z2191 u44 44) u59 59),Z3566,(R u85 (R (R Z1075 u69 69) u81 81) 85)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u85 Z1171 85),Z2262,Z3653⟩,⟨(R u65 Z434 65),(R Z1442 u124 124),(R Z2483 u80 80),Z3933⟩,⟨Z565,Z1754,Z2859,Z4034⟩,⟨Z922,(R u101 Z1996 101),(R u64 (R u60 Z3269 60) 64),Z4110⟩⟩,⟨⟨(R u65 Z116 65),Z1235,Z2325,Z3724⟩,⟨Z489,Z1517,(R Z2590 u116 116),Z3959⟩,⟨Z648,Z1808,(R u121 Z2931 121),Z4052⟩,⟨Z971,Z2057,Z3327,Z4131⟩⟩,⟨⟨Z175,(R (R Z1314 u28 28) u58 58),Z2370,Z3861⟩,⟨Z509,Z1591,(R u60 (R u52 Z2658 52) 60),(R Z3980 u127 127)⟩,⟨(R (R Z720 u80 80) u94 94),(R Z1865 u116 116),(R u121 Z2978 121),Z4071⟩,⟨Z1027,Z2154,Z3493,Z4152⟩⟩,⟨⟨Z287,Z1388,Z2409,Z3914⟩,⟨Z543,(R u37 (R u1 Z1672 1) 37),Z2792,Z4017⟩,⟨Z788,(R u101 Z1932 101),Z3158,Z4089⟩,⟨(R u85 Z1103 85),Z2201,Z3574,(R u85 Z1103 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R Z1128 u94 94),Z2218,Z3610⟩,⟨Z335,Z1393,Z2421,Z3920⟩,⟨Z548,(R u101 (R u65 Z1703 65) 101),Z2797,Z4022⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1938 101),(R (R Z3206 u94 94) u128 128),Z4099⟩⟩,⟨⟨(R u65 Z66 65),Z1216,(R u37 Z2278 37),Z3670⟩,⟨(R u65 Z446 65),(R u21 Z1449 21),Z2511,Z3941⟩,⟨Z593,Z1761,(R (R Z2906 u116 116) u128 128),Z4039⟩,⟨Z929,Z2042,(R u64 (R u60 Z3276 60) 64),Z4116⟩⟩,⟨⟨(R u65 Z128 65),(R u121 Z1265 121),Z2353,Z3764⟩,⟨Z498,Z1559,Z2637,Z3966⟩,⟨Z660,Z1814,(R u121 Z2936 121),Z4057⟩,⟨(R Z983 u81 81),(R u121 Z2100 121),Z3359,Z4137⟩⟩,⟨⟨Z182,Z1338,Z2375,Z3875⟩,⟨Z516,(R u64 Z1610 64),(R u60 (R u52 Z2667 52) 60),Z3990⟩,⟨Z734,(R Z1870 u116 116),(R Z2998 u124 124),(R Z4078 u127 127)⟩,⟨(R Z1040 u116 116),Z2164,Z3506,(R Z4160 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u85 Z1157 85),Z2222,Z3635⟩,⟨(R Z352 u69 69),Z1425,Z2435,Z3925⟩,⟨Z555,Z1732,Z2806,Z4026⟩,⟨Z894,Z1958,(R (R Z3210 u94 94) u128 128),Z4103⟩⟩,⟨⟨(R u65 Z70 65),Z1222,(R u101 Z2307 101),Z3712⟩,⟨Z455,(R u85 Z1487 85),(R u52 Z2545 52),Z3947⟩,⟨(R Z613 u80 80),Z1788,(R (R Z2910 u116 116) u128 128),Z4043⟩,⟨(R Z934 u81 81),Z2048,(R u64 (R u60 Z3283 60) 64),Z4122⟩⟩,⟨⟨Z149,(R u121 Z1277 121),Z2361,Z3794⟩,⟨Z502,Z1572,(R Z2643 u116 116),Z3970⟩,⟨(R Z668 u69 69),(R u52 Z1828 52),(R u121 Z2940 121),(R Z4064 u127 127)⟩,⟨(R u52 Z999 52),Z2112,Z3437,Z4142⟩⟩,⟨⟨Z188,(R (R Z1363 u28 28) u59 59),Z2389,Z3886⟩,⟨Z522,(R (R Z1654 u94 94) u128 128),(R u101 (R u85 Z2736 85) 101),Z3999⟩,⟨(R Z774 u80 80),(R u101 Z1890 101),Z3105,Z4082⟩,⟨(R u85 Z1060 85),Z2168,Z3540,(R Z4167 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u85 Z1167 85),Z2256,Z3649⟩,⟨(R Z404 u80 80),Z1432,Z2463,Z3930⟩,⟨Z559,Z1751,Z2851,Z4030⟩,⟨Z906,(R u101 Z1987 101),(R Z3237 u59 59),Z4107⟩⟩,⟨⟨(R u1 Z91 1),Z1227,(R u101 Z2317 101),Z3718⟩,⟨Z475,(R Z1496 u94 94),Z2586,Z3952⟩,⟨Z618,Z1799,(R u57 Z2928 57),(R Z4049 u127 127)⟩,⟨Z954,Z2054,Z3321,Z4126⟩⟩,⟨⟨Z159,(R (R Z1310 u28 28) u58 58),Z2367,Z3835⟩,⟨Z506,Z1584,(R u60 (R u52 Z2652 52) 60),Z3974⟩,⟨Z693,Z1846,(R u121 Z2944 121),Z4068⟩,⟨Z1020,(R (R Z2141 u44 44) u58 58),Z3488,(R Z4147 u127 127)⟩⟩,⟨⟨Z193,Z1372,Z2399,Z3908⟩,⟨Z539,(R (R (R Z1658 u80 80) u94 94) u128 128),Z2753,Z4009⟩,⟨Z782,(R u101 Z1898 101),(R u121 Z3138 121),Z4086⟩,⟨Z1076,(R (R Z2193 u44 44) u59 59),Z3569,Z1076⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1180,Z2264,Z3656⟩,⟨(R u65 Z437 65),(R Z1444 u124 124),(R (R Z2484 u80 80) u128 128),Z3934⟩,⟨(R (R Z588 u28 28) u44 44),Z1755,Z2888,Z4035⟩,⟨Z923,(R u101 Z1998 101),(R u64 (R u60 Z3270 60) 64),Z4112⟩⟩,⟨⟨(R u65 Z117 65),(R u57 Z1239 57),Z2329,Z3746⟩,⟨Z491,Z1518,(R Z2591 u116 116),(R Z3960 u127 127)⟩,⟨Z651,Z1809,(R u121 Z2932 121),Z4053⟩,⟨Z972,Z2060,Z3328,(R Z4132 u127 127)⟩⟩,⟨⟨Z176,Z1328,Z2371,Z3865⟩,⟨Z510,Z1596,(R u60 (R u52 Z2661 52) 60),Z3981⟩,⟨(R (R Z721 u80 80) u94 94),Z1866,(R u121 Z2979 121),Z4072⟩,⟨Z1029,Z2156,Z3496,(R Z4153 u127 127)⟩⟩,⟨⟨(R Z296 u69 69),Z1389,Z2412,Z3916⟩,⟨Z544,(R u37 (R u1 Z1677 1) 37),Z2793,Z4018⟩,⟨Z789,(R u101 Z1933 101),(R u64 Z3162 64),Z4090⟩,⟨(R u85 Z1106 85),Z2205,Z3578,(R u85 Z1106 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u21 Z1140 21),Z2219,Z3613⟩,⟨Z344,Z1421,Z2426,Z3922⟩,⟨Z550,(R u101 (R u65 Z1704 65) 101),Z2802,Z4023⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1939 101),(R (R Z3207 u94 94) u128 128),Z4100⟩⟩,⟨⟨(R u65 Z67 65),Z1217,(R u37 Z2284 37),Z3707⟩,⟨(R u65 Z447 65),(R u21 Z1452 21),(R u121 Z2516 121),Z3943⟩,⟨Z594,Z1763,(R (R Z2907 u116 116) u128 128),Z4040⟩,⟨(R Z930 u81 81),Z2043,(R u64 (R u60 Z3277 60) 64),Z4117⟩⟩,⟨⟨(R u65 Z129 65),(R u121 Z1268 121),Z2356,Z3774⟩,⟨Z499,Z1565,Z2639,Z3967⟩,⟨Z663,Z1817,(R u121 Z2937 121),Z4058⟩,⟨(R Z985 u81 81),(R u121 Z2102 121),Z3408,Z4139⟩⟩,⟨⟨Z183,(R Z1339 u94 94),Z2379,Z3876⟩,⟨Z518,(R u64 Z1622 64),(R u52 Z2670 52),Z3993⟩,⟨Z763,(R u37 Z1882 37),(R u121 Z3039 121),Z4079⟩,⟨(R Z1041 u116 116),Z2165,Z3521,(R Z4161 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u85 Z1158 85),Z2250,Z3637⟩,⟨(R Z400 u80 80),Z1426,(R u64 Z2438 64),Z3926⟩,⟨Z556,Z1735,Z2838,Z4027⟩,⟨Z897,(R u37 Z1969 37),(R u64 Z3214 64),Z4104⟩⟩,⟨⟨(R u65 Z71 65),Z1223,(R u101 Z2310 101),Z3713⟩,⟨Z459,(R u85 Z1488 85),(R u52 Z2557 52),Z3949⟩,⟨(R Z614 u80 80),Z1796,(R (R Z2911 u116 116) u128 128),Z4044⟩,⟨Z936,Z2049,Z3317,(R Z4123 u127 127)⟩⟩,⟨⟨Z150,(R u121 Z1280 121),Z2362,Z3823⟩,⟨Z503,Z1577,(R Z2644 u116 116),Z3971⟩,⟨(R Z669 u69 69),(R u52 Z1834 52),(R u121 Z2941 121),Z4065⟩,⟨(R u52 Z1005 52),Z2117,Z3439,Z4143⟩⟩,⟨⟨Z189,(R (R Z1364 u28 28) u59 59),Z2392,Z3900⟩,⟨Z528,(R (R (R Z1655 u80 80) u94 94) u128 128),(R u101 (R u85 Z2742 85) 101),Z4001⟩,⟨(R Z775 u80 80),(R u101 Z1891 101),(R u57 Z3106 57),Z4083⟩,⟨(R u85 Z1062 85),Z2169,Z3563,(R u85 Z1062 85)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R u85 Z1168 85),Z2258,Z3651⟩,⟨(R Z405 u80 80),Z1434,Z2466,Z3931⟩,⟨Z560,Z1752,(R Z2856 u127 127),Z4032⟩,⟨Z920,(R u101 Z1988 101),(R u64 (R u60 Z3265 60) 64),Z4108⟩⟩,⟨⟨(R u1 Z92 1),Z1228,(R u101 Z2320 101),Z3721⟩,⟨Z478,Z1506,(R Z2588 u116 116),Z3953⟩,⟨(R Z642 u5 5),Z1800,(R (R (R u57 Z2929 57) u58 58) u59 59),Z4050⟩,⟨Z959,Z2055,Z3322,Z4128⟩⟩,⟨⟨Z164,(R (R Z1311 u28 28) u58 58),Z2368,Z3840⟩,⟨Z507,Z1585,(R u60 (R u52 Z2655 52) 60),Z3977⟩,⟨Z694,Z1855,(R u121 Z2945 121),Z4069⟩,⟨Z1023,(R Z2142 u58 58),Z3489,Z4148⟩⟩,⟨⟨Z262,Z1373,Z2400,Z3909⟩,⟨Z541,Z1659,Z2790,Z4013⟩,⟨Z783,(R u101 (R Z1904 u69 69) 101),(R u121 Z3150 121),Z4087⟩,⟨(R u21 Z1081 21),(R (R Z2194 u44 44) u59 59),Z3570,(R u21 Z1081 21)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1182,Z2267,Z3665⟩,⟨(R u65 Z440 65),(R Z1445 u124 124),(R (R Z2485 u80 80) u128 128),Z3936⟩,⟨(R (R Z589 u28 28) u44 44),Z1758,Z2889,Z4036⟩,⟨Z924,(R u101 Z2000 101),(R u64 (R u60 Z3271 60) 64),(R Z4113 u127 127)⟩⟩,⟨⟨(R u65 Z118 65),(R u57 Z1245 57),Z2341,Z3756⟩,⟨Z492,Z1519,(R Z2593 u116 116),Z3961⟩,⟨Z654,Z1810,(R u121 Z2933 121),Z4054⟩,⟨Z980,(R u57 Z2067 57),Z3331,Z4133⟩⟩,⟨⟨Z177,(R Z1335 u94 94),Z2372,Z3866⟩,⟨Z511,(R Z1603 u127 127),(R u60 (R u52 Z2662 52) 60),Z3983⟩,⟨(R Z722 u94 94),(R Z1867 u116 116),(R u121 Z2980 121),Z4074⟩,⟨(R Z1037 u116 116),Z2158,Z3498,Z4154⟩⟩,⟨⟨(R Z297 u69 69),Z1390,Z2413,(R Z3917 u127 127)⟩,⟨Z545,(R u37 (R u1 Z1678 1) 37),Z2794,Z4019⟩,⟨Z790,(R u101 Z1934 101),(R u64 Z3174 64),Z4092⟩,⟨(R u85 Z1108 85),Z2214,Z3579,(R u85 Z1108 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1154,Z2220,Z3620⟩,⟨Z346,Z1422,(R Z2432 u127 127),Z3923⟩,⟨Z551,Z1712,Z2803,Z4024⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1941 101),(R (R Z3208 u94 94) u128 128),(R Z4101 u127 127)⟩⟩,⟨⟨(R u65 Z68 65),Z1219,(R u37 Z2287 37),Z3708⟩,⟨(R u65 Z449 65),(R u21 Z1456 21),(R Z2537 u81 81),Z3944⟩,⟨Z607,Z1765,(R Z2908 u116 116),Z4041⟩,⟨(R Z931 u81 81),Z2045,(R u64 (R u60 Z3281 60) 64),Z4119⟩⟩,⟨⟨(R u65 Z130 65),(R u121 Z1271 121),Z2358,Z3780⟩,⟨Z500,Z1570,(R Z2641 u116 116),Z3968⟩,⟨(R Z665 u69 69),Z1818,(R u121 Z2938 121),Z4061⟩,⟨Z989,(R u121 Z2106 121),Z3432,(R Z4140 u127 127)⟩⟩,⟨⟨Z186,(R Z1340 u94 94),Z2382,Z3881⟩,⟨Z519,Z1637,(R u37 (R u21 Z2719 21) 37),Z3995⟩,⟨Z766,(R u37 (R Z1888 u5 5) 37),(R u121 Z3040 121),Z4080⟩,⟨(R u21 Z1053 21),Z2166,Z3522,Z4163⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1159 85),Z2251,Z3641⟩,⟨(R Z401 u80 80),Z1428,(R u64 Z2445 64),Z3928⟩,⟨Z557,Z1749,Z2839,Z4028⟩,⟨Z898,(R u101 Z1985 101),(R u64 Z3219 64),Z4105⟩⟩,⟨⟨Z87,Z1225,(R u101 Z2311 101),Z3715⟩,⟨Z471,(R u85 Z1490 85),(R Z2566 u58 58),Z3950⟩,⟨(R Z616 u80 80),Z1797,(R u57 Z2924 57),Z4046⟩,⟨Z941,Z2051,Z3318,Z4124⟩⟩,⟨⟨Z155,(R Z1282 u81 81),Z2365,Z3830⟩,⟨Z504,Z1580,(R Z2645 u116 116),Z3972⟩,⟨(R Z670 u69 69),(R Z1840 u44 44),(R u121 Z2942 121),Z4066⟩,⟨Z1016,(R (R Z2138 u44 44) u58 58),Z3449,Z4144⟩⟩,⟨⟨Z190,(R (R Z1365 u28 28) u59 59),Z2394,Z3904⟩,⟨Z531,(R (R (R Z1656 u80 80) u94 94) u128 128),(R u101 (R u85 Z2745 85) 101),Z4003⟩,⟨Z778,(R u101 Z1894 101),Z3129,Z4084⟩,⟨(R u85 Z1066 85),Z2170,Z3564,(R u85 Z1066 85)⟩⟩⟩,⟨⟨⟨Z35,(R u85 Z1170 85),Z2260,Z3652⟩,⟨Z429,Z1437,(R Z2482 u128 128),Z3932⟩,⟨Z564,Z1753,(R Z2858 u127 127),(R Z4033 u127 127)⟩,⟨Z921,(R u101 Z1995 101),(R u64 Z3267 64),Z4109⟩⟩,⟨⟨(R u1 Z104 1),Z1231,(R u101 Z2322 101),Z3722⟩,⟨Z488,Z1512,(R Z2589 u116 116),Z3957⟩,⟨Z647,Z1801,(R u121 Z2930 121),Z4051⟩,⟨Z969,Z2056,Z3325,Z4129⟩⟩,⟨⟨Z174,(R (R Z1312 u28 28) u58 58),Z2369,Z3854⟩,⟨Z508,Z1587,(R u60 (R u52 Z2656 52) 60),Z3979⟩,⟨Z704,Z1859,(R u121 Z2977 121),Z4070⟩,⟨Z1026,(R (R Z2143 u44 44) u58 58),Z3491,Z4150⟩⟩,⟨⟨Z284,Z1375,Z2401,Z3910⟩,⟨Z542,(R u37 (R u1 Z1666 1) 37),Z2791,(R Z4015 u127 127)⟩,⟨Z784,(R u37 Z1910 37),(R Z3155 u127 127),Z4088⟩,⟨(R u21 Z1084 21),(R (R Z2195 u44 44) u59 59),Z3572,(R u21 Z1084 21)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1213,(R Z2272 u124 124),Z3666⟩,⟨(R u65 Z441 65),(R Z1446 u124 124),(R (R Z2486 u80 80) u128 128),Z3938⟩,⟨(R (R Z590 u28 28) u44 44),Z1759,Z2895,Z4037⟩,⟨Z925,Z2009,(R u64 Z3274 64),Z4114⟩⟩,⟨⟨(R u65 Z126 65),(R u57 Z1248 57),Z2342,Z3758⟩,⟨Z495,Z1524,Z2594,Z3963⟩,⟨Z656,Z1811,(R u121 Z2934 121),Z4055⟩,⟨Z981,(R u121 Z2093 121),Z3339,Z4134⟩⟩,⟨⟨Z179,(R Z1336 u94 94),Z2373,Z3868⟩,⟨Z512,(R Z1605 u127 127),(R u60 (R u52 Z2664 52) 60),Z3985⟩,⟨(R (R Z723 u80 80) u94 94),(R Z1868 u116 116),(R u121 Z2981 121),Z4075⟩,⟨(R Z1038 u116 116),Z2160,Z3501,Z4155⟩⟩,⟨⟨(R Z298 u69 69),Z1391,Z2415,Z3918⟩,⟨Z546,(R u101 (R u65 Z1692 65) 101),Z2795,Z4020⟩,⟨Z794,(R u101 Z1936 101),(R Z3183 u58 58),Z4095⟩,⟨(R u85 Z1109 85),Z2215,Z3598,(R u85 Z1109 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
