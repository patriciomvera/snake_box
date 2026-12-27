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
private def s1970206 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16980598971) (lf 57349) (lf 57349)) (node (lf 18144022470681) (lf 126455917625396) (lf 18144022470681) (lf 18144022470681)) (lf 16845856923) (lf 9076798002144061571270)) (node (node (lf 92919001325703) (lf 3309861) (lf 92919001325703) (lf 92919001325703)) (node (lf 127004935774343) (lf 123159530176596) (lf 127004935774343) (lf 127004935774343)) (lf 1728707) (lf 52232641437727)) (node (node (lf 1220629) (lf 3244397) (lf 1220629) (lf 1220629)) (lf 15906250925) (lf 119311039013061) (lf 62129454243913)) (node (node (lf 118207768879239) (lf 123155772080156) (lf 118207768879239) (lf 118207768879239)) (lf 33538661834773) (lf 14966972559) (lf 110620845065368920025317422))) (node (node (node (lf 2483200005) (lf 8523849841) (lf 2483200005) (lf 2483200005)) (node (lf 87046201075363972919820312) (lf 15772074038) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (lf 95509714830349899919622172) (lf 1008925627905638600)) (node (node (lf 9887797121270329483268) (lf 3260721) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 101716168335525) (lf 125359358771296) (lf 101716168335525) (lf 101716168335525)) (lf 125907840344261) (lf 53332622835744)) (node (node (lf 46732801122309) (lf 85771570872336) (lf 46732801122309) (lf 46732801122309)) (lf 11879702695) (lf 876623) (lf 128108608659657)) (node (node (lf 18143619751945) (lf 117658348077086) (lf 18143619751945) (lf 18143619751945)) (lf 1499191) (lf 132506252353743) (lf 132507057660081))) (node (node (node (lf 2617319431) (lf 3252619) (lf 2617319431) (lf 2617319431)) (node (lf 88255274414894044026257412) (lf 12885934144) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 96114251527134608856825886) (lf 16846119067)) (node (node (lf 113811198713999) (lf 3227973) (lf 113811198713999) (lf 113811198713999)) (node (lf 8560118005452542083208) (lf 15436071014) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 56630687948871) (lf 468429893160960036)) (node (node (lf 117110136283269) (lf 138548129792016) (lf 117110136283269) (lf 117110136283269)) (lf 62126769446953) (lf 7315529805) (lf 1941739)) (node (node (lf 10404369013426501148690) (lf 14362001443) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 7010591510958326464662) (lf 5704933395) (lf 2007267))) (node (node (node (lf 22541129293831) (lf 3227925) (lf 22541129293831) (lf 22541129293831)) (node (lf 30239724216359) (lf 16107724912) (lf 30239724216359) (lf 30239724216359)) (lf 4362477601) (lf 16980222109)) (node (node (lf 1204243) (lf 3244369) (lf 1204243) (lf 1204243)) (lf 1925307) (lf 8486430125394151096454) (lf 495453140528414790)) (node (node (lf 30238650327059) (lf 126454038577176) (lf 30238650327059) (lf 30238650327059)) (lf 132504104607889) (lf 6376005711) (lf 132507057823917)) (node (node (lf 1302559) (lf 123156577386536) (lf 1302559) (lf 1302559)) (lf 864792845495992488) (lf 14564368581) (lf 16980549813)))) (node (node (node (node (lf 1106053) (lf 8389615677) (lf 1106053) (lf 1106053)) (node (lf 35736342749209) (lf 138550545711156) (lf 35736342749209) (lf 35736342749209)) (lf 33539064504349) (lf 9076798002144061472918)) (node (node (lf 110510650499205) (lf 3227943) (lf 110510650499205) (lf 110510650499205)) (node (lf 819750800968704134) (lf 15772319828) (lf 819750800968704134) (lf 819750800968704134)) (lf 55530505183301) (lf 123710025195735)) (node (node (lf 29139004465171) (lf 3211631) (lf 29139004465171) (lf 29139004465171)) (lf 1062946280693858444) (lf 8560262142083443769540) (lf 57731273269289)) (node (node (lf 118209782145171) (lf 15771861020) (lf 118209782145171) (lf 118209782145171)) (lf 32988906012692) (lf 53331750412361) (lf 132507192058031))) (node (node (node (lf 10000343173) (lf 1040449) (lf 10000343173) (lf 10000343173)) (node (lf 319523) (lf 12885450816) (lf 319523) (lf 319523)) (lf 35738356211759) (lf 1008925627771322520)) (node (node (lf 918820095555379332) (lf 3178813) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 128104984289447) (lf 131956428636256) (lf 128104984289447) (lf 128104984289447)) (lf 125907571875973) (lf 123709958062288)) (node (node (lf 117108257235091) (lf 98965710602256) (lf 117108257235091) (lf 117108257235091)) (lf 12819226791) (lf 1695949) (lf 128108608430249)) (node (node (lf 17593863929864) (lf 10604077086) (lf 17593863929864) (lf 17593863929864)) (lf 34638307581975) (lf 132505178579145) (lf 1085498367919390896))) (node (node (node (lf 4765048839) (lf 3326211) (lf 4765048839) (lf 4765048839)) (node (lf 99517145063557) (lf 14362001475) (lf 99517145063557) (lf 99517145063557)) (lf 106115691372719) (lf 16980336853)) (node (node (lf 927837190414786694) (lf 3211591) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 483373) (lf 16913358972) (lf 483373) (lf 483373)) (lf 98531217821735768159698950) (lf 130307766132901)) (node (node (lf 7822230220957683957892) (lf 10200834072) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 132503030849705) (lf 7315496973) (lf 1941613)) (node (node (lf 102815008776339) (lf 1925155) (lf 102815008776339) (lf 102815008776339)) (lf 9076653869361651826838) (lf 14698586323) (lf 2023651))) (node (node (node (lf 22541666164741) (lf 3211543) (lf 22541666164741) (lf 22541666164741)) (node (lf 56628540153895) (lf 1597566) (lf 56628540153895) (lf 56628540153895)) (lf 106115624272048) (lf 1135026967093543068)) (node (node (lf 5570207763) (lf 3277151) (lf 5570207763) (lf 5570207763)) (lf 4094042157) (lf 44535120453701) (lf 131407143297191)) (node (node (lf 47832447049751) (lf 138548666662936) (lf 47832447049751) (lf 47832447049751)) (lf 3959857203) (lf 7449731143) (lf 139104127590605)) (node (node (lf 52228882882575) (lf 15771959336) (lf 52228882882575) (lf 52228882882575)) (lf 1531963) (lf 14295802005) (lf 1135041811574325428)))) (node (node (node (node (lf 1597575) (lf 8523735135) (lf 1597575) (lf 1597575)) (node (lf 18143888220177) (lf 13087719478) (lf 18143888220177) (lf 18143888220177)) (lf 35738221977629) (lf 119311441764505)) (node (node (lf 110511187435657) (lf 3195179) (lf 110511187435657) (lf 110511187435657)) (node (lf 22542605918217) (lf 123159664394326) (lf 22542605918217) (lf 22542605918217)) (lf 55531042086981) (lf 123710025097375)) (node (node (lf 29139004497941) (lf 3252619) (lf 29139004497941) (lf 29139004497941)) (lf 3288719375) (lf 8560262142083443769480) (lf 7047258153)) (node (node (lf 118209782145159) (lf 10603487262) (lf 118209782145159) (lf 118209782145159)) (lf 101716973625493) (lf 53331750395921) (lf 1080995317913600174))) (node (node (node (lf 11074117765) (lf 925793) (lf 11074117765) (lf 11074117765)) (node (lf 29140078370853) (lf 117660629778496) (lf 29140078370853) (lf 29140078370853)) (lf 69823350956079) (lf 8255135771)) (node (node (lf 25840603766799) (lf 3162431) (lf 25840603766799) (lf 25840603766799)) (node (lf 128104984289445) (lf 15301697636) (lf 128104984289445) (lf 128104984289445)) (lf 7822338331541218279556) (lf 15504023779)) (node (node (lf 86321931657349) (lf 109960827043856) (lf 86321931657349) (lf 86321931657349)) (lf 1450033) (lf 1695939) (lf 132506789159081)) (node (node (lf 972861642219094152) (lf 10604232734) (lf 972861642219094152) (lf 972861642219094152)) (lf 34088551759894) (lf 132506252353737) (lf 1007699))) (node (node (node (lf 13355786375) (lf 3227913) (lf 13355786375) (lf 13355786375)) (node (lf 125906229502117) (lf 15301640259) (lf 125906229502117) (lf 125906229502117)) (lf 105015642808479) (lf 16980386005)) (node (node (lf 2951695233922430500872) (lf 3342663) (lf 2951695233922430500872) (lf 2951695233922430500872)) (node (lf 876591) (lf 16107159664) (lf 876591) (lf 876591)) (lf 127008023060679) (lf 9003074085041039229092)) (node (node (lf 30238247673875) (lf 105563317338136) (lf 30238247673875) (lf 30238247673875)) (lf 97318390276241) (lf 1679557) (lf 68726792429645)) (node (node (lf 1286173) (lf 98967321215016) (lf 1286173) (lf 1286173)) (lf 101717107974297) (lf 14698569875) (lf 2056403))) (node (node (node (lf 40134926016521) (lf 3178785) (lf 40134926016521) (lf 40134926016521)) (node (lf 88858040197222780681601030) (lf 125357748158536) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 12953518256) (lf 53332690001999)) (node (node (lf 10403094675) (lf 3195235) (lf 10403094675) (lf 10403094675)) (lf 3020201997) (lf 468418346611163144) (lf 9076843046387410583718)) (node (node (lf 84023517546408279781031942) (lf 92369446043676) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 92484965266054652776169490) (lf 14027448519) (lf 9298240007368015970476)) (node (node (lf 3468267126628559273998) (lf 100067638165556) (lf 3468267126628559273998) (lf 3468267126628559273998)) (lf 4228341787) (lf 51682885648454) (lf 2056315)))) (node (node (node (node (lf 1409359877) (lf 69827243532351) (lf 1409359877) (lf 1409359877)) (node (lf 53328528777233) (lf 123157516910646) (lf 53328528777233) (lf 53328528777233)) (lf 68723570810909) (lf 123709622493385)) (node (node (lf 7379454313395251101828) (lf 3326251) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 468396903785332744) (lf 15772336214) (lf 468396903785332744) (lf 468396903785332744)) (lf 97926090784102505085681668) (lf 1004422578034032798)) (node (node (lf 46732801155093) (lf 3309947) (lf 46732801155093) (lf 46732801155093)) (lf 7449468967) (lf 745549) (lf 62129453998121)) (node (node (lf 1253401) (lf 105563719991326) (lf 1253401) (lf 1253401)) (lf 1098979476296319124) (lf 101553901283135817486237712) (lf 4169459615997977296944))) (node (node (node (lf 13221798021) (lf 3162371) (lf 13221798021) (lf 13221798021)) (node (lf 55528088969221) (lf 12885778496) (lf 55528088969221) (lf 55528088969221)) (lf 69823216672815) (lf 2056411)) (node (node (lf 96216999387271) (lf 3326271) (lf 96216999387271) (lf 96216999387271)) (node (lf 128105521160329) (lf 15301853284) (lf 128105521160329) (lf 128105521160329)) (lf 47834058006599) (lf 55531981545509)) (node (node (lf 117108257235077) (lf 125353990062096) (lf 117108257235077) (lf 117108257235077)) (lf 35737416605737) (lf 1925339) (lf 893035)) (node (node (lf 972878684850651272) (lf 12885426211) (lf 972878684850651272) (lf 972878684850651272)) (lf 105015777091735) (lf 8265082710607389065360) (lf 679987))) (node (node (node (lf 13355901063) (lf 3244303) (lf 13355901063) (lf 13355901063)) (node (lf 1026915284316102788) (lf 1925187) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 4362592317) (lf 16980385949)) (node (node (lf 7674638247921714299016) (lf 3293515) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1532077) (lf 118211393151111) (lf 9003074085041038983332)) (node (node (lf 47830836387863) (lf 116558433779736) (lf 47830836387863) (lf 47830836387863)) (lf 132503030833297) (lf 1679501) (lf 110016824881924623630434348)) (node (node (lf 144131132739452940) (lf 13087604776) (lf 144131132739452940) (lf 144131132739452940)) (lf 106115288703145) (lf 5704925252) (lf 1728691))) (node (node (node (lf 79791760605869319544422404) (lf 3178789) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 96218610196615) (lf 131954818023496) (lf 96218610196615) (lf 96218610196615)) (lf 680003) (lf 69825498701855)) (node (node (lf 12013723795) (lf 3178857) (lf 12013723795) (lf 12013723795)) (lf 7315234829) (lf 110514274869385) (lf 7047274597)) (node (node (lf 87421443301511) (lf 13087506460) (lf 87421443301511) (lf 87421443301511)) (lf 12550856883) (lf 14966972615) (lf 62129856897103)) (node (node (lf 999903581552459926) (lf 116560312827956) (lf 999903581552459926) (lf 999903581552459926)) (lf 4501284810151336230938) (lf 119311441748119) (lf 8523833403))))) (node (node (node (node (node (lf 155653) (lf 16846119099) (lf 155653) (lf 155653)) (node (lf 35736342749213) (lf 12080472116) (lf 35736342749213) (lf 35736342749213)) (lf 1126004372998078618) (lf 8191327264458147414166)) (node (node (lf 110511187370119) (lf 3326245) (lf 110511187370119) (lf 110511187370119)) (node (lf 127005875364007) (lf 125358553464916) (lf 127005875364007) (lf 127005875364007)) (lf 1859779) (lf 69825364418591)) (node (node (lf 15944596496403) (lf 3309933) (lf 15944596496403) (lf 15944596496403)) (lf 11611185293) (lf 119310502109321) (lf 62129454243881)) (node (node (lf 118209782161559) (lf 125354795368476) (lf 118209782161559) (lf 118209782161559)) (lf 29140480991253) (lf 16040714383) (lf 110621361578709332567638062))) (node (node (node (lf 4630683653) (lf 8523849825) (lf 4630683653) (lf 4630683653)) (node (lf 87046201075363972919820304) (lf 131953610063926) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 1564735) (lf 1008925627905638552)) (node (node (lf 9887797121271134789636) (lf 3326257) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 92919941079177) (lf 126458870415456) (lf 92919941079177) (lf 92919941079177)) (lf 112713432342661) (lf 15101321433)) (node (node (lf 83417800140907063963435012) (lf 86871082516496) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 12819243183) (lf 745539) (lf 128108608659625)) (node (node (lf 17593863946260) (lf 123155906297886) (lf 17593863946260) (lf 17593863946260)) (lf 34638307680295) (lf 123709085573265) (lf 1085498367919587536))) (node (node (node (lf 4764803079) (lf 3260675) (lf 4764803079) (lf 4764803079)) (node (lf 99517413531813) (lf 13423370312) (lf 99517413531813) (lf 99517413531813)) (lf 96114251522628260181950494) (lf 15101288661)) (node (node (lf 113810124955783) (lf 3293509) (lf 113810124955783) (lf 113810124955783)) (node (lf 8560118009301034123400) (lf 16107044971) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 56630687883271) (lf 486445941139210276)) (node (node (lf 6641530511650192507012) (lf 9664708624) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 62125695639569) (lf 5436448781) (lf 1958123)) (node (node (lf 87421711769747) (lf 15033172003) (lf 87421711769747) (lf 87421711769747)) (lf 9076653869361651925158) (lf 6107619411) (lf 2007251))) (node (node (node (lf 22541666164743) (lf 3277077) (lf 22541666164743) (lf 22541666164743)) (node (lf 25841275035655) (lf 16912449603) (lf 25841275035655) (lf 25841275035655)) (lf 292768064666468384) (lf 1135030266031145164)) (node (node (lf 1543675923) (lf 3162463) (lf 1543675923) (lf 1543675923)) (lf 128655344124076) (lf 8486466154191170060422) (lf 495453140528414758)) (node (node (lf 47832446984211) (lf 10201423896) (lf 47832446984211) (lf 47832446984211)) (lf 8855234388183685070992) (lf 7449747535) (lf 139104396091597)) (node (node (lf 52231030448159) (lf 125355600674856) (lf 52231030448159) (lf 52231030448159)) (lf 833265998702641304) (lf 14564368533) (lf 16443547861)))) (node (node (node (node (lf 1204357) (lf 68727664902204) (lf 1204357) (lf 1204357)) (node (lf 53328528793625) (lf 12080627764) (lf 53328528793625) (lf 53328528793625)) (lf 68723570860085) (lf 9076798001593970114710)) (node (node (lf 92919001325701) (lf 3309863) (lf 92919001325701) (lf 92919001325701)) (node (lf 1035923583082487942) (lf 131955623329876) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 55531042054213) (lf 123710025195679)) (node (node (lf 46731190509587) (lf 3244399) (lf 46731190509587) (lf 46731190509587)) (lf 1433647) (lf 7969930299079227113608) (lf 7584161893)) (node (node (lf 100615985488007) (lf 131951865233436) (lf 100615985488007) (lf 100615985488007)) (lf 29140413874196) (lf 44535523123217) (lf 132507191861423))) (node (node (node (lf 11074084997) (lf 1024113) (lf 11074084997) (lf 11074084997)) (node (lf 417827) (lf 13087801408) (lf 417827) (lf 417827)) (lf 35738356211743) (lf 1794139)) (node (node (lf 918828891648401540) (lf 3244349) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 101716168335497) (lf 138553498501216) (lf 101716168335497) (lf 101716168335497)) (lf 125908377247941) (lf 1859683)) (node (node (lf 99516339626131) (lf 100065222246416) (lf 99516339626131) (lf 99516339626131)) (lf 11745419407) (lf 1679555) (lf 132506789388489)) (node (node (lf 119307280490633) (lf 15771877406) (lf 119307280490633) (lf 119307280490633)) (lf 34088551858214) (lf 132506252353741) (lf 1085498367650955440))) (node (node (node (lf 9597689991) (lf 3350935) (lf 9597689991) (lf 9597689991)) (node (lf 125906229469349) (lf 14362894422) (lf 125906229469349) (lf 125906229469349)) (lf 106115691372703) (lf 14698586269)) (node (node (lf 26940249612297) (lf 3227975) (lf 26940249612297) (lf 26940249612297)) (node (lf 876589) (lf 1032299) (lf 876589) (lf 876589)) (lf 118211393167559) (lf 128108474179749)) (node (node (lf 7822230220957885309060) (lf 92369177608216) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 106114751783057) (lf 14027432133) (lf 68727060930661)) (node (node (lf 120409073901723) (lf 16107044899) (lf 120409073901723) (lf 120409073901723)) (lf 9076653868811560468630) (lf 14295916691) (lf 2023635))) (node (node (node (lf 40133852209157) (lf 3277079) (lf 40133852209157) (lf 40133852209157)) (node (lf 56627600613383) (lf 116561655005256) (lf 56627600613383) (lf 56627600613383)) (lf 12953567416) (lf 1826911)) (node (node (lf 3422740499) (lf 3318163) (lf 3422740499) (lf 3422740499)) (lf 3288702989) (lf 40136939708425) (lf 9076870068535266394310)) (node (node (lf 47832446984199) (lf 10201579544) (lf 47832446984199) (lf 47832446984199)) (lf 3557187603) (lf 5302181903) (lf 139104127590573)) (node (node (lf 2287540397372235497486) (lf 131952670539816) (lf 2287540397372235497486) (lf 2287540397372235497486)) (lf 4228358203) (lf 9002984002601856041108) (lf 16577781975)))) (node (node (node (node (lf 1597587) (lf 8523735103) (lf 1597587) (lf 1597587)) (node (lf 35736342732825) (lf 109963377180726) (lf 35736342732825) (lf 35736342732825)) (lf 35738221912093) (lf 123709622509769)) (node (node (lf 110512261177481) (lf 3244331) (lf 110512261177481) (lf 110512261177481)) (node (lf 26940786663433) (lf 125358687682646) (lf 26940786663433) (lf 26940786663433)) (lf 46734412128261) (lf 122610245099679)) (node (node (lf 46731190542357) (lf 3187075) (lf 46731190542357) (lf 46731190542357)) (lf 7449485359) (lf 8560262142083443753096) (lf 57731139051561)) (node (node (lf 6715326495144419672198) (lf 92369580261406) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 134702322458773) (lf 62128917192777) (lf 1076488969238724782))) (node (node (node (lf 13221601413) (lf 925761) (lf 13221601413) (lf 13221601413)) (node (lf 55528357437477) (lf 123158187999296) (lf 55528357437477) (lf 55528357437477)) (lf 34638576148511) (lf 549490837693284378)) (node (node (lf 25840603750407) (lf 3211583) (lf 25840603750407) (lf 25840603750407)) (node (lf 101716168319113) (lf 15772450916) (lf 101716168319113) (lf 101716168319113)) (lf 8412634141899923931268) (lf 1053968771944571074)) (node (node (lf 99516339658901) (lf 116557896908816) (lf 99516339658901) (lf 99516339658901)) (lf 35737416622121) (lf 1794255) (lf 1049465172316979368)) (node (node (lf 972878684850667668) (lf 11274616867) (lf 972878684850667668) (lf 972878684850667668)) (lf 279253416822489110) (lf 123709085524113) (lf 1007667))) (node (node (node (lf 11208351879) (lf 3178765) (lf 11208351879) (lf 11208351879)) (node (lf 125906229436549) (lf 15302418532) (lf 125906229436549) (lf 125906229436549)) (lf 864796144299262110) (lf 15101239453)) (node (node (lf 2951695242168969052172) (lf 3162443) (lf 2951695242168969052172) (lf 2951695242168969052172)) (node (lf 876603) (lf 16912466044) (lf 876603) (lf 876603)) (lf 118210990497927) (lf 8707908163813707907236)) (node (node (lf 47830433718291) (lf 10201096216) (lf 47830433718291) (lf 47830433718291)) (lf 132503030833321) (lf 15906480325) (lf 68726792429613)) (node (node (lf 33537051025429) (lf 100066832859176) (lf 33537051025429) (lf 33537051025429)) (lf 106115288719529) (lf 8043744303020015894674) (lf 2056371))) (node (node (node (lf 40134926082057) (lf 3211553) (lf 40134926082057) (lf 40134926082057)) (node (lf 88859811084653856798556166) (lf 126457259802696) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1597507) (lf 69825498701911)) (node (node (lf 12013707411) (lf 3228003) (lf 12013707411) (lf 12013707411)) (lf 7315234853) (lf 468418346611146760) (lf 9076870068535266164902)) (node (node (lf 87421443301523) (lf 98966515908636) (lf 87421443301523) (lf 87421443301523)) (lf 12282405043) (lf 14966989007) (lf 9298226494919463764140)) (node (node (lf 87421577519247) (lf 105565196386356) (lf 87421577519247) (lf 87421577519247)) (lf 8254906427) (lf 51682885648406) (lf 8389615707)))) (node (node (node (node (lf 2483101701) (lf 69826438225983) (lf 2483101701) (lf 2483101701)) (node (lf 53328528744465) (lf 125356540198966) (lf 53328528744465) (lf 53328528744465)) (lf 68723570745373) (lf 123709622493337)) (node (node (lf 7379454317793297612932) (lf 3178801) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 468400752277372936) (lf 131955757547606) (lf 468400752277372936) (lf 468400752277372936)) (lf 97926681079912863791333380) (lf 1843297)) (node (node (lf 29139004465157) (lf 3342715) (lf 29139004465157) (lf 29139004465157)) (lf 4228243471) (lf 876621) (lf 7047028777)) (node (node (lf 18143619768341) (lf 13087522846) (lf 18143619768341) (lf 18143619768341)) (lf 9002839869819446395028) (lf 101553901350691461298487312) (lf 132507192107217))) (node (node (node (lf 7231862348606289805445) (lf 3187075) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 55528894341157) (lf 15772155968) (lf 55528894341157) (lf 55528894341157)) (lf 69823216672799) (lf 1794203)) (node (node (lf 113809185431687) (lf 3350935) (lf 113809185431687) (lf 113809185431687)) (node (lf 6789194545579406164104) (lf 15772467302) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 56630151028807) (lf 59930162274341)) (node (node (lf 117110136316053) (lf 9664552976) (lf 117110136316053) (lf 117110136316053)) (lf 26941055115281) (lf 1053962173398220994) (lf 909419)) (node (node (lf 32437673631771) (lf 1597475) (lf 32437673631771) (lf 32437673631771)) (lf 101717107859607) (lf 1728595) (lf 67076786634802))) (node (node (node (lf 13356032135) (lf 3260687) (lf 13356032135) (lf 13356032135)) (node (lf 1026919682362613892) (lf 1597547) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 4362592305) (lf 16980287693)) (node (node (lf 936845489248256140) (lf 3342667) (lf 936845489248256140) (lf 936845489248256140)) (lf 1925293) (lf 127007486173319) (lf 1892455)) (node (node (lf 30238247673863) (lf 117657945423896) (lf 30238247673863) (lf 30238247673863)) (lf 106114751733905) (lf 15906480269) (lf 110016824868412175078228012)) (node (node (lf 270233571774644236) (lf 109962437656616) (lf 270233571774644236) (lf 270233571774644236)) (lf 106115288703129) (lf 5704925204) (lf 9224480056518695862450))) (node (node (node (lf 84122371432583) (lf 3195173) (lf 84122371432583) (lf 84122371432583)) (node (lf 127005338443943) (lf 138551887888456) (lf 127005338443943) (lf 127005338443943)) (lf 811075) (lf 69825364451415)) (node (node (lf 14161207443) (lf 3211625) (lf 14161207443) (lf 14161207443)) (lf 3984766962290204639244) (lf 119311039013063) (lf 57731273498697)) (node (node (lf 100615985504407) (lf 109961632350236) (lf 100615985504407) (lf 100615985504407)) (lf 12282388627) (lf 16040714439) (lf 62129856897071)) (node (node (lf 999903581552459918) (lf 117659824472116) (lf 999903581552459918) (lf 999903581552459918)) (lf 12819325083) (lf 119311441649815) (lf 8255135803))))) (node (node (node (node (node (lf 155655) (lf 1135045110511911098) (lf 155655) (lf 155655)) (node (lf 53328528793629) (lf 15772057652) (lf 53328528793629) (lf 53328528793629)) (lf 35738222026805) (lf 9076798002144061571222)) (node (node (lf 110512261111943) (lf 3162407) (lf 110512261111943) (lf 110512261111943)) (node (lf 127005338427527) (lf 126458065109076) (lf 127005338427527) (lf 127005338427527)) (lf 1613893) (lf 105785658228184424664121374)) (node (node (lf 29138736029715) (lf 3342701) (lf 29138736029715) (lf 29138736029715)) (lf 15906218149) (lf 128106595131529) (lf 7047274569)) (node (node (lf 100615985488019) (lf 126454307012636) (lf 100615985488019) (lf 100615985488019)) (lf 33538661720085) (lf 8781650092566125265038) (lf 110621361574202983892762670))) (node (node (node (lf 4630814725) (lf 1040497) (lf 4630814725) (lf 4630814725)) (node (lf 87046201075363972919787536) (lf 138550679928886) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (lf 35738356244535) (lf 977398781112287384)) (node (node (lf 86321394720901) (lf 3277107) (lf 86321394720901) (lf 86321394720901)) (node (lf 101716705222823) (lf 15033262176) (lf 101716705222823) (lf 101716705222823)) (lf 125908377215173) (lf 15101321425)) (node (node (lf 83418980840616371454885892) (lf 9663963152) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 11879702671) (lf 876635) (lf 132506789404873)) (node (node (lf 13745371906056) (lf 125354929586206) (lf 13745371906056) (lf 13745371906056)) (lf 34638307680279) (lf 132505178595473) (lf 1085498367919587504))) (node (node (node (lf 2617434119) (lf 3285391) (lf 2617434119) (lf 2617434119)) (node (lf 95119098552453) (lf 14227767363) (lf 95119098552453) (lf 95119098552453)) (lf 106115691405495) (lf 16980386011)) (node (node (lf 113811198828687) (lf 3342661) (lf 113811198828687) (lf 113811198828687)) (node (lf 8560118009301034107016) (lf 16108052592) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 98530627489893313900199942) (lf 130307497681061)) (node (node (lf 7822122132367603810436) (lf 85772107743256) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 91882494649641645491191824) (lf 7315497029) (lf 1925347)) (node (node (lf 102815008792731) (lf 15301640227) (lf 102815008792731) (lf 102815008792731)) (lf 9076653869361651925142) (lf 5839151123) (lf 2007219))) (node (node (node (lf 40133852209159) (lf 3293461) (lf 40133852209159) (lf 40133852209159)) (node (lf 56628003282983) (lf 16913031292) (lf 56628003282983) (lf 56628003282983)) (lf 106115691389105) (lf 1008926177527169180)) (node (node (lf 1812111379) (lf 3211615) (lf 1812111379) (lf 1812111379)) (lf 1417261) (lf 8486466157489704943750) (lf 468430992672604198)) (node (node (lf 30238650327047) (lf 15771828248) (lf 30238650327047) (lf 30238650327047)) (lf 1466419) (lf 5436465167) (lf 139104396091565)) (node (node (lf 34636696870935) (lf 126455112319016) (lf 34636696870935) (lf 34636696870935)) (lf 864792845495894168) (lf 119311307415701) (lf 16443547829)))) (node (node (node (node (lf 1597573) (lf 16980599021) (lf 1597573) (lf 1597573)) (node (lf 35736342749201) (lf 105565330604086) (lf 35736342749201) (lf 35736342749201)) (lf 68723570860061) (lf 123709622509781)) (node (node (lf 110511187370117) (lf 3326247) (lf 110511187370117) (lf 110511187370117)) (node (lf 1384489) (lf 138552693194836) (lf 1384489) (lf 1384489)) (lf 46734143692805) (lf 123710025162959)) (node (node (lf 46732801122323) (lf 3285391) (lf 46732801122323) (lf 46732801122323)) (lf 3288719399) (lf 8560226109437932765320) (lf 62129454227529)) (node (node (lf 118208171532423) (lf 138548935098396) (lf 118208171532423) (lf 118208171532423)) (lf 32988905898004) (lf 53331750412305) (lf 131407143362735))) (node (node (node (lf 13221568645) (lf 1024097) (lf 13221568645) (lf 13221568645)) (node (lf 811043) (lf 109964048269376) (lf 811043) (lf 811043)) (lf 69823350956087) (lf 8255168603)) (node (node (lf 918828892453732493) (lf 3277117) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 128105521160359) (lf 15033417824) (lf 128105521160359) (lf 128105521160359)) (lf 125908377182341) (lf 6913040483)) (node (node (lf 117108525670547) (lf 105562780467216) (lf 117108525670547) (lf 117108525670547)) (lf 16040452263) (lf 1794253) (lf 132506789388457)) (node (node (lf 119309428007049) (lf 131951999451166) (lf 119309428007049) (lf 119309428007049)) (lf 34088551858198) (lf 123709085556881) (lf 1085497268139327664))) (node (node (node (lf 10134560903) (lf 3178761) (lf 10134560903) (lf 10134560903)) (node (lf 125905424130181) (lf 15033172035) (lf 125905424130181) (lf 125905424130181)) (lf 106115691307167) (lf 16980336797)) (node (node (lf 44533509529617) (lf 3260743) (lf 44533509529617) (lf 44533509529617)) (node (lf 385059) (lf 1925246) (lf 385059) (lf 385059)) (lf 127007486189767) (lf 130307497435301)) (node (node (lf 1237015) (lf 98966247473176) (lf 1237015) (lf 1237015)) (lf 132504104607919) (lf 1712333) (lf 62129722662989)) (node (node (lf 981871590655615122) (lf 16912449571) (lf 981871590655615122) (lf 981871590655615122)) (lf 106115288719541) (lf 14698602707) (lf 2023603))) (node (node (node (lf 22541666230281) (lf 3244315) (lf 22541666230281) (lf 22541666230281)) (node (lf 56628540203047) (lf 117661166649416) (lf 56628540203047) (lf 56628540203047)) (lf 12953567408) (lf 53332690034775)) (node (node (lf 5570224147) (lf 3342687) (lf 5570224147) (lf 5570224147)) (lf 7315267629) (lf 468418346611163204) (lf 9076870068535266394278)) (node (node (lf 84022336846697872777953286) (lf 86871887822876) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 3959873587) (lf 7449862223) (lf 130307497500845)) (node (node (lf 3468132018089646800910) (lf 138549740404776) (lf 3468132018089646800910) (lf 3468132018089646800910)) (lf 4094124083) (lf 1761367) (lf 16577781943)))) (node (node (node (node (lf 106662426886276) (lf 8523604031) (lf 106662426886276) (lf 106662426886276)) (node (lf 53328528777241) (lf 116560447045686) (lf 53328528777241) (lf 53328528777241)) (lf 33538661785629) (lf 123709622509721)) (node (node (lf 110512261243017) (lf 3260715) (lf 110512261243017) (lf 110512261243017)) (node (lf 26940786647049) (lf 126458199326806) (lf 26940786647049) (lf 26940786647049)) (lf 55530505150469) (lf 122609976598687)) (node (node (lf 29138736029701) (lf 3195259) (lf 29138736029701) (lf 29138736029701)) (lf 4228243495) (lf 647245) (lf 7584161865)) (node (node (lf 7895918115861830975622) (lf 98966650126366) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 828761849185206420) (lf 53331750363153) (lf 1974385))) (node (node (node (lf 11074183301) (lf 794689) (lf 11074183301) (lf 11074183301)) (node (lf 29139809902597) (lf 125357211287616) (lf 29139809902597) (lf 29139809902597)) (lf 69823216705591) (lf 1827035)) (node (node (lf 9961593105864873598982) (lf 3244351) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 128104447385737) (lf 131956697071716) (lf 128104447385737) (lf 128104447385737)) (lf 8412670172895966150788) (lf 1876069)) (node (node (lf 117108525703317) (lf 117657408552976) (lf 117108525703317) (lf 117108525703317)) (lf 26941189333009) (lf 1925327) (lf 1080992019110232232)) (node (node (lf 7969822186296669536392) (lf 12080021539) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 101717107957911) (lf 132505178546321) (lf 811091))) (node (node (node (lf 13355835527) (lf 3244301) (lf 13355835527) (lf 13355835527)) (node (lf 810742502202318980) (lf 15436636262) (lf 810742502202318980) (lf 810742502202318980)) (lf 860289795624386718) (lf 16980385997)) (node (node (lf 792713258540826760) (lf 3195211) (lf 792713258540826760) (lf 792713258540826760)) (lf 10994736881380318609442) (lf 127007083520135) (lf 9003056068993060733092)) (node (node (lf 17044108140551) (lf 13087473688) (lf 17044108140551) (lf 17044108140551)) (lf 106114751766673) (lf 13758931085) (lf 59930162339885)) (node (node (lf 33537319477269) (lf 105564391079976) (lf 33537319477269) (lf 33537319477269)) (lf 106115288719513) (lf 1744981) (lf 1859795))) (node (node (node (lf 79791760533807327459983364) (lf 3244321) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 88859811120685952352403462) (lf 13422649416) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 565315) (lf 53332690001951)) (node (node (lf 14161191059) (lf 3309923) (lf 14161191059) (lf 14161191059)) (lf 4094009357) (lf 114912455614661) (lf 9076870067985174806694)) (node (node (lf 100615582834835) (lf 100066027552796) (lf 100615582834835) (lf 100615582834835)) (lf 12550840499) (lf 16040730831) (lf 1957999)) (node (node (lf 855771350710796430) (lf 13087703092) (lf 855771350710796430) (lf 855771350710796430)) (lf 3959840795) (lf 47834259308566) (lf 8389615675)))) (node (node (node (node (lf 4630585349) (lf 572024230268092478) (lf 4630585349) (lf 4630585349)) (node (lf 53330676293657) (lf 126456051843126) (lf 53330676293657) (lf 53330676293657)) (lf 95507501207548606221221916) (lf 119311307448473)) (node (node (lf 24740957921293) (lf 3211569) (lf 24740957921293) (lf 24740957921293)) (node (lf 468400752277356552) (lf 138552827412566) (lf 468400752277356552) (lf 468400752277356552)) (lf 97926681115943859833552900) (lf 6510338129)) (node (node (lf 46731190509573) (lf 3342721) (lf 46731190509573) (lf 46731190509573)) (lf 7449600047) (lf 647235) (lf 108807456308923179341512744)) (node (node (lf 13745439023113) (lf 109961766567966) (lf 13745439023113) (lf 13745439023113)) (lf 1098977826827436180) (lf 123709085573321) (lf 132507192107185))) (node (node (node (lf 1105927) (lf 3195139) (lf 1105927) (lf 1105927)) (node (lf 55528894275589) (lf 131954281152576) (lf 55528894275589) (lf 55528894275589)) (lf 69823216607263) (lf 14967070931)) (node (node (lf 96217938927759) (lf 3178821) (lf 96217938927759) (lf 96217938927759)) (node (lf 8560118009301034123428) (lf 131956831289446) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 56630687899719) (lf 486445941139456068)) (node (node (lf 99516339626117) (lf 15771762704) (lf 99516339626117) (lf 99516339626117)) (lf 62125695672361) (lf 1679437) (lf 876643)) (node (node (lf 10404368998033204142098) (lf 13422362659) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 100617327796375) (lf 5839167571) (lf 2023669))) (node (node (node (lf 7305658333200028598407) (lf 3326223) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1026919682631049348) (lf 1925315) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 4362575921) (lf 14295867549)) (node (node (lf 936845489248256136) (lf 3178833) (lf 936845489248256136) (lf 936845489248256136)) (lf 1532079) (lf 127008023044231) (lf 56631493189671)) (node (node (lf 47830433718279) (lf 123155503644696) (lf 47830433718279) (lf 47830433718279)) (lf 132504104607913) (lf 1695823) (lf 139104396091621)) (node (node (lf 10537312397) (lf 116559507521576) (lf 10537312397) (lf 10537312397)) (lf 101716973658265) (lf 46734747664404) (lf 16980549861))) (node (node (node (lf 92918464454791) (lf 3227941) (lf 92918464454791) (lf 92918464454791)) (node (lf 100616656707719) (lf 13422805064) (lf 100616656707719) (lf 100616656707719)) (lf 1614019) (lf 52232909938719)) (node (node (lf 14161240211) (lf 3178861) (lf 14161240211) (lf 14161240211)) (lf 11879686309) (lf 128107668906183) (lf 57731273498665)) (node (node (lf 118208171548823) (lf 116558702215196) (lf 118208171548823) (lf 118208171548823)) (lf 12550824083) (lf 13893165199) (lf 69826438291503)) (node (node (lf 999903581552427150) (lf 123157382692916) (lf 999903581552427150) (lf 999903581552427150)) (lf 16845889723) (lf 135804250415255) (lf 114248139091603012690067514))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 2072701) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 18144022437905) (lf 131953475846196) (lf 18144022437905) (lf 18144022437905)) (lf 35738222026781) (lf 9076770979996205891734)) (node (node (lf 84122371432581) (lf 3211559) (lf 84122371432581) (lf 84122371432581)) (node (lf 127005875298439) (lf 14227955796) (lf 127005875298439) (lf 127005875298439)) (lf 46734412161093) (lf 105785658223678075989245982)) (node (node (lf 46730922074131) (lf 3162479) (lf 46730922074131) (lf 46730922074131)) (lf 15906218125) (lf 128107668906121) (lf 7047274537)) (node (node (lf 118208171532435) (lf 10469859356) (lf 118208171532435) (lf 118208171532435)) (lf 32988906012708) (lf 1712209) (lf 132507192058063))) (node (node (node (lf 9463472261) (lf 1040481) (lf 9463472261) (lf 9463472261)) (node (lf 303139) (lf 12214845494) (lf 303139) (lf 303139)) (lf 35738356244511) (lf 1008925627905540248)) (node (node (lf 95118293082253) (lf 3309875) (lf 95118293082253) (lf 95118293082253)) (node (lf 97318121824393) (lf 15772418144) (lf 97318121824393) (lf 97318121824393)) (lf 117111478853765) (lf 15101272273)) (node (node (lf 99516071190675) (lf 92368640737296) (lf 99516071190675) (lf 99516071190675)) (lf 16040468655) (lf 12175328519692063703106) (lf 132506789404841)) (node (node (lf 17593863946248) (lf 126454441230366) (lf 17593863946248) (lf 17593863946248)) (lf 30239992635415) (lf 123709085556937) (lf 8892402629997261095088))) (node (node (node (lf 4764917767) (lf 3293443) (lf 4764917767) (lf 4764917767)) (node (lf 125905692598437) (lf 14228676692) (lf 125905692598437) (lf 125905692598437)) (lf 106115691405471) (lf 15101288605)) (node (node (lf 783713206245908614) (lf 3162439) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 385069) (lf 16912449643) (lf 385069) (lf 385069)) (lf 98531217785703672605851654) (lf 125909316706469)) (node (node (lf 7822230220957885309074) (lf 86871619387416) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 106114751783081) (lf 5167947789) (lf 2056427)) (node (node (lf 120409073885339) (lf 15435874339) (lf 120409073885339) (lf 120409073885339)) (lf 9076626847213796245654) (lf 14430150867) (lf 2056439))) (node (node (node (lf 40134925950983) (lf 3162391) (lf 40134925950983) (lf 40134925950983)) (node (lf 30239321546759) (lf 1032259) (lf 30239321546759) (lf 30239321546759)) (lf 106115624272048) (lf 1135030266031079580)) (node (node (lf 3422724115) (lf 3244383) (lf 3422724115) (lf 3422724115)) (lf 3288703013) (lf 1646665) (lf 495453140528185382)) (node (node (lf 47830836371463) (lf 131951596797976) (lf 47830836371463) (lf 47830836371463)) (lf 3691421747) (lf 6375989319) (lf 132507057627309)) (node (node (lf 34636696838159) (lf 11275165736) (lf 34636696838159) (lf 34636696838159)) (lf 864792845361676440) (lf 16443416773) (lf 16443416757)))) (node (node (node (node (lf 1204359) (lf 139105000128748) (lf 1204359) (lf 1204359)) (node (lf 53328528793617) (lf 12214362166) (lf 53328528793617) (lf 53328528793617)) (lf 35738221977645) (lf 119311441764553)) (node (node (lf 110512261111941) (lf 3162411) (lf 110512261111941) (lf 110512261111941)) (node (lf 26940786663461) (lf 14228111444) (lf 26940786663461) (lf 26940786663461)) (lf 55530236715013) (lf 123710025162911)) (node (node (lf 15944596496389) (lf 3342703) (lf 15944596496389) (lf 15944596496389)) (lf 4228259887) (lf 8560262138234951729288) (lf 7047258185)) (node (node (lf 118209782210711) (lf 10470015004) (lf 118209782210711) (lf 118209782210711)) (lf 99517816152213) (lf 44535388905489) (lf 1080995317913796782))) (node (node (node (lf 10000375941) (lf 1024065) (lf 10000375941) (lf 10000375941)) (node (lf 1351717) (lf 116561118134336) (lf 1351717) (lf 1351717)) (lf 35738356146207) (lf 6376087579)) (node (node (lf 918828892453707908) (lf 3309885) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 97318121808009) (lf 126459138850916) (lf 97318121808009) (lf 97318121808009)) (lf 8412670172896167502018) (lf 106993846205060452603936802)) (node (node (lf 117110136283283) (lf 13087408144) (lf 117110136283283) (lf 117110136283283)) (lf 16040583343) (lf 1925325) (lf 128108474212521)) (node (node (lf 828746454143238280) (lf 138549069316126) (lf 828746454143238280) (lf 828746454143238280)) (lf 30239925518358) (lf 132505178579089) (lf 1007715))) (node (node (node (lf 11208302727) (lf 3211529) (lf 11208302727) (lf 11208302727)) (node (lf 99517413499013) (lf 15033983072) (lf 99517413499013) (lf 99517413499013)) (lf 105015911309471) (lf 15101239501)) (node (node (lf 2951623176328392572936) (lf 3293511) (lf 2951623176328392572936) (lf 2951623176328392572936)) (node (lf 483375) (lf 138554572243056) (lf 483375) (lf 483375)) (lf 113812943986823) (lf 9003074085041039229124)) (node (node (lf 17044108140563) (lf 100065759117336) (lf 17044108140563) (lf 17044108140563)) (lf 106114751766697) (lf 15906513101) (lf 62129722662957)) (node (node (lf 981886983818403986) (lf 1032227) (lf 981886983818403986) (lf 981886983818403986)) (lf 101717107974313) (lf 14430134419) (lf 2056419))) (node (node (node (lf 40133852274697) (lf 3277083) (lf 40133852274697) (lf 40133852274697)) (node (lf 56628540137479) (lf 123158724870216) (lf 56628540137479) (lf 56628540137479)) (lf 106115624272048) (lf 53332690034719)) (node (node (lf 10134659219) (lf 3162467) (lf 10134659219) (lf 10134659219)) (lf 4094009381) (lf 468414498119122952) (lf 8781695141208057757862)) (node (node (lf 84023517438318590189256710) (lf 10469269532) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 3691405331) (lf 6375989263) (lf 8855504637150434525356)) (node (node (lf 3468267126628559306766) (lf 11275321384) (lf 3468267126628559306766) (lf 3468267126628559306766)) (lf 8254890043) (lf 52232641372183) (lf 16577650871)))) (node (node (node (node (lf 1089541) (lf 69827243663455) (lf 1089541) (lf 1089541)) (node (lf 35736342732817) (lf 117659958689846) (lf 35736342732817) (lf 35736342732817)) (lf 68723570810925) (lf 119311441666201)) (node (node (lf 6198790635083801870468) (lf 3309867) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 468400752277372964) (lf 14362173526) (lf 468400752277372964) (lf 468400752277372964)) (lf 55531042021381) (lf 1008928926708908190)) (node (node (lf 46730922074117) (lf 3219847) (lf 46730922074117) (lf 46730922074117)) (lf 3154436111) (lf 630851) (lf 7584161833)) (node (node (lf 7896026205551422750854) (lf 100066161770526) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 1098979476296319140) (lf 101553901350691461298487368) (lf 7584210993))) (node (node (node (lf 13221666949) (lf 14167666970339222224960) (lf 13221666949) (lf 13221666949)) (node (lf 55528894308389) (lf 126456722931776) (lf 55528894308389) (lf 55528894308389)) (lf 34638307647519) (lf 1794259)) (node (node (lf 87420906365063) (lf 3277119) (lf 87420906365063) (lf 87420906365063)) (node (lf 128105521225897) (lf 138553766936676) (lf 128105521225897) (lf 128105521225897)) (lf 1630279) (lf 59930162520133)) (node (node (lf 99516071190661) (lf 123154966773776) (lf 99516071190661) (lf 99516071190661)) (lf 62125695688745) (lf 1794243) (lf 1925227)) (node (node (lf 972878684850667656) (lf 12214255651) (lf 972878684850667656) (lf 972878684850667656)) (lf 105015777091751) (lf 132506252353681) (lf 811059))) (node (node (node (lf 11208417415) (lf 3211535) (lf 11208417415) (lf 11208417415)) (node (lf 1026919682631073957) (lf 876611) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 1581121) (lf 15101173917)) (node (node (lf 936828446616682632) (lf 3244363) (lf 936828446616682632) (lf 936828446616682632)) (lf 1433773) (lf 127008023109831) (lf 9003074083391570215076)) (node (node (lf 30238650343447) (lf 109961363914776) (lf 30238650343447) (lf 30238650343447)) (lf 132504104607917) (lf 1941709) (lf 110016382146554406048989228)) (node (node (lf 33537050976269) (lf 11274838056) (lf 33537050976269) (lf 33537050976269)) (lf 101717107875993) (lf 46734814781461) (lf 1859763))) (node (node (node (lf 79791760605864921497911300) (lf 3326241) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 100617059377319) (lf 15772221512) (lf 100617059377319) (lf 100617059377319)) (lf 581699) (lf 53332689936415)) (node (node (lf 10403111059) (lf 3342691) (lf 10403111059) (lf 10403111059)) (lf 7315365933) (lf 119310502125765) (lf 1908841)) (node (node (lf 118207768879251) (lf 105563585773596) (lf 118207768879251) (lf 118207768879251)) (lf 12148170899) (lf 14027448463) (lf 69826572574823)) (node (node (lf 999886538786652302) (lf 109963242962996) (lf 999886538786652302) (lf 999886538786652302)) (lf 8254873627) (lf 51682885550102) (lf 8523833435)))) (node (node (node (node (lf 1409392645) (lf 1040509) (lf 1409392645) (lf 1409392645)) (node (lf 87045020344130017658339344) (lf 12214689846) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 95509714830349899919687708) (lf 123709622395033)) (node (node (lf 42333143965709) (lf 3244337) (lf 42333143965709) (lf 42333143965709)) (node (lf 97318121824421) (lf 14362329174) (lf 97318121824421) (lf 97318121824421)) (lf 117111747322053) (lf 6510338081)) (node (node (lf 46732801187861) (lf 83572547584016) (lf 46732801187861) (lf 46732801187861)) (lf 4058562945784431820814) (lf 745551) (lf 132506789404901)) (node (node (lf 18143619768329) (lf 116558836432926) (lf 18143619768329) (lf 18143619768329)) (lf 1098979476296204436) (lf 132505178595529) (lf 132507191877809))) (node (node (node (lf 1543577607) (lf 3227907) (lf 1543577607) (lf 1543577607)) (node (lf 88255274378863047984037892) (lf 138551351017536) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 96114251527134608856891438) (lf 14698569883)) (node (node (lf 113810124972175) (lf 3195205) (lf 113810124972175) (lf 113810124972175)) (node (lf 8560081976655523119240) (lf 138553901154406) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 47833655336967) (lf 486445941139456036)) (node (node (lf 117110136348821) (lf 131951059927056) (lf 117110136348821) (lf 117110136348821)) (lf 35737416572945) (lf 5436448837) (lf 1007723)) (node (node (lf 10404369013426366930962) (lf 14227767331) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 105015642742935) (lf 6107603027) (lf 2056437))) (node (node (node (lf 1122313) (lf 3178773) (lf 1122313) (lf 1122313)) (node (lf 1368103) (lf 16107044931) (lf 1368103) (lf 1368103)) (lf 4362575905) (lf 16980287645)) (node (node (lf 936845489248239752) (lf 3211601) (lf 936845489248239752) (lf 936845489248239752)) (lf 1925295) (lf 7896134315035445444742) (lf 61029808136231)) (node (node (lf 47832447000599) (lf 125354526933016) (lf 47832447000599) (lf 47832447000599)) (lf 132503030800529) (lf 5436465223) (lf 132507057823949)) (node (node (lf 86321998758028) (lf 117659019165736) (lf 86321998758028) (lf 86321998758028)) (lf 106115288604825) (lf 5704810516) (lf 16980549845))) (node (node (node (lf 110510650499207) (lf 3260709) (lf 110510650499207) (lf 110510650499207)) (node (lf 127005875314855) (lf 117661971955796) (lf 127005875314855) (lf 127005875314855)) (lf 1630403) (lf 69825364418639)) (node (node (lf 7748434236364146507923) (lf 3195245) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 11879686285) (lf 119310502125705) (lf 7584161895)) (node (node (lf 100615582834823) (lf 117658213859356) (lf 100615582834823) (lf 100615582834823)) (lf 1482805) (lf 16040845519) (lf 110621361578709332567834702)) (node (node (lf 8191210140077751713934) (lf 125356405981236) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 12550824091) (lf 122609976533143) (lf 16980599003))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x17c23fec73f0ff9 0x1f341e44ad5897a 0x1f141cf43c18782 0xdcc1e24395872a) (w 0x4f412483948793 0x2b662de85f295af 0x143256dc30303bd 0x4641c44add8e52)) (q (w 0xf6c1cc4adf86ce 0x2b8e25e85f695c3 0x1b62572c1190345 0xeaa369c6d30f82) (w 0x8fc16a843904c2 0x20ec42088791126 0x1b660038839107e 0x2b9e15582a708cd))) (q (q (w 0x2ba63e687d70dd9 0x362575c15f0345 0x2ee29d80af0176 0xeb206cc7b90be5) (w 0x2bbe0b48aed86ce 0x1822578c1690be9 0x132c301c6030f96 0x129c2f546098d1a)) (q (w 0x4441c44af38282 0x28243ae89fe95eb 0xf6c4ea4af7940e 0x11341714af987ba) (w 0x1ab43704afb888e 0x2bfe48b88d495fb 0x2a42580c5bd0be1 0x29b2581ca6f0c2e)))) (q (q (q (w 0x2c0e58186150c3e 0x1b02582c4d300b9 0x1d743674b078f6a 0x27541eb8a0c9613) (w 0xf541ef89d29617 0xf4c4a84b0b9616 0x2c36585894f1296 0xfde31883f70381)) (q (w 0x181a318c7ef0789 0x1a3c3024b0f89a2 0x252c1ec89509623 0x187c5194b1395f2) (w 0x187c5564b15945a 0x187c4d14b1794fa 0x134c3014b19933a 0x2116422885a9637))) (q (q (w 0x5b242dc6f91541 0xd3c171416d90d2 0x26641ef899290d3 0xc6c18b83aa963b) (w 0x2c861ae8470963f 0x2742591c3670715 0x2be657c89f307be 0x2a3a592c7df13f1)) (q (w 0x2c92593ca0b0276 0x23ac46c4b258fc2 0x2ca616a8527112e 0xe62595c27d078d) (w 0x11a2596c12f06ee 0x90c1ca4b2f86ba 0xb5442588989663 0x112c13e83c09133))))) (q (q (q (q (w 0x2cd63db86c09667 0x2cde287854b0a21 0xf0259cc2fd05c5 0x1a3c3014b3b84ee) (w 0x1f2c3ec83c6967b 0x2d063dc85dc967f 0xb0a44bc89705a9 0x1e8a5a1c7290502)) (q (w 0x154429d4b458aa6 0x2d1e35485790c6a 0x2d263b283530f59 0x5dc4cdc99b0029) (w 0xe625a5c17d0302 0x525a6c3730fc2 0x29a4513817f02ea 0x2d4604881b0969f))) (q (q (w 0x6e25a9c42d0755 0x129436a41318262 0x2d5e40187da96ab 0x247a5acc7b90711) (w 0x244441f4b5b80e2 0x2d7e003889316bb 0x1b3c36a83050ee1 0x1c5ae88d696c3)) (q (w 0xd9c1c34b5d8a4e 0x2d9648888d696c7 0xeaa3b4c7690d9d 0x212c4244b6786ce) (w 0x212e1bb80fe9093 0x2da62ec87b50d79 0x1f6a5b5c3730731 0x8dc14b4b6d86f2)))) (q (q (q (w 0x2dc61bc82e296df 0x11aa5b9c11f0bb5 0x122c5164b75888a 0xc043d14b77946a) (w 0x2de63d187730f56 0x2dee19082a50511 0x25ca5bec48b0bb1 0x20fc0034b7f8226)) (q (w 0xc84234483f9082 0x1ee42ed48418652 0x13ba5c1c38b1703 0x161c3d54b858e26) (w 0x2e260e281f8970f 0x2d5a5c5c06d034d 0x1cc5c24b8d8b9a 0x27dc24589fe970b))) (q (q (w 0x286c2458a12971f 0xa0c5b883c49723 0x2e4e1b9839696e3 0x2c8a5cac27b05c5) (w 0xd6c2334b978232 0x2d7e5af82d49733 0xb525cdc2511725 0x1edc1d548939126)) (q (w 0x2e7e03984ee973b 0x25ea46bc8d70a4d 0xac04d4ba18226 0x2e9608c838a9747) (w 0x2dfa5d3c15715c9 0xd941ce4b7f8232 0x1cc03789269753 0x2eae3b586d0924f)))))) (q (q (q (q (q (w 0x1a5d6c1570761 0x2eb241cc83b1072 0x8ac5d2483b8876 0x1b449a4baf844e) (w 0x2ece24285d89763 0x100a5dac15b034d 0x10ac1d84bb786f2 0x2eee1b383ae9773)) (q (w 0x1b525dec7b9075d 0x4540d44bbf895a 0x8dc38982989783 0x2f1605380da9787) (w 0x27ba5e3c0731785 0x1f6a5e4c9df0ce6 0x27525e5c5cb06f6 0x18125e6ca0d04fe))) (q (q (w 0xffc3ed4bcf8b8e 0x17c0d74bd18802 0x149c57f88e497a7 0xcac0644aff8d0e) (w 0x2f5e04a81b897ab 0x1afa5ecc5c70bd5 0x2f761c58bdb8f6e 0x9625efc0730535)) (q (w 0x1ed43704be185fa 0x44c4ba4be38bea 0x203c364839697cb 0x1f4c17e83968d93) (w 0x6525f3c301101e 0x18020cac00b0012 0x18345ec4be98d1a 0x1734344860097b3)))) (q (q (q (w 0x6242e7860697d7 0x2c1c2ee4bed8fde 0x1b44984bef8916 0x121436b4bf180e6) (w 0x22fe48b88be97e7 0xb641ba8259072d 0x16402d83c697eb 0x2fe62bd879097ef)) (q (w 0x1bb25fdc7b50dc9 0xca41454bfd8d62 0x300602781b697ff 0xf1c1e28bf717fd) (w 0xe6a5ffc1830c0e 0x300e09b81b90056 0xd5c1a68b7505c5 0xd5c57d4c0588e2))) (q (q (w 0x1aa2603c46b08e2 0x1a3c3544c098b42 0x168434686a89817 0xc840bf828a981b) (w 0x4c2607c3c3078a 0x1a0c4d74131811a 0x6ca608ca9d15a6 0x2bea609c1b70052)) (q (w 0x3056235847106aa 0x155c3b7830108e1 0x2fec2fa4c17901e 0x306e40f89689833) (w 0x3c32886590289 0x11141714c1d8012 0x30860e28402983f 0x2f3a611c35501b9))))) (q (q (q (q (w 0x20944b34bcf8c1a 0xa40158394984b 0x30a660d896a984f 0x30ae38d870714e5) (w 0xca41df80570511 0x30b63ae880e877f 0x1d04617c80f1591 0x11c417e82e30e8e)) (q (w 0x207c5464c319726 0x30d640f8a7a9867 0x2ce261bc81f144d 0xdd42388b398646) (w 0x17aa1cfc399073e 0x11542334c398276 0x1f043eb83969877 0x1f043eb839a987b))) (q (q (w 0x1f9c2e38c38987f 0x310e2ad80ae9883 0x1bc2424c849000d 0x1ac438f8c458fd6) (w 0x312603884f2988f 0x312e38b87111569 0xf1a626c81f151d 0x2b4a627c1b7009e)) (q (w 0x207c5644c51904a 0x26b262acacd18a7 0xe6a62bca2302d2 0xf1a62cc7e504a6) (w 0xca61b983c90652 0xb8a62dc5a10f55 0xca63e388010652 0x1b8a62ec81f147d)))) (q (q (q (w 0x1fb41e44c5f8d5a 0x318e4128a3c98c3 0x31960058009032d 0x12f4633c6ad0dc9) (w 0x31ae252825898d3 0x31b62d887250a21 0x31be027805301a9 0x176a638cafb08dd)) (q (w 0x20945054c738b7a 0x1d7c25086ce98eb 0x31e630f89f698ef 0x282263dc81f1415) (w 0x31d45034c7d903e 0x320635886d698ff 0x17aa641c6b10dd5 0x13546364c85805a))) (q (q (w 0x149c5b288c098db 0x20cc5684b658936 0x20cc5674c879052 0x1c5c53c4c89905e) (w 0x5a45124c8b8e36 0xd5c2384c8d935e 0x32463e786d6991f 0xe7c3e98741101d)) (q (w 0x31421cfc46b0732 0x122c55b4c519056 0xc0c12c4c9394f6 0x14c5ea40318062) (w 0x20163a3880497ab 0x13923c9c7430f25 0x1d0c3c744e588fe 0x138623f84e08f1f))))))) (q (q (q (q (q (q (w 0x137a359c4830d65 0x11f425744df88fe 0x174e24085d2895f 0x12c225ac47d0969) (w 0x11f425944b188fa 0x182630986088967 0x1e42271c47f09c5 0x1d043b747918e86)) (q (w 0x1dc63a087708edf 0x31023b9c7410ee5 0x1d0c5fc4c418c22 0x1d6e39c875a97f3) (w 0x1d5a3acc7390eb1 0x8a413847578e72 0x9d6114827484e3 0xdc2139c22904e5))) (q (q (w 0x11d424e43718456 0x126e23a849a893b 0x1322262c4770989 0x11dc26344c988ee) (w 0x1e0e39d8782898f 0x1e1224cc4750931 0x1cec3bf47858e76 0x1e0639d87808eff)) (q (w 0x8fa357c73d0d5d 0x89c120423f844e 0x2cce0c58b328483 0x2d525a1c0851685) (w 0x1f745d54b558fc6 0x2efe3f18bbe9757 0x31a261cc7e71871 0x5a45dc46fb8df6)))) (q (q (q (w 0x2d1e23e8b4698d3 0x2ea5b8c7ed16e1 0x89c36c40bb8022 0x211e42380068db3) (w 0x1a41ec83d000d 0x223c16a40079086 0x223e44882d49087 0xdc216ac89505a9)) (q (w 0x229c1b84891914a 0x2256469852686e3 0x149a452c8d50a4d 0x236c29348a791b2) (w 0x234e47986ae8a4f 0x1aba46ac8f70d5d 0x23d435748d991e2 0x1abe47786ae91b7))) (q (q (w 0x1ff2477c91b0ff9 0x24643fe48f1922a 0x22c648988b08ffb 0x2212433c91310cd) (w 0x244c46348859226 0x238e48988e2918f 0x210a479c913120d 0x244c44a48439226)) (q (w 0x1abe48986ae912b 0x23fa43dc91710f5 0x245c41e48f5922e 0x223e48b888e907b) (w 0x2362452c9171149 0x245c47848d9922e 0x2146488885091e3 0x21f2430c91110c1))))) (q (q (q (q (w 0x2444444487d9222 0x230648888c09113 0x234a465c9111195 0x243443f48d39222) (w 0x228648688a090ff 0x1a466c90d1199 0x243416a4007921a 0x2196475886485ab)) (q (w 0x233a461c8eb1185 0x23ac42348cf91d6 0x229e47588a6908f 0x217245cc8bb1171) (w 0x22ec441485d9176 0x223645d888c9107 0x228a43bc8bb10ed 0x297400a48a39176))) (q (q (w 0x14c629880149177 0x52240c4810029 0x26ec00a447d88fa 0x23de52d801491d7) (w 0x52239c4730029 0x120c00a447f88fe 0x14ae29580148907 0x5229bc5370029)) (q (w 0x294c00a48ff93b2 0x24365218014920f 0x52488ca470029 0x299400a49139456) (w 0x245e5348014922b 0x5248cca610029 0x284400a491b9496 0x276652a80149377)))) (q (q (q (w 0x524aac9550029 0x27d400a4a11949e 0x24be497801493eb 0x14ea00ac9790029) (w 0x3429d40138026 0x46008853a801b 0x235229dc3d31665 0x8b446d48d5845a)) (q (w 0x1abe11686ae91b7 0x234a46cc22d11b1 0x1f845f348d3845a 0x28ae5b883c092f3) (w 0x2ea521c7ef17fd 0x8dc5ee40bb8012 0x292e11b86c2948f 0x293e11b8b35070d))) (q (q (w 0x29c2529c08318d9 0x144a52ac71b0e22 0x296e2d8872b094a 0x1cac2d884a90a25) (w 0x5fc0ba847c94bb 0x10ac0b483ac94c3 0x29a63f686f094cb 0x10ec5774b3384fe)) (q (w 0x92c1bb839a96e3 0x16c4398851097bb 0xbb42a28b2897cf 0x2ffe35f86c10e72) (w 0x31b64fb84bd1401 0x3256340867d114d 0x325e55c848b14f9 0x326655c870b15a1)))))) (q (q (q (q (q (w 0x326e53e870f1571 0x3276385871514e1 0x327e541870f14d5 0x3286417882915a5) (w 0x328e55b870b159d 0x32964fb870f13fd 0x329e55b870f14f5 0x11ac1a58355183d)) (q (w 0xd941d64c1f88e2 0x32ae01a83969953 0xb8c5facbf506ea 0x11c423589790646) (w 0x16fc5ae4cad873e 0x2f6c1d64caf8b82 0x32c608985de97b7 0x1b02659c59309e5))) (q (q (w 0x4043da8395045e 0xe2265ac5df0bb2 0x9ac5af4b419682 0x1f846564cb784ca) (w 0xdd45fa8398995b 0xd541a582e297eb 0xa7402f80de86ab 0x32e6146822f0062)) (q (w 0x1b8a65dc151107d 0x1ab43bb8cbd84d2 0x33063e88606997f 0x3082661c26918bd) (w 0x11b41aa880106ea 0x8a41138296998b 0x173c0c380fe998f 0x4ac0e1837701ff)))) (q (q (q (w 0x24ac51083549993 0x5c4003886a9997 0x66c654839c999b 0x1d345ae4ccf8202) (w 0x56c4244cd18472 0x69c08b810719a7 0x41c0d14cd58352 0x18c4244cd782a2)) (q (w 0x335666b8cd500d2 0x54466cc36f0759 0x63c22583c499b7 0x33763f78373079a) (w 0x26c266fc0250bbd 0x68a670ca270896 0x2e4a671c107029e 0x1ee41d64ce5879a))) (q (q (w 0x33a60ab81a299cf 0x1262431c00710c5 0x33ae35e86bf0472 0x68a676c0390965) (w 0x1b92677c1510206 0x133c2854cf184d2 0x33d6081884699e7 0x3400880131225)) (q (w 0xebc0cf829899ef 0x67e114822b044e 0x1cc67cc48b09e5 0x33f613383ae99f7) (w 0x2b340068011122d 0x29404480de99ff 0x34061e68466814b 0x340e05b80a701a9))))) (q (q (q (q (w 0x3402682c3cd0789 0x5540d34d018896 0x1afc4e24d0780c6 0x32ea684c227045a) (w 0x1cc0d34cbb82b6 0x34360c889169a17 0x2c6a687c1570759 0x43c6694b1b831a)) (q (w 0x334e0d48cef034e 0x20fa0f9c1f303bd 0x22da688c117020e 0x344e1f5844105aa) (w 0x11b268ac6ad04e9 0x1a543014d178846 0x90442388809a33 0x2bce3f38af29a37))) (q (q (w 0x347623c84750bb1 0x26440cf8cdd136d 0x2c140538c6e9a3f 0x2bec03f80b7031a) (w 0x16d40528cc5122e 0x33245688acd1286 0xb2c1688344960b 0x33160aa8b5c98df)) (q (w 0xe541ce837307c9 0x69c02282989993 0x23d444e4d2180c6 0xbb42a083450eb2) (w 0x225447e87589a47 0x349e03482989a4b 0x230c1a28499061a 0x1d6448289031146)))) (q (q (q (w 0x34a617686bb0a8a 0x11b2692c7391a49 0x8bc14c4d2b95f6 0xd14421889a9a5b) (w 0x34c601186c29a5f 0xeaa699c89511b9 0x11ec6754d35886a 0x166446f88bf114a)) (q (w 0x1edc14783aa9a6f 0x180269cc6bd0d86 0x1d6269dc7eb09a2 0xdb469a4d3d85da) (w 0x126442488c49a6b 0xe6269fc4750046 0x263a6a0c373079a 0x273c6698d438cbe))) (q (q (w 0x1d644828a8f14ce 0x34dc39e8cea99a7 0x237c45f88f51a7a 0x183c3024d458b32) (w 0xa4c1d74d478b8e 0x8c0d44d49834e 0x8e403486c31a97 0x35360a8815b107a)) (q (w 0x342467587b71a92 0x148c45f88f51a7a 0x22fe2cc8d4511be 0x351641c889b0689) (w 0x353e23b84751709 0x2bfc47488a118dd 0x8bc5d44c6f8d0e 0x354e35f87bb1aa3)))))))) (q (q (q (q (q (q (q (w 0x1b926aac73d0d7d 0x62448a4d578f6e 0x331457f4d598322 0x119c1e68a2695ff) (w 0xc341d84cc599c2 0xc3c1d54d5b861e 0x8a411382989abb 0x16fc5be85989abf)) (q (w 0x1d442488b689ac3 0x55411c883e9ac7 0x1cc0d38299029e 0x225446b88dd0b32) (w 0x49643181249acb 0x29f456087eb1a8d 0xa6468a86c090c7 0x359e66e89b09a2b))) (q (q (w 0x1b926b4ca271482 0xc3462f4d6b808e 0x56c6a44d6d8626 0x34bc44e836d107a) (w 0x2c144c74d6f868a 0xe72582cad314fa 0x2c144d78d718fc2 0x1a408b81a89ae7)) (q (w 0x6746968d729aeb 0x1ee42ed81010226 0xc341d583b106ca 0x29046ba8d6f061e) (w 0x35a466b8d1d19f6 0x1ab435f4cd78662 0x35e658289b09aef 0x29043da85db0226)))) (q (q (q (w 0xb9c5b486bf0916 0x31ba6bdc33105da 0x148428d852514ae 0x335e6bd89cf19ae) (w 0x176c2ef8491195d 0xf3465a4d7d9a3a 0x212429384911482 0x35d45138d7d020e)) (q (w 0x35fe5658d071a3a 0x176c248810716b9 0x35d46838d1d0bb2 0x360e1e683949b03) (w 0xa546c082d117fd 0x1edc3dc836d1a3a 0x35fc0ab8d49034e 0x34f41478d7685a3))) (q (q (w 0x1a1c3c1851918be 0x15b43704d7f9ada 0x23cc6bf85671b03 0x227444d88f511c6) (w 0x238e3568d6d068a 0x20fc11c84950d81 0x239e34388e718de 0x145c479cd3d1a71)) (q (w 0x56c3db88e708ea 0xc3466d83b10756 0x23d44508345061e 0x228634388e511d2) (w 0x23d46a48d3d1a99 0xd14697889d06da 0x33aa473c5190a46 0x24142648d3d09e2))))) (q (q (q (q (w 0x8e442488c511a2 0x1cc6944c6f852a 0x353635f86c10532 0xeac0ad87b718de) (w 0xc3c1868cdb0762 0x31bc29288e698df 0x238c45085230a32 0x6a42788d3e9143)) (q (w 0x20f411c80690d86 0x352469e815b02a2 0x34bc44e836d11ea 0x241447948e3868a) (w 0x6a427888491a7e 0x353466d82950472 0xec41d5815b0f6e 0x159c471830f061a))) (q (q (w 0x228428a851d0a42 0x1262450c9cf1ad2 0x23140d488e380e6 0x352a473c849024a) (w 0x76c47348f380d2 0x23d647985190c5e 0x1a1c0ed851511cd 0x23b443688f50382)) (q (w 0x5444798849107e 0x1b0c3db847b1a92 0xba46b48d210d7e 0xb2417682eb05ce) (w 0x273c1bf8cd71142 0x69c071884885d7 0x228614a82390352 0x1b0c14c88f311c5)))) (q (q (q (w 0x228c1a2830d1142 0x349446b85271182 0x239e6c18a2691c7 0x8bc14a81a90202) (w 0x31be3f08d4091eb 0x68c0808a2715a6 0x1a424a8d1499af 0x227444d883d110a)) (q (w 0x218c5474495868a 0x35b414c807310c7 0x5340a78495061a 0x341c47188f519ae) (w 0x96224acacb139e 0x1f846378397006a 0x289c1b983cd15a6 0x2904533849505ca))) (q (q (w 0x34a435f4495851a 0x1edc03982950d82 0x12540ab8d49034e 0xbac337867705a2) (w 0x19ac4e7869d0d3e 0x20c441a882d104e 0xbae0228d6a85a3 0x146424ac0a3019d)) (q (w 0x1252471c687016a 0x216447185150ade 0x335441f88ed10aa 0x6a46ba8d1d0226) (w 0x1b40d3815102b6 0x7c05a80ce892b 0x2394474883d108a 0x13242788862908b)))))) (q (q (q (q (q (w 0x240448588d11afe 0x2114335883f1092 0x217448248e3866a 0x1b0c0678759016a) (w 0x238c11c8023003e 0xcec42286870a32 0x334c35e4845866a 0x11d423d851714c6)) (q (w 0x13c4661886291c7 0x238c42285670ada 0x5340ad8151092a 0x273c6b481a70352) (w 0xcd419d806d0cd6 0x33c2a48b68892b 0x7a40a78aff0922 0x152603681a71aea))) (q (q (w 0x7c092809f15fd 0x6a40f4814f019e 0x299c2a48d07034e 0x1b44e7837f1596) (w 0x55c0d3401f892a 0x19bc33b801e813f 0x1a7c34e82d1092a 0x209c41688351062)) (q (w 0x33e6b38a26803f 0x35ec08b81071a89 0x2a3c6a18ad283d3 0x176c1498bbc85a3) (w 0x11045ed4495834a 0xd1416482ed05ce 0x15266ad88b5113e 0xb42337cd110929)))) (q (q (q (w 0x22c444d42d1842a 0xb9c1b683450882 0x99c1d88299075e 0x152424a866f0342) (w 0xd120d0cd1d1ab6 0x1afc173828f1aba 0x20fc44f89011a7a 0x1ee43da84970922)) (q (w 0x56c0a885db0bbe 0xb4468e81a10336 0x1afa0cfc21b033e 0x356c14a87b71a46) (w 0x1afa0d0c1a71a92 0xa543da853f1a7a 0xb460d485db0bbe 0x8bc2ec848b1ae5))) (q (q (w 0xeac14c83650f72 0x29040f4830f061a 0x44c0808d1d0662 0x335448282d1033a) (w 0x7a60d0815b1a3a 0x34f224ac53f0931 0x125436185498a82 0x20fc4248901118a)) (q (w 0x147428b88be8cdf 0x1cc03482950cde 0x1a764168ad28cef 0x2ea41d54845904e) (w 0x20fc44f8345061e 0x8bc173828f0472 0x2b3469589b09137 0x1cf46b782e51163))))) (q (q (q (q (w 0x348c36186bf11e6 0x1f8444d8299061a 0x209c1988a4115a6 0x20b40d0815102b6) (w 0x226e0d48101106a 0x147428b8d4f117d 0x56c0f486771136 0x209c0cf81a102a2)) (q (w 0x34220f4c835105a 0x7a4166c2cd1a46 0x354a0f4c82d106a 0x1f8446b88930ff6) (w 0x19de35c8ad31596 0x226e39284d11889 0x22fe5688a7d1582 0x1afc12f88f38d56))) (q (q (w 0x19de6af86770532 0x19da47ac3f30881 0x1e0c5b48cc30bae 0x20fc482890f1a7a) (w 0x357c6ba8d1d19aa 0x4040d3815102b6 0x1ab435e45d78352 0x224c1f886328cef)) (q (w 0x1ed439e883f0a4e 0x1af411c88a10f5e 0x238c66986c31a72 0x5442eb8d3f15a6) (w 0x69c0d48d5f02b6 0xcd42ca858d0b22 0x1a840f4806d0676 0x20b441a8d69033e)))) (q (q (q (w 0x20fc480419f904e 0x341c0d182d1029e 0x7ba0f4cd1d1aea 0x147c2b2843f037e) (w 0x122c1a285990592 0xb466918b690a7e 0x6fc28f85191ac1 0xb3c187831103de)) (q (w 0x21b444f88e105a2 0x41c089883f116a 0x34746ba8d0703d2 0x19bc23d86be837f) (w 0x53c0398069052a 0x7a668381a30352 0x9d4168c0730531 0xd141738d770cde))) (q (q (w 0x20fc41e889f110e 0x8e4698443f9a46 0x14fc3198d648b1b 0x1afc36187af0e7a) (w 0x7b414a82930aca 0x3a4072814f034e 0x7a42c68d07087e 0x353c69b40e59a46)) (q (w 0x147452b85170a46 0x349a072cd2301ca 0x23f448288391142 0x360c6b88a3e81d3) (w 0xa641178a2706e6 0x15240f48101033a 0x299c0f8814f01d2 0x394187830d0622))))))) (q (q (q (q (q (q (w 0x341c35082cd037e 0x1f845c940e58416 0x6fe56980e9879a 0x7a628f85190b31) (w 0x29020dfc1bf1481 0x7b61b983c7079a 0x7b40f8c25f0531 0x69c0a681bf045e)) (q (w 0x1b41058a270fde 0x1b40d040e581ca 0x3940ab81a70d42 0x209c00f819f0416) (w 0x7e4188835105a 0x2a32072c76515f5 0x1344375419f8fce 0x6fe35682ea8343))) (q (q (w 0x13440f6c5b50a19 0x29f456089430e4a 0x1cc27842cd95a2 0x10fe39c8d548623) (w 0x11f228bc3731a09 0x1654279451d8072 0x15264138ab88a47 0x176a2b2c0210531)) (q (w 0x260a076c10701da 0x44483458d8226 0x15222ebc00d0026 0x1a414e401f803e) (w 0x183c587466f8472 0xa441d7489f8b8e 0x67e3f0819e9143 0x245245ac7ef0a2d)))) (q (q (q (w 0x209c52048e38282 0x2bfe08081a894af 0x2a3a5d4c82714f9 0x2e448a4bbd904e) (w 0x2b241ba837705c6 0x55c05b89ae8173 0x40409581a3122a 0x37c05380b9073a)) (q (w 0xd840528cb901ba 0x2b3c4c689410b6a 0xb8a053c06d00be 0x2840ed40b9869a) (w 0x311651d8cf697b7 0x2da265cc83514ad 0x28fa669c53f0a82 0xb3266ac835105a))) (q (q (w 0x350c5474cd79986 0x16240248b5c99ef 0x13bc2df85c119a6 0x1cc14d85d919f6) (w 0xd8456845898916 0x1ce42c44cd39286 0x16262458b691a3a 0x341639c873d0d79)) (q (w 0x2902683c157075d 0x29c53d4d09906a 0x29e067819f19ee 0x1edc1d7814d10c5) (w 0xa5c119875919d6 0x76a431c8fd117a 0xb2417b82f90382 0x218c14886c30eb2))))) (q (q (q (q (w 0x20e441f88fd10da 0x330c031806919de 0x145428f856d0932 0x33bc41c88bd0cd6) (w 0x218a688c06900c6 0xbe40ed486398ce 0xa44361875905ee 0x1464317849910c6)) (q (w 0x23f468884c50d0e 0x20e446488e5117a 0x29c5338cef107a 0x1a433589cf019e) (w 0xd8423440cf80c6 0xf3466e8ad11246 0x702317ca2719c2 0xeac0ce81d907e2))) (q (q (w 0x33ac0ecc7b7075e 0xa5c11980a10eb2 0x147c28a806d00d2 0x218e47986c08d0f) (w 0x330c343825f0522 0x21b447e88530ac6 0x20e445e8495107e 0x1a4663806319de)) (q (w 0x1af414881d88d0f 0x7a42a085430d86 0x21b424a86870b32 0x20e441f88df117a) (w 0x1a840538cef107a 0x33c3178cc714ce 0x29e034806300da 0x337456889ab1809)))) (q (q (q (w 0x22fa067ca27079a 0x97c134839d0fae 0xa7414d8101045e 0x29c06781d98352) (w 0x20b40cf88271972 0x96416b8c30814f 0x3504067cbf5006a 0x67c51383cd19ca)) (q (w 0xa5c6a88d0683d3 0xa441348862892b 0x17ac242849504be 0x29f454785c70c1e) (w 0x69c0d18101033e 0x29c65c81e902ae 0x29e4168827051a 0x2b0432484d719fd))) (q (q (w 0x33fa0f4c60b151e 0x7a431a89b10d2a 0x1f641bb880f0aae 0x2b4c1ce87cd0fa6) (w 0x534080822f04d2 0x69c0d4829d0536 0x67e039819f1ad2 0x7a65698aff18dd)) (q (w 0x67c0f4809f144d 0x209c05380731972 0x7c4188835105a 0x3a40678c6e814f) (w 0x289c1e68ad30fc2 0x121466b40cf851a 0x44c3d485df0eea 0x22c46bc85b50eca)))))) (q (q (q (q (q (w 0x17c0368cd31286 0x7645688a7d15a6 0x12d20cfcad30fc2 0xb3433085b5014a) (w 0x2b444c78cd31286 0x1f8424a826914fa 0x44c02f806d15a6 0x55c0d181a70202)) (q (w 0x35d46638589033e 0x32e44168827019e 0x7c41880a70baa 0x29410e8a56814b) (w 0x334c2c48b04814f 0x19bc5698cf71362 0x7c418882d1a3e 0x29410d820b042a))) (q (q (w 0x169406d401f814e 0x209c00f40a5817e 0x29e009847e803f 0x1eb200fc01f0a91) (w 0x1522067c46d01ca 0x225a00fc01f0e22 0x1bb2072c3330672 0x246a0cfc7890506)) (q (w 0x2a64009800d0022 0xf34224846883b3 0xb364138a9e83d3 0x1f9c596401f803e) (w 0x134c0c88606892b 0x74c31945438fde 0x16662df85d88b13 0x1b02317c48f09dd)))) (q (q (q (w 0x4fc6a046878d5a 0x9a414c48538fce 0x23ce1b0846c90c7 0x33e1b085b5019d) (w 0x1bf466185690dc9 0x34ea52bc2690d5a 0x144257fc60f0b8e 0x12ca582c72509a2)) (q (w 0x4bc618c5eb0aa2 0x20044074cd78016 0xb8c3b2880e99d7 0x33de008851c99df) (w 0x33fe566801319fd 0xf1a05cc3570171 0x1f5437841f183e2 0x134c0534d118c16))) (q (q (w 0x4448c40a78996 0x11fa68acac50026 0x171c5794d1f825e 0x348e25185129a43) (w 0x1bc4375832d0511 0x1ace3a286b29a4f 0xb6288802d0a11 0x17aa694c4b50a11)) (q (w 0x32ac1cc4d2b825e 0x180c0a683b09957 0x134c0c886029a63 0x34e62e784809a6f) (w 0x13226a2c5e90739 0x1bc29144c991a2 0x12243a886bc8a47 0x352e68e8a449a93))))) (q (q (q (q (w 0x240a6a6c5530965 0x9b41d54d4f9186 0x9bc1d74d538852 0x224c4238cbb1aab) (w 0x157c3704d61912e 0x9c06d45638ac6 0x55c5dc4d6581ba 0x125c08b85de9773)) (q (w 0x37401380ae9acf 0x1674354402781b6 0x2ba6b5c6911ad3 0xbfc017855903ba) (w 0x1392017c0d701ba 0x31940a440d78af2 0xbfe41289ea83bb 0x35be04681370371))) (q (q (w 0x27ba1cfc7e1073d 0x3c04c4d719052 0x11aa6b9c1b70292 0xbfc4f74d758896) (w 0x35e640f89ec85ff 0x2c426bdc48b09dd 0x1eb2588c61502fa 0x209c4f74d7f8ebe)) (q (w 0x278c38589ea9b0b 0x60c59f86069b0f 0x36260418480967f 0x181c302857909c1) (w 0x1de425d86e09b17 0x36360b48ad88ef3 0x363e4ed870513c9 0x36460d9804d0371)))) (q (q (q (w 0x1b52635c4a718d5 0x22f424d4c3f987e 0x1f9c1cc4d939072 0x365e5fd8ad49b2b) (w 0x36663b082510da1 0x1b426cdc71513d5 0x171c3034d9d8d62 0x4ae09588fe9b3f)) (q (w 0xa2a658c48b1961 0x21f446b4da180ae 0x36961aa84669b47 0xa2a6d3c68315b1) (w 0x16c43d64da98642 0x36b60c88d9e9b57 0x4aa6d7c48b0bbd 0x16c4354412b827a))) (q (q (w 0xeaa6d9c6131b63 0x17d26dac2290456 0xf645904db782be 0x11ac1fd8b389b73) (w 0xddc28e4dbb88e2 0x68a6dec3950732 0x11dc6db4dbf8222 0x209c5334dc188f2)) (q (w 0x11e408c85dc9b87 0x370c5264dc588ea 0x28a44148a669b87 0x11e423b8af09b8f) (w 0x372626686ea95e3 0x11ca0d0c7eb0341 0x1684239c013001a 0x1aa42bb81fc9b97))))))))) (q (q (q (q (q (q (q (q (w 0x373e1ed846a9b9b 0x35a26ddcdbb0729 0x47c1c44d698d1a 0x2f763f28bdc9ba3) (w 0x9526e9c7eb0c0d 0x1fac5874dd5860a 0x372e2d58dca961f 0x375e12583d90729)) (q (w 0x143a6ecc4a50bd5 0x36dc5244ddb8c1e 0xb46944ddd8c1a 0x377e4128a669a53) (w 0x2b401d4de194be 0x2b62d186a88077 0x378e30285790c0d 0x17aa6f2c3671a1d))) (q (q (w 0x29646e54de78aa2 0x37a6211846e9b97 0x18126f5c43b1bc9 0x180a6f6c60100b2) (w 0x37be0c684d989b2 0x181a6f8c75d0da1 0x1bc0d34df380ae 0x2041ef82c29beb)) (q (w 0x37663f18dd89bef 0x2c6a6fcc3db073d 0xd9c1c44dfb8d1e 0x6c41ed81489bfb) (w 0xd743d64dff836e 0x11dc6ee8d4a9c03 0x2c82507ca0f08f2 0x186c6a54ddd87be)))) (q (q (q (w 0x372a507ca0f12a6 0x442394dcb8022 0x380e3ae8cea88e7 0x15342d08a591b95) (w 0x292460684729b97 0x372c354866b0be2 0x11dc6a586430c9e 0x11ce507847914b2)) (q (w 0x2972507c18109b1 0x4040d84a5d811a 0x11ce2398de09a97 0x1b526e5c5cb1bb1) (w 0x1f746164de18d62 0x38162668508985b 0x1bca703c43b0759 0x2eaa704c7eb09a2))) (q (q (w 0x108c0fc4e0b85fa 0x383e2e78b0e9c1b 0x1e92239c4731b85 0x14226e1c7ad0aea) (w 0x132c2cf872b094a 0x384e3c587a49c23 0x180c04185730a15 0x5341d74e158302)) (q (w 0x386612f829a9c2f 0x181270dc3d51b8d 0x1f543674e1d8b9a 0x1b546ea86ce9c3f) (w 0x11ca6eac7c30faa 0x16c42894e1b9c36 0x11cc52c8c049c43 0x386c6ef8a5f1b8e))))) (q (q (q (q (w 0x377e0948dca94bf 0x5fc70dc083036d 0x11e423b85f49c47 0x389e3f783ca9c4b) (w 0x1e0a714c3d51809 0x97c3724e2b8632 0x38be13f83c69c5b 0x38c609d87e70735)) (q (w 0x1fbc0278051167d 0xdcc3f2839a967f 0x38d604a81b69c67 0x7242014e378c3e) (w 0x38ee1e783989c73 0xf341b981010731 0x2242854e3d88e6 0x390606c83ae9c7f))) (q (q (w 0x4400680131221 0x137469c4e439512 0x34e63f586030c0a 0xebc21280e316bd) (w 0x1e426a9c3ab1aa6 0xdd41cb4e45864e 0x21a2724c24b1c8f 0xd241614869868e)) (q (w 0x1fb41e14e4b84f6 0x15ec02884e49c9b 0x12d2727c5090a26 0x137a2f4c0370bd2) (w 0x394637686ef0fd6 0x2db244fc7eb113d 0x10e45944b6d8fda 0xe412a4e53886a)))) (q (q (q (w 0x395e3588b329cab 0x21223bcc7010ef1 0x255272cc10d0242 0x259400680110026) (w 0xfee1fd81ce9cb7 0x39762ce85a70021 0x397e38287151579 0x57c730c0d90759)) (q (w 0x2b140068d149cc7 0x39961008dbe9a2b 0xe7a733c3fb03ed 0x18740dc4e69824e) (w 0x2443104e6b812a 0x1b5a736c1af0366 0x1c8c72b476d8eda 0x1f043e7880e9caf))) (q (q (w 0x5ac67e823e9cdf 0x225c449884710fa 0xebc02485f49ce3 0x157c2634e7382d6) (w 0x8a425e86e49ceb 0x8a41684e77845a 0x64459542d1844e 0x34863078d209657)) (q (w 0x273a73cc48b0d81 0x209c4e74e7b903e 0x39fe41489ce9cfb 0x209c4e14e819372) (w 0x49c09b88ea9d07 0x3a1e73d89cc9d0b 0x2ff2744c61d15e5 0x20cc4dc4bfd8506)))))) (q (q (q (q (q (w 0x3a362db80dc9d17 0x3a3e4dc8c051395 0x3a3a748c06d0351 0x27244e78829104a) (w 0x3a4e59f81b69d1f 0x39fc4dc83cd1d1d 0xff461683629d1f 0xb8c040807b17ea)) (q (w 0x25e419181811bfe 0x3a1409d8133026e 0xe7c2388e6908d6 0x3a043f089c907b6) (w 0x1c5c1a08cc69cd3 0x92c3ae8d9c9d03 0x1c3c38289c5138e 0x273a74ac6f70fc2))) (q (q (w 0x8ac1148b5396a6 0x53402f81b69d2f 0x8a44d983af1abe 0x3a3c4db8e998456) (w 0x3a760a681b69d37 0x3a7e1158229075d 0x11c41588e4710d1 0x3a6c74587e11392)) (q (w 0x271a745c6f71396 0x1cc439389bd1cee 0x1bdc7458e990dee 0x3a3c4db8e691382) (w 0x20474281b29cd3 0x26da73bc14d1d3a 0x3a6c73b8e8f1d3e 0x19543b7880e9cef)))) (q (q (q (w 0x3a667428dbc9d17 0x16c404a8a530a26 0x1c2c4de89c71396 0x39a43f0870f0df2) (w 0x30f43684e9b9cee 0x3a7612587e10eba 0xb0436a82811d31 0x26f44e380950d62)) (q (w 0x3a744e587150dfe 0x1f8474d89c50496 0x1b3a160ce771cd2 0x294c3ae8e851b7a) (w 0x271c4e289cb0d62 0x1c1c3888717137a 0x39dc16089b30e36 0x23aa160c7e11cd2))) (q (q (w 0x23ae00680110026 0x1aa42c085590c6a 0x24942db8e8d01be 0x272c02f8331067e) (w 0x27247408d5f198e 0x1e2470182e29cd3 0x1d7436887a304a2 0x271c4e285b10d62)) (q (w 0x1c1c38889cb137a 0x39a437b87170e36 0xf741ed89b31372 0xb063f089c90582) (w 0x8a41ed8b531371 0x2d4e74789b70456 0x2dc7408e8d1395 0x24942378e851372))))) (q (q (q (q (w 0x17c0388331035e 0x36d46af8cc70846 0x3a7c0a681691322 0x249674789b70e36) (w 0x357e38a8e951395 0x36e41fe8e49182d 0x26e4238886908d6 0x272449289b31d2e)) (q (w 0x26f43f08e8f136e 0xb0430a89c10c3e 0x1c6c4d942c196a6 0x1b944e349259abe) (w 0x1a3c30184b709a2 0x55c4e089910c26 0x8a474f814d02be 0x26dc1608949045a))) (q (q (w 0xf64235422d9d1e 0x36d416884231366 0x8b44de8e8f136e 0x39fc4dc82c11292) (w 0x21a413d82bc845b 0xf641258e4905c6 0x1c5c37f89b3138e 0x27243ae876b1396)) (q (w 0x36aa160c6f70fc2 0x26cc38b89cb069a 0x1b44128824b05c6 0xb0440787cf1002) (w 0x39fc4dc87e11392 0x8b449289bd0dee 0x26cc6dc89ca8583 0xb044e287110e16)))) (q (q (q (w 0x8b673f89b9045a 0x3762160c2511755 0x270a168c5c70c1e 0x8b611689259cfa) (w 0x12c24c8c2430579 0x16f43dd49bd8aa6 0x8b61168e8696a7 0x305e1ec87e51c91)) (q (w 0x137a6afc2110351 0x6ba724c6ed0af6 0xb0a734c17f0102 0x11b273bc35d0e4e) (w 0x39245994e7d8662 0x39fe12282c49c93 0x3a061168baf1369 0x1d743588bb30d9d))) (q (q (w 0x27144e589c70fba 0x1bdc38887170e0e 0x26dc2118db4938b 0x26e423883d508da) (w 0x331c1c3833108ba 0x39ec4e68227138a 0x16f411689b50456 0x2d9a4e2ce811292)) (q (w 0xf5c4dc89b708b2 0x8b44da822907be 0x116423589b88453 0x2dd443444598846) (w 0x270a4e3c9c908e2 0x271c4dc88350cb2 0x8a422c8db5136e 0xe1c1c5811f12de))))))) (q (q (q (q (q (q (w 0x39ec4e682270456 0x27144d9822d136a 0x2f5a113ce811292 0x25431042298c3e) (w 0x11aa115c1b3035e 0x2540d8445987be 0x26ce3fb87ba92df 0x89c4dbc651137d)) (q (w 0x89e7418e7b139a 0x273a4dcc7ed17f9 0x22c0dc4227844e 0x272447549bf87be) (w 0x270e0bb8e0e91d7 0x27164e58825139d 0x1e943d685750f25 0x272601c84b0938f))) (q (q (w 0x272e3b185ab0f59 0x2c3a5bac33108e1 0x16dc3544bd78c2e 0x195432288ea97fb) (w 0x249430a89c5181a 0x26da113c2271382 0x249411689b5175e 0x207c4e682271292)) (q (w 0x297c4a94227939e 0x236e23d88da845b 0x2352469c47b11a5 0x11ec35748d588f6) (w 0x236623d88d88d5f 0x8b22f4c5510bd1 0x184c6fd48eb9b82 0x25266e2822c924b)))) (q (q (q (w 0x270a4a9c61d1bbd 0x186452d49b58c2e 0x270630f8a52936f 0x317a4e1c6f918cd) (w 0x1be40df49c58df2 0x27363f28b9a837f 0x36b24e7c7dd1c05 0x187c52e4a538fde)) (q (w 0x29763f78b2a94b7 0x384252fc7271c95 0xf5c7344b2b8c1e 0x2ebe3818cbe9737) (w 0x335a633c6f91aed 0xf346024cbf8fce 0x335e3898cfa998f 0x1a1a677c7e119dd))) (q (q (w 0x2c0a54cfb8dfa 0x1f243794147828e 0x1bf4661414b8dde 0x1bce2e58cbe8ddf) (w 0x32fe3838711155d 0x1b02661c24301d1 0x33d26d6c6ad046e 0x33da087c227021e)) (q (w 0x30ac6c74cf58026 0x2fc45ad895699ef 0x363e37c8dac96b7 0xfac07182eb16bd) (w 0xa5c1c58387061e 0x9a41b38b67075e 0xba41c34b5f844e 0x9a41b38b5f052e))))) (q (q (q (q (w 0x2d7c00c838a96bf 0x2d7e1d0847306ce 0x1bf414c86ef0e76 0xe2a6dac6ad04d2) (w 0x18c14c4dc1847a 0x89c6c94dc584d6 0x1d941ac87ac9b27 0x377e32c897686b3)) (q (w 0x17d26fdc5511391 0x380e25e85c502a6 0x383e1f583ed0755 0xc3c5cecb9d0dc5) (w 0x1b2c2594e118626 0x1b82725cde70072 0x1bbc4f046e1897a 0x692734ca191546))) (q (q (w 0x207c5684e7b82be 0x2a82740cc51159e 0x2acc2eb45498a92 0x3a0e02082708baf) (w 0x245a742c1530be5 0x27ba743c18102ee 0x20c45684e8d8e22 0x54c2608b5c9d1f)) (q (w 0x2d761138ad90be2 0x3a5645288e50d09 0x17d274bca671596 0x1d3435e4e99897a) (w 0x347a244c7b50912 0x364c2ec4d1f8282 0x58c1b783ae9d37 0x20e442f81229d3b)))) (q (q (q (w 0x1584278485f844e 0x90274fc4b91602 0x41c68d4ea185ce 0x69417381170232) (w 0x89c039829b0532 0x5dc09381b29a37 0x3a960af8e409d47 0x6e2753c13b1b29)) (q (w 0x207c67f4ea98c36 0x3ab61ae8e809d57 0x3a3a757c82d1591 0x19d454f4eb1903e) (w 0x19cc4d846798cf2 0x2b3a33cc6791342 0x2b12758ceb11062 0x3ad61ae8eb39062))) (q (q (w 0x327455a870f14f1 0x3ade40f89b0993b 0x11c275cc82715a5 0xb8a75dc3db068e) (w 0xe641ba8ebb1d66 0x4ec1ca82430fce 0x20b46174ebb87b6 0x36e475d4c2f8e82)) (q (w 0xdd443484709d77 0xf6c09d87e70732 0x2ab275dcebb154e 0x3afe5558ebd903e) (w 0x2aaa760c8251551 0x4c4974ec3903e 0x3b1649e8011001a 0x57c0b1816b10bd)))))) (q (q (q (q (q (w 0x112c1e983c09d8f 0x38ee1b98e3a9d93 0x1bce0978bdd0de5 0x2f7602680510c05) (w 0x2c34781871a71 0x15143a78b289d97 0x1d3e11386c10d7e 0x2fae3f584d117d5)) (q (w 0x3b3621d81690761 0x17ca71fc4a71c7d 0x131a767c1590cfa 0x45c4248ed191a2) (w 0x338c0d381a30086 0x124c2ee4ce3844e 0x2324452883d022e 0xec466d8049098e))) (q (q (w 0x19f46db8ce303c6 0x89c0ac85bd15b2 0x19ec33f8b288927 0x168c0064ce3844e) (w 0x89c65b4ed38b5a 0x33461138cd0996f 0x20e25ffc22717fd 0x89c0034839844e)) (q (w 0x20f6113883c800f 0x2122657c227195d 0x89c41f4849844e 0x211e1138846907f) (w 0x226244bc227112d 0x89c4494899844e 0x210e11388429127 0xb52447c227111d)))) (q (q (q (w 0x89c6be42d5844e 0x33361138ccc9afb 0x392594c2271651 0x89c69740e5844e) (w 0x49611381249a5f 0x344a69fc2271a7d 0x89c65d4d13844e 0x35861138d609977)) (q (w 0x394a6a9c2271aa5 0x89c72c4e53844e 0x89e1138e709cb3 0x39c6423888b04e5) (w 0x225a76ac6350d2d 0x20fc4854ed7908e 0x9fc39186ec9db3 0x8dc4ef4edb8d62))) (q (q (w 0x15143ac4edd9526 0x8dc3568dad0d7e 0xf1c13b82e29dbf 0x3b863e387d31002) (w 0x3b8e18282fd0f4d 0x1dc772c8391099 0x8fc423888080ef 0x340088a109dcf)) (q (w 0x149a774caa70026 0x1edc3714eeb9092 0x9a4777c3af1ddb 0x1fbc0c486049de3) (w 0x1d743d64ef38b9e 0x203c3ff86649deb 0x3be611b838a9def 0x3bee161802b0579))))) (q (q (q (q (w 0x25b6103821112d9 0x3bf608c811112f9 0x1ca43764eff8712 0xf12780c7d70f9a) (w 0x1f643e5818307aa 0x34e427086029e07 0xc06180846c9e0b 0x23526b7c3db1add)) (q (w 0x3c1e25e84bf1cb2 0x68a0b6c83d02d9 0x8261048f0982b2 0x1bc25c9c3cf1725) (w 0x3c2e3f5828109ba 0x3c3641a86591551 0x235a787c0e310bd 0x3742788c6710cda))) (q (q (w 0x20ac51f4f138822 0x121c7754f159066 0x176408e810b1e2f 0x12fc25c85bd18e6) (w 0x38be3f68e2e9e33 0x3c6e3e787d70805 0xd9c78ec15f0759 0x262408f85de9e3f)) (q (w 0x3c8e2458f218cb2 0xd84792c82b1589 0xa74038893d1e4f 0x2b2411b870f0662) (w 0x3c845644f299e46 0x27a41ae8ac51056 0x2a62790c48b1e52 0x1d0c39481a118e6)))) (q (q (q (w 0x8dc5c14f298e8a 0x3cb679489e91e57 0x27a2797c2890de9 0x1c44798cac506ba) (w 0x203c62a4f338e16 0x77a79bc7bd1e6b 0x22ec04880f70156 0x4c46c881b90366)) (q (w 0x46408f89651312 0x24629782db0202 0x11947908a771e5a 0x119404885da9e43) (w 0x1d0c2d887a29e73 0x16f479c4f3b8e82 0x1d0c39081a11532 0x3ce67908ab30e8a))) (q (q (w 0x1d043a387dd101d 0x1d0c70c86ec9e7b 0x27243684f3f8e8a 0x3cfc3de89c98d9e) (w 0xd744f4871b00e2 0xcc47628f250e3e 0x1d0429c85350a5e 0x3ce453b85d50e8a)) (q (w 0x3c845598f3d1592 0x1d0429789c89e73 0x3c9c79c49c98e8a 0x3c845598f3d1592) (w 0x1c7c67c85d69e43 0x16e42ca80710f46 0x27a475983611d8a 0x14d477487410e86)))))))) (q (q (q (q (q (q (q (w 0x3ad453b85390a5e 0x14e429785351dd2 0x1c6c38a8f308b73 0x16e653b85b919f3) (w 0x3aba759c7ed1db5 0x2447968ab31e7a 0x14bc7908ee90b72 0x3abe23285390a6a)) (q (w 0x3ad649e83611589 0x1d043a387df101d 0x3c9e4168ee89e43 0x315279cc05109bd) (w 0x3abc5448f419e42 0xa7c27b86d29d5f 0x1d043a186ed0dd6 0x13dc0a54f438e8a))) (q (q (w 0x1ef436886cf053e 0x1d143a087431e86 0x1b3c3de86ea9e87 0x2b143d1850109f6) (w 0x29dc7a189e90e2e 0x1bdc7998ab319f2 0x13ee3a287410e86 0x8bc11b86d31565)) (q (w 0x1bac12f84f7052e 0x1d143a087430dda 0x3cce3a087471e6e 0xefc08081af12c9) (w 0x2a2437a8f2d0232 0x2b2440787df0f7a 0x141c2eb8ac51056 0x3ccc390872509fa)))) (q (q (q (w 0x14bc3a1874713d2 0x1d143a085390a6a 0xd9c0a683b2877f 0xa9c4b28a21035e) (w 0x464080825f04fe 0x1ef45448f290dda 0x1d043a3880f0fbe 0xa9e3a187450e52)) (q (w 0xa9c27ec82b1591 0xcc41df835d158a 0x3abc27d84650846 0xefe4128acc854f) (w 0x3ca61ae8507958a 0x2a242eb8f230b71 0x1d1c40787df1e7a 0x1d0429c85350a5e))) (q (q (w 0xa722dcc2a714ee 0xd847628f2380e2 0xcc411b882b158a 0x3cb629c85350a5e) (w 0x272403887bd1e7d 0xcc41b0871f1d8a 0x29dc29c85350a5e 0x17547968ab31e4a)) (q (w 0xa9c53b8eaf09f6 0x16e45648f2913d2 0x2acc38f86ec9e5b 0x288411b825f0fda) (w 0x396c78f829d0536 0x1d0c306861b1532 0x1d1429c85350a5e 0x3cfe11b829c9e67))))) (q (q (q (q (w 0x3b140388f331e4d 0x2a244158ac506c2 0x27a42dc8ac91e5a 0x13ec1538a771e52) (w 0x14d429783311d5e 0x30e2153c4230a72 0x36441cc8dbd0fb2 0x1baa27dc7e70276)) (q (w 0x1d143a186ed00b6 0xa1c5fb86f48b73 0x3c92757c7450e86 0x17742458a770e4a) (w 0x1f8408085d71592 0x8bc1cb83950fca 0x27a41d582970f72 0x14bc198825f0552))) (q (q (w 0x1bdc50285390a6a 0x1f8462a42a99442 0x13742e987db1e4b 0x16e475782a90dea) (w 0x14e43a18747001e 0x2a2450284230e8a 0x1f6c07a88ba8553 0x1d143a38cab0732)) (q (w 0xa9c7928a048b73 0x11947a082a90b72 0x131a153c2a7140a 0xa9a154c8d71196) (w 0xa9e3a087471e6e 0x1d043a387c51e69 0x1f3465542a7854e 0x60c1e345b98f7a)))) (q (q (q (w 0x1d1c3f0880e9d5f 0x31cc5444f258e82 0x3152793c1010276 0x9a41d54f2d9e4a) (w 0x8dc2eb4f3386ce 0x207c5648f3d053a 0x5fc56681b700be 0x14bc3838f331442)) (q (w 0x3cd621185390a6a 0x5340bf8aed1441 0x3cd44f48081036e 0x2aec23284230662) (w 0x3cd67968a05054e 0x2df42ed809114ed 0x25427040918b7a 0x7640bb81b70c0e))) (q (q (w 0x1f0c54485d70122 0x203c3ef8f3d0f7a 0x14e429a852f0e8e 0xd7456284fd0e82) (w 0x3cb450282a708ca 0x314a048cf351176 0x2b341e387bd101e 0x1d043a3817506f6)) (q (w 0x6dc07781b889fb 0x13f47998a209e6f 0x22ec04889e90516 0x119421182df1e6a) (w 0x3cb450282a71576 0x2a247908c528123 0x13f6609814d15b2 0x13f2790c8251589)))))) (q (q (q (q (q (w 0x2b344d58a990d06 0x244609844b0306 0x108c1d644fd88ca 0x2442328c13029a) (w 0x28847968a0506ce 0x3cf4629409189fa 0x3cd64138acc89fb 0x14e429a852f1dd2)) (q (w 0x2b1435387a29e83 0x2b343a08743104a 0x3cc27a1c0911e82 0x3d02798c6ff0e0e) (w 0x13f43994f458c3e 0x2b141ae8acd1e8a 0xefc7a18091054e 0x3cf479585d68123))) (q (q (w 0xa9e29c85350a5e 0x3ad227ec2691759 0x4040d14bad80da 0xa9c79489e89e87) (w 0x3c945448a050232 0x1d043a3880f0fbe 0x14d429c80911cb6 0x29da048cc550a5e)) (q (w 0x14d41b08ec51892 0x1b3c242852f0a72 0x1d043d185870e8a 0x30bc7744c498e86) (w 0x27a43a38c491e76 0x30be29785390a6a 0xa74279822f17e5 0x16545f9c7450e82)))) (q (q (q (w 0x81c0d34c4980e2 0x60c4d58e5b1e8b 0x53425e81d9031e 0x288424283c109de) (w 0x8bc12f82690dae 0x14d4297829d0536 0x1c43a287410a72 0xcc4617872b14ee)) (q (w 0xd8476289e90122 0x3cc429785390a6a 0x12946248a76985f 0x272479d86629893) (w 0x198e79e85390a5e 0x177472d81191409 0x288465783d51a82 0x163c14d826904d6))) (q (q (w 0x5c01b8bf30b16 0x1cac53b84b100e2 0x296439b84850cc6 0x14e429a8ec513d2) (w 0x29da2c7ca890a5e 0x1b5c395822f1e46 0x1d042c786638d9e 0x14d476289e90e8a)) (q (w 0x198a2c7c52f0a72 0x3b143a287410662 0x14bc29c853506c2 0x294c5f688ba8cc7) (w 0x12f451081d90c1a 0xa6c2778269096e 0x1c429c85350a5e 0x12942568aa714ee))))) (q (q (q (q (w 0x163c33184851892 0x3b144f48331185e 0x14bc29c853506c2 0x4640d2458f9e62) (w 0x9a41e18a208cc7 0x1f7462a49c984be 0x60445d458f8b1e 0x141a5f9cf37036e)) (q (w 0x3a92283cab30b1e 0x9a414d458f84d2 0x1fbc1b989c8985f 0x27246178a209393) (w 0xa7414d8237140a 0xd8479049c98dfa 0x27a4566806d127a 0x315611b8b229893))) (q (q (w 0x40409b8a21140a 0x6dc0dc8bf30306 0x17c62489650c2a 0x2a9c4e4850713d2) (w 0x27a404883311e6a 0x14bc29a853903b2 0x46415349c98a0e 0x19447928a89140a)) (q (w 0xa9e56689e918a6 0xa9c5f9c8271dd1 0x14bc29a8539159a 0x28141348b6e854f) (w 0x25941ea83db1442 0x1bf419889c9054e 0xf12153c9e90a0e 0xa6a4e4c3c31b42)))) (q (q (q (w 0x3c8613486fd00da 0x2a243fc836d16a5 0x29dc41f861d1126 0x1b9437d877d0986) (w 0x8e41198e9d18be 0x296439b8269052e 0xe6a5a9c6fd0d5a 0x962791c3731e4e)) (q (w 0x1ef47918f278b72 0x2d4c5108373181e 0x1b6c04882db0662 0x2b344f485070d6a) (w 0x1d2c5d64b53854e 0x1bf41988c67053a 0xf0a3a5c9e90a0e 0x2eb61b985171b42))) (q (q (w 0x303e40f80e91591 0x3c9c0744da1845e 0x2eb46d0874b1592 0x1b6c04882df05b6) (w 0x14e45a98e5b0d6a 0x141c566852f0a6a 0x368640d83b08e97 0x9a42c7815f0dde)) (q (w 0x396c3a58a211e47 0x14e429a852f16a6 0x141c1538acd13d2 0x35bc0bc88ba8e97) (w 0x26ac02f81b71e6e 0x3c844b28ecd185e 0xd8476282690dfa 0x2ebc37d8ac514ee))))))) (q (q (q (q (q (q (w 0x14e429a852f0662 0x1d2c1538acd0a0e 0x1d2e4f48a2104d2 0x2eb42dc8259181d) (w 0x24416f82db0e96 0x2b3428386b50db6 0xe2c2e28d3e8b73 0x17dc06c85f3097a)) (q (w 0x5ec4d5868315b2 0xf040a68c4912ca 0xa5c14e825f04d6 0xcc46c78c670a8a) (w 0xa9c56686fd0122 0x28144f48507046e 0x9a414b40918b72 0x281411b80911442))) (q (q (w 0x141c37e83310b72 0x312472d409193d2 0xa741348a2107aa 0x14bc1988237052e) (w 0x27a437e85390a6a 0x3ad2153c5070122 0x28845648f211042 0xf6c1e68f251cb6)) (q (w 0x2b3404882a7140a 0x14bc19889e90a0e 0x2b22048c5390a6a 0x3ca404842a79e4a) (w 0x97c25b814a8123 0x16e64248ed08a0f 0x36da3a5c0370961 0x3cfa410c3af0f72)))) (q (q (q (w 0x29dc2eb88bb80e2 0x14bc37b87250e3e 0x13c2564c5390a6a 0x33e4038829b0a0e) (w 0x1e8c79d858714ee 0x27a41538a051592 0x2a9c1b0835d1d8a 0x207c4128827158a)) (q (w 0x14bc3a18331159a 0x2aec3a085390a6a 0x395436740918122 0x58c2f945078da2) (w 0x14d602b8c008a5f 0x36da29cc8291599 0x6da564c15f19ce 0x2d4e04a861f02f6))) (q (q (w 0x2eb61eb817b0781 0x177a5d7c14d0345 0xdcc1e14c01870a 0x31262f783b0981f) (w 0xbdc35f4ce79386 0xdac65b4cf985de 0x21244684eb586d2 0x122c6d64ed1898a)) (q (w 0x3c864148a3a9b5b 0x1d26cbc4bd1b2d 0x5ac60c4ee59dca 0x9a46cb4c198986) (w 0x9a46ab83aa9e4b 0x9a4673858e9aaf 0x176c0a68d4a99cf 0xe5a6a5c5bd15b2))))) (q (q (q (q (w 0xa72793c7bd0f9a 0x32dc14b4f2980e6 0x24429c8a3a9e63 0x37ce02d8df28123) (w 0x22663c18899121d 0xe1a79dc05b09c1 0x1542704f3d846e 0x3d1e24585dc80ab)) (q (w 0x180a7a4c09108e1 0x2a644d5868f0c1a 0x3d2e0a6815f02ae 0x26227a6c4231e3d) (w 0x3d2c0d382110ca6 0x12dc5598cd71512 0x259403985870622 0x24f43d286f713d2))) (q (q (w 0x1d043a187a90b6e 0x207c1534f4b8122 0x97c5e18a05054f 0x3d2c51087ed0dea) (w 0x1cc18884b71e82 0x1c9c5598a7713d2 0x2b343a2871f0e4a 0x161c3d286f712ca)) (q (w 0x1d0456287430f52 0xf647a44f4b8122 0xa6411786d69e93 0x27a439982690fca) (w 0x121455d87451e92 0x24f4037858709e6 0x29dc3d286f70b6e 0x1d043a187a90b62)))) (q (q (q (w 0x19446294f498122 0x224a7a7c48b1512 0xcec21a82351976 0x3ccc14c83af1c22) (w 0x1cb44f48269185e 0x28141b38f4f1566 0x296439b84f31e92 0x161c3d286f7159a)) (q (w 0x16dc49e806f1576 0x1d0c3d485b114ee 0x2aca39bc0910e82 0x29dc3d2872d1e9e) (w 0x1d043a187a90b62 0xd412a49e98122 0x18342e386d70bd6 0x1d143a082db0fc6))) (q (q (w 0x1d16225846c85b7 0x4640d482071356 0x27a439982db1512 0x13cc25e84851532) (w 0x28847968a0509e2 0x29dc49e806f0e6e 0x2aec7a085b10b6e 0x1ea437b85871e96)) (q (w 0x2443a087430f4a 0x25945628a3b159a 0x1cde0a881a285b7 0x1d0e08c848b1681) (w 0x1b9249ec48b0b31 0x34cc2cd4965996e 0x8e424b86c09357 0x9ac26189c293d3)))))) (q (q (q (q (q (w 0x288633f852684d7 0x13ca16dc53905b5 0x99c41f453980e6 0x5744244a3b9126) (w 0xf3c1e44a5982a6 0xb6e1df82da8793 0x11ba1dfc05909bd 0x1044104a7787a6)) (q (w 0x29da559c15f0086 0xf542384abb8896 0x2d0616d8091158b 0x11543de87c31621) (w 0x31cc54c846d101e 0x2d0432c8989023e 0xb7c3a386511512 0x2814048874105c2))) (q (q (w 0x3c8462982db054e 0x16dc3d44091954e 0x2460488acc854f 0x24216dc7af0dc5) (w 0xc7437140919e6a 0x2d7c14c42df862a 0x2c1a170c2370d5a 0x48441f47418916)) (q (w 0x2626024829a8e8f 0x2344502c4c70086 0x18c0ce88490bea 0x17c40238f0e9513) (w 0x2a6611685bd15b2 0x20f2553c5670be9 0x2a24464829b04ce 0x41c56c8567140a)))) (q (q (q (w 0x16f40af8db7022e 0x130c2fa48eb91d6 0x1662544ca591092 0x2b3646285270936) (w 0x17621fac3f50c65 0x19644c74b078922 0x2ab44148ca11683 0x44c629c82916bf)) (q (w 0xb4c44887ba9a67 0x15a43c14f218e7e 0x319c1478c5f1386 0x35b4482890f1a7a) (w 0x10fc1488c5e9e5b 0x13046c04f358e76 0x20fc79088d716ba 0x188a5aec5bd000e))) (q (q (w 0x3606287850d0b62 0x2622699cd3318e5 0x296442485f500c6 0x2ab45a08ad29313) (w 0x3c8639e8f209e83 0x34ca7a4c5bd16f9 0x24f42634d33906a 0x149a7a5c8d10a4e)) (q (w 0x1cec7754f4f960e 0x3d4613486ef1d3a 0x45c2b38f490b71 0xcc470c4f49820e) (w 0xf34680844b0782 0x38665128a3f135e 0xfd63d983f506e1 0x29047a9cc6f144d))))) (q (q (q (q (w 0xfd43dd87f71eab 0x3d5e08085bd06fe 0x38643f983f50f75 0x2d74639819d1eae) (w 0x1ab44f48b07108e 0x534699837f0b7a 0x2b640ac815d02a6 0x289c3f6851687eb)) (q (w 0x145a7abcce11582 0x290228bc7ed0896 0x2b027acca3f103e 0x145c4d74f5b8fda) (w 0x145e55f8a25147e 0x145c40f8f571eb1 0xa7418682749eaf 0x39d43504f5d8532))) (q (q (w 0x25d432c8a1916fa 0x6643f08cc901d2 0x66c08981010be2 0x8bc2de8a5911a2) (w 0x45c41e88871eba 0xfd4639819d02a6 0xfd47ab8ad902ba 0x34cc56c814d02b2)) (q (w 0x3a401a814487eb 0x35045134f5798de 0x3d861e6846a9ebf 0x332c7b1c06d0539) (w 0x202c23686bb0662 0x29046708f61144a 0xdc41f683e91eaa 0x18b433d85d90f76)))) (q (q (q (w 0x41c5ae88471d9e 0x27a45838c730202 0xdfc2de86ad04d6 0x6925aec3f51a66) (w 0x19ec7aa4ccb80c6 0x3d8602482989eab 0x3d960ae80630bea 0x17d4443819d1eb9)) (q (w 0x16f47b28f49107a 0x33227b3c107022e 0x6647ac8cc98fc2 0x31cc7b3822f0202) (w 0x3da61fa8b5d1a66 0x196450c8673144d 0x28927b5cc6f12ea 0x8bc4734d839b06))) (q (q (w 0x3dac6c1881f11cf 0x44c7b38101045e 0xfd45ae8f6918e6 0x2d76117839487eb) (w 0xf342ee86c10202 0x11cc23a847b1452 0x22cc767844088f7 0xc7440d852706da)) (q (w 0x2a2458383af107a 0x9a41358ce70dde 0x2b642de8db70ace 0x31cc083811702be) (w 0x338c459844099cf 0x124c1878b07111e 0xec41b6829b0466 0x39cc0318f65097e)))))))))) (q (w 0x31cc6738f4904ce 0x2b642de8db70ace 0x345c1d84ce782be 0x3d2447582670662) (w 0x341451c86ef0916 0x31cc56c8ce70e76 0x11ec1fa815f1b6e 0x1facd330b7a)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,1805979735667294212),(6,1053962173398220933),(8,1053962173398220935),(9,1053962173398220947),(10,702641815212294172),(15,8412530502476195242009),(19,62871669684270893469147278),(22,8560262142083443769477),(23,936830645841281160),(24,125355601207437),(29,4138096883630202113681146359382149),(42,1035941177416278159),(59,178283314408939000453610389508),(72,235),(79,247715573772001288),(82,8892262985418564313228),(83,70730204196258027646017668),(86,1013431976446255249),(92,1085496166010273969),(93,38884340957047103400135936313234882695),(103,626470506293155372630224920721),(107,1035950524204638342),(108,51682885394454),(114,14905446628855839596585),(116,1139516820879220900),(118,46730922090515),(127,7932901679850289528979),(135,14942159953224739758086),(146,207993875794555023565875363844),(149,6678478045741919027240),(152,7969898764533234868357),(163,954862087519273109),(165,1071984270166769830),(182,163424406791147737239764647940),(202,963857191877664901),(207,74357830281905344559374511),(208,8781695141208057897161),(223,56631627014151),(236,981902380337037398),(238,4340960596770880803947945057755282),(244,869295345544593583),(246,72846340826363998915141768),(248,4989928379747691908088833499234312),(249,5866771763604195762316),(260,391848903789715476),(275,1182075622925584638699248678375628351238979588),(276,8301940157860812103828),(277,554661822953447988318941921428),(278,548888),(287,10773348923201055662084),(288,10773348927599370608644),(309,463926292795170823),(312,10846928735012546469894),(313,10847144907794660253702),(314,10847144912193109417990),(339,8892402629996791070865),(340,2150187984958800258232302042628102),(352,9335097462319832539309),(358,14362091606),(360,1031442526463664276),(362,1806001728584532012),(365,554003234286264358),(367,468430992672546863),(368,262474724200294771623815618598),(373,468430992672219143),(383,16107503656),(384,130305081458861),(392,3837283095438648746009),(404,626473528607488226524638052502),(426,1053948428160475281),(428,9335137996364538290321),(440,14905230450026009223186),(458,101167217803412),(463,1139516820946329748),(479,963883583378350231),(480,855785096552431766),(484,9076653868811761819798),(506,448185072943109152667232182297),(507,1270082716897075218),(509,981889732597473426),(543,58830852235300),(556,106115624149145),(569,1491011),(574,108311694327940),(575,109411205955716),(576,116008275722372),(577,124804368744580),(580,4169432590550513066057),(585,17614339965356967173698035830191546393),(586,117110337872019),(588,11953868503918762827780),(589,11953940561512800755716),(590,11953940565911115702276),(599,1026937276964864197),(600,954875284611965060),(601,1026932878649892996),(602,1026937276964839556),(610,12027664488512367419398),(611,12027736546106405347334),(612,15053002578593220976646),(620,8191327264457945694343),(623,963883583378350214),(624,1035941177416278150),(625,1035945575462789254),(626,1035945575865442438),(637,972894629849899161),(638,3800308532600386084889),(643,604186074354943536044875022504),(651,623976489227750945065361915934),(654,108312969494662),(657,3837359656632179695633),(659,15053020595190753755202),(661,112709740839044),(663,423386199232012307),(664,113809252466820),(666,972878685790216327),(667,120406322233476),(668,3837283095438514528281),(669,869295344739147911),(673,7969961829224622252167),(676,15302656100),(689,468430992672694351),(690,3837107435808439205893),(708,36875705896004697385574421),(710,8412417914134711181333),(711,3800452665381587591193),(716,6107603012),(732,252563344724350999821138575364),(745,981902380739747986),(747,1026940575633997924),(756,15302434965),(769,999917878962077846),(772,1013428127551529110),(791,3837377671030823256069),(792,7932955736791659724950),(817,382835107062530056),(823,3837377657284981891077),(827,486445941273698372),(828,117658348167263),(835,468430992873914404),(846,16912466017),(855,213861857525859),(857,15436906723),(868,626473226745188906012245401778),(873,1062977070777794724),(876,1416241616446957777358985134688689933623803908),(880,4058752127208774099017),(887,495452590638030889),(889,65289853472986468395065491),(893,463926292795432998),(923,247715573369307155),(928,3837377677628765970468),(929,3726625148993857298457),(930,106115154444447),(931,119989023840511190087385094),(933,954875284611965077),(935,153825244228829027910474014717492913881124),(939,13429734148748914294828),(940,13429788193594314162220),(941,13429788191944442740780),(948,76473561146694288360972484),(950,73752924623204367514050724),(951,1080994217999302828),(952,1135039063399170220),(953,1135037413527748780),(956,508963389319012425),(959,13503584177088541540430),(960,13503521126143398363182),(961,13503584177088541343790),(962,13503584176538181550126),(967,131957436235950),(968,131957436039342),(969,131407076245678),(1022,14905536733288342437946),(1026,138555311210682),(1040,3210048751038498021398),(1052,1751936540138848260),(1053,571987391796207641),(1054,1769950938648330244),(1055,1787965337157812228),(1056,106115221545127),(1057,1751958533056086060),(1058,2064481),(1059,1823994134176776196),(1060,1842008532686258180),(1061,7748447747163028619411),(1064,3252489),(1065,959372835784401053),(1069,1026943867390058592),(1070,3350799),(1071,163423802254450952530827460612),(1072,3252501),(1073,3837386668332527419400),(1074,3318037),(1075,3186967),(1076,1053948428160475305),(1083,3350817),(1085,3219749),(1086,3252517),(1087,3285285),(1089,3350821),(1090,3186983),(1092,3252519),(1094,3350823),(1095,1769972931565568044),(1096,14757656497436332810258),(1097,1783483730447679532),(1098,14352044320389790793794),(1099,1819512527466643500),(1100,311994743918519647700338982956),(1101,8892371099301170454694),(1103,1040449725718405270),(1104,2029367050631890780169),(1105,3350833),(1106,14499618272979467206722),(1107,14942340130748496445506),(1112,869291496649506846),(1114,7932969250889076744342),(1116,3350847),(1117,31435797881075160949530641),(1119,68312241655845058371174472),(1120,3252549),(1121,3318085),(1123,3187015),(1125,3252551),(1126,3285319),(1127,3318087),(1129,218259904036963),(1130,224307217989731),(1131,14610298737421724516418),(1132,216060880781411),(1133,222108194734179),(1137,76170185763930494244798588),(1139,7121258445356757598245),(1143,15053110685878018850874),(1144,14499708363666732302394),(1145,132504104714385),(1146,96114251792847536963043358),(1147,80273342496875),(1151,756685010740740136),(1155,1026900988382969956),(1158,900800198816596040),(1160,954843394345042004),(1161,864771401797632064),(1162,1134987379439861884),(1163,80273342496894),(1164,1080944183911415920),(1165,963850593599782998),(1170,1013428127148531847),(1171,756683907134595081),(1175,657604719426961424),(1182,55531444805705),(1188,5704802357),(1193,1031441426146336915),(1194,684627416702812184),(1202,144297005627753958997277645950011090026500),(1206,711654505246302225),(1207,7969898756286629200020),(1212,1139511872942645421),(1220,67958890870528956026075907254936289284),(1224,70124486754715918436475046),(1229,711649014467035166),(1237,2271892347914856037619194541916176),(1241,572011034853392434),(1242,1040449724912705683),(1243,8892362091552025682056),(1244,8781695141208258961583),(1245,819735405523927094),(1246,1067469673342738564),(1247,7969862727489610219653),(1248,8892371098750474723463),(1249,56631627399206),(1250,60480052568102),(1251,8892393620598848618670),(1252,609136019573626447386241253544),(1253,9335137996365679403184),(1254,1031425482020004013),(1255,139104396026043),(1260,1035908187637710950),(1268,3837377684775725506565),(1274,810728206269186100),(1282,807168341448865030987638505513),(1287,8191327264457945718919),(1288,1008886589873487968),(1296,1010197459362780703868869771330),(1301,70730683699002957085638806),(1309,17613609726801645310645872814238875652),(1313,4665489063924366747346849066451097),(1315,3984965149811403989012),(1317,3984965149812410720297),(1319,3837377668281373466665),(1321,7969961830873688367239),(1322,125357748199465),(1323,463926292258414633),(1324,15089828501747556081668),(1325,8892362091551219982469),(1326,7932928714643804070023),(1327,8892371076208741654664),(1328,887309742174822532),(1330,391848905400533023),(1332,8560329705973257527462),(1339,869299193969508521),(1348,1012666085185398941849200246788),(1356,232759024658408804971605827588),(1363,427889798859579414),(1369,391843405828792327),(1373,869295345208991903),(1378,106115154444441),(1380,391851654649405465),(1382,8275485591804491821769574339592196),(1386,463922444504809545),(1387,828761848581169285),(1388,51682885672982),(1389,779213455781740692),(1390,69823140833611887920095368),(1391,382838957366747161),(1392,9002880402216092639380),(1393,463922444504735766),(1394,382835107532316694),(1395,869299193029910665),(1396,1071984270166614182),(1397,391843406298685460),(1398,34088551882774),(1399,391847256133115935),(1400,47833252552735),(1401,7969952822025367494789),(1402,270245118056046617),(1403,8744567407048492089396),(1404,833250047998459944),(1405,1053948428495978655),(1406,495453140528439366),(1407,1040453574143418569),(1408,51682885673030),(1409,977365238222078024),(1410,72846304000439192561197192),(1411,55531042127949),(1412,76473561187228334476247236),(1413,833250047998476328),(1414,833201119059836952),(1415,8523368657784919367830),(1416,9076811512392851906713),(1417,833265441161150488),(1418,8006751703237483102272),(1419,977365240235425864),(1420,8006598580850152505374),(1421,8191327264457543114887),(1422,6826006960130593456158),(1423,30239925592079),(1424,132504104665257),(1425,30240126828564),(1426,139104663273524),(1427,689132665060360244),(1428,262470492037476332793191841836),(1429,8892362086054467592393),(1430,1098995419416273043),(1431,1085473625820561577),(1432,828761848849703060),(1433,8560329705973257527465),(1434,468429891147554852),(1435,8560262140434176327816),(1436,1053947328648847525),(1437,7010591510958125162646),(1438,8302007728899599098006),(1439,65289927187904617560219783),(1440,139103321440284),(1441,8523301086745796616327),(1442,8892402627796627202245),(1443,8634089655173444591813),(1444,9335137996364538290345),(1445,968358042658701342),(1446,1139511873076895892),(1447,689133764974985270),(1448,7969898747490334834833),(1449,68009493773203470409785497),(1450,8560320698775009566884),(1451,74357940935341590908985522),(1452,45633759518740),(1453,900803498021822473),(1454,101167217672229),(1455,69275675533340),(1456,5111771407403575510474127448834244),(1457,32989040255012),(1458,2150183033198643116711202311913476),(1459,34088551882790),(1460,486445941139349572),(1461,1098979476430561428),(1462,75566866777478066511241399),(1463,3837377660034230853670),(1464,572004985123282975),(1465,46734747541533),(1466,12953518129),(1467,8412616123095850721344),(1468,623994626362167588914137268428),(1469,833265998501306502),(1470,55531042127945),(1471,810733700538114069),(1472,5704671252),(1473,46732801245204),(1474,3726571104149598183449),(1475,1085498367650693201),(1476,8191210155471250104470),(1477,184665178586136593),(1478,74357940935341591244529842),(1479,8412616116498780954676),(1480,8412616117598292582454),(1481,1098978926540431524),(1482,8634116660276118233255),(1483,382836208453320729),(1484,869299194036560017),(1485,824251650810216583),(1486,4058752127206357917734),(1487,3837251568591855493145),(1488,7379400237759766667285),(1489,7379454324941129851014),(1490,382835108740366361),(1491,3136194219649335025689),(1492,13422567496),(1493,9335097462319832473764),(1494,7010586999661312336025),(1495,83015275585556),(1496,7895855029175781105673),(1497,13221142610),(1498,247715573369208839),(1499,1126004372998119578),(1500,292764214899236889),(1501,30240126844950),(1502,14227873876),(1503,8560320698775009263749),(1504,238708374114467845),(1505,3726571094801937383432),(1506,7674638263315883761806),(1507,3726571094801937383449),(1508,963862685744357416),(1509,75566940623001156706558099),(1510,8523260544995784310824),(1511,9076811516241478590614),(1512,9076897086833086128283),(1513,828746454143238153),(1514,113260906021007),(1515,8523364151435908554902),(1516,9003024536098215329940),(1517,5435873958800129803248704812089348),(1518,999917878961578119),(1519,3837251556495415623705),(1520,1026918033095172228),(1521,4058752127208035762198),(1522,6715317451105014849557),(1523,72846082639502610793832584),(1524,74357239914028594649227462),(1525,8523409192380991725769),(1526,972895730301067411),(1527,3837377677628094578708),(1528,900799093062967305),(1529,1008926177124515967),(1530,9003038031501988372648),(1531,9076694401758298259591),(1532,131957435981998),(1533,468430991665971238),(1534,1085491220154351761),(1535,17282012711237326575327518455906025508),(1536,382843355815911461),(1537,73752444818694071368491141),(1538,1085496166010257591),(1539,1085496166010257567),(1540,1085491220154351823),(1541,1013428677844271263),(1542,1085491219751690447),(1543,9076653869361651949734),(1544,1135024764445753439),(1545,972878684850667653),(1546,1053948428026110097),(1547,1031430430090764457),(1548,3837386685925653004295),(1549,138548666687512),(1550,1139534410984628359),(1551,1053948428026306705),(1552,9224227823600260079773),(1553,7674714824508743729288),(1554,131951596920856),(1555,101167217582213),(1556,16912678936),(1557,126457259827241),(1558,139105000104165),(1559,3837386668332997222408),(1560,604183655912936430039030988932),(1561,138552693219412),(1562,138551887913032),(1563,12214837302),(1564,7969952822025031950489),(1565,58337533813963676439658654),(1566,124806919266468),(1567,604184865318294815096062640276),(1568,968391031027835033),(1569,1067447680156934276),(1570,981897982156210240),(1571,8892371100950437871782),(1572,3505273226209220026406),(1573,131956697014313),(1574,14228103252),(1575,609131788111892360949530804359),(1576,2064497),(1577,6442983452),(1578,454893802491289620),(1579,8855256897381701705751),(1580,8449437547608159715461),(1581,8892402627797768069296),(1582,138551351042112),(1583,495453140528439334),(1584,8523251547150365401238),(1585,131954281275456),(1586,963870386419851397),(1587,59380540940324),(1588,391848905400434719),(1589,7859218307238809895077),(1590,8486403092793753395252),(1591,1139516820879220884),(1592,8633945522391034986655),(1593,5839167508),(1594,12080521268),(1595,73753367372096930460573897),(1596,8302012213254752370740),(1597,12080619572),(1598,138550545735732),(1599,16107601972),(1600,9003074084491283169444),(1601,9076870068535266418886),(1602,73752444949314401467441285),(1603,1966145),(1604,16913399873),(1605,131954817966121),(1606,9297978755151536250903),(1607,132504104665261),(1608,9261364533069014925476),(1609,9298185943824139460677),(1610,122407650373614628820762655),(1611,1026930674659663941),(1612,131956697186409),(1613,125357748371561),(1614,131956697792617),(1615,1026937276695650388),(1616,2064449),(1617,1135039062794535017),(1618,1026930678283706420),(1619,1135032463845720169),(1620,98410451886102),(1621,1098979476296319109),(1622,76473192193778621632389288),(1623,262468981064678267941168398340),(1624,454910296507785241),(1625,4169432588350818648072),(1626,6789217027839052390468),(1627,2150190453584585897409895756611588),(1628,1572961),(1629,14647012062339038109700),(1630,4058752127208773836841),(1631,126459138875433),(1632,9261373529272213880982),(1633,9334921796642577686697),(1634,7121258460749920387102),(1635,1085496166010249397),(1636,76471642455593502305878164),(1637,184661330094096391),(1638,212945636025492529259076435972),(1639,604169449115414445713342537749),(1640,153825742729892264042935279349066809622534),(1641,869292043318198288),(1642,16913006689),(1643,3726625152843020312601),(1644,34088551628819),(1645,34088551653395),(1646,968380035039142047),(1647,46731727372293),(1648,869299739899117598),(1649,2576128491667288936085707345477676),(1650,1098984424232886436),(1652,247715573772001300),(1653,139104597409979),(1654,1026932878649893029),(1655,76473782548158315616444590),(1656,3837386691973973729321),(1657,65289669037080275546341511),(1658,8634058124478226407589),(1659,126457260343401),(1660,468429893160902701),(1661,463926291520102436),(1662,247725470047715335),(1663,119860593524862),(1664,869295345544593567),(1665,53199119352651849338519687),(1666,58830852235332),(1667,247725469846462489),(1668,12885934177),(1669,328785314934104086),(1670,7932924193449842868350),(1671,279253416822431769),(1672,609136625549340423124380074134),(1673,311992928795602618697247981598),(1674,1080983771162443888),(1675,12953452607),(1676,7969961827575153287318),(1677,17281992396636143524669386430844420102),(1678,696387),(1679,959376134184804486),(1680,968391031363379333),(1681,70125667467949770584162437),(1682,307042983687519092713074475052),(1683,609136625549358428175966994566),(1684,574473094970082798742581878982),(1685,73752444949314404689027219),(1686,743151115872550920),(1687,277330607695589446404865884176),(1688,67103352950434537419497510),(1689,47834460594201),(1690,69822948237350),(1691,8191327264457543311495),(1692,8523395679932774531204),(1693,8523395679932775022793),(1694,13429788193594314162225),(1695,25390246441303524251942918),(1696,1098984424232886420),(1697,139102516133916),(1698,9002970483004934602916),(1699,9076798001594171465878),(1700,4612154448320548937801),(1701,7969682565358613618773),(1702,1067478469435760772),(1703,2990405),(1704,1098977824813244453),(1705,144296838723723621971026709771024144056324),(1706,463901001544548359),(1707,3837386676580274069545),(1708,9298127387684947132540),(1709,30239858483222),(1710,247725470584791078),(1711,130618134431408136),(1712,144296838723706290810476723457673614475268),(1713,563007134804648013),(1714,936845489248256133),(1715,55531041660933),(1716,1013428677844263113),(1717,1013428677307343007),(1718,468430992873758767),(1719,7969898769482647806085),(1720,11274821672),(1721,2408769074122888558802038028300305586097094788),(1722,106115221610655),(1723,486445941273698340),(1724,138549740429352),(1725,3837377677628094857224),(1726,32040260844939413081341956),(1727,8892375604549595537584),(1728,4888635183343634662821144357437576),(1730,11275083816),(1731,1080989266169634856),(1732,7785431306752970793092),(1733,609136020532996765652469596294),(1734,423386199433338911),(1735,463926291520200745),(1736,972878684850651271),(1737,247610980104290664207699984388),(1738,959367887847833748),(1739,3837386689776091471910),(1740,73753367372096930460377261),(1741,1080956276592681000),(1742,9003074085041173471396),(1743,9076770979996407218326),(1744,4685972946511357853718),(1745,10810269458237556883522),(1746,8633945525690241056913),(1747,572004987136368662),(1748,1035925232349929606),(1749,8892393620598513279152),(1750,31435871794169839217975337),(1751,55531042054164),(1752,1085491220154351817),(1753,1085491220154343625),(1754,3800484172986658922532),(1756,132504104640681),(1757,8633945522391370391700),(1758,9002898418264070848646),(1759,238708374383042582),(1760,454892702778163205),(1761,1085497268139319472),(1762,3837386660635610390535),(1763,1572931),(1764,74357719601440902302261449),(1765,8449581680389965119635),(1766,68010268680582949835628694),(1767,106115624247449),(1768,382838957232504861),(1769,8523368657784919343254),(1770,70126147096801536703266948),(1771,1031430429688012948),(1772,8449581680390569533588),(1773,70125630596977422077821064),(1774,132504104542361),(1775,1139534413668286492),(1776,9003056070092773687460),(1777,9076770979996205965462),(1778,279253417023758361),(1779,9002984002601856114836),(1780,106115221553215),(1781,571987392802840601),(1782,9076798002144061571207),(1783,8191327264457945768071),(1784,76473561187228334476247204),(1785,9076770979996205637767),(1786,328780366661992465),(1787,70124818773587398310961287),(1788,1139516820744773780),(1789,116561655931045),(1790,32989040254996),(1791,4381525419301844682499234724905092),(1792,8892393620597372362921),(1793,463918595274121235),(1794,70126220906302428560302276),(1795,571987392601514006),(1796,8781695141207319584934),(1797,9335097462319832506541),(1798,999886538786652223),(1799,33539064520742),(1800,3837386668333064380454),(1801,8892393620597305114799),(1802,534855084371945943980223701127),(1803,83016819294246),(1804,41874353354782603272049820222770888712),(1805,7969898764532966408327),(1806,9076798003793396162710),(1807,9003074085041039106244),(1808,72846340934460285912645768),(1809,7969898764534979698823),(1810,5839020054),(1811,7932955736241568268438),(1812,1085496166010249369),(1813,13503584177088541343783),(1814,752158319288533062),(1815,8523224525002509721750),(1816,7859141737249454194841),(1817,8449437548707872800916),(1818,7969898764534040174742),(1819,8301940157860812103830),(1820,9224227823600260079763),(1821,1098978926540431508),(1822,1098984424097734677),(1823,65289853509024612403519621),(1824,423386197419933718),(1825,981901280825409620),(1826,131957436039345),(1827,1098981125765111972),(1828,40878466961410820634091620507504132230),(1829,4949484888639168088682494141178004),(1830,8523251547150365376678),(1831,591805464962424588981524570308),(1832,589329584920792348176835461254),(1833,2576128490155799620174094440783916),(1834,887308094182588581),(1835,1040457421293019305),(1836,15089819494550180372486),(1837,981897982155882520),(1838,8634089656273023344775),(1839,131956831232073),(1840,423386197889835030),(1841,423386197889835033),(1842,238707824627228694),(1843,549711270947250233615007760526),(1844,69521499588933697965695072),(1845,7859218300091782865044),(1846,554661822953447979522647556241),(1847,16980476131),(1848,252559716987521837668862312452),(1849,391858251249369095),(1850,12027736547755672788998),(1851,72846303896839356083912840),(1852,3837377684775725768740),(1853,391843405828882440),(1854,12953567281),(1855,70124486732196270763475077),(1856,2064624),(1857,10846928735012546469897),(1858,423386199231766547),(1859,968358042658701438),(1860,7859258841835083341957),(1861,76473782561672415852372140),(1862,92367433310309),(1863,16107159649),(1864,184665178586120209),(1865,65289927187904617560326279),(1866,2555846082366163931527589801771038),(1867,38084705520614419095715870),(1868,463918595878494230),(1869,2028451434957629088536018175442948),(1870,47832447107091),(1871,3837314627233714348040),(1872,10773348927599706152964),(1873,7969961814929628668051),(1874,423386197419933721),(1875,959367887847833753),(1876,8301994201055266766984),(1877,119860593524861),(1878,138551418560681),(1879,74356870835014338048475289),(1880,16913399905),(1881,1071983720276615337),(1882,2150190453584401461496005454520324),(1883,10604224542),(1884,16912449633),(1885,8265100717857529208985),(1886,15033409632),(1887,16913268832),(1888,131956428759136),(1889,138553498525792),(1890,981897982155816976),(1891,215421516141055859897210675204),(1892,7121267464103569645718),(1893,8523409190731656716435),(1894,572004985123160095),(1895,409875400349704217),(1896,212949263467218831024366600196),(1897,8634089656273022886021),(1898,123160269275294),(1899,262463237744553761983627837444),(1900,1652857348336697348),(1901,9076870067985376010409),(1902,8412679160296561352741),(1903,7383104138712711144528213442920489),(1904,626473528607488226524034048150),(1905,8892402627796626940069),(1906,178283313818643190094904737796),(1907,247607956756593339174915981316),(1908,1008926177124515936),(1909,262470492037476332790507159556),(1910,495453140528029734),(1911,4058752127205888016406),(1912,4058752127205888040982),(1913,999917878961954963),(1914,9335137996365947863216),(1915,76473561164705937151852700),(1916,454892702778335252),(1917,8560118009301034123397),(1918,954848886466486293),(1919,7822122081783625695257),(1920,8781690621112601616550),(1921,7933050317332106633369),(1922,549710667369995835210221011076),(1923,2028486098790218399601680219283477),(1924,391830761847857172),(1925,8560329705974398263431),(1926,1139542657657077825),(1927,163423802254450953630540414980),(1928,119687567288493311217205314),(1929,382841706011574301),(1930,16913006705),(1931,17614096571487847391846150224063021060),(1932,262470492369558262365773381661),(1933,124807321968794),(1934,391847256133091353),(1935,391847256133115929),(1936,14757877189211370979346),(1937,38387195256955055276105753),(1938,31435871762645741338026025),(1939,135802035544228),(1940,3837251556495415607321),(1941,454910295165706260),(1942,67793183675683753131677788843477966889),(1943,4990062091780815668180820811907206),(1944,144297005627674727207321776929832091926532),(1945,463904850171043881),(1946,3948071662766717739017),(1947,972878684850643080),(1948,963883583378350217),(1949,1035941177416278183),(1950,454896551270432809),(1951,3837377660034230853640),(1952,69277554835484),(1953,81915763957782),(1954,139625333820366856),(1955,454910297112125460),(1957,67792777973018993122619759036782362630),(1958,860235361274994713),(1959,1010191112317737765581355597890),(1960,140213118500505720982149428001397092171780),(1961,9334921795540851081270),(1962,626452369232404118885357846582),(1963,626461740068109465145184551058),(1964,16913006656),(1965,135801967984742),(1966,727940178934492589958258294790),(1967,9002880402214079152182),(1968,3837242545447534395399),(1969,3837138962656105013265),(1970,31435281412766895853215751),(1973,626455997227586764616986181660)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1970206,get4 s1970206 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1970206 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe540188dbb03bd 0x278223dc0910d6a 0x11ec4b848eb9792 0xf3463981010226) (w 0xfd469989d513a6 0x17b432c88ea99cf 0x34ce40f89ee91d7 0x25c44758d8393da)) (q (w 0x57c56c8c730226 0xdc21fac3f519ce 0x3bd2475c2410592 0x19645564ce78e56) (w 0x1a8432c8a329b6f 0x12f42ec8d930a7e 0x221c664822f1eba 0x16f42f88477107a))) (q (q (w 0xb1c13a4cc992ee 0x3d7475082410536 0x33266648f589b77 0xb1c177844308c5) (w 0x110e75082410592 0x314a77acdb7131d 0x66c0ce8cc9106a 0x31cc0808113022e)) (q (w 0x54c0af83f50332 0x288a629cad902ba 0x196450c4cc9904a 0x17646c9853f0d42) (w 0x36ec25e8c6f12ea 0x20f444388471102 0x16f42f8837f08ee 0x239c73e829c9e93)))) (q (q (q (w 0x3d2470c881f19c2 0x44c08b819b033a 0x314c22b8c730202 0x57c0a9815d02b2) (w 0x239e1fa8ad9029a 0x3c8418885610a4d 0x11d452c80071b26 0x54e2f7815302be)) (q (w 0x166a629c82f1481 0x110c14e833f0682 0x147c33d83111482 0x5640a98f111b26) (w 0x237c459883f0bde 0x211c44080071e42 0xdfc0af815d107a 0x25dc32c8a3e8683))) (q (q (w 0x207c41484439466 0x20f447281590d0a 0x19cc684459b82ba 0xd0428a85190b36) (w 0x239c1fa85bd0bb2 0x66c08381170226 0x202a0cdcc73033a 0xa7412082f305de)) (q (w 0x3d5470c8cc50662 0x17640a9862d0cf6 0x57c0a6837f0b7a 0x54e22b815902ba) (w 0x207c22b8f6b1c31 0xd0628c85150d0a 0x19cc4168f531c31 0x66c22b81530682))))) (q (q (q (q (w 0x20f442388e51102 0x44c08088e707ea 0x57c0a68107022e 0x31cc0ce815902ba) (w 0x1f9471e8dc682a7 0x31cc1fa815314a2 0x21247508f6482a7 0x3d920cdc8831312)) (q (w 0x3c8443f80070482 0x1ff43dd43418596 0x110e40f84428b37 0x211c44388811b75) (w 0x12f425f87fd907a 0x1a1428c8acd00e6 0x44c2218a4091bf 0x20a446f444398e6))) (q (q (w 0x23b42fa85670682 0x45c0838e250336 0x121c2dc48df8b7a 0x1f9464949898a4e) (w 0xbbc1cd880b0fc2 0x39414e822f05e6 0x9841b2836d112e 0x23544238d1b0f76)) (q (w 0x139c03984bd097e 0x149428c862d159a 0xe841f288290d0a 0x4040cc844311be) (w 0x23b447385f50ace 0x41c0a98e250336 0xdfc1fa8c73022e 0x69a221c5bd0bb2)))) (q (q (q (w 0x20c451e48df8d3e 0x294602f850f0e56 0x130c7b28ea11409 0x22a4456883910fe) (w 0xa62662c19b11a2 0x34261348c2f1d42 0x371e42385b91102 0x121c5168a5111bd)) (q (w 0x12dc51a8a390a4e 0x38940cd85f50ace 0x31cc08b810702a6 0x1764242837f07ea) (w 0x188c473866d0b7a 0x17542f684430d36 0x110e22188350332 0x1a0c520811316bd))) (q (q (w 0x239c63984430cea 0x2a8432c8ab68887 0x35447b246239306 0x206c7764a519ce6) (w 0x16e413483b1075e 0x3dac5124b5f94a2 0x1f945af87e51a82 0x1464342881f0c46)) (q (w 0x23142fa85670936 0xdfc712819b11da 0x2b1a5afc5bd0bb2 0x261c40f8d518cb2) (w 0x386633d8527154a 0xcec14e82f101a1 0x18b43dd836d112e 0x2d470c86850a4a)))))) (q (q (q (q (q (w 0x22041118dbb04c2 0x346c42b8873110e 0x69c46a883d108e 0x12f424384e9097e) (w 0x4042ec8b5f00e6 0x23b42fa85670226 0x45c0838e250336 0x88e22b85bd06fe)) (q (w 0x1f945288cbd0b71 0x1cec39e8ab10682 0x1f947af434186fe 0xa64750829a96bf) (w 0x346e5af8ab8997b 0x188c11787e50739 0x20ac19e841f05f6 0x1edc44b86e30f06))) (q (q (w 0xebc21b843306ca 0x130c13484fd108e 0x15142a38d1b0926 0x17d424d8cc50682) (w 0x38940cd890f118a 0x16f42ec845706fe 0x10744058d508683 0xb2c5528987115e)) (q (w 0x211c39c873f05a6 0xd0424384bf0a4e 0x88c3418ecf0bb2 0x17d42b381130202) (w 0x45c0838e250336 0x66e22b85bd06fe 0x2d7c50d8c6f156d 0x1b8c18e84408447)))) (q (q (q (w 0xec41d787b706da 0x20f42dc88b304d2 0x88c55c87e514a2 0x40441684570bea) (w 0x1cc46f42239c4a 0x66c33986750446 0x54c2fa85670886 0x239c6398117020e)) (q (w 0x364a0a9c3f50b7a 0x7d20cdc01d09d6 0xc8402982e3038a 0x34041e089cd0256) (w 0x264c1e68d410896 0x5340af815913a6 0x2752095c0910fca 0xfd44f1812b1ae2))) (q (q (w 0x54c639811312e2 0x278432c8d828257 0x54c639811312e2 0x54c0958ad91792) (w 0x3d6c1e3412b8bda 0x16e479a852682a7 0x10441c641f588ee 0x108416a88ac8447)) (q (w 0xb564148a0a8597 0x281a1a0c01313e9 0x196450443f5904a 0x4645bf8c7b13fa) (w 0xdc2208c12b18e6 0x31ec5044371908e 0x340088340883b 0x107e4138a0a8683))))) (q (q (q (q (w 0x107c221c1190bb5 0x19cc50546238b7a 0x10440958622915b 0x104608c8c728257) (w 0x2542311c7251b01 0x20a44f948af9052 0x1c942d8850891bf 0x2b424e6c61f11cf)) (q (w 0x2c5c64b8ac111ce 0x294624586b5090a 0x8cc3be836d112d 0x1ab463386ef0f76) (w 0x31ee04189149793 0x4ce09983d11699 0x235443c888d1b75 0x9414c4cc58d5e))) (q (q (w 0x66c25e82691b26 0x123425c8eea9a37 0x2d4630f8b509aa3 0x6da6b8c3db08e1) (w 0x20a45654d8387aa 0x25dc0998a0c9c33 0x9945944133947e 0x2dd414e4e258982)) (q (w 0x4ce09989509c7b 0x1bc2194c0910651 0x11241714ecf850e 0x3bb604883c5088a) (w 0xa722b2c0190ac9 0x289279ac0190042 0x1d27a4c96907a2 0x1cf43dd4f5581a6)))) (q (q (q (w 0x221c7ae473d8e7e 0x3d6e3f28d409eb3 0x1f8450683d116d5 0x352a7b2c8291ebf) (w 0x176402f84eb162a 0x1e027b3c5bd0be2 0x147c3fb881d104a 0x149c3fb8bc89ed3)) (q (w 0x2df424886bb0b72 0x21242ec8cbd0532 0x26223fbc8471102 0xea44c4c2691ed2) (w 0x15743fb8bc984c2 0x19543228f67188a 0x3d944148a391466 0x22bc424890f0202))) (q (q (w 0x8b42ec802301c6 0x2b642de85f1008e 0x22be095837f18e6 0x22bc62ec82918b9) (w 0x31bc6fc894e915f 0xcd619a88929ecb 0xeac275807506da 0x213c41f85d90fee)) (q (w 0x262203ac22d107a 0x2bec172807504c2 0x1764198846d0846 0x2441168849121e) (w 0xeac0e78e0c80eb 0xe741b2837506ee 0x2f243fbc297045e 0x396c2ae869100ea))))))) (q (q (q (q (q (q (w 0x25744a386550c8a 0x3c3c0e8814d12c6 0x17640118849121e 0x8b42de85f1008e) (w 0x36343f08ad901c6 0x31cc08088af1eca 0xa7203ac12b06fe 0x8bc6b8833117a6)) (q (w 0x40403a83db072a 0x22bc56c814d18e6 0x3d7425e8c3480eb 0x207c649484f851e) (w 0x17c4278cbd0d6a 0x5340d981af0c3e 0x16f42f880470bb2 0x324a427cec315b2))) (q (q (w 0x8bc40f8c8d1c66 0x6bc30f805f053a 0x3b0c1ed814d0366 0xdfc0b681e1109e) (w 0x220441e88870bb2 0x11c60d83db108e 0x8b456c85bd0be2 0x9841d48f68909f)) (q (w 0x121c25e8cbd1aa2 0x2204424890f0916 0x16f42f88047108e 0x262661a83a995b2) (w 0x26225e4c81f158d 0x6cc0d7861f00be 0x16f42ec8ad9029a 0xf6c4278ec31792)))) (q (q (q (w 0x8c45780751836 0x16f456c80e30bb2 0x31cc080812b045a 0x213e46f807586fe) (w 0x28e2457c2ed0539 0x20a451949899052 0x20a408f8dde97a7 0x3c1c4d94c3598e6)) (q (w 0x16f424584871aa2 0x38362ec89b3821a 0x4042de81b3162a 0xe841b383e11052) (w 0x53403a812b045a 0x2b642de85f1008e 0x2f4a4c4c84f1312 0x1ff2427c84f186a))) (q (q (w 0x17643fec0230916 0x187c02f89f7097a 0x27c41ea81b3035e 0x17c4023814d045a) (w 0x38c080894d0b7a 0x15a43c04bd395b2 0x1fe41d5881d04d2 0x1e06167843506da)) (q (w 0x19546b586450681 0x265435a8b8f0c3e 0x27f44a68bd31b1a 0xd06048812b18e6) (w 0x187c2d8872b0a11 0x17c427583a8986b 0x17c6e343a98b7a 0x126c30f85151a96))))) (q (q (q (q (w 0x23141a083a913ee 0x11c11680231092 0x38c50185bd0be2 0x27f44a68bd315b2) (w 0x4ac03a884f18e6 0x1d621d4c5bd0bb2 0x8dc523838d05ee 0x2f4e32c894485ef)) (q (w 0x3da60958c73023e 0xf544128c051585 0x2ad27b5c091143e 0x3db60488a1b1c52) (w 0x6c41ea861f1721 0x209469e4f6f835e 0x17c7ae829d18ce 0x1ad448284911ede))) (q (q (w 0x201c2de82370bb2 0x25ec61a898a9edf 0x3dc64128f6d0cb2 0x47c25b84851366) (w 0x3dac7b783830bb2 0x434090883d110e 0x17c402381011cb2 0x3dae56c814d0b7a)) (q (w 0x13ac7b9c4bd1eb9 0x12dc2428f711eeb 0x20f44438f6f023e 0x40472c810d0242) (w 0x5342de85f1008e 0x16f47b585d915b2 0x3b927b5c22d18e6 0x3dc614e8f6f81a6)))) (q (q (q (w 0xbd611682e905ea 0x108421a87f91039 0x16e42b4856b05ea 0x8b441f88ab1cea) (w 0x36d41c38b7d1eef 0x3de61b38807046e 0x2d411882f5070d 0x3ccc21c84351126)) (q (w 0x126c28a853f0b72 0x216472c88c51366 0x8b40868121107e 0x3dee2de83670e7a) (w 0x1b623c0c8250f01 0x17627bec3670462 0x36341108f791ef6 0x20fc46888751ed6))) (q (q (w 0x47c090810d1cb2 0x4ac1168f6918e6 0x2b642de85f1008e 0x3da61d4884f08ae) (w 0x3b027b5c76b0dad 0x257450c83d5180a 0x8dc7be4f798122 0x3ddc27386209efb)) (q (w 0xa5c02f82690362 0xe1c21082e9053a 0xd9c3c082211efa 0x21d44558f791b1a) (w 0x396441f88d1121e 0x40408f8121021a 0x3da4552895d18e6 0x201c42784570752)))))) (q (q (q (q (q (w 0x4ac11685ed0baa 0x16f42f88047029a 0x1d463e43a995b2 0x383453d40758752) (w 0x28941ea81b30c3e 0x4042de8aab12d2 0x5341c1881f045a 0x31cc62e80471792)) (q (w 0x213e2de8ad90be2 0x187c02f8f7314f5 0x28941ea81b3035e 0x213c40f8aab12d2) (w 0x43441e888718ba 0x8b463981010242 0x16f42f88047029a 0x26244b4484f95b2))) (q (q (w 0x1d41d4884f18e6 0x13ac2ec49898256 0xa5c1348f771c1b 0x88421082e9053a) (w 0xe1c40f898908ae 0x21d445587811efa 0x396441f88d1121e 0x58c639811f0242)) (q (w 0x2f244278d8d06ce 0x17c402383a900ea 0x4ac11685bd15b2 0x4ce09989f280eb) (w 0x1e6203ac82700e9 0xc6619b829b0632 0x12e425e88a711b5 0xea4453859a8753)))) (q (q (q (w 0x834231459b8972 0x224c14d842f1dca 0x8b4423883f01ca 0x6ca3c0c22d196e) (w 0x289c58b884f87aa 0x224a4c4c96b1482 0xcd27b4c33d066e 0x19644c143358676)) (q (w 0x3c344c5433b9542 0x2b4c419833b185a 0x16f478387bb0fe2 0x3c361c1882f023e) (w 0x29bc7b9c65912f5 0x1d7439586d29eef 0x2aa432c898a9ef3 0xcec7bb8f791eff))) (q (q (w 0x30d453d4f81845e 0x2aac4b48ab71912 0x12dc08f8f0d1f02 0x16f42ec8485045a) (w 0x1e02786c833105e 0xda41c080e505f6 0x3cc23c0c22d108e 0xe1c22e840f080a)) (q (w 0x15142a385b90f02 0x3c347ba8d930a2a 0x11c41e888702da 0x1764116810d0242) (w 0x18ca3c0cacb0b7a 0x130423181f503ca 0xb1c7728275041a 0x3943ac829d052e))))) (q (q (q (q (w 0x1edc1b483810d7e 0x2414423816d0f66 0x8b4023883d110e 0x34a0fac237087e) (w 0x224c7728e75062e 0xa7414b8edf0146 0x117422f840f080a 0x124421f81f5070e)) (q (w 0x20cc3c082370916 0x2414468811f105e 0x11c41f88551cb2 0x17641168121021a) (w 0x28e2de8ad90be2 0x20dc3ad83191125 0x235c3dd87f30ff6 0x13ac2748f07090e))) (q (q (w 0xe0c11885bd0972 0x224c3bd879883eb 0x377c519420d9ed2 0x4040fa89888633) (w 0x484086883f029a 0x11c72c891d120a 0x2b642f885d9045a 0xe060518acb0b7a)) (q (w 0x4041c08f751311 0x11c41e8887029a 0x1764116810d0242 0x28c2de8ad90be2) (w 0x1d6e7b389508703 0x17641c0848b1311 0x16f40518101029a 0x1d4639812b15b2)))) (q (q (q (w 0xc3477282988147 0x8b441f8893066a 0x1e067728f5c8703 0x79623181e503b5) (w 0x904750841305e2 0x101c65b4edf8406 0x34c0f384630826 0x8b414e82971dca)) (q (w 0x6ec0ed40d38406 0x16e4069845d01ca 0x364c28a853f0a8e 0x22047908edf1eea) (w 0x211c0038203110e 0x8c787816d107a 0x28c095822d0bb2 0x17c40238c7301c6))) (q (q (w 0x224a069cad90b7a 0xa6a0f3c427085e 0x7bc05883171dca 0x118c20381d31126) (w 0x8b441f81e70406 0xcfc0dd8bda8163 0x1244058845d01ca 0x215479085d916fa)) (q (w 0x20fc42380070406 0x841198f0f02da 0x38c051812b045a 0x16f42f8804718e6) (w 0x7920ddc0d315b2 0x2c47728413013a 0x80c071822d053a 0xcfc7968780813b)))))))) (q (q (q (q (q (q (q (w 0x212441e8887013a 0x8c2488f0f02da 0x6ec21f85d916fa 0x38c2f8804701a6) (w 0x16f4417883315b2 0x31cc03a812b045a 0x13ac3fe409d8146 0x5344c440b1897a)) (q (w 0x11c2ec80b10202 0x38c2de85f1045a 0x103440540d395b2 0x2c5447341bb8fea) (w 0x254451e8a2d146e 0x273450041e59466 0x12144fe8a07171e 0x1d409580d283cf))) (q (q (w 0x27604e80a318e6 0xa5a051cf6f0535 0x34e1168cb70702 0x1eea051c22d0145) (w 0x223413a41ef8ff6 0x80e25c84bd0a4e 0xc5e14b82611125 0xe1c22e840f080a)) (q (w 0x2c7c18f440786ce 0x89c072842904c2 0x1eec2438d510ff6 0x1dfc6398f070bb2) (w 0x16f439e84b9097a 0xd9c424890f108e 0x354a206c231046e 0x145474d441384d2)))) (q (q (q (w 0x104c214c5b9084f 0x8dc118840d0bb6 0xd9c39e8833080e 0x23ba203c83f0b7a) (w 0xfbc449440d87de 0xe1c3dd826105d2 0x7d446d8299053a 0x31cc2ec8b7d09d6)) (q (w 0x16f41b3873d097a 0x24744828847107e 0x4ac11684071092 0xcc42368a4083eb) (w 0x83416780b50146 0x212448e873d106e 0x20fc43a822110b2 0x89a106c423045a))) (q (q (w 0x1ebc3fa86e3063a 0x9a4799820d1016 0x14fc2a285470b72 0xe142ec8d930a2a) (w 0x1cf40b482370462 0x176c08f840706ce 0x8b40b1816b03ea 0xa5a106c5bd0256)) (q (w 0x10a2217ce0f1ed2 0x20dc217842984d2 0x10be424891d107e 0x105c3dd80d311b5) (w 0x1cf421788090816 0x34e116884706ce 0x102c217c381062d 0x39d42b582f51e82))))) (q (q (q (q (w 0xe1c0698db50b72 0x176c08f8221041a 0x234443a840703ea 0x4ac1168849107e) (w 0x1cf40b5816902c6 0x2c8a069c5bd06ce 0xc5a0fac121046a 0xe1c207840501ca)) (q (w 0xa445b3420d86ce 0x1016187829a862f 0x3dc2203c31b0169 0xc3c449440f845a) (w 0x34e0fa80d28ad7 0x2ae45698c2d190d 0xe9c41b87bb0fe2 0x13ac274829b0f32))) (q (q (w 0xb1c17987850bb2 0x243c2de82411d42 0x12e44408849123a 0x5ac0b1884711b6) (w 0x383414e477f897a 0x76c1fb87ba8f03 0x121c14c80a1074e 0xcfc23085d909d6)) (q (w 0x21b442a816908ba 0x12f442388db107e 0x31cc54c877f0f02 0x5ac2f8807501a6) (w 0x8b404e8ad902c6 0x28e2050c5bd0256 0x11764b18a031ae2 0x121c3dd87fb0a4d)))) (q (q (q (w 0x117444985d906da 0x20fc0508837066e 0x211c46d8849123a 0x1dfc3c08331097a) (w 0x17c403a80d30972 0x27456c816302d6 0x2862de812b045a 0x28419c833d106d)) (q (w 0x1d4069877f0f02 0x8b40b58849123a 0x17c456c81630256 0x3c62050c5bd013a) (w 0xe9c39e87bb0fe6 0x2842ec84eb197a 0x34c6398a9911b6 0x58c423888100ea))) (q (q (w 0x2b640b5812b045a 0x16f404e85f1097a 0xa5a050c5bd16fa 0x22042de82410852) (w 0x10a60b58163108e 0x704772821703b5 0x364c28a85191b8e 0x21b40b485bd0bb2)) (q (w 0x8b40b58163107e 0x27f430f8c6c8383 0x25ac0d78d4b07b6 0x371c36d805f0eb6) (w 0x16f42f8814d0b72 0x2b640b581630202 0x15a43cc445d845a 0x70441b845d0abe)))))) (q (q (q (q (q (w 0x247417782f305e2 0xb240b1816b1092 0x16f42f88a990852 0x1eea0e0c22d15b2) (w 0x16e446d851f11de 0x70414b8269074e 0x16f42f884290592 0x8b40b188471092)) (q (w 0x20da0e0cad902d6 0x371a178c33f0686 0x7041788ee5084e 0x16f42f880d318e6) (w 0x58c424891d00ea 0x2b640b5812b045a 0xb6a0e0c0a1013a 0xbbc163880b0f06))) (q (q (w 0x3b9419a82970482 0x16e46e381bb04d2 0x364c28a851b0a8a 0x2a640e0882b0bb2) (w 0x16f42f880d318e6 0x2124487883f00ea 0x8b40b188471102 0x27456c816b0256)) (q (w 0x74c23141c18142 0x85c3d983a50c66 0xdb40f742178826 0x85c41b877b1126) (w 0x2c1c77282330a4e 0x1ab461782970e76 0x20fc2dc82690dde 0x7be1168849123a)))) (q (q (q (w 0x29ec4b48b511281 0x29444b54217829a 0x16f42f884c1096e 0x7040f782db955a) (w 0x20cc0b1816b0142 0x34c6398a990bb2 0x4ac03a8ad90be2 0x28221d2c5bd013a)) (q (w 0x25ac0d783db0682 0x4040a6812b0eb6 0x2b642f880d318e6 0x16f404e85d900ea) (w 0x176435d829d00be 0x15a41d288370f32 0x31cc54c81ef0abe 0x1d42de85f101a6))) (q (q (w 0x8b40b58849123a 0x27456c81630256 0x1bba0f7c1c10142 0x212448785b90f06) (w 0xa3c16d86c2874b 0x34f4072836d0756 0xccc1d285150a42 0x16f42f8883308b6)) (q (w 0x7040508905108e 0x8b40b5884903de 0x27456c81630256 0xfcc3dd40e580ea) (w 0xd02199c3ab05b7 0x19546228e5b1ae2 0x40409582170c8a 0x16f42f880d318e6))))) (q (q (q (q (w 0x85e03a809d15b2 0x25745198d7113f9 0x16f42f880d3042e 0x4ac04e8ad900ea) (w 0x1bbc2dc855d0bb2 0xbc407288370f2e 0x16f42f881ef0662 0x5ac424891d00ea)) (q (w 0x2b640b1812b045a 0x3960e080a1013a 0x1fcc35d85891015 0x16e41348f51052e) (w 0x6ec44941ef8be2 0xa6c11986bb04c2 0xf6c0d74217853a 0x259a1a0c1e705e3))) (q (q (w 0xd044ab89610c46 0x13040f2821700be 0x17b42ea81ef0a42 0x4042f884b7029a) (w 0x2b640b58163107e 0x12146b186b5045a 0x7be2de8a990bb2 0xd062dc8d6d0749)) (q (w 0x7944b58d7103cd 0x7bc19883410982 0x20bc41585d9090a 0x2840e086b501ca) (w 0x17c40698c73096e 0x5ac0b180750b7a 0x4ac116809d15b2 0x28611281da813b)))) (q (q (q (w 0x383c1d583f103b5 0x3b94065833506da 0x151c2dc8dc704d2 0x8b441f8d930a2a) (w 0x27401185d881a7 0x166a04ec5bd18e6 0x3544101836b059e 0x8b456584870b7a)) (q (w 0x58c39e8d5081cb 0x8b42de80e506ce 0x28f2072c487008e 0x70651f8a35185a) (w 0x286c5128c2d1445 0x257c616896683cf 0x7040f3884f12d2 0x1fec44982610383))) (q (q (w 0x20c441f87bb0fe2 0x4040718f070706 0x8c407285250bb6 0x1234275829b053a) (w 0x17c4023814d045a 0x139c31085bd15b2 0x20d42ea85ed0d36 0x702072c5bd0bb2)) (q (w 0x3d741c187bb0fe2 0x20f44438101029a 0xcd20e0c22d01c6 0x5a43dd821f0ff6) (w 0x21cc41881c106ce 0x354441e883f0d42 0x3c1c27584e9090e 0x176c2ec80e30242))))))) (q (q (q (q (q (q (w 0x8b407288351596 0x2b642f8804716e6 0x139c31085bd15aa 0x20b42ea85ed0d36) (w 0x28d47b6895e81cb 0x25041ea8e6c8383 0x17b466a8c8d12d2 0x2b420f3c14d0d36)) (q (w 0x79c0e081ef985a 0x1b741c187bb0fe2 0x83c772829b053a 0x8b42ea816d03c2) (w 0x38c08080470b7a 0x79e41888350242 0x2ae453e8f7915a1 0xa5c101c22f15a6))) (q (q (w 0x16e424281e704d2 0x14fc35088310a2a 0x17c402381211b26 0x2b642ed80e301ca) (w 0x2742de85d9045a 0x289a0f3c12b00ea 0x20d44b58a41158a 0x80c14c420f8662)) (q (w 0x5a4134821f0196 0x20d441881e7041e 0x145429f85b90d42 0x121441f8d9310ea) (w 0x176c2ec80e30242 0x17c40238b73045a 0x2740728ad90b7a 0x274416812b00ea)))) (q (q (q (w 0x81429f86a08197 0x8b4058816d1b26 0x396023802301c6 0x282c4b58df91481) (w 0x6ca101c10103cf 0x3354504896907b6 0x175427386210406 0x40434d80750bda)) (q (w 0x31cc56c814d106a 0x83e095809d0196 0x371c35082191dc9 0x8b46c985150a7e) (w 0x87c416820e843f 0x8c0238a9901ca 0x2b6407185d90be2 0x31cc04e812b0b7a))) (q (q (w 0x3d4c50540cb8196 0x289c7148ad081cb 0x2904107c09112d6 0x19843268cfe843f) (w 0x16e42ae8ad3131e 0x2dcc03a821f1b6a 0x4840868835045a 0x17c456c80470bb6)) (q (w 0x4ac04e8b7d046e 0x27441880cb0b7a 0xe52065c09d105a 0x37e4569434187b6) (w 0x404520896b1416 0x2740658c73106a 0x274416812b00ea 0x2760728ad280eb))))) (q (q (q (q (w 0x32e5528659130d 0x39624384bf1aa1 0x149c2fa81671cb1 0x4342de848701ca) (w 0xe9630f8db08707 0xe0e340867d0705 0x19641f8c8351559 0x47c5698429931e)) (q (w 0x10c7b0445b98e6 0x11401f829888bb 0x3dda22ec45d0bea 0x6b40f84461874a) (w 0x167c286850900be 0x17d425b864d1dd2 0x1f243eb845d02da 0x1cac7bc86cf045e))) (q (q (w 0x29bc0bd87dd0eba 0x286455089811346 0x25720f8c22d08c2 0x14f424381f117a6) (w 0x116a0f8c4850b7a 0x39bc36b445b9052 0x396422e822f08c3 0x32c3ee875d0a4e)) (q (w 0x47c11685bd0676 0x16f42ec81f1090a 0x3dfc0868121023e 0x38a456741f1823e) (w 0x7c451f8969144a 0x1a0c33d867f0bb6 0x19ac2de821f0ce6 0x116c10f41f18122)))) (q (q (q (w 0x19fc7a744638256 0x176c72c84630cf6 0x7c411b843f08ba 0x4ac11685bd08b6) (w 0x47c77a41f180ea 0x20c4639845b95a6 0x10541c6446383e2 0x209423145898462)) (q (w 0xc5c27841f183e2 0x159c2b08427084a 0x18b4476868511de 0x104c46a87bb1052) (w 0x1cf4532820d0462 0x43441f88471cb2 0x16f41b38e7318e6 0x16e2106c1f5045a))) (q (q (w 0x17d418bc3af04d2 0x16f40b486810706 0x1e0a1c1c10d06ce 0x9a479986e7063a) (w 0x2b343dd8f0711b6 0x1cf428f85190c5a 0x109648785bd06ce 0x118e4a883e1035d)) (q (w 0x23543dd83f311dd 0x188e1b38b670dce 0x23541c3840d0f75 0x13c431182690522) (w 0x159c2b0856d084e 0x103647683670d0a 0x2ae4213c7dd0da9 0x383c1c3822f15a6)))))) (q (q (q (q (q (w 0x1cd4373877b0882 0x236c36d82691e66 0x1e542738f070d56 0x18b42128acd0f76) (w 0x3964206851f0a32 0x43400388b7108e 0xd9c39e8383090a 0x1fe41fc440d8b7a)) (q (w 0x8c41c286d9086a 0x206c37343f986ce 0xbd228fc2691e66 0xfbc21082c7016a) (w 0xe1c28f88d50f76 0x149c243853f07f2 0x3dec33d867f037a 0x1cf41c18221081a))) (q (q (w 0x396408f85bd06ce 0x21bc41c88a910e2 0x43441e8857000e 0x31cc10685d9045a) (w 0xd9c73981f500ea 0x6f609581f10b7a 0x2ae2106c5ef062d 0xa3c3cc8ad303de)) (q (w 0xfcc3c2838716ce 0x1fc447782cf07de 0x243c1b388d50f76 0xc74418878283df) (w 0x7bc1348f330dce 0x121c29f8545041a 0x19cc3368f110bb2 0x20fc48781bd0ce2)))) (q (q (q (w 0x8b4639810d1cb2 0x1cf40fa80750256 0x7c42de83671ce6 0x116c33d8a20837b) (w 0xd9c39e85d90922 0x7be1168e590b7a 0x20fc0f78b071e21 0x6f411b8b23021a)) (q (w 0xd9c0fa873d1ce6 0x4ac11685bd03e2 0x20ac10f41bd80ea 0x6f440f882f03df) (w 0x9a437341f18256 0x211c4158424843f 0x396440f81f5021a 0x16f41b38e7318e6))) (q (q (w 0x23b44168684851f 0xb3e669846c858f 0x89c18f84231056 0xe1c11882950522) (w 0x15b42b78367045a 0x2d9c1878296852b 0xe1420b889704c2 0x118c3dd87f5052a)) (q (w 0x53402f807111aa 0x126c2fa84f1043e 0x14542b385610ada 0x20bc1c1828f058e) (w 0x211c462881f0bb2 0x31cc080810d1cb2 0xdfc03a812b045a 0x1cf40fa83a1037a))))) (q (q (q (q (w 0x7c42de83671ce6 0x2dbc1878b66851f 0x105c423889704c2 0x2c8c1c3810d0816) (w 0x1cf4739828f046e 0x6f40f8836703ea 0x6f6095822d0b7a 0x17d474c84eb1b75)) (q (w 0x7d644088ea83e3 0x286451980e913f9 0x230c440428f9556 0x1142788cbd0936) (w 0x159c2b085f5007e 0x1142fa42958002 0x220425f8067197a 0x414a88a716ca))) (q (q (w 0xbd60bf8914858f 0x19f434082c71dd5 0x220444581f0862f 0xb1c5b281f181c6) (w 0x1a040118317192a 0x15ec3d143838cfa 0x1cac2d88c3519fe 0x2b4453e86450eba)) (q (w 0x121c4b58ab9155a 0x16f456583830a7a 0x20cc2428ad3045a 0x17d21c1c5bd0bb2) (w 0x8b42de816d0162 0x29f422e80b18046 0xf4471983a5045e 0x25ac5138aad15a2)))) (q (q (q (w 0x3d0408581010b7a 0xe0c4198ab91416 0xe0e33585bd0bb2 0xe165058f651481) (w 0xe0e0808ad30706 0xb1c45381f10161 0x8b42de8023090e 0x8c1168b6503e3)) (q (w 0x38cc117845c87e7 0x2ac41e880e706e2 0x8b416989630e7a 0x20a41c142d38202) (w 0x5ec63c884e86e3 0x27c44ca89f303e2 0x4044fe894d1406 0x5ec58a81b287f3))) (q (q (w 0x28e44cc83d103e2 0xfe47b28a0d12a2 0x16f41b885d90202 0xe0c33f867b0d06) (w 0x3d243f28b6a83e3 0x7c45048ab7144a 0x6f403a812b0202 0x31bc52041f198e6)) (q (w 0xf6c670846a86e3 0x20d41b8894f141a 0x19cc33a8101115a 0x31cc0f8867315a6) (w 0x7c60de80750256 0x1b3a1b8c8190f75 0xfe63ae83838e3e 0x2ae45608ad10d62))))))))) (q (q (q (q (q (q (q (q (w 0x87c206c8330fc2 0x3362212c5670ada 0xdbc1b8845b82c6 0x9400e829886e3) (w 0x16e2231ce9d1092 0x17642dcc02301ca 0x116c13382691596 0x17d4116842b18d2)) (q (w 0x4040f385bd02d2 0x19f4340868318e6 0x10ae2f681e11822 0x99c311c0431979) (w 0x99c31185f48c67 0x188e43d883d02d6 0xb52373c76b04a9 0x9a426342d5837a))) (q (q (w 0x22f43198463118e 0x1494566849b1106 0xfe456847358a32 0x2b0455c86b11066) (w 0x16f42f787351d32 0x8c24287e1045a 0x104c19c87f687f3 0x40413486e50f6e)) (q (w 0x7444d8840d0fc2 0x17d40a6816b1d8e 0x16f4292862b07f2 0x1d4335812b045a) (w 0xce60118485037a 0x3a541fcc487098d 0x3a742fa873d04d2 0x2334002816301ce)))) (q (q (q (w 0x1a1447288e90c46 0x4ac11685bd0672 0xce601181bd00ea 0x10364ae86210361) (w 0xce2209c64519fd 0x10ac6398485084a 0x4ac03a81bd03e2 0x2b4c2de85d905aa)) (q (w 0x1ac41c142d59052 0x2bdc50387dd0673 0xb8a1c1c9ff1402 0x24405d42e38122) (w 0x10960488b468177 0x28aa310c09115f5 0x2445b0475b8122 0x1dfe0488b788ef7))) (q (q (w 0x331a3c0c091180d 0x24459c47858122 0x1e660488c048f2f 0x31c23f8c0911829) (w 0x24400647f78122 0x1fee0488cac801b 0xd523fec091183d 0x24400843558122)) (q (w 0x4e04880128023 0x33ba067c091019d 0x24405c48098122 0x29e04880a68173) (w 0x21a241bc0911b49 0x24472e48558122 0x21a60488ed290b3 0x2e52436c09119e9))))) (q (q (q (q (w 0x24477048718122 0x258c6fc8a388123 0xcd41738d2e90eb 0x28141b6887d1ab6) (w 0x394739845d0c66 0x16f431188c90b72 0xfe4453488b8046 0x141b888db119e)) (q (w 0x16f41c188751116 0x19ec2428101045a 0x3da21fcc5ef0cfe 0x18cc502836d10fa) (w 0x16e407288c91ce6 0x18ce01185bd0c46 0x31cc101882507f1 0x40416a81e68407))) (q (q (w 0x4ac0de880718e6 0xdb43dd43f9851a 0x22a62de85d8911b 0x3b941498d350669) (w 0x282456c22d107e 0xfdc1c0833505d2 0x32f41d387bb0ff2 0x21bc41f8ea1115a)) (q (w 0x8b441c8879000e 0x103c0ea82fa8143 0x98414880b5112e 0x1eec3fc88190756) (w 0xe7217dc22d108e 0xd941d38297045e 0x34411243818fc2 0x98417780b503b6)))) (q (q (q (w 0xfdc14e829b0db2 0xe043dd82fb0ff2 0x121c2a285470142 0x40443a85270a7e) (w 0x38c003886f1092 0xe0a050c22d0046 0x21cc46a80a1104a 0x3b1c311884910ae)) (q (w 0x80c2fa80e302d6 0x16f445484850046 0x7c42158c73045a 0x201c16a812b037a) (w 0x1d41fc867f0cf6 0x206c10f40a1851a 0xe741b2820d0756 0x121c4568297045e))) (q (q (w 0xb543f088750a4e 0xfe433f867b0202 0x20e443c8cbd08c6 0x9a474e822d1832) (w 0x6f463980230142 0x201c0f8812b00ea 0xe945034203851a 0x121c4fb8825041b)) (q (w 0x27f44a68a030a4e 0x19ac11684630406 0x19fc33d812b037a 0x9a460c807507f2) (w 0xa3440381f10142 0xcca050c5bd0bb2 0xe043dd420386da 0x3b9410188ef066a)))))) (q (q (q (q (q (w 0x20fc4248807197a 0x896116883910f2 0x86477283450539 0xb241f7824103b6) (w 0xe9c3dd88ef07ee 0x2124403822504c2 0x20e443c800710de 0x121c2a38831045a)) (q (w 0x16e446a85270bea 0x19c433a885f1092 0x1d4050866d0ce6 0x8c311889d0202) (w 0x8b40de880703e2 0x76e2de828d0256 0x5ac2fa86331115 0x8b40de85bd03b6))) (q (q (w 0x19c440381f10256 0xa3403a80a10cda 0x1d405086731596 0x23d43dd41db851a) (w 0x234446c88b9044b 0xb6c2cd42fb9192 0xbec26384870752 0x116c2fa873d04c2)) (q (w 0x140b180e71d3a 0x6f42de8a0b03b6 0x201c0f8812b045a 0x19b433986710cea) (w 0x76e14680750142 0x1e0c3db831d0755 0xb6e134821f0dca 0x34c1d884070145)))) (q (q (q (w 0x86441882db0bde 0x14fc24385471dca 0x19cc33886750a4e 0x217c03a80a10cda) (w 0x188c42b8463121e 0x20e443c8cbd0b7a 0x4ac1168e9d1832 0x7c40118269037a)) (q (w 0x87a069c28d100e 0x34c28d873b1a36 0x76c1348e9d1832 0x201c0f8812b045a) (w 0x176c2de85d9051a 0x28605088350b7a 0x984073822508b5 0x22e401184631092))) (q (q (w 0x19cc050869c81a7 0x6ba0edc28d00ea 0x25ac513867902f6 0x1d5c0dd8890843f) (w 0x219448287bb0246 0x220c43f82e70d5e 0x32f414d88791102 0x12fc03385f5008a)) (q (w 0x1eea112c45d000a 0x22f446186af03ea 0x1401182250936 0x18b41f941f588ba) (w 0xa5441581f50e7e 0x6f403a812b0b7a 0x33120fac28d03e2 0x39c2fa87bb09d6))))) (q (q (q (q (w 0x4ac2de80b101c6 0x2c6011828d037a 0x39c45e86af0f75 0x18b40588e9b0936) (w 0x6f403a85bd07e6 0x8c146812b045a 0x38c0b640b183ea 0xb4c50f416d845a)) (q (w 0x5b455342259406 0x89403a81f50162 0xa3409581bd0046 0xfc65e40b18b7a) (w 0x3a8450285f5008a 0x131c2fa41f588ba 0x21ec46681f502da 0x207c34288e511d2))) (q (q (w 0x2c428a8519090e 0x6f403a812b0b7a 0x2c6011828d03e2 0x5b60e981d503d5) (w 0x74e1e683db129d 0x1d4058868303dd 0xa3409581db03e2 0x1cd2058c5bd0bb2)) (q (w 0x5ac16385f5097e 0x8b40de80750b7a 0x2ff20f5c28d0256 0x8964b3891f0c4a) (w 0x17b42068a4105e2 0x1c44158a0b0baa 0x5341d38cbd00be 0x139c33581bd0256)))) (q (q (q (w 0x22ba169c28d00ea 0x225c20d880b05e6 0x17d40cd8cbd04c2 0x18b43dd836d05a6) (w 0x207c46a852710f2 0x212441c88471b26 0x8b40de807503d6 0x66e2de828d0256)) (q (w 0x290411282f11415 0x17c038882b081a 0x364c0a684e71d3e 0x159c33f82950bea) (w 0x17b42ea810b0336 0x4ac11681bd0b7a 0x40414680750cd6 0x66e01180b103b6))) (q (q (w 0xfac405882b0ead 0x22e448084410592 0x18b43dd88d511a6 0x116c130881f1d2a) (w 0x7ac42f80e71d3a 0x66c76385f50ace 0x8b40de80750b7a 0x2c40ed828d0256)) (q (w 0x2f2474b419b8046 0x1d40cd85210a4a 0x66e0ed80a1051a 0x235c42488d306e1) (w 0x19ec33f82c70a4e 0x16f40cd8ac715a6 0x1d4095822d037a 0x8c05880a1051a))))))) (q (q (q (q (q (q (w 0x23340fa80d28337 0x23a4476887b11b2 0x7ae011868511ca 0x36440d981731229) (w 0x29ec1ed861f1ade 0x28244b48a3f1556 0x121c0f5881f1822 0x17b40cd85150a32)) (q (w 0x8b40de80750b7a 0x404050828d0256 0x25aa0cdc0b103b6 0x290450581eb9b9e) (w 0xc5c22d842303eb 0x6f43418023045a 0x66c146812b00ea 0xe62112c5bd0162))) (q (q (w 0x28e41ed83650fca 0x258c501873d1562 0x1ac4390877a852b 0x28dc51687e50f2a) (w 0x7964f98a3503ca 0x222c22d842303d5 0x19f43408683045a 0x89429e848703ca)) (q (w 0x12dc0808075052a 0x2c40cd81690bea 0x2840ed84850b7a 0x796146812b037a) (w 0x1d40cd882b0855 0xa3409581bd0162 0x2c40f28a0a8163 0x6f403a819b0d06)))) (q (q (q (w 0x1fd444640b1851a 0x16f405885d88337 0x2ae45af8a408163 0xa340de881f1416) (w 0x3a6458b41e58202 0xf6c17881b9029a 0x17c4b58a411416 0x20e443c881f197a)) (q (w 0x9a474e8c190aca 0x8b40de85bd03ca 0x2c4080828d0256 0x3a6453d41e583b6) (w 0x6e40d7861f029a 0x20e443c8cbd00be 0xf6c74e85651832 0x25a451f8aab04d2))) (q (q (w 0x76c0f281f11412 0x6f42de81010162 0x284146812b045a 0x344fa40b198e6) (w 0x7960c583c083b7 0xb520f5c82f0161 0x2c422b81eb19aa 0x2812050c28d0142)) (q (w 0x59c0b685f5061e 0x232c41f80b304d6 0x2c646b8e951652 0x2ce4a6820d171d) (w 0xa34095881f03dd 0xfac4054167905e 0x22e406984410d6e 0x3d2c33e862d0cf6))))) (q (q (q (q (w 0x116c13082690552 0x4ac11680051d3a 0x17645be85db1ac6 0x159c2de80a102ce) (w 0xa6a069c28d00ea 0xdb41d882330ad6 0x39cc133845d0086 0x34c091885f10c2)) (q (w 0x176424b8ec70bea 0x8b40de85bd0bb6 0x2840b3828d0256 0x1d4c0cd842e81a7) (w 0x48e116883f0d6e 0x5b6116883f085d 0x5b43d7841b1015 0x117409181bb0d7e))) (q (q (w 0xec418d80a28247 0x28ca0b6c2611ab6 0x29020f5c9fd05e2 0x25ac0f580b305e2) (w 0x28f45fe892c83d7 0x6b61ca83db035a 0xa6c19a8aad0166 0x5344b581eb00be)) (q (w 0x7540eb859702da 0x235c316880b1056 0x40435a866b037a 0x238435d881f045e) (w 0x98403a8d631e22 0x66c116883f1126 0x47409182330d72 0x2df42ec85db0216)))) (q (q (q (w 0x16f4146812b01a6 0x7aa0b6c1670142 0xeac187821700be 0x1ad4405882b0f66) (w 0x7aa0f8c261103e 0x2ab44b580b3035a 0x75c0518f69066a 0x17d40a681f103aa)) (q (w 0x5b42b385610ade 0x20fc788889304c2 0x1d4335822d037a 0x8bc0808d630d6a) (w 0x207c35c819b0466 0x42c08e81230d76 0xa340958b7d0bb6 0x59c06985bd0bb2))) (q (q (w 0x19f468940a38142 0xa6c4168d5b0162 0x1ecc2b380431016 0x39cc13385f50762) (w 0x66c40f80a302d6 0x48c11986b90d76 0x2df42ec810b023a 0x1d42de80d30bb6)) (q (w 0x358c146812b045a 0xe52051c0a102ce 0x8bc2ed80b18202 0x280c51c843f07b6) (w 0x4ac2de80a312c6 0x20bc050828d037a 0x4cc339809c8147 0x2b4c7b28a0a8167)))))) (q (q (q (q (q (w 0x3d5414e40d38266 0x1d3c5ff82f90b2e 0x389405a823318ce 0x205c3fc8c5f04ca) (w 0x237435682210f76 0xaa4428885d10ee 0x19ec46b8527112a 0x159c05980d30d06)) (q (w 0x42c07380e30bea 0x16f400285db0202 0x1d4095822d037a 0x122c24b80a3051a) (w 0x2d72059c0a10922 0x282c22e8a4103a6 0x8b43398f11107e 0x34e1c28ad2816b))) (q (q (w 0x2894608817b0a2d 0x213a071cf6512d2 0x2e3c4ca861f02f6 0x38e071894d13e2) (w 0x27cc4a88f5f147d 0x9ac117828f01c6 0x19fc46b883f08ba 0x2d406986830cf6)) (q (w 0x17b424b84910166 0x4ac11681bd00ea 0x28c05086b5051a 0x17642de85db0202) (w 0x19ec0fa40b38b7a 0x9a421185670552 0x58c74e845b0bea 0x2d611685bd000a)))) (q (q (q (w 0x25ac1ed87fb15a5 0x1ad41468a411416 0x4ac0de80a30142 0x10e467140d3851a) (w 0x11741b683b10466 0x20fc0b58e7304ce 0x34c33d867f11ae 0x176424b8491016a)) (q (w 0x1d42de80b316fa 0xa34095822d037a 0x2d641a80b38142 0x34e00680131375) (w 0x34071c0131229 0x39e2d3859d10b2 0x48e146812b12d5 0x33fa05ac0b51559))) (q (q (w 0x2762099c5a70b3a 0x59e00680130022 0x5b653e83a515a1 0x2df403a866b1066) (w 0x2842de828d0166 0x2cc41480b50246 0x21d2050cacb00eb 0x2842ed81011052)) (q (w 0x28c03a8a03158e 0x16f4146812b037a 0x1d4095894a80eb 0x124454485268143) (w 0x176c2ec8d1d020e 0x142a051c5bd1ace 0xd7455d40b38126 0x48e3c28e80816b))))) (q (q (q (q (w 0x20ac1ec878115a1 0x28456989b11482 0x66e3ba87aa8257 0x124a0d6c82b1555) (w 0x16f45788b7d0146 0x289c3c28ad08147 0x25ac52080a318a2 0x28e09586810cfa)) (q (w 0x4ae505844312d5 0x39ca051c5bd0146 0x323c3fb41bd86ce 0x75674081d386ba) (w 0x4041148b7d14f9 0x1d44f783df0b7a 0x20b455685db03af 0x28c2de8ad31482))) (q (q (w 0x7ae6dc8ad08147 0x1d44f78ad31056 0x7d66dc8e8083e3 0x83604a87311c41) (w 0x92c39687e5187d 0x4046eb8ab8842f 0x16f42ed80a10146 0x4c00881da8147)) (q (w 0x16f4051812a83b7 0x88603a89ee8147 0x1cb412387610da5 0xf7c5908ad0844b) (w 0x28c1108c5104cb 0x19645bf40a39482 0x2154233428f93fa 0x90c1ba82958c42)))) (q (q (q (w 0xf6408083950732 0xb1e2f6867918e6 0xb4e4b581131681 0x1f841638aad0bb6) (w 0x28405185bd0256 0x3400988fe8257 0x27bc41881ea858f 0x6f441f42d580ea)) (q (w 0x124404a8f11043e 0x17b45be85d914fa 0x4040cc822d0b7a 0x2eb216dc10d0242) (w 0x289c670821f15ce 0x87e33c83df0332 0xf7c3fb82470589 0x250c20380d085e3))) (q (q (w 0x534198835b075a 0x1cbc0d782f10a7e 0x151c03c8a7d012a 0x149c4268857090e) (w 0x6f472c8839107a 0x2ae42ec821f06ce 0x404090810d05b6 0xf7c0cc822d0b7a)) (q (w 0x19c433a807513de 0x19e416a8a0b0cda 0x1e62de85db0bda 0x4040f3811f1681) (w 0x3a2a068caad0332 0x25e442a8c171002 0x4863f084711b72 0x11c4235844510a9)))))))) (q (q (q (q (w 0x1e406885da83cf 0x1e605185bd0256 0x5e40618e6703f9 0x1e603c8a408147) (w 0x4ae4f88119129d 0x87e1e883cf0141 0x378216dc83500f1 0x4407142f18e46)) (q (w 0x328403c40e3801a 0xbee30f896e85f3 0xc5e4ae811913f9 0xc6e30f809517cd) (w 0x25ac2ed81130851 0xcce17c80790b7a 0xcd6396875d0da5 0xdc62ed81011699))) (q (q (w 0xe065568229192d 0x8841ee82db0202 0x832110c3330d6a 0x8842ed420d8c3e) (w 0x8862de85d90b7a 0xf7455c8217190d 0x1764080848513de 0x1d42de82210bb6)) (q (w 0x253203cc33300f2 0x85e5bf8945023e 0x47c4c782db1b6d 0xbe42de85db1416) (w 0x92c178407980f2 0xb8a16dc7e50443 0x3992178c34906a6 0x8040d142f982b2)))) (q (w 0x28b21c1c1590667 0xb8a1c2cb151c6a 0x2b021d3c451089e 0x38d453e43a99cae) (w 0xf4c0f343ef962e 0x29021fbca4107e7 0x1fccaad0242 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,1805979735667294212),(6,119860593524869),(8,119860593524871),(9,119860593524883),(10,702641815212294172),(15,8412530502476195242009),(19,62871669684270893469147278),(22,8560262142083443769477),(23,936830645841281160),(24,125355601207437),(29,4138096883630202113681146359382149),(42,1035941177416278159),(58,57180443811881),(59,178283314408939000453610389508),(60,4649056945316288979029),(72,76473819184913245789298838),(78,7121109814474292248628),(79,247715573772001288),(80,756688307261988949),(81,549711271537546043973914738823),(82,8892262985418564313228),(83,8043748802220925706372),(86,1013431976446255249),(88,101167217803285),(89,65289669010057028514947217),(90,1085473625350676639),(92,132504104681649),(93,4422080338314117699579800034803847),(101,139095402348572),(103,76473450466214450725904529),(104,76470203361818185734553621),(105,8043708269823003770934),(107,1035950524204638342),(108,51682885394454),(113,1135026966690889852),(114,2150158273491421285300415744196626),(115,9298172442926567202940),(116,1139516820879220900),(118,46730922090515),(127,7932901679850289528979),(135,14942159953224739758086),(144,9335065917328413073577),(145,138551418609845),(146,207993875794555023565875363844),(149,6715425574331791884309),(152,7969898764533234868357),(153,1013429776953188478),(163,954862087519273109),(165,1071984270166769830),(169,55617340012335922936791142),(179,1035947774888738918),(182,8302034716407670636616),(202,963857191877664901),(205,1085495067505197167),(207,74357830281905344559374511),(208,8781695141208057897161),(214,138553498411104),(221,68726724976669),(222,391858251249393671),(223,56631627014151),(224,8412219755749697830936),(233,1085473625417785503),(234,1135013221318860959),(235,4564020051922851650370275763724309),(236,981902380337037398),(237,981897982156111924),(238,4340960596770880803947945057755282),(242,7010591510957521100935),(243,106115221610665),(244,869295345544593583),(245,869294245227249776),(246,72846340826363998915141768),(247,567522276820828184),(248,76169447894154898660057173),(249,5866771763604195762316),(250,138551418593449),(257,441397847418920998),(260,391848903789715476),(262,8892344063958235553945),(263,869264004831690776),(267,810733705034899477),(271,6826119565517125247061),(272,9003051565391419973801),(273,292763115253374996),(274,1085493417432424617),(275,1182075622925584638699248678375628351238979588),(276,8301940157860812103828),(277,554661822953447988318941921428),(278,548888),(287,10773348923201055662084),(288,10773348927599370608644),(306,869287647083741296),(309,463926292795170823),(312,10846928735012546469894),(313,10847144907794660253702),(314,10847144912193109417990),(327,76471199350884127700361237),(330,7121280983149191700639),(339,8892402629996791070865),(340,2150187984958800258232302042628102),(352,9335097462319832539309),(355,8043708269822064246824),(357,307041168638452088749129302044),(358,14362091606),(359,869299190143778832),(360,1031442526463664276),(361,9335065894784531603477),(362,58337349085271274700857429),(365,1040457421158785193),(367,468430992672546863),(368,262474724200294771623815618598),(369,12483674284),(373,468430992672219143),(376,132503634845865),(378,76169078833186381616939132),(379,7383104138712711135507270292807700),(380,391842306719981593),(381,8301940149613401129108),(383,16107503656),(384,130305081458861),(392,3837283095438648746009),(395,8264952076524132671509),(396,1139516265283977244),(397,8892344063958369771673),(404,76473819184913246393303190),(409,139627533044989972),(410,9335137994714465509540),(412,9003096605238333579460),(413,1139536056761974812),(416,869294244891926676),(426,106115355779217),(428,9335137996364538290321),(440,9334881264245930631250),(448,4624845002649799125607794451587141),(449,391830211957825556),(450,475424591908976928629931442240),(458,101167217803412),(463,1139516820946329748),(466,1085491220154228889),(467,105015642783903),(468,8449500599101850370150),(479,963883583378350231),(480,855785096552431766),(484,9076653868811761819798),(503,55616823390903070681202760),(504,15033417793),(505,12953510057),(506,131953475969076),(507,100616656371776),(508,76471347307688870158270528),(509,981889732597473426),(514,3837206519949386104840),(520,47834460495897),(521,1139534414608957566),(526,16912908340),(527,12080390196),(530,1013428677374435525),(531,9335097462319832662180),(545,46734747541529),(556,106115624149145),(557,47832917008403),(560,9335151509363853131940),(569,1491011),(573,58337460013468884862664805),(574,108311694327940),(575,109411205955716),(576,116008275722372),(577,124804368744580),(580,4169432590550513066057),(586,117110337872019),(588,11953868503918762827780),(590,11953940565911115702276),(599,1026937276964864197),(600,954875284611965060),(601,1026932878649892996),(602,1026937276964839556),(610,12027664488512367419398),(612,15053002578593220976646),(620,8191327264457945694343),(623,963883583378350214),(624,1035941177416278150),(625,1035945575462789254),(626,1035945575865442438),(637,972894629849899161),(638,3800308532600386084889),(643,604186074354943536044875022504),(654,108312969494662),(655,314468205850253729818286137385),(657,3837359656632179695633),(659,15053020595190753755202),(661,112709740839044),(663,423386199232012307),(664,113809252466820),(666,972878685790216327),(667,120406322233476),(668,3837283095438514528281),(669,869295344739147911),(673,7969961829224622252167),(676,15302656100),(689,468430992672694351),(690,468396903785209861),(708,238715522013962260),(710,8412417914134711181333),(711,3800452665381587591193),(716,6107603012),(745,981902380739747986),(747,1026940575633997924),(756,15302434965),(769,999917878962077846),(772,1013428127551529110),(784,106115691282591),(791,3837377671030823256069),(792,7932955736791659724950),(817,382835107062530056),(823,3837377657284981891077),(827,486445941273698372),(828,117658348167263),(835,468430992873914404),(846,16912466017),(857,15436906723),(868,626473226745188906012245401778),(873,1062977070777794724),(876,1416241616446957777358985134688689933623803908),(880,4058752127208774099017),(883,76473302878739515617616004),(887,495452590638030889),(889,65289853472986468395065491),(893,463926292795432998),(923,247715573369307155),(926,7181320242),(928,3837377677628765970468),(929,3726625148993857298457),(930,106115154444447),(931,119989023840511190087385094),(933,954875284611965077),(939,13429734148748914294828),(940,13429788193594314162220),(941,8523251547150365327510),(948,76473561146694288360972484),(950,73752924623204367514050724),(951,1080994217999302828),(952,1135039063399170220),(953,1135037413527748780),(956,508963389319012425),(957,623995533130310267332200071364),(959,76171219038349435975893196),(960,132504104665247),(961,13503584177088541343790),(962,132504104657077),(967,131957436235950),(968,131957436039342),(969,131407076245678),(971,105015844151461),(972,132504104665271),(1016,106115221414033),(1021,9335079428127295185064),(1022,106115221610641),(1026,138555311210682),(1028,9335178533707510620334),(1040,3210048751038498021398),(1051,869299194170900625),(1052,1751936540138848260),(1053,571987391796207641),(1054,1769950938648330244),(1055,1787965337157812228),(1056,106115221545127),(1057,1751958533056086060),(1058,2064481),(1059,1823994134176776196),(1060,1842008532686258180),(1061,7748447747163028619411),(1063,7969862735186191630484),(1065,959372835784401053),(1066,106115355779241),(1068,1013429776953188487),(1069,1026943867390058592),(1073,3837386668332527419400),(1075,3186967),(1076,1013429776952729733),(1078,981897982156251301),(1080,1040433780048076967),(1085,3219749),(1086,3252517),(1090,3186983),(1092,3252519),(1095,1769972931565568044),(1097,1783483730447679532),(1099,1819512527466643500),(1100,311994743918519647700338982956),(1101,8892371099301170454694),(1103,1040449725718405270),(1104,2029367050631890780169),(1105,3350833),(1106,14499618272979467206722),(1107,14942340130748496445506),(1108,5839167556),(1112,869291496649506846),(1114,7932969250889076744342),(1117,31435797881075160949530641),(1119,68312241655845058371174472),(1120,3252549),(1121,3318085),(1130,224307217989731),(1131,14610298737421724516418),(1133,222108194734179),(1135,105565196902452),(1137,76170185763930494244798588),(1139,72846304040972138493558980),(1144,14499708363666732302394),(1145,132504104714385),(1147,80273342496875),(1155,1026900988382969956),(1158,900800198816596040),(1160,954843394345042004),(1161,864771401797632064),(1162,1134987379439861884),(1163,80273342496894),(1164,1080944183911415920),(1165,963850593599782998),(1170,1013428127148531847),(1171,756683907134595081),(1175,657604719426961424),(1182,55531444805705),(1188,5704802357),(1193,1031441426146336915),(1194,684627416702812184),(1202,144297005627753958997277645950011090026500),(1206,711654505246302225),(1212,1139511872942645421),(1220,371426746689951715474949980184),(1224,70124486754715918436475046),(1229,711649014467035166),(1237,2271892347914856037619194541916176),(1241,1416241614287347687134003805873288013120970758),(1242,1040449724912705683),(1243,8892362091552025682056),(1244,8781695141208258961583),(1245,819735405523927094),(1246,1067469673342738564),(1247,7969862727489610219653),(1248,8892371098750474723463),(1249,56631627399206),(1250,60480052568102),(1251,8892393620598848618670),(1252,609136019573626447386241253544),(1253,9335137996365679403184),(1255,139104396026043),(1260,1035908187637710950),(1268,3837377684775725506565),(1274,810728206269186100),(1287,8191327264457945718919),(1288,1008886589873487968),(1309,17613609726801645310645872814238875652),(1313,4665489063924366747346849066451097),(1315,3984965149811403989012),(1317,3984965149812410720297),(1319,3837377668281373466665),(1321,7969961830873688367239),(1322,125357748199465),(1323,463926292258414633),(1324,15089828501747556081668),(1325,8892362091551219982469),(1326,7932928714643804070023),(1327,8892371076208741654664),(1328,887309742174822532),(1332,8560329705973257527462),(1339,869299193969508521),(1348,1012666085185398941849200246788),(1369,391843405828792327),(1373,869295345208991903),(1378,106115154444441),(1380,391851654649405465),(1386,463922444504809545),(1387,828761848581169285),(1388,51682885672982),(1389,779213455781740692),(1390,69823140833611887920095368),(1391,382838957366747161),(1392,9002880402216092639380),(1393,463922444504735766),(1394,382835107532316694),(1396,1071984270166614182),(1397,391843406298685460),(1398,34088551882774),(1399,391847256133115935),(1401,7969952822025367494789),(1402,270245118056046617),(1404,833250047998459944),(1406,495453140528439366),(1407,1040453574143418569),(1408,51682885673030),(1409,977365238222078024),(1410,72846304000439192561197192),(1412,76473561187228334476247236),(1413,833250047998476328),(1414,833201119059836952),(1415,8523368657784919367830),(1416,9076811512392851906713),(1417,833265441161150488),(1418,8006751703237483102272),(1419,977365240235425864),(1420,8006598580850152505374),(1421,8191327264457543114887),(1422,6826006960130593456158),(1423,30239925592079),(1424,132504104665257),(1425,30240126828564),(1426,139104663273524),(1427,689132665060360244),(1429,8892362086054467592393),(1430,1098995419416273043),(1431,1085473625820561577),(1432,828761848849703060),(1433,8560329705973257527465),(1434,468429891147554852),(1435,8560262140434176327816),(1437,7010591510958125162646),(1438,8302007728899599098006),(1439,65289927187904617560219783),(1441,8523301086745796616327),(1442,8892402627796627202245),(1444,9335137996364538290345),(1445,968358042658701342),(1447,689133764974985270),(1449,68009493773203470409785497),(1450,8560320698775009566884),(1451,74357940935341590908985522),(1452,45633759518740),(1453,900803498021822473),(1457,32989040255012),(1459,34088551882790),(1460,486445941139349572),(1461,1098979476430561428),(1462,75566866777478066511241399),(1463,3837377660034230853670),(1464,572004985123282975),(1465,46734747541533),(1466,12953518129),(1467,8412616123095850721344),(1469,833265998501306502),(1470,55531042127945),(1471,810733700538114069),(1472,5704671252),(1473,46732801245204),(1474,3726571104149598183449),(1475,1085498367650693201),(1476,8191210155471250104470),(1477,184665178586136593),(1478,74357940935341591244529842),(1479,8412616116498780954676),(1480,8412616117598292582454),(1481,1098978926540431524),(1483,382836208453320729),(1484,869299194036560017),(1485,824251650810216583),(1486,4058752127206357917734),(1487,3837251568591855493145),(1488,7379400237759766667285),(1489,7379454324941129851014),(1490,382835108740366361),(1491,3136194219649335025689),(1492,13422567496),(1493,9335097462319832473764),(1494,7010586999661312336025),(1495,83015275585556),(1496,7895855029175781105673),(1497,13221142610),(1498,247715573369208839),(1499,1126004372998119578),(1500,292764214899236889),(1501,30240126844950),(1502,14227873876),(1503,8560320698775009263749),(1504,238708374114467845),(1505,3726571094801937383432),(1506,7674638263315883761806),(1507,3726571094801937383449),(1509,75566940623001156706558099),(1510,8523260544995784310824),(1511,9076811516241478590614),(1512,9076897086833086128283),(1514,113260906021007),(1515,8523364151435908554902),(1516,9003024536098215329940),(1518,999917878961578119),(1519,3837251556495415623705),(1520,1026918033095172228),(1521,4058752127208035762198),(1522,6715317451105014849557),(1524,74357239914028594649227462),(1525,8523409192380991725769),(1526,972895730301067411),(1527,3837377677628094578708),(1528,900799093062967305),(1529,1008926177124515967),(1530,9003038031501988372648),(1531,9076694401758298259591),(1532,131957435981998),(1533,468430991665971238),(1534,1085491220154351761),(1536,382843355815911461),(1537,73752444818694071368491141),(1540,1085491220154351823),(1541,1013428677844271263),(1542,1085491219751690447),(1543,9076653869361651949734),(1544,1135024764445753439),(1545,972878684850667653),(1547,1031430430090764457),(1549,138548666687512),(1550,1139534410984628359),(1552,9224227823600260079773),(1553,7674714824508743729288),(1554,131951596920856),(1555,101167217582213),(1556,16912678936),(1557,126457259827241),(1558,139105000104165),(1559,3837386668332997222408),(1560,604183655912936430039030988932),(1561,138552693219412),(1562,72846230253987597116801177),(1563,12214837302),(1564,7969952822025031950489),(1565,58337533813963676439658654),(1566,124806919266468),(1568,968391031027835033),(1569,1067447680156934276),(1570,981897982156210240),(1571,8892371100950437871782),(1572,3505273226209220026406),(1573,131956697014313),(1574,14228103252),(1575,609131788111892360949530804359),(1576,2064497),(1577,12885934205),(1578,454893802491289620),(1579,8855256897381701705751),(1580,8449437547608159715461),(1581,8892402627797768069296),(1582,16913006719),(1583,495453140528439334),(1584,8523251547150365401238),(1585,131954281275456),(1586,963870386419851397),(1587,59380540940324),(1589,7859218307238809895077),(1591,1139516820879220884),(1593,5839167508),(1594,12080521268),(1595,73753367372096930460573897),(1597,76169742915970285777748092),(1598,138550545735732),(1599,16107601972),(1600,9003074084491283169444),(1601,9076870068535266418886),(1602,73752444949314401467441285),(1603,1966145),(1604,16913399873),(1605,131954817966121),(1608,9261364533069014925476),(1609,9298185943824139460677),(1611,1026930674659663941),(1612,131956697186409),(1613,125357748371561),(1614,131956697792617),(1615,1026937276695650388),(1616,2064449),(1617,1135039062794535017),(1618,1026930678283706420),(1619,1135032463845720169),(1620,98410451886102),(1621,1098979476296319109),(1623,262468981064678267941168398340),(1624,454910296507785241),(1625,4169432588350818648072),(1626,6789217027839052390468),(1628,1572961),(1629,14647012062339038109700),(1631,126459138875433),(1632,9261373529272213880982),(1633,9334921796642577686697),(1636,131953610186806),(1637,184661330094096391),(1638,212945636025492529259076435972),(1639,604169449115414445713342537749),(1640,153825742729892264042935279349066809622534),(1641,869292043318198288),(1642,16913006689),(1643,3726625152843020312601),(1645,34088551653395),(1646,968380035039142047),(1647,46731727372293),(1648,869299739899117598),(1650,1098984424232886436),(1651,9335137994715271078064),(1652,247715573772001300),(1653,139104597409979),(1654,1026932878649893029),(1656,3837386691973973729321),(1657,65289669037080275546341511),(1659,126457260343401),(1660,468429893160902701),(1661,463926291520102436),(1662,247725470047715335),(1663,119860593524862),(1664,869295345544593567),(1665,53199119352651849338519687),(1666,58830852235332),(1667,247725469846462489),(1668,5922721126927988574507789111590916),(1669,328785314934104086),(1670,7932924193449842868350),(1671,279253416822431769),(1672,609136625549340423124380074134),(1673,311992928795602618697247981598),(1674,1080983771162443888),(1675,12953452607),(1676,7969961827575153287318),(1679,959376134184804486),(1680,968391031363379333),(1681,70125667467949770584162437),(1682,307042983687519092713074475052),(1683,609136625549358428175966994566),(1684,574473094970082798742581878982),(1685,73752444949314404689027219),(1686,743151115872550920),(1687,277330607695589446404865884176),(1688,67103352950434537419497510),(1689,11275313192),(1691,8191327264457543311495),(1692,8523395679932774531204),(1693,8523395679932775022793),(1695,25390246441303524251942918),(1696,1098984424232886420),(1697,139102516133916),(1698,9002970483004934602916),(1699,9076798001594171465878),(1700,4612154448320548937801),(1702,1067478469435760772),(1703,2990405),(1706,463901001544548359),(1707,3837386676580274069545),(1708,9298127387684947132540),(1709,30239858483222),(1710,247725470584791078),(1711,130618134431408136),(1712,144296838723706290810476723457673614475268),(1713,563007134804648013),(1714,936845489248256133),(1715,55531041660933),(1716,1013428677844263113),(1717,1013428677307343007),(1720,106115020226713),(1721,2408769074122888558802038028300305586097094788),(1722,106115221610655),(1723,486445941273698340),(1724,138549740429352),(1725,3837377677628094857224),(1726,32040260844939413081341956),(1727,8892375604549595537584),(1728,4888635183343634662821144357437576),(1729,7969862735186191630472),(1730,11275083816),(1731,1080989266169634856),(1732,7785431306752970793092),(1733,609136020532996765652469596294),(1734,423386199433338911),(1735,463926291520200745),(1736,972878684850651271),(1737,247610980104290664207699984388),(1738,959367887847833748),(1739,3837386689776091471910),(1740,73753367372096930460377261),(1741,1080956276592681000),(1742,9003074085041173471396),(1743,9076770979996407218326),(1744,4685972946511357853718),(1745,10810269458237556883522),(1747,572004987136368662),(1748,1035925232349929606),(1749,8892393620598513279152),(1750,31435871794169839217975337),(1751,55531042054164),(1752,1085491220154351817),(1753,1085491220154343625),(1754,3800484172986658922532),(1756,132504104640681),(1758,9002898418264070848646),(1759,238708374383042582),(1760,454892702778163205),(1761,1085497268139319472),(1762,3837386660635610390535),(1764,74357719601440902302261449),(1765,8449581680389965119635),(1766,68010268680582949835628694),(1768,382838957232504861),(1769,8523368657784919343254),(1770,70126147096801536703266948),(1771,1031430429688012948),(1772,8449581680390569533588),(1773,70125630596977422077821064),(1774,132504104542361),(1775,1139534413668286492),(1777,9076770979996205965462),(1778,279253417023758361),(1779,9002984002601856114836),(1780,106115221553215),(1781,571987392802840601),(1782,9076798002144061571207),(1783,8191327264457945768071),(1784,76473561187228334476247204),(1785,9076770979996205637767),(1786,328780366661992465),(1787,70124818773587398310961287),(1789,116561655931045),(1790,32989040254996),(1791,4381525419301844682499234724905092),(1792,8892393620597372362921),(1793,463918595274121235),(1794,70126220906302428560302276),(1795,571987392601514006),(1796,8781695141207319584934),(1797,9335097462319832506541),(1800,3837386668333064380454),(1801,8892393620597305114799),(1802,534855084371945943980223701127),(1803,83016819294246),(1804,876609),(1805,7969898764532966408327),(1806,9076798003793396162710),(1807,9003074085041039106244),(1808,72846340934460285912645768),(1809,7969898764534979698823),(1811,7932955736241568268438),(1813,13503584177088541343783),(1814,752158319288533062),(1815,8523224525002509721750),(1816,7859141737249454194841),(1819,8301940157860812103830),(1820,9224227823600260079763),(1821,1098978926540431508),(1822,7121271931960679497736),(1823,65289853509024612403519621),(1824,423386197419933718),(1825,981901280825409620),(1826,131957436039345),(1827,1098981125765111972),(1828,40878466961410820634091620507504132230),(1829,4949484888639168088682494141178004),(1830,8523251547150365376678),(1831,591805464962424588981524570308),(1832,589329584920792348176835461254),(1833,2576128490155799620174094440783916),(1834,887308094182588581),(1835,1040457421293019305),(1837,981897982155882520),(1839,131956831232073),(1840,423386197889835030),(1841,423386197889835033),(1842,238707824627228694),(1844,69521499588933697965695072),(1845,7859218300091782865044),(1848,252559716987521837668862312452),(1851,72846303896839356083912840),(1852,3837377684775725768740),(1853,391843405828882440),(1854,12953567281),(1855,70124486732196270763475077),(1856,2064624),(1857,10846928735012546469897),(1858,423386199231766547),(1859,968358042658701438),(1860,7859258841835083341957),(1862,92367433310309),(1863,16107159649),(1864,184665178586120209),(1865,65289927187904617560326279),(1868,463918595878494230),(1870,47832447107091),(1873,7969961814929628668051),(1874,423386197419933721),(1875,959367887847833753),(1876,8301994201055266766984),(1877,119860593524861),(1878,138551418560681),(1879,74356870835014338048475289),(1880,16913399905),(1881,1071983720276615337),(1882,2150190453584401461496005454520324),(1883,10604224542),(1884,16912449633),(1885,8265100717857529208985),(1886,15033409632),(1887,16913268832),(1888,131956428759136),(1889,138553498525792),(1890,981897982155816976),(1892,7121267464103569645718),(1893,8523409190731656716435),(1894,572004985123160095),(1895,74357498236005667501957255),(1896,212949263467218831024366600196),(1898,123160269275294),(1899,262463237744553761983627837444),(1900,1652857348336697348),(1901,9076870067985376010409),(1902,8412679160296561352741),(1905,8892402627796626940069),(1907,247607956756593339174915981316),(1908,1008926177124515936),(1909,262470492037476332790507159556),(1910,74356059178275094828253334),(1911,4058752127205888016406),(1912,4058752127205888040982),(1913,999917878961954963),(1915,76473561164705937151852700),(1916,454892702778335252),(1917,8560118009301034123397),(1918,954848886466486293),(1919,7822122081783625695257),(1920,8781690621112601616550),(1921,7933050317332106633369),(1922,549710667369995835210221011076),(1923,2028486098790218399601680219283477),(1924,391830761847857172),(1925,8560329705974398263431),(1929,382841706011574301),(1930,16913006705),(1931,17614096571487847391846150224063021060),(1933,124807321968794),(1934,391847256133091353),(1935,391847256133115929),(1937,38387195256955055276105753),(1938,31435871762645741338026025),(1939,135802035544228),(1940,3837251556495415607321),(1941,454910295165706260),(1943,4990062091780815668180820811907206),(1945,463904850171043881),(1946,468400752277233669),(1947,972878684850643080),(1948,963883583378350217),(1949,1035941177416278183),(1950,454896551270432809),(1951,3837377660034230853640),(1953,81915763957782),(1954,139625333820366856),(1955,454910297112125460),(1956,9297992278594801811480),(1958,860235361274994713),(1963,626461740068109465145184551058),(1964,970576426634427123838486642694),(1965,1031430429822328980),(1966,727940178934492589958258294790),(1969,3837138962656105013265),(1972,14610330271413866733609),(1973,76473561133181838197891236),(1977,1139534414205222940),(1979,1139520663330553884),(1982,172881056005563541084963187352185109266436)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1970206 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x101e10f83d91419 0x101c4f883d313e5 0x10360af8ad8880f 0x52207c7c51841) (w 0x5600680130022 0x1eaa20dcbe5129d 0x2892214c5b10e62 0x1fcc3dd42f585ea)) (q (w 0x38ba217cf070857 0x10fe4898a3706f6 0x3962de80e50bb1 0x34a163c011058d) (w 0x111417140d38022 0x11460898c72889f 0x117620683f3144d 0x1e403a89ef12d6))) (q (q (w 0xb5452044639482 0x7c216aca0b155a 0x282c16a869b07f2 0x1d44f7846307be) (w 0x4042ed41f19482 0x175456c814d0456 0xf7c03c85bd0bda 0x290403a89ef08c6)) (q (w 0x3940eb842e85ab 0x17c40b1836714ce 0x5341f785bd03de 0x1e40cc81f115b2) (w 0x29041ef82d50d36 0x176c03a89ef08c6 0x122c77340e58b7a 0xe242ee802505de)))) (q (q (q (w 0xd9c0de81631646 0x2b4c06881e7144e 0x2b640a683ef01ca 0xf7c0f882d50d36) (w 0x1e42de8a4108c6 0x346533807513de 0xdc456940e5905e 0x16f4505821f01ca)) (q (w 0x58e03c840d144e 0x139c25e83a9192d 0x110c0b141d7896e 0xfba0b1c5bd12d6) (w 0x58c03a89ef106a 0x1e40688ad9029a 0x1214110838083df 0x2b4c3f088350bb2))) (q (q (w 0x7bc25e8ac101ca 0x27bc0b183dd0202 0x16f406885f100ea 0xf740f740e580f2) (w 0x7be03a89ef02c6 0x12f464b82db1581 0x17c424281ef09ce 0x27bc03c85bd0bba)) (q (w 0x321a072c0e500ea 0x20d406841ef8636 0x20bc32c8ad283e3 0x47c4c781f1155a) (w 0x87e0728a0b01a2 0x88671787d71665 0x7bc55642d58e52 0x58c03a89ef03e2))))) (q (q (q (q (w 0x16f406885f1096e 0x2b4a0b1ca7d00f2 0x2c8c417822f084e 0x2b0451387230d62) (w 0x139c25e81d7192e 0x87c2ee848502c6 0x3440728a0b0be2 0x1d42de807913de)) (q (w 0x34618a827280f3 0x1d4080839f1af1 0x274457c85db00f2 0x1d42de80a113aa) (w 0x58e413807881cb 0xa520ebc27f1c99 0x207c03c41ef838a 0x15641ad80aa83e3))) (q (q (w 0x7bc31081df08ce 0x268c32c8c108157 0xe7c4c641df8156 0xe54121824903be) (w 0x44c1cf896883bf 0x377a0efc10103be 0x28cc4a88a3f0226 0x4844b441df83be)) (q (w 0x31bc55541ef92ba 0x393c214421f9432 0x2892139c35d0e62 0x48409142958242) (w 0x77c6394295852a 0x1e434181f10bda 0x38ea0efc0e502c6 0x9f40f243718fc2)))) (q (q (q (w 0xa3e147894c83cb 0x77c1c0ca0918e6 0xc620efc1f102c6 0xf646398a3f0226) (w 0x77c1c080751626 0x77e0b180e503e2 0x4041ec8295043d 0x87c20681ee843f)) (q (w 0xf640ef816303e2 0x2b620f7cc7301ca 0x100c171421f82b2 0xf04489827701e2) (w 0x90c1d3809103ca 0x1f841b98b931956 0x24656c814d06e2 0x28fc048821f1331))) (q (q (w 0x10342038a0d03e2 0x77c07281ef12a2 0x27c41f989f28123 0x77c048894d081a) (w 0x754608409181ca 0x1e0476041d58242 0x1e433986831346 0x7c42f681d483bf)) (q (w 0x24457c80e503be 0x5e40d741d580ea 0xddc48941df8102 0x7961ca83990492) (w 0x1e4341899903be 0x7be0f88a3f0fc2 0x12145bb824b0669 0x139c4128a3d0bba)))))) (q (q (q (q (q (w 0x4dc4898179070a 0x28fc0f78101024e 0x16f40ea899903e2 0x24403a8af901ca) (w 0x75603c86830ce6 0x11c40f7c34f0c41 0x27cc4ca821f88b2 0x39403c868303aa)) (q (w 0x756048807515f2 0x7d214ac449089d 0x36e455441f58242 0x7d40b18079104a) (w 0x1d40488af901ca 0x7d64138a3282c7 0x77c5068d8d1331 0x28fc3f081e51c76))) (q (q (w 0x58c03a8af903e2 0x77e072809103aa 0xb0c178879d19d5 0x28dc14087270296) (w 0x12dc18d8a2d097a 0x1f844128a3d1602 0x7c44898a3f0102 0x7d40ef8127026e)) (q (w 0x2be4072807902c6 0x58e0ea80750122 0xaec161872d04b9 0x20945908a0683ab) (w 0x58c4f9807515f2 0x24603c80e50122 0x3c5a072c61f1c45 0x45c4244163891a)))) (q (q (q (w 0x8a450941df820e 0xe9c5d641e59432 0x395c5fc8eda83eb 0x20a404843718fda) (w 0x1e644d6409180f2 0x1e6455443819332 0x87c50643a99466 0xfbe4cb88291616)) (q (w 0xea21fcc101035d 0x2d453c4407904a 0x79c4a84385870a 0x4ae09585dc884f) (w 0x10be1d38b8905c5 0xe02227c82900f1 0x20944d64381904a 0x70c1d381f888b3))) (q (q (w 0x19646498915044a 0xf5c0bd8e37090a 0x196456744639736 0xa8c0fa446388c6) (w 0x260c4c58225066a 0x22c2428463131a 0x244080811f07f2 0x1e40f8866b104a)) (q (w 0x22a41eb817b0916 0xe120f8c5bd0bb6 0x38dc0f88829104a 0xf5c03c867302f6) (w 0x7c4414838083e3 0x7c61eb80790d06 0xf5c0f88829080d 0x1d41f780790ce6))))) (q (q (q (q (w 0x109a0f8c0790d06 0x24422180791052 0x2c320fac1f10b7a 0x16f422181f51052) (w 0x7d603c809100ea 0x7c40fa8443129d 0x27520f8c0910b7a 0x113c4e98b0b1aea)) (q (w 0x1a0c0f880a11326 0x28da0f8c07900ea 0x7c456c41f587e6 0x79c21f4225829a) (w 0x2b540f38a2c866b 0x8940d7808b066a 0x16f40808b9b0452 0x1e441483d703e2))) (q (q (w 0x8863938220844b 0xcd6516831b1479 0x8962de82250bb9 0x20a441288270751) (w 0x1e41eb82250703 0x28345908a22844b 0xe164148825161a 0x8940cc807900ea)) (q (w 0x4641f98950844b 0x16f441485dd0753 0x4ac112809100f2 0x2441bf85bd044a) (w 0x70472b81f48257 0x20a424584bd0332 0x79a0e0c4b7104a 0x20a40e0833507ae)))) (q (q (q (w 0x16f42f884b7104a 0x4ae09581f100f2 0x70656780b5135d 0x1e41eb812b0701) (w 0x20a41d485da8257 0x16f404880790256 0x1d42de8443070a 0x8fa095c09100f2)) (q (w 0x1e644f541f185de 0x20a441289d51616 0x1d409580a113a6 0x196410b40a180f2) (w 0x28cc1ef822a8257 0x8961ef821e83eb 0x7d417d899d145a 0x2574095896883eb))) (q (q (w 0x4ae08085d503ea 0x27b40fac65913c1 0x47c095822b92e2 0x5342ec85db02c6) (w 0x205422d83ad1e3e 0x1d42f6867b0cfe 0x16f40de836706fe 0x2445b883a108e6)) (q (w 0x209c40f88290142 0x108c23542fb80f2 0xe0605c846c866b 0x26cc115837f0255) (w 0x5342ec85db023e 0xbec2068b0115b2 0x2dc4414881f104e 0xe841b381bd08e6))))))) (q (q (q (q (q (q (w 0x17b403c80910142 0x48203cc0750b7a 0x2b1c552809187b2 0x20a440f88271472) (w 0x280c03a807913ce 0x28603c8acb00f2 0x1e2095c3670e79 0x1e6456141bd9c32)) (q (w 0x6f451c8acb104a 0x16f4050812b143e 0x6f451c422b80f2 0x4ac50f822b07a6) (w 0x1d403c89e70142 0x44c4b540758b7a 0x44c4ae4079931e 0xcbc5fc40a19302))) (q (q (w 0xb547178f010782 0x128c285412b84fe 0x3ce416141bd8b4e 0xb0e1238baa8457) (w 0x2ae56b8b310155 0x1b4a16ac7890dd9 0x1f468142fb8ee2 0x1d7439686d080fb)) (q (w 0xea62a884b0870b 0xfbe10686550969 0x245a1fcc1731375 0x20448a44078102) (w 0x26f4368408b8116 0x10fe4818758884f 0x1b5436880371379 0x118e18582e2889f)))) (q (q (q (w 0xe541ba824305c5 0xd4403e44938732 0x191c32b801280fb 0xae415b80dc86a3) (w 0x375c61e844e8573 0x191432a81da8937 0x11ac3b58620898f 0xbc41154515901e)) (q (w 0x8841bc8ae90af6 0x692115c27f1c5e 0x1f2436a451780ca 0x5e41fc45198f7a) (w 0x5e40b9891687f3 0x146e5fb847e82f3 0x16c418d84250419 0x14862d487ac884b))) (q (q (w 0x3baa292c5a10f25 0x17c22a3c4c30982 0x942ee456b896e 0x165e2c181fc8adf) (w 0x1d744e782f11b85 0x2f541e5459b8e5a 0xde416a82e28b73 0x1fb41d383cb0fae)) (q (w 0xb2e17782ca8c47 0xd743b2829508d1 0x47c4c7462d87a6 0x19c6310846a8c67) (w 0x7be23881ef08d5 0x17c233ec2351ef9 0x18840fc451f8a3e 0x11ac4bc86208cff))))) (q (q (q (q (w 0xdd4364468188e2 0x1a164bc82e31002 0x3a42357c21b1715 0x188423646b78436) (w 0xa744448f688d73 0x1ff45f846c99eba 0x1cee6ba899c8e6b 0x1a120b1c47502c5)) (q (w 0x2722342c4710696 0x2b6a39ec3c31082 0x1e1c0a541c38386 0x13c25a850c8e7f) (w 0x1d4e61082e28e9f 0x203c23487650c41 0x1fce3c387aa8f5f 0x2e23fbc7870f45))) (q (q (w 0x369a40bc46d1842 0x37ec368481982d2 0x1f743ae871f0d9e 0x382c14a484d8d62) (w 0x2146358846b08e2 0x1f7436786e70da9 0x12a412986d48dcf 0x15e02b86f090af)) (q (w 0x21b242ec2530751 0x30b43d287ff0f0e 0x1b3c2508e5506ae 0x1f74358875d0da2) (w 0x1c4438b895f12ce 0x1ae242fc6f71296 0x209c4ae85b11692 0xa345868819128e)))) (q (q (q (w 0x1ae61ae847106ba 0xdc414a834708d1 0x1bdc35c8c2490c3 0xdfc4b0895710be) (w 0x25c235cc96b00ea 0x7d619d871103ea 0x1eb219dc5bd16e6 0x2e4250886d0b3e)) (q (w 0x217e36886cf0ffe 0x1ac43ae8c2d139e 0xcee37b833b0fba 0x21964ed884d14a9) (w 0x1d443288270675 0x1c44550433b8baa 0x1f746f8486f93c2 0x21d66258d8690e7))) (q (q (w 0x19546b586451a29 0x2aa440c861f135a 0x191416348779446 0x2c7432a8d6b10ff) (w 0x2c2c4f088190c3e 0x276a440c8770e2e 0xf5444048839916 0x209442888769103)) (q (w 0x1ae437b88271102 0x1d419d888310ea 0x25c438b898a8677 0x319432c814890ef) (w 0x6dc11488819e6e 0x25410f89a31632 0x220471b488987be 0x206450c81e50c3e)))))) (q (q (q (q (q (w 0x17b42ea81e71112 0xf7c04a821f06fe 0x79c40c8a1283cb 0x209c0f2821f133a) (w 0x79635c833b07be 0x30b44e787cf10bd 0x2a8a19dc75d0fba 0xcec55e485f904e)) (q (w 0x2794440ccbf0e2e 0x79c50e48898dee 0xf7c10f89a71032 0x1d40f28a731112) (w 0x3a3455c41e58d72 0x2194445c33b1113 0x1c5c568488d8dee 0x2236446889193de))) (q (q (w 0x2256554870b1541 0x196479b81e703b9 0x2ab458b82291c6e 0x29f404a83df043e) (w 0xdfc2f685d51d1e 0x2b042ea888d1bba 0x77603a86b903ca 0x252c19d871112bd)) (q (w 0x27fa0f2c6f712ae 0x8a61ed8af90e22 0x1ae64ff871113a1 0x27da114c2290ff6) (w 0xcec36886cf10ba 0x8a43ee86b10eba 0x1d437b85d503ca 0x1c5c4b341e583ba)))) (q (q (q (w 0x1c5c4e842299296 0x315c6d3489d940e 0xf6c3388851135a 0x1bdc41286b10582) (w 0x794114889d10ea 0x11c20f2c1dd00ea 0xd744a6822987be 0x21460f281dd1b72)) (q (w 0xb0c42a88710579 0x22763588c170496 0x227409088271129 0xa3437b83f51626) (w 0x1d40f281dd10a2 0xfd637b888083cb 0xfd44f2812110bd 0x25845398a0107b6))) (q (q (w 0x7960ee807503ca 0x214637b888b14f9 0x2234560485f9122 0x282c44e8c989103) (w 0x2b041ef86f71bba 0x7740f2896b1102 0x1b3a0eec0750baa 0x21344f141e590ba)) (q (w 0x1b3a42eccf713d6 0x1d7412683a98752 0x222e3ee86b1070a 0xd74445822912bd) (w 0x288a44ac6f70baa 0xb0c4d6881910c2 0x259c35883df043e 0x218637b8895193a))))) (q (q (q (q (w 0x225637b888b1935 0x21862ea886115a2 0x218472f8ddd12c1 0x1c6c38a870f10ba) (w 0x1d40ee85d509ce 0x259c19d895e83bb 0xcec4f1486192ae 0x2692454c9db13d6)) (q (w 0x288a456c99d0676 0x37744d6881903ce 0x22a413283df043e 0x1be403a86f710c2) (w 0x77403a87070dfe 0x79c382807483cf 0x20045db41dd83ba 0x3bc3ad41e7838a))) (q (q (w 0xf2c1418752843f 0x1b46af42658fda 0xcee395833a8ea7 0x339a430ccc30529) (w 0xcec50d48af8b62 0x2a8245bca131446 0x2aa453788b98676 0x9946af8982917b)) (q (w 0xd5c036880106f2 0x33c23689390172 0x99619d88ad0896 0x133434885970dd5) (w 0x112c32a86451a2a 0x99455a89ad0d62 0x1c4437b83f50fda 0x322a132c7070e2e)))) (q (q (q (w 0x1c1c1468a7310ca 0x99613288bc8b2f 0x992432c7170e22 0x165c1fa888d104e) (w 0x5340af8159116e 0xa342ea811915b2 0x1d438387170e22 0x281c19d86b884cb)) (q (w 0xfd638b828d13ee 0x22da2cbc28d03e9 0x1c440808c6f081a 0x1d413283f50e2e) (w 0x209c432873a8d73 0x22dc13283f5079a 0x564388871702be 0x217c03a8ad9029a))) (q (q (w 0x99603a828d0d72 0x165c4bd833b10ed 0x1c4414688bd0cb2 0x214456843f58e2e) (w 0xa3408983f50ce6 0x99463980750e2e 0xfd6310838084cb 0x4c00680111219)) (q (w 0x18b420689f08b2f 0x281c4fe835d1b56 0x209c20889d113ee 0x104613280750dee) (w 0x274a0fac11303e9 0x994208840d0f0a 0x2aa2316c4111b72 0x209c31689eb0122)))))))) (q (q (q (q (q (q (q (w 0x104641282650822 0x29f2316c6f91581 0x214235ccab90676 0x1cee568807508ba) (w 0x7c65cb81f115bd 0x1bfc2ea845d1101 0x2b0222ec0750e76 0xf6437b8c99113a)) (q (w 0x1046208845c8e77 0xa3e0cc8119051d 0x31ca22ec8151e3d 0xa3e2088673051e) (w 0x1e943c9888b0bad 0x2d243b285a10b62 0x11b43228621089a 0x22f4456835d1396))) (q (q (w 0x7d42ed485f9152 0x1ad433985bd1b72 0x175442f828f00ea 0x1a0c13280750dee) (w 0x281a0fac4110ce6 0x7bc51183d908ba 0x7d44f589ad07e6 0x2094208868304ca)) (q (w 0xa3e2218a0a83eb 0x7740fa84118b7a 0x1ad442888748887 0x7ae03a870b03d6) (w 0x1ae456886ff0e75 0x110c03a81eb13de 0x7ae0ee826503ea 0x10320fac6911b99)))) (q (q (q (w 0x222c500426588ba 0x110e37b8ca5140e 0xfcc50d888b1439 0x117603a86f70baa) (w 0x1c1422e83f31445 0x1c54387871b10ba 0x9942ea84e700ea 0x1c3c382885d0886)) (q (w 0x175403a871b0e2a 0x7760f584e703ba 0x126a221c9cf0171 0x2ad222ec3d90496) (w 0x175442e845d1b72 0x1c5438d87e109ce 0x77403a86f70e1e 0x225456041dd83d6))) (q (q (w 0x1c3c42e870515a2 0x139c38a871b03ba 0x7762ea807503d6 0x1e943ff87871889) (w 0x1b3c17e8551185a 0x1d7435886d10a0e 0x28d451e8a370fba 0xa3438887170e0e)) (q (w 0x2c5421241eb8dee 0x27544138a2d1466 0x7744a8807503d6 0x1cfa24dc1dd18c6) (w 0x1954622470b899a 0x28cc385873b8c8a 0x28dc1328bcd104e 0x7ac4f986f70df2))))) (q (q (q (q (w 0x126c0ee8a2d00ea 0x209c4578a3284cb 0x99451a89cf05e2 0x28b403a81eb13aa) (w 0x9960ee8c6303ba 0x28f451a888b146d 0x139c38a870f0e0a 0x275437b85d504ca)) (q (w 0x7ae0ee807503d6 0x2902132c4a10ed1 0x2b720f5c1dd03d6 0x2d0c0a5879f0bd2) (w 0x49c48984d50502 0x25452f8493026e 0x27543f089511626 0xa9414f80b08937))) (q (q (w 0x167c3c3870b0f56 0x25dc3268661188a 0x167c3f940b18226 0x126c0588c72853f) (w 0x275437c8a370d6a 0x28b40f586f70e22 0x2c60ee80750e1e 0x31143c4859f0f45)) (q (w 0x30b44e787ff05c6 0xb0436784a10eba 0x1c1c5168a370d62 0x1d743f086f70e36) (w 0x17a63e78c2c8937 0x126c4ea824b0da2 0x1bdc0588a350eba 0x7ac3f081dd00ea)))) (q (q (q (w 0x28f44128a408163 0x2c60ee80b103d7 0xb8a0eec78719fd 0x1e1c6e4449b8eca) (w 0x1da637e8d768e7f 0x141e28382fd0da1 0x1fce1b5836912c9 0x1f3c400819f05c5)) (q (w 0x217e38f8d9c90bb 0xe1a031c063034d 0x18fc2e948658462 0xde45b6840301fa) (w 0x100e033829a81fb 0xfe231fc61317d5 0x1c9438543f982f6 0x122638684888e17))) (q (q (w 0xe121ebc3d716a5 0x1f9442b43858fba 0x67e3f6819e8e1b 0x32ba39fc7250e7d) (w 0x11d46c9447988f2 0x21d63838c2e90af 0x344243bc7131b59 0xf7c09048818fd6)) (q (w 0x109630f84248243 0x28a154c4770551 0xf640e940a3801e 0x2ae1ec80aa83a7) (w 0x11722a3c4770a8d 0x9b4708445d8fca 0x8ae393822a9117 0x3342342c7dd0d09)))))) (q (q (q (q (q (w 0x8dc6da47398e72 0x14563ee8514911b 0x39ea051c5330145 0x1c2455e489580e6) (w 0x1e2c3d547198e32 0x92c1c2489d8b3e 0x22b62118f329153 0x22de3e387d30795)) (q (w 0x15ae2de856b0635 0x395c115857b077d 0x1cac584422b9d66 0xb8c3e782c0877f) (w 0x1e8c19389cf185a 0xe5c1288328864f 0xca61b987e1185a 0x1c7c35881e510bd))) (q (q (w 0xa220f2c75d0fc2 0x1c94385829f0642 0xc9e19388ae8643 0x6da463c3d50f31) (w 0x1b5c28284a914c2 0x1dac40787cf1756 0x11ac22282950f2e 0x12a63ee83d508e2)) (q (w 0x141600483210019 0x2fd2465c7750ddd 0x2e844ab48cd8fc2 0x252c0898970919f) (w 0x234e3198a0a91a3 0x261246cc3db0ff5 0x2c246ec9610226 0x29544ed48e187e2)))) (q (q (q (w 0x278c37c89e491cb 0x20a447048e9997e 0x20a444848eb8162 0x239438789e291db) (w 0x20a444448e594aa 0x30b2477c0750162 0x1fb435882c110ba 0x27bc3838ac091eb)) (q (w 0x33dc2d8832691ff 0x1bdc477875d11ea 0x115c1f283e700ea 0x220a193c8eb0162) (w 0x23b21f2cc8b1b36 0xc9e03a80b1064e 0xfc21f3c7c1101d 0x27bc38d8a7d115e))) (q (q (w 0x1d437b85070162 0xfc63ee875d0d62 0xc9c05883d11052 0x1cfc67f432791de) (w 0x12c2283c7c70ffe 0x2dec3d384f50a96 0x1e2416a86eb050a 0x30b43e3880105c6)) (q (w 0xe419383e10582 0x1754358885f0d9e 0x1d405884570dee 0xa16477875d0fba) (w 0xa14058882911fd 0x321c058428580ea 0x23ba142c285064f 0x19140ee43e187e2))))) (q (q (q (q (w 0x79425085b10f46 0x23fc35883e10d9e 0x1f7403a86f70baa 0x20a447588ef0eba) (w 0x234a0f2c3270162 0x128c20943e18cb2 0x17d425b8d8107e3 0x6140c58917011e)) (q (w 0x188c1eb870b029a 0x16f42ea85ed04fe 0x1bdc0f285b11692 0x10344b5418580ea) (w 0x117c572418b8ad6 0x5b44b5815f15be 0x614513818b0cd6 0x1c3c3ca81e50162))) (q (q (w 0x13341f8416d80ea 0x25ac18d820d07de 0xf840b689b10412 0x175455c8c9b1416) (w 0x238405881e500ea 0x6163168ab882db 0x6120c5c85b1545 0x2c4414807502da)) (q (w 0x21b42d887f682db 0x23ac32286550962 0x1ac442f86cf049a 0x79403a86f70baa) (w 0x8260b6875d0fba 0x29f445789cf05e1 0x8244758ac10e0a 0x20a403a81e502da)))) (q (q (q (w 0x1be4539416d8162 0x1c1455742098e1e 0x266a104c20914e2 0x20a4169420d8026) (w 0xf5e05888eb18e6 0x326c67f84cd0635 0x79403a86450caa 0x2c441483d711d6)) (q (w 0x1d41eb84250412 0x120a058c8eb03ca 0xc6e0088013001a 0x2c412585e90709) (w 0x2c619381e502da 0x5b610887fd126d 0x250c5688725019d 0x2a2c479893283cb))) (q (q (w 0xe161a6846c864f 0xf5e36483690715 0x7f21f0c711148d 0x390a1f7c691017e) (w 0x2d521f8c6450caa 0x372206c6b10e42 0x104e05f81fd0ae6 0xaf477d830504b9)) (q (w 0x9fc3f68e4888bf 0x194432c897c8947 0x102420a889689eb 0x37042478b348ad7) (w 0x122446b4623847a 0x18b600e86c08913 0xe22364c3790795 0x171473847f786d2))))))) (q (q (q (q (q (q (w 0x220e2d18e4290b7 0x39042f9843910b5 0x57c1d084731cc6 0x22be02485f690b7) (w 0x12ac008801308f9 0x20f47ac44ad895a 0x238629f84ee91a7 0x89a031c15d00c5)) (q (w 0x216a0aec2370462 0x89e0af8e41115e 0x245a42dc2111251 0xd9c0ae48af86f6) (w 0x14ba0aec3a108e6 0x9845b3452f8b8a 0x160c02e48eb8872 0x15aa02ec4db0dea))) (q (q (w 0x5ac67e48ed908e 0x23d614a875a91df 0x15ac084811b108d 0x243654384f51203) (w 0x3cf2487c7dd10bd 0x8dc35f491d86ce 0x1eb43b28294923f 0xb5c12c492d88d2)) (q (w 0x1f4c3ec88091d12 0xcec1ca8399119a 0x23363ef8ebb07b6 0x12943958e1f1bb1) (w 0x37024b2c7df0eba 0xdac69f411b8236 0x209c747496f871a 0x26161348e4092ef)))) (q (q (q (w 0xeba4c9c11115d5 0x19da4d9c36704d2 0x165435049bd890a 0x15c40518f2e9393) (w 0x1ea43e387cf0ae6 0x18842268765101e 0x272e3c388c708da 0x273637c87050d71)) (q (w 0x8a617c822912d5 0x27fe6a1835d1362 0x25aa4c2c1691309 0x350c4d882f9118e) (w 0x27fc4f78985144e 0x26c42f686791582 0x7745c349ff904e 0x2816324865b0d42))) (q (q (w 0x8a66a1835d0451 0x17c2428c71b10a1 0x1afc27485f18f6a 0x29f42a482371496) (w 0x1ea4392871f0e92 0x19240ee869b140a 0x1a842c388270cb6 0x2dbc12f870a940b)) (q (w 0x110c2ca854914fa 0x33fc502833119a6 0x1a6c324865b0d42 0x263a502c8270f2a) (w 0x214432f8a05040a 0x26c44ff822913de 0x8a641385ed0cf2 0x264c5138ce114ed))))) (q (q (q (q (w 0x25ac32f898f042a 0x27fe0f0822506ba 0x3384510c8f31285 0x78408889930d6e) (w 0x11b41988b6e9457 0x3ccc6cb84230d72 0x291e4638a2704d2 0x291c4b582151455)) (q (w 0x291e4f78ac111fe 0x8644b58cd31395 0x196c5028cff042a 0x1f7c52388510c92) (w 0x263c4ff89ef0f2a 0x86641382290cbe 0x11b44e184431571 0x3ccc1d784230bde))) (q (q (w 0x231c513836704d2 0x27bc5608a2b12d6 0x152445d8a7c8bdf 0xcc466984430642) (w 0x33fc46389cb0146 0x28ac324865b12d6 0x19ac34f85ef10a2 0x27bc32f898f0432)) (q (w 0x1f7c413822913fe 0x32e44bb87950d36 0xd741ec84688147 0x25ac2118e628433) (w 0x26144f78ebb0432 0x29f44e482ce8453 0x192432d8cff0e16 0x36412f83ad0846)))) (q (q (q (w 0x5a41148ac11c82 0x197c4c782050d36 0x1e1451342059416 0x25dc33c89b1040a) (w 0x209c05185ed1416 0x108c73042059062 0x8161028cb88453 0xb3e5058b271199)) (q (w 0xb3c4b5815f0d5d 0x250c13486fb14fa 0x2c410c88f313de 0xe5a2f7ca0b0d36) (w 0x29f233cc3d90486 0x163c4b58d97059e 0x9a44e6869b0162 0x27bc13489c31892))) (q (q (w 0x113440487d30cf2 0x17bc2118621088e 0x13c2167ca0b0fbe 0x23cc4a1859500e2) (w 0x17be6a286d68b2b 0x27bc2ca862104a2 0x12f43e787d31152 0x2ae435c875d185a)) (q (w 0x282c3ef89cd059e 0x18843e98678859f 0xd741ec82190f5e 0x7940398a7c8b2b) (w 0x57c3578215034e 0x27bc35a88d912d6 0x192432d81dc83cb 0x1d7438f84430f4a)))))) (q (q (q (q (q (w 0xb3c56081e51572 0x282c2ca865f131e 0x110c12c41e58fbe 0x34040a082cf92f2) (w 0x289c04e83cd01d2 0x282c4bb859503ca 0x209c05187df100e 0x28e65c82051062)) (q (w 0xdcc6808cab059d 0x7962ca83cd01d2 0x2ab2102c65b19fd 0x1a7e05182cf8ca2) (w 0x44450c83d512b9 0x1ae61c3838d06ce 0x23ac59188ef1201 0x2a9452686b906ce))) (q (q (w 0x8dc1ea8a190d73 0x1d4c49b46d793c2 0x4444d1844b11e6 0x1b5c1f1895d05f2) (w 0x2784550865f1302 0x194434f80a313fa 0x28645b889a28daf 0x28c4fe87990f02)) (q (w 0x1b5e32886d70d3e 0x217c23688ad1545 0xf5450c86b9045e 0xbe43a289a28d73) (w 0x110c35c83e312ba 0x197c4c089e10fbe 0x11c235cc9fd0eba 0x1ea235cc6b90886)))) (q (q (q (w 0x194435c46fb8afe 0x1a7e051869f0dae 0x28cc35cc8291559 0x194434f80a30daf) (w 0x39a4408858e8d3f 0x1d4e50c89e11546 0x1a0c0b4843b1cc1 0xf34655825882d3)) (q (w 0x23ca3d7c37301d2 0x8444d189370c42 0xd8405d48118402 0x29bc49b859f0642) (w 0x69c02f807300da 0x28643a9815f1022 0x26044f087df0f5e 0x23644ae8ee90cbe))) (q (q (w 0x28c55088291466 0x268c0808f088f5f 0x79463783cd02da 0x24dc10881a682db) (w 0x1ea453785a500e6 0x1d4c0af87870e7e 0x1f1c3e7816d1432 0xb641ab87651012)) (q (w 0x23644ae87af05ae 0x1f7c324865b1dd2 0x2a8432f898113c2 0x1a7c55688291466) (w 0x4ec570416d8146 0x2a8c25e84f08ea7 0x1e943d4871f0b0e 0x17bc12882e30f16))))) (q (q (q (q (w 0x3ba43a9895d00e6 0x1f3c3e987ff0cb6 0x30b422189cf0e36 0x1ad43ca87df117a) (w 0x27840b686d70eba 0x1b020b6c69f0146 0x1a7e3898239091e 0x28620b6c65102d9)) (q (w 0x345c78f475382d2 0x1e2c55d8a188f17 0x37744ae82f91346 0xd7432f898113fa) (w 0x21843a947af8146 0x165455682191346 0x28c0b687df0f5e 0x1d4e2cf851082db))) (q (q (w 0x5b6051816d0dad 0x1ebe324865b1dd1 0xb0c1788e1305c5 0x1cb43ae87cf1002) (w 0x20461088df48587 0x25aa428c1111bf9 0x19440b64861884a 0x2b543da86e082db)) (q (w 0x20860af88208dc3 0x22a655488251559 0x2082051c16d0146 0x12f4410416d84d2) (w 0x30944b548bb84d2 0x7ae64381ea917b 0x380c3bc85c31dd5 0x194405147799d32)))) (q (q (q (w 0x233607781428147 0x29ca4c2c7930f51 0x1c6638c8a790e06 0x27ac4ed870113c9) (w 0x28c5de47018e32 0x2c40518a810162 0xe1c477890c8e33 0x8dc47583671646)) (q (w 0x1aa2486c0b1148a 0x18941f885a10d22 0x267c48689f911b2 0x2a3c38c89dd02d2) (w 0x28c0588a830bda 0x272e08081a49393 0x28c4ac82f909e9 0x1d144cf49cd8162))) (q (q (w 0x8dc14e8331139a 0x273605880a313ba 0x4044cf838309e9 0x27e40f2cc6f03ca) (w 0x231c4ac8073139a 0x277438789c9142a 0x2c453587191506 0x24344ee49c98146)) (q (w 0x1cc4e6490d8162 0x243450a88c712b2 0x1c3c54789c9164a 0x2c44ee8a8314d6) (w 0x2a3a4e4c7190146 0x27244f2ca2f1052 0x2a3a4e4c0a30162 0x27244ffca8b104a))))))))) (q (q (q (q (q (q (q (q (w 0x1ea24e4c0a30162 0x204c5f14a058eca 0x28ae0af84bd1592 0x205411381150c45) (w 0x27e44ac8a2b1e3e 0x5a44cf81d3044a 0x28c5478829145e 0x28ae146870f0162)) (q (w 0x2a3c41483f3145d 0x2c40518a2b142a 0x2a0c53589c913fe 0xfc24e4c0b10146) (w 0x2fec28f4a2b8f0e 0x147e13484bd0e36 0x147c4fc84431ae1 0x29ac25e816d12b2))) (q (q (w 0x2c44e48a8f13ba 0x7d41f8451f8146 0x267c22581a5029a 0x1cc38c82f90222) (w 0x28c05889dd14d6 0x3d5c0778328948f 0x291c4fc83cd18de 0x2854463862512b2)) (q (w 0x25f44268a850a3e 0x1c644e485ed0cb2 0x2c44ff80b10146 0x2c405189e50146) (w 0x1eb42d083f08653 0x147e3ae872d06ba 0x1c644e480b113fe 0x2c44f280a30652)))) (q (q (q (w 0x9a417043298146 0x2a3c486871885c3 0x243605180b11506 0xc8426680c30b09) (w 0x1a447918a851456 0x25640b4899f07e2 0x277448689f911b2 0x2a0c38c83290b62)) (q (w 0xe8405180b1151e 0x2a24198866e8187 0x1ee41b5890508da 0x267c77c82f70896) (w 0x19644be82f90222 0x201c6c78c670a8a 0x8dc38c8711148a 0x241605180b113ba))) (q (q (w 0x24cc1ac8295064d 0x2a1439289cd00da 0x25642d88795120a 0x30c50a8711118e) (w 0x277454183290e32 0x792193c0a30162 0x256419389f9164a 0x2c40618a15118e)) (q (w 0xca419d87190146 0x279405180b113fe 0x225a061c0b10146 0x3c7c1368847086a) (w 0xf4c4888a1501c2 0x360422f8085011e 0x121412f84b70986 0x8f435e89c515fa))))) (q (q (q (q (w 0x17b41bf8c670476 0x1cc41ae8a87148a 0x1be435689590e92 0x5a450a40e19506) (w 0xf640e9892d133e 0x36ac2d880e113f2 0xd7421487750e62 0x28bc4128a8b084a)) (q (w 0x1c640618a8f1052 0x38605880a30652 0x384542829f07e1 0x28bc545835d0e62) (w 0x28c5478829104a 0x30c38c83290162 0x27fc28f89e481c3 0x2c438c80c301c2))) (q (q (w 0x66c62f40a38146 0x386392829e8187 0x2baa0cdc49f1dd1 0xc043b741e5842a) (w 0xc061438e4c853f 0x3bc2193c61d1bb1 0xf6c27d43298eee 0x3cf44b78a4e86b3)) (q (w 0x1a452c445f846e 0x147e0ee87aa89f7 0x1c6608a81051091 0x282c055c13f0155) (w 0x1dbe4d88a41131e 0x1dde39784a50a19 0x18b65e0823d0c59 0x1b3a482c71514f9)))) (q (q (q (w 0x2b422a7c54f0a96 0x342404905920a 0x2b043828a7c921b 0x25be25e8b9e925b) (w 0x14224e2c57d01b9 0x25aa4e4c51300a2 0x4a420349cd964e 0x279660981b7080f)) (q (w 0x28ae2cf85a90019 0x3a12317c06b0c5d 0x48451e4a478b8a 0x8040d34121940e) (w 0xd0c7b14a4b82b2 0x29462228bb6949f 0x9fc1e787ed181d 0x29860c18bd694b3))) (q (q (w 0x299611b87131cf1 0x23da539c14118b1 0x23de008800d0026 0x29de2e3860d0c01) (w 0x209451c88c71585 0x16e40fe4a899052 0x2c445fe87d903ea 0x7d60c187ef0c2a)) (q (w 0x261a2dcca89143d 0x4640888a870cbe 0x24ec22588f29513 0x261c10082111352) (w 0x1cc54481a90cb2 0xf341e98a0313ce 0x23da544ca750f32 0x19546d98c0d0d12)))))) (q (q (q (q (q (w 0x2a945618a890c26 0x209c4128ac71472 0x2a264b1881f1052 0x341254cc18f07dd) (w 0x1e1c6414aa78916 0x2ad63e18600955f 0x2aee322865511ed 0x2a5c56585b91511)) (q (w 0x16ec30545b9943e 0x2a265ac85da943f 0x2d9c51dc2611475 0x26dc53d47f58fea) (w 0x2af65558a8d156e 0x17c23abc5450ead 0x103a2b0c5630ac2 0x10646e8440f8f7e))) (q (q (w 0x2a6c4128a9e8ac7 0x1812561c0b10be3 0x28c53f4acd8f7a 0x2b6e0518a3095af) (w 0x2a6a56ec8251515 0xfcc4e84ae1904a 0x25cc10081a900e6 0x6a2573c9f7132a)) (q (w 0x3a444ed4ae9924e 0x29aa574cae91262 0x1fea578c93300de 0x11aa57bc3f3079a) (w 0x3a41e68251052a 0x3bc60e891a95f3 0x21041e183c10fde 0xa54234844306c6)))) (q (q (q (w 0x3a401a837304a2 0x21061e687fd18de 0x2c060518afb95ee 0xa72583c4cb0c01) (w 0x8dc0398bc3061a 0xc346d98a6a861b 0x1e5417b88fd1086 0x1141eb42f78222)) (q (w 0x2f0c24781a51d6a 0x1aa43098a6b00e6 0x2a2c52789330b46 0xda4360854505ee) (w 0xf8477c85890f6e 0x4443888237148a 0x27e427a83f10d1a 0x29fc4ac89dd1506))) (q (q (w 0xe842dc88070ca2 0x2b7217bc0a31602 0x132c30087d1185a 0x1fbc30983f10d1a) (w 0x112c1f7430d951e 0x8040a68933133e 0x4440d481a50422 0x29ac03984f507e2)) (q (w 0x25644fc89dd061a 0xbdc0518b0114fe 0x1ea217bc3f30ca2 0x31bc4fd430d8af6) (w 0xda605881010232 0xbdc05883f315f5 0x123e1b08ce687af 0x17c2421cceb06a9))))) (q (q (q (q (w 0x1cc53685b3091e 0xda40d4806d126a 0x2c41f989df12b6 0xda45c1448f85ee) (w 0xfcc2478edd12b6 0xbdc05883d713f6 0x1f74421846c891f 0x84449a8b831dba)) (q (w 0x8044d0844b0162 0xda41f9865912fe 0x2c41eb89fb12b6 0x2b82247c48f05ee) (w 0xf845498a9f0eba 0xf5c4fd83f313be 0x123c4ad83690e92 0x2c1a1b4c2f70162))) (q (q (w 0x2a621ebc68d0c26 0x80449c89a50896 0x260c08981a90422 0x123e5bf85de87c3) (w 0x2dfc2478f2b171d 0x29c403983e0891f 0x32c44f143e1891e 0xf861f0897113b6)) (q (w 0x85c4a58f2b12bd 0xbdc57b83e1129a 0xf8632c836907e6 0x175c0098f57091d) (w 0x19641f082c71cb6 0xbdc2ea86450caa 0x2d6c4ed43e187e6 0x24a2247c1a9124e)))) (q (q (q (w 0x112c0c7821107de 0x25cc0398ae70352 0x25344e884c713ee 0x210432c821706d2) (w 0xbdc05883f307c2 0x81c1aa89209087 0xf2c66683790402 0x69414d825f008a)) (q (w 0x249e19883a10352 0xd8453e882514f1 0x11b44938b5b00e6 0x8d44a485db0b82) (w 0x105411f49279706 0x16fc46b838910fa 0x176c24684870f72 0x275c2ae8b830bbe))) (q (q (w 0x21f6163897113b6 0x1cc4bd82011339 0x63c494c1a3034a 0x27143054935829a) (w 0x11942cb868d0b46 0x123c02f873500e6 0x249c2ed85bb0352 0x210c43e87ef126a)) (q (w 0xe842dc86b50caa 0x196410b83690c8a 0x2c41f983e11082 0x32044d3448f85ee) (w 0x333414a82eb0ed6 0x1cd622587dd0742 0x3ddc00a855d02c5 0x123c39a820102aa))))))) (q (q (q (q (q (q (w 0x3b424287b50b7e 0x8d44a485df0bb6 0x112c4948b83045e 0x1a6c43e8935124e) (w 0x1fbc1d085b90c8a 0x85c32a86b506d2 0xfcc1f088410cb2 0x3b642182f70162)) (q (w 0xf961f2884d19ed 0x259c371884d12c1 0x98c14d83370626 0xe2445380670ad6) (w 0x1ee43da85bf08f2 0x8d42ef85db090e 0x396c4a2855d1706 0xf94116894b12ae))) (q (q (w 0x210c1f280ed0baa 0x210432a8659042e 0x16e42ea864507c2 0xbdc1f983a10162) (w 0x3b63098d6880cf 0x52131c06d1e89 0xf3432c84c71cca 0x266c131892f0ffa)) (q (w 0x1804303868f029a 0x4c00680a70902 0x195407682c70022 0x184c3f783f30c8a) (w 0x239a17bc36900ce 0x34540b3847d014e 0x184c0088013001a 0x19540768e5a8627)))) (q (q (q (w 0x19141b4806705ee 0x19c30f84a880cf 0x304c009814885ef 0xf540c180ed109e) (w 0x2b0c4ff41498c3e 0x195432c8149118e 0xbdc3fd86510c8a 0x2a4a0a4c06707aa)) (q (w 0x52217bc9df0e22 0x2c4721414987e6 0x231c56141d983b2 0x2be446c433780ce) (w 0x29fa1b4c06707e6 0xcde32880a3066e 0x60c4278c131ae5 0x1ff41b483370c2a))) (q (q (w 0x524328865907e6 0x1bd2033c06707aa 0x5263f586010faa 0xcde2b8801109c1) (w 0x2d2c134843b0765 0xb1c0b380d306ce 0x1954263800d19fe 0x2b021b4c14d0c8a)) (q (w 0xd9c4d989a71c0e 0x332451342ff85fe 0x280217fc2ff0767 0x282c4e88a070652) (w 0x303438082ff13e2 0x5f40a6806706d2 0x191435483370c06 0x37fa17fc6150caa))))) (q (q (q (q (w 0x4c00683690132 0x19c17f868d0022 0x191432c86550c2a 0x2d2c7038cfe85ff) (w 0x2641b38dff029a 0x44009800d01a6 0x195430a8067098e 0xa6a04cc6450cb2)) (q (w 0x24ac51180710686 0xec21a1ca1313a6 0x2eec50589950876 0x349c12f86f70686) (w 0x5340be81810292 0x180430185750faa 0x303434684d70d52 0x19c17f87eb0132))) (q (q (w 0x209467f40998c2a 0x1fac1b442ff9a2a 0x11fc2408f050c02 0x1a9443480110026) (w 0x191432a86150b46 0x58420486d88687 0x2d9c1d68dfd04ce 0x2e0c11a82370462)) (q (w 0xda61b3811f0876 0x34c00a8cff1336 0x44009800d058e 0x1aa4605868d1576) (w 0x195430a806708e6 0x2621f0c6450cb2 0xd0e2ea80670686 0x1aa41f0868d098d)))) (q (q (q (w 0x2621a1c6150686 0x19441f8868d015a 0x2b204cc3430c2a 0x9a40b340ad8d1a) (w 0xf941448e51052e 0x391400882c701a6 0xe5c11786c5015a 0xff41ba8685101e)) (q (w 0xc8c32282e306c6 0x25e4221846b0caa 0x35c446c83db0662 0x19c04c86510fc2) (w 0x31d409040998c2a 0x59e32a800c8243 0x11c41ae88251a29 0x19540098011122e))) (q (q (w 0x2641ef864502ce 0x53457683b282cf 0x2ad21a1c4230c06 0xd0c09043e18f7a) (w 0x11ac048806708ae 0x15c4606809907be 0x18540b3868d0d52 0x191432a82fe8133)) (q (w 0x2640b3c0ed0243 0x76c21d8b668687 0x1a3c46c82691336 0xe9461a8313058e) (w 0x33fc1a18795084a 0x4406980a708fa 0x1954076800d0026 0x26603386450132)))))) (q (q (q (q (q (w 0x53476282111b7d 0x302c30180150b66 0x37ac4cd868f0cb2 0x2644aa86130c8a) (w 0xb1a0edc0671376 0x53419483438122 0x1a3c0c943e58dfe 0x184c3f58b0f0c02)) (q (w 0x10ec27e8342891f 0x2554322868f1336 0xd0e03389bb0132 0x180c1f28db31a29) (w 0x19140ed89f50686 0x26ec24789d90c26 0x245c298809900ce 0x420edc645014e))) (q (q (w 0x19140ed834381da 0x76c1a1848083b7 0x1f1c66041db8c8a 0x3432a81da8687) (w 0x3b40edc6450026 0x181c31e869687cb 0x62423e448f8c06 0x106442844a98322)) (q (w 0x69c00c81a28d0b 0x9bc26188208033 0x389c15283c484df 0xe9e3f783a7031e) (w 0x38e2261c44b0c61 0x105c43246319002 0x10402186e48d4b 0x18020dfc1bf034e)))) (q (q (q (w 0x1802371c7cd0fb2 0x245a380c47f0902 0xde405c47359052 0x170c33d8ad48ff7) (w 0x124e1ec84928cf7 0x1ff653287b51e8d 0x223a420c0a313f5 0xa5a421c8c90406)) (q (w 0xbb6119876905da 0xeac02180eb1da1 0x222c16f88750762 0x1d74487404384d2) (w 0x436086874681d7 0x7f23a3c5c10bb5 0x4643fe48518afa 0x21a6462849890cb))) (q (q (w 0x1fbc0c7844b0795 0x18540be8b3c90fb 0x2ce2d980b2911f 0x211a453c81f1229) (w 0x1e42464c107022e 0xcb637886eb065a 0x11c246cc0730cc5 0x245a3cbc46b0f2e)) (q (w 0xf54627490f904a 0x1a246f6492782fe 0x24ae09c85ea9253 0x492497c1051079) (w 0xe84239845b1e3e 0x116e3a085d8824b 0x87410582150edd 0x1d0626b8aae843b))))) (q (q (q (q (w 0x21b40ee859f1dc5 0x144c2da89428edf 0x17aa49ac05f00da 0x1b2c12d49559c96) (w 0x12946ea46cb8072 0x37c2bb80d492e3 0x266e3af86ce92f3 0x38724b8c9711bb1)) (q (w 0x101c0d949a18d26 0x6e2203c179036e 0x101e20381390056 0x271616b82d91875) (w 0x1f448b812d0385 0x61c0c6891680fb 0x3bb41bc82e28387 0x275e0888b2293a3))) (q (q (w 0x3bc3f7804d0325 0x18241eb850b0386 0x190c0538cff0266 0x4ce30785c70c9e) (w 0x1c6c3588f0b13dd 0x276653e86f7125a 0x1a34344864f19fd 0x27bc126891693c7)) (q (w 0x276653e871b13b2 0x2b4c59586490409 0x18224fac82d12ee 0x4cc3218cff1d0e) (w 0x27d455641338c9e 0xb4425280350266 0xb3c6504133951e 0x1cc71e8a411972)))) (q (q (q (w 0x4bc1c889ef13b2 0x29f41178a8f0496 0x37f451342cf8266 0x50c5698ef30832) (w 0x278c3298651131e 0x27d62f18a0b0202 0x1f1c67f88cd1bc5 0x30b4324865b0cbe)) (q (w 0x2ab4416897715a6 0xd42e385e313ea 0xb3e547896b059e 0x1441118d831481) (w 0x289a111c61114a6 0x263c11188cd9646 0x3a1c5938135122e 0x40401a82cf0252))) (q (q (w 0x1aa2111c22f151e 0x190c3018d39066e 0x3a1c0998de713c6 0x171c30885eb0072) (w 0xb3e54787e30446 0x12dc5688c471581 0x13bc659825f04d2 0x289c4f7871b0532)) (q (w 0x6c442783df00be 0x3a1c242822f0366 0x171c30885eb0072 0x88c65c8a7d0fc6) (w 0xb3c5568a8f0266 0x18d42bc84ac859f 0x1fac2e38d390c0e 0x18e43a084ac866f)))))))) (q (q (q (q (q (q (w 0x1fac19b80f90fb6 0x171c496890513b2 0xcde36380390fc6 0x2ab4363c7a312ed) (w 0x25544f185730afe 0x88c2f586cd0266 0x241654785c70fc6 0x1b34416880f15a5)) (q (w 0x1f8c11185c70bd6 0x1cc4f749d9951e 0x282c0d389f58496 0x194c4c789d70402) (w 0x1f1c4ec49ff845e 0x27fc55689050c02 0x70c4d884a9144e 0x1f8c2f5814d0072))) (q (q (w 0x29f411182cf12d6 0x241654785c70266 0x27fc4ecc82d1559 0x29f40a684a9144e) (w 0xe40e189b10266 0x1f8c11185c70bd6 0x2806167896b151e 0x24142bd85710d8d)) (q (w 0x28045698649095a 0x26c451389ff155a 0x29f40a681c30952 0x1b3401c82cf12d6) (w 0x88c2e385eb12aa 0x1b1e54781330fc6 0x203c3d685710685 0x2b4c32484ad0886)))) (q (q (q (w 0x1f8c65c882d12ee 0x1b1c09989550d9a 0x1f8c11185c70bd6 0x27d45054343951e) (w 0x12dc513868509de 0x180c4c78ad30fde 0x278c3298651179e 0xcdc3638343155a)) (q (w 0x171c2f58955090a 0x29f41118a8f0fc6 0xcde167896b0266 0x27ba1a1c07310c5) (w 0x1b1e198835f1e52 0x178654785e1066d 0x1834556875d0d39 0x2b4a431ca8f066e))) (q (q (w 0x1834556882d185a 0x1b3c3e78a8f066e 0x2a3c2f087e310c6 0xcdc3068aad12ee) (w 0x3ccc56045e1951e 0x263c32f869c90c7 0xb3c4b58215120b 0x2a3c19b860d155a)) (q (w 0x27bc396897692ab 0x6a24f1c6f70686 0x27bc4c780730222 0x2b4c04e872d0cbe) (w 0x278c65c882d12ee 0x25ac0998a7d045e 0xcdc3068aad059e 0x25541118a8f0bc2))))) (q (q (q (q (w 0x4ce38f8976813b 0x1784099809d1581 0x2a3c19b860d155a 0x4ce0c48d0c813b) (w 0x29f202bc0571a4d 0x7c5058bc71bb6 0x4cc28e896b0056 0x97c14381830312)) (q (w 0x2ae42f686f100ae 0x3202bc7eb13de 0x250c32e864b12f2 0x69c10a821b131e) (w 0x17ac3078a7d00e6 0xac01c803505fa 0x17b400f825b04ae 0x1f0401889ef0b8e))) (q (q (w 0xe401a85ea8447 0x88c4b586111d0e 0x88e0a685c70f82 0xb3e2f587df0d39) (w 0xcde7438039006a 0x192c00645e18b8e 0x69c10a898f0cba 0x25ac00f807304b6)) (q (w 0x134426b8a7d0bc2 0x17b411180570bf6 0xb3a02bc14d13de 0xb3e01a82238b8e) (w 0x3544c781f31361 0x250c0d382150416 0x69a0f9c073029a 0x29f40f980730436)))) (q (q (q (w 0xd417e82cf0c1e 0x96c12b86cb0056 0xc44f785ed003e 0xcda02bc057029a) (w 0x171c02b896b0c22 0x1fac26b8be880af 0xb3e321800c83e7 0x190c67f43378c9e)) (q (w 0x18340f985e18c9e 0x15e2e38057155a 0x3d0c2f5848519f5 0x1f9c329898f0402) (w 0x70c12d896b1362 0x2ae42e3822f1d0e 0x15c56089ef029a 0x1e9c74046cb8c1a))) (q (q (w 0x15ec39982fd060a 0xf841eb82570ae2 0x17ac34687bd0fce 0xe401a8651066e) (w 0x15c2e3860d0d96 0x95e10a8dbe80af 0x17ac4c7861112d6 0x20b456987df0cbe)) (q (w 0x2ab40a685c71416 0xf5e01a803900ae 0x31041f0c01f12d5 0xe41eb86cb8bda) (w 0xf5e02b8aad13de 0xf5c74383e104b5 0x27bc2f68057155a 0xf5e67d8ac080af)))))) (q (q (q (q (q (w 0x31046188485161e 0x7c4e6896b0c22 0x8bc12d837f0fce 0x27bc55c85c70bda) (w 0xf86547809d00ae 0xd401586110361 0xd401c82228f4f 0x44410a81a88447)) (q (w 0x20b4569865f131e 0x88c3078a7d00e6 0x1b2c50587a712d6 0x15c4f783e10072) (w 0x2b32111ca8f013a 0xd419b85eb0d1a 0x13621f0c60d0b8e 0x4bc67f89170d1a))) (q (q (w 0x1f9c2f5864f0c86 0x18342e383e104b6 0xf5e69c83d684b7 0x21b21f0c0730351) (w 0xf5c34686890c9e 0x18344f78ab9045e 0x2ab412d8039090a 0x2a3c04e80570446)) (q (w 0x2b040c2868680af 0xe42f38c308447 0xf5e34e8aac84b7 0x88a26cc6430c92) (w 0x52a2f3cab9045e 0x15cc2bf85110546 0x21b42f38aff0e52 0x96c24f84d9014e)))) (q (q (q (w 0x96e01c84850b8e 0x164c56886c701bd 0x12dc27784ed00be 0x13664b585231286) (w 0xac6158835f0659 0x37c15a82a30de1 0x2b043f584d90562 0x148c35586ad1286)) (q (w 0x25ac242822f0d82 0xf4c22942a3955a 0xa8a158ce2f1c4e 0x12cc29485550a96) (w 0x183c3068a7d1936 0xe455c825b0c22 0x289c13f82b084b7 0x263c16b82d913ae))) (q (q (w 0x3cc505825d12d6 0x245c68f8129025a 0x8bc3f5860709ba 0x96c2f280390b8e) (w 0x121455c822f0446 0x3ce547809d00ae 0x3802111c2231571 0x2ab42a589770e4e)) (q (w 0x88c44f8ecb0966 0x2ab448b8cb9090a 0x181c6a6868f09ba 0x88c3f5889f1a72) (w 0x12142e3822f01e6 0x15c12d85e50072 0x2c8a079ca8f013a 0x3d0c12d42a3845e))))) (q (q (q (w 0x282c09f898f0402 0x289c4b589b10546 0x5342548e870386 0xe412d810101e6) (w 0x3ce02b809d151e 0x167c2d4863519fd 0x183c2688aff0a12 0x1bdc64d8c99030a)) (q (w 0xa8e3f38d2a84b7 0x3a0432889771559 0xad660685e08563 0x2a3c158882d155a) (w 0x2c8c6dc8a0a86bf 0x40411783f3144e 0x17ac5568cb900ae 0xd7c56987df0ca2))) (w 0x2a3c07982b10b8e 0xd7e6508a408563 0x88471784dd115d 0x22192ee))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(3,1805979735667294212),(6,119860593524869),(8,119860593524871),(9,119860593524883),(10,981897982155915292),(12,17593863946245),(15,8412530502476195242009),(19,62871669684270893469147278),(22,8560262142083443769477),(23,936830645841281160),(24,125355601207437),(29,4138096883630202113681146359382149),(33,1159778962943551258738347160251385130154008580),(42,1035941177416278159),(43,968366289935384660),(46,609136323133350497794323972231),(49,391835709717291015),(51,139103321989303),(58,6980034645),(59,178283314408939000453610389508),(60,702645113209921557),(62,4320581623914602562296948550828158),(69,9297920205609078169724),(72,1139534413736353961),(76,1139534415212847257),(78,1031442523241824340),(79,247715573772001288),(80,8264843990133075779605),(81,2072663),(82,8892262985418564313228),(83,8043748802220925706372),(85,7859182269645496508573),(86,1013428677844263057),(88,16979255381),(89,68010047252095123510861969),(90,1085473625350676639),(92,132504104681649),(93,4422080338314117699579800034803847),(97,596757224307729166372619198502),(101,139095402348572),(103,76473450466214450725904529),(104,10847144917140509089798),(105,981897982156128310),(107,1035950524204638342),(108,51682885394454),(112,1085494517682479280),(113,1135026966690889852),(114,8301940157861751627911),(115,9298172442926567202940),(116,1139516820879220900),(117,1139543212379906212),(118,123709488226505),(121,968382232853987412),(126,5071206585475893846513996392784055),(127,7932901679850289528979),(134,14647097636781151133702),(135,14942159953224739758086),(141,454892702778236933),(144,139104328884430),(145,138551418609845),(146,1764777628184674742758989044432900),(149,72544072477964496748748950),(152,7969898764533234868357),(153,968374535333118078),(163,954862087519273109),(164,71939609662750368669941926),(165,1071984270166769830),(169,55617340012335922936791142),(174,17614035657403322253988199937570127876),(177,262470492295739760873408970758),(179,1139542662221324489),(180,69824827285535),(182,3800421130838347161625),(188,716156463525953662),(194,126459139047529),(197,1035953273654026336),(202,963857191877664901),(205,67707889638215354966122592),(207,8892375605650314944687),(208,8781695141208057897161),(214,138553498411104),(221,68726724976669),(222,68010047270111171421732997),(223,31435871794176983291863047),(224,76169447903185738757177374),(225,968361341193584766),(233,1085473625216458911),(234,4888516330822665503396764843049092),(235,8523251547150365376681),(236,9335034403677772824780),(237,76472860093845647872565441),(238,8892407130847169839230),(239,15089819494548301324294),(242,3579060193705750372372),(243,9334908288042852933789),(244,869295345544593583),(245,1966272),(246,72846340826363998915141768),(247,106115221495967),(248,722987209224346665920328048644),(249,8523409190731657134287),(250,596755109204229362505267536025),(257,441397847418920998),(258,1139530566788038782),(260,126459139653737),(262,65894058146376852752597022),(263,869264004831690776),(267,810733705034899477),(268,1085473625820537001),(270,64381535461482800234111001),(271,69822476674255792762953875),(272,4685768988277768553244750659960929),(273,1035953267077054500),(274,106114214781081),(275,314467601055266492132563820548),(276,860239211713191958),(277,596756922851208703378961391785),(278,548888),(287,10773348923201055662084),(288,10773348927599370608644),(299,436878302859436054),(301,8412683688642582921321),(305,184664628830322705),(306,76473561146694288360972489),(309,463926292795170823),(311,463918594066161671),(312,10846928735012546469894),(313,40047658884367738124248332023035863209),(314,10847144912193109417990),(322,1139512421825306709),(327,810717207864164377),(330,106115691372716),(335,8855504633850288939198),(337,7969952822025031950483),(339,8892402629996791070865),(340,262474119257666047147497807878),(344,972895728086007892),(346,8892344072205848191102),(348,8597119588787312271502),(352,9335097462319832539309),(353,9335183037310023884969),(355,981897982156013608),(357,307041168638452088749129244700),(358,14362091606),(359,1013427027972817029),(360,1031442526463664276),(361,9335065894784531603477),(362,74357830281905344559308966),(365,1040457421158785193),(367,468430992672546863),(368,32040371606481295364235305),(369,12483674284),(373,468430992672219143),(374,3837386693621563334694),(376,132503634845865),(378,76167972019532010070442038),(379,1026938374059794518),(380,391842306719981593),(381,623994323909329222978881552548),(383,131956026753228),(384,8523251547150365376647),(390,8892393607403165769904),(392,3837283095438648746009),(393,557138912068617926376648736870),(395,8264952076524132671509),(396,1139516265283977244),(397,124809201172684),(400,72846303959899097588367494),(403,8449568167941815607444),(404,38387564205356124442271766),(406,74357793388417197140459718),(409,139627533044989972),(410,12953518143),(411,123709354000517),(412,9003096605238333579460),(413,1139543212245459137),(416,869294244891926676),(417,31435871668052554829561881),(424,123708883837075),(426,106115355779217),(428,972894630453878937),(431,16913006718),(436,2576128488644199529215298466209821),(440,8855477612800871088297),(448,132504104714426),(449,391830211957825556),(450,132504104714415),(458,101167217803412),(463,1139516820946329748),(466,1085491220154228889),(467,64986515114355347831464095),(468,604186074354943536047022735492),(473,16107618358),(479,76473561187226685007274180),(480,855785096552431766),(484,9076653868811761819798),(491,16913268862),(496,328785314934104084),(498,9335065929424383320257),(499,139105000063203),(503,8301967182756440096913),(504,1139534415011627092),(505,12953510057),(506,1085473625552027807),(507,100616656371776),(508,716156463525953590),(509,981889732597473426),(513,3837251556495415623687),(514,3837206519949386104840),(515,534854479060341775942496231550),(518,1040457422299799716),(519,1103486374861070493),(520,810717207998406681),(521,62568921720526025079791752),(525,6715317487940734992405),(526,16912908340),(527,12080390196),(530,1085491218744680601),(531,4949482416688578056022604863799428),(532,8892402623947866505385),(533,563003835598651442),(535,67102135280663800726134934),(543,14905527719491078291500),(545,1139543212245393585),(551,604184865318429938479321612437),(552,47834460299289),(556,131951999574046),(557,3837377677628094840868),(558,70126147101307336226414761),(559,2109620688057955812204622354128902),(560,9335151509363853131940),(561,12483657775),(569,1491011),(572,32039670540121858879045636),(573,58337460013468884862664805),(574,108311694327940),(575,109411205955716),(576,116008275722372),(577,124804368744580),(580,8032114009535200851285402601463874),(583,609134207144267341509550129302),(585,9002880402215824334996),(586,117110337872019),(588,11953868503918762827780),(589,1139543212782207150),(590,11953940565911115702276),(593,574474002033391393988452622470),(598,1031444175731146949),(599,1026937276964864197),(600,954875284611965060),(602,1026937276964839556),(609,64986884076261718724173974),(610,12027664488512367419398),(611,1139534414608760884),(612,15053002578593220976646),(623,963883583378350214),(624,1035941177416278150),(625,1035945575462789254),(626,1035945575865442438),(634,139103321096220),(637,123615875086324775648419849),(638,3800308532600386084889),(642,596756922445335298310699024517),(643,626473528865954336380101927038),(650,9335178527110910640287),(651,328776518169952263),(652,1112516666678870180),(653,74356280539203979342659716),(654,108312969494662),(655,596757225156468602128991387774),(656,8892393620597171101872),(658,8892407130297883828398),(659,15053020595190753755202),(661,112709740839044),(663,51682885427219),(664,113809252466820),(666,972878685790216327),(667,120406322233476),(668,3837283095438514528281),(669,869295344739147911),(673,7969961829224622252167),(675,262474421489161483201370275844),(676,15302656100),(679,9003056068993060839629),(688,3837386685927398170694),(689,562996686222671901),(690,468396903785209861),(693,14905446626656480772125),(695,382851050786422789),(708,238715522013962260),(710,8412417914134711181333),(711,3800452665381587591193),(714,76473561187206890777813151),(715,981897982156275784),(716,6107603012),(717,1139543212245508265),(732,7181353014),(745,981902380739747986),(747,1026940575633997924),(756,139104396026083),(759,604186074244249553656977178788),(760,16107880534),(769,999917878962077846),(772,1013428127551529110),(784,106115691282591),(785,3837377671029682503685),(790,31435797993665150559920133),(791,3837377671030823395333),(792,9334908288042517389459),(793,702630816807034901),(799,1040455223679312073),(817,382835107062530056),(823,3837377657284981891077),(824,106115221520543),(827,486445941273698372),(828,9002880402216092803241),(829,572013783632502857),(830,21103644531929143198848045331077283846),(831,8191223658023794983062),(832,1139516820946329759),(834,562980193548083225),(835,468430992873914404),(847,454917443333464069),(850,562979093835259945),(855,436871705521209361),(857,15436906723),(859,436871705521192977),(860,15033172033),(868,9076653871010919268502),(873,1062977070777794724),(875,15033958496),(876,1416241616446957777358985134688689933623803908),(880,4058752127208505663561),(881,999917878962077875),(883,626467786025566774630070681732),(887,495452590638030889),(889,65289853472986468395065491),(893,8892393615649570152624),(896,74357129233564148096352388),(901,1085494517682479270),(902,8560320698774204096645),(908,15089733919008555704326),(922,80273342496833),(923,247715573369307155),(924,18777556473199826381419965279472074758),(925,1139534414608859200),(926,609136019684333933976354177192),(927,9076883578784056991945),(928,74357830281905344760963279),(929,3726625148993857298457),(930,106115154444447),(931,5704417299),(933,954875284611965077),(935,38552236792101641221865176457194561668),(937,72846340893922941464002696),(939,13429734148748914237484),(940,13429788193594314162220),(941,8523251547150365327510),(948,486445391383175204),(950,73752924623204367514050724),(951,40047699464042829992957141658765664382),(952,1135039063399170220),(953,1135037413527748780),(955,69218862422772157221511304),(956,1260136400556353022701765400326978095684829188),(957,623995533130310267332200071364),(959,76171219038349435975893196),(960,132504104665247),(961,13503584177088541343790),(962,132504104657077),(965,7121235893818751361049),(967,131957436235950),(968,131957436039342),(969,131407076245678),(971,106115355836581),(972,132504104665271),(983,1139533865322922080),(1016,106115221414033),(1017,144297005627753958997277623435861445386244),(1018,170161622491003269625875519473963753422852),(1019,32989308690452),(1021,1085473625350758577),(1022,3726625148993387438100),(1026,138555311210682),(1028,9335178533707510620334),(1032,328778717394550801),(1035,75566755925857045056839837),(1036,572004987136565279),(1040,391851654179504153),(1051,869299194170900625),(1052,1751936540138848260),(1053,571987391796207641),(1054,1769950938648330244),(1055,1787965337157812228),(1056,139102583685172),(1057,809644825842789651313330585638),(1058,2064481),(1059,1823994134176776196),(1060,1842008532686258180),(1061,7748447747163028619411),(1062,9335137995816192082120),(1063,7969862735186191630484),(1064,8191286723264065560726),(1065,959372835784401053),(1066,106115355779241),(1067,30225949719762040749342724),(1068,1013429776953188487),(1069,6641476413471297085465),(1070,626473529050466816413817823404),(1071,9003096605238333579428),(1072,8892344063956423262232),(1073,8486069761547994308649),(1074,3726625148993387438105),(1075,3186967),(1076,15052921508301967499268),(1079,1026943871617933408),(1080,1040433780048076967),(1081,9335137996365948010660),(1082,463901001410486280),(1083,3800484189480675614761),(1085,3219749),(1086,7932969247040450379935),(1087,9335065924476580724776),(1088,70126220933327874010955926),(1089,68010121088617062100770900),(1090,3186983),(1092,125355600887913),(1093,468430989786751023),(1094,463926290647785513),(1095,1013428126947205273),(1096,131952670654569),(1097,1783483730447679532),(1098,3210062261837581459476),(1099,1819512527466643500),(1100,311994743918519647700338982956),(1101,8892371099301170454694),(1102,8892375592454497632431),(1103,1040449725718405270),(1104,2029367050631890780169),(1105,3350833),(1106,14499618272979467206722),(1107,1134987379439861887),(1108,16107962464),(1110,860244157368016937),(1112,869291496649506846),(1114,7932969250889076744342),(1115,1130507972356915350),(1116,76473450430185653706457184),(1117,3800421132487614603289),(1118,16107372568),(1119,68312241655845058371174472),(1120,3252549),(1121,3318085),(1123,132504104657049),(1124,14942245541958624911366),(1125,1076416942568824873),(1126,819724404971044884),(1127,7379400274594278998037),(1128,6198808653876867432469),(1129,17282032914407886015162881710728724484),(1130,224307217989731),(1131,14610298737421724516418),(1132,3136275284443231625238),(1133,222108194734179),(1134,8486204919017993052181),(1135,105565196902452),(1136,3837287601237500936200),(1137,76170185763930494244798588),(1138,125357748715625),(1139,72846304040972138493558980),(1140,126459139391593),(1141,571987392802971689),(1142,2150098844510337046311130433110020),(1143,391843407506776071),(1144,14499708363666732302394),(1145,132504104714385),(1146,8523265057949247438998),(1147,119860593524843),(1151,126455112515689),(1152,262463237855265752723526688774),(1154,117106444869660),(1155,1026900988382969956),(1158,8043730788922128744582),(1159,80273342496881),(1160,954843394345042004),(1161,864771401797632064),(1162,1134987379439861884),(1163,80273342496894),(1164,1080944183911415920),(1165,963850593599782998),(1166,454896551404675113),(1167,3984965149814423986217),(1170,1013428127148531847),(1171,74356907769034882113806471),(1172,74357239927539943622721671),(1173,73752444949314404688797829),(1174,126457259999337),(1175,118779396986059571631013892),(1178,4888635183947691721701246376288265),(1182,55531444805705),(1188,5704802357),(1193,1031441426146336915),(1202,76473450452711899523522708),(1206,711654505246302225),(1207,31435871731112847029379097),(1208,4706086069875033720009534223843460),(1211,1966177),(1218,72846488530926476014780590),(1220,371426746689951715474949980184),(1224,70124486754715918436475046),(1225,3209981195944173215769),(1229,73753367372096930460573892),(1232,9076784491345179041942),(1237,2271892347914856037619194541916176),(1241,463901001746030614),(1242,1040449724912705683),(1243,8892362091552025682056),(1244,8781695141208258961583),(1245,819735405523927094),(1246,887268507200053349),(1247,7969862727489610219653),(1248,8892371098750474723463),(1249,56631627399206),(1250,7121271974850693800094),(1251,8892393620598848618670),(1252,8560262142083443753095),(1253,81915294171144),(1254,671105619348324376),(1255,139104396026043),(1256,74356059178275094559817878),(1259,247727118979670041),(1260,15033417853),(1266,534854479060341769344822452350),(1268,3837377684775725506565),(1282,9335137999663073198253),(1287,8191327264457945718919),(1288,1008886589873487968),(1295,9076798001593164415059),(1296,1085473625820086288),(1301,1085487370991116421),(1309,2150098843603716459575852614696964),(1313,4665489063924366747346849066451097),(1315,51682885181459),(1317,391830211957825544),(1320,1126006022265561242),(1322,125357748199465),(1323,463926292258414633),(1324,1040435979809628329),(1325,8892362091551219982469),(1326,7932928714643804070023),(1327,8892371076208741654664),(1328,8523364151435908800665),(1332,8560329705973257527462),(1337,8449568153646822473861),(1339,9076811516241478590662),(1348,46733271146516),(1363,481942341511979081),(1367,74357830281905344760897734),(1369,391843405828792327),(1374,623994622598536329341751165000),(1378,106115154444441),(1380,391851654649405465),(1387,139102583947348),(1388,51682885672982),(1389,139102583783488),(1390,131955623452756),(1391,382838957366747161),(1393,463922444504735766),(1394,382835107532316694),(1396,7379454313388203778068),(1397,391843406298685460),(1398,34088551882774),(1399,391847256133115935),(1400,7822320286348798533641),(1401,7969952822025367494789),(1402,270245118056046617),(1406,495453140528439366),(1407,1040453574143418569),(1409,977365238222078024),(1410,72846304000439192561197192),(1414,833201119059836952),(1415,8523368657784919367830),(1416,9076811512392851906713),(1421,8191327264457543114887),(1423,30239925592079),(1425,30240126828564),(1429,8892362086054467592393),(1430,1098995419416273043),(1431,1085473625820561577),(1435,8560262140434176327816),(1437,7010591510958125162646),(1439,65289927187904617560219783),(1441,8523301086745796616327),(1442,8892402627796627202245),(1444,9335137996364538290345),(1447,689133764974985270),(1450,8560320698775009566884),(1451,74357940935341590908985522),(1453,900803498021822473),(1457,32989040255012),(1459,34088551882790),(1460,486445941139349572),(1461,1098979476430561428),(1463,3837377660034230853670),(1465,46734747541533),(1466,12953518129),(1469,833265998501306502),(1470,55531042127945),(1471,810733700538114069),(1472,5704671252),(1473,46732801245204),(1474,3726571104149598183449),(1478,74357940935341591244529842),(1480,8412616117598292582454),(1483,382836208453320729),(1484,869299194036560017),(1486,4058752127206357917734),(1489,7379454324941129851014),(1490,382835108740366361),(1491,3136194219649335025689),(1492,13422567496),(1495,83015275585556),(1496,7895855029175781105673),(1497,13221142610),(1498,247715573369208839),(1500,292764214899236889),(1501,30240126844950),(1503,8560320698775009263749),(1506,7674638263315883761806),(1507,3726571094801937383449),(1509,75566940623001156706558099),(1510,8523260544995784310824),(1511,9076811516241478590614),(1512,9076897086833086128283),(1514,113260906021007),(1515,8523364151435908554902),(1516,9003024536098215329940),(1518,999917878961578119),(1519,3837251556495415623705),(1520,1026918033095172228),(1521,4058752127208035762198),(1526,972895730301067411),(1527,3837377677628094578708),(1529,1008926177124515967),(1530,9003038031501988372648),(1532,131957435981998),(1534,1085491220154351761),(1536,382843355815911461),(1537,73752444818694071368491141),(1540,1085491220154351823),(1541,1013428677844271263),(1542,1085491219751690447),(1544,1135024764445753439),(1545,972878684850667653),(1547,1031430430090764457),(1549,138548666687512),(1553,7674714824508743729288),(1554,131951596920856),(1555,101167217582213),(1556,16912678936),(1557,126457259827241),(1558,139105000104165),(1560,604183655912936430039030988932),(1561,138552693219412),(1562,72846230253987597116801177),(1563,12214837302),(1564,7969952822025031950489),(1566,124806919266468),(1568,968391031027835033),(1569,1067447680156934276),(1570,981897982156210240),(1571,8892371100950437871782),(1574,14228103252),(1576,2064497),(1577,12885934205),(1578,454893802491289620),(1580,8449437547608159715461),(1581,8892402627797768069296),(1582,16913006719),(1584,8523251547150365401238),(1586,963870386419851397),(1587,59380540940324),(1589,7859218307238809895077),(1591,1139516820879220884),(1593,5839167508),(1595,73753367372096930460573897),(1597,76169742915970285777748092),(1598,138550545735732),(1599,16107601972),(1602,73752444949314401467441285),(1603,1966145),(1604,16913399873),(1608,9261364533069014925476),(1609,9298185943824139460677),(1611,1026930674659663941),(1613,125357748371561),(1614,131956697792617),(1615,1026937276695650388),(1616,2064449),(1617,1135039062794535017),(1619,1135032463845720169),(1620,98410451886102),(1621,1098979476296319109),(1624,454910296507785241),(1626,6789217027839052390468),(1628,1572961),(1629,14647012062339038109700),(1631,126459138875433),(1636,131953610186806),(1637,184661330094096391),(1638,212945636025492529259076435972),(1639,604169449115414445713342537749),(1641,869292043318198288),(1642,16913006689),(1643,3726625152843020312601),(1645,34088551653395),(1646,968380035039142047),(1647,46731727372293),(1648,869299739899117598),(1650,1098984424232886436),(1652,247715573772001300),(1654,1026932878649893029),(1656,3837386691973973729321),(1657,65289669037080275546341511),(1660,468429893160902701),(1663,119860593524862),(1664,869295345544593567),(1667,247725469846462489),(1668,5922721126927988574507789111590916),(1669,328785314934104086),(1671,279253416822431769),(1673,311992928795602618697247981598),(1674,1080983771162443888),(1675,12953452607),(1676,7969961827575153287318),(1679,959376134184804486),(1680,968391031363379333),(1681,70125667467949770584162437),(1682,307042983687519092713074475052),(1684,574473094970082798742581878982),(1686,743151115872550920),(1687,277330607695589446404865884176),(1688,67103352950434537419497510),(1689,11275313192),(1691,8191327264457543311495),(1692,8523395679932774531204),(1693,8523395679932775022793),(1695,25390246441303524251942918),(1696,1098984424232886420),(1697,139102516133916),(1699,9076798001594171465878),(1700,4612154448320548937801),(1703,2990405),(1706,463901001544548359),(1707,3837386676580274069545),(1708,9298127387684947132540),(1709,30239858483222),(1710,247725470584791078),(1711,130618134431408136),(1712,144296838723706290810476723457673614475268),(1713,563007134804648013),(1714,936845489248256133),(1715,55531041660933),(1717,1013428677307343007),(1720,106115020226713),(1725,3837377677628094857224),(1726,32040260844939413081341956),(1727,8892375604549595537584),(1730,11275083816),(1732,7785431306752970793092),(1733,609136020532996765652469596294),(1734,423386199433338911),(1735,463926291520200745),(1736,972878684850651271),(1738,959367887847833748),(1740,73753367372096930460377261),(1743,9076770979996407218326),(1744,4685972946511357853718),(1745,10810269458237556883522),(1748,1035925232349929606),(1749,8892393620598513279152),(1751,55531042054164),(1752,1085491220154351817),(1756,132504104640681),(1758,9002898418264070848646),(1759,238708374383042582),(1760,454892702778163205),(1762,3837386660635610390535),(1765,8449581680389965119635),(1769,8523368657784919343254),(1770,70126147096801536703266948),(1772,8449581680390569533588),(1774,132504104542361),(1777,9076770979996205965462),(1778,279253417023758361),(1779,9002984002601856114836),(1780,106115221553215),(1781,571987392802840601),(1782,9076798002144061571207),(1783,8191327264457945768071),(1785,9076770979996205637767),(1787,70124818773587398310961287),(1789,116561655931045),(1790,32989040254996),(1793,463918595274121235),(1794,70126220906302428560302276),(1796,8781695141207319584934),(1802,534855084371945943980223701127),(1803,83016819294246),(1805,7969898764532966408327),(1806,9076798003793396162710),(1808,72846340934460285912645768),(1811,7932955736241568268438),(1813,13503584177088541343783),(1814,752158319288533062),(1816,7859141737249454194841),(1822,7121271931960679497736),(1823,65289853509024612403519621),(1825,981901280825409620),(1827,1098981125765111972),(1830,8523251547150365376678),(1833,2576128490155799620174094440783916),(1837,981897982155882520),(1840,423386197889835030),(1841,423386197889835033),(1842,238707824627228694),(1845,7859218300091782865044),(1848,252559716987521837668862312452),(1851,72846303896839356083912840),(1852,3837377684775725768740),(1853,391843405828882440),(1854,12953567281),(1855,70124486732196270763475077),(1856,2064624),(1857,10846928735012546469897),(1865,65289927187904617560326279),(1870,47832447107091),(1873,7969961814929628668051),(1874,423386197419933721),(1875,959367887847833753),(1876,8301994201055266766984),(1877,119860593524861),(1878,138551418560681),(1879,74356870835014338048475289),(1880,16913399905),(1882,2150190453584401461496005454520324),(1883,10604224542),(1884,16912449633),(1886,15033409632),(1887,16913268832),(1888,131956428759136),(1889,138553498525792),(1890,981897982155816976),(1892,7121267464103569645718),(1894,572004985123160095),(1895,74357498236005667501957255),(1898,123160269275294),(1899,262463237744553761983627837444),(1900,1652857348336697348),(1908,1008926177124515936),(1910,74356059178275094828253334),(1911,4058752127205888016406),(1912,4058752127205888040982),(1913,999917878961954963),(1915,76473561164705937151852700),(1916,454892702778335252),(1918,954848886466486293),(1919,7822122081783625695257),(1921,7933050317332106633369),(1922,549710667369995835210221011076),(1929,382841706011574301),(1930,16913006705),(1933,124807321968794),(1934,391847256133091353),(1935,391847256133115929),(1938,31435871762645741338026025),(1939,135802035544228),(1940,3837251556495415607321),(1945,463904850171043881),(1946,468400752277233669),(1949,1035941177416278183),(1950,454896551270432809),(1951,3837377660034230853640),(1954,139625333820366856),(1955,454910297112125460),(1956,9297992278594801811480),(1958,860235361274994713),(1965,1031430429822328980),(1973,76473561133181838197891236),(1977,1139534414205222940)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1970206 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1bd4171878d19fd 0x1f5c1bc865d0c96 0xa547328e4d131e 0x92412289b11416) (w 0x5342fd8133031e 0xf4c3f7861112d6 0x914110445384fe 0x1834556845311ea)) (q (w 0x444482422187a6 0xd941b98a0b0716 0x182c33586a088a7 0x97c37284b709d2) (w 0x1fbc2e38453078e 0x972254c6ad07a6 0xdfc4a189b100fa 0x87410d820b131e))) (q (q (w 0x2ae411784a9042a 0x2cec171407d84b6 0x914776829506f2 0x1f61e987ef00fa) (w 0x69c1e184eb1c59 0x26c414a820b08a6 0x534099818f048a 0x2b0411186ad00fa)) (q (w 0x25ac11783d30442 0x2ab43078a7d0c22 0x1fbc12d8ab90c1a 0xac43068aad1972) (w 0x2a3c04e805701e6 0x2760328bb480fb 0x874236842315d9 0x2cb405d891681e7)))) (q (q (q (w 0x282c121824907b2 0x263c67f81110b4a 0x250c32f86490cb6 0x69c0d1805f00de) (w 0x3ce3ef835d01e6 0x16544c789d71415 0x3cc0ab89b10cbe 0x25dc65c8ad30fbe)) (q (w 0x2ab403e8a27105a 0x183c306896b14fa 0x15c11782b10c22 0x27944274057951e) (w 0x2a7c051812280fb 0x48e30c89d881e7 0x245a10ec6b114d1 0x10641c640f981f2))) (q (q (w 0x2b4c11782218222 0x194c4c742238146 0x2ab45058223048b 0x2a7c0518ad3105a) (w 0x3ce02b8a8f01e6 0x28c111c2191d01 0x263a12dc057153e 0xe64080813f0706)) (q (w 0x1f9c0af83ad06ca 0x96c21186211362 0x3cc5138057153e 0x90e1ec8243151e) (w 0x17da12dc5cb0545 0x2acc02481a703c6 0x102c6898d611ce2 0xc540828115082e))))) (q (q (q (q (w 0x3c7c1d78b2316c6 0xa341218a0b06ce 0x2b4c1178a671596 0x2a7c0af84570146) (w 0x78e0798a2700ae 0x41408a840b1475 0xebc5918b630d4a 0x299c5658a0b06ce)) (q (w 0x57c0518ad3045e 0x1a2c354410593de 0x292c26689b119fe 0x16c44c7893511ce) (w 0x20b455686530c32 0x1432121c0a315a6 0x90a03fc4d500fe 0x129436782438ebe))) (q (q (w 0x22244488a7d0d62 0x27bc37b88ff0e36 0xa8a158c1050fce 0x2b4c091c5cb0246) (w 0xa8e2528a9f0146 0x356c0348ed90f05 0x3a7414b82991dde 0x57c0b682690982)) (q (w 0x1fe2da807e8787 0xf0c56082430671 0x12941518917007a 0x8bc53382530e56) (w 0x90e3ca87e7153e 0x1abc556861911cd 0x1354392807f1286 0x17d42b382a880ff)))) (q (q (q (w 0x1d4431582a38be6 0x1b04361876f0f6a 0x96403f8485093e 0x8bc5658009007a) (w 0x1b6c55c84e713de 0x23bc151407f8e4a 0x1edc3da87510c56 0x127c36086c30ede)) (q (w 0x139c117848518d6 0x245a151c7250db6 0x28c569824f0246 0x334c2da80de8247) (w 0x3882154c7951286 0xaa43578aad0c32 0xa8c09182590056 0x2b4c565872500fe))) (q (q (w 0xc455c815f0146 0x2a7c08282b10486 0x9ac1e1407f93de 0x90c55c807f1582) (w 0x4144f7822f14ce 0x1fe3ca8a9f0562 0x1abc4c786531559 0x29f44f781239022)) (q (w 0x33fc2e485ea8487 0x15dc2db85af0c4e 0x30c206ac0d501be 0x16bc3138cff0b92) (w 0x12c06d85a50b6e 0x12e018802b1746 0x37c06a85af19d9 0xc412189430096)))))) (q (q (q (q (q (w 0x1eb2018c7e70332 0x121436685390b0e 0x28c1eb404b8e3e 0x16dc28f40d5953e) (w 0x1c7c4a180d50c86 0x48c3f383390ebe 0xcc408080310096 0x22ec79488951582)) (q (w 0x57c117807f14fa 0x2a7c158810513de 0x3cc51381e31d02 0x15c54f8a8f0146) (w 0x12e2e585ea8063 0xd7a03fc71b1e51 0x15c54f80a30062 0x4041c689cc8063))) (q (q (w 0x245a079c031045e 0x254c52d89b70106 0x2a7c0518ca0820b 0xd44df412380ae) (w 0x289c5a7807c806b 0x10645b1407d87be 0x282c0f1c653131e 0x39ac6c881970de6)) (q (w 0x2a7c0518ad3045e 0x1f41d083df080e 0x3a020cbc61b006a 0x91c75683df03aa) (w 0x27120eac61b006a 0x65c0d9424385fa 0x9720cbc61b07be 0x20429a813b03aa)))) (q (q (q (w 0x90c0cb8129122e 0x101c01a807d0742 0x2a7c54780a30c36 0x48c52083df00ae) (w 0x2b4c4ec803112d6 0xd602b8a9f0146 0x282a03ec05701a9 0x1f4547861b06b2)) (q (w 0xc44b581231482 0x2d3c1d0845481ab 0x5e60d9846702f2 0x5e41ea81e3144d) (w 0x95416b82d905fa 0x186c0518ad3045e 0x3024740417986fe 0x3aa41ea8c650d22))) (q (q (w 0x5e401583370362 0x5e630d8a9f0146 0x4d44c7841901e5 0xd403e80d502f2) (w 0xc44b581231482 0x15c54f80a315a6 0x12f43f94031951e 0x1fb453e815311fe)) (q (w 0xf5449380e50a6a 0xd943db8a27169e 0xe246fe8589046a 0x27bc5338acb071a) (w 0x4d448b898f0832 0x66408089cd0252 0x2a3c0518ad30c36 0x6645a78988806b))))) (q (q (q (q (w 0x2ae40828e8080af 0x139c02b83671e7a 0x15e4f78a8f0d36 0x17c1488e170361) (w 0x3a0438f8dd480fb 0x121425e85eb1582 0x1c6c05184f309e2 0x35654787e313de)) (q (w 0x1012079c53f0939 0x6ec3fa815d1476 0x8d420c85411016 0x149c2e1842a820b) (w 0x12f425c88db020a 0x1f406a80f309de 0x2ae44238849118a 0x3cf447782350212))) (q (q (w 0xd9c5b18dfd0d4a 0x10641bf8a671596 0x27bc38d80a315a6 0x289c5a7884e80fb) (w 0x35403e824481ab 0x1f6547861b006a 0x194c4c7841900ad 0x28c569807d14fa)) (q (w 0x15e01a8457151e 0x38c40d98d9101f1 0xd402b8a0b07b6 0xd7c547861b0062) (w 0x194465040358146 0xf547494057951e 0x26415a8e8080fb 0xd454f80571482)))) (q (q (q (w 0x387201aca8f0c36 0xd7415e40578d12 0x134447340d587b2 0x416253892a81f3) (w 0x2dca091c6931361 0x14820a9c5630f72 0x14cc33341798ece 0x132c00641978a52)) (q (w 0x1a4c30380a7814e 0x63c2e3865b1a8e 0x75600481428377 0x27a0f1cc0d098d) (w 0x2b442d409f8402 0x90e32c84c712e6 0x9762f6884118f9 0x9ae3f7818f179d))) (q (q (w 0xa8e3d1834d0f25 0x11a2154c36d1475 0xa8c3d642b18ff6 0x1f6c32088048547) (w 0x2c463e42b597a2 0xd362d48d7e866f 0xe363f784450d91 0xce21e1c7eb0e81)) (q (w 0x20c44fe44058ebe 0x63c3f7860a880f 0x1ac032883e8857 0x119e20f89fc88a7) (w 0x182a24ec2eb1aa9 0x36221dec7d9077a 0x33a44ca44a9811a 0x169c4fc8c0b042e))))))) (q (q (q (q (q (q (w 0x27c430982430cb6 0x210404c894d00ce 0x27cc42083e50cb2 0x281a121c4071066) (w 0x27f4309824303c6 0xf0a121c41f1082 0x11e42ec43c38e3e 0x13746e943e5822e)) (q (w 0x2142678776880f 0xa9e1b082a6883f 0x3212121c24318f9 0x3c0ea44b38272) (w 0x9fc42884e083ab 0x12e6764844b0a76 0x12c2260c32f0f21 0x24ba019c0330aaa))) (q (q (w 0x157c2b044d9822a 0x13a63938a8a89c3 0x1aec3ab8d4f01e5 0x1262179c02505e6) (w 0x55441f44ed803a 0x1354767414f829e 0x1cfc07141558fda 0x9442ab87710c72)) (q (w 0x12942068bcb0d9e 0x1c3448a87e50fda 0x28fa26ac6b102aa 0x1b443b08ce51912) (w 0x1c843f286b104a2 0xb8c2e88b5689df 0x1dc439f819f01c6 0x130437645118fda)))) (q (q (q (w 0x1fb407e8399076e 0x173c07a851f86e6 0x148e1b987ed0fb6 0xdcc1cc83bb1095) (w 0x14e41c8821e8a73 0xff420087910dda 0x1fb417185230fa2 0x1f6c07d83ca843f)) (q (w 0xa0c4dc8805065e 0x1d7c36a821f05ba 0x1444294852d0942 0x13543f283730fda) (w 0x1ac40aa870d122a 0xf2a10fc4ef0e42 0x1fb414189b9065e 0x137c63b851e8803))) (q (q (w 0x1ac4534857b0026 0x172c3e8800f0fca 0x13562e880f50b9e 0x13be1b983b70731) (w 0x14463b8873f0025 0x1f443f286b101f9 0x1bb207ec5cf0b96 0x3d407e84ef09aa)) (q (w 0x3d63f286b10fda 0x6240098c7709bd 0x1bb41e5857b17f2 0xff4401800f14d2) (w 0x1ac41b980f50fb6 0x3f616e87e50fda 0x1b5436885530a21 0x3bc6308391089e))))) (q (q (q (q (w 0xff407e8539025e 0x1f6c5e888011006 0x1ac43f682d901ea 0x3a0207ac7e506e6) (w 0x94416086d10ec2 0x1f94358828305c6 0x1d8426040fd81ea 0xf1c17183910da2)) (q (w 0xdcc07784010796 0x29a42bd80f50fca 0x1fb435880fd0dda 0x1f94128839c8583) (w 0x9943ff80128723 0x3ec26f87db1d02 0xb8c16a84010312 0x1bb42bd82c10722))) (q (q (w 0x3c07a80fd14d2 0x1f941b986b10fda 0x1c342278c5881eb 0x14c207dc7e504a6) (w 0x146c378832d050e 0xdcc35887ed01f6 0x317456940fd81ea 0xb06227839c84cb)) (q (w 0xea2196c2530e1a 0x136c20087910eba 0xa1c53486ed00b2 0x1f941b987ed02aa) (w 0xa1448d43a98d62 0xf3c07a83a91222 0x1f941b986b1065a 0x1d7423e86ce850b)))) (q (q (q (w 0xa1407d80fd0752 0x3d43f283730d62 0x27bc38d8a7c81f7 0xa1640f891681fb) (w 0xcb423f43a9922a 0x1fb437686eb050e 0x3d43f283730d62 0x113c0aa847c879f)) (q (w 0x9441c886d5006e 0x3d43f283730d62 0x1f6c31b85d289ab 0x29a402c83cb07fa) (w 0xdcc35887ed050e 0x3d41d480f50fca 0xcb426a82e301f6 0x3ee3f283730d62))) (q (q (w 0x16423f870d09bd 0xa0c3c6840114d2 0x3d41b986b101f6 0x1f946cc40fb879e) (w 0x12b44cd8010865b 0xf2c1fe87db0b92 0xdcc37484df00b2 0x67c19682e30fca)) (q (w 0x1e1c3f680fb0d62 0x94c45380308797 0x2efc23e43cf850e 0x1d741e744db8daa) (w 0x1bc414384db0baa 0x1ac43f280f50796 0x147436787ed01f6 0xf2c378828709b6)))))) (q (q (q (q (q (w 0x3ec07a87e50d62 0x94c26d43cb8fda 0x1bb4375828708fe 0x3ec07a87e50d62) (w 0x243c48c43cf8fda 0x1f9426d825309bf 0x1642008bf889df 0x1ac4277828714d2)) (q (w 0xf3c07d80f506e6 0x18644118a1080b3 0x1d743cd821f0a12 0x1034018847f0d9e) (w 0xf2c0aa870d094a 0x3ec2ea83cf00b2 0x16607a87e50d62 0x217437588a703b9))) (q (q (w 0x94423f852b0a6e 0x3d426d84ef04a6 0xdcc02c85c70fb6 0x3ee3f287ed0d62) (w 0x5563f684dd1d9d 0x11f401b851d0739 0x1d7445340378fca 0x243c295891903ba)) (q (w 0xdc36a86cf04a6 0xa0c26a82e3171a 0xdcc3f686f10dd6 0x55407d80f50fca) (w 0xb0201bc6b100b2 0x1f941b9847f04a6 0x1ac40aa80fb01ea 0xde02c803709a2)))) (q (q (q (w 0x1663f282510ed9 0x1f9414a825119c9 0x3c546448a3c81eb 0xf3407a830081f7) (w 0x3bc47a421f86e6 0x87c129825109be 0x7ac1e68c6f01d2 0x3182141c0370e3e)) (q (w 0x137a160c3cd01ea 0x87c16080ef1956 0x1f941b983cd1eb6 0x3ea077c0370e3e) (w 0x3bc01b871f0506 0x2564058895a806f 0x1f941288f6a81df 0x3ac40d68aa881f7))) (q (q (w 0x1f8c25686ce835b 0x17ac32581d4843f 0x4e429842838b92 0x13343a741398252) (w 0x1c9419d85050e16 0x4446af42c18642 0xce46fd80ea8603 0x38ac57e43218eba)) (q (w 0x12409243cb9386 0x2b2457583b10032 0x3441d7412582be 0xf942ef40d1875a) (w 0x14c1958288879f 0x1bac0a585850fda 0xf9632883f08513 0x9aa1f8c6510f5d))))) (q (q (q (q (w 0x63c261426b8d1e 0x12b622386308803 0x24a2261c71f155d 0x1cac1a644d58b9a) (w 0x3e630980f8869b 0x35ea0e0c0670381 0x1c244b744db8e1e 0x1f60bf807c89df)) (q (w 0x141a0bfc7c710b9 0x1a3c0fa45058f9e 0xbb637e82ec83eb 0x116a1a1c7090685) (w 0x1f942f7445b8916 0xb8637e82e08a0f 0x6fa194c7030651 0x1c1455f41bf8df2))) (q (q (w 0x1be455b451194f6 0x21544c8451b957e 0x9fc52c8445052a 0x147e0588e808a3b) (w 0x148e4f68717159d 0x282229cc6ff157d 0x2b3a29dc9690232 0x31741af45398a72)) (q (w 0x305c43880d48a97 0x356358832d0496 0x147c06a80b10a95 0x147a2aac0750dee) (w 0x2c460d8561884a 0x28922b1c51f10c2 0xcdc5cb8567903e 0xf4c0eb45778162)))) (q (q (q (w 0xde462e81d7852a 0x2c42bb819f05c6 0x104403a86b10dee 0x155428f822f048e) (w 0xf4c15e45938ac6 0x1554208459586ba 0x2c42b345af8ac6 0x8fc00080d08ba3)) (q (w 0x57c56f836705de 0x2c419b85770ace 0x23e444288fb10f6 0x147c3ca828d0e3a) (w 0x1b6c27380750d6a 0xcde2d785630aaa 0xcdc13f859518b9 0x1bdc05885930b5e))) (q (q (w 0x14ea13fc51f00ea 0x207c0588c73118e 0x147c01b80b118ba 0x200c0e38a50866f) (w 0x15562de8bb2838f 0x263448a84cd06a1 0x47c52d89c1186a 0x15542ed8a090a76)) (q (w 0x147c2de80b1103e 0x158e1ed8c5c8aab 0x49c30f81730366 0xe9431a869882e7) (w 0x26bc766825f0e16 0x17b44e0891502e6 0xa220b9c51f0162 0x16c43c38691099a)))))))) (q (q (q (q (q (q (q (w 0x101625084048aef 0x191c4c681130bb5 0x38c2de80b10b27 0x26bc2bb87e5080a) (w 0x1c340b989691032 0x1d437b851f0d62 0x9fc19b8a250aaa 0x26c20b9c81f0162)) (q (w 0x15dc513866b1b1a 0x77467f84cd0512 0x147c2d880750dee 0x9fe0b9827f0d62) (w 0x195c5058b73131d 0x9fc20287e50513 0x9fe0b9851f0b7a 0x1fb439f828919fd))) (q (q (w 0x147c2de827f006e 0x25aa01bc1730d62 0xe9213fc98f08a2 0x147c01b827f0c6a) (w 0xde01b864702e6 0x66432380790bb5 0x23fc28f88610b7a 0x2c460d417380ea)) (q (w 0x27b43838abe84ff 0x1d413f8561103e 0x5ca13fc0370162 0x2b62144c0370ba2) (w 0x9741b383ad102a 0x57c28f8c5d03a6 0x1c1c4f68819135e 0x2c403a8037157e)))) (q (q (q (w 0x5cc13f8289103e 0x207c5604173806e 0x23fc65083f684bb 0xdc0588075103e) (w 0xfcc51f427f82e6 0x1c1c4f68ca10162 0x1d4058827f157e 0x31720b9c173006e)) (q (w 0x1c1c4f6853b1b72 0x147c21280b100ea 0x2c403a870713da 0x2c401b8abf18e6) (w 0xa3a13fc0b115a6 0x290444e82e3182e 0x1d844b5882f19fe 0x1bdc2de87ad069a))) (q (q (w 0x5cc28f85b100ea 0xd74629417384fe 0x23fc0b9851f04fe 0x9fc40f803700ea) (w 0x207c21288fe82e7 0x9fc01b851f00ea 0x207c0c2403782e6 0x1d401b80b10a36)) (q (w 0x2adc38889ec82e7 0xa265a2877e84ff 0x9fa147c4251111 0x30a4147881f084a) (w 0xdc28f80750162 0x86428e8454851f 0x54c50581d307b2 0x1dcc16c8647131e))))) (q (q (q (q (w 0xd743d68ad303ba 0x1eb421485570f12 0x1d437b80b106ba 0x5cc01b851f0b62) (w 0x1d4058888906be 0x155c3d64153806e 0x31741ae85b10dee 0x147c03a803704fe)) (q (w 0x8660588153103e 0x38410c859301c5 0x207c62e827f06ba 0x1d42de80b102a6) (w 0xa3c0b980370a3e 0x54e2d08584806f 0x1f9416d824b084d 0xf4c62941738d62))) (q (q (w 0x17b45698a270456 0xf4c62e42198162 0x159c05885ed0456 0x86628f80b10432) (w 0xd746fb878b12d1 0x147c058881f18ba 0x86403a86f70502 0x1e2c4b5422b806e)) (q (w 0x2c41af835d1bee 0x8ac28f80750dee 0x107414080370432 0x1bdc05885d502e6) (w 0x5ce004803700ea 0x8664ea871b1459 0x8ae53d871b13d9 0x2c401b8173103e)))) (q (q (q (w 0x1d40b980fd00ea 0x207c64d40fd806e 0x2c407e8173994e 0x1d207ec03700ea) (w 0x5ce01b80b102e6 0x1c6c4f780d50821 0x328440f8a4114fa 0x147c03a86f70162)) (q (w 0x27ba147c173006e 0x29f44b5871b1bba 0xa3c650881f1482 0xdc28f80b100ea) (w 0x1e2c1128968851f 0xd745048819135e 0x128c5128c5d01aa 0x1ac41478ad30456))) (q (q (w 0x2c42f680fd02e6 0xdc28f80750dee 0x24b440f851081ab 0x2c401b80d501fb) (w 0xd74472403780ea 0x128418940d5993a 0x1b6c07c83c30c7e 0x363c55c41738f2a)) (q (w 0x77a112cac113de 0xa3e0d481a702b6 0x19442481df0e6d 0x26a032c28f00d6) (w 0xa5a147c00b001e 0x106457a42db9aba 0x5dc0c08a108627 0xfb41f583ac866f)))))) (q (q (q (q (q (w 0x1d746488c2c86bf 0x45c0d243a58fba 0x1534605406980d2 0xfde1ec8b9887db) (w 0x27b201ac03512d5 0xdc54e44118146 0x109e30d8615151a 0x2502214c54d0d51)) (q (w 0x1c4c79f445180de 0x1476109898c8947 0x147e28485511a51 0x138e0078dcb09c5) (w 0x245450482530739 0x38c4c684cf0222 0x376432186530fb2 0x1864080864f09c6))) (q (q (w 0x2a7401b8a8d0fc6 0x1cbc0b689ec89c7 0x39c25286190a26 0x5b601b8a8d0c86) (w 0x39ea2aac81515a5 0x1b6c271816d00be 0x2b4a0b6c4b7153a 0x2b245f185f71036)) (q (w 0x12dc0b6851b09c7 0x5b654e815f0db6 0x1b6c28d815f09c5 0x15866288ace89c7) (w 0x15822b3c43b135d 0x190c54645618b62 0x18643544577806e 0x164e2b08037151a)))) (q (q (q (w 0x151c285874d1379 0x16560d3801900be 0x151c00d80211cf5 0x1ab436086bd0e9a) (w 0x844329898c8043 0x8424280b31282 0x2a3430c8ac70b2a 0x14bc2b084e3006e)) (q (w 0x146c0af85f30b86 0x19ac2c789ed0db6 0x38a010cab70b26 0x142424f82890afe) (w 0x27b40108acf0e62 0x15dc2c9866b0b1e 0xdc54686190ac2 0x2b3c1948ad28043))) (q (q (w 0x1424397872b13da 0x84252864301ce 0xdc546861902da 0xaf2010ca9d02be) (w 0xf641258c1710aa 0x69c10d89408167 0x2c8a073c05f0126 0x26340558a0909b2)) (q (w 0x298c41e8019042a 0x115c4d784411166 0x23c436e87ba82db 0x11042e288b30bea) (w 0x9b40af83a302da 0x19cc56942bd88ae 0xaf21d1c15f1cc2 0x1a8215ec66d0cea))))) (q (q (q (q (w 0x6403b85470b22 0x170c25e820b034e 0x14bc2f985f702da 0x2a345318ac7057a) (w 0x27b4137815f00ea 0x1d6203bc82704da 0x1a1c2a28d3f0ef2 0x92c55b86ad0d7e)) (q (w 0x43c02f89030576 0x79408181a70032 0xf64055898d042a 0x21544d78b631412) (w 0xfa4164843307d6 0x298c563825f00ee 0x9bc0af8075151a 0xdb40b6407793da))) (q (q (w 0xebc74e86730cea 0x1dc777831d1d4a 0x9bc0af8075151a 0x2b4a03ac3a313da) (w 0x3ae45554077886a 0x40e0478e7e8157 0x2aaa087c0370155 0x49c48a416d9d62)) (q (w 0x93416242bd826e 0xb260468c7a849b 0x6ca0bac17505e9 0xd6454642f5884e) (w 0x1f646014359821e 0x109c05543a38966 0x5d4512435986b2 0x2d8c4808b2282eb)))) (q (q (q (w 0x21c03d891487d7 0x2a740b980aa80f7 0x8ac2d880aa810f 0x381407144418a46) (w 0x3ae455586430c32 0x1f8c25284050882 0x148c37b810f151a 0x1c1c55f822b04fe)) (q (w 0x1c1c55f808713da 0x27b4291827f0456 0x6040bb8914810f 0x2a741ac826482ef) (w 0x9961ed82648457 0x6e41d181770455 0x186c3f3813b0366 0x8ae75c82651556))) (q (q (w 0x2a740dc8ea30115 0xf741158a8d021e 0x9fe30a80aa84cb 0x2a340878a9d04ca) (w 0x17040b142658456 0x9fc0db41638b7e 0x4dc09381770116 0x43c54e83dd04ca)) (q (w 0x176a045c22b151a 0x13c20b1c5df02c6 0x1ec42c5881d0ad2 0x26bc2ed81630876) (w 0x2894335868f1282 0x2cfc5ee807b0202 0x18540db81b300be 0x2b1c53d8eb91556))))))) (q (q (q (q (q (q (w 0x3c569808b010e 0x43c54e8181007a 0x386a007c22b151a 0x3c03dc1810c2e) (w 0x8ac546810f153a 0x39e2007cad30ac6 0x316451d8ab70466 0xd943db836f06da)) (q (w 0x5c53d83ad0762 0x5340bb843b0592 0xbd44d781b91d46 0x2aac1ed87810c2a) (w 0x2b1c4138c5d1d02 0x2a340878a9d14c6 0x22c04389ed0456 0x5de00782bd15a6))) (q (q (w 0x3d240c1827f0365 0x3c15e8177144a 0x2a340878a9d0332 0x12ac02c400f8456) (w 0x5de4f4847880b3 0x356c066882b0689 0x99c14d829905ce 0x20fc65d88a300ca)) (q (w 0x2e142af88d70a4e 0x285c6b1893d19ae 0x196454e847b079a 0x2a5c524801f1522) (w 0x122c38986b5051a 0x41c08b810100e6 0x44c4bf811913f6 0x19644bf40659462)))) (q (q (q (w 0x1cc0d482130457 0x21944fd801f1522 0x9964178a9d0d6a 0x2a7413281130455) (w 0x27ec00f8a91105e 0x5da115c6b510ca 0x5de38987b51a92 0x1920efc1df0991)) (q (w 0x6a2032cdaf0456 0x1dca115c1a309f6 0x13c2132c3070ab6 0x242c452845311c2) (w 0x348a13fc7831212 0xac5aa42bd811e 0x217a164c7d51baa 0x1c6c18843458fc6))) (q (q (w 0x282c03388de86b3 0x209c50589fd18fa 0xcc18443a39416 0x936047824c87bb) (w 0x2e414d825f0719 0x5642fb44058662 0xc1e1838c428883 0x119c420861503c5)) (q (w 0x90e1218a0a83c7 0x58c229c15b0a2d 0x19642ae8b7f08f7 0x27c42338a03098e) (w 0x27e412189f70746 0x31f2121ca0b18fa 0x119c50582430ca2 0x25340f1841c8487))))) (q (q (q (q (w 0x1bc7a241e38486 0x57c6d08ea48487 0x78e0f18c7e8747 0x2640be88510e75) (w 0x1562be8054883b 0x119e4c5811312cd 0x127e2218bf50171 0xf6c3f08d710122)) (q (w 0xd743f0849e8967 0x12cc1668a90893f 0x98613082da859b 0x21d216dc11f1bf9) (w 0x12ce19883611762 0x25fc08f865114fd 0x108c7998a94898f 0xcec328846d0642))) (q (q (w 0x19c50b87dd0886 0x3be432c84c68643 0xd9c4ef83211526 0x35f2190c067142e) (w 0x2e0c11e8aed02b6 0x8f62ae8119152e 0x76411e859b1525 0x285c53f86450caa)) (q (w 0x256c236842300ce 0xc841ae847107be 0x1ee424e423d8ca2 0x2a546be85db0d5a) (w 0x25fc2ae80e10226 0x196432a8d6703b2 0x19c50b8a970c8a 0x277c53f806514da)))) (q (q (q (w 0xc86166895b0122 0x191432a82c103b1 0x16c419084b3152a 0x2a4c17b806514da) (w 0xb344ad8067142e 0x194453f809113be 0x1ea42bf86a880cb 0x1ffc32a81d90b42)) (q (w 0x110c19d8c2d0c4a 0xb3432880650eba 0x2a4454e823d03c6 0x20a4413881f1462) (w 0x9ca032c5f1153e 0x20b454641d98b62 0x1f9c672423d8146 0x3a942aa83b084e7))) (q (q (w 0x3a02160c15f04be 0x25a416080b30e5a 0x238a059c0a30116 0xf643f38493092a) (w 0x13fc27c804a8583 0x23c0a589151a3e 0xb0452f827b0f12 0x328c653835d1686)) (q (w 0xf643f386f70a36 0xaec72388548097 0x2aac03a80e7045e 0x57c05980210096) (w 0x25a43f3828d0bda 0x861ec80a30116 0xdcc33c8295165d 0x2b3a03ac3d90fce)))))) (q (q (q (q (q (w 0x28945698075104a 0x860518abf0042 0x92c05982731449 0xa5411140758146) (w 0x28c3f383730cf2 0x20fc244827e8167 0x15b4317881b0b86 0x2f8c2fb85f51c06)) (q (w 0x9bc410826d1592 0x2adc0598a2502be 0x29ec28884bd00ea 0x298c5638abf0042) (w 0x86051808b12d2 0x17b460881d31d01 0x19e40eb408b8146 0x22c11440b386e6))) (q (q (w 0x68c108894107ee 0x124c080813f131a 0x1f9c0598a2502be 0x39e051800f12d2) (w 0x57c1ec8de91cc1 0xd1c045800f12d2 0x1f9c0598a2501ce 0xe8c569408b8146)) (q (w 0x97c55f804b1dde 0x28c007896902be 0x12e03a808b0042 0x289413b827d0581) (w 0x28c04580210096 0xf3407a846a8043 0xbf468089ae8097 0x263402582590706)))) (q (q (q (w 0x3394007896910a6 0x1f9c6558d410202 0x12e51283cd06e6 0x2aaa03ac12f11c5) (w 0xe6c00f803917b2 0x6446ac807514e6 0xdcc00789690fce 0x1834555408b953a)) (q (w 0x3d403a801f1be6 0x22c45a83c716d6 0x12c54e85c70fde 0x1f9c51283cd06e6) (w 0x12e007896913da 0x29ec045c21507c1 0x25a4306860f1556 0x4fc4c68101001e))) (q (q (w 0x186444a8a7a8167 0x2cc54e81e51556 0x2634080800f12d2 0x308c31040b3827e) (w 0x25044d780b70b66 0x844100805f14f6 0x2aac5758e7b112a 0x24944d740e783ca)) (q (w 0x8541008a7b1556 0x74e0d281a300e6 0x2aac492834314f5 0xe5c1178251003e) (w 0x2a7400789690c42 0x7960ab833283af 0x25a407381d7135e 0x171c2038abf001e))))) (q (q (q (q (w 0x263405980e7153a 0x1f9c080813f00ea 0x2a720ebc00f12d2 0x2634073814d03a6) (w 0x40409f807503ae 0x25a44f6804b1b2a 0x16400f40e7801e 0x1a3c4d08aab0022)) (q (w 0x55c6f189af0c42 0x2cc6f681d3029a 0x17b400789690202 0x2aac3478bce80b3) (w 0x18841ca8251003e 0x2ce2f6800f12d2 0x16468789af031a 0x166211800f12d2))) (q (q (w 0x2ae4c686530155 0x3c7454e405980b2 0x108c007896900b2 0x26bc0598a9c80b3) (w 0xeb4687814d02be 0x1d4211800f12d2 0xd943eb87d900b2 0x12c4f680e70f9a)) (q (w 0x57c0d3405988d6 0x1ac438f832c80eb 0x55c3418e608167 0x2afa073cad30876) (w 0x30340f98acf0652 0x1834321864f01c6 0xb4400f41d38b8e 0x68c53d81010bda)))) (q (q (q (w 0x75e00789691a16 0x75c55581d315a5 0x3c4b489af02ae 0x74c0738a9c83a7) (w 0x25a44f689af0402 0x12e055804b001e 0x142c69b80890e01 0x13442d9861317da)) (q (w 0xdbc15440898fd6 0x2a740878a8c8157 0x74e24f847081cf 0x75e3e287bf102d) (w 0x18842268761138d 0x14943d241f388ca 0x2c8c0ce82988447 0x10d40a8815b0cfa))) (q (q (w 0x6761348b671366 0x1df4136888b063d 0x3452114c439163e 0x2a6c322865501da) (w 0x3a044138aa90146 0xb2a12cca7915a2 0xebc1d6835f062a 0x9ce267850884df)) (q (w 0x6ea13bc34f08d1 0xf340f141bb8c1e 0x16c027850a84fb 0xaf4081877280b7) (w 0xd743988dab049a 0x40e2d8806707a6 0xb2126c2b10e79 0x19a2016c72509a2))))))))) (q (q (q (q (q (q (q (q (w 0x1ea213fc68d14ee 0x15c3c9800d0aae 0xee422484650c12 0x16c4309802d0fde) (w 0x303432b800c8553 0xaa423642b18c8e 0x132c13f42a98f32 0x2a3213fc5290a66)) (q (w 0x2a3a160c9690cc6 0xb0440f896b0cc6 0x340de864f00be 0xe34344814d0bfe) (w 0xaa405c8da90d52 0xf5401681030012 0x9fc3cc83cd03c6 0x1fbc2d886130562))) (q (q (w 0xd5c0bc410380ce 0x9fe01b8c4c837b 0xac607382a980ca 0x193c08182c180ce) (w 0xb3626688e68597 0x1aa2168c81f135d 0x2406bc5b101ae 0x186425382cf059a)) (q (w 0x25a440f8988859b 0x69c4b6892085ef 0x26c218fc1591496 0xbdc02f831f05a2) (w 0x1a6c1d08457032a 0x35ac03380650052 0xb3471f850b011a 0x186432984a7059e)))) (q (q (q (w 0x18d4354408d8b62 0xb3608c8b82832b 0xb3e54f8037151d 0x40c165808d0581) (w 0xbe40f1408d84b2 0xb2e75580e28207 0x292c75b42d180ce 0xc7e40f898e85ef)) (q (w 0xc7a190c78503c5 0x40c4c642f785ee 0x17c17b804b135e 0x19c473850b03b2) (w 0x40e32986190b62 0x2afc55b8d8f03c5 0x892025c04b13da 0x1c940258321103e))) (q (q (w 0x121425282890e62 0x35ac2bf85790206 0x18642d880670d52 0x213a025c2c105a2) (w 0x5d41ea80e50272 0xe8401a881f12d2 0xd630c85d500ce 0x12c01a84251851)) (q (w 0x654160806705a2 0x19416086190b62 0x29a01ac08d04b2 0x184c0c48bed00ae) (w 0x1824008404b8fde 0x1fbc309819109aa 0x19c02583a881cb 0xd6046803501ca))))) (q (q (q (q (w 0x16c4713855100b5 0x184c2a187d90322 0x2e43b389848097 0x16e22282950892) (w 0x12e29485b10096 0x1fa202dc52900b5 0x201435987db0c9e 0xa2c6d482dd069a)) (q (w 0x22d4713852d00ce 0x6242d885cf00b6 0x1b6c025852b06f6 0x16c1e283d30fde) (w 0x12c295837b0312 0x12e3f785b10db6 0x1c94072c25d157d 0x19c072410380ce))) (q (q (w 0x11f40278e2681cb 0x3e45828bed0fb2 0xa5407284d1161e 0x184c2d88103037a) (w 0x6440c4852a809f 0x372025c04b009e 0x193c160404f86c2 0x96404680350096)) (q (w 0x29ec40f8a7c806b 0xd601a80670097 0x23601a8ba914dd 0x1eb2072c80903c5) (w 0x40e38f875d0886 0x2cba09cc18f0971 0x8402c417587a6 0x25a2010ca9d01ce)))) (q (q (q (w 0x209c7614059801e 0xd41eb4189806a 0x1c9402d41898312 0x62202dc5a902f2) (w 0x9640f183cd03a6 0x1a5c2cf86fa82f3 0x646053860a8313 0x6440ecc0a300c9)) (q (w 0x1ffc0c487990772 0x112c40787c70fa2 0x1d9422280b900b6 0xc5c5c1405b852a) (w 0x2984521418986fe 0x8dc0c483d50c2e 0x27845508a811522 0x8dc16641918146))) (q (q (w 0x27bc4b58a8f044b 0x64456288270a92 0x111405c833b006a 0x1f7c0bc8259011a) (w 0xd402d87c30f8a 0x16e1f98259011a 0x200440680b90f51 0xed430087db0afe)) (q (w 0xfc42cf8de30996 0x1fbc3ef85c70c1e 0x9740c48a8084bb 0x6264f08aa1046e) (w 0x1acc3f7824d104e 0x5e402d81750676 0x97612c8035011a 0x126467c88c3087d)))))) (q (q (q (q (q (w 0x6fc31682cd08be 0x8dc3568c670a8a 0x25ac560820b1b1e 0x9744d889ef1572) (w 0xd43f7824d0312 0x23a43598179100e 0x23419d805b02ea 0x28c54841bf84b2)) (q (w 0x6fe0df81d884bb 0xc08a81710349 0x219c461849909da 0x33e43ac88fd1206) (w 0x37143b4854508be 0xe35682371b1e 0x2a0a0b8c7ef0375 0x24e2001c9dd0006))) (q (q (w 0x361408c86b7044a 0x78447488070006 0x6ee0f383808007 0x8dc21082571619) (w 0x333442b8cf91156 0x1ed42e08389107e 0x177c2ed80250f72 0x2524403853d1706)) (q (w 0x72c145803d0cca 0x115c1f48a51071a 0x78419d88e90742 0x72e0b8818f0bda) (w 0xc2400485590151 0x2e0c713822f0516 0xb8c3b2880f0f8a 0x63c47981cb0172)))) (q (q (q (w 0x6ec0ba87ef049a 0x14a42d489848153 0x1ffc05c8665101a 0x85c05441cb9002) (w 0x1fbc126818906fe 0x5d419d86b303b2 0xc54240a98376 0x6ec0e580a912b2)) (q (w 0x1fbc126818902e2 0x6fc47981d90bda 0x1acc0bc80350742 0x23419d805b02ea) (w 0xe12c88c704b2 0xd5c3ad818303b1 0x762054c3d508d2 0x626392879d0342))) (q (q (w 0x10145b7806d1271 0x36144f041bb8662 0x257a0ddc1bb037f 0x6ee0dd894b123e) (w 0x6ec43788271111 0x52c355825f0776 0x23cc236879d0312 0x1e6439281750676)) (q (w 0x2a63a484d10152 0x197c0b880f70399 0x2dba07bc63b113e 0x6264f78ab91112) (w 0xcc40c488270321 0x1f0c378825f08da 0x3dc054880f0f82 0x1c940ba833b09a2))))) (q (q (q (q (w 0xde452881d90fda 0x2fcc28240a98702 0x1ffc0bf873f037a 0x1c943f680a90f9e) (w 0x16c0bc80350006 0x9641c28259011a 0x219455b400380b6 0x195c323800c80b7)) (q (w 0xddc097839c811b 0x5ac25f85f68153 0xeb405583b081ef 0x3462097c3a108e6) (w 0xd4423f416b82fa 0x1674622408d811a 0x216448641758b4e 0x28c20bcc5a70b3a))) (q (q (w 0xf920bfca2f0162 0x1edc34f41898f0e 0x24320c8c3ad025e 0x196c17f41bb8022) (w 0x2b41f241bd8c92 0x6ce0be81b28397 0x79e03581150349 0x3822112c1570485)) (q (w 0x132c70a42438e4a 0x3746b2809a849b 0x4fe09f81e28137 0x19146068655058d) (w 0x207c41289ed13d6 0x234423d428993de 0x19642ae894b13ce 0x21fc03389d313b6)))) (q (q (q (w 0x184c41489d50caa 0xa2430689dd0c2a 0x27b405189df13de 0x78a0dfc1bf1a66) (w 0x1efc648428986ee 0xb1e1ed81e28583 0x1172168c5ad1105 0x93c0f142dd8e46)) (q (w 0xbde1cb81e2849f 0x78a184c39b03c5 0x4ec0f143178732 0xca61ce81e28277) (w 0x50a196c39503c5 0x4f40f1414386fe 0x49e09381e2827b 0x78a09bc13703c5))) (q (q (w 0x1f840f141418282 0xd1e3f381e28667 0x78a1a7c7e503c5 0xf640f143518726) (w 0x92612481e286df 0x78a1bbc3d103c5 0xe3c0f1437386e6 0xdd61ba81e286f7)) (q (w 0x78a125c24b03c5 0x94c0f1425184a2 0xe0e1bf83e284a7 0x78a12ac37f04a9) (w 0x30e40f14385984e 0xe3e62081e2871b 0x78a1c9cc3d03c5 0x32d40f14395873e))))))) (q (q (q (q (q (q (w 0xe6666781e2872f 0x78a1cdc8b503c5 0x7a40f140e981d2 0xe7666e81e283d3) (w 0x78a1cfcaf303c5 0x36f40f1401f803e 0xea61bf8dd48747 0x78a1dacd2103c5)) (q (w 0x347c0f143b99d46 0x51e1bf81468777 0x78a1e3cf2703c5 0xdfc10b43c98792) (w 0x24604881e2842f 0x78a1e6c37f0dcd 0x1c340f143d188ba 0xf6628381e287af))) (q (q (w 0x78a1a0c34103c5 0x96c0f143db9d4e 0x3d607a81e284b7 0x14ea1f1c68103c5) (w 0xe440f143e586fe 0xa0e1bf82828723 0x78a0eac37f03a9 0x3c0f140fb81f6)) (q (w 0xb261bf82c8801f 0x78a02cc05903c5 0x840f141d383a6 0x2a605481e28043) (w 0x78a1bfc37f12e1 0xb740f140b38166 0x17743dc8ba483c7 0x332a00ec01d0036)))) (q (q (q (w 0xa2419442dd82b6 0x18841fd80db0606 0xfbc05f81f708ca 0x10cc21b88968607) (w 0x1c423886b02de 0x5be0378300800f 0x836008800d0419 0x211a1f9c3750651)) (q (w 0x263a1fbca3b0806 0x28921fdc96b0d0a 0x13146784405986e 0x36c43288e808843) (w 0xb2c309868d084b 0xb2e32886430c9e 0x10fe30985b11815 0x15443e9874b0651))) (q (q (w 0xd3c616833b074a 0x29bc45c8aaa889b 0x4a448a445d9466 0xfe41e082f5050e) (w 0x14d41458a2507aa 0x186c0bd83c11826 0x26bc512896907aa 0x28c5468aab147e)) (q (w 0x2a741358a248253 0x5ee5468aab135e 0x28bc4cc826b15b5 0x194450a426b80ce) (w 0x378c1f8426b84d6 0xa1e0c785c70fde 0x23cc4c0816f126d 0x2094554865f05eb))))) (q (q (q (q (w 0x29bc143861112ba 0x28640c7839b02e2 0x2a4451989a31502 0x21a0b8c17b04d6) (w 0x1042135c7150382 0x70401a812917be 0x289451f8aab104a 0x328a094c1710146)) (q (w 0x21c05a853906e2 0x28fc4d78a250252 0x43a094c1710146 0x4ac29c410f8162) (w 0x9ac1e980b514f6 0x4e2043c9af010e 0x1f641de86050c26 0x1fbc1e98ec90802))) (q (q (w 0x29ea05ac68f031e 0x25a4309829b00e6 0x39c3478b110c0a 0x177424280888257) (w 0x1cc0368a7b1282 0xf94029829b0516 0x16ec7818e2712d2 0x2d44f6812b0fb2)) (q (w 0xe6c34781fd010e 0x26bc51287ef031e 0x17540738aab147e 0x284c38d8bde810f) (w 0x191432a80d301da 0x19c04c89d3129e 0xb644e8408980ca 0x257449b83d5106e)))) (q (q (q (w 0x1c6c14d807300e2 0x2d44128002816b 0x28644f087ef031e 0x43c0448a911346) (w 0xf4c13b89d08113 0x268c50c87ef031e 0xd7466440b59522 0x22405a806708da)) (q (w 0x2260948087021e 0xd4c1788379074d 0x12bc209803a816b 0xaac32a873b1226) (w 0x389c1e280530542 0xde40e48147185a 0xf24171842f1002 0x63c0fc81fd0fde))) (q (q (w 0x5fc05a81f50d1e 0xab41118b488077 0x1fbc71383c5179a 0x4ae3b2828d141a) (w 0x1f64305857d0e75 0x7ac05a803b0256 0x63c34781fd0fde 0x21c5198a0d02fe)) (q (w 0x223a01dc9990baa 0xa6c0398951083a 0x28b401d89d50432 0x21c0bf8a330d1e) (w 0xaf201dc9990baa 0x389c1e2828b055a 0x5d448684d10fb2 0x387430186050902)))))) (q (q (q (q (q (w 0x184c49286091de6 0x1a3c3f7818f0076 0x2664506817f1466 0x4a42ea80870112) (w 0x10f421c830f062a 0xee211830b0862 0x21e25b86df1a61 0xebc1d5849d000d)) (q (w 0xc22044c7b90b82 0x1cac36740b58202 0x6c2094c4a10ebe 0x4ae04186170302) (w 0x4e63958a2b0a25 0x3a0209ac135064d 0x144c39585c703b2 0x12944a984a90c3a))) (q (q (w 0x5c62a68666828f 0x6ec2cf81790359 0x51c4a985c90a9a 0x51c2e381d8828f) (w 0x216467982fe828f 0x20c25286430c9e 0x51c082895309be 0x5c20bac7e30c3a)) (q (w 0x180c28581bd0c6a 0x18740c084d3049a 0x28c0d641718106 0x137c0ba817100ca) (w 0x1f8c30e810512a6 0x5c62528147026a 0x144c284808308fd 0x211475e8abc82eb)))) (q (q (q (w 0x1ad404180110c92 0x16c42a685d509ce 0x41439581750b3e 0x51c0b889530fc6) (w 0xf32041c4a50c3a 0x120c2878667012a 0x16c4041847f0a6e 0x5c439581750a9a)) (q (w 0x51c1c68135020a 0x12943f189530c3a 0xc6c3ae821e8107 0x209c01841058cce) (w 0x51e4228ebe826b 0x16c42cf81050c92 0x1cac25285090a9a 0x139409a840c82e3))) (q (q (w 0x17542f680a3032e 0x41209ac69b02e2 0x2cac395865b0c92 0x1a6c4168eb902eb) (w 0x97209ac13500ca 0x5e609a8ebf0ca2 0x4c157857b0f55 0xac182814304aa)) (q (w 0x1f2c28c86cf1bb2 0x20c25287e30f92 0x193c32185b10e56 0x4c23f4143936e) (w 0x1ac4206873f0056 0x190c327814301ae 0xae0b88179136e 0x23c01482c91bb1))))) (q (q (q (q (w 0xb2c75e40d7894a 0xac16581751556 0x26dc333402b826a 0xdfc3ea80850252) (w 0x7541418dd912ca 0x12943f1802b0012 0x107a015c72b0106 0x6ec1d484810b3e)) (q (w 0x4a639584a50b96 0x4d6008859f04e5 0x25c159847119a9 0x2d5436785b50f42) (w 0x120c508850f0a12 0x4a46ec812d08fe 0x197c32980830fc6 0xac32e864b026a))) (q (q (w 0x4e2041c4a50e56 0xac325808301ae 0x14c2015c72b094a 0x1f540dd813507ae) (w 0x4fc32e8dd90c96 0x1294015825b0e56 0x14242d881048107 0x1cac23f852b0a62)) (q (w 0x20c252802b04b6 0x4d42d489c88107 0xf5c3ea839e812f 0x129404b808281af) (w 0xae395802b01ae 0xac3248643028d 0xac30c81468057 0xae015860f03b2)))) (q (q (q (w 0x20e2e585c90375 0x51a04bc6c50651 0x18c38c40d78eba 0xa401740638456) (w 0x93c1944029817e 0x47c5c08f12805f 0x16fc2438da2820b 0x176c2ef8025047e)) (q (w 0x2bb2094c119059a 0xca2096cb67008a 0x300422d41358202 0x13cc2af84da8273) (w 0x33a432a80d28287 0x191403380ed0402 0x11c0b08ed681a7 0xec402180890406))) (q (q (w 0x1ab452b8d5705da 0x257c21d8269092e 0x34c4b1894f12c2 0x96419d80f9197e) (w 0x12140df84e7104a 0x10e03385ed08ea 0x355c22684eb1a59 0xce44b082691e66)) (q (w 0x122c4af87dd0eba 0x253c4ab843b0e36 0x284a044c5d5090a 0x34e1008ce907c2) (w 0xbfa044c1bf0112 0x195432281630aba 0x22406988bc82e3 0x10e03381bf0086)))))))) (q (q (q (q (q (q (w 0x19c4a78b810755 0x5d638d84028113 0xfd20b3c43f02cd 0x309422689cf04a2) (w 0x22f20bcc95f0baa 0x122c0bc83830f02 0x19c4a3816712ae 0xb0428a41678086)) (q (w 0x11c449c876b05fa 0x19c1c187f10ce2 0xfbc47b817082f3 0xd8c02286550c8a) (w 0x7f419883250536 0x5340df862108da 0x1dac128846082ff 0xb740b841978666))) (q (q (w 0x5fc0cb8b911562 0x19c242868f02f2 0x694245871b09ce 0x5fe22c81bf00e6) (w 0x269c43c819d1a11 0xb740a881031072 0x265c4d489a50b6e 0x6b60d280671246)) (q (w 0x11ea0cbc1970c41 0x2e4455885d70aba 0x23cc32a8645032e 0x122c2738067090a) (w 0x110c0cb846c8363 0x12140d889390377 0x5fc0d681790916 0x122c24681a90422)))) (q (q (q (w 0x12140df80730e36 0x59e0b3804308ea 0x5e657482111261 0x33a41c4820104dd) (w 0x5fe1b381571646 0x1914076865519fd 0x6f60588064835b 0x764076865503b5)) (q (w 0x7261ef81be8383 0x17720eac09903b1 0x19644a2821702ce 0x135c30541db8b76) (w 0x3ccc4b081f58fd6 0xcd4576814d03b6 0x1a344ac81c112ae 0xe0c0df865101de))) (q (q (w 0x7544b583a103aa 0x36bc32c821681df 0x257c2cd88bc83b7 0x19444ac80ef03b6) (w 0x3be0ea81c112ae 0xacc32c83070da5 0x37415c8d650066 0x168c05f835b01b6)) (q (w 0x36e161880e8067 0x25f477f8dc111d9 0x54432c8a871dfa 0x1ab424e83a108e6) (w 0x3bc3288a8f0452 0x2b720edc3670e1e 0x2bb4211846d06ba 0x76e3288a8f03b6))))) (q (q (q (q (w 0xa7c378880107cd 0xd7415b82a510aa 0x1fac0f7852908da 0x209427441ef89ae) (w 0x2bb412f814d1102 0x2a3c0f7842316ce 0x76c54281d909ae 0x19444cf86910d6a)) (q (w 0x1cc5ba84a283b7 0xe840ed81bf0706 0x2a3a0edc0ef0332 0x194407781db1bd6) (w 0x196477e817e83b7 0x2a1c0778457100e 0x1cb41c141ef8ca2 0x1fc401983828407))) (q (q (w 0x24cc18084f48067 0x267c0cc803315e2 0xe840ed8a8303de 0x76e07786510382) (w 0x5c4065816f1275 0xcc22981190d36 0x19440e083a10f2a 0x3bc0ed81190332)) (q (w 0x262c0b7893e82e3 0x36c1c141ef81de 0x36e3ee87810eba 0x5c406d803303dd) (w 0x19440e083a10cb2 0x11c206dc0ef0332 0x1d7422187ad0406 0x26c441289ad0b42)))) (q (q (q (w 0x3bc0cc83a101b6 0x4e6245813881b7 0xe2409c8ab108f5 0x3bc06d811906ce) (w 0x316a0b8c1db0aba 0x82464e80d50f0e 0x70406d81710dee 0x33a410080ca81ab)) (q (w 0x76c08c80d502fe 0x3bc22b88070d36 0x3560e08f730197 0x35f42488e530259) (w 0x942df803314e2 0x8442ef85db1262 0x6642ae83a108e6 0x2c8c1b3838905de))) (q (q (w 0x29d40bf899d14fa 0x201c22b80ef0232 0x32c0e0865114d6 0x35f436c403381aa) (w 0x36fc01f801d02a2 0x35420480330352 0xe2459182ef14fa 0x15741b383a108e6)) (q (w 0x32c535811914ea 0x7607786510382 0x191472140338242 0x29d45538ab08197) (w 0x122c1d2890681ab 0x340098011090a 0x8bc32285df0b2e 0x740e08119172e)))))) (q (q (q (q (w 0x36c3228e5a81b7 0x7432a80cb003a 0x76019865103aa 0xb1c1ca813b15ad) (w 0xce00e8099037a 0x6fc37b83d1193d 0x13d2065ca6b0e36 0x1cc0d3899f0402)) (q (w 0x36e4ac8a6b037e 0x1e3c40786b1053d 0xd2c0fd880117a2 0x1614232836106aa) (w 0x17ec2fc85fd0136 0xb4405f8303031a 0x13d440889330396 0x191432a8e430cb2))) (q (q (w 0x4041ca80db0d1e 0xccc0df8073034a 0xcc048895914d6 0x36e0e0801d03b2) (w 0x11340dd82530961 0x624502862081df 0xd0c1988a8508da 0x2440df80cb1e52)) (q (w 0x390c2d081c114d6 0x55c4cf86450caa 0x74019895901b6 0x1ea40c487328243) (w 0x188423287650f5a 0xa6a096c09107c6 0xe0419883e91476 0x8e4119812d08da)))) (q (w 0x16840778a830242 0x32c54383a108e6 0x1cc3228e4302a2 0x267c32a8091037e) (w 0x256453580db02ae 0x2b740e0801d0066 0x65c651151e 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,1139516820878655560),(3,144294014114227627264418196650797851262980),(6,119860593524869),(7,138548733771828),(8,119860593524871),(9,119860593524883),(10,981897982155915292),(12,17593863946245),(14,1139534413735321653),(15,8412152194057900466201),(16,9298122889585092427828),(19,62871669684270893469147278),(20,7674777867207213981829),(21,132506520821961),(22,72846304000439192561197189),(23,9002812843821622140980),(24,11073994836),(25,1139534413736124471),(26,1013416031312281672),(27,15100207189),(29,572025328839942191),(33,2821350557471269979788301322207309786958241812),(37,16913072200),(39,8892267498363100971144),(42,126457260597391),(43,9076811514592278274198),(44,138546787024920),(45,623990693146725068796143673369),(46,609136323133350497794323972231),(49,123615875086331373792002073),(50,1753174),(51,139103321989303),(52,382828509992763397),(58,391843406298685448),(59,1134975280046628919),(60,702645113209921557),(61,968384433152532615),(62,7969961819877565210759),(63,328789163828871193),(65,117112150016204),(67,549710667369567939914004676663),(68,5132006761077830027826680301813780),(69,3578997135614385790996),(70,1013423179211972742),(72,1139534413736255540),(75,73753219784632439168729140),(76,1139534415212847257),(77,515043509127709528072547057798),(78,328793011515498503),(79,247715023881969672),(80,8264843990133075779605),(81,2072663),(82,8892262985418564313228),(83,981902929958609095),(84,1098995418073817140),(85,262463237633895815541051154436),(86,1013428677844263057),(88,16979255381),(89,1085494519158644788),(90,9002839868169238511637),(92,132504104681649),(93,4422080338314117699579800034803847),(97,596757224307729166372619198502),(101,1139534413735559223),(103,76473450466214450725904529),(104,88859811125191751070040070),(105,60453005780238918110879764),(106,1026930673384751189),(107,132507057823968),(108,51682885394454),(112,1085494517682479280),(113,1135026966690889852),(114,9335178533707510562868),(115,138552828133500),(116,1139516820879081524),(117,1139543212379906212),(118,123709488226505),(121,11953940565911451246596),(122,1031430430359216180),(123,423386198628032519),(124,8892371098751414640836),(125,9335083949869669654580),(126,138553901777001),(127,7932901679850289528979),(129,9335137995816192049345),(130,46733606690845),(134,14647097636781151133702),(135,8322211925),(141,454892702778236933),(145,1004423127856300062),(146,26297235908875983368978457),(147,84122639949876),(148,17614299395583883908536871752613298201),(149,968384431072116871),(151,32038821863774984626946052),(152,7969898764533234868357),(153,968374535333118078),(154,1098976176619552789),(155,84122639835188),(156,3837377677628094783541),(157,117108257234996),(158,86321663090740),(159,117108525670452),(160,117107988668468),(161,31435797935132651807080456),(163,2064608),(164,71939609662750368669941926),(165,1071984270166769830),(167,14647012049144898576388),(169,72846562295392469364818062),(170,8560329705974398378119),(174,17614035657403322253988199937570127876),(177,3911092592480604028934),(179,2821350557471269979788301322207311988531634196),(180,69824827285535),(181,7969961827575153287321),(182,138554573062268),(183,328791911802544145),(185,8892371100951109099721),(186,328789163828887559),(187,2535563674273300569215257234710534),(188,60452489735298155850965012),(189,76166901860644766840438814),(194,126459139047529),(197,1035953273654026336),(200,262473816398949775843290062870),(202,123709756735696),(203,76473007582222696930598964),(205,67707889638215354966122592),(206,2576128494387962280986937770975257),(207,8892375605650314944687),(208,8781695141208057897161),(214,1139534415212912766),(216,2821372337204287892296069942410228310512705556),(217,7969961814928152273044),(222,16980295765),(223,1376296),(224,139103322054849),(225,968361341193584766),(227,986394433817075869),(228,106115288473640),(233,1139543209829400628),(235,9039990069743500648605),(236,2072790),(238,8892407130847169839230),(239,2069018730951779147328130038013958),(241,69823915646403678932639796),(242,247715023881969684),(243,328791911534084101),(244,869295345209040948),(245,1966272),(246,72846340826363998915141768),(248,722987209224346665920328048644),(249,596757225119624645330263810207),(250,8523395679382683639958),(258,1139530566788038782),(262,981897982155931678),(263,869264004831690776),(270,8560329707622524969126),(271,71335183677961896652873934),(272,562979092895604761),(274,328793011448389649),(275,314467601055266492132563820548),(278,548888),(286,116554742816852),(288,10773348927599370608644),(289,8892402627247341117606),(290,123709353345052),(292,92919806599220),(293,125905424130100),(296,125905692565556),(297,125905155432500),(299,436878302859436054),(301,972894630654926900),(302,139103255052384),(304,3837170492802037260324),(305,184664628830322705),(306,138554371768461),(312,10846928735012546469894),(314,10847144912193109417990),(318,106115288719412),(319,123709286228055),(322,80273342496893),(324,12013690932),(327,900812294652584073),(330,106115691372716),(337,72846488539945770031890625),(339,8892402629996791210129),(340,123709421158525),(344,138553566347476),(346,76171403532808471092543643),(355,106115288473652),(357,123709488275657),(358,46732801245209),(359,123709421158526),(361,9335065894784531603477),(362,74357830281905344559308966),(365,382838957366747165),(366,247720521171632135),(367,468430992672546863),(368,3911173669917072728105),(369,12483674284),(373,468430992672219143),(374,463926289976598566),(377,4132561611055247695909),(378,4888615369955333684302633004081177),(379,1098979476094877748),(380,391842306719981593),(381,623994323909329222978881552548),(383,131956026753228),(384,238706724847099912),(390,8892393607403165769904),(392,3837283095438648746009),(393,562979093835128857),(395,1098979476094746676),(396,1139516265283977244),(399,10470006812),(400,132504104656948),(404,1098976176620339252),(406,101166076821556),(409,16980549684),(411,8265109703064537825376),(413,1139543212245459137),(416,869284898304852020),(417,3800358072196287201305),(418,8892393620049025999012),(419,16443416628),(422,1085493418036633776),(423,16443547700),(424,134701248585780),(426,106115355779217),(428,360328107062009881),(431,33539064520726),(436,2576128488644199529215298466209821),(439,106115288604724),(441,12282388532),(442,12550823988),(443,101717107744820),(445,98417364869172),(448,132504104714426),(449,833265997897203765),(450,101164264759348),(455,968391031027605556),(456,1031422182813761588),(457,124806919127092),(458,1139516820946059316),(459,6788870249017403539508),(460,604164307417513765655942471701),(462,968380035038961716),(465,9002898418261856141364),(466,1139543212245418148),(473,16107618358),(474,968391031362986036),(476,7969961814927749570612),(477,959376132037197876),(479,76473561187226685007274180),(480,855785096552431766),(481,1085494519158989007),(483,135802035404852),(485,906210194052755325548975734854),(487,32039670517602760693850118),(492,71335072983979506003116084),(493,959367887646302260),(494,71334445677578613339562148),(496,328785314934104084),(498,9297843628468399939605),(501,262463237633904823839481896966),(502,1013428677844246687),(503,8301967182756440096913),(504,139102516789344),(505,1098981124422664244),(507,4516045199707470388600080980147937699560570884),(509,5756068767418362028085),(512,7932969247590541836447),(514,16912924726),(515,8523368657784918950023),(519,1103486374861070493),(525,6715317487940734992405),(528,54168150453879371543114424299645378566),(530,1013431976446304457),(531,1135030815719366780),(532,123709958062285),(533,8191322758108935544991),(543,1085491219684466847),(544,423386198426509337),(545,1139543212245393585),(550,76473450452709699157786676),(551,604184865318429938479321612437),(552,9297807599670575439881),(557,468429892288585764),(558,72846045331627765473542208),(561,12483657775),(563,8855139800492855173141),(569,1491011),(572,32039670540121858879045636),(573,32039670517601110553993236),(583,609134207144267341509550129302),(589,1139543212782207150),(593,3726571094802407170056),(596,950370032562618505),(598,9334921798841399500947),(602,1026937276964839556),(608,131957436039359),(609,9076883578784258318534),(621,454910296508121096),(623,131951194325124),(624,468430991934496847),(631,3800421132488487018521),(638,3800308532600386084889),(642,76473819441644814976229502),(654,9297861642865567080473),(655,70126110225840185393356998),(656,8892393620597171101872),(659,15053020595190753755202),(663,51682885427219),(666,972878685790216327),(675,262474421489161483201370275844),(676,15302656100),(677,2064576),(679,9003056068993060839629),(690,468396903785209861),(691,9297870651718048931895),(693,14905446626656480772125),(695,382851050786422789),(708,238715522013962260),(710,8412417914134711181333),(715,981897982156275784),(716,6107603012),(732,7181353014),(756,139104396026083),(769,999917878962077846),(784,106115691282591),(785,3837377671029682503685),(793,702630816807034901),(817,382835107062530056),(823,3837377657284981891077),(827,486445941273698372),(829,572013783632502857),(831,8191223658023794983062),(835,468430992873914404),(847,454917443333464069),(850,562979093835259945),(857,15436906723),(859,436871705521192977),(860,15033172033),(873,1062977070777794724),(875,15033958496),(880,4058752127208505663561),(881,999917878962077875),(887,495452590638030889),(893,8892393615649570152624),(901,1085494517682479270),(922,80273342496833),(924,18777556473199826381419965279472074758),(927,9076883578784056991945),(929,3726625148993857298457),(930,106115154444447),(931,5704417299),(937,72846340893922941464002696),(957,623995533130310267332200071364),(959,76171219038349435975893196),(960,132504104665247),(965,7121235893818751361049),(969,131407076245678),(971,106115355836581),(972,132504104665271),(1016,106115221414033),(1019,32989308690452),(1022,3726625148993387438100),(1032,328778717394550801),(1052,1751936540138848260),(1053,571987391796207641),(1054,1769950938648330244),(1055,1787965337157812228),(1057,809644825842789651313330585638),(1059,1823994134176776196),(1060,1842008532686258180),(1062,9335137995816192082120),(1073,8486069761547994308649),(1074,3726625148993387438105),(1076,15052921508301967499268),(1079,1026943871617933408),(1081,9335137996365948010660),(1082,463901001410486280),(1083,3800484189480675614761),(1086,7932969247040450379935),(1088,70126220933327874010955926),(1090,3186983),(1093,468430989786751023),(1094,463926290647785513),(1095,1013428126947205273),(1097,1783483730447679532),(1098,3210062261837581459476),(1099,1819512527466643500),(1100,311994743918519647700338982956),(1101,8892371099301170454694),(1102,8892375592454497632431),(1104,2029367050631890780169),(1108,16107962464),(1110,860244157368016937),(1112,869291496649506846),(1115,1130507972356915350),(1117,3800421132487614603289),(1118,16107372568),(1119,68312241655845058371174472),(1120,3252549),(1123,132504104657049),(1124,14942245541958624911366),(1125,1076416942568824873),(1126,819724404971044884),(1127,7379400274594278998037),(1129,17282032914407886015162881710728724484),(1130,224307217989731),(1131,14610298737421724516418),(1132,3136275284443231625238),(1134,8486204919017993052181),(1138,125357748715625),(1141,571987392802971689),(1145,132504104714385),(1161,864771401797632064),(1162,1134987379439861884),(1163,80273342496894),(1166,454896551404675113),(1182,55531444805705),(1206,711654505246302225),(1211,1966177),(1225,3209981195944173215769),(1237,2271892347914856037619194541916176),(1241,463901001746030614),(1242,1040449724912705683),(1245,819735405523927094),(1253,81915294171144),(1255,139104396026043),(1287,8191327264457945718919),(1288,1008886589873487968),(1295,9076798001593164415059),(1296,1085473625820086288),(1309,2150098843603716459575852614696964),(1315,51682885181459),(1317,391830211957825544),(1320,1126006022265561242),(1322,125357748199465),(1323,463926292258414633),(1326,7932928714643804070023),(1348,46733271146516),(1391,382838957366747161),(1393,463922444504735766),(1394,382835107532316694),(1398,34088551882774),(1399,391847256133115935),(1407,1040453574143418569),(1409,977365238222078024),(1421,8191327264457543114887),(1425,30240126828564),(1435,8560262140434176327816),(1453,900803498021822473),(1459,34088551882790),(1460,486445941139349572),(1463,3837377660034230853670),(1469,833265998501306502),(1470,55531042127945),(1473,46732801245204),(1483,382836208453320729),(1486,4058752127206357917734),(1491,3136194219649335025689),(1495,83015275585556),(1500,292764214899236889),(1501,30240126844950),(1506,7674638263315883761806),(1507,3726571094801937383449),(1509,75566940623001156706558099),(1512,9076897086833086128283),(1514,113260906021007),(1515,8523364151435908554902),(1520,1026918033095172228),(1527,3837377677628094578708),(1534,1085491220154351761),(1541,1013428677844271263),(1542,1085491219751690447),(1556,16912678936),(1557,126457259827241),(1558,139105000104165),(1561,138552693219412),(1571,8892371100950437871782),(1576,2064497),(1578,454893802491289620),(1582,16913006719),(1587,59380540940324),(1603,1966145),(1609,9298185943824139460677),(1611,1026930674659663941),(1613,125357748371561),(1619,1135032463845720169),(1620,98410451886102),(1624,454910296507785241),(1641,869292043318198288),(1643,3726625152843020312601),(1645,34088551653395),(1647,46731727372293),(1648,869299739899117598),(1652,247715573772001300),(1660,468429893160902701),(1663,119860593524862),(1667,247725469846462489),(1671,279253416822431769),(1673,311992928795602618697247981598),(1675,12953452607),(1682,307042983687519092713074475052),(1684,574473094970082798742581878982),(1687,277330607695589446404865884176),(1692,8523395679932774531204),(1693,8523395679932775022793),(1697,139102516133916),(1707,3837386676580274069545),(1711,130618134431408136),(1712,144296838723706290810476723457673614475268),(1713,563007134804648013),(1714,936845489248256133),(1715,55531041660933),(1717,1013428677307343007),(1726,32040260844939413081341956),(1733,609136020532996765652469596294),(1736,972878684850651271),(1743,9076770979996407218326),(1749,8892393620598513279152),(1751,55531042054164),(1759,238708374383042582),(1777,9076770979996205965462),(1778,279253417023758361),(1779,9002984002601856114836),(1780,106115221553215),(1781,571987392802840601),(1783,8191327264457945768071),(1785,9076770979996205637767),(1790,32989040254996),(1822,7121271931960679497736),(1837,981897982155882520),(1840,423386197889835030),(1841,423386197889835033),(1842,238707824627228694),(1848,252559716987521837668862312452),(1851,72846303896839356083912840),(1852,3837377684775725768740),(1854,12953567281),(1856,2064624),(1857,10846928735012546469897),(1879,74356870835014338048475289),(1882,2150190453584401461496005454520324),(1886,15033409632),(1888,131956428759136),(1890,981897982155816976),(1898,123160269275294),(1908,1008926177124515936),(1911,4058752127205888016406),(1912,4058752127205888040982),(1915,76473561164705937151852700),(1916,454892702778335252),(1921,7933050317332106633369),(1922,549710667369995835210221011076),(1933,124807321968794),(1935,391847256133115929),(1938,31435871762645741338026025),(1940,3837251556495415607321),(1945,463904850171043881),(1946,468400752277233669),(1949,1035941177416278183),(1955,454910297112125460),(1958,860235361274994713)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s1970206 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x79206dc82508cd 0x5472d820d0226 0x191401980cb0d1a 0x3c12077c6550cb2) (w 0x4400680130326 0xdbc124832c8243 0x3bc6068120825b 0x191401981c10742)) (q (w 0x44c6af40ef8caa 0x396c7628b5b0243 0x30342db81bf002a 0x740778c0b0122) (w 0x19140e080330196 0x260a077c6550cb2 0x44c1948cd704a6 0x5c60d28101119e))) (q (q (w 0x22f20bfc48b12bd 0x61c26f8b5b02e2 0x6fc3718603029a 0x37bc04885870ae2) (w 0x32c00e83331816 0x1a3432c81c10066 0x191407782ff015a 0x44c49041718caa)) (q (w 0x22f40d381a512da 0x2d6c2b88603029a 0xcc0e081bf0d52 0x2b434686590196) (w 0x195432280ef05fe 0x3be00e809102e2 0xb8a048c01d0121 0x9e29480270182)))) (q (q (q (w 0x9c12883dd01f5 0x203c3e7880106aa 0xa40e640c18666 0xa629980f1028a) (w 0xa3c02681cf03ed 0x2fc1aa80dd0136 0x1ce4692409b888e 0x13cc2a085c1008e)) (q (w 0x2df426d845b0b32 0x11ea06ec48b16d2 0x3744af89830226 0x25ea078c3a108e6) (w 0x3ee4ab88cf02f2 0x4bc0c8806912bd 0x188417280fb01e2 0x6fc403809b16b6))) (q (q (w 0x3bc35386a30c8a 0xcc06a86590aba 0x704065809111ca 0x16344af40698846) (w 0x3c65be85db0137 0x99c0b181f511b9 0xeb41d5814d04d2 0x157407887b90b76)) (q (w 0x2674069897a828b 0x1a40a28957119e 0x19640df83a10846 0xcc06a80ef0d46) (w 0x704065809111ca 0x359c16e8d7c80d3 0x5c65388957119e 0x5e62ef847b02fd))))) (q (q (q (q (w 0xe8423983f7112d 0x26c119845a82ff 0x3cd421c843502fe 0x5142e0817900f2) (w 0x11b4198817101e2 0xcc47280d500d2 0x32c04881bf0382 0x157407786a30cb2)) (q (w 0x1e422180da80d3 0xcc065865900d2 0x1ea419784548137 0x356233875d139e) (w 0x26c2368621104a 0x3bc35383a100f2 0xcc065865900d2 0x99c0ba409b85ca))) (q (q (w 0x157404d816301b7 0x26e04881bf0196 0x11ec0b182670111 0x2440df80cb0066) (w 0x108c31080d50113 0xe84198833d08da 0x3bc3538091037e 0x32c32c80690aba)) (q (w 0x251206ac2e50066 0x140b181070216 0x1dac1aa8026800b 0x2d6c51d80c107d2) (w 0xe84239829d052e 0x21e406d8838804f 0x11cc04d80270482 0x3bc35385d50742)))) (q (q (q (w 0x1c6c00280690d6a 0x19642ae8091037e 0xcc06581c1003a 0x17c06f8b5a804f) (w 0x8bc1298299015e 0xeac1b283290722 0x287c3dd409b8666 0x1fe426b87eb11aa)) (q (w 0x28ec05588dd1092 0x1e404d826904ce 0x1ad41d084730202 0x108c044812f029a) (w 0x9c19880d508da 0x3bc35386a30caa 0x6fc38d800500d2 0x7432c855d0122))) (q (q (w 0x1601980cb0382 0x58c08b811d1289 0x196401980050002 0x177a000c0cb0aba) (w 0x2b2c4c3811302ce 0x1964048800112c6 0x2f42000c0330196 0xd541ff8029012e)) (q (w 0xfbc23681fb0bfa 0x3ec0cb80bf0182 0x121402185bb133a 0x1a9c35185df0bb6) (w 0x196453e897b119e 0x1a400083330baa 0x32c019801d0382 0x177a000c09101de)))))) (q (q (q (q (q (w 0x8441068ec50362 0x1cc08981a901a6 0x396c2cb801505fe 0x196432a86450002) (w 0x704019801d0742 0x6f40658091037e 0x122c1cb40018196 0x5609c8742800b)) (q (w 0x7605f85a51ac9 0x2bba013c84910d1 0x56c41c40298866 0x104068404382a2) (w 0x22140218bbb0cc6 0x7e2021c1f110f2 0xd1c1d1406982fa 0x22609d82c7071e))) (q (q (w 0x184409d82c71b21 0x3a044c0650112 0x207c00740919d7a 0xccc6548316812f) (w 0x268c21d881f001e 0x60c50c814d0366 0x2ab409b82c7036a 0x2ae16281be8137)) (q (w 0x26e16383850135 0x94c550886f0009 0x4dc1638341025a 0x194540809b1606) (w 0x50c0bb409b8112 0x1c6c64b8ab90bb2 0xe140dc40af9596 0xb1c09b809b0c2a)))) (q (q (q (w 0xa14007409b80ca 0xb1c04c86150772 0x3061998316817f 0x284409382890122) (w 0x19404d80bf058e 0x26e3828d568123 0x2a8c0df81e31541 0x2fe382871b0e1e)) (q (w 0x1f0c3ec822f05ed 0x6ac0df8407053a 0x32e0c0805f0102 0x22a2068c2c708d5) (w 0x34e163847106ba 0x35618b810102c5 0x3541a78b7d1541 0xeac1b287b9154a))) (q (q (w 0x6fc134809b0976 0x1ec537803d01a6 0x38f201ec423058e 0x60416381af00be) (w 0x3562dd85da81a7 0x94417183fd0fb6 0xdec5f78aa10d62 0x8bc069810106a2)) (q (w 0xb1c03d8a6f0fd6 0x1bd402e84c081a7 0xeac303825f0356 0xbdc38f83650fb2) (w 0x108c0c0834f089e 0x1761c984dd0fd6 0xd0402e80051541 0x2fc01e8aa301a6))))) (q (q (q (q (w 0x344163807b14de 0x39dc454405d9502 0x1740df80810502 0xb1c068803d1546) (w 0x92c0df403d9502 0xf4191847080bb 0x51a01ec2c701a2 0x2f8423840bf81d2)) (q (w 0xdcc07a8a5d017e 0xb1c004803d1432 0x194044809101a2 0x21d40658ac08013) (w 0x2040df805f103e 0x29546238c2a807b 0x207c01e8a268113 0x14d423883310112))) (q (q (w 0x1f404081bf00a2 0x3c6c88181036e 0xb1c04c861500f6 0x24400480991d02) (w 0xf6416800980ca 0xb1c0e989770011 0x245a004c03d001e 0x28c004403d904e)) (q (w 0x201c0a3407b801e 0x9fc004407b80f6 0xb1c1ca800f07b6 0xd0403d879706ea) (w 0xc84740400f858e 0xcc04b407b80ce 0x2401b807b142a 0x17b4167800f0276)))) (q (q (q (w 0xce004800f0276 0x4ec004823d1501 0x51a007c00f0066 0x3c00480370162) (w 0x3e20c82da8013 0x1eb440788010171 0x1cfc59b8ee88067 0x1c943ea863d0952)) (q (w 0x1ab452b842080f7 0x1a543498ee880fb 0x2266f28a268103 0xefa048c7351225) (w 0x44dd40978fba 0x6fa048c09100ce 0x82c67440b18e62 0xf40488a10817f))) (q (q (w 0xdf4256403d922a 0x2a61a380a88123 0x13a040c68f0101 0x11dc0ef404f8b6e) (w 0x34637c83ca8197 0x572069c70f0285 0x8b400340db846a 0x37e1a981be800f)) (q (w 0x6fa074c35d037d 0x1cbc0df40ef8e5a 0x3d639381be81e3 0x6fa07dc3d3037d) (w 0xd240df410786de 0x24e04981be8217 0x6fa04ac095037d 0x9e40df4085810a))))))) (q (q (q (q (q (q (w 0x47613d81be822f 0x6fa093c247037d 0xaec0df408f811e 0x4de15f81be825b) (w 0xe0a09cc28d0515 0xa1401e413b851a 0x4d61178134807b 0x2ee4683836d1a5d)) (q (w 0x2542874143844a 0x24c0f640958c2e 0x1ed435f40938162 0x54621d8aec828b) (w 0x56e19884a301d1 0x33414d8267079d 0x24f466b80d31356 0x1cc34d848b1ac6))) (q (q (w 0x59e13287a882bb 0x20443d583611281 0x38c4c685a10f0e 0x28fc32786430ca6) (w 0x2920b8c6530a3a 0x25043c3836102ce 0x5c440880e30e3e 0x194c4c6864f0c86)) (q (w 0x2044325898c814b 0x16ac2db80e31282 0x28fc55580a50b42 0x2966198abf135e) (w 0x38a0b3c1070041 0x193c0ca86a90b02 0x17c0368941009e 0x38a027c5b10c32)))) (q (q (q (w 0x35ac321806d8c9e 0x26340278a4b135e 0x17b407386190ca6 0x8044d7404f9556) (w 0x194c348898d034e 0x57c07385a10d52 0x13c53d80731556 0x2a74010827d144a)) (q (w 0x2aaa010c05902ce 0x8432180e700da 0x292010caab01ce 0x2a740af810f0d06) (w 0x2a7408780a4809f 0x398c21d842d104e 0x2a7445d8825159e 0x2b8c0f3822680b3))) (q (q (w 0x2a7402c8c5d02ce 0x12f40f38e7080b3 0x6c1c540498092 0x225a00dc115034a) (w 0x6c4238ac700ee 0x3c417d406d94c6 0x29ec015853d094a 0x39c40248ab70a8e)) (q (w 0x298c17282310476 0x8bc0738a9d158e 0x1240368e608093 0x17cc2e180d90036) (w 0x1b654e85f7148e 0xac03bc65302d9 0x8dc25e8ab714f6 0x39c036827104ea))))) (q (q (q (q (w 0x298c41e88870bee 0x2a7406c801b148e 0x1afa036c111131a 0xac55b86870a8a) (w 0x12f42a38a7b00ee 0x1de0738a9d158e 0xac252865d0ef5 0x1ac43f18a7b0e42)) (q (w 0x33e41748ab71e52 0x39c413a835f1126 0x4444c68077157e 0x39c563838b070e) (w 0x17cc2e187b50bee 0x298c41e8887107e 0x2a7406c801b148e 0xd7c1488e8280ef))) (q (q (w 0x1b444b81a50712 0x17dc56380770092 0x221c42385f30b86 0x6c5238a63107a) (w 0x2ada00dca9d01b2 0x2f543fe81390986 0x46407d832b00a6 0xe74200887d03fa)) (q (w 0x1fbc2a58e810896 0x5ec0c7888f12d2 0x1a3c3ec869b0bda 0x7e2024c9af144a) (w 0xd1c19440538d16 0x182c27b860480db 0x296083846880ef 0xb8a06cc1450bb5)))) (q (q (q (w 0x1b4a071c0df0216 0x1eb2073c75f0956 0x16ac3af80e901de 0x2de05b813881e3) (w 0x19fa085c13f0659 0x37cc6c5410f8d1e 0x60c3f783c11e06 0x60c0a88a18822b)) (q (w 0x167c2478139829a 0x1fac30b81e1005a 0x34e2016cec109a2 0xb419b8bd700f6) (w 0x1fac26889b51d82 0x114469402d8c2e 0x188c0d2836b1d6a 0x2f1c03982371df2))) (q (q (w 0x1fc3378026808b 0x3ec50c40278e22 0x10401f80ab1776 0x96c508403f80be) (w 0x167c774407b876a 0x1ea446580b0828b 0x61c50841518f5a 0x66a0b6cb1b0c06)) (q (w 0xeec14480ff0c76 0x5b4508807b0996 0x268a03dc3b51636 0x29c3a940ff8272) (w 0x1446cf40a79dd2 0x8c591404d809a 0x102c3fb4023804a 0x1460518146804b)))))) (q (q (q (q (q (w 0x1dc09cc14d1775 0x4dc083825f0c6a 0x173469485030156 0x20476a40779432) (w 0xc03b8aff0157 0x134407081471dd2 0x19406b818b0fd6 0x139c3ca8a3300a2)) (q (w 0x1de37b87ad0aa6 0x62c57f80e10155 0xe43668065096a 0x1eb42a9807700a2) (w 0x28cc07486b90dee 0x40c0a340398d72 0x1c1c3888aa31542 0x74a028c6b91466))) (q (q (w 0x81c5728077820e 0xf404889a302ae 0x183c04780851502 0x1424286895d126e) (w 0x134417180950126 0x1d9450c818b0f12 0x51c12e80030eba 0x1eac01c84e70f2a)) (q (w 0x28cc02880e90f5a 0x62a01cc6f70d72 0x1ac404b40518676 0x23e3cd880e810b) (w 0x2843108ce91345 0xfc431d8a811e36 0x52c3b2811d05c6 0x2604108808f0f4a)))) (q (q (q (w 0x1ffc07487c10c9a 0x4e4305409192ba 0x97c04783330c6a 0x25404886f10342) (w 0x286402887eb09a2 0x97400187ff0b9a 0x1ae451986f7028e 0x16a477484e70f2a)) (q (w 0xe42da89370b3e 0x2a8404281468123 0x24438387111546 0x173431a8d3a810b) (w 0x167c2d48ee904ba 0x14040a38051028e 0x1ae45198039010a 0x3ba43ff808e8073))) (q (q (w 0x1f741e1854f0f4a 0x51c12e81030eba 0x3a45518aa10d62 0x29bc38d87050e1e) (w 0x1ae451986f70072 0x13f403b40399152 0xf0c324821e80a3 0x1ac419d884d0e3e)) (q (w 0x1d5401340858eba 0x4bc14986c10d7e 0x3041948107045e 0x640d381010082) (w 0x197c4c0820119d2 0xccc5528a4d0baa 0xeb43db836519b6 0x4d473c401982ae))))) (q (q (q (q (w 0x193477440279e8e 0x203c2ed87630142 0x29bc385889b0f9e 0x2a8400c8a81004e) (w 0xd943db87b9010a 0x2a8c41d83ad04be 0x97421d815700a2 0x2a8a00cc3330332)) (q (w 0x200439280b902a2 0x1174199880f0066 0x9e403845709ce 0x2a8c35587eb0e7d) (w 0x9c3a48c670d7e 0x19341178ee90b3e 0x40405083290cc2 0x139c22e833304ba))) (q (q (w 0x692020c80708ae 0xbdc0a681071142 0x364040822f0c16 0x1ee419987490ec6) (w 0x512042c5db0b76 0xcc047c7ff0b52 0x13443928085101e 0x139c22e83330fd6)) (q (w 0x9a019c80708ae 0x9e199880f011e 0x1f423c877d1085 0x8cc1348a570dde) (w 0x125c17b810705ba 0x319c33b822f0922 0x1040198aa30d5a 0x66412e80a3154a)))) (q (q (q (w 0x115c273845d0666 0x268c0138749100e 0xdd41c040338032 0x9c3b286210066) (w 0x1ea019c0191346 0x2040198a810c1e 0x268c12e80270ec6 0x3140ff40278032)) (q (w 0x39432483f1039e 0x197c3e983750512 0x20343f587da8067 0xd0c35f8aa30d56) (w 0x3041948107045e 0x6a40a681010066 0x24dc03788110422 0x1d94550862111e6))) (q (q (w 0x171c19987490eba 0xce32f898104ba 0xccc40788010701 0x1ee2b8830c8083) (w 0x61c2f1802f1421 0x1ec3058601031a 0xfc405c80410c42 0x203c3e387d31002)) (q (w 0x9742e383330066 0x9c53780191346 0xbc32d8080805f 0xbe00c89a304ba) (w 0x32c455081970701 0x154440789811002 0xce19987630cc2 0x180477480b900f5)))))))) (q (q (q (q (q (q (q (w 0x1f1c3e887ff1002 0x122c5b44041901e 0x1043a4875d1542 0x2a0431480330102) (w 0x268c0138a6f005e 0x66412e83330032 0x9e074846c8033 0x1d9455086211df2)) (q (w 0x37ac4d183670eba 0x2d9a017c0190232 0x211c12f856b0076 0x48402f803f026e) (w 0x167c774864d1302 0x33c3d689370b52 0x122c0748a6f0162 0x8c1d28aa11df2))) (q (q (w 0xbc2ef8747090a 0x46456f8b97045e 0xd9c4038aa5149a 0x8e00c8deb1346) (w 0x61c49b801d1421 0x29bc305816f031a 0x10405c860f00f6 0xfc43e388010102)) (q (w 0x1f7c2e3880f0cb6 0x29a00ec65f1302 0x17c058860f0c92 0x24dc0b7830114de) (w 0x2a843108ef911e6 0x743ae87650ec6 0x2a0432f89810222 0xd9c6f589a30046)))) (q (q (q (w 0x22a401c8aad0032 0xbd4001401984ba 0x763ca844b0cbe 0x1694011c6fb0c15) (w 0xa543b283f100f6 0x53407480fb08d2 0x5bc73283e1126e 0x171c3f782010222)) (q (w 0x7600e89a304ba 0x286400e865f1301 0x7650c87950006 0x121424583a51541) (w 0x46416685df045e 0x2a0450c87950006 0xc844548019003a 0x6645480191432))) (q (q (w 0x1046f1808101fd 0x974308865b07e2 0x1f1c3ee875d0012 0x72200ecc2d0fa2) (w 0x2a8c2388381115a 0xcec221801d109a 0x231c50c8009139e 0x3a40e48470803b)) (q (w 0x5ac01689a2805f 0x116c26b8a6f1606 0x2a04051864d1dd2 0x8dc551825d0cbe) (w 0x2a84330802f111a 0xe44638a19003a 0x22a400c895d0012 0xa640308d2e805b))))) (q (q (q (q (w 0xfac0848a3b16de 0x3be413084150812 0xd9c08d891d046e 0xb44c0802f0067) (w 0x231c50c801d1542 0x1e5401c8aa5149a 0x257400484571152 0x2c8a00ccaad0032)) (q (w 0x1a9400382350aca 0x5941b382691e66 0x640a3400782c2 0x47c5c140198dae) (w 0x44c045401d846e 0xe619d884c805b 0xe9201dc0e908e1 0x36bc2ef8ab9090a))) (q (q (w 0xfe53e8b23045e 0x2d9a019c7110065 0x10656082691a2e 0xcc55c844301d6) (w 0xc4547865f131e 0x245138acb14ce 0xe402040619482 0x10600485d50886)) (q (w 0x2f5a03ec23708b5 0x97c0a688bf0faa 0x29f45608b6715da 0x2dec3cf82428103) (w 0x34a4211813108da 0x13440958081007a 0x29f430b89b50e4a 0x2b04080866100fa)))) (q (q (q (w 0x741708ef9131e 0xd9c56580410a92 0x1842ea8009144e 0x51c52081d9005e) (w 0x6441388351062 0x2b0401c8ab88083 0x175402087070e22 0x29040a3802f00c2)) (q (w 0x644138831106a 0x3bdc2a883a48083 0x1d743ee8b83045e 0x175400e811f1572) (w 0x29044638040803b 0x10600c8827106a 0x350a030c1111a85 0x197c0a3407d842a))) (q (q (w 0x289c01985488103 0xf8453e80030056 0x20c4040898f0222 0x2a3c03e8acb14ce) (w 0x29040a3804112d6 0x20600c8827106a 0x1d743e787d307b1 0x28c040801f185a)) (q (w 0xc4020896b028e 0x20600c8827151e 0x45c2f1804d0259 0x1f4c1ba803d01ca) (w 0xf1c19682f70282 0x3a43ef81070152 0x224c5288462809b 0x33a40a781cd144e)))))) (q (q (q (q (q (w 0x102420a88b103c2 0x2c00b82570712 0x4440748acb14ce 0x2f2c01e400b931e) (w 0x169467480bb144e 0x17c03789431162 0x3a43078a7d0352 0x5e67f898f0222)) (q (w 0x70c5138ce91361 0x2c00b8de30266 0x171c3e683650fae 0x33fc4b5898f0222) (w 0x289c67488b08017 0x182a00bc1110fde 0x77426b87ab0ae6 0x5c3ed86b301ea))) (q (q (w 0x33fc0058dbf029a 0x203c3b287630c92 0x1f42e387df185a 0x25ac32f898f01d2) (w 0x2a3c040804d0082 0x29040a381d90062 0x2e00c8827106a 0x326c0c2865b0a09)) (q (w 0x5e3e786f710e6 0x33fc0ee84d70dd5 0x169406140858cb6 0x1bc09b894304be) (w 0x29f403081a900be 0x126c3d6408b81d2 0x33fc045859f113a 0x15240428ac10cb6)))) (q (q (q (w 0x134074807d10e6 0x1f1c020896b0102 0x5c40087ff0f9e 0x7640188a8f0016) (w 0x209c0a388351482 0x1ec01140858032 0x53c48580d08047 0x1d9433b88b109d6)) (q (w 0x15742d280230e92 0x53403587c714ce 0x68c102806f1286 0x2b0453e80610352) (w 0x3bc07a80b10a92 0x2c3ff8017010a 0x1f404080e9009a 0x20c40188a8f0b8e))) (q (q (w 0x51c41a8a4103b2 0x64413804112d6 0x3cec45b8a268017 0x47416a4017807e) (w 0x5c052402381ea 0x181430386970c42 0x14b429485d50c52 0x1f44074866100f2)) (q (w 0x1f3c40082e30046 0x2c429040178f8e 0x1e45d780168047 0x25ac330898f042a) (w 0x5e3b180e90046 0x5c6168daf0a91 0x1984020807903b2 0x1d8c074802314fa))))) (q (q (q (q (w 0x20d452081470016 0x1e4a00bc019104e 0x15343d687a901ea 0x2904074801705ae) (w 0x14a400c8827106a 0x29f200bc1470ec6 0x7c221834d005a 0x19844c78017003a)) (q (w 0x51c05188351482 0x64413804112d6 0x7a451340178016 0x8bc12882e30686) (w 0xcec22689cf14fa 0x7656085d5003e 0x82c479803f19c1 0x20d45208a7d07c2))) (q (q (w 0x209c08c86b71286 0x55c3f889b08047 0xc513813b1366 0x1adc4a1802309ce) (w 0x20c4560801d0232 0x25ac05188351482 0xc466401d904e 0x7c43282370232)) (q (w 0x20d452088310a92 0x1044b581470146 0x7e0058019104e 0x7c22180390039) (w 0x6441388351482 0x2c2ea8041028e 0x33fc3ff8c2c803b 0x3bc3d287ad0aea)))) (q (q (q (w 0x344a00fc0e90eba 0x4dc12f8b6705be 0x250c10d81a900be 0x3a456589b1019e) (w 0x8bc6fe80b11482 0x2c8c11d80bf1646 0x290453e8003144e 0x4646d781190d5a)) (q (w 0x1443c089b08047 0x108c0028003144e 0x6140118107014a 0x20c4560801f0a92) (w 0x2c020896b028e 0x290400e80e9002e 0x1600c8827106a 0x36ba00fc0fb0f31))) (q (q (w 0x48c30540238232 0xb62e6814d02ae 0x2b9410a864d131d 0x13445138cff005a) (w 0x8c53e800301c2 0x1fac01c854900ee 0x5c00e80e9000a 0x1044b5800b0baa)) (q (w 0x209c520814703b2 0x2b4400c8831106a 0xe00c88271062 0xf2002c2691739) (w 0x2e00680110026 0x38a006c6550c8a 0x342d087ad139e 0x321c077875d0006))))))) (q (q (q (q (q (q (w 0x1c419f88748023 0xdcc1bb8eae8027 0xa6c513825f0fde 0x250c038833f0026) (w 0xc414861517fa 0x84c1f040138e36 0x414009896b05a6 0x1964006898f0d1a)) (q (w 0xc05180651582 0x2a3c426882914fa 0x6b40088c871052 0x20a405180650006) (w 0x3430a8c0c8023 0xc009c0a300ca 0x5c658896a802f 0x20a40018659131e))) (q (q (w 0x5e4148a7d1572 0x223c0a4832b018d 0x54c30a8bfd141e 0x5a00cc68d09ae) (w 0x321c5478011035a 0x28c03280031052 0x5e3da82ea8023 0x4a42ed816311b2)) (q (w 0x40338a14803b 0x19c1d94023945e 0xb600181eb0002 0x10ec6ab80870009) (w 0xc009802c8073 0x1054658801c8027 0x7608987051512 0x3bc02e85e910e5)))) (q (q (q (w 0x176c00b8162807b 0x5e3828073034a 0x5c01e8cb11469 0x4c4a88113003a) (w 0x28e45168a370632 0x44011869b1452 0xc016800d0aba 0x32c420a81288027)) (q (w 0x41c238401d9512 0x106c00b80e9003a 0x253c5098a1d12ea 0x26403385b908e6) (w 0x342ae80130002 0x8c05180650cb2 0x4e01680030022 0xc6451a8cb112a1))) (q (q (w 0x286a00bc69b145a 0x253c50989751962 0x6400b800100ce 0x1964006884d0f0e) (w 0x8c05180650026 0x601680030022 0xc00080ed0019 0xc32880a300ca)) (q (w 0x1d8406f87ac8003 0x1144278400d81de 0x2502008c5870b6e 0x42a540138b6e) (w 0x2ada00cc46d002f 0x565468969002a 0x25a451284fd135d 0x16c4b4401d957e))))) (q (q (q (q (w 0x37944d74023951a 0x25a2016c969144a 0x289201eca8d11b2 0x6a01fcabf1176) (w 0x2eec78f831501ee 0x4740401b82be 0x1360e4846e8083 0x3f2028c61b0d51)) (q (w 0xaa4213405b8002 0x17600080030c2a 0x2afc5128039135d 0x3c4c7403995a6) (w 0xe440f8a27151e 0x1a402d800f8002 0xac4001403980ba 0x30cc54740618002))) (q (q (w 0x402540678002 0x191c31d80388097 0x17460684290016 0x6407480610006) (w 0x11aa01cc0170082 0x6407480390276 0x5a01cc041002e 0x3cca013c041004e)) (q (w 0x2afc51289af0876 0x341c003406995a6 0x26c41b382691366 0x207c5658a271582) (w 0xe4347802700d2 0x17b402d80010006 0xbc020400780c2 0x7cc3c04039802e)))) (q (q (q (w 0x5600a802d01de 0x9420b8cdf1ac1 0x4645cb8adf04da 0x25ac1b38b6719b6) (w 0x207c5658a271582 0xe400a802588e6 0x16c02080170002 0x1c211804b00ce)) (q (w 0x5f402a81f6802b 0x191c31d800f111e 0x17460684290016 0x54030805b0082) (w 0x6744b4400f8006 0x2b4c5638abf144a 0x400a800f004a 0x108c033847300b6))) (q (q (w 0x218c513400f800e 0x1a3c00a8069103e 0x1840038423001e 0x2502003c0010006) (w 0x26340b7800f91e6 0x10400b800112d2 0xfec51340158096 0xc3298015103e)) (q (w 0x46144015800e 0x1ae327800a804b 0x52037c68d0d12 0x5c02080e9009a) (w 0x1de321800a809b 0x146028864f0b42 0xfb43218c0d0015 0x2244d8407b8c1a)))))) (q (q (q (q (q (w 0x94000802d103e 0x289440f8ce0805b 0x78403d80651e3e 0x40018025005a) (w 0x108c0038041002e 0x1f60008404805b 0xc028802d0029 0x1b8200ac0070082)) (q (w 0x2b4c55f8f331026 0x207c7928ac08103 0x16c02580010102 0x20403780648103) (w 0x1c03e8003009a 0xba026c0150cd6 0xb403780650102 0x1c00a866b009a))) (q (q (w 0x1f402080170006 0x26bc1128940800f 0x10407480a4802b 0x39f443a402d802e) (w 0x1cc0008abf009b 0x94025807d005a 0x1be00b80070012 0x1bc40f804d1581)) (q (w 0x94025802d00e6 0x1f400b80070012 0x41c01d8040809b 0x1be00380170077) (w 0x225c42388c90add 0x1df417387b906da 0x21d41d583b1008e 0x9a41a1809b000a)))) (q (q (q (w 0x336c5698ac7157e 0xdb444c404780e6 0x12ec44582e70103 0x26c00288750756) (w 0x2b2c56082690686 0x1bc0398047103e 0x1043ca804d0846 0x12c000806708e6)) (q (w 0x1c004802500b6 0x72002c07d002e 0x26ba00ecad30ace 0x194c03d898d013e) (w 0x4001803f00ca 0x1cc002807d0082 0x1c00480250096 0x50c4d8403f802e))) (q (q (w 0xd0c03d888b05ce 0x22ec13480650536 0xfc40f8acb1582 0x1043ca800300e6) (w 0x24012804b00b6 0x1403e8017000e 0x379c0568076807f 0x68c40881011282)) (q (w 0x26bc4c681570402 0x1e042e3860d0ca6 0x104000800302ce 0xd1c00480250096) (w 0x68a023c017020e 0x55c1008365016a 0x42c4d8898f1a1e 0x11c40f80310f02))))) (q (q (q (q (w 0xfc083802d0846 0x9400285d5068e 0x5c03e80070012 0x1e6402040058082) (w 0x3ec003c005002e 0x452016c005002e 0x1400b83d500ba 0x81c007403f80c2)) (q (w 0x21f405e80b6801f 0x15421587d90092 0x3c4d7868f03fa 0xf9401e83e1029a) (w 0x18402080170002 0x19c00180050742 0xb4025803f004a 0x11e1038a20807b))) (q (q (w 0x7f402a80d50855 0x53402389b10d1e 0x46446c81a9103e 0xfc0128073007a) (w 0x140308041002e 0x12c033802d0006 0x5c1ea8006807b 0x160c3c94007800a)) (q (w 0xfe2db82a7178a 0x81c1008941131a 0x2adc3b083e507c2 0xc55f89af10ee) (w 0x12c033802d0002 0x2e422582950892 0x5c002803d088a 0x11e00380250082)))) (q (q (q (w 0x8044a1803f131d 0x2ae46708761040e 0x46443281a9103e 0x1c0128073008e) (w 0x112422282950172 0xc033802d007a 0xe840258041002e 0x231c4b44007800a)) (q (w 0x40028041002e 0x3034321806a807b 0x8d4079403f8c1a 0x2304066807f0946) (w 0x149c46b89ab00c6 0x13bc1ac853f09c2 0xfc03284bd0cf6 0x2afc01e801f00e6))) (q (q (w 0x1a6c5698a63158e 0x1e5400b80010006 0x1402d804b0082 0x5a01ec0070baa) (w 0xe840208795041e 0x11e01e881f000a 0x8843d982f31015 0x194c4c784190626)) (q (w 0x19425e84ef06b2 0x1043ca8003007e 0x207c56080070baa 0xb40258047007a) (w 0x141908040800f 0x1d1a002c017000e 0x99c4498a3b021a 0xa7414d8231046a))))))))) (q (q (q (q (q (q (q (w 0x2e44a083e900e2 0x8b400c833106c2 0x1f4475871b158e 0xe4569804b00ce) (w 0x9400b80410002 0x195c1b4898c800f 0x15c00583ed135e 0x1c2118aed029a)) (q (w 0x1fac563822d00fa 0x1846068039000a 0x940018041084e 0x231c0008ad300ce) (w 0x1e01280170082 0xb632186910015 0x26bc0b488c71449 0xfc3278065005a))) (q (q (w 0x4569800700a2 0xc00b80250082 0xe632b800a800f 0x2a2201ecc0d0c8e) (w 0xf44c786330832 0x104030806700ba 0x1c40f8003004a 0x36c1f58244807b)) (q (w 0xa407b852f086e 0xbc1078acb15de 0x19ac032802d1362 0xf4028803f0c9e) (w 0x8b40128007103e 0x1043ca80170006 0x3455b40078096 0x17c25b801109b6)))) (q (q (q (w 0x97c0a681371102 0x2d9c576868f0c42 0x11b46f58423135e 0x12c0018b23045e) (w 0x19c1f2806115a6 0x3d400381990002 0x5c02080e9000a 0x804323898c801b)) (q (w 0xf743694011974e 0x26bc31081270ec2 0xf0c00580190022 0xc0068ca701e2) (w 0x1840338001000e 0x104074800501ea 0x7c512400d802e 0x5c0208001001a))) (q (q (w 0x37ac3c089ae801b 0x10400b807d0276 0x2b4c003800d0332 0x23cc06440118002) (w 0x3c4d7868f03fa 0x4c3d6400f829a 0x26bc05c8761040e 0x3c2258445052a)) (q (w 0x2364008819f02aa 0xf8438f86b10786 0x19c1f2800d0046 0x10400b800300c2) (w 0x1c0258199000a 0x264c092400d8002 0x1a6c00d8815009e 0x10400b84570006))))) (q (q (q (q (w 0x2b4c02580050db6 0x19400685d50002 0x3d34013400f800e 0x1c001803f00ca) (w 0x11c2008c041001a 0x44512801381f6 0x4020801701d2 0x8741db846c8023)) (q (w 0x234c11b8ab70e3e 0x12dc25f879906c2 0x11040f38a471282 0x5c0ac868304c6) (w 0x1cc53180050db6 0xfc0078a2500ca 0x1040068ad3000e 0x12c008871b0006))) (q (q (w 0x1d1451240198002 0xd143ce86ec8037 0x8bc12f871f0d62 0x56c03f829b156e) (w 0x644d7801b0662 0xfc0078a250fda 0x34008871b00e6 0x10400b80010006)) (q (w 0x36003804b000a 0x177c245848d0085 0x299c02580050db6 0x1f41b3800d103e) (w 0x3e03380070232 0xfc03280e90f15 0x1040038003001e 0x3a4009807d002e)))) (q (q (q (w 0x37a2007c041002e 0x26c4112808919a6 0x5c03e813b0f02 0x1c0cc80410f2a) (w 0x12c007800d103e 0x12dc2c383108023 0xedc3b08c470f5a 0x1c7c3cc846d052a)) (q (w 0x18403388651572 0x1c0028041002e 0x3c38d800d103e 0x194c009c0110096) (w 0xad402940198006 0x1ac407380830016 0x5341f787e30e3e 0x26c44a183651572))) (q (q (w 0x162402281a519c2 0x44417c816f0626 0xc40328019131e 0xc00985d5007e) (w 0x299c02080170002 0x1c6c006881f1596 0x1c025800f00e6 0x1400887ed0742)) (q (w 0x660e380388027 0xf0c00c8121131d 0x18403388651572 0x3c03980050006) (w 0x334c05c80070096 0x4c3ca800d103e 0x3e00b80110082 0x334c007816f0489)))))) (q (q (q (q (q (w 0x1e5400b80030026 0x12c006881f0082 0x5c01d8007800e 0x1a7c119812e801b) (w 0xfc3db80671cf2 0x55c21d80651a1e 0xc8403e8ac702d2 0x45698ab70082)) (q (w 0x94001800d0e36 0x12c00b80070012 0x3746b3812e801f 0x1ec0338c9301a6) (w 0x2b1c53180730082 0xc006871b156e 0x12c0038009004a 0x26bc31082e50846))) (q (q (w 0x398a008c0170002 0x440328075009e 0x10422b869b0846 0x2b4c03980050db6) (w 0x94001800d0002 0x12c00b80070012 0x1d402780588023 0x115c34d806502be)) (q (w 0xc00286db0082 0x94025800d00e6 0x2b4c00b80070012 0x4423640138002) (w 0x104190807d001e 0x232007c017000e 0x97c008cc4709ba 0x11b431089af1076)))) (q (q (q (w 0xf0c0598ad3131a 0x1d7c31d86688033 0x16dc4d7810f0f5a 0x6944a08201029a) (w 0x74408981210352 0x3c38f80b30032 0xfc0338073000a 0x104190807d0026)) (q (w 0x94001800d0002 0x12c00b80070012 0x272c0a6810e801f 0x26340eb83f3038a) (w 0x54223822f0242 0xd5c05c807f1282 0x19c007833106c2 0xc8403e8013007e))) (q (q (w 0x3403980030082 0x1c00480250096 0x42007c001002e 0x97c5be8ab90786) (w 0x55c68783b10f72 0x27406540118846 0x136c0ae80d307c2 0x18840598ab9192e)) (q (w 0xfc03380111362 0x1436d87950bda 0x1f45658a6700e6 0x3c020881f0642) (w 0x94001800d0e36 0x12c00b80070012 0xc41cc81248023 0xb3c01b8895068e))))) (q (q (q (q (w 0x11b4211801100ca 0x207c190807d131e 0xc006800f0082 0x5c0038009004a) (w 0x2cc45840118096 0x6a416e80af0402 0x1cc002804100f2 0x34007807d103e)) (q (w 0x5c0038009004a 0xe62002c1d10096 0x22540d3846d0846 0xd1c01f806502be) (w 0x440028a8f0062 0x207c190807d00e6 0xc006800f0082 0x5c0038009004a))) (q (q (w 0x70c08740058096 0xfcc09f813d00c2 0x8bc05c81c5081e 0x26c4310833100fe) (w 0x943ca8cd3044a 0x12c001800d0012 0xd5c003832100fa 0x207c00b8041000a)) (q (w 0x4040364011801e 0x4841088a8f07c2 0xdd41178011131e 0xcc405c8cd300fe) (w 0x1cc0208795000a 0x24012804b001a 0x3c40f8017000e 0x1e30c8424800b)))) (q (q (q (w 0x3b40ca85570015 0x15fc005400d8c26 0x18643278007032a 0x1eac6d5800d00c2) (w 0x16c400b80b101d2 0x1400180011d02 0x18cc62a8ab8801f 0xa8c3958069103e)) (q (w 0x2c32b855101f2 0x10fc076800d032a 0x16c403080670c26 0x314401a807d1d02) (w 0x1427380030002 0x2ae2008c00f002e 0x207c18f8acb0066 0x15fc3bf872500d2))) (q (q (w 0xac0ca802d0016 0x186432780070ca6 0x11cc03e800f0022 0x3a0462885b1006a) (w 0x5c22b80010006 0x250a003c00509ce 0x1dd400682a704c6 0x55c13487071dde)) (q (w 0x7440f89b11582 0x3a04030843f0b62 0x4628803500fa 0x9400284e70006) (w 0x3c00b80070012 0x5cc268851e8017 0x16c4309800b0e4a 0x40018e8100c2))))))) (q (q (w 0xc74040400b800a 0x295c17683b1075e 0x57c56582691de2 0x8440f8ab90e22) (w 0x3a04015869b0c32 0x4628803500fa 0x1c004802509ce 0x2c1658065002e)) (q (w 0x260078003000a 0x1dfc016857f0d31 0x1c9432786a9032a 0x8440f80091582) (w 0x186474085b10056 0x14003800b0596 0xc34d8001002e 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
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
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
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
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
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
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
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
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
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
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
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
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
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
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h44 h58 h59 h60 h64 h80 h81 h94 h110 h127 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u128 := (R u64 Z3264 64)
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
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s1970206 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u121 Z3138 121),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z778,Z4043,Z778,Z778⟩,(R u85 Z1493 85),Z2217⟩,⟨⟨Z175,Z3495,Z175,Z175⟩,⟨Z972,Z4115,Z972,Z972⟩,(R u101 (R u65 Z1703 65) 101),Z2400⟩,⟨⟨Z459,Z3813,Z459,Z459⟩,(R u85 Z1106 85),Z1855,Z2653⟩,⟨⟨Z547,Z3952,Z547,Z547⟩,Z1294,(R u101 Z1999 101),Z2829⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u64 Z3266 64),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z800,Z4060,Z800,Z800⟩,Z1524,(R Z2270 u124 124)⟩,⟨⟨(R Z270 u5 5),Z3548,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨Z1017,Z4133,Z1017,Z1017⟩,Z1750,(R (R (R Z2457 u44 44) u46 46) u176 176)⟩,⟨⟨Z479,Z3896,Z479,Z479⟩,(R u85 Z1156 85),(R u37 Z1880 37),Z2676⟩,⟨⟨Z576,Z3971,Z576,Z576⟩,Z1341,Z2045,Z2901⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3322,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z908,(R Z4078 u127 127),Z908,Z908⟩,Z1577,(R u101 Z2322 101)⟩,⟨⟨Z336,Z3635,Z336,Z336⟩,⟨Z1039,(R Z4153 u127 127),Z1039,Z1039⟩,Z1782,(R (R Z2565 u58 58) u178 178)⟩,⟨⟨Z505,Z3916,Z505,Z505⟩,Z1200,(R u37 Z1908 37),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R Z644 u5 5),Z3997,(R Z644 u5 5),(R Z644 u5 5)⟩,Z1388,(R u57 Z2074 57),(R u121 Z2932 121)⟩⟩,⟨⟨⟨Z147,Z3415,Z147,Z147⟩,⟨Z941,Z4096,Z941,Z941⟩,(R u64 Z1626 64),(R u110 Z2375 110)⟩,⟨⟨Z406,Z3691,Z406,Z406⟩,(R u85 Z1073 85),Z1814,(R (R Z2615 u59 59) u179 179)⟩,⟨⟨Z524,Z3933,Z524,Z524⟩,Z1228,(R u37 Z1960 37),Z2792⟩,⟨⟨Z724,Z4025,Z724,Z724⟩,(R Z1442 u124 124),(R u110 Z2154 110),(R u121 Z2979 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u64 Z3162 64),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z783,Z4048,Z783,Z783⟩,Z1506,Z2221⟩,⟨⟨Z180,Z3501,Z180,Z180⟩,⟨(R Z983 u81 81),Z4119,(R Z983 u81 81),(R Z983 u81 81)⟩,Z1724,Z2409⟩,⟨⟨Z465,Z3820,Z465,Z465⟩,(R Z1128 u94 94),Z1865,Z2657⟩,⟨⟨Z554,Z3956,Z554,Z554⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2016,Z2839⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u64 (R u60 Z3271 60) 64),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u21 (R u1 Z842 1) 21),Z4065,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1558,(R Z2275 u124 124)⟩,⟨⟨(R Z295 u69 69),Z3598,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1022,Z4137,Z1022,Z1022⟩,Z1754,(R (R Z2486 u80 80) u128 128)⟩,⟨⟨Z489,Z3901,Z489,Z489⟩,(R u85 Z1166 85),(R u101 Z1889 101),Z2683⟩,⟨⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z3975,(R (R (R Z591 u28 28) u44 44) u140 140),(R (R (R Z591 u28 28) u44 44) u140 140)⟩,Z1358,Z2049,(R Z2909 u128 128)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3327,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z923,Z4083,Z923,Z923⟩,Z1584,(R u110 Z2361 110)⟩,⟨⟨(R Z349 u69 69),Z3644,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u21 Z1046 21),Z4159,(R u21 Z1046 21),(R u21 Z1046 21)⟩,Z1791,Z2580⟩,⟨⟨Z510,Z3920,Z510,Z510⟩,Z1215,(R u37 Z1915 37),Z2753⟩,⟨⟨Z656,Z4006,Z656,Z656⟩,Z1392,(R u121 Z2096 121),(R u121 Z2936 121)⟩⟩,⟨⟨⟨Z155,Z3424,Z155,Z155⟩,⟨Z945,(R Z4102 u127 127),Z945,Z945⟩,(R (R Z1654 u94 94) u128 128),(R u110 Z2380 110)⟩,⟨⟨(R u1 Z415 1),Z3754,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u21 Z1078 21),Z1819,Z2639⟩,⟨⟨Z531,Z3938,Z531,Z531⟩,(R u57 Z1242 57),(R u37 Z1970 37),Z2796⟩,⟨⟨Z742,Z4029,Z742,Z742⟩,Z1447,(R u110 Z2161 110),(R Z2998 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u64 Z3219 64),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z788,Z4052,Z788,Z788⟩,Z1512,Z2253⟩,⟨⟨Z185,Z3519,Z185,Z185⟩,⟨Z992,Z4124,Z992,Z992⟩,Z1729,Z2417⟩,⟨⟨Z471,Z3854,Z471,Z471⟩,(R u21 Z1132 21),Z1869,(R u60 Z2662 60)⟩,⟨⟨Z558,Z3961,Z558,Z558⟩,Z1328,Z2026,(R Z2856 u127 127)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u64 (R u60 Z3281 60) 64),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z894,Z4069,Z894,Z894⟩,Z1562,(R u37 Z2296 37)⟩,⟨⟨Z308,Z3606,Z308,Z308⟩,⟨Z1028,Z4142,Z1028,Z1028⟩,Z1760,(R u121 Z2516 121)⟩,⟨⟨Z496,Z3906,Z496,Z496⟩,Z1182,(R u101 Z1894 101),Z2692⟩,⟨⟨(R Z613 u80 80),(R Z3980 u127 127),(R Z613 u80 80),(R Z613 u80 80)⟩,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2054,(R u57 Z2924 57)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3353,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z927,Z4087,Z927,Z927⟩,Z1596,(R u110 Z2367 110)⟩,⟨⟨(R Z376 u136 136),Z3651,(R Z376 u136 136),(R Z376 u136 136)⟩,⟨(R u21 Z1052 21),(R Z4164 u127 127),(R u21 Z1052 21),(R u21 Z1052 21)⟩,Z1799,Z2589⟩,⟨⟨Z515,Z3925,Z515,Z515⟩,Z1220,(R u110 (R u101 Z1936 101) 110),Z2770⟩,⟨⟨Z671,Z4017,Z671,Z671⟩,Z1423,(R u121 Z2109 121),(R u121 Z2940 121)⟩⟩,⟨⟨⟨Z160,Z3469,Z160,Z160⟩,⟨Z957,Z4106,Z957,Z957⟩,(R (R (R Z1658 u80 80) u94 94) u128 128),Z2387⟩,⟨⟨(R u65 Z437 65),Z3767,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u21 Z1082 21),(R (R Z1843 u44 44) u164 164),Z2644⟩,⟨⟨Z538,Z3943,Z538,Z538⟩,Z1256,(R u101 Z1985 101),Z2803⟩,⟨⟨(R Z749 u143 143),Z4034,(R Z749 u143 143),(R Z749 u143 143)⟩,(R u21 Z1461 21),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3105⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3227,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z792,Z4056,Z792,Z792⟩,Z1519,Z2260⟩,⟨⟨Z190,Z3525,Z190,Z190⟩,⟨(R (R Z1013 u28 28) u148 148),Z4128,(R (R Z1013 u28 28) u148 148),(R (R Z1013 u28 28) u148 148)⟩,Z1734,(R Z2434 u127 127)⟩,⟨⟨Z475,Z3871,Z475,Z475⟩,(R u21 Z1142 21),(R u37 Z1875 37),Z2666⟩,⟨⟨Z565,Z3966,Z565,Z565⟩,(R Z1337 u94 94),Z2034,(R Z2882 u184 184)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3317,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z899,Z4073,Z899,Z899⟩,Z1571,(R u110 (R u101 Z2310 101) 110)⟩,⟨⟨Z332,Z3612,Z332,Z332⟩,⟨Z1035,(R Z4147 u127 127),Z1035,Z1035⟩,Z1770,Z2551⟩,⟨⟨Z500,Z3910,Z500,Z500⟩,Z1193,(R u101 Z1901 101),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R Z617 u80 80),Z3987,(R Z617 u80 80),(R Z617 u80 80)⟩,Z1373,Z2059,(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3385,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z932 u81 81),Z4092,(R Z932 u81 81),(R Z932 u81 81)⟩,(R u64 Z1610 64),(R u110 Z2371 110)⟩,⟨⟨Z402,Z3668,Z402,Z402⟩,(R u85 Z1062 85),Z1809,Z2593⟩,⟨⟨Z519,Z3929,Z519,Z519⟩,Z1224,(R u110 (R u101 Z1940 101) 110),Z2777⟩,⟨⟨(R (R Z693 u46 46) u142 142),Z4021,(R (R Z693 u46 46) u142 142),(R (R Z693 u46 46) u142 142)⟩,Z1431,(R (R (R (R Z2138 u44 44) u46 46) u58 58) u170 170),(R u121 Z2944 121)⟩⟩,⟨⟨⟨Z165,Z3488,Z165,Z165⟩,⟨Z968,Z4110,Z968,Z968⟩,(R u37 (R u1 Z1677 1) 37),Z2392⟩,⟨⟨(R u65 Z446 65),Z3793,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u21 Z1086 21),Z1848,(R u60 Z2649 60)⟩,⟨⟨Z543,Z3948,Z543,Z543⟩,(R u121 Z1274 121),(R u101 Z1995 101),Z2812⟩,⟨⟨(R Z773 u80 80),Z4039,(R Z773 u80 80),(R Z773 u80 80)⟩,(R Z1470 u157 157),Z2200,(R u57 Z3118 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u121 Z3150 121),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z780,Z4044,Z780,Z780⟩,(R Z1496 u94 94),Z2218⟩,⟨⟨Z176,Z3496,Z176,Z176⟩,⟨Z980,Z4116,Z980,Z980⟩,(R u101 (R u65 Z1704 65) 101),Z2401⟩,⟨⟨Z460,Z3816,Z460,Z460⟩,(R u85 Z1108 85),Z1859,Z2654⟩,⟨⟨Z548,Z3953,Z548,Z548⟩,Z1296,(R u101 Z2000 101),Z2830⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u64 Z3267 64),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z801,Z4061,Z801,Z801⟩,Z1553,(R Z2272 u124 124)⟩,⟨⟨(R Z272 u5 5),Z3551,(R Z272 u5 5),(R Z272 u5 5)⟩,⟨Z1018,Z4134,Z1018,Z1018⟩,Z1751,(R u110 Z2462 110)⟩,⟨⟨Z480,Z3897,Z480,Z480⟩,(R u85 Z1157 85),(R u37 Z1882 37),Z2677⟩,⟨⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z3972,(R (R (R Z588 u28 28) u44 44) u140 140),(R (R (R Z588 u28 28) u44 44) u140 140)⟩,Z1352,Z2046,(R Z2906 u128 128)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3323,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z920,Z4080,Z920,Z920⟩,Z1579,(R u110 Z2356 110)⟩,⟨⟨Z344,Z3639,Z344,Z344⟩,⟨Z1040,Z4154,Z1040,Z1040⟩,Z1785,(R (R Z2567 u58 58) u178 178)⟩,⟨⟨Z506,(R Z3917 u127 127),Z506,Z506⟩,Z1201,(R u37 Z1909 37),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z645,Z3999,Z645,Z645⟩,Z1389,(R u57 Z2076 57),(R u121 Z2933 121)⟩⟩,⟨⟨⟨Z149,Z3417,Z149,Z149⟩,⟨Z942,Z4099,Z942,Z942⟩,(R (R Z1627 u28 28) u160 160),(R u110 Z2376 110)⟩,⟨⟨(R u1 Z408 1),Z3750,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),Z1815,(R (R Z2616 u59 59) u179 179)⟩,⟨⟨Z528,Z3934,Z528,Z528⟩,Z1231,(R u37 Z1961 37),Z2793⟩,⟨⟨Z734,Z4026,Z734,Z734⟩,(R Z1444 u124 124),(R u110 Z2156 110),(R u121 Z2980 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z3183 u46 46) u58 58) u190 190),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z784,(R Z4049 u127 127),Z784,Z784⟩,Z1507,Z2222⟩,⟨⟨Z181,Z3505,Z181,Z181⟩,⟨(R Z985 u81 81),Z4120,(R Z985 u81 81),(R Z985 u81 81)⟩,Z1726,Z2412⟩,⟨⟨Z466,Z3821,Z466,Z466⟩,Z1129,Z1866,(R u60 Z2658 60)⟩,⟨⟨Z555,Z3957,Z555,Z555⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2018,Z2842⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u64 (R u60 Z3275 60) 64),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u21 (R u1 Z847 1) 21),Z4066,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1559,Z2276⟩,⟨⟨(R Z296 u69 69),Z3601,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1023,Z4139,Z1023,Z1023⟩,Z1755,Z2488⟩,⟨⟨Z491,Z3902,Z491,Z491⟩,(R u85 Z1167 85),(R u101 Z1890 101),Z2685⟩,⟨⟨Z606,Z3976,Z606,Z606⟩,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2051,(R Z2910 u128 128)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3328,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z924,Z4084,Z924,Z924⟩,Z1585,(R u110 Z2362 110)⟩,⟨⟨Z370,Z3645,Z370,Z370⟩,⟨(R u21 Z1048 21),(R Z4160 u127 127),(R u21 Z1048 21),(R u21 Z1048 21)⟩,Z1796,Z2583⟩,⟨⟨Z511,Z3922,Z511,Z511⟩,Z1216,(R u101 Z1932 101),Z2764⟩,⟨⟨Z660,Z4009,Z660,Z660⟩,Z1393,(R u121 Z2100 121),(R u121 Z2937 121)⟩⟩,⟨⟨⟨Z156,Z3427,Z156,Z156⟩,⟨Z946,Z4103,Z946,Z946⟩,(R (R (R Z1655 u80 80) u94 94) u128 128),Z2382⟩,⟨⟨(R u1 Z420 1),Z3756,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u21 Z1079 21),Z1822,Z2641⟩,⟨⟨Z532,(R Z3939 u127 127),Z532,Z532⟩,(R u57 Z1245 57),(R u37 Z1971 37),Z2797⟩,⟨⟨(R Z745 u143 143),Z4030,(R Z745 u143 143),(R Z745 u143 143)⟩,(R u21 Z1449 21),Z2167,(R u121 Z3039 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u64 Z3220 64),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z789,Z4053,Z789,Z789⟩,Z1514,Z2254⟩,⟨⟨Z186,Z3521,Z186,Z186⟩,⟨Z995,Z4125,Z995,Z995⟩,Z1730,Z2421⟩,⟨⟨Z472,Z3866,Z472,Z472⟩,(R u21 Z1133 21),Z1870,Z2663⟩,⟨⟨Z559,Z3963,Z559,Z559⟩,Z1334,Z2028,(R Z2858 u127 127)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u64 (R u60 Z3282 60) 64),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z896,Z4070,Z896,Z896⟩,Z1565,(R (R Z2299 u46 46) u173 173)⟩,⟨⟨Z317,Z3608,Z317,Z317⟩,⟨Z1029,Z4143,Z1029,Z1029⟩,Z1761,(R Z2537 u81 81)⟩,⟨⟨Z497,Z3907,Z497,Z497⟩,Z1187,(R u101 Z1895 101),(R Z2697 u124 124)⟩,⟨⟨(R Z614 u80 80),Z3981,(R Z614 u80 80),(R Z614 u80 80)⟩,(R (R Z1367 u59 59) u155 155),Z2055,(R u57 Z2925 57)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3372,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z929,Z4088,Z929,Z929⟩,(R Z1603 u127 127),(R u110 Z2368 110)⟩,⟨⟨(R Z377 u136 136),Z3661,(R Z377 u136 136),(R Z377 u136 136)⟩,⟨(R u21 Z1057 21),(R Z4167 u127 127),(R u21 Z1057 21),(R u21 Z1057 21)⟩,Z1800,Z2590⟩,⟨⟨Z516,Z3926,Z516,Z516⟩,Z1221,(R u101 Z1937 101),Z2771⟩,⟨⟨Z677,Z4018,Z677,Z677⟩,Z1425,Z2112,(R u121 Z2941 121)⟩⟩,⟨⟨⟨Z161,Z3470,Z161,Z161⟩,⟨Z959,Z4107,Z959,Z959⟩,Z1659,Z2388⟩,⟨⟨(R u65 Z440 65),Z3769,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u21 Z1083 21),(R (R Z1844 u44 44) u164 164),Z2645⟩,⟨⟨Z539,Z3944,Z539,Z539⟩,(R u121 Z1265 121),(R u101 Z1986 101),Z2804⟩,⟨⟨Z761,Z4035,Z761,Z761⟩,(R u21 Z1462 21),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u57 Z3111 57)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3231,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z795,Z4057,Z795,Z795⟩,Z1520,Z2262⟩,⟨⟨Z191,Z3545,Z191,Z191⟩,⟨(R (R Z1014 u28 28) u148 148),Z4129,(R (R Z1014 u28 28) u148 148),(R (R Z1014 u28 28) u148 148)⟩,Z1735,Z2435⟩,⟨⟨Z476,Z3872,Z476,Z476⟩,(R u21 Z1143 21),(R u37 Z1876 37),(R u60 Z2667 60)⟩,⟨⟨Z566,Z3968,Z566,Z566⟩,Z1338,Z2035,Z2888⟩⟩,⟨⟨⟨Z87,Z3318,Z87,Z87⟩,⟨Z901,Z4074,Z901,Z901⟩,Z1572,(R u110 (R u101 Z2311 101) 110)⟩,⟨⟨Z333,Z3613,Z333,Z333⟩,⟨Z1036,Z4149,Z1036,Z1036⟩,Z1771,Z2560⟩,⟨⟨Z501,Z3912,Z501,Z501⟩,Z1194,(R u101 (R Z1904 u69 69) 101),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z621,Z3990,Z621,Z621⟩,Z1375,Z2064,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3386,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z933 u81 81),Z4093,(R Z933 u81 81),(R Z933 u81 81)⟩,(R u64 Z1615 64),(R u110 Z2372 110)⟩,⟨⟨(R Z403 u80 80),Z3670,(R Z403 u80 80),(R Z403 u80 80)⟩,(R u85 Z1064 85),Z1810,Z2594⟩,⟨⟨Z520,Z3930,Z520,Z520⟩,Z1225,(R u101 Z1941 101),Z2778⟩,⟨⟨(R (R Z695 u46 46) u142 142),Z4022,(R (R Z695 u46 46) u142 142),(R (R Z695 u46 46) u142 142)⟩,Z1432,(R (R (R (R Z2140 u44 44) u46 46) u58 58) u170 170),(R u121 Z2945 121)⟩⟩,⟨⟨⟨Z172,Z3489,Z172,Z172⟩,⟨Z969,Z4112,Z969,Z969⟩,(R u37 (R u1 Z1678 1) 37),Z2394⟩,⟨⟨(R u65 Z447 65),Z3794,(R u65 Z447 65),(R u65 Z447 65)⟩,(R Z1102 u150 150),Z1849,Z2650⟩,⟨⟨Z544,Z3949,Z544,Z544⟩,(R u121 Z1277 121),(R u101 Z1996 101),Z2813⟩,⟨⟨(R Z774 u80 80),Z4040,(R Z774 u80 80),(R Z774 u80 80)⟩,(R u85 Z1487 85),Z2205,(R u57 Z3124 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z3155 u127 127),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z781,Z4045,Z781,Z781⟩,Z1501,Z2219⟩,⟨⟨Z177,Z3498,Z177,Z177⟩,⟨Z981,Z4117,Z981,Z981⟩,Z1712,Z2406⟩,⟨⟨Z462,Z3817,Z462,Z462⟩,(R u85 Z1109 85),Z1860,(R u60 Z2655 60)⟩,⟨⟨Z550,Z3954,Z550,Z550⟩,Z1305,Z2009,Z2832⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u64 (R u60 Z3269 60) 64),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z802,Z4063,Z802,Z802⟩,Z1554,(R Z2273 u124 124)⟩,⟨⟨Z284,Z3559,Z284,Z284⟩,⟨Z1020,Z4135,Z1020,Z1020⟩,Z1752,(R u110 Z2463 110)⟩,⟨⟨Z484,Z3898,Z484,Z484⟩,(R u85 Z1158 85),(R u37 Z1885 37),Z2679⟩,⟨⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z3973,(R (R (R Z589 u28 28) u44 44) u140 140),(R (R (R Z589 u28 28) u44 44) u140 140)⟩,Z1353,Z2047,(R Z2907 u128 128)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3324,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z921,Z4081,Z921,Z921⟩,Z1580,(R u110 Z2358 110)⟩,⟨⟨Z346,Z3641,Z346,Z346⟩,⟨Z1041,Z4155,Z1041,Z1041⟩,Z1787,Z2574⟩,⟨⟨Z507,Z3918,Z507,Z507⟩,Z1206,(R u37 Z1911 37),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z647,Z4001,Z647,Z647⟩,Z1390,(R u57 Z2080 57),(R u121 Z2934 121)⟩⟩,⟨⟨⟨Z150,Z3418,Z150,Z150⟩,⟨Z943,Z4100,Z943,Z943⟩,Z1637,(R u110 Z2377 110)⟩,⟨⟨(R u1 Z411 1),Z3752,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1076,Z1817,(R (R Z2618 u59 59) u179 179)⟩,⟨⟨Z529,Z3935,Z529,Z529⟩,Z1235,(R u37 Z1962 37),Z2794⟩,⟨⟨Z736,Z4027,Z736,Z736⟩,(R Z1445 u124 124),Z2158,(R u121 Z2981 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u110 Z3192 110),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z785,Z4050,Z785,Z785⟩,Z1510,Z2250⟩,⟨⟨Z182,Z3506,Z182,Z182⟩,⟨Z989,Z4122,Z989,Z989⟩,Z1727,Z2413⟩,⟨⟨Z469,Z3823,Z469,Z469⟩,(R u21 Z1130 21),Z1867,Z2659⟩,⟨⟨Z556,Z3959,Z556,Z556⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2020,Z2851⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u64 (R u60 Z3276 60) 64),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u21 (R u1 Z849 1) 21),Z4067,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1560,(R u37 Z2290 37)⟩,⟨⟨(R Z297 u69 69),Z3602,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1024,(R Z4140 u127 127),Z1024,Z1024⟩,Z1758,(R u57 Z2490 57)⟩,⟨⟨Z492,Z3903,Z492,Z492⟩,(R u85 Z1168 85),(R u101 Z1891 101),Z2686⟩,⟨⟨Z611,Z3977,Z611,Z611⟩,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2052,(R Z2911 u128 128)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3351,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z925,Z4085,Z925,Z925⟩,Z1587,(R u110 Z2365 110)⟩,⟨⟨Z373,Z3647,Z373,Z373⟩,⟨(R u21 Z1049 21),(R Z4161 u127 127),(R u21 Z1049 21),(R u21 Z1049 21)⟩,Z1797,Z2586⟩,⟨⟨Z512,Z3923,Z512,Z512⟩,Z1217,(R u110 (R u101 Z1933 101) 110),Z2765⟩,⟨⟨(R Z666 u69 69),Z4013,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1421,(R u121 Z2102 121),(R u121 Z2938 121)⟩⟩,⟨⟨⟨Z158,Z3445,Z158,Z158⟩,⟨Z954,Z4104,Z954,Z954⟩,(R (R (R Z1656 u80 80) u94 94) u128 128),Z2383⟩,⟨⟨(R u1 Z421 1),Z3757,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u21 Z1080 21),(R (R Z1839 u44 44) u164 164),Z2642⟩,⟨⟨Z533,Z3940,Z533,Z533⟩,(R u57 Z1248 57),(R u37 Z1972 37),Z2798⟩,⟨⟨(R Z746 u143 143),Z4032,(R Z746 u143 143),(R Z746 u143 143)⟩,(R u21 Z1452 21),Z2170,(R u121 Z3040 121)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R u64 Z3221 64),(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨Z790,Z4054,Z790,Z790⟩,Z1517,Z2256⟩,⟨⟨Z187,Z3522,Z187,Z187⟩,⟨Z1001,Z4126,Z1001,Z1001⟩,Z1731,Z2426⟩,⟨⟨Z473,Z3867,Z473,Z473⟩,(R u21 Z1140 21),(R u37 Z1873 37),(R u60 Z2664 60)⟩,⟨⟨Z560,Z3964,Z560,Z560⟩,(R Z1335 u94 94),Z2029,Z2859⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u64 (R u60 Z3283 60) 64),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z897,Z4071,Z897,Z897⟩,Z1566,(R u110 (R u101 Z2304 101) 110)⟩,⟨⟨(R Z326 u5 5),Z3609,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨Z1031,Z4144,Z1031,Z1031⟩,Z1763,Z2541⟩,⟨⟨Z498,Z3908,Z498,Z498⟩,Z1188,(R u101 Z1896 101),(R Z2698 u124 124)⟩,⟨⟨Z615,Z3983,Z615,Z615⟩,Z1370,Z2056,(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3375,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z930 u81 81),Z4090,(R Z930 u81 81),(R Z930 u81 81)⟩,(R Z1605 u127 127),(R u110 Z2369 110)⟩,⟨⟨(R Z400 u80 80),Z3663,(R Z400 u80 80),(R Z400 u80 80)⟩,(R u21 (R Z1059 u5 5) 21),Z1801,Z2591⟩,⟨⟨Z517,Z3927,Z517,Z517⟩,Z1222,(R u101 Z1938 101),Z2772⟩,⟨⟨Z683,Z4019,Z683,Z683⟩,Z1426,Z2117,(R u121 Z2942 121)⟩⟩,⟨⟨⟨Z163,Z3471,Z163,Z163⟩,⟨Z962,Z4108,Z962,Z962⟩,(R u37 (R u1 Z1666 1) 37),Z2389⟩,⟨⟨(R u65 Z441 65),Z3773,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u21 Z1084 21),Z1845,Z2646⟩,⟨⟨Z541,Z3945,Z541,Z541⟩,(R u121 Z1268 121),(R u101 Z1987 101),Z2806⟩,⟨⟨(R Z771 u80 80),Z4037,(R Z771 u80 80),(R Z771 u80 80)⟩,(R u21 Z1464 21),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u57 Z3112 57)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z3237 u59 59) u191 191),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z796,Z4058,Z796,Z796⟩,Z1521,Z2264⟩,⟨⟨Z261,Z3546,Z261,Z261⟩,⟨(R (R Z1015 u28 28) u148 148),Z4131,(R (R Z1015 u28 28) u148 148),(R (R Z1015 u28 28) u148 148)⟩,Z1737,(R u64 Z2443 64)⟩,⟨⟨Z477,Z3892,Z477,Z477⟩,(R u21 Z1144 21),(R u37 Z1878 37),Z2670⟩,⟨⟨Z567,Z3969,Z567,Z567⟩,(R Z1339 u94 94),Z2042,Z2889⟩⟩,⟨⟨⟨Z88,Z3319,Z88,Z88⟩,⟨Z903,Z4075,Z903,Z903⟩,Z1573,(R u101 Z2313 101)⟩,⟨⟨Z334,Z3632,Z334,Z334⟩,⟨Z1037,Z4150,Z1037,Z1037⟩,Z1773,(R (R Z2562 u58 58) u178 178)⟩,⟨⟨Z502,Z3913,Z502,Z502⟩,Z1195,Z1905,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R Z640 u5 5),Z3993,(R Z640 u5 5),(R Z640 u5 5)⟩,Z1381,(R u57 Z2067 57),(R u121 Z2930 121)⟩⟩,⟨⟨⟨Z139,Z3390,Z139,Z139⟩,⟨(R Z934 u81 81),Z4094,(R Z934 u81 81),(R Z934 u81 81)⟩,(R u64 Z1621 64),(R u110 Z2373 110)⟩,⟨⟨(R Z404 u80 80),Z3689,(R Z404 u80 80),(R Z404 u80 80)⟩,(R u85 Z1066 85),Z1811,Z2610⟩,⟨⟨Z521,Z3931,Z521,Z521⟩,Z1226,Z1958,Z2790⟩,⟨⟨(R u110 Z715 110),Z4023,(R u110 Z715 110),(R u110 Z715 110)⟩,Z1434,(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z2977 121)⟩⟩,⟨⟨⟨Z173,Z3491,Z173,Z173⟩,⟨Z970,(R Z4113 u127 127),Z970,Z970⟩,(R u101 (R u65 Z1692 65) 101),Z2395⟩,⟨⟨(R u65 Z450 65),Z3810,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u85 Z1103 85),Z1852,Z2651⟩,⟨⟨Z545,Z3950,Z545,Z545⟩,(R u121 Z1280 121),(R u101 Z1997 101),Z2824⟩,⟨⟨(R Z775 u80 80),Z4041,(R Z775 u80 80),(R Z775 u80 80)⟩,(R u85 Z1488 85),Z2206,Z3129⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3158,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z782,Z4046,Z782,Z782⟩,Z1503,Z2220⟩,⟨⟨Z178,Z3500,Z178,Z178⟩,⟨Z982,Z4118,Z982,Z982⟩,Z1723,Z2408⟩,⟨⟨Z463,Z3818,Z463,Z463⟩,(R u85 Z1112 85),Z1864,(R u60 Z2656 60)⟩,⟨⟨Z551,Z3955,Z551,Z551⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2011,Z2838⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u64 (R u60 Z3270 60) 64),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z4064 u127 127),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1556,(R Z2274 u124 124)⟩,⟨⟨Z287,Z3560,Z287,Z287⟩,⟨Z1021,Z4136,Z1021,Z1021⟩,Z1753,(R u110 Z2472 110)⟩,⟨⟨Z488,Z3900,Z488,Z488⟩,(R u85 Z1159 85),(R u37 (R Z1888 u5 5) 37),Z2680⟩,⟨⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z3974,(R (R (R Z590 u28 28) u44 44) u140 140),(R (R (R Z590 u28 28) u44 44) u140 140)⟩,Z1355,Z2048,Z2908⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3325,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z922,Z4082,Z922,Z922⟩,Z1582,(R u110 Z2359 110)⟩,⟨⟨(R Z347 u69 69),Z3642,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R u21 Z1044 21),Z4158,(R u21 Z1044 21),(R u21 Z1044 21)⟩,Z1788,Z2577⟩,⟨⟨Z508,Z3919,Z508,Z508⟩,Z1213,(R u37 Z1912 37),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z654,Z4003,Z654,Z654⟩,Z1391,(R u121 Z2093 121),(R u121 Z2935 121)⟩⟩,⟨⟨⟨Z151,Z3422,Z151,Z151⟩,⟨Z944,(R Z4101 u127 127),Z944,Z944⟩,(R (R Z1653 u80 80) u94 94),(R u110 Z2379 110)⟩,⟨⟨(R u1 Z414 1),Z3753,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u21 Z1077 21),Z1818,(R (R Z2619 u59 59) u179 179)⟩,⟨⟨Z530,Z3936,Z530,Z530⟩,(R u57 Z1239 57),(R u37 Z1969 37),Z2795⟩,⟨⟨Z741,Z4028,Z741,Z741⟩,(R Z1446 u124 124),(R u110 Z2160 110),(R u121 Z2982 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3206 u94 94) u128 128),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z786,Z4051,Z786,Z786⟩,Z1511,Z2251⟩,⟨⟨Z183,Z3517,Z183,Z183⟩,⟨Z990,(R Z4123 u127 127),Z990,Z990⟩,Z1728,Z2415⟩,⟨⟨Z470,Z3825,Z470,Z470⟩,(R u21 Z1131 21),Z1868,(R u60 Z2661 60)⟩,⟨⟨Z557,(R Z3960 u127 127),Z557,Z557⟩,Z1322,Z2024,(R Z2854 u127 127)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u64 (R u60 Z3277 60) 64),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z883,Z4068,Z883,Z883⟩,Z1561,(R u37 Z2291 37)⟩,⟨⟨(R Z298 u69 69),Z3603,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1027,Z4141,Z1027,Z1027⟩,Z1759,Z2511⟩,⟨⟨Z495,Z3905,Z495,Z495⟩,(R u85 Z1170 85),(R u101 Z1892 101),Z2689⟩,⟨⟨(R Z612 u80 80),Z3979,(R Z612 u80 80),(R Z612 u80 80)⟩,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2053,(R u57 Z2923 57)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3352,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z926,Z4086,Z926,Z926⟩,Z1591,(R u110 Z2366 110)⟩,⟨⟨(R Z375 u136 136),Z3649,(R Z375 u136 136),(R Z375 u136 136)⟩,⟨(R u21 Z1050 21),Z4163,(R u21 Z1050 21),(R u21 Z1050 21)⟩,Z1798,Z2588⟩,⟨⟨Z513,Z3924,Z513,Z513⟩,Z1219,(R u101 Z1934 101),Z2766⟩,⟨⟨(R Z669 u69 69),(R Z4015 u127 127),(R Z669 u69 69),(R Z669 u69 69)⟩,Z1422,(R u121 Z2106 121),(R u121 Z2939 121)⟩⟩,⟨⟨⟨Z159,Z3446,Z159,Z159⟩,⟨Z956,Z4105,Z956,Z956⟩,(R (R Z1657 u80 80) u128 128),Z2386⟩,⟨⟨(R u65 Z434 65),Z3765,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u21 Z1081 21),(R (R Z1842 u44 44) u164 164),Z2643⟩,⟨⟨Z534,Z3941,Z534,Z534⟩,(R u57 Z1251 57),(R u37 Z1973 37),Z2802⟩,⟨⟨(R Z748 u143 143),(R Z4033 u127 127),(R Z748 u143 143),(R Z748 u143 143)⟩,(R u21 Z1456 21),Z2188,(R u121 Z3041 121)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3225,Z35,Z35⟩,⟨Z791,Z4055,Z791,Z791⟩,Z1518,Z2258⟩,⟨⟨Z188,Z3524,Z188,Z188⟩,⟨(R (R Z1011 u28 28) u148 148),Z4127,(R (R Z1011 u28 28) u148 148),(R (R Z1011 u28 28) u148 148)⟩,Z1732,(R Z2432 u127 127)⟩,⟨⟨Z474,Z3868,Z474,Z474⟩,(R u21 Z1141 21),(R u37 Z1874 37),(R u60 Z2665 60)⟩,⟨⟨Z564,Z3965,Z564,Z564⟩,(R Z1336 u94 94),Z2032,(R u64 Z2868 64)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u64 Z3288 64),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z898,Z4072,Z898,Z898⟩,Z1570,(R u110 (R u101 Z2307 101) 110)⟩,⟨⟨Z331,Z3610,Z331,Z331⟩,⟨Z1033,Z4146,Z1033,Z1033⟩,Z1765,Z2547⟩,⟨⟨Z499,Z3909,Z499,Z499⟩,Z1189,(R u101 Z1898 101),Z2700⟩,⟨⟨(R Z616 u80 80),Z3985,(R Z616 u80 80),(R Z616 u80 80)⟩,Z1372,Z2057,(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3384,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z931 u81 81),Z4091,(R Z931 u81 81),(R Z931 u81 81)⟩,Z1606,(R u110 Z2370 110)⟩,⟨⟨(R Z401 u80 80),Z3665,(R Z401 u80 80),(R Z401 u80 80)⟩,(R u85 Z1060 85),Z1808,Z2592⟩,⟨⟨Z518,Z3928,Z518,Z518⟩,Z1223,(R u110 (R u101 Z1939 101) 110),Z2776⟩,⟨⟨Z688,Z4020,Z688,Z688⟩,Z1428,Z2126,(R u121 Z2943 121)⟩⟩,⟨⟨⟨Z164,Z3475,Z164,Z164⟩,⟨Z967,Z4109,Z967,Z967⟩,(R u37 (R u1 Z1672 1) 37),Z2391⟩,⟨⟨(R u65 Z443 65),Z3774,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u21 Z1085 21),Z1846,Z2647⟩,⟨⟨Z542,Z3946,Z542,Z542⟩,(R u121 Z1271 121),(R u101 Z1988 101),Z2811⟩,⟨⟨(R Z772 u80 80),Z4038,(R Z772 u80 80),(R Z772 u80 80)⟩,(R u21 Z1467 21),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u57 Z3117 57)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R u64 (R u60 Z3265 60) 64),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z798,Z4059,Z798,Z798⟩,Z1523,Z2267⟩,⟨⟨Z262,Z3547,Z262,Z262⟩,⟨Z1016,(R Z4132 u127 127),Z1016,Z1016⟩,Z1749,(R u64 Z2445 64)⟩,⟨⟨Z478,Z3895,Z478,Z478⟩,(R Z1154 u151 151),(R u37 Z1879 37),Z2674⟩,⟨⟨Z570,Z3970,Z570,Z570⟩,(R Z1340 u94 94),Z2043,Z2895⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3321,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z906,Z4077,Z906,Z906⟩,Z1575,(R u101 Z2320 101)⟩,⟨⟨Z335,Z3633,Z335,Z335⟩,⟨Z1038,Z4152,Z1038,Z1038⟩,Z1774,(R (R Z2563 u58 58) u178 178)⟩,⟨⟨Z504,Z3914,Z504,Z504⟩,Z1199,(R u37 Z1906 37),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨(R Z643 u5 5),Z3995,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1384,(R u57 Z2070 57),(R u121 Z2931 121)⟩⟩,⟨⟨⟨Z141,Z3412,Z141,Z141⟩,⟨Z936,Z4095,Z936,Z936⟩,(R u64 Z1622 64),(R u110 Z2374 110)⟩,⟨⟨(R Z405 u80 80),Z3690,(R Z405 u80 80),(R Z405 u80 80)⟩,(R u85 Z1068 85),Z1813,Z2613⟩,⟨⟨Z522,Z3932,Z522,Z522⟩,Z1227,(R u37 Z1959 37),Z2791⟩,⟨⟨(R (R Z718 u80 80) u94 94),Z4024,(R (R Z718 u80 80) u94 94),(R (R Z718 u80 80) u94 94)⟩,Z1437,(R (R (R (R Z2143 u44 44) u46 46) u58 58) u170 170),(R u121 Z2978 121)⟩⟩,⟨⟨⟨Z174,Z3493,Z174,Z174⟩,⟨Z971,Z4114,Z971,Z971⟩,(R u101 (R u65 Z1698 65) 101),Z2399⟩,⟨⟨Z455,Z3811,Z455,Z455⟩,(R u85 Z1105 85),Z1853,(R u60 Z2652 60)⟩,⟨⟨Z546,Z3951,Z546,Z546⟩,Z1288,(R u101 Z1998 101),Z2827⟩,⟨⟨Z776,Z4042,Z776,Z776⟩,(R u85 Z1490 85),Z2214,(R u121 Z3137 121)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
