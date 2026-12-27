import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2749861 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3252619) (lf 57349) (lf 57349)) (lf 30239724199943) (lf 106115691405495) (lf 139103322218709)) (node (node (lf 110510650499205) (lf 3227975) (lf 110510650499205) (lf 110510650499205)) (lf 7315365933) (lf 113812943986823) (lf 61029808136231)) (node (node (lf 117110136283269) (lf 138548666662936) (lf 117110136283269) (lf 117110136283269)) (lf 12282388627) (lf 4058707078566841466894) (lf 1648386740299874350)) (node (node (lf 88521223397525) (lf 136352327729216) (lf 88521223397525) (lf 88521223397525)) (lf 9150449853405433495704) (lf 1761367) (lf 16577650871))) (node (node (node (lf 13221568645) (lf 3326231) (lf 13221568645) (lf 13221568645)) (lf 1035927981531660455) (lf 35738221944865) (lf 69825364451415)) (node (node (lf 112710479126669) (lf 3227987) (lf 112710479126669) (lf 112710479126669)) (lf 7449468967) (lf 44535120437257) (lf 57731273498697)) (node (node (lf 118207768879251) (lf 1376296) (lf 118207768879251) (lf 118207768879251)) (lf 6936804533563976614036) (lf 53331750395921) (lf 1941681)) (node (node (lf 35736342700049) (lf 138552693194836) (lf 35736342700049) (lf 35736342700049)) (lf 1548349) (lf 9076798002144061571222) (lf 17114816731))) (node (node (node (lf 10134560903) (lf 3309863) (lf 10134560903) (lf 10134560903)) (lf 101716168335525) (lf 46734143692805) (lf 6510329888)) (node (node (lf 7674638256168252850316) (lf 3309935) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 26941189333009) (lf 8560262142083443753096) (lf 136904835915977)) (node (node (lf 119307280507029) (lf 109962437656616) (lf 119307280507029) (lf 119307280507029)) (lf 101717107859607) (lf 14027399313) (lf 2007219)) (node (node (lf 1008911880453030032) (lf 139653278580836) (lf 1008911880453030032) (lf 1008911880453030032)) (lf 68723570745373) (lf 123709622493337) (lf 69827176546398))) (node (node (node (lf 40133852209157) (lf 3178813) (lf 40133852209157) (lf 40133852209157)) (lf 8560118005452542083208) (lf 954875284611965060) (lf 486445941139456036)) (node (node (lf 7748434236364146507923) (lf 136349106503696) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 11879686289) (lf 15906513101) (lf 1639370194458083372)) (node (node (lf 1269787) (lf 139650057355316) (lf 1269787) (lf 1269787)) (lf 101717107875993) (lf 981902380739747986) (lf 16980549861)) (node (lf 125906229469349) (lf 9298023808194401697948) (lf 14967087323) (lf 2089153)))) (node (node (node (node (lf 1106053) (lf 3326211) (lf 1106053) (lf 1106053)) (lf 10847144907794660253702) (lf 140200686117039) (lf 139103053717709)) (node (node (lf 92919001391241) (lf 3195211) (lf 92919001391241) (lf 92919001391241)) (lf 12684992677) (lf 127008023109831) (lf 495453140528185382)) (node (node (lf 1237015) (lf 98966515908636) (lf 1237015) (lf 1237015)) (lf 32988906012708) (lf 14966972615) (lf 17114718415)) (node (node (lf 6936696433977169445004) (lf 117661166649416) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 4094124083) (lf 52232641372183) (lf 16711884985))) (node (node (node (lf 11074183301) (lf 3178785) (lf 11074183301) (lf 11074183301)) (lf 26940786663461) (lf 35738154827808) (lf 12913288357382577635406)) (node (node (lf 918828892453707908) (lf 3211615) (lf 918828892453707908) (lf 918828892453707908)) (lf 11879702695) (lf 468418346611146760) (lf 57731273269289)) (node (node (lf 118209782145171) (lf 1638472) (lf 118209782145171) (lf 118209782145171)) (lf 9002857884217955877012) (lf 14027448521) (lf 1071986469257216176)) (node (node (lf 10625612834976674545680) (lf 126458199326806) (lf 10625612834976674545680) (lf 10625612834976674545680)) (lf 33539064504349) (lf 123709622509781) (lf 2072701))) (node (node (node (lf 11208351879) (lf 3244331) (lf 11208351879) (lf 11208351879)) (lf 128104984289447) (lf 11953868503918762827780) (lf 8302034753247350751392)) (node (node (lf 1812127763) (lf 3219847) (lf 1812127763) (lf 1812127763)) (lf 11215841098488869093392) (lf 181425459019852) (lf 15638241481)) (node (node (lf 119307280507017) (lf 125355600674856) (lf 119307280507017) (lf 119307280507017)) (lf 9076653869361651925158) (lf 6107603027) (lf 2023603)) (node (node (lf 55528357437477) (lf 138555109113976) (lf 55528357437477) (lf 55528357437477)) (lf 106115557187765) (lf 136904298930377) (lf 17114816703))) (node (node (node (lf 40134926016521) (lf 3162431) (lf 40134926016521) (lf 40134926016521)) (lf 483375) (lf 47834058006599) (lf 128108474179749)) (node (node (lf 99516339626131) (lf 1245208) (lf 99516339626131) (lf 99516339626131)) (lf 12953460881) (lf 15906611405) (lf 15906676909)) (node (node (lf 1270064576834265106) (lf 117659958689846) (lf 1270064576834265106) (lf 1270064576834265106)) (lf 106115288703129) (lf 5704925252) (lf 16443547829)) (node (lf 125905692565637) (lf 35738356244535) (lf 14967070931) (lf 2072801)))) (node (node (node (node (lf 872488965) (lf 3293449) (lf 872488965) (lf 872488965)) (lf 127005338443943) (lf 1144019871287689398) (lf 9298167940976811344076)) (node (node (lf 6198790635083801870468) (lf 3342667) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 15906349229) (lf 963883583378350214) (lf 9076870068535266394310)) (node (node (lf 47830433718279) (lf 116558702215196) (lf 47830433718279) (lf 47830433718279)) (lf 103916265447603) (lf 14966972559) (lf 140203773452463)) (node (node (lf 8117414157133615890572) (lf 136352864600136) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 12819341499) (lf 51682885550102) (lf 8389615707))) (node (node (node (lf 1105927) (lf 3326241) (lf 1105927) (lf 1105927)) (lf 26940786647049) (lf 12953526449) (lf 140202699612375)) (node (node (lf 113811198713999) (lf 3342691) (lf 113811198713999) (lf 113811198713999)) (lf 11745419407) (lf 119310502125705) (lf 66527500509225)) (node (node (lf 963870385950048390) (lf 1867876) (lf 963870385950048390) (lf 963870385950048390)) (lf 30239992635415) (lf 14027448465) (lf 811091)) (node (node (lf 123705863938201) (lf 125359358771296) (lf 123705863938201) (lf 123705863938201)) (lf 35738221977629) (lf 123709622509769) (lf 8389607484))) (node (node (node (lf 13356032135) (lf 3178801) (lf 13356032135) (lf 13356032135)) (lf 97318121808009) (lf 125907840344261) (lf 15504023779)) (node (node (lf 10134659219) (lf 100065222246416) (lf 10134659219) (lf 10134659219)) (lf 11879702697) (lf 14631420108) (lf 128108474212521)) (node (node (lf 119307817394313) (lf 100067638165556) (lf 119307817394313) (lf 119307817394313)) (lf 9076653868811560468630) (lf 6107586579) (lf 1859795)) (node (lf 55528894341157) (lf 106115557138605) (lf 8265118743802991411352) (lf 140204578824383))) (node (node (node (lf 84122371432583) (lf 3350935) (lf 84122371432583) (lf 84122371432583)) (lf 1532079) (lf 56629748359175) (lf 8707908163813707907236)) (node (node (lf 99516339658901) (lf 105563317338136) (lf 99516339658901) (lf 99516339658901)) (lf 3557187603) (lf 5436465223) (lf 139104127590573)) (node (node (lf 119859250954395) (lf 138550679928886) (lf 119859250954395) (lf 119859250954395)) (lf 136901614280857) (lf 121510599237781) (lf 16712130791)) (node (lf 1026919682631049348) (lf 69823350956079) (lf 16846119067) (lf 2040001)))) (node (node (node (node (lf 306264566675865605) (lf 3211543) (lf 306264566675865605) (lf 306264566675865605)) (lf 127005875364007) (lf 1581121) (lf 69825498701915)) (node (node (lf 9887797121271134814221) (lf 3260753) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 4228259887) (lf 40136939708425) (lf 9076870068535266164902)) (node (node (lf 10256632912558071889926) (lf 126454307012636) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 103916265447589) (lf 53331750412361) (lf 1958121)) (node (node (lf 53328528777241) (lf 123159530176596) (lf 53328528777241) (lf 53328528777241)) (lf 16845889723) (lf 122609976533143) (lf 8255135803))) (node (node (node (lf 2617434119) (lf 3326245) (lf 2617434119) (lf 2617434119)) (lf 468396903785332744) (lf 46734412161093) (lf 1144036915530088654)) (node (node (lf 2951695242168969052168) (lf 3162479) (lf 2951695242168969052168) (lf 2951695242168969052168)) (lf 16040452239) (lf 7969930299079227113608) (lf 128108608659625)) (node (node (lf 1677901832) (lf 2080894) (lf 1677901832) (lf 1677901832)) (lf 30239925518358) (lf 15101206733) (lf 2023669)) (node (node (lf 123708011454617) (lf 139653010145376) (lf 123708011454617) (lf 123708011454617)) (lf 68723839311901) (lf 119311441666201) (lf 2089087))) (node (node (node (lf 40133852209159) (lf 3309873) (lf 40133852209159) (lf 40133852209159)) (lf 101716705222793) (lf 125907571875973) (lf 59930162520101)) (node (node (lf 10403111059) (lf 117657408552976) (lf 10403111059) (lf 10403111059)) (lf 106114751766697) (lf 5436448781) (lf 136904835670185)) (node (node (lf 7969822190145161576596) (lf 117659824472116) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 136901614297269) (lf 14295916691) (lf 16980582645)) (node (lf 99517413531813) (lf 139100905971885) (lf 6376087635) (lf 17114833089))) (node (node (node (lf 110511187370119) (lf 3293509) (lf 110511187370119) (lf 110511187370119)) (lf 4094042157) (lf 12027736546106405347334) (lf 1892455)) (node (node (lf 117110136316053) (lf 123155503644696) (lf 117110136316053) (lf 117110136316053)) (lf 12282405043) (lf 7449731143) (lf 69826438291535)) (node (node (lf 270233571774644236) (lf 117660629778496) (lf 270233571774644236) (lf 270233571774644236)) (lf 136901614182553) (lf 9003002018649834406036) (lf 17114783959)) (node (lf 56628003282983) (lf 11732696719620923932726) (lf 139103053766869) (lf 3187075))))) (node (node (node (node (node (lf 155653) (lf 3260675) (lf 155653) (lf 155653)) (lf 56628540203047) (lf 140200686117051) (lf 123709890928797)) (node (node (lf 92919001325701) (lf 3293511) (lf 92919001325701) (lf 92919001325701)) (lf 11879686309) (lf 127008023060679) (lf 495453140528414790)) (node (node (lf 6641530511650192507012) (lf 139648178307096) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12550824083) (lf 14027448519) (lf 17114718439)) (node (node (lf 121508719730843) (lf 138551351017536) (lf 121508719730843) (lf 121508719730843)) (lf 9150449853405299277976) (lf 52232641470535) (lf 2039929))) (node (node (node (lf 10000375941) (lf 3195163) (lf 10000375941) (lf 10000375941)) (lf 1035923583082487942) (lf 35738289143856) (lf 69825364418639)) (node (node (lf 112710479093893) (lf 3277139) (lf 112710479093893) (lf 112710479093893)) (lf 4228243471) (lf 468418346611163204) (lf 57731273498665)) (node (node (lf 100615582834823) (lf 1474612) (lf 100615582834823) (lf 100615582834823)) (lf 9002857885867424759972) (lf 53331750363153) (lf 15906513073)) (node (node (lf 53328528744465) (lf 139652204838996) (lf 53328528744465) (lf 53328528744465)) (lf 35738222026805) (lf 9076770979996205891734) (lf 17114816699))) (node (node (node (lf 11208302727) (lf 3326247) (lf 11208302727) (lf 11208302727)) (lf 92919941079177) (lf 55530236715013) (lf 53332622835744)) (node (node (lf 7674638256168252850312) (lf 3342703) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 35737416622097) (lf 647245) (lf 136904835915945)) (node (node (lf 88520954929289) (lf 116559507521576) (lf 88520954929289) (lf 88520954929289)) (lf 100617327796375) (lf 15101206673) (lf 2056439)) (node (node (lf 1351717) (lf 136354877866086) (lf 1351717) (lf 1351717)) (lf 95507501207548606221221916) (lf 136903762026697) (lf 69827176546366))) (node (node (node (lf 40134925950981) (lf 3195197) (lf 40134925950981) (lf 40134925950981)) (lf 8560118009301034123400) (lf 1026932878649892996) (lf 468429893160960036)) (node (node (lf 86321931657363) (lf 138548129792016) (lf 86321931657363) (lf 86321931657363)) (lf 106114751733905) (lf 14832738501) (lf 1639378441399271468)) (node (node (lf 1270046982634954770) (lf 105565330604086) (lf 1270046982634954770) (lf 1270046982634954770)) (lf 136901614297257) (lf 1744981) (lf 16980549845)) (node (lf 125905424130181) (lf 9298023808194401632412) (lf 14832853203) (lf 17114603713)))) (node (node (node (node (lf 1204357) (lf 3350935) (lf 1204357) (lf 1204357)) (lf 10847144912193109417990) (lf 140200551866551) (lf 121510330736797)) (node (node (lf 110511187435657) (lf 3244363) (lf 110511187435657) (lf 110511187435657)) (lf 11611185293) (lf 118211393151111) (lf 128108608413863)) (node (node (lf 30238247673875) (lf 100066027552796) (lf 30238247673875) (lf 30238247673875)) (lf 4026966066) (lf 16040714439) (lf 17114718383)) (node (node (lf 8117288054694580748428) (lf 123158724870216) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 8254890043) (lf 51682885648454) (lf 9187586568371679461560))) (node (node (node (lf 13221666949) (lf 3211553) (lf 13221666949) (lf 13221666949)) (lf 22542605918217) (lf 12953575585) (lf 123710025195735)) (node (node (lf 1216014781417381894) (lf 3293535) (lf 1216014781417381894) (lf 1216014781417381894)) (lf 12819243183) (lf 114912455614661) (lf 66527500738633)) (node (node (lf 118209782145159) (lf 1736788) (lf 118209782145159) (lf 118209782145159)) (lf 9002857885867424645268) (lf 114912858284177) (lf 1007715)) (node (node (lf 10625756967207516209168) (lf 136353804124246) (lf 10625756967207516209168) (lf 10625756967207516209168)) (lf 68723570860085) (lf 119311441764553) (lf 68727732019261))) (node (node (node (lf 13355835527) (lf 3260715) (lf 13355835527) (lf 13355835527)) (lf 101716168335497) (lf 11953940561512800755716) (lf 1859683)) (node (node (lf 3422740499) (lf 83572547584016) (lf 3422740499) (lf 3422740499)) (lf 11215908654132681342992) (lf 1695949) (lf 15638241449)) (node (node (lf 88520954912905) (lf 126455112319016) (lf 88520954912905) (lf 88520954912905)) (lf 9076653869361651925142) (lf 5704933395) (lf 2056419)) (node (node (lf 29139809902597) (lf 139654620758136) (lf 29139809902597) (lf 29139809902597)) (lf 103916399665309) (lf 123709622395033) (lf 17114718431))) (node (node (node (lf 40134926082057) (lf 3211583) (lf 40134926082057) (lf 40134926082057)) (lf 163831125229612) (lf 56630151028807) (lf 130307497435301)) (node (node (lf 117108525670547) (lf 92369177608216) (lf 117108525670547) (lf 117108525670547)) (lf 1466419) (lf 15906480269) (lf 16980484301)) (node (node (lf 102814874558611) (lf 123157516910646) (lf 102814874558611) (lf 102814874558611)) (lf 136902151184565) (lf 696388) (lf 16443416757)) (node (lf 125906229436549) (lf 69823350956091) (lf 16846151899) (lf 2072769)))) (node (node (node (node (lf 2483101701) (lf 3195149) (lf 2483101701) (lf 2483101701)) (lf 100616656707719) (lf 1144019871287689390) (lf 9298167940976811278492)) (node (node (lf 7379454313395251101828) (lf 3178833) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 15906218125) (lf 1035941177416278150) (lf 9076870068535266394278)) (node (node (lf 47832447000599) (lf 117658213859356) (lf 47832447000599) (lf 47832447000599)) (lf 101716973740197) (lf 16040714383) (lf 131407143362735)) (node (node (lf 1318945) (lf 138551887888456) (lf 1318945) (lf 1318945)) (lf 12685107355) (lf 119311441748167) (lf 8389615675))) (node (node (node (lf 1543577607) (lf 3178789) (lf 1543577607) (lf 1543577607)) (lf 216195324652584968) (lf 12953526433) (lf 140202699579599)) (node (node (lf 113261375774854) (lf 3178861) (lf 113261375774854) (lf 113261375774854)) (lf 16040452263) (lf 128107668906181) (lf 15638257893)) (node (node (lf 1253401) (lf 1884262) (lf 1253401) (lf 1253401)) (lf 34638307581975) (lf 123709085556937) (lf 811059)) (node (node (lf 106113677893777) (lf 126458870415456) (lf 106113677893777) (lf 106113677893777)) (lf 68723839311925) (lf 136904298930391) (lf 8389492796))) (node (node (node (lf 7305658333200028598407) (lf 3211569) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 128104984289445) (lf 112713432342661) (lf 15436906723)) (node (node (lf 10403094675) (lf 105562780467216) (lf 10403094675) (lf 10403094675)) (lf 106114751783057) (lf 1679437) (lf 16712016073)) (node (node (lf 119309428007049) (lf 105565196386356) (lf 119309428007049) (lf 119309428007049)) (lf 106115288719541) (lf 12470404365078758055954) (lf 1859763)) (node (lf 55528894275589) (lf 106115557138589) (lf 9150593986187843141784) (lf 9408965512754617893054))) (node (node (node (lf 92918464454791) (lf 3178821) (lf 92918464454791) (lf 92918464454791)) (lf 12483674284) (lf 56630687948871) (lf 9003056068993060733092)) (node (node (lf 117108525703317) (lf 109961363914776) (lf 117108525703317) (lf 117108525703317)) (lf 3959873587) (lf 6376005711) (lf 130307497500845)) (node (node (lf 119859250946194) (lf 139650191573046) (lf 119859250946194) (lf 119859250946194)) (lf 106115288604825) (lf 121510330671253) (lf 16712130775)) (node (lf 1368103) (lf 69823216705591) (lf 9224371956933029675162) (lf 1843393)))) (node (node (node (node (lf 9463472261) (lf 3227927) (lf 9463472261) (lf 9463472261)) (lf 127005338427527) (lf 35738356260913) (lf 53332690001999)) (node (node (lf 86321394720901) (lf 3293521) (lf 86321394720901) (lf 86321394720901)) (lf 7449485359) (lf 57729796874311) (lf 9076870067985174806694)) (node (node (lf 10256777027746147745798) (lf 136349911810076) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 101716973625493) (lf 53331750412305) (lf 1958097)) (node (node (lf 35736342732817) (lf 125358553464916) (lf 35736342732817) (lf 35736342732817)) (lf 12550824091) (lf 135804653068439) (lf 17114833147))) (node (node (node (lf 4764917767) (lf 3162407) (lf 4764917767) (lf 4764917767)) (lf 468400752277372936) (lf 55530505183301) (lf 1843297)) (node (node (lf 6493974569610265067656) (lf 3211631) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 8781505959783715618958) (lf 8560226109437932765320) (lf 16712016103)) (node (node (lf 17593863946248) (lf 98967321215016) (lf 17593863946248) (lf 17593863946248)) (lf 34088551759894) (lf 14027432081) (lf 2056437)) (node (node (lf 864779649611399312) (lf 126459138850916) (lf 864779649611399312) (lf 864779649611399312)) (lf 33538661785629) (lf 136903762043033) (lf 69827243663423))) (node (node (node (lf 40134925950983) (lf 3326257) (lf 40134925950983) (lf 40134925950983)) (lf 6789194545579406164104) (lf 125908377247941) (lf 59930430971973)) (node (node (lf 12013723795) (lf 123154966773776) (lf 12013723795) (lf 12013723795)) (lf 11879686313) (lf 7315497029) (lf 1941613)) (node (node (lf 7969822186296669536392) (lf 125356405981236) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 106115288719529) (lf 14698602707) (lf 16712114405)) (node (lf 95119098552453) (lf 139100905971869) (lf 8255168603) (lf 2089209))) (node (node (node (lf 110512261111943) (lf 3342661) (lf 110512261111943) (lf 110512261111943)) (lf 7315267629) (lf 12027736550504854511622) (lf 61029808365639)) (node (node (lf 99516339626117) (lf 125354526933016) (lf 99516339626117) (lf 99516339626117)) (lf 12550840499) (lf 5302181903) (lf 69826438291503)) (node (node (lf 17594132414476) (lf 123158187999296) (lf 17594132414476) (lf 17594132414476)) (lf 7084382990303170461848) (lf 9002984002601856041108) (lf 17114783927)) (node (lf 30239321546759) (lf 11732696719620923932718) (lf 121510733455517) (lf 3195139))))) (node (node (node (node (node (lf 155655) (lf 3293443) (lf 155655) (lf 155655)) (lf 56628540137479) (lf 106115691372719) (lf 123709890863261)) (node (node (lf 110511187370117) (lf 3342663) (lf 110511187370117) (lf 110511187370117)) (lf 12685025453) (lf 118210990497927) (lf 495453140528414758)) (node (node (lf 7822122132367603810436) (lf 1277980) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 837769598330101906) (lf 14966989007) (lf 16040911055)) (node (node (lf 103914654638221) (lf 139650862661696) (lf 103914654638221) (lf 103914654638221)) (lf 1531963) (lf 52232641470487) (lf 16712114361))) (node (node (node (lf 11074117765) (lf 3277083) (lf 11074117765) (lf 11074117765)) (lf 1035927981531652230) (lf 35738289143840) (lf 12913153249393756520526)) (node (node (lf 918828891648401540) (lf 3342675) (lf 918828891648401540) (lf 918828891648401540)) (lf 7449600047) (lf 468414498119122952) (lf 66527500755017)) (node (node (lf 118207768879239) (lf 1490998) (lf 118207768879239) (lf 118207768879239)) (lf 9002857885867424759956) (lf 12396576851988690042896) (lf 1908945)) (node (node (lf 53330676293657) (lf 123159664394326) (lf 53330676293657) (lf 53330676293657)) (lf 35738222026781) (lf 9076798002144061472918) (lf 16846119099))) (node (node (node (lf 13355786375) (lf 3162411) (lf 13355786375) (lf 13355786375)) (lf 101716705222823) (lf 55531042086981) (lf 6510215200)) (node (node (lf 7674638256168252833928) (lf 3252619) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 35737416605737) (lf 745549) (lf 128108608430249)) (node (node (lf 101715631349911) (lf 117659019165736) (lf 101715631349911) (lf 101715631349911)) (lf 105015642742935) (lf 1728595) (lf 2023651)) (node (node (lf 29140078370853) (lf 138553901154406) (lf 29140078370853) (lf 29140078370853)) (lf 95509714830349899919622172) (lf 119311307448473) (lf 69827176415294))) (node (node (node (lf 22541666230281) (lf 3244349) (lf 22541666230281) (lf 22541666230281)) (lf 8560118009301034107016) (lf 1026937276964839556) (lf 486445941139210276)) (node (node (lf 99516071190675) (lf 139647641436176) (lf 99516071190675) (lf 99516071190675)) (lf 12953460905) (lf 15906480325) (lf 16980484325)) (node (node (lf 1270064574820999186) (lf 109963377180726) (lf 1270064574820999186) (lf 1270064574820999186)) (lf 136901614297241) (lf 5704925252) (lf 16980549813)) (node (lf 99517413499013) (lf 9298023808193998979228) (lf 16846135515) (lf 2072825)))) (node (node (node (node (lf 1204359) (lf 3178761) (lf 1204359) (lf 1204359)) (lf 100617059377319) (lf 140200551833775) (lf 139103053717661)) (node (node (lf 110512261177481) (lf 3260747) (lf 110512261177481) (lf 110512261177481)) (lf 15906218149) (lf 127007486173319) (lf 127008828350631)) (node (node (lf 47830433718291) (lf 105563585773596) (lf 47830433718291) (lf 47830433718291)) (lf 3557179428) (lf 13893165199) (lf 16040714415)) (node (node (lf 8117414157133615939732) (lf 125357748158536) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 8254906427) (lf 51682885648406) (lf 2056315))) (node (node (node (lf 13221798021) (lf 3277089) (lf 13221798021) (lf 13221798021)) (lf 57727112241189) (lf 106115557105825) (lf 123710025162959)) (node (node (lf 96216999387271) (lf 3318163) (lf 96216999387271) (lf 96216999387271)) (lf 11879702671) (lf 119310502125765) (lf 66527500738601)) (node (node (lf 819738705199775878) (lf 1753174) (lf 819738705199775878) (lf 819738705199775878)) (lf 1499191) (lf 15101206735) (lf 1007699)) (node (node (lf 88521223381137) (lf 138552827412566) (lf 88521223381137) (lf 88521223381137)) (lf 68723570860061) (lf 136903762043093) (lf 8389607532))) (node (node (node (lf 11208417415) (lf 3309867) (lf 11208417415) (lf 11208417415)) (lf 128104447402121) (lf 11953940565911115702276) (lf 6913040483)) (node (node (lf 5570224147) (lf 85771570872336) (lf 5570224147) (lf 5570224147)) (lf 106114751783081) (lf 1794253) (lf 136904835899593)) (node (node (lf 101715631349909) (lf 138549740404776) (lf 101715631349909) (lf 101715631349909)) (lf 9076626847213796245654) (lf 6107619411) (lf 2056403)) (node (node (lf 55528894308389) (lf 139654889193596) (lf 55528894308389) (lf 55528894308389)) (lf 139100906021045) (lf 136903761928345) (lf 17114718399))) (node (node (node (lf 79790579942186610048679940) (lf 3277119) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 1433773) (lf 56630687899719) (lf 9003074085041039229124)) (node (node (lf 117110136283283) (lf 98966247473176) (lf 117110136283283) (lf 117110136283283)) (lf 3691421747) (lf 8707854109071898083468) (lf 16980484269)) (node (node (lf 120407060603027) (lf 125356540198966) (lf 120407060603027) (lf 120407060603027)) (lf 101716973658265) (lf 121510599237843) (lf 9298276040562678857908)) (node (lf 810742502202318980) (lf 35738356211759) (lf 14967070875) (lf 16980385985)))) (node (node (node (node (lf 4630585349) (lf 3326221) (lf 4630585349) (lf 4630585349)) (lf 127005875314855) (lf 1144019871287656622) (lf 1826911)) (node (node (lf 7379454317793297612932) (lf 3211601) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 1433647) (lf 1035945575865442438) (lf 8781695141208057757862)) (node (node (lf 47832446984211) (lf 123155772080156) (lf 47832446984211) (lf 47832446984211)) (lf 103915996995749) (lf 8781650092566125265038) (lf 1144045712428351662)) (node (node (lf 18143888220177) (lf 139651399532616) (lf 18143888220177) (lf 18143888220177)) (lf 16845873339) (lf 119311441649815) (lf 8523833435))) (node (node (node (lf 2617319431) (lf 3227941) (lf 2617319431) (lf 2617319431)) (lf 468400752277372964) (lf 7121298999747529801888) (lf 1008928926708973774)) (node (node (lf 1187857) (lf 3309933) (lf 1187857) (lf 1187857)) (lf 12819226767) (lf 119310502109321) (lf 136904835916005)) (node (node (lf 18143619768329) (lf 2031736) (lf 18143619768329) (lf 18143619768329)) (lf 34088551858214) (lf 14027432137) (lf 679987)) (node (node (lf 123705863938193) (lf 136354475212896) (lf 123705863938193) (lf 123705863938193)) (lf 35738221912093) (lf 123709622509721) (lf 16980353213))) (node (node (node (lf 1122313) (lf 3244337) (lf 1122313) (lf 1122313)) (lf 101716168319113) (lf 125908377215173) (lf 1876069)) (node (node (lf 12013707411) (lf 109960827043856) (lf 12013707411) (lf 12013707411)) (lf 12953460911) (lf 5436448837) (lf 16712016041)) (node (node (lf 6789122479188201341064) (lf 109963242962996) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 101717107974313) (lf 14430150867) (lf 1728691)) (node (lf 10773348923201055662084) (lf 139101174472885) (lf 9150593986187708924056) (lf 2089213))) (node (node (node (lf 110510650499207) (lf 3195205) (lf 110510650499207) (lf 110510650499207)) (lf 1417261) (lf 56630687883271) (lf 9003074083391570215076)) (node (node (lf 99516071190661) (lf 116558433779736) (lf 99516071190661) (lf 99516071190661)) (lf 3691405331) (lf 7449747535) (lf 1135037413527748780)) (node (node (lf 1286173) (lf 109964048269376) (lf 1286173) (lf 1286173)) (lf 136902151184553) (lf 9003002018649834406084) (lf 16712130743)) (node (lf 30239724216359) (lf 69823216672815) (lf 123709890978005) (lf 1144052860462039232)))) (node (node (node (node (lf 10000343173) (lf 3277079) (lf 10000343173) (lf 10000343173)) (lf 127005875298439) (lf 35738356260897) (lf 69825498701911)) (node (node (lf 112709673787525) (lf 3342673) (lf 112709673787525) (lf 112709673787525)) (lf 4228243495) (lf 44535120453641) (lf 1908841)) (node (node (lf 10256777044238822162438) (lf 138548935098396) (lf 10256777044238822162438) (lf 10256777044238822162438)) (lf 103915996881045) (lf 53331750395977) (lf 1958065)) (node (node (lf 53328528777233) (lf 126458065109076) (lf 53328528777233) (lf 53328528777233)) (lf 16845856923) (lf 9076798002144061571270) (lf 16980599003))) (node (node (node (lf 4765048839) (lf 3211559) (lf 4765048839) (lf 4765048839)) (lf 468400752277356552) (lf 42336097181701) (lf 53332689952801)) (node (node (lf 7674566190327676371080) (lf 3244399) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1450033) (lf 8560262138234951729288) (lf 15638257865)) (node (node (lf 2147688456) (lf 100066832859176) (lf 2147688456) (lf 2147688456)) (lf 101717107957927) (lf 15101206729) (lf 2007267)) (node (node (lf 1008894837687255184) (lf 136354743648356) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 68723570810925) (lf 123709622493385) (lf 69827243532351))) (node (node (node (lf 13745036271621) (lf 3227955) (lf 13745036271621) (lf 13745036271621)) (lf 8560118009301034123428) (lf 125907840311429) (lf 59930162274341)) (node (node (lf 14161207443) (lf 125353990062096) (lf 14161207443) (lf 14161207443)) (lf 106114751766673) (lf 14027432133) (lf 68726792429645)) (node (node (lf 7969822190145161576584) (lf 126455917625396) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 106115288719513) (lf 14430134419) (lf 16712114389)) (node (lf 125905692598437) (lf 139100905906333) (lf 6376087579) (lf 17114800321))) (node (node (node (lf 84122371432581) (lf 3162439) (lf 84122371432581) (lf 84122371432581)) (lf 4094009381) (lf 118211393167559) (lf 61029808365607)) (node (node (lf 117108525670533) (lf 126454038577176) (lf 117108525670533) (lf 117108525670533)) (lf 12148170899) (lf 7449862223) (lf 1648386740300070990)) (node (node (lf 32987496554522) (lf 125357211287616) (lf 32987496554522) (lf 32987496554522)) (lf 9150449853405433594024) (lf 9003002017000365523092) (lf 16577781975)) (node (lf 56628540153895) (lf 11732696719620923899950) (lf 139103053766813) (lf 3219847))))) (node (node (node (node (node (lf 141838207991812) (lf 3318163) (lf 141838207991812) (lf 141838207991812)) (lf 10846928735012546469894) (lf 140200686117047) (lf 139103322218653)) (node (node (lf 110512261111941) (lf 3162443) (lf 110512261111941) (lf 110512261111941)) (lf 15906250925) (lf 127007083520135) (lf 468430992672604198)) (node (node (lf 7822230220957683957892) (lf 92369446043676) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 1482805) (lf 14027448463) (lf 16040911023)) (node (node (lf 121508719763613) (lf 116561655005256) (lf 121508719763613) (lf 121508719763613)) (lf 4228358203) (lf 47834326425623) (lf 16712016089))) (node (node (node (lf 13221601413) (lf 3326235) (lf 13221601413) (lf 13221601413)) (lf 1384489) (lf 35738289045536) (lf 12913288357932669026382)) (node (node (lf 918828892453732493) (lf 3162463) (lf 918828892453732493) (lf 918828892453732493)) (lf 4058562945784431820814) (lf 468418346611163144) (lf 66527500754985)) (node (node (lf 118209782161559) (lf 1572928) (lf 118209782161559) (lf 118209782161559)) (lf 9002839869819446395028) (lf 12396644407632502292496) (lf 1908913)) (node (node (lf 53330676293649) (lf 125358687682646) (lf 53330676293649) (lf 53330676293649)) (lf 68723839311931) (lf 9076798001593970114710) (lf 1144052860663316666))) (node (node (node (lf 10134610055) (lf 3195179) (lf 10134610055) (lf 10134610055)) (lf 97318121824393) (lf 55531042021381) (lf 15101304993)) (node (node (lf 1204243) (lf 3187075) (lf 1204243) (lf 1204243)) (lf 35737416572945) (lf 745551) (lf 16712016101)) (node (node (lf 101715094462601) (lf 123156577386536) (lf 101715094462601) (lf 101715094462601)) (lf 7010591510958326464662) (lf 5839167571) (lf 2023635)) (node (node (lf 24741763391493) (lf 139653412798566) (lf 24741763391493) (lf 24741763391493)) (lf 95509714816837451367415836) (lf 136903762026649) (lf 69826371108926))) (node (node (node (lf 40133852274697) (lf 3277117) (lf 40133852274697) (lf 40133852274697)) (lf 483373) (lf 1630279) (lf 130307497681061)) (node (node (lf 117108257235091) (lf 85772107743256) (lf 117108257235091) (lf 117108257235091)) (lf 11879653521) (lf 13758931085) (lf 15906676941)) (node (node (lf 1270064576834273307) (lf 116560447045686) (lf 1270064576834273307) (lf 1270064576834273307)) (lf 106115288703145) (lf 696402) (lf 16443547861)) (node (lf 125906229502117) (lf 1564735) (lf 14832853147) (lf 16980582593)))) (node (node (node (node (lf 9798992004) (lf 3211529) (lf 9798992004) (lf 9798992004)) (lf 96218610196615) (lf 864796144299327662) (lf 139103053652125)) (node (node (lf 110512261243017) (lf 3293515) (lf 110512261243017) (lf 110512261243017)) (lf 12684992653) (lf 127008023044231) (lf 131407143297191)) (node (node (lf 30238247673863) (lf 109961632350236) (lf 30238247673863) (lf 30238247673863)) (lf 4026966052) (lf 16040845519) (lf 140203773452495)) (node (node (lf 8117414155484147122316) (lf 126457259802696) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 4501284810151336230938) (lf 47834259308566) (lf 8523849851))) (node (node (node (lf 7231862348606289805445) (lf 3293473) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 26940786663433) (lf 12953559201) (lf 140202833862871)) (node (node (lf 113809185431687) (lf 3228003) (lf 113809185431687) (lf 113809185431687)) (lf 12819226791) (lf 110514274869385) (lf 57731139051561)) (node (node (lf 963853893275631750) (lf 1835104) (lf 963853893275631750) (lf 963853893275631750)) (lf 34638307680279) (lf 123709085573265) (lf 1007667)) (node (node (lf 106113677893785) (lf 139652339056726) (lf 106113677893785) (lf 106113677893785)) (lf 35738221977645) (lf 119311441764505) (lf 68727664902204))) (node (node (node (lf 13355901063) (lf 3326251) (lf 13355901063) (lf 13355901063)) (lf 101716705222821) (lf 117111747322053) (lf 194620404039779)) (node (node (lf 369322658980085779) (lf 1179664) (lf 369322658980085779) (lf 369322658980085779)) (lf 97318524493969) (lf 1794255) (lf 136904835899561)) (node (node (lf 119307280490633) (lf 139649252048936) (lf 119307280490633) (lf 119307280490633)) (lf 9076653869361651826838) (lf 5839151123) (lf 2056371)) (node (lf 55528088969221) (lf 139100906021021) (lf 9150593986187843240136) (lf 17114587327))) (node (node (node (lf 79791760605864921497911300) (lf 3326271) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 1532077) (lf 47833655336967) (lf 9003074085041039229092)) (node (node (lf 86321931657349) (lf 100065759117336) (lf 86321931657349) (lf 86321931657349)) (lf 3959857203) (lf 1695823) (lf 139104127590605)) (node (node (lf 102265051635858) (lf 126456051843126) (lf 102265051635858) (lf 102265051635858)) (lf 136901614280873) (lf 119311307530389) (lf 17114800375)) (node (lf 1026915284316102788) (lf 69823350956087) (lf 14698569883) (lf 2040033)))) (node (node (node (node (lf 4630814725) (lf 3162383) (lf 4630814725) (lf 4630814725)) (lf 127004935774343) (lf 1144019321196298414) (lf 53332690034775)) (node (node (lf 9887797121270329483268) (lf 3244369) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 3288719399) (lf 1646665) (lf 9076843046387410583718)) (node (node (lf 47832446984199) (lf 125354795368476) (lf 47832446984199) (lf 47832446984199)) (lf 99517816152213) (lf 1712209) (lf 1958125)) (node (node (lf 35736342732825) (lf 117661971955796) (lf 35736342732825) (lf 35736342732825)) (lf 12819325083) (lf 135804653068487) (lf 8523833403))) (node (node (node (lf 4764803079) (lf 3309861) (lf 4764803079) (lf 4764803079)) (lf 3837138962656239321096) (lf 1613893) (lf 1144037465621479630)) (node (node (lf 44533509529617) (lf 3342701) (lf 44533509529617) (lf 44533509529617)) (lf 16040583343) (lf 8560262142083443769540) (lf 128108608659657)) (node (node (lf 2147688470) (lf 2064508) (lf 2147688470) (lf 2147688470)) (lf 34088551858198) (lf 114912724066449) (lf 67076786634802)) (node (node (lf 106113677861009) (lf 138553498501216) (lf 106113677861009) (lf 106113677861009)) (lf 68723839311917) (lf 136903762043081) (lf 9335178535360133824700))) (node (node (node (lf 22541666164743) (lf 3260721) (lf 22541666164743) (lf 22541666164743)) (lf 128104447385737) (lf 117111478853765) (lf 59930162520133)) (node (node (lf 14161191059) (lf 116557896908816) (lf 14161191059) (lf 14161191059)) (lf 11879702673) (lf 7315529805) (lf 15638012073)) (node (node (lf 7969714099905612644488) (lf 116560312827956) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 101717107974297) (lf 14698586323) (lf 9224480056518695862450)) (node (lf 10773348927599370608644) (lf 103915996946589) (lf 1794139) (lf 17114833121))) (node (node (node (lf 92919001325703) (lf 3227973) (lf 92919001325703) (lf 92919001325703)) (lf 3288703013) (lf 12027664488512367419398) (lf 9003074085041038983332)) (node (node (lf 117108257235077) (lf 117657945423896) (lf 117108257235077) (lf 117108257235077)) (lf 11289668611578937106450) (lf 6375989319) (lf 1957999)) (node (node (lf 33537319477275) (lf 116561118134336) (lf 33537319477275) (lf 33537319477275)) (lf 136902151184537) (lf 8117540287063797563540) (lf 17114783975)) (node (lf 25841275035655) (lf 11732417495893935570990) (lf 123709890977949) (lf 3162371)))) (node (node (node (node (lf 11074084997) (lf 3293463) (lf 11074084997) (lf 11074084997)) (lf 819750800968704134) (lf 35738356162593) (lf 69825498701903)) (node (node (lf 95118293082253) (lf 3162451) (lf 95118293082253) (lf 95118293082253)) (lf 3154436111) (lf 57729796874309) (lf 66527500755045)) (node (node (lf 100615582834835) (lf 139648446742556) (lf 100615582834835) (lf 100615582834835)) (lf 134702322458773) (lf 44535388905489) (lf 1941713)) (node (node (lf 53330676293661) (lf 136353669906516) (lf 53330676293661) (lf 53330676293661)) (lf 9224227824150620029082) (lf 8191327264458147414166) (lf 16980598971))) (node (node (node (lf 9597689991) (lf 3227943) (lf 9597689991) (lf 9597689991)) (lf 97318121824421) (lf 55531042054213) (lf 6510329936)) (node (node (lf 7674638247921714299016) (lf 3285391) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 35737416622121) (lf 8560262142083443769480) (lf 15638257833)) (node (node (lf 88520954929301) (lf 105564391079976) (lf 88520954929301) (lf 88520954929301)) (lf 105015777091751) (lf 123709085524113) (lf 2007251)) (node (node (lf 1008911880453062800) (lf 138553766936676) (lf 1008911880453062800) (lf 1008911880453062800)) (lf 68723570810909) (lf 136904298930389) (lf 69826438225983))) (node (node (node (lf 22541666164741) (lf 3309875) (lf 22541666164741) (lf 22541666164741)) (lf 8560081976655523119240) (lf 125908377182341) (lf 486445941139456068)) (node (node (lf 14161240211) (lf 126453501706256) (lf 14161240211) (lf 14161240211)) (lf 12953460909) (lf 14832771277) (lf 68726792429613)) (node (node (lf 7969822190145161560200) (lf 138550545711156) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 136902151184567) (lf 14698569875) (lf 16712114357)) (node (lf 99517145063557) (lf 9298023808194401697964) (lf 549490837693284378) (lf 2089185))) (node (node (node (lf 92918464454789) (lf 3211591) (lf 92918464454789) (lf 92918464454789)) (lf 7315234853) (lf 127007486189767) (lf 56631493189671)) (node (node (lf 117110136348821) (lf 136349643374616) (lf 117110136348821) (lf 117110136348821)) (lf 12550856883) (lf 7449731087) (lf 1648378493358686254)) (node (node (lf 32987496554508) (lf 126456722931776) (lf 32987496554508) (lf 32987496554508)) (lf 9150449853405433594008) (lf 9003002018649834291348) (lf 16577781943)) (node (lf 56627600613383) (lf 11732696719070832541742) (lf 123709890928845) (lf 3227907))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xd3a4e7c46d0b15 0xcaa1a3c3470e92 0xf5c190c3210e82 0xd2a1a7c0fb03ca) (w 0x77c19049d185f2 0x1e3c3e249d381f6 0xa24145818893ab 0x1eb4396856493af)) (q (w 0x100c204827293b3 0x102639687c48807 0x1e44edc085001d 0x277e27380a493bb) (w 0xc924f0c2ed0615 0x27961e989e386d2 0x279e3bc86330b39 0x27a634387330671))) (q (q (w 0x1a4f5c46d0b21 0x19da4f6c05700be 0xcd2338c6710e7a 0x75413583f503ea) (w 0x1fe440088331092 0x19de00387f70ffe 0x27be3a487530d25 0x134405480af017d)) (q (w 0x6441c9817293e3 0x1cbc19b49f38316 0x27de39a858c93eb 0xac4fcc0eb001d) (w 0x15da4fdc5750af2 0xcda2bbc57f0e7e 0x151c2b3457f85da 0x27fe3bc85a093fb)))) (q (q (q (w 0x280607280f5001d 0x167c2d0877d0925 0xca412a83249407 0x167c3a385a4940b) (w 0x1696316847d0b3f 0x404503c4570af5 0xdb41b4893e9413 0x283632686829417)) (q (w 0x283e2e385cd130d 0x283c4c885c5133d 0x23cc2e188f4941f 0x15e2507ca0f11fe) (w 0x23244444a1181f2 0x28560dc892e9427 0x251c4bd837302ba 0x285c0dc8926942f))) (q (q (w 0x12140294a1782ba 0x286e39886629433 0x28764ba85c512ed 0x258a50fc6d10cd9) (w 0x24f2510c93f06c2 0x24f6510835d06e6 0x23bc475835b11e1 0x120c2d14a21927a)) (q (w 0x289639687c09447 0xd9c4784a278b16 0x15d2505ca0b11d6 0x172c4974a29889e) (w 0x1dac5084a2b9252 0x28b6242859e9423 0x26c2517c3ef0f89 0x23244114a318d3e))))) (q (q (q (q (w 0x28ce0d789049047 0x206408c4a35924e 0x28e60ec8272946f 0x28ee48480f91221) (w 0xc9251ec0f11245 0x206408d4a3f8e92 0x290e16c82729483 0xcd2522c3731241)) (q (w 0x15da14fc2a3053e 0xbb41864a47889e 0x261c07c89549493 0x201e403881e9497) (w 0x132442688ad111d 0x354007481f84d6 0x293e3858272949b 0xc92528c2130699))) (q (q (w 0x29560768a5385fa 0x289a52bc0ed001d 0x3a27dc4fb09fe 0x76419044ff890a) (w 0x9ac405884e944f 0x296639f85a2909f 0xd2a52dc5550af1 0x10242c54a5d8ef6)) (q (w 0x2986399866294bf 0x255a40dc8c51035 0x28ee51d80f101e6 0x15e2531c7410699) (w 0x1342532c60d0ec6 0x29a62fd8a678c16 0x29ae25e84dd097d 0x9ca410c80b1041)))) (q (q (q (w 0x3ac2bb4a6d8506 0x3a537c44f0c16 0xf6c1924a718602 0x29d6106834694e7) (w 0x99253bc40b04e5 0x6bc4bd4a7985ca 0x6c44974a7b8362 0x29fe0d8815694fb)) (q (w 0xd32540c7950f89 0xd32541c7470eaa 0xbac1a64a858ef6 0x2a262fe84d0950f) (w 0x9aa545c7350ad1 0x85c131484d909a 0x142c38a4a8d8d8a 0x29c6538834c951f))) (q (q (w 0x2a4610a877f090e 0x1784549c4e309a1 0x157c0b685f2952b 0xb640ec8264952f) (w 0x2a6e204858c9533 0x2a760928121001d 0x2a7e0d780f102bd 0xd32550ca9d1259)) (q (w 0x1d945394aa38f02 0x47c0074a7385f2 0xb941314aa58246 0x9c41824aa78dae) (w 0xc161ba836b043e 0x1ec2554c5e50f4d 0x29a44fd4aab877e 0x295e0808a5693f7)))))) (q (q (q (q (q (w 0x2ab610a89e112d1 0x2514557c1cd061d 0x1f9c4bc4aad955a 0x1f9e1df83b1135a) (w 0x15dc2ab84e909a1 0xa340f680290af6 0x115433686730482 0x25643f38aad134e)) (q (w 0x1f9e3b8875d0f16 0xf8c260801f0651 0x113c2bb860909be 0x155c2ac84d1001e) (w 0x17943ab4aad8eaa 0x3c26882fd1563 0x15ec2bc8457089e 0x15da556ca57155a))) (q (q (w 0x3c305844f01fa 0x27ec2ab855909a2 0x2ad63058a469567 0x2ae62ab8ab789a2) (w 0x3a55dc6f50e51 0x2afe07b8abd81ce 0x1302560c08b02ad 0x572561c51700aa)) (q (w 0x1fc44bc4ac58116 0x15ec54a8578958f 0x2b263ed89a2952b 0x23ba565c78f0f61) (w 0x2542566c8ed06b2 0x2b36566836506e2 0xcd2567c3ef084d 0x1fc44bb4ad187de)))) (q (q (q (w 0xabc154843495a7 0x2b5e071800e95ab 0x2a545014ad981de 0x2b761d98aca95b7) (w 0x19ca56fc0ef02bd 0x1e943ab4ae188aa 0x2b9629a84c095c7 0x3fc55c4ae7889e)) (q (w 0x9b41388aad13f6 0xdac1b78359043e 0x2ab63ae85c30f16 0x3a55cc7350615) (w 0x16840158ae981a2 0x17942f585750af2 0x35456d4aeb8aaa 0xcf41bd830501b6))) (q (q (w 0x1e9a182c5550eba 0xdec10f87dd04e2 0x132450988ba8fbb 0x15544fd4adb8dfe) (w 0x28ba576c0510922 0x18745688aef8e5e 0x2bce46287fe95e3 0x8d21ecc3d904e5)) (q (w 0xf341ec4af5839a 0x2bce579888a87b3 0x1eba57bc4c9000e 0x1ff451b4af98db6) (w 0x1e9a3fec0070ff6 0x1d5c1a58a378732 0x28e41934afb8602 0x2bfe176830895fb))))) (q (q (q (q (w 0x1322580c8c51115 0x1cac3304af395e6 0x2c1617c83269607 0x992583c61d0b15) (w 0xbec1394b0980fe 0x1bbe377866c9617 0x2c36181879f0ead 0x9ca587c2ed0669)) (q (w 0x2a221e7c3cf07ba 0x73433143dd8c1e 0x202640588088c1f 0x992405c2fd01c1) (w 0xdbc0f0866f0e42 0x1594398865e9513 0x2c4e074800e9623 0x239c17c832501f6))) (q (q (w 0xecc1dc88ed159a 0x1d5a476c32d0742 0x3a45294b1585fe 0x2c5e17f827294a7) (w 0x190258cc3ef161d 0x1d7c4914b1b834a 0x2c7e373866c963b 0x9161548245043d)) (q (w 0x10a2590c7a304e5 0x44c2c84b238766 0x4ea593c61d164b 0x1abc11c4b298212) (w 0x25a424189649657 0x159c2b58547087e 0x2cbe21f8564965b 0x1eb2598c5170c89)))) (q (q (q (w 0x1b6c3d64b338f1e 0x159a59bc66f166b 0xecc3d84b398e5a 0x2cb6596896c9677) (w 0x2004424c84904d5 0x1a59ec0070ffe 0x159a59fc8010ffe 0x1d6c3364b418e6a)) (q (w 0x2d1621f856a9687 0xc325a3c97d12ea 0x1abc2524b499682 0x10dc4ec4b4b80d6) (w 0x2d3633786730db6 0x12925a7c3591245 0x151c5834b51887e 0x2d5626e846096a7))) (q (q (w 0x1b6c337872903d6 0x2cd43364b578f5a 0x1e3c1bd8b570f1e 0x2d521bdc4190ac6) (w 0x2d5e3378729005a 0x13445acc55b15c5 0x2d6e37486e704e6 0xcf45ad8b570cd9)) (q (w 0xdee2b1837b0432 0xd64141802d03d9 0x1c8410f866f0cda 0x1e143b8837b0552) (w 0x255421f895a86f7 0x25544ad8b4b16af 0x24ee59d84671276 0x230a4adc4671695))))))) (q (q (q (q (q (q (w 0x2b445964b4b909e 0x10fc4b24b2d8e6a 0x2cb42b34b5b92da 0x7cc1bd893b06b2) (w 0x1a34347868b00a2 0x23a424484830f1e 0x10dc3398b5686f7 0xfbc19a87350aca)) (q (w 0x8541b7824112a2 0x7cc3c28b3b06f6 0x120c3c7868d0d16 0x1e1626d87ac86f7) (w 0xaf459a8b310e51 0x24ee3c781a5084e 0x2cb610c8b170695 0x1a2c5aecb351685))) (q (q (w 0x1e2a5afc4370d1a 0x2d6c3af89d10b2a 0xf9c1f78b5f16ae 0x1a2c3b88b3b1276) (w 0x24ee241878f0d1e 0x3c23084cd15f5 0x2bee5a1866f005a 0x8ea5abc2f90645)) (q (w 0xe643ab4b5f80d6 0x8641398b2d05fe 0x2d8e17e800e96c3 0x15aa5b2c32513a6) (w 0x844139493b9276 0x23a41bd893a96cf 0x164c3ad8afa86f7 0x164e3ad878b0b2a)))) (q (q (q (w 0x15aa49dc78f16b9 0x24ee49d8afb886e 0x2d7622384411319 0x1a2c49d87f1168d) (w 0xdee1bd84830d1a 0x118249dc1e716ad 0x19cc0108b6989ca 0x1d7c0f08a890cde)) (q (w 0x87c1ac85929513 0x13343ab87a704e2 0x3c230855d05fa 0x1445a1866f005a) (w 0xd6458245938eb6 0x2dae3f88926960b 0x19bc0f087db0b25 0x1e343d645938eb6))) (q (q (w 0x157417e875716db 0x1d6c02881eb001e 0x148c3224b6f8db6 0x2fc0d288e516e3) (w 0x1f6c38f8985132a 0x87c15882a90fe2 0x840158027160a 0x2dbc33984e508c2)) (q (w 0x1ea402885931512 0x1fc44c245938eb6 0x2dbe397830a9513 0x26125b9cb3b0766) (w 0x2dde5b98b758fb6 0x2ddc5bcc7db12c1 0x1dc41bd85930fe2 0x158c474868d0d16))))) (q (q (q (q (w 0x1ccc19a45938906 0x159c39687ac96ef 0x2df6395865e96f7 0x1f6c4ca8b451381) (w 0x1ac2524b7f8906 0x222e44584c89703 0x2dfa5c1c3c904e5 0x9ca1bdc59306f6)) (q (w 0x2d942c9c3d70796 0x77c5b14b6586de 0x247a195c32b064a 0xe5457e4b7f8fb6) (w 0x1cb43d84afd8e9e 0x27325c3c565170b 0x103a5c4c7db0fca 0x1b943374b8b84de))) (q (q (w 0x2e3e1448324971b 0x27b25c8c35916ad 0x27423ffc8010ffe 0x1bc4337480186b2) (w 0x6940cc890c8de3 0x2e5639787c49727 0x1fde3fc87f7000d 0x1f9449b47f9821e)) (q (w 0x2c4a1bdc37b172f 0x164c5c883250052 0x260a589c2f906b2 0x6643204b918fe2) (w 0x2e6e089858e9733 0x2de25cec1090b21 0xf9c4004b9f95e2 0x185432048018212)))) (q (q (q (w 0x2c4e10c8b129743 0x4ea5b2cb65043d 0x27f44964ba3821e 0xe7a1bdc37b174b) (w 0xfac5a54ba785fe 0x1f043e282a50dfe 0x2eae030813c9753 0x2caa5d6c2ed0671)) (q (w 0x20042044b2b839a 0x200630e8b070b22 0x2ab25d7c0550275 0x1a2c028877108fe) (w 0x170c3c54aad8d1a 0x15f4010800e9763 0xc9c132875505fa 0x295c19581d9050a))) (q (q (w 0x2ed62ac800e9767 0x295c193875703be 0x2d943098bb31616 0x170c24884cb099e) (w 0xcac3c58afd0b5a 0x1dc410a821106de 0x295c3af868d0d16 0x1cd419c4afd80a2)) (q (w 0x1f6c3d34b0b8b1e 0x124426787e516cb 0x117c3394bb380a2 0x2ee60078abb176f) (w 0xc645d987570ab2 0x1a3c34587710622 0x9b43f2875f0d1a 0x140c26582a904e2)))))) (q (q (q (q (q (w 0xc460288aad0922 0xc9c5d9c2fd1771 0x124428184cb14ae 0x7ac55d4bb98ebe) (w 0x15645dec00f1777 0x124428184cb0eae 0xc445dc83150ebe 0x1f9413682a9155a)) (q (w 0x144345868f0d1a 0x1cd42c743118ee2 0x1f945b28310862b 0x2ab424884cf04e2) (w 0xdac1f1431180a2 0x16b42aa89fb0f16 0x1443b883110912 0x9b43af87e50d16))) (q (q (w 0xbf4096431184e2 0x138c26885e50eae 0x2a542bc857b0b42 0x1dc424485ad0aaa) (w 0x14452b875f0d1a 0xbf45de4a958432 0x2d963af83250642 0x1ca25d9c3131765)) (q (w 0x7bc2ac857b0cd6 0x2ecc1948bbb001e 0x1a3c3458b650f12 0x2bf452b875f0d1a) (w 0xaa4136863b0fca 0x124428184cb0622 0xc460288aad152a 0x26123c4c42912f1)))) (q (q (q (w 0x1ac09d4a958852 0x1e244008a94955b 0x7ac37a8729057a 0x1f4c3ab8559001e) (w 0xf241ca83911726 0x140c2848b1304e6 0x170c1d084910996 0x1e2c19282890b5a)) (q (w 0x87c1ac82f9160a 0x119c52b8afd0622 0x1a2c028863b0ee2 0x1f94474868d0d1e) (w 0xdec49543118ebe 0x2432188c31106f7 0x1d7402887f113f6 0x1e245558b908f13))) (q (q (w 0x1d5c57587dc8f13 0x1e223eec375060a 0x25c23c4c5550b5a 0x7cc3c48b191676) (w 0xdd456889828f13 0x1e3c3ab8971060a 0x1e2c3c4872f0f1a 0x120c24485ad0aaa)) (q (w 0x1a2c02881f30ee2 0x1d7418887e50d1a 0x2c64563430586f6 0x7cc4748305164e) (w 0x170c559430588ce 0xdd63ae80510922 0x302182c3051249 0x1cbc3d84789813e))))) (q (q (q (q (w 0xc2a4fdc30b1003 0x1e843ab8a9585d6 0x16b45764ab38aae 0x25ca1bac3750906) (w 0xdd2575c3050fb6 0x44c58543758eba 0xbb41d9830a95db 0xc145c48aeb15fb)) (q (w 0xc163f8830516ea 0x302575c2eb0695 0x117c2bb4b0b85c2 0x2dd6035813c9627) (w 0x1e2c1a08ba10b41 0x1a2c3b885ad0aaa 0x694182837b0eba 0x1ec25c4cb6b11d2))) (q (q (w 0x2dac5cb83b30f1a 0xaf457c87289723 0x1e3c0d283b30852 0x1a3c47485031272) (w 0x2caa57ccb970d16 0x1f6c57c4bb380d6 0x251430e894e95f3 0x156418087569773)) (q (w 0x2ef630e86409777 0x2dac1888af91245 0x2e7e5cf895295f3 0x2efe4b18215127d) (w 0x15541a08ba11405 0x280e02884910b5a 0x257c1dc8acb16f1 0x257c3ee895292bf)))) (q (q (q (w 0xdd448481991406 0x15542d6878b1712 0x1f94474868d0922 0xdec57c875d0622) (w 0x1f763b880510d16 0x2562484c61d16f1 0x7cc182895115da 0x120c18888e908ce)) (q (w 0x242432043058fba 0x23a44ac8953034a 0xc141af84830622 0x1dc43ee85c30f16) (w 0xd7e1bd875d0d16 0x2acc5dc8af313d9 0x186c260844f09a2 0x4342ee84d90a2e))) (q (q (w 0x5fc322864100aa 0x1f9c09e813702fa 0xd8c24183110d1a 0xecc47481a5060a) (w 0x170c3c58af916d6 0x1d7434587710fba 0x2dfa0bec35f06f6 0x244c3ab8545160e)) (q (w 0x119c1ba817d1722 0xc1419e84830d1a 0x1f742e1878b15f2 0xdec3ae868b0ee2) (w 0x2f20becb9706be 0x5ac209430580fa 0xd7e08481548623 0x1e2a1bac7e51341)))))))) (q (q (q (q (q (q (q (w 0x30a1bdc5c70eba 0x18342bc468d8112 0x1f9e56589388fbb 0x2e5c5b589098766) (w 0x257e56e892692a7 0xa944f6cb4b0dfd 0xde41bd4a0389ea 0x2bce2aa85a09567)) (q (w 0xe6e1ce839b0ead 0x22a21cec5cd0f15 0x18a4509c4c91426 0xc1604d830495f3) (w 0x10a25bfc39307bd 0xefc4864b89858e 0x254e3ed89529723 0x2f061b8875f0f15))) (q (q (w 0x1a2c3b885bb1246 0x25625e1c95302fa 0x2b341b88377173e 0x254c0be813303e6) (w 0x2d4c5bc43779786 0xddc1bd895708ce 0x25643b8868b02fa 0x2a224a9c9531786)) (q (w 0x255e2338547160e 0x2b1a4acc3d11705 0x2b4c3ed8bc312ae 0x1dc4345837706f6) (w 0x2bc4564495782fa 0x2a260f9821912ce 0x24440cf8bbd1591 0x265c4ab8a890b26)))) (q (q (q (w 0x254c1bb837b1786 0x255e0be87710d16 0x87c0f282a916c9 0xc9417e82f9001e) (w 0xcae3af832b0642 0x1f6c4968b531271 0x140c195895708ce 0x2f042e684910996)) (q (w 0x254c0be8a011786 0x1a2c34787a906ee 0x5f65cb877100a2 0xf92195c2e70d19) (w 0x26e21bbc3e104de 0x15ea1f0c17d0fde 0x1f6c1f043e58aaa 0xc34399866087c3))) (q (q (w 0x1a363ae8bb08d17 0x254e3ae85ad0f15 0x1e2a4abc2b10165 0x1cc43414a898da6) (w 0x9bc2094ac78b1e 0x194434b4ac984da 0x9ca569c7710d6a 0x4ba5a9c401080a)) (q (w 0x9ca5b2c00b0012 0x18b42ce4b798e22 0x4a42ae85a29707 0x286c2b44b9f8f02) (w 0x4a40074a1b887e 0x225446488749763 0xbec0f7832290eb 0x1441a64bc384de))))) (q (q (q (q (w 0x1bec40f4bc5809e 0x1cc43434bc78df2 0x2f2e29e84c09793 0x1e2a5e6c6510d25) (w 0x10c0ae4bcf8d82 0x57c00f832697a3 0x48c1114bd381ea 0x2f561a4834b0552)) (q (w 0x1a6a5ebc08515bd 0x27525ecc6f708ce 0x4241a64bdb87ce 0x740ac4bdd83e6) (w 0x1d6c3c54bdf82ba 0x2f8e3b886b517c3 0xd225f2c0f10641 0x2f242c74be78432))) (q (q (w 0x2fae233868697d3 0x2fb63bd84070691 0xc825f7c5a915e5 0x263a5f8c01d003e) (w 0x5725f9c6b10d4e 0x11b42c74bf58b6a 0x29b61558a6c97ef 0x15ea5fcc0450d2d)) (q (w 0x1d4c1914bfb81f2 0x1d4c1934bfd8e7a 0x15545fd4bff8e7a 0x13ac0544c018ed6) (w 0x202640480069807 0x1a5a602c62b0b3d 0x19443598c078efa 0x302e03484a89813)))) (q (q (q (w 0x1a22606c21d0699 0xe442094c0f88da 0x29de2068a769823 0x304e3b481eb064d) (w 0xbe44e882af0699 0x305e3268684982b 0x27425f3c77f17cd 0x30546084c198efe)) (q (w 0x2e3c1934c1b93a2 0x2c0048130971f 0x307e1ca8756983b 0x642610ca7713a1) (w 0x19343434c23804a 0x1eda613c46d184b 0x306c1924c298f1a 0x1dec6104c1b85f2))) (q (q (w 0x15ec22a81ee9843 0x1af425f4c2b864e 0x1e343ab4c2d8a7a 0x30c63008578985f) (w 0x30ce37384510cd9 0x15ea61ac6510d21 0x1e3c3e14c378042 0x25c41dc890a9873)) (q (w 0x27141dc89189877 0x264c1dc890e987b 0x13245808876987f 0xbf40984b018896) (w 0xa2c0f74c4185f2 0x9c4ef4c43804a 0x126024895693bf 0x2c122d2c5b10b49)))))) (q (q (q (q (q (w 0x1dcc4a949578ebe 0x2c162d78c0092a7 0x2a7a4f2c0f113c9 0x1ec5464a9f86d2) (w 0x2a661b38a98951b 0x1bc2570c76715c1 0x6b418246f18ec2 0x2ede3b38bb6860b)) (q (w 0x309a5fdc76b17f5 0x1dfc5964c018d42 0x13ee31184fa965b 0x1a5b0c77f16c1) (w 0x1fec0034805900a 0x1e40180068ff7 0x9aa401c84504d5 0x212c1354845908e))) (q (q (w 0x211e42e82f684d7 0x132217bc85f05ed 0x2224264484b910e 0x217e44684c890bb) (w 0x1322443c88f0991 0x22842a944c99122 0x223645185529113 0x154a447c8a50aa5)) (q (w 0x22bc3274553913e 0x193e458864e9123 0x205a434c8c710d1 0x231c41d4817918e) (w 0x21f6463887c9077 0x22e244fc8c7114d 0x231c40148a1918e 0x212e463884a9007)))) (q (q (q (w 0x204a2a9c8c70aa5 0x232443148139192 0x1fee46487fa90c7 0x2172422c8c91089) (w 0x231441a485d9192 0x20fe462883e906b 0x220243bc8c510ed 0x23144234881918a)) (q (w 0x22264628888908f 0x215a448c8c51121 0x22fc44c4857917e 0x1e45f80069133) (w 0x217a135c8bf04d5 0x22b4408485f917e 0x20be456882e9023 0x220a43cc8ad10f1))) (q (q (w 0x22b444d4883915a 0x228e45688aa9137 0x221a402c8ad1009 0x21c44374887915a) (w 0x20e6438883890df 0x210a413c871104d 0x21c440a484390e2 0x20c64388830902b)) (q (w 0xd1a42dc87110b5 0x244f84871965a 0x1a2e0e6868a914b 0x2472453c457001d) (w 0x2632455c3b10766 0x2cf2456c6b10d5a 0x72c457c2f105de 0x1302458c30f0616))))) (q (q (q (q (w 0x14f445cc6c908aa 0x14f422c84c0917f 0x1dfc34b48c58d92 0x7c2464c215118f) (w 0x1b1454682610506 0xf8c19249f1842e 0x2cb63a787a3171e 0x309e0f082fd064d)) (q (w 0x3a622ca7714b9 0x1b5c25f4c4781ee 0x136c40f4c498a7a 0x1984331827b1897) (w 0x2554236895c989b 0x153c2378b3e989f 0x2652628c58d0b22 0x3a629c9c1087e))) (q (q (w 0x77c1934c558246 0x31663b282f918af 0x316e4ca86ab1381 0x317649886ab1251) (w 0x317e4b686ab12c9 0x2ea596c73b1659 0xc8a630c2ab056a 0x2f0c17d8c638052)) (q (w 0xc8462181909787 0x198439587ac98cb 0x152c2a48af698cf 0x31ae0e1866298d3) (w 0x169a636c05718d1 0x2a2c1854c6f8c2a 0x7e40ff8b3c98e3 0x31d60f9823498e7)))) (q (q (q (w 0xbe45ab83490386 0xbec5e1832498ef 0xb7416982729787 0x8f402a80c485a7) (w 0x31e611381c31886 0x10d263dc10b167d 0x7244264c7d87ce 0xfd419983f3046a)) (q (w 0x2a0630c8a8098ff 0x5923ddc7bb0e6d 0x8bc19d41658192 0x7f460b4c818272) (w 0x4ec199823a9907 0x321e16988d0990b 0x2f0e2188bc305a5 0x15c085880518fd))) (q (q (w 0x31fe642813700be 0x322608e80071039 0x4f42b3805f18d9 0x23440d9890a98db) (w 0x1e041a98c769917 0x323626d856a98ef 0x2022647c10b026d 0xcda648c05f00ae)) (q (w 0x213c40482f30216 0x73c0e481fb03ea 0xcda649c23d0476 0x325e0858c9585ea) (w 0x324664b8c911925 0x2492649c1f51091 0x18643204c9986a6 0x8d45ee81369937))))))) (q (q (q (q (q (q (w 0xfe413483fc97bb 0x2494203893887f3 0x32761a98b5687fb 0x219a64fc735066d) (w 0x328e1e38ca184d6 0x2a2652c28303dd 0x70c5ee4ca789ce 0x1e0417c835316ae)) (q (w 0x32143ff884897bb 0xed421383e907da 0x328a3ffcc8f0852 0x7f43434c858502) (w 0x32ae07f85789953 0x1342656c47d13cd 0x18245144caf8bf2 0x32ce08085789963))) (q (q (w 0x12a265ac72f0669 0xce265bc06b087e 0x1f644934cb983f6 0x66448247d99272) (w 0x134429580c49977 0xd2a65ec09b0102 0x6cc4674cbf86a6 0x31ee0878c7a9983)) (q (w 0xcbc09c4cc38672 0x330e11c81cf1986 0xf0a662c12b001d 0xe2c663c80310c2) (w 0x1ec41c38cc69993 0xcd2640cc811672 0x8c411488491986 0x1cbc39587930cc2)))) (q (q (q (w 0xfec135886c9987 0x1eb2665c38707f7 0x118a664c7b31992 0x15f4666c4e7004e) (w 0x333e3b580ff0322 0x3fc668c5ab0af1 0x1dac486897519a7 0x1e4457c4cd58aaa)) (q (w 0x1ec266bcacb0f62 0x336e1d68cd98f26 0x1f4a66ec805106d 0x1dac5044cdf8ef2) (w 0x2ec60958bb09413 0x338614c829b0f85 0x338e14c829b0f8d 0x694672c7eb124d))) (q (q (w 0x212c2a4856699cf 0x135c27986e31166 0x24da674c6450c82 0x9ec6748ceb99ce) (w 0x33b642e889499d3 0xe02677c0650279 0x33c6190832905f2 0x31b2679cced0a49)) (q (w 0x339c322864109e6 0x24dc6748b11088a 0x33a62a48b2e98db 0x25dc5c9860d19a9) (w 0x125c3f581a50332 0xf6c6674cd5926e 0x25dc5c985550c1a 0x33d60d281930fd6))))) (q (q (q (q (w 0x338267bc1c30471 0x32d614c8297196a 0xb2c67cc80310a1 0x335467a893699f7) (w 0xfcc19a4c6d98da 0x1df4241859c99ab 0x1994118813c99eb 0x134267ec4d509ae)) (q (w 0xbcc66a4cff88fa 0xbe41a9832499ab 0x15542d585a09a03 0x125c67e8cf29a07) (w 0x33f6279861919de 0x18a2682c7d51271 0x3412683c7fb1152 0x31b4320864519fa))) (q (q (w 0x34265ba892899fb 0x3422685c4430ff5 0x1a1a636cc6d19fa 0x28245d84cfd8e66) (w 0x34362aa85ab1a06 0x1322636cc6d126d 0x9e436e82cb10b6 0x186430f87ad19c2)) (q (w 0x10d242dc78f1596 0x32661fe83d31932 0x6940c98cbb124e 0xa6414b833a9a1f) (w 0xa5c1654c819902 0x19743fd823910a6 0x42c087856b088e 0x2dec13d8c81026a)))) (q (q (q (w 0xc1c42d8c819a1e 0x68c0d28199057a 0x43c00c8b3e9a23 0x26432b8659026a) (w 0xe244098737066e 0x33ec64b885310aa 0x6613d8ccb0596 0x43c00381cf0471)) (q (w 0x325c19d8867026a 0x9a414c82970786 0x335c3c885d90032 0x26613d86dd15f2) (w 0x8a432bc2990669 0x319c13c872f1986 0x154a32cc7b30f5a 0x1ec400c8ccb192e))) (q (q (w 0xb2c67d88510f26 0x21922a9c6dd04f6 0x1ec40e783c3167e 0x4d4087872f0472) (w 0xa5c64b833b066a 0x154c661c2690532 0x196413d8099098e 0x68c688885b1a1e)) (q (w 0xaf41838199034a 0x216c1d3881e8133 0x13cc565827919c2 0x1eb436e86190c8a) (w 0x1eca32cccef0f1e 0x344636f885b84f2 0x344e36e84451621 0x149268ac3a719b1)))))) (q (q (q (q (q (w 0x1eb436e8d1796ea 0x33ec42c87931136 0x19142798d110596 0x259468189669a33) (w 0x25c0bd83c29a37 0x149444a881310c6 0x4f4409c06b00be 0xc1c57c8cd70bba)) (q (w 0x1eb268ec64509e6 0x2df636e84d516fa 0x344468c82691a39 0x346604c864516fa) (w 0x13cc426889b1a2d 0x345e68a864516fa 0x345a43ac8750a49 0x2646888d19057e))) (q (q (w 0x346668189289a2f 0x26432c8cef1a2d 0xe1c67d409998da 0x196656589d519c6) (w 0x66415e83071901 0x154a640c1a3034a 0x216444d8525098e 0x154e68882cb1992)) (q (w 0x198a661cd111985 0xcd411481fb1a16 0x217466587310aa2 0xbcc28c87b10032) (w 0x33ec2a988530f26 0x344466182cb1992 0x2df40d181a50332 0x68c32c8c811a1e)))) (q (q (q (w 0x264320863f034a 0xaf41838c6d1a22 0x26601d86868033 0x154e14d8297182d) (w 0x198232cc05f0279 0x11146344c6d8c9a 0x1a0a640c5670ad6 0x2472661c4f709fa)) (q (w 0x262685c3d507a6 0x326465d40998072 0x2cfc42a4d118326 0x345e3f5893690ab) (w 0xcd268ec4d50891 0x120c6034d1f87ce 0x301e4ca89c70d7a 0x1492690c64d0cbd))) (q (q (w 0x258a691c4c7098a 0xd4c4934d258fd6 0x349e17c87810692 0x1f12668c55519a1) (w 0x2612694c3eb0f2e 0x1f844e64d2b8fd6 0x26823ecc7d91306 0x1dac6684d2d8ed6)) (q (w 0x1a42668c9931342 0x1c0c35e8d2f8906 0x34ce32680989a63 0x12ea69ac5550af9) (w 0x239435e84830a82 0x109269bc995138e 0x1ac2534d398742 0x190c27a87c09a77))))) (q (q (q (q (w 0x9e43d74d3d8c3e 0xfac2124d3f8dbe 0x1dac2aa8cd29a83 0x32fe17c8cbe99a7) (w 0x24426a1c519094d 0x26726a2c90f1a06 0x8742cf898f0b56 0xb40074d4780a2)) (q (w 0x24ac66989049a93 0x35360358d4b9252 0x2c0e36f8b031a7d 0x24c269fc0571745) (w 0x9ec42d40198032 0x3fc24185d490b7 0x1d3467889ff0b4e 0x1f4a6a7c7790e76))) (q (q (w 0x88c6a78d518e06 0x351417c83511a8e 0x33c26a2c7791a36 0x247c4d1876b01fe) (w 0x73c02f823c9a8f 0x268468689929a9f 0x16ac5114d0d8f02 0x334c4ca4d538aaa)) (q (w 0x4f26aac91f1346 0x1d946964d4d9a9a 0x355e3c08cbe9a5b 0x35663bc87030d31) (w 0x33426adc61513a9 0x1fac4c94cd18fd6 0x357e68b89269abb 0x24aa16ac2d504e5)))) (q (q (q (w 0x6944934d618ed6 0x35961f387c49ac7 0xbe41a880510b4d 0x3c3ff89650f02) (w 0x24a23ffc42707ce 0x359e2aa85790b56 0x1ffc00785ab1459 0x40407681370212)) (q (w 0x155432086151ace 0x18542cf47ff924e 0x121409b86410212 0x1ffc4954a2d801e) (w 0x1ffe00c8d4d16ea 0x305c6aa8d511339 0x211415283f1053a 0x18542798525112a))) (q (q (w 0x191432083e716fa 0x4f40358065084e 0x10a41dc83b7074e 0x1cec3b58d2d12ee) (w 0x1ffe00c87ff0e72 0x42c4b987791a35 0x185442e87fb0c32 0x225409b8d1b8212)) (q (w 0x13cc02b80650a4a 0x4f4696c6450c82 0x35563228d4f16fa 0x3b46ae85ab1459) (w 0x2f746aa8cd10202 0x34b43c08d18945b 0x4dc0bf810909b2 0x190430a86451a9e))))))))) (q (q (q (q (q (q (q (q (w 0x5fe09e8a2d0742 0x335c11d83c11925 0x2cfc44b852500ca 0x19042798d3f191e) (w 0x24aa44bccdb0c8a 0x1ffc6a68b7502fe 0x32020bfcd610032 0x13cc32c813d00ae)) (q (w 0x135426b8b108fff 0x19143ff8640945b 0x1ec20bfc17f0fff 0x211464887991996) (w 0x11ec43f888510ba 0x1b7425284a90a32 0x7d40fd8cc90cba 0x8ec0d2819903fa))) (q (q (w 0x11ee035823d0392 0x349c3ccc2e911a1 0x32ec64c8b1187fa 0x6940c9830708f6) (w 0x1ac11d81f30346 0x1bfc1c38b4a9923 0x1f043e282a50d02 0x1294254863d0a32)) (q (w 0x2b2c3c787ad0cba 0x8f40e4823b1922 0x15546674c9180d6 0x1bfa649c9a1123a) (w 0x1fac6494cd1917a 0x32440c981991a16 0x358c0cc8d4b092e 0x1f12649c01902fe)))) (q (q (q (w 0x349c6434d198c3e 0xcdc68c8d0f07fa 0xf0c0f98385070e 0xa0432e8865046a) (w 0x152c3d687b1167e 0x159c2b587350e5a 0xc1c02b81351902 0x353c0d181a50332)) (q (w 0x349e32e856a90cb 0x72411d81f51992 0x2c446874cc9847a 0x1eb2588c1a3034a) (w 0x3324588878f1a4e 0x219411e823b03e6 0x33ac0d28199060e 0x640bf8c931ac6))) (q (q (w 0x324e084813682ff 0x8d40e18d471a8a 0xfc41f6829d182e 0xf9c4228295054a) (w 0x109c68a83a1076e 0x89c31d81330852 0x6449386410c2a 0x13cc5be8525112a)) (q (w 0x10a2687c6450c82 0x17744094d2d8772 0x34b466b885d0782 0x641838d0f19b6) (w 0x2df40328525112a 0x1ac322864109e6 0x135443a4813827a 0xa7464248759a3a))))) (q (q (q (q (w 0x32161c382350cca 0x348c31483f11945 0x2184433889f1132 0x13cc64281c9078e) (w 0x205444e43c7870e 0x25e26c80970a4a 0x17740b480071049 0x4dc04b817b0192)) (q (w 0x19443a83c7076a 0x109c1c3813d00ae 0x13cc6a783070852 0x6449386450c82) (w 0x18a204bcb751026 0x32656587b10f22 0x9a41c38c970415 0x1b7c32683c30ff6))) (q (q (w 0x353c11a8c670cc6 0x322c64c417b90c6 0x186419d890b190e 0x2f721e3c85d1a36) (w 0xe1c1e344d99ac2 0x72411583c3070a 0x10646a7830702f6 0x5ee431806500ae)) (q (w 0x301c35e84831ab1 0x192c494896f0f86 0x7e415081f50f56 0x319c33181f3053a) (w 0x326c42e43c3846a 0x1914279889707f2 0x326c42543c78c82 0x30941e382a70dfa)))) (q (q (q (w 0xf0442283c30456 0xe8426c817b19b6 0x228405584770192 0x205c41d887d113e) (w 0x149444a889310d2 0x353c02b806510ea 0x2df420c864109e6 0x1f62055c13d0c8a)) (q (w 0x149444a885d0c32 0x31fc68340c989e6 0x8ac19c83350216 0x135c32f86650e66) (w 0x21d402b80c9098a 0x3266a784f300ca 0x5ee26c8419124a 0xf5468680c912e1))) (q (q (w 0x32620c861502f6 0x4f20bdc7970f85 0x191432080ab0192 0x25e00c809716ea) (w 0x198a055ccad09a1 0x138c30940c98c96 0x1ffc04b43c38af6 0xf1e16b8272812f)) (q (w 0x31da1fccd63012d 0xff41e987991ac2 0x13660d18cbb1a22 0x247a2eec7e11271) (w 0x16ac05546298fc2 0x182c49c85551252 0x11ec49589050bf6 0x2ae0cc830709b2)))))) (q (q (q (q (q (w 0x332411d81f31621 0x5fc18380ab10ca 0xfe404b81a50332 0x25c0d287d90032) (w 0x134405780c28157 0xca417e800f00ea 0x2f0c2a08cbd18f2 0x182c1138929119e)) (q (w 0x24143b580ff0bf6 0x2be0d181990326 0x11ee1d08acb1a15 0x24ac4328d270479) (w 0x2bc675878f0f5a 0x345a057c19908f6 0xfe405580af1922 0x24c400c817f012e))) (q (q (w 0x135426b89d88033 0x221c45a86e0812f 0x2aa057c2810157 0x230c37f417f89ae) (w 0x11ee356893087f3 0x6226cc4d7103d 0x1c0c349401988f6 0xe9c6a046fd8d7a)) (q (w 0xafc162884c8f33 0x1ffe1f884268f57 0x204e38382190d25 0x6649a80191259) (w 0x1a421ffc86d07fd 0x120c38185a70ea2 0xe8456548158d7a 0x20961f68426902f)))) (q (q (q (w 0x207c41dc6dd0f59 0x186421382bf058a 0x34541f7878f0c3e 0x21963a587d290c7) (w 0xbf40768b8f1855 0x168a433ca090ed6 0x21b63c084850256 0x134429a844f0971)) (q (w 0x16742d186310082 0x12142aa8779195a 0x21f62aa85a690eb 0x3222449c3b51099) (w 0x34a440f48978076 0x22762a485649133 0xcda3cfc79f0f6d 0x110c252489f95de))) (q (q (w 0x2c46326866295df 0x1dac1e980ff1a01 0x2f760fe82389787 0x1a1a603c8c10dfd) (w 0x19343518c8309f2 0x15142b24c2b83fa 0x16ac2aa8cf498ef 0x31fe09685a698f3)) (q (w 0x321608484670b3d 0x12fa643c70509a1 0x220c4264c8b8906 0x14a429a84d09923) (w 0x15ec27184629933 0x2c0768cbb8af2 0x33262798640997b 0x1a6266bc3ef13a9))))) (q (q (q (q (w 0x10dc2524ceb8e0e 0x15e4549857a99eb 0x34061dc87b09527 0x341e30f8619110d) (w 0x218c3e24d0b8f8a 0x2092431c3ef0f1e 0x18644454825857e 0x14643214d0d8c3e)) (q (w 0x344637b87c69a1f 0x24e268dc2f30669 0x14743224d1d8fb6 0x34b63978ad09a47) (w 0x19126a0c50b0fa5 0xb7c16a45218a42 0xb7e29188d685ab 0x351608484670b4d))) (q (q (w 0x351e2d387510d2d 0x358a6a5c3a1170d 0x342400c8d4d8fe2 0x24dc43189389aab) (w 0x218e49887e50fb6 0x2492680c78f1a01 0x218e1ac892710c6 0x6216bc2d70181)) (q (w 0x1554504486390c6 0x35863c887ac9ab3 0x12f26b3c4830b3d 0x227a6b4ca6b08ca) (w 0xacc10f489f87de 0x12fa6b5c6970d22 0x12da6b6c0750a82 0x12da6b7c4bf0042)))) (q (q (q (w 0x3b42bd4d7188ca 0x318e63183249ae7 0x2a226bac1fd0469 0x16dc3b9875f10c6) (w 0x12e2431c0191aaa 0x4ac2cf4d558082 0x15740074d77890a 0x35ee3c787c09af3)) (q (w 0x353400c87f110c5 0x2840c840198032 0x6600c892c90c7 0x353607f85930649) (w 0x35f662187550651 0x146425184f70c85 0x154e2a984269aff 0x360621d86dd0cbd))) (q (q (w 0x11da661ccc30c85 0x21e445a4d83807a 0x361e370844b1b0b 0x276636e844513b1) (w 0xcd2664ccc90c89 0xce26c4c3ed0406 0x201463d8d8b840a 0x1a0a6c6c84d1092)) (q (w 0x330c6c7c4f509e2 0x364645d87009987 0x16726c9c6db0f65 0x1de46984d958c62) (w 0x365e223856a9a63 0x1a441f0c3e10d25 0x1eba6ccc76f0f72 0x17d42684d9b8766))))))) (q (q (q (q (q (q (w 0x1f2451b4d9d8bfe 0x200c45986e08f93 0x68c2918642946f 0x368608b82089b3f) (w 0x10926d1c19f0c81 0x143424a4da587de 0x104413884149b4f 0x105628484948823)) (q (w 0x3a6d4c75d0af5 0x3d40af4dab80f2 0x1dfc6064dad810a 0x36be0938158981b) (w 0x168c31680450925 0x10c5fc4db18b42 0xd34021815a97f3 0x36d609385a09b67))) (q (q (w 0x144159868f0445 0x36de03e815e8567 0x168a6dcc6bb0f15 0x124a6ddc1271506) (w 0x36fe2d08dbd8a12 0x1dcc2ae8dc18b46 0x2504352894a9b87 0x564020815e9283)) (q (w 0x1fdc439844a9b8b 0x21ce5c781ee8897 0x155c2be4dc7864e 0x372e3b583249b93) (w 0x7cc5e4cbc9139d 0x27ac1f38109068e 0x373623686a513aa 0x373e37481e70cdd)))) (q (q (q (w 0x3746348817d0d25 0x273a6e9c6510cdd 0x19445a14dd58a8e 0x15542d14b438d6a) (w 0x376602682229baf 0x1dc435a86511ba1 0x43408888089bb7 0x222c2648c511bbb)) (q (w 0x13ee27d85009bbf 0x15d2280c8351115 0x16dc3c54de18aaa 0x16dc5e74de38d9a) (w 0x16f422a8574979f 0x379e2d48a5a9bcb 0x24ea6f4c2a90445 0x4ac6eb493b87ae))) (q (q (w 0x37b630b86409bd7 0x37be1db885b0851 0x1d5a6f8c5d90acd 0x37d63ad8df38ca2) (w 0x37de2ba802b0af1 0x35226fcc1990279 0x37ee190832505fa 0x4da6fec199026d)) (q (w 0x37ec2be4dff834a 0x380e30e8da29c03 0x15da702c5c11421 0x2312703c0fd08ae) (w 0x1ddc6a848c5810a 0x382623f86909aa3 0x34ba705c7770e1e 0x1da46134e0d8efa))))) (q (q (q (q (w 0x383e3be85a2984f 0x56a708c28d03d9 0x1df45114e13811e 0x7841b383209447) (w 0x385e22a857a9c2b 0x3866241853d1add 0x386e3b1860d0f6d 0x30c26b8cd6f1ae1)) (q (w 0x6c0ab4e1d8ec6 0x168a00dc0ef0322 0x168270fc5a10a12 0x15ea710c7730b5a) (w 0x15e2711c57909c6 0x12244f343c38786 0x3896163842693cf 0x15da713c6f70d05))) (q (q (w 0x13c2d04e298bfe 0x122c2cf4e2b8b3a 0x15542d68e2a9c5b 0x156c2684e2f8ee6) (w 0x29ac2d1859f0a0a 0x1343b985b7097e 0x1342d14e318086 0x38d63818d989c67)) (q (w 0x2bc271bc4550cd9 0x187466b4af183fa 0x1dc1b982629c73 0x1d543da83249c77) (w 0x171407c8bfb0aee 0x38fe1d8830a9c7b 0x32c270bc7671c2d 0x15542d58cb18ec6)))) (q (q (q (w 0x1d8c07987dc9c83 0x390e2aa85af0fbb 0x1302722c3bf0615 0x12145354e478a52) (w 0x39260c9864094d7 0x1922725c1970849 0xbb472245398a72 0x3e422a85769c8b)) (q (w 0xbf42ae80e09c9b 0x892727c12101ca 0x3946132826105a2 0x38b2729c5590af1) (w 0x39563168e2d824a 0x55a72bc5591c2d 0xfbc2114e5980aa 0x1df424186989cb7))) (q (q (w 0x397e1f783369cbb 0x1e2a730c55b1c55 0x15745114e638d86 0x35ac71886969ccb) (w 0x38c636084830ee6 0x2840624e678ca2 0x622735c53b1cd3 0x19443364e6d8136)) (q (w 0x115425b4e6f88aa 0x39c623e85290d92 0x12fa739c1c30ce1 0x67c2124e7588fe) (w 0x1e428284b89cef 0x167273cc1250b3e 0x184c26785e10926 0x17147264e7b9c46)))))) (q (q (q (q (q (w 0x3e42d78a5a9c9b 0x378622a8de094b7 0x168273ec36517c1 0x3a0630a8e7f8ab6) (w 0x19b2741c7510cd9 0x1cfc3a886731c22 0x3a160738e569c23 0x48c743c07902b9)) (q (w 0x36ce0918db29d13 0xd42745c6e90ce1 0xa843804e8d8f02 0x3a4604784c09d1f) (w 0xc9a749c2150699 0x56a74ac0f90ed6 0x36ea74bc0210056 0x3a663c08043008a))) (q (q (w 0xdea74dc4cd0c6d 0x2bca74ec77506ca 0x1c5c3374af38f02 0xbe43b483269d3f) (w 0x78407283269d43 0xa2c0f64ea38ed2 0x157c0b680e09d4b 0x3aa6374866e9d4f)) (q (w 0x3a82755c3550649 0x1092756c35503c2 0x20425c4eaf8766 0x3ace4fb83389d63) (w 0x167c2d0848f1af1 0x16ec73e4d798efa 0xc8a73ec7810d8e 0x290a75ac1e105f6)))) (q (q (q (w 0xb441314a43859a 0x1dfc1a44eb78422 0x142c02284949d73 0x1a4275dc4b70982) (w 0x1df42484ebd8eee 0x354a75fc6930d2a 0x1dfc58a4d538efa 0x1c0c3bb8698962b)) (q (w 0xfcc1fa881e9d83 0x1a1c15082069d87 0x19444644ec58d06 0xd6407f83269d8f) (w 0x233a764c75d05f2 0x6944744ecb834e 0x9cc1e7879e9d9b 0x1564076880a9d9f))) (q (q (w 0x22be457830a9da3 0x36526f0c7671bc1 0x2aaa6cac7790ab6 0xef43d84ed38f1e) (w 0x23c2e2815e9dab 0x56404585ce9daf 0x16d42cf4ed982aa 0x1ae47634edb824e)) (q (w 0x28a62ff8a289d8f 0x20d408b8cb903a9 0x3b764268849100a 0xc2476fc27f0f65) (w 0x9c41ef4ee1877a 0x187454d43df84da 0x151c5fb4a9b87de 0x3b962e38bfa9dc7))))) (q (q (q (q (w 0x1dac07c88170649 0x1dac0808c569dcf 0x29460958a5098af 0x3b6a6acc5ab1ab1) (w 0x741304ee98c5e 0x17145044eeb83be 0x2f3610c8bcc9ddb 0x1632777c4831811)) (q (w 0x19446984ef1944a 0x3bd674c815c9de7 0x3bde3b2860114b5 0x385a77cc755064d) (w 0x34ba77dc5550b56 0x136c2514d2f8ca2 0x3bfe0ec825c9dfb 0x3c061bd87491d29))) (q (q (w 0x3c0e3c7861d0f81 0x3b5a675c21119d5 0x219a782c1b901f2 0xf2475a48678ab2) (w 0x4f2783c3670ed2 0x142c2484f09832a 0x1d9c22a857c9e17 0x1dc435d837a9e1b)) (q (w 0x18742368b249e1f 0x3c460478156964b 0x2f32789c61d1635 0x145c3214bcd8efe) (w 0x38d635d8e349e2b 0x1182732c1211cc9 0x16e45114f17805a 0x1d8c2d48c309e33)))) (q (q (q (w 0x1d9c6664c318aaa 0x180c3b385789e37 0x57421583469e3b 0x38862aa8e209e3f) (w 0x3a126f0c5ab1bc1 0x1dac52d4e858b8a 0x39962dc8e6494b7 0x316245fc5bd117d)) (q (w 0x1a7c6124c5986aa 0x3c8634f8c16984b 0x3742791c69f1a65 0x1dc45e74dd18ee2) (w 0x24ee3b4893a979f 0x37d26f2c7671bc9 0x1e046f54df58ee2 0x23162e588c49bd7))) (q (q (w 0x2942659c76b1965 0x1afc75b4a518f02 0x39c62d58e709d6f 0x3a8a75ac7691d69) (w 0xdc47804ea386da 0x33ae35f8cea9e03 0x20523cdc79b1659 0x1dac65e48158ef2)) (q (w 0x32f63c08dba965b 0x27c26ddc00d1b85 0x1abc65b49f18012 0x21d62d58874996f) (w 0x38026a6c76b1a99 0x1dac71e4dc38ed6 0x2c0e13b8b029c03 0x1a5634a87450d31)))))))) (q (q (q (q (q (q (q (w 0x320a34cc2fd1d45 0x15645964c838d46 0x27c603d89f0965b 0x38f625e802b1ad1) (w 0x3a8e35386ad1375 0x237646e869f11bd 0x183a792c1cd1491 0x2fcc4a0460f8c9a)) (q (w 0x202432787369283 0x11bc2368115065e 0x11042c5858d13aa 0x151c2b28547087e) (w 0x3c9e0e9830c865f 0x3ca60ff80570471 0x22d2795c1fd0671 0x151c5974f2d9136))) (q (q (w 0x18263048cae9e5f 0x44c657c06b0271 0x3cce2718f169e63 0x3cd62a7810d0b1d) (w 0x21541644f3788da 0xe1c1c483349e73 0xa645bb86849e77 0x19a42314b778536)) (q (w 0x3a79ece23005a 0x11b43414f3f80ee 0x4e27a1c64d1e83 0x1dec3ab4f458226) (w 0x3d2639885669e8f 0x41a7a5c10d0b19 0x2bda7a6c00d0012 0x22a43134f4f88e6)))) (q (q (q (w 0x12b42bc4f5190ba 0xce2256ca570afa 0x15927a9c11505ea 0x9dc0eb4f558f0a) (w 0x3d6641981d69eaf 0x5626dbc0f51b6d 0x3aca7adc12101ca 0x21cc74a4f5d8226)) (q (w 0x57a439c0f90ed6 0x39ea7afc5c10372 0x307412d89590422 0x57c6fb815b085a) (w 0x1d2404180090ed6 0xc841e983d505f2 0x1d5477680f903be 0xc8273dc36918ae))) (q (q (w 0xda407c81df085e 0x148c0ce86449ec3 0x315c17c8c1c9ec7 0x39ec2d78f6102aa) (w 0x39ee1b480f90106 0x24e27b0c2e504b5 0x1f9a7b2c92d0c3a 0x3d9e49b83a10fc2)) (q (w 0x275449b4f6987aa 0x1f847b287eb1272 0xb9421a83e70b5e 0x1f847b28e4906d2) (w 0x19027b4cf690b5e 0x83c12d4f6b9eca 0x3da67b4892e9edb 0x38ee73d8e3b001d))))) (q (q (q (q (w 0x946216825102bd 0x98c71d808f1659 0xda47b4825103c2 0x3db4139425181f2) (w 0xbf400780771486 0xc8419383d10792 0x39ec1b480f90ed6 0x10be217815e885b)) (q (w 0xda407c842d0486 0x2c146204e3b9ed2 0x13471d83251bf6 0x3e43b5824302b6) (w 0x31062168f6906d2 0x3c2318077154d 0x1d5417e8e230af6 0xda407c876b064a))) (q (q (w 0x10b40f08f691cf6 0x95c2174e3b9882 0x10b46208e3b04a2 0x9467b4836901f2) (w 0x95e467819d1209 0x10b63bb8b790d35 0x3aaa217c5d91119 0xedc3d8488d85f2)) (q (w 0xcd401c811a96f3 0x309c5964c41866e 0x1442cf4e3b81da 0x1142cf4e7b809a) (w 0x115c7584eab8082 0x1e5431087c09d63 0x3db64fa87c29ed3 0x3dbe3108623103d)))) (q (q (q (w 0xc2a7b8c6ab0945 0x1d442be4f7385de 0x178431a4f758e7a 0x3dde72189188c6b) (w 0x25ba7bcc1090b19 0x18da7bdc96d0d3e 0x1adc6974f7d8bc2 0x3dfe4f7834c9a5f)) (q (w 0x194410a86b90d25 0x264c29188e29f03 0x1ca428980be9f07 0x1ca2376c6ed0516) (w 0xa0c3944f858e2a 0x1fdc4064283851a 0x33740ea4f8780de 0x212441f820699bb))) (q (q (w 0x3e2630e87c6840f 0x1dbe3b78771138d 0x109421483e90f55 0xc8c5f88b629f17) (w 0xce4399868496c7 0x1e0409485a09f1b 0x7341864f8f8aba 0x98c00f825c9f23)) (q (w 0x3e560ca89049f27 0x30525b3cb670d29 0x3aac0ab4f9786ae 0xd741a54f99824a) (w 0x3e6e3aa8747024e 0x19c2579c12715e5 0xda46d641e983d2 0x188c234858a9f3b)))))) (q (q (q (q (q (w 0xffe13583fe9f3f 0x1a5a7d0c35516ad 0x3e8e3be8217091e 0x1bfa7d2c5b91581) (w 0xd5c6094fa78536 0x29dc3e94fa981ea 0x3eb614980a69f57 0x3a4a7d7c43915ed)) (q (w 0x17142bb4e938efe 0x3ece22b80f71f63 0xcda62bc35518ad 0x37427dac2ed0226) (w 0x1dfc7c04fb78d76 0x3ee67b289d49f03 0x1a4a7ddc0450921 0x73411e4fbd8d66))) (q (q (w 0x37ec3aa8bfa9f7f 0x1dac07c8dc5064a 0x1a4c02886909f83 0x222c44084789f87) (w 0x3f1e093834c9f8b 0xcba7e4c67d0669 0x57a197c78f0c3a 0x2c3a7e5c15d01a2)) (q (w 0x1d6c6f14fcd83fa 0x7f411d4de38ee6 0xd246ec834a9f9f 0x3f463df833a9bb3) (w 0x3d7a439ceed10e5 0x3dc0af4eed81ee 0x3c1678282509ebf 0x2e727e9c4670d29)))) (q (q (q (w 0x2e6a5cec35108ce 0x1cda7eac3390e6a 0x3bc0aa4fd79122 0x3f6e08a858c9fb3) (w 0x36ba5e8c04d17a1 0x39c0ad4daf86ba 0x49c0ae4fdd8242 0xac069800e9fbf)) (q (w 0x1874089889e81a7 0x2bde2798af69fc3 0x2e6a7f1cb950669 0xd227f2c113193e) (w 0x162419d4fe785f2 0xe8c1d7884e9fd3 0x3fb604584be9fd7 0x3fbe17782f118e5))) (q (q (w 0x2b427f8c1a5084d 0x3fb27f9c1fd19fa 0x1fec5204fed8b72 0xd427fac2f51483) (w 0x2f227fbc3e70212 0x45c5f44bc988da 0x20d44244be988ea 0x7f467e83349ff3)) (q (w 0x1ce43a4832299fb 0x3ff630a8fe29ff7 0x3f8a7ffc06b0479 0x7f41f78ff31fd2) (w 0x38ce0288e329fd3 0x19c2800c0510925 0x1eba11fc249047e 0x201442042498f1e))))) (q (q (q (q (w 0x1cc47a050039d8a 0x187431f5005939e 0x40260798158a00f 0xc22805c07102b9) (w 0x15142b3500d839a 0x40460258492a01f 0x7b2809cc7b1091 0x18746e650158052)) (q (w 0x405e17783089b9b 0x1f0266accd519f5 0x162a80cc61f0df2 0x406e236854d0c42) (w 0x40760e482c50479 0x198a676cced0a4d 0x3092223c1cf088e 0x215280fc1ff08ea))) (q (q (w 0x2156164806100b2 0x213a810c3eb02f5 0x1ac25450238542 0x14fe29f8648a04b) (w 0x409e42481fb167d 0x40a63c983ab0f5d 0x1242815c35513a1 0x694757502d809e)) (q (w 0xdc01a8fd49d5f 0x211441e502f8226 0xfac42650318412 0x842bb503387e2) (w 0x2c4e07e8b12a06b 0xcea81bc77d17dd 0x1cac342503983e6 0x40f60fe8bc8a077)))) (q (q (q (w 0x207a392c7250185 0x185c264503f8c2e 0x410e08b8b3ea083 0x41162118229161d) (w 0x1a125f4c20517d1 0x56a823c29d054a 0x84230504981ee 0x384e2dc8e12a097)) (q (w 0x169a804c1af2011 0x69c712504d8eaa 0x413e5a08e3e9c4b 0x19ba788c5b91e21) (w 0x5c11e50518ec2 0x202423a858ea0a7 0x11142b250559bba 0x309427c8700888b))) (q (q (w 0x416627c8d7aa0af 0x24bc82dc7e9126d 0x417e3c887b0a0bb 0x25ea830c6df0f5d) (w 0x1fb449750638fd2 0x82a831d06320cb 0x419e11c823d052e 0x41a62fb860509a1)) (q (w 0x26e2835c0570271 0x1f5c497506d8fd2 0x1e4c3d747d7a0da 0x41968328936a0db) (w 0x1322837c3ef0f85 0x3d5c11d50718c42 0x1dec4e34f578472 0xc3a839c34d0efe))))))) (q (q (q (q (q (q (w 0x32841e250758762 0xc3c14086e29943 0xbde40282f68dc7 0xc3a83bc1a50c89) (w 0x301a83cc3af03a2 0x4182603c4791106 0x1fa44975061876e 0x41f61ab8c20a0f7)) (q (w 0x29ca83fc3d718c9 0x1a52539c0f106ae 0xd5c5424d119a22 0x21044038118950b) (w 0x41b61d3906c9083 0x1cda840c7ed126d 0x5482950838716 0x3f1627c8fc4a0a7))) (q (q (w 0xd2a842c21d0d2d 0xbe4542508796a6 0x422e35e8ec0a113 0x1ff2833c83d20cd) (w 0xebc18747fd8076 0x1e54264508d838a 0x424613d823ca11f 0x1a2e0e686e30d15)) (q (w 0x73417681c50ced 0x1e5c1c387c48dc7 0x1c0c3288ebca127 0x1dec1a84ebd8d66) (w 0x425e1ae8158a12b 0x426637286c90ce1 0x82a80bc3ab202d 0x11a423684c91086)))) (q (q (q (w 0x42760e58a48a137 0x248a84fc4db0f65 0xe3439b50a186d2 0x4204493438d866a) (w 0x428e39787aca103 0xc82852c7eb12f9 0x1f5449b50a786d2 0xc4618880e0a153)) (q (w 0xc3a752c0251d49 0x163a855c1c50776 0x136c37050ad822a 0x3ef2858c7b3215f) (w 0x3ef63bb86510e06 0x42ce237805b0949 0x20da85ac1fd0d11 0x1acc33650b790f2))) (q (q (w 0x325608a8c94a173 0x1cda85cc6512171 0xbcc1c650bb85e6 0x42f61799082871b) (w 0xc841a9836911dd 0x2ccc49b50bf92b2 0x42ee3c990baa183 0x430e0d781b91229)) (q (w 0x2792862c7e11371 0xfb442649e58ed2 0xa8414e8c38a18f 0x432e3f98926a193) (w 0x25fa866c72f0f5d 0x1f8449350cf8fc2 0x2562869c93921a3 0x77475450d5841a))))) (q (q (q (q (w 0x77474550d78d96 0xd9c4914e8b8d96 0x28fe39c8a3ea1b3 0x1d3c17d8a4f0fa5) (w 0x437604c8ec4a1b7 0xba86fc6df0f65 0xecc3d950e18136 0x43963978308a1c7)) (q (w 0x439e1d183af1099 0x1ec2874c3b9120d 0x43b632e90eba1ca 0x3a3e5068e8f1849) (w 0x43be36586e50ce1 0x233a53eca7d1209 0x98a878c905035a 0x1092879c2e70dae))) (q (q (w 0x24ec83f50f5874e 0x29dc2c98a269277 0x84c5424a27881a 0xb4416d8272950b) (w 0x43de3ea8970a0ff 0x243287cc83303a9 0x3e8287dc1b90362 0x177a7d0c76903c2)) (q (w 0xbe454250fd8f22 0x43fe62a8970950b 0x2492880c3011d25 0x1afc464510386c2) (w 0x3a4a882ce930ea6 0x1d4c464510785f2 0x822464c6c51d26 0x44267a98c95053a)))) (q (q (q (w 0x992885c7f3125d 0x78478386d11486 0x83c03b825aa21b 0x44463bf8f96a21f) (w 0xfe6104884307f1 0x25c27d7c4411f5d 0xa9437f51138fd2 0x445e85289bea22b)) (q (w 0x108a88cc27f0611 0xecc865511b99c2 0x2a44464511d9596 0x2a466ae89749193) (w 0x29da6aec7ef1269 0x1dec1a4825b050a 0x2e3c8438c1aa23f 0xa04663512185f2))) (q (q (w 0x1a52892c2a52247 0x44a613191278e3a 0x34400481230209 0x1b541688f92820b) (w 0x44b67dd8262a257 0x1a4a879c08d21e5 0x69c5b8512f8e0e 0xb44107826296e3)) (q (w 0x44ce26b84a2a263 0x44d637286cb0cdd 0x9ca5f2c3db17c9 0xf6475a8bfd0de2) (w 0x1bc613082650552 0x15aa75ac197026d 0x20c79f513796b6 0x3c42c983209e7f)))))) (q (q (q (q (q (w 0x3cfc0f086f0a273 0x398e3b88e628de3 0x19cc337802b16d1 0x1d143a4832716d3) (w 0x44ee3f785d09e7f 0x44f675b84b119d5 0xc9419082fb1471 0x449a89fc5931473)) (q (w 0x2a3610b8a8d090e 0x3a893c61d13a9 0x1f0a8a0cbd71f96 0x1b2c37851438542) (w 0x114433846998d32 0x194489a46f18dce 0x38545fe8b68a28b 0x142c83f912c9c2b))) (q (q (w 0x3a4c88282ff13de 0xfc488d4e93842a 0x446e02c8138a20b 0x12f426085030929) (w 0x451e37b8694a25b 0x31c28a4c3ef0afd 0x1d143394c71802e 0x2f14007514b8e72)) (q (w 0x453e02a813ca29b 0x12e28a8c2a90449 0x1b3c5f051538a1a 0x31f61d08c7c97c3) (w 0xce48aac29d1995 0x15423384baa2af 0x3d3e23a8f4ea2b3 0x451a8adc2051679)))) (q (q (q (w 0xebc0ea514788ce 0x7528aec30b061a 0xfa48634ff99ff2 0x457e8978272a18f) (w 0x38fa8b0c013061d 0x9f4650516385da 0x459e1bc88e8a2cb 0x1b8a8b4c7ef125d)) (q (w 0x147425446e38396 0x45b615e823ca2d7 0x302a8b7c0250311 0x3c2c6b54c0b8a46) (w 0x45c60d18cee9e17 0x22c28b9c3a1061d 0xf544915175a156 0x45e63828694a2ef))) (q (q (w 0x3f628bdc21d001d 0x7ac3394fd9810a 0x13434b517d88b2 0x24c43568920a2ff) (w 0x2e363b08b8ca303 0x45163b481e12289 0x24928c1c47f0d29 0x78470a51858226)) (q (w 0x11fc8bc4e1586ce 0x1bbe22886eea2f3 0x24d2546ca8d001d 0x1dfc7bf51878fca) (w 0x38263828e089eff 0x31b28c4c52909a1 0xfbc7e64c6d8d46 0x462e0cb89149f9b))))) (q (q (q (q (w 0x17f63ce85fd0f6d 0x2f1a3cec1f3228d 0x46363e287c107d6 0x1eaa8c7c81304e5) (w 0x374a1c2c273070a 0x146c3214dd38d66 0x464e40290e6a323 0x4ea8cac8872065)) (q (w 0x2a940ae519780ae 0x207a8cdcbd72333 0x1c445e6519d85de 0x46860e28308a33f) (w 0x15828d1c5ed02e5 0x2c541cf80df0bde 0x16c11d40df85fe 0x4696038800e8bdf))) (q (q (w 0x3eb2653c027194d 0xbe462b4fad89d6 0x34be3be8d2e98af 0x3ea2579c5af15e5) (w 0xd548834fa985f2 0x28d60ba8a34a20f 0x45e2378c6c90de1 0x1a8c30751798d7a)) (q (w 0xda61b48f048c1f 0x44d2782c5af1fb9 0x1da48be4fdd8ec2 0x204e3bf8812a26b) (w 0x3f3a704c6bd1c11 0x1dec7d54fcf8d4e 0x351e3be8d469f57 0x1a62886c3672219)))) (q (q (q (w 0x1dac256469986da 0x436e3a490da895b 0x3cfa513c355144d 0x1da470a4f3f8e72) (w 0x2dde1018b769c2b 0x4422376c2e10dd9 0x1afc7495109800a 0x426e237909a9d27)) (q (w 0x118c25a84b32261 0xbec139857909ca 0x370c004828d03de 0x1edc3aa857d0cd6) (w 0x1d9430683250e9e 0x12ce1ed80ff0642 0x27ea25ac6a11e85 0x14c4376466b877e))) (q (q (w 0x1bb624084ba8d43 0x4f24fdc1e11fb9 0x1e2a6e1c1a100ce 0x1eda7a1c77506ca) (w 0x142c8164fdd8e96 0x3a4e7c08ec71d26 0xc32763c079097d 0x6944734f818396)) (q (w 0x10c25d502d833e 0x2ebe5d784baa263 0x55a8bec19f1b49 0x1c3c6cc51a780fa) (w 0x62a6ccc6510d6a 0x83413151a98bda 0x22341e683d920fe 0xf6451c488d8eca)))))))))) (q (q (q (q (q (q (w 0x252434f894a9473 0x1a9c47e494b9d46 0x1a9c4e351ab91d6 0x10745b7494f929e) (w 0x3f8c3ce87c696df 0x13428d6c61d160e 0x12ac5aa51af9c12 0x2d561f791ac8957)) (q (w 0x46c63a287530695 0x46ce4e0869f138d 0x1f1a518ca311365 0x1d4c37b835107ce) (w 0x119c08486970d2a 0x18743bf8b070b1a 0x2c1c3fe858ca36b 0x3a4a3fec61d16aa))) (q (q (w 0x23261b08aa51192 0x23f251cc7651471 0x28e2749c8fb0d3e 0x245a8dbc08f1d6e) (w 0x1a7c4c751b98d3e 0x1a944dd51bb8d56 0x2d9a8ddd1bb131a 0x9c43838eb71f76)) (q (w 0x3eee1d1830a96cf 0x4da8dec2f10619 0xd410551bf821a 0x33d62338cf4a383) (w 0x470e075855914c9 0x2edc8e2c0290aed 0x27f449551c788be 0xc2c1f38aeaa393)))) (q (q (q (w 0x1adc5704aeb884a 0xaac13946b78ca2 0x2454789891ea397 0x3fdc21251cd8c1a) (w 0xec454a81971d6a 0x19440f18bb6952b 0x1a544f78b9c9d6b 0x10243e083e70dee)) (q (w 0x1dfc30e91b50e5a 0x224e1d28892973b 0x18842a687950bbd 0xea41dd884c9fef) (w 0x3c9c2218a60a36b 0x13742314a6183a6 0x59e4118166a39f 0x474610a86bf1739))) (q (q (w 0xf9c34d87531d71 0x3bc420484670dee 0x474e3bf858d0b22 0x3db437b8fd31fc9) (w 0x3f4e08990390226 0x40bc13e83872061 0xce47a289e1053a 0x44c1768a491f6a)) (q (w 0x3acc3ce8ef09f6b 0x9dc214479d964e 0x1e72817c3af061e 0x1a323cec61d0226) (w 0x10248d650398d82 0xf42c851ad8c3a 0x2c628eac1170672 0x2cfa6d0d1491b42))))) (q (q (q (q (w 0xb1c11e51d780c6 0x476e22d84d0a3b3 0x10928eec2151739 0x13e466851df834a) (w 0x31462c88ef118a2 0x334630e8b930c81 0x478683d8f13124d 0x4782833c7fb20cd)) (q (w 0x135425251e18fd6 0x465e0889196a3c7 0x3bc42c682a50811 0x71476e4c5198a2) (w 0xfac3d54edd839a 0x3b728f2c429084a 0x2a5c2684edd85da 0x47868f08d04a3cf))) (q (q (w 0x118c01380210179 0x47ae2a6858ca3d3 0x3686424883f1b41 0x3f6a8f6d1e111d1) (w 0x451c5834fdb8a9e 0x2b4420487c703e6 0x2c3a8a3c3ef0c3a 0x162a8f7c3f503ea)) (q (w 0x9c4f94bd997b2 0xd8408f9100a3e3 0x10245ec87c6a203 0x32e608b8cb897b3) (w 0x398a8f9cb5310e1 0x1d846e951f586f2 0x1d1c3a48872a3ef 0x1b247418e1690e7)))) (q (q (q (w 0x3a0e3b186e508aa 0x1d8c2fc85570ae9 0x3cae1768f2aa3f3 0x162a8fdcf251261) (w 0x148c4c751fd8e62 0x148c49451ff91be 0x7641915201919e 0x9bc20b520386ce)) (q (w 0xec4485441784da 0x9b45c5520592c6 0x481e39a8b069717 0x48261a481f31801) (w 0x3002905c29719f5 0x3e44f1520d83fa 0x483e2a689ce93c7 0x2bb2658c5c51961))) (q (q (w 0x40a576c1fd08da 0x1a446d521181a2 0x48562a289cea427 0x190a90bc1130275) (w 0x66447e5201a402 0x224c7c552199232 0x486e15f84269f17 0x2412412c8251f15)) (q (w 0x1a48ec4f8b833e 0x55c2ac8daaa3b3 0x48762e28fb30af2 0x301a763c5c51d8d) (w 0x2c1c34082a109f2 0x10243e38b95066a 0x187454d83ef022e 0x486e1f8921a980f)))))) (q (q (q (q (q (w 0x232e473819d1195 0x487e2e2808b0981 0x3de2910ce89001d 0x171470b4f798a8a) (w 0x489607c857ca447 0x4609e801102f1 0x5e66678d7d0321 0x17142bc8f792439)) (q (w 0x35f602f8ddc999f 0x5e27bccda319c9 0x248c48283db0c1a 0x33cc24b868b1476) (w 0x18fc4598193034e 0x27f43d4884b0c82 0x24843568ce50ec6 0x210c8e041799ef2))) (q (q (w 0x72480e88c3046a 0x1a2e5178ba90dfe 0x8d406581cf05ed 0x1a2c32686810e6e) (w 0xec20f841d155e 0xfc4517858d0b16 0x1e545408f690c82 0x5e42a68d051a52)) (q (w 0x5e649086ad19ca 0x724395864d1751 0x135c26a865f0cca 0x33940bc8d050c7e) (w 0x2c1a0bcc9210d5a 0x18fc27884f5144a 0x5e63ea81791272 0xbde2c087d51ec9)))) (q (q (q (w 0x5e649891ed02f2 0x197e1da82c50851 0x1024332d1150f81 0x3cc2bb468b8e5a) (w 0x28960798cce9097 0x11542e2860d1095 0x374a425c995123e 0x43742c84ccf8386)) (q (w 0x3da64e7846d0e62 0x3de62c087d51ed5 0x2ebe2338589175d 0x117c063917b1739) (w 0x2d5433687fd1216 0x314435986510b0e 0x161e236891f1232 0x127448c8ccf0479))) (q (q (w 0x26408c47fd88da 0x1cc42a7868b145e 0x1ff42c585910e5a 0x230448f8d290f56) (w 0x70c6e989328233 0x24e469487ab047a 0x1b943b1846d093a 0x42cc8eb84a48ffb)) (q (w 0x15142a7857d086e 0x46407987fd0b16 0x221c42f888b103a 0x1d8c31f85190a3a) (w 0x33947bc81a5033e 0x1f540bc86e51242 0x107c0e3823c8afb 0x161c3e28ba900c6))))) (q (q (q (q (w 0x131c0cf81a5123e 0x71e2a689cf0b16 0x374c4b78a73189d 0x210c10582350386) (w 0x107c37f908d1186 0x1f045178ba907e2 0x1b943b181c70f8a 0x163401d89cf098e)) (q (w 0x71e3ca854d0b16 0x3de40bc857d1272 0x82e3ea892119ca 0x221c42f881d0231) (w 0x247c277851d038e 0x82c30686090c7e 0x3de40d2819f0ec6 0x5e4372892119ca))) (q (q (w 0x134208cc9290faa 0x233465880790d42 0x3cc3a8800f03da 0x47e433680f901ee) (w 0x3a1436490991d06 0x1b9408c84550b8a 0x69c0cf81790ec6 0x3ec208ccce51ef2)) (q (w 0x46476641c788aa 0x46617b8ce51ef2 0x67c48c8e6f121d 0x248435386b10c82) (w 0x46434e8ce50ec6 0x24a2105c1790dca 0x71c490857d8d62 0x5e4105860d01e6)))) (q (q (q (w 0x26520e3d1ed0232 0x253c35886511c6e 0x1d8c3ea86e51772 0x4640e3861d0d3a) (w 0x24ca08cc58102f2 0x36820bcc92523a2 0xfbc1d787c70542 0x71e69489e11632)) (q (w 0xa844e78f9f07f1 0x3f8c3e38409022e 0x89c49383ef113e 0x45e68287eb0232) (w 0x341408b8c07124d 0x153c42041178fd6 0x273c7b489eb0072 0x4244f5420b9792))) (q (q (w 0x474407981551266 0x2494482808906c2 0xfe60cf81931d96 0x89c682820b02f1) (w 0x5e608b81330232 0x3b5c7448fcb188d 0x25d450e8963011e 0x2412105c227127a)) (q (w 0x24143068929144a 0x19040c9820b033e 0x1d8c4fe811702f2 0x56a08bc7eb0232) (w 0x11547484179954a 0x1b2c3f58975143a 0x23c36884c08417 0x2c3c4550b8a))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,220453289377796),(8,2213753419977885687813),(12,8412530502476195242009),(13,544758906216522944908151144581),(36,13825794191),(75,68725181653069),(76,468430992672219143),(85,4021840617514677665836),(87,4021840617514677665853),(100,1022374296796299300),(105,108312298430598),(111,41543324348218522390642658449754120375),(130,7822243731756700311687),(139,626462040823545577393659560023),(140,9335011860384760733783),(178,1270064574820999191),(179,1769964135472398363),(188,65288783485251954930679940),(189,69826370846779),(190,1121523314164293729),(191,4021840617514879008812),(227,314467601055266497631128821800),(244,8707908163811694452869),(259,17531416839961858464342022),(261,5132016670644839822630680403705920),(287,8707894634869595381927),(290,833265998501306502),(292,69827377856572),(296,8265100717857529208985),(299,85771571437601),(309,220455974060076),(321,1071984268623061157),(335,30239925592079),(345,131404995559591),(361,106115355779217),(362,12953534641),(363,7674633752568625479820),(367,7822068058931142991945),(379,139094731251799),(386,7674552683927042113669),(392,42207248647614553676782130088520089747),(394,47833453846550),(400,846777897163456660),(405,7674606730971398152334),(407,38388006895679902000422967),(419,855785096552431766),(423,828761848849604741),(431,6789122479188067024919),(436,7859218305040390627481),(442,136903425753172),(443,1135012671898681500),(445,9187586561773334364313),(450,14905752932454842638377),(454,441397847418920998),(461,9076897086833086128283),(462,75264709168100797142466713),(481,5111771402567281864138860839272596),(483,102266461061265),(487,139100905914525),(492,139100905971886),(494,139103053660317),(495,1135012671898681519),(496,616568497283720817802066059390),(498,9002984003701568995476),(508,289948659661573662667213825303687763247137),(509,4648867771589467684908),(510,106115690905654),(511,4648863265240792809516),(513,140200686117036),(516,69825297276990),(520,139650863194294),(522,1035950524204638342),(523,139650796011693),(534,77077544414117043620905126),(535,14757823148216879308818),(546,55531042127949),(547,3837377684775725506565),(549,30225949719762040749342724),(573,125352446599209),(597,954878033323925636),(598,66498779337646440900370566),(601,1139527816062607517),(602,495452590638293065),(612,224306412503116),(620,32946549363266367393218604),(637,38387453479846891496267846),(639,968384434159108228),(640,161084493905996),(656,53331481591825),(668,8302034753247350726816),(671,68010268698602296885641361),(681,31435871794158843363450912),(699,990910679573102740),(702,109959283810345),(703,34088551882774),(707,8449568166842304110745),(713,103915996954781),(719,999917878962077846),(722,1013428127551529110),(750,1581182),(759,3837251556495415623687),(766,9335151509363181977757),(772,139103053717710),(775,463926291520200745),(788,106113342095388),(794,1008928926910300366),(807,224307217989731),(811,247725470584791078),(812,22542136057861),(815,292758717542432797),(818,110621398517228527652814911),(821,8389042205),(824,1062977070777794724),(827,21103522817663573781386730943262277636),(837,13503588675189469765710),(838,9187586561773334503608),(842,1071984270166769830),(844,1139536611954204825),(859,1040457422299799716),(881,314454301432251563378183651334),(886,70125372315538792245166215),(887,76473561146694288360972489),(888,125907840344228),(894,9408947490108965724326),(914,8596975459853730431112),(951,136905774579814),(962,68727664648261),(964,62870636653085369849487502),(972,572025876515348512),(973,77078282130749907755303060),(974,70126220505421030774726681),(975,9335151509363249086651),(981,1819489987478298665),(989,4685972948162437439538),(996,138555311210687),(1003,16979574880),(1004,8456732736),(1006,9335025395928627650713),(1011,17046675516),(1019,213856219611140),(1020,14351814601070975533060),(1021,216055242866692),(1023,571992890025566240),(1024,8389099571),(1025,213858904293420),(1026,222652312633348),(1027,3318039),(1028,224851335888900),(1029,7748447747163028619411),(1032,3318025),(1033,1044962122311065775),(1034,9408879931166014644374),(1035,12684615805),(1037,3252503),(1039,3320765255823988736044),(1040,3350807),(1041,3219739),(1042,14905261975772418277405),(1043,3350811),(1047,3318049),(1048,3350817),(1050,3252517),(1052,3350821),(1053,68727664844877),(1055,3252519),(1057,3350823),(1058,216057927548972),(1059,14646976032994075500562),(1060,217707194990636),(1061,628950012964631941544755658780),(1062,222105241501740),(1063,224854020571180),(1066,1480737233094692327419541605974025),(1067,3285297),(1069,8389009453),(1070,216060075294796),(1073,66498484090639526938181777),(1074,9408947493957323702462),(1075,65289853477490068022427795),(1076,3187007),(1078,7969961829224622252167),(1079,3350847),(1080,8523251547150365327510),(1081,611611296037914189755713912985),(1082,1148536116775297159),(1083,3252549),(1084,3318085),(1086,9076798001594171441302),(1088,3252551),(1089,3318087),(1091,222657145061452),(1092,14647120165776485146642),(1093,217709342736460),(1094,626467784365166144965158535304),(1095,15052948535398095282194),(1096,218259904036963),(1097,1819489987679600669),(1099,3173159765939943784452),(1100,314465183056012789434441646124),(1101,3318097),(1102,6107603012),(1104,3187055),(1105,3318111),(1106,4422080338314117699579800034803847),(1107,959377234770149510),(1109,1134992872366907445),(1110,1026930674324283433),(1111,2213848004917117108228),(1112,2213848004917117394950),(1116,8449581680390435315848),(1119,1031448024021803144),(1122,1031448023216103557),(1123,8560329705973257527462),(1124,69823915655401530727800964),(1125,5756068777312087449624),(1134,8486529173794392449040),(1142,5050924161362401862255782696296472),(1156,139646365868085),(1181,4462585730052859261148631011664020),(1184,1035937876733272169),(1189,1035953269896061033),(1193,1121523864994226360),(1195,1121496924677243028),(1196,106115557138606),(1197,7342259045035504115737),(1199,105561640116277),(1255,463922444504809545),(1256,9076653869361651949718),(1257,6936804533563372576901),(1258,69827377741886),(1259,6383316631413488566420),(1260,68726255427661),(1261,905307647540011142),(1262,110511187443849),(1263,108313439240333),(1264,4026982453),(1265,73752334178765874249744537),(1266,8449478080004806123673),(1267,9408879927867479834831),(1268,3837386676579804168214),(1269,463922444504735766),(1270,4095636594410358423596),(1271,1071984270166614182),(1272,69823878703367138647023751),(1273,66498963579883003948712076),(1274,67624126308374),(1275,51682885394454),(1276,959353042293014660),(1277,1139536614974202025),(1278,712789),(1279,9408839395470833500310),(1280,99516071190662),(1281,4095636596059961507884),(1282,73751411787513494880026761),(1283,73752444949314405024301189),(1284,7969952822025367494789),(1285,833265441161150488),(1286,495453140528439366),(1287,977347095474798616),(1288,8117540287063797440665),(1289,192970331111500),(1290,106113677860960),(1291,534845713204365852970920181800),(1292,64987179143083960426365063),(1293,468429892288585764),(1294,8006751703236677795904),(1295,73753182891143743537709225),(1296,833201119059836952),(1297,8523368657784919367830),(1299,77076068480927015890034836),(1300,73752777004220180550230217),(1301,119307280056392),(1302,468429892288651341),(1304,8486529217774857560160),(1305,106113677860892),(1306,88521223381056),(1307,4021840609816753848364),(1308,9334881263145949929620),(1309,689132662241525788),(1310,86321931657268),(1311,1112492474403037332),(1312,3172948079714691497988),(1313,106115355779241),(1314,106115288473640),(1315,8117540287063462060180),(1316,3691421732),(1317,7379386762146062336052),(1318,98416291004548),(1319,140203773083820),(1320,7932928714643804070023),(1321,9002857885867424587923),(1322,9002970478057333629075),(1323,117110136283270),(1324,9076901584935490994326),(1325,990910129817165977),(1326,9408695262688423854230),(1327,572008835561603134),(1328,468429891483115525),(1329,9076901567341157204118),(1330,9335025395928627650708),(1331,995415378712182941),(1332,121510330744989),(1333,70125667499474967975755911),(1334,105015844151461),(1335,7969952819276588228755),(1336,74355727132368820700758148),(1337,1139511323186667673),(1338,7010591510958125162646),(1339,140200551833772),(1340,8560158546095726952584),(1341,725165861937872960),(1342,88520954478620),(1343,68010047053911997807755400),(1344,69825498669118),(1345,950360688727212182),(1346,77075773324008039138902151),(1347,9076626847212990808115),(1348,9187586568370605596856),(1349,5704810547),(1350,70126220838735237459624068),(1351,1144045712428294318),(1352,109959484866624),(1353,73752518749803148616515732),(1354,74355690162263947768733721),(1355,9224371956933029240979),(1356,8560158544446727987336),(1357,4685909891719199383574),(1358,118207768879236),(1359,7969862734086948462728),(1360,84122774044758),(1361,7932928714643804045462),(1362,100615582834820),(1363,7416460413525734768776),(1364,1144052860663341242),(1365,68727664451613),(1366,328785314934104086),(1367,55529364168745),(1368,74357940935342691024781490),(1369,9187586561773334241433),(1370,7969952819276588228756),(1371,65894427121817116365529236),(1372,5570527285),(1373,623993719446414914264226988204),(1374,959350843269759108),(1375,117108257235078),(1376,65289410570967669760229521),(1377,8560262138234816569353),(1378,65289410679057909309161617),(1379,4058752127208035762198),(1380,139650863194285),(1381,8523849788),(1382,1121498015665127448),(1383,571992890495336480),(1384,571992890495352870),(1385,1121523316177813670),(1386,7121289990348647751840),(1387,707149264137011332),(1388,86321931657350),(1389,4095636601008770613294),(1390,69827377504309),(1391,65288783381671362859958405),(1392,8560320698775009566884),(1393,74357940935341590908985522),(1394,8560262140434176311432),(1395,8560262144832491298952),(1396,83023128215684),(1397,609122116668293274852361936928),(1398,3800421132487614603289),(1399,3837377671030823256069),(1400,38387195238940657437827113),(1401,999917329071923353),(1402,3837377660034230853670),(1403,28715308994614063085436932),(1404,4649007398023202455628),(1405,1613909),(1406,68723839262773),(1407,32989040255012),(1408,30226466255621554296102916),(1409,563007134804353069),(1410,968391031027835033),(1411,572010484829143110),(1412,70124486732194071404748933),(1413,7674624745369370738828),(1414,76473634987712128386293907),(1415,34088551882790),(1416,468430992873914404),(1417,8449599696438547423365),(1418,75566866777478066511241399),(1419,100617327853740),(1420,571992890495377446),(1421,53332622712857),(1422,16712114228),(1423,9003056068993060806852),(1424,140204578291884),(1425,562985691106377760),(1426,38387195238940657974698009),(1427,4685909891719534927897),(1428,83015275585544),(1429,3726571094801937383432),(1430,8412688192242479177875),(1431,55531042127945),(1432,14026547232),(1433,8523849836),(1434,15905824890),(1435,73753035317191151377686650),(1436,1007701),(1437,68727664549941),(1438,2140029502323630850052),(1439,218254266122244),(1440,696371),(1441,1121526065091354820),(1442,6778691657),(1443,1026930679088848960),(1444,5704687652),(1445,201764276387884),(1446,73753035317191151377686613),(1447,136901614297140),(1448,3837377677628094857224),(1449,106115691372716),(1451,9002857885867559002276),(1452,74357940935341591244529842),(1453,8412616117598292582454),(1454,1026930671908069381),(1455,3837251556495415623705),(1456,4949479939901214698630587385962646),(1457,73751411801025942693945478),(1458,117657945956485),(1459,4706091021030469692804887165108393),(1460,604184865318429938479321612437),(1461,2039872),(1462,16845348972),(1463,553978492522766369),(1464,53331213426705),(1465,8389140533),(1466,40134926139417),(1467,468430989786751023),(1468,68727664549933),(1469,8389492821),(1470,563007134804615245),(1471,9298023808193998979227),(1472,3837251568591855493145),(1473,74357239914028594649227462),(1474,8389287996),(1475,68725181546556),(1476,292766963879641105),(1477,105565935550637),(1478,1139538264443338916),(1479,9002839869819446468756),(1480,7084252354570109820981),(1481,864776896871931929),(1482,69825297104947),(1483,2039932),(1484,53332622417945),(1485,391858252256043033),(1486,70126220757660545743331415),(1487,972895730301067411),(1488,14966071328),(1489,247715573369208839),(1490,1753173),(1491,9224227824150620070042),(1492,38387896237737305700835372),(1493,40134322102277),(1494,30240126844950),(1495,4706034071859284243751928628248601),(1496,118209782145156),(1497,3726571094801937383449),(1498,117112149426308),(1499,8560320698775009263749),(1501,75566940623001156706558099),(1502,69825498636320),(1503,8523260544995784310824),(1504,9187586561773535666329),(1505,959372835784401053),(1506,9076694401758298259591),(1507,38387490413869084560539692),(1508,3837386689776091471910),(1509,8560302678878136598664),(1510,8781695141208258961583),(1511,9187577554024458166456),(1512,7969822193993922060423),(1513,604180027954741832651149353093),(1514,4990042272347147856988088550359193),(1515,65289410679057909577621637),(1516,609136323133165828765366542398),(1517,105011884302430),(1518,3837386668332527419400),(1519,7969822190145161576581),(1520,9187586560124268249257),(1521,1121523316177961144),(1522,9334881263145278742681),(1523,8523251547150365376687),(1524,468430991934283783),(1525,896273507364388902),(1526,9408708773487305965734),(1527,9076811516241478590614),(1528,846777897163235461),(1529,1035937873579024425),(1530,68010010282024888819695752),(1531,463918595878494230),(1532,9076843046387410083975),(1533,7969952822025031950489),(1534,1022420481855627428),(1535,1022418282630906004),(1536,463926292795432998),(1537,1067447680156934276),(1538,8302021240249378193558),(1539,4685909891719669227575),(1540,1040457422433992870),(1541,3837359656632179826705),(1542,8523224525002509566087),(1543,4058752127208035786790),(1544,1144019871287713966),(1545,8449437547608159715461),(1546,9076626847213997645974),(1547,495453140528439334),(1548,8523251547150365401238),(1549,5152341179578412069757485218709652),(1550,117659959222405),(1551,74357940935336641697374386),(1552,9408668240540769550486),(1553,66497856797758229383905413),(1554,544992186539229222),(1555,8449437547607555735699),(1556,9335151509363249086587),(1557,463926292258414633),(1558,8523409190730717511816),(1559,9076897086833086054523),(1560,1139534415213011092),(1561,9003056068993060806857),(1562,9076870068535266418886),(1563,73752444949314401467441285),(1564,69827377872958),(1565,9297978754048064987190),(1566,9298194926832661831741),(1567,9298059818841827450941),(1568,84023517582450822507331602),(1569,125355601207437),(1570,9408668240540568223894),(1572,8302007721203017785480),(1573,32946549349750620708782124),(1574,2109620692289712716710386317246500),(1577,9371972920119111884869),(1578,824242854582960260),(1579,959367338091946117),(1580,9334876759545986842757),(1581,9371972920119112179817),(1582,125357748330601),(1583,8412616117600708796470),(1584,7047444454062500708488),(1585,9002857885867424759941),(1586,4624934140076169162931527503552660),(1587,563009334029361188),(1588,3136320334185749331972),(1589,743151119899574340),(1590,486445391383175204),(1591,9076766473646993752159),(1592,382838957232398341),(1593,31131979875570177766735876),(1594,752158315597078564),(1595,14160666692),(1596,1040453574143418569),(1597,1787959290313760772),(1598,7121271971551084273725),(1599,4990022472863264961743147158880390),(1600,454910296843141124),(1601,495452590638030889),(1602,999917878961037335),(1603,131407143452876),(1604,3173083187703512612868),(1605,70126220906306276918108296),(1606,7315562573),(1607,30238717452307),(1608,179774043832364),(1609,10133700633),(1610,47832917008403),(1611,34088551653395),(1612,14631444681),(1613,69825498669088),(1614,9002880406064719110308),(1615,45633893752854),(1616,37479061866046405432672284),(1617,37478951172067865758367772),(1618,1026918033095172228),(1619,108313439338637),(1620,3837386691973973729321),(1621,73752592536779443454517405),(1622,9408812373322977894601),(1623,40134926082070),(1624,9335011883480142913689),(1625,8117540287063797440645),(1626,69822679752751),(1627,3726625152843020312601),(1628,391843407506776071),(1629,604183655912936430039030988932),(1630,65289927250955564112724121),(1631,9076667383459068944534),(1632,106113677893648),(1633,3837386691975785865248),(1634,968374535333232772),(1635,19345063877848428137775132),(1636,6510207008),(1637,4648867771589669011500),(1638,125357748953229),(1640,7084252355671836254233),(1641,8117535783463566090397),(1642,314456114820962973672685223952),(1643,572025878461554743),(1644,8389099579),(1645,8389091357),(1646,30224768984008543076139012),(1647,9408965508355497582782),(1648,69827176046639),(1649,69825296998447),(1650,2072640),(1651,139094730743833),(1652,55531444805705),(1653,1108012515215138985),(1654,3542180230654153293840),(1655,22542136057873),(1656,5030641754480161663230886806749332),(1657,3320778767723590647824),(1658,896324634721984520),(1659,743151115872550920),(1660,167679415926828),(1661,2361444477154332344336),(1662,3837386676580274069545),(1663,981902929958609095),(1664,69827377504285),(1665,9076798001594171465878),(1666,2072702),(1667,1824027674583752780),(1668,109953914503193),(1669,14942434723934132338750),(1670,1783495277937418316),(1671,436900846203641888),(1672,70126220825214540153864254),(1673,563007134804648013),(1674,8389140539),(1675,1581180),(1676,572024229395554366),(1677,34088820334630),(1678,2039934),(1679,105007051849766),(1680,486445941273698372),(1681,53331481927712),(1682,139100435251254),(1683,59930162405413),(1684,69825297129531),(1685,139654956302400),(1686,572024777003687974),(1687,1071983720276877513),(1688,1148544913740849353),(1689,468430992873545735),(1690,9003002018100078477460),(1691,628938526951513701686440427536),(1692,103908211408928),(1693,3837283095438648746009),(1694,572024229395554336),(1695,247720521641435143),(1696,77078245480477032680317118),(1697,3837359659931050491912),(1698,9076798001593969074199),(1699,70126220933327874010955926),(1700,108312969494662),(1701,103912238129220),(1702,7859141737249454276765),(1703,3837377657284981891077),(1704,1148555359436914878),(1705,1040449725718405270),(1706,65289669010057028514799751),(1707,7932969250889076744342),(1708,968391031363379333),(1709,122604070346814),(1710,1843320),(1711,1015872),(1712,8389492827),(1713,105559626096665),(1714,105011884277854),(1715,8523395679932774949014),(1716,574473094970082794893887996036),(1717,609136625549358428175966994566),(1718,8560262138234951311495),(1719,8560262142083443769477),(1720,574473094970082798742581878982),(1721,73752444949314404689027219),(1722,3837386668332997222436),(1723,8191327264457543311495),(1724,8523395679932774531204),(1725,69827377872990),(1726,15089828488003660734473),(1727,3837359659931050475552),(1728,4612154448320548937801),(1729,12027664488512367419431),(1730,2990405),(1731,32946918275626545650696196),(1732,463906499438460975),(1733,463901001544548359),(1734,2089231806845254059076751080964100),(1735,468430992672694351),(1736,1765480330611507246),(1737,15905824828),(1738,1148538315999994054),(1739,6778691589),(1740,1148554809681158351),(1741,563017030878896181),(1742,123709890928846),(1743,436900845800595473),(1745,53332622712861),(1746,571992890830938144),(1747,1035945575395221638),(1748,9187451443338951557268),(1749,905307647540011140),(1750,65289410679069454651039877),(1751,65289927228437014676447380),(1752,4990042282926429514369593045598345),(1753,609131788111892360949530787975),(1754,74357129233564152391721113),(1755,65288783476248604302254213),(1756,9187586568371612352696),(1757,75264118746180302954217619),(1758,1035950523265114246),(1759,4990042280206309504225034221305990),(1760,609136020532996765652469596294),(1761,40136536694801),(1762,7969822190145161560199),(1763,604183654732200676539210301572),(1764,9003002020299101733012),(1765,7859159753297432559764),(1766,3732416491514292810961997271851081),(1767,9003056068993060610221),(1768,9187550532977523703905),(1769,1099008066954502308),(1770,463922444504834121),(1771,9076770979996407218326),(1772,609136019573626447386241253544),(1773,1121527164602982497),(1774,1842020078028251140),(1775,232759931426677612220204130308),(1776,1031445275377049801),(1777,1121522215726686392),(1778,8449622216635707965641),(1779,9003024538847128756372),(1780,1035925232349929606),(1781,7969961830873688367239),(1782,53332421566496),(1783,68723839180832),(1784,6376087637),(1785,75566940623003906559590578),(1786,9224493560170953719986),(1787,9003002018649834406021),(1788,53328260309000),(1789,73751743860435318383739014),(1790,53328260309014),(1791,53330676228118),(1792,76472417308931985159659673),(1793,572010484829003805),(1794,8302025742199402438809),(1795,8117540287063193264261),(1796,1108012517094449353),(1797,9408884439714182586569),(1798,8781695141208057897161),(1799,8523368657784919343254),(1800,70126147096801536703266948),(1801,64987179224159199817810068),(1802,574473397053909698367259582633),(1803,8449581680390569533588),(1804,70126220946839223790018693),(1805,9335178530960543547549),(1806,9335065929974743187604),(1807,9076770979996205965462),(1808,1121518367436087446),(1809,9002984002601856114836),(1810,436884902143926289),(1811,1076417492459208774),(1812,8302007727800557535380),(1813,9076798002144061571207),(1814,8191327264457945718919),(1815,1121518367436087431),(1816,75264155684704446714396840),(1817,9076770979996205637767),(1818,140204444541154),(1820,4686035998007800373303),(1821,65289853472986468395065491),(1822,574473094970082794893888102536),(1823,35737685082141),(1824,1139528917520589001),(1825,1139528917520195737),(1826,68723168157725),(1827,8560262141533687939208),(1828,10805321822),(1829,292768064666312729),(1830,8449599694788474871961),(1831,968373436022988947),(1832,574473698252265855907775185030),(1833,9003002018649833898131),(1834,8302007728900203028615),(1835,8449581680389965119635),(1836,7969714099905612644361),(1837,571992890830938160),(1838,8781695141207319584934),(1839,571992890495352854),(1840,9076798003793396162695),(1841,9187577554024525136041),(1842,1040449724912705683),(1843,75264155698215245596508328),(1844,62871706577752443885592712),(1845,7563957791726800871560),(1846,56825417187140972093513861),(1848,1031442526463713481),(1849,1062977070777794597),(1850,70126220906302428560302216),(1851,436884902144081949),(1852,534855084371945943980223701127),(1853,999917878961823879),(1854,1121522215726538905),(1855,9076798003793396162710),(1856,9076784491345178968159),(1857,9335083944373252595860),(1858,1031441426146336915),(1859,65289410679057909309161607),(1860,65289410679070554162667655),(1861,125907236135081),(1862,7932955736241568268438),(1863,906210194384796718875747663942),(1865,8486529178192438960152),(1866,7859141737249454194841),(1867,7969880750134456926341),(1868,65289927187904617560219783),(1869,1144037465621381325),(1870,1121523864859762841),(1871,9003087595839921340580),(1872,8449437548707872800916),(1873,1035953266741813289),(1874,98967322140813),(1875,8080475631340185878675),(1876,9003056068993060544676),(1877,999917878961578119),(1878,1031424932129874068),(1879,4612122903329531928601),(1880,65289853509024612403519621),(1881,423386197419933718),(1882,8560329707623531487365),(1883,1040432680737775752),(1884,8523251547150365376678),(1885,591805464962424588981524570308),(1886,140203236565190),(1887,589329584920792348176835461254),(1888,1148545463832068262),(1889,38386715538020300621275180),(1890,727940178971584252433408524294),(1891,70125556787483129102409863),(1892,9187437916045448609949),(1893,79171347292193),(1894,83569393803297),(1895,76473561164703735578198173),(1896,959366236768223379),(1897,69827377405981),(1898,68727664451629),(1899,64382716314351885700243604),(1900,41210611658986026705897795244264685713),(1901,8302034750497363517593),(1902,1764713253186938012756388855562244),(1903,68723503636517),(1904,68723033915437),(1905,463918596079820822),(1906,9187437930889862357145),(1907,64382089111547528025727101),(1908,9408852905718818726041),(1909,70124486754712069675851909),(1910,68009936535594184767242373),(1911,1040457422434017446),(1912,572017632124526614),(1913,1148544913942175945),(1914,534855083523314630902685024391),(1915,9335065929424987136153),(1916,9002961468658854166676),(1917,1031442526463664276),(1918,4021858626415561875526),(1919,70124486754715918436475046),(1920,9187523500931043066009),(1921,572025879535558743),(1922,7933059319581075726472),(1923,1031430430090764457),(1924,15944596463624),(1925,40878608940755437874414784485063458950),(1926,8449599694789079015572),(1927,1121523315103957145),(1928,64987179156600257604927636),(1929,572010484829003801),(1930,114905475432480),(1931,954875284611965093),(1932,8523364151435908554902),(1933,1103499020117516429),(1934,69219305180665321144688788),(1935,534848434431306753740759023752),(1936,544996034964398118),(1937,544992186538844167),(1938,55529028624425),(1939,55528894382085),(1940,3837386660635610390535),(1941,463901001746030614),(1942,2990417),(1943,55531176370249),(1944,391853303446970393),(1945,995412079304810661),(1946,47833453633555),(1947,463918595274121235),(1948,121332028120386467543837097988),(1949,33539064520742),(1950,4949484888639168088682494141178004),(1951,611612505554079163135789801636),(1952,4058752127208774099017),(1953,9187577554574280941721),(1954,47832447000584),(1955,77078245471472032650027186),(1956,811093),(1957,423386199231766547),(1958,954862087519248519),(1959,31133160660864922755940356),(1960,4649011904371877331020),(1961,47832447107091),(1962,563017029335531597),(1963,722988418703555085364703068164),(1964,14315123789751604518916),(1965,65289927187903518518485139),(1966,423386197419933721),(1967,65289853400915678338285701),(1968,7121271967703197057160),(1969,53331213131793),(1970,139652338819167),(1971,16913014973),(1973,139652338819104),(1974,572017629976780822),(1975,38386900045993434027507756),(1976,4464566973385440542788),(1977,4027015221),(1978,1022438075987951764),(1979,76473044561290229835415580),(1980,139094731186208),(1981,8486529194685113376822),(1982,1144037465621504206),(1983,71939646596753318401589398),(1984,29140413915141),(1985,9298059812248247607377),(1986,628944875140655635248625090734),(1987,21762140573662811898560516),(1988,572017632325853246),(1989,85768417058849),(1990,4058752127205888016406),(1991,999917878961954963),(1992,55528894382121),(1993,8560118009301034123397),(1994,85764121763857),(1995,9076622342514455814294),(1996,67103352950413652806238343),(1997,7933050317332106633369),(1998,65289410719601851297374341),(2000,1031427681043259561),(2001,8560329705974398263431),(2002,64987179116064012466552977),(2003,1648378493358686257),(2004,1031424932129742981),(2005,9408965508355497320620),(2006,130302598054029),(2007,27203967239142594794635270),(2009,990909029500002437),(2010,3763527634444456624153),(2011,1121527164602957921),(2012,9371909829592087273534),(2013,35738087759922),(2014,140203236565158),(2015,3837377660034230853640),(2016,65289853418943272866545817),(2017,9076870068535266394247),(2018,33551455035462749084246022),(2019,74356870835014338048475289),(2020,4095641109555126394930),(2021,7969822190145161552008),(2022,4685936901221664596009),(2023,4464575966839121977352),(2024,4685972946511357853718),(2025,70126220505415531538866201),(2026,3210048751038498021398),(2027,14647264289761727758386),(2028,60755311558116503454924933),(2029,51682885427219),(2030,9335151509363719110844),(2031,65289927187904618030112904),(2032,4685909891719199383577),(2033,572008833883758630),(2034,391851654649405465),(2035,9076653869361651949734),(2036,38387232159450402621153321),(2037,1842007985816510510),(2038,70125630574459423940616337),(2039,31131795439656287464644612),(2040,436884902143983641),(2041,38387232159441056772317225),(2042,25993934493259411985842180),(2043,69825095983130),(2044,30225285519868054475153412),(2045,1112492474403037348),(2046,1004372540053184550),(2047,3837251556495415607321),(2048,1035941177416278183),(2049,2109625644049131880372248789434372),(2050,4058752127208505663561),(2051,69825498636368),(2052,65289853441461269392728214),(2053,65288783381669163635449991),(2054,454896551270432809),(2055,1728597),(2056,1035941177416278159),(2057,17531453733450004876681220),(2058,810742502202318997),(2059,68723436593188),(2060,572024229798355023),(2061,572013783632502857),(2063,4464575992130506661895),(2064,69826370871355),(2065,1842033274382549031),(2066,3837283095438514528281),(2067,143617668984422448746939432964),(2068,68726724976693),(2069,9076653868811761819798),(2070,702645111263600673),(2071,35737685041184),(2072,30829748429675369062522886),(2073,1819524072808636460),(2074,8117540287059636330629),(2075,8523409194030192042134),(2076,9187586561223578689720),(2077,554003234286264358),(2078,31435871762645741338026025),(2079,240189082819664412155060797484),(2080,15052980065543490486348),(2081,14647106637931078631428),(2082,19647332235249081842475045),(2083,468430992672546863),(2084,65289853400911829846261893),(2085,954875284611965065),(2086,9076798001593164652694),(2087,46733606690845),(2088,9335115478367811158180),(2089,468412297619251205),(2090,123616465476733266517180420),(2091,906210194384828244073138995238),(2092,572025878461669447),(2093,1843324),(2094,1015904),(2095,8389353532),(2096,563017030409134125),(2097,16979329088),(2098,12953026656),(2099,2109623154869799301617614323761156),(2100,123709890871453),(2101,22541666271239),(2102,68726725025851),(2103,572024230267854903),(2104,15053115173532311601228),(2105,55617340012335922936791142),(2106,35737684967453),(2107,53331683188761),(2108,55529699713069),(2109,2072672),(2110,9408663735841026416790),(2111,12483698857),(2112,15100510272),(2113,441397847553171506),(2114,74357498236005667501957255),(2115,74356059178275094828253334),(2116,9408663735840623763606),(2117,1148544912062988454),(2118,35737685041193),(2119,1837538475210555468),(2120,4021858607171692167176),(2121,69825297096763),(2122,9408695262138332397718),(2123,65289115526649130328965268),(2124,1139536613296603300),(2125,222855504012178968679329153063),(2126,30240126869509),(2127,68724644683836),(2128,106115288473652),(2129,8389492787),(2130,139103522553920),(2131,7121289988698641997972),(2132,2089084),(2133,29140078370845),(2134,391858252256043027),(2135,1639370194458026028),(2136,13429792690594187280428),(2138,4058752127206894788649),(2139,2662693),(2140,1099008066954502340),(2141,563003834994483255),(2142,441397847553171511),(2143,58337349301477045585756184),(2144,16912474220),(2145,869283249036984348),(2146,123158255353952),(2147,1819489987813892140),(2148,69827377356839),(2149,1843264),(2150,68726724984883),(2151,140203168415808),(2152,2089024),(2153,1032256),(2154,7121294493398921978023),(2155,1099004218327802025),(2156,106115288604724),(2157,9408839381174900383916),(2159,68726255222829),(2160,59243416400319521383055493),(2161,68726725025845),(2162,67623992074276),(2163,1819489987679658030),(2164,6198808639032118452264),(2165,68723503702052),(2166,4612176966316739493941),(2167,1139536612960837796),(2168,88520953921552),(2169,905324691513983121),(2170,562985691710447648),(2171,140199947370550),(2172,14315123785353289572356),(2173,1013398437112578076),(2174,563001636575395866),(2175,76167972019532010070442038),(2176,1040432130579177619),(2177,101716168220726),(2178,572024227247915055),(2179,1040432131384615062),(2180,10847144930335655264275),(2181,1581152),(2182,8449514115399096279176),(2183,55617081744409742328144007),(2184,8523220020303169265814),(2185,123707272953910),(2187,125352647884864),(2188,490925348289396781),(2189,40133852315655),(2190,123703581974581),(2191,5172482445883365844188034225176712),(2192,628947897897719350262158770324),(2193,32945590042491546430193692),(2194,274855634311405921422960656412),(2195,572025878663061566),(2196,70126220825224438577676424),(2197,9187307307257403064453),(2198,574473699433001609407595872390),(2199,9076843046387410395302),(2200,70125372288515545213755527),(2201,4021858624766025973828),(2202,8560320698774204096645),(2203,1026930678417760310),(2204,6789217066326187810969),(2205,9187455947488468992152),(2206,74357461279453380464730281),(2207,73751264213558706180432020),(2208,534850852282842395259876475014),(2209,572024227046481959),(2210,1139537714687156393),(2211,574473998380409084107232305202),(2212,571992890495377430),(2213,1112516666678870180),(2214,74356280539203979342659716),(2215,9194176537),(2216,1035927981732978822),(2217,65289669037080275546398856),(2218,4648867771589668995111),(2219,311980235037594166445973274646),(2220,8560226109437797523465),(2221,255033179546521786635035754500),(2222,88255274473445787856863236),(2223,74357498236005666696560806),(2224,32988905676805),(2225,35737819324445),(2226,37479061866046405432614940),(2227,136901614182424),(2228,2039904),(2229,3837359658831538847752),(2230,797194311400980488),(2231,56825601668094157741260933),(2232,53329065615377),(2233,12684009508),(2234,2213848004916915970054),(2235,139101174472756),(2236,127007486189734),(2238,4685909879624235933725),(2239,74357498236005667501695111),(2240,125355600846953),(2241,8781695141206782714022),(2242,100061396803607),(2243,2072696),(2244,119860794851529),(2245,8264843959344669401113),(2246,314473646016437503046470606892),(2247,74357498236005666696650924),(2248,436900846203306001),(2249,19647295310230786880356356),(2250,38386715538020300755558444),(2251,391835709717291015),(2252,65288783485255803556921476),(2253,534850852282945979700842012808),(2254,27203708975707367282163756),(2255,9408884439714383716527),(2256,270245118056177705),(2257,122608030015634),(2258,689131017068421252),(2259,65287897906426778783719557),(2260,67405731997284298554245260),(2261,8486258962214796730392),(2262,70126220505421030774784055),(2263,9076838540038467322057),(2264,1022421581367271574),(2265,9371981942711529709673),(2266,1819487788119474205),(2267,626467482760905043413617025172),(2268,8412417925680926089244),(2269,1035953272043544681),(2270,3557064723),(2271,47830903496723),(2273,1139529467276009619),(2274,8117540287062857785477),(2275,70126147164368727669645445),(2276,1736791),(2277,105015844151468),(2278,5152358504695403008716067936895001),(2279,1026935627428962436),(2281,571983915489803958286568579094),(2282,423386197420032007),(2284,3837251565841264443409),(2285,1031444175731146949),(2286,70126220757662195010773079),(2287,436884902144081945),(2288,16979255321),(2289,3837287601237500936200),(2290,14905541204448148529184),(2291,75566055071188231870718099),(2292,564563529583925776382690467982),(2293,51683154124822),(2294,16979787863),(2295,571987392802971689),(2296,544759511011474145549174849669),(2297,8523265057949247438998),(2298,9187577554024525013145),(2299,1139540463600836772),(2300,1139531116745236676),(2301,125348016988201),(2302,54432134520902),(2303,8486403073003550941265),(2304,900799096821628960),(2305,73751596286481079238762665),(2306,7084369465202650300469),(2307,572010484829044787),(2308,4989943235330579381096770515427401),(2309,2361444477154198085648),(2310,3800484190580187258921),(2311,463922444773285961),(2312,6641530511650326749316),(2313,8264789916149677891593),(2314,950316152532951113),(2315,391843406298685448),(2316,8486204919017993150497),(2317,571992889958408224),(2319,70125556787483128968192145),(2320,534850852282945979700573520004),(2321,8449568167941815607444),(2322,73752592523266994365440153)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2749861,get4 s2749861 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2749861 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x82c3ea8c071329 0x82e08c858713fa 0x248a2c5cc071a09 0x9444be46a184a2) (w 0x255412889748ffb 0x3dc91089249083 0x17140478ed71f96 0x454821485f8326)) (q (w 0x45e17b8116913f 0x300442e82a11b21 0x5422642f7896a 0x12ca25ac4a70946) (w 0x153c856493d86da 0x54036880f0ff6 0x11b45f484a3094e 0x253e3a5869a80db))) (q (q (w 0x1bba512c4b31245 0x24f448746ef8ea2 0x440c42f493d92aa 0x45c47449559252) (w 0x1b4422a84ba822f 0x2d563f5897e945f 0x45e08b8ce71ef1 0x24c25dcd1f909a1)) (q (w 0x301c7bd4c478d3e 0x313e35286792366 0x145c2c3820b12c9 0x212a105c1190c86) (w 0x82c30e897322c6 0x45c3528ce5189e 0x254460389608417 0x45c3528ce50416)))) (q (q (q (w 0x23bc60389028417 0x45c352820b18a3 0x301a105c7d519ca 0x25bc4e391bb092e) (w 0xbb48a38938999f 0x25ca673c1170d3a 0x333c6738d05977a 0x339410587d5022e)) (q (w 0x190c24d8a5e999f 0x271c30e8c0707de 0x2924682449b92de 0x1b9424d8dd30386) (w 0x339408b8763199e 0x46b252fc20b0faa 0x25844ae8ccf87de 0x45c34e8a5f12a2))) (q (q (w 0x82e10587d519ca 0x82a4a8cf1312e5 0x1ff447d420ba3c2 0x23c41ea8bfc8ffb) (w 0x1ff434c81e113f6 0x42621eac2271416 0x1a640f088f308aa 0x1a9434f81191262)) (q (w 0x1fac4ba47fd822e 0x42940f090ef08aa 0x45c352869f0232 0x115454d899493f7) (w 0x44c62781e121de 0x27ec08b86a50232 0x27ee10587d50ffa 0x25940f0845521dd))))) (q (q (q (q (w 0x19e435289fb1ef6 0x27ee10581170232 0x94647e825112fd 0x46da420c84111e5) (w 0x21044748a5f81f2 0xf5450586ab04a2 0x45c08c82270c76 0x9464fd820b060e)) (q (w 0x34ac08b869d0f39 0x1f541288d251266 0xdb452f425193f6 0x1a746678c5a87ab) (w 0xf5466789029083 0x45c34e81191082 0x4643ea849b228a 0x9444fd820b022e))) (q (q (w 0x1a641ea8c5e84a3 0x46412888ef12de 0x82e4fd820b022e 0x2494128c113026d) (w 0x1a7c4be420b8416 0x1fac478449b92fe 0x27ee62e81169083 0x297e4be86ab12e9)) (q (w 0xcac25f804b1b4d 0x23742e2808f0a82 0xcae34e91bb1d26 0x212e3ea8c071095) (w 0x1f544e3861d038d 0x71e08c822712ba 0x1a9442587d518a1 0x69c195819f038e)))) (q (q (q (w 0x45c1058193034a 0x71e67285810232 0x25bc47786a512a9 0x1a6447e484b834a) (w 0xcac42581c70ffa 0x64c08b81190b02 0x82c67281a7034a 0x27ec24b858a838f)) (q (w 0x292466789608657 0x1f543728dd30386 0x45c34e87630656 0xcae0e38ce5124a) (w 0x12cc49e86ab122d 0x4514183836d07aa 0x67c0e3832b1d9a 0x82c08b811919ca))) (q (q (w 0x13443778cb0838f 0x161c8fc84bd0a06 0x11543b185c5011e 0x25fc35289748417) (w 0x3ad446491ec8657 0x1f545de91b287ab 0x45c8dd836110be 0x12ce08c81c7065a)) (q (w 0x46ca2c3c55709a1 0x12cc74987d51e26 0x2652259cce5022e 0x2ef22c5c9c70d4a) (w 0x464672832d07f2 0x162c494861d038e 0x23ca1fcc1170faa 0x69434cc8fd0d4a)))))) (q (q (q (q (q (w 0xfe43ea858b177a 0x25821fccce5022e 0x9041a8458ba0ea 0x1bbe3a987452362) (w 0x162e0e18e030b15 0x1d2c3b191730f6d 0x18348e688e68ffb 0x162c491863b0ffa)) (q (w 0x426433681c30faa 0x1d8c1fc84550416 0x1b9467281170d3a 0x972105c1190966) (w 0xf341ec907f041a 0x82c1aa81e11f42 0x45c34e81190966 0x477462d420b838e))) (q (q (w 0x18340df43f98d3a 0x3c07b8fb31dae 0x44041fc89f121e6 0x45c31d91ed06c2) (w 0x1f5410a8ce50832 0xfe608c81c70416 0x44a2259d10118a9 0x441c007804f0082)) (q (w 0x38ec2c5c21506aa 0x212e62b83550ba6 0x44f467584af0af5 0x1564076888d1472) (w 0xd543bf87630b16 0x441c259884b18ae 0x1e0c2c083f918ae 0x82c08b869d0c76)))) (q (q (q (w 0x82c1ea8119038e 0x45c34e81190b02 0x458409e4117838e 0x71e57689328233) (w 0x24ba105c46d1701 0x384208bc7e9022e 0x11425b43d581ee 0x10c1a843f98982)) (q (w 0x12ce64f8bf6895f 0x3d2a2c5c06115dd 0x3cdc801484b8a9e 0x6d429f485f88da) (w 0x2b1c19986888a7f 0x23263958f40911b 0x3f9456387bf0b21 0xbbc7dd48dd8226))) (q (q (w 0x255612a84c0927b 0x1fec21e80610949 0x13f43138f511152 0x2e6c56385910a9a) (w 0x3cdc236811317d2 0x22a61f78fd28c4f 0x3f9a4aecbab1009 0x258610a83550efe)) (q (w 0x262a4f8c1171269 0x33e416449fb95da 0x2a6e08b91869473 0x2b1e03581a50275) (w 0x2bbe0cf81a71199 0x2e063cb83f30f89 0x3d0a5d5c1271e31 0x29663c085bb14b2))))) (q (q (q (q (w 0xd1a603cd951931 0x4046094c4fa002 0x316e0668c8898a3 0x36c262fc6a70d05) (w 0x1c1461a4c9f8aba 0x32c639f859c986b 0x159a667cd6f001d 0x1c541414ab99572)) (q (w 0x339e13684cb0a6a 0x409a67cc0130469 0x1b6c6cd4d0583ea 0x15dc1ea85749adf) (w 0x363c27991fc87ab 0x36860d386429b23 0x87a60bc203182d 0x369e349869100a2))) (q (q (w 0x36c64bb811712f1 0x380e09d8d45094d 0x3c2271bc1171255 0x684467406580ca) (w 0xd42737c9271c77 0x27f471b4e9180a2 0x3b5e23e859c9d6b 0x134278ccb9f001d)) (q (w 0x3b5a270c50309c2 0x8ea76bc62d0b62 0x3da60fb8f4b99c2 0x13427bcc7510b39) (w 0x1ce46584c05980a 0x12fc36484649963 0x332a7cfc4b91ef7 0x18da7d8c3b90782)))) (q (q (q (w 0x17a62cf85a30bd2 0x3eee16283b70851 0x14842644fcb834a 0x37bc68a88489fa7) (w 0xbfc52184129fcf 0x400e1a3834d0556 0x4dc09e80331901 0x1ad43484c819b2e)) (q (w 0x233a80ec7710ca2 0x57c49490278116 0x3af40288fbca087 0x42961de91a0a0ff) (w 0x42b60f58bff176d 0x159c019801518d1 0x42ce09b813d0ad6 0x4ec01a80370d0d))) (q (q (w 0x3fc6f34f239e46 0x4a40704de78ed6 0x167286ec55d0602 0x259a877c7490eaa) (w 0x25e2879c96913fa 0x28ec192510193fa 0x440e18383a10772 0x3dfa88ac6b50ce5)) (q (w 0x9b410c8871056e 0x5f60be8a6290e3 0x19c2097c0d1025d 0xc2c0e1872f1ade) (w 0x35be1d98a63861e 0x137626584dd1f09 0x3e164fe81171331 0x3d82184c3b30611))))))) (q (q (q (q (q (q (w 0x644a24f6186ce 0x16e47198ccea253 0x333e241877d1cca 0x2112648cc9108ed) (w 0x11dc634887f071a 0x31b413d8234871b 0xbcc422513d8392 0x1c0404c88bb0672)) (q (w 0x47da1c6c9fd071a 0x284c31251458dca 0x2bcc6de85a29427 0x16bc2aa8781024e) (w 0x363c23584a29b7b 0x45867118462a28f 0xdf28b9c4f7103d 0x159a788c1591e22))) (q (q (w 0x140c249517b8a96 0x46ce5c28566a343 0x1a0a8dbc3f302f5 0x15da6c1c6851b06) (w 0x1b6c59951c18c06 0x33be0d08ceea39b 0x36a26f3c6031bcd 0x22046c14da98b5a)) (q (w 0x475e3b58574a3a3 0x3d1a8eec6c11ad5 0x1dc48ee4f4785f2 0x47062e091c0a3bb) (w 0x38aa8f0c76b2449 0x18ac71551f78c5a 0x37263b58dc8a3fb 0x2a1290ec0f70af5)))) (q (q (q (w 0x3e46e54a858246 0x193482385529b97 0x4886400900c8aa7 0x3b925c4c1a71711) (w 0x3b962e3875d22c2 0x217e030805910bd 0x30d281cc7712071 0x3cf42bd51618912)) (q (w 0x471601691c49e7b 0x2ea912c4551c21 0x2c7a283c0c50a0e 0x489470b52278d8e) (w 0x48a664c84c0a44b 0x36a2915c61b0b21 0x2c5c8434da98aaa 0x48b660489c6962f))) (q (q (w 0x168c2f0850923b5 0x48be3be85551af2 0x35aa918c06b17b9 0x12245c1517fa2fe) (w 0x1dac6b94b838efa 0xa0413d84289ae7 0x2e8e02c8ba2a467 0x2a9a91ac651118d)) (q (w 0x3640c4523786b6 0xefc187523981a2 0x48f62f38172a477 0x35ca820d0410c81) (w 0xeac6824d738ab2 0x49061768308a47f 0x1492921c6b11ffd 0x4916322864109e6))))) (q (q (q (q (w 0x329a923c5bd0c91 0x2dfc0c84ca78516 0x455c19b418b8316 0x455e26a844c96ff) (w 0x39fa77ac35d1de9 0x194488a52498c56 0x16ec5e051158eb6 0x487622b921c9783)) (q (w 0x15e2925c5fb0af1 0x1d44339524d81e6 0x170c22a86cd1c2e 0x470607991c08d9b) (w 0x15e2923c603248d 0x493e3b5855901da 0x494613c8277061d 0x19443b783e12039))) (q (q (w 0x1dbe0148a4c87c3 0x57c2bc80211769 0x6c430191c11b8a 0x25e04b8644949b) (w 0x168a929cd071099 0x133c30952558242 0x116c71452578996 0x496607781569c53)) (q (w 0xc1215cc2b90165 0x454c182525b8a1a 0x47d2295c0850a56 0x2408151538b76) (w 0xb8e1718b08a3eb 0x3412584c48f1bd5 0xfd46634deb85e6 0x1cf43c5525d87e6)))) (q (q (q (w 0x1e9a92fc7711ba2 0x17c61cd87570be2 0x38228dc51b0c7d 0x17ac3ab40e18606) (w 0x17ae06880d50b42 0x179491780db0ead 0x15542f585790af6 0x36e328877d0ece)) (q (w 0x42e22f5c77d22c1 0x2c06d51618dce 0x3654730849281b7 0xae628982b8a45f) (w 0x144e0308059167d 0x1672930c76708c5 0x36d2931c5550b5e 0x41fc2484db58f02))) (q (q (w 0x341419c52659d7a 0x4972933c7350a96 0x15542ce525d87de 0x42e2934c7730b5a) (w 0x49842bc526b8dd2 0x2646c5526d8aee 0x49be38b87b69b17 0x12f24fac9f520dd)) (q (w 0x132c74d52719a92 0x114c05184ec9d37 0x114e35985ea8147 0x10a22f5c6650f89) (w 0x146431f4665834a 0x44946bd52738c3e 0x275456583870f5a 0xa3c05451258f1e)))))) (q (q (q (q (q (w 0xa3e2478e0e8153 0xd326d2c1a51b49 0x383e3c083010252 0x49d603d8481145d) (w 0x40d261bc0f7186d 0x3cc53f503581ee 0x49de3be85a094ff 0x2ba67178ae91c41)) (q (w 0x4492710c5ff09a1 0x411c3e14e2f8332 0x19040d28e2ea4f3 0x14e630a85389c5f) (w 0x17ca8fac00d23e9 0x109a069c57501a6 0x3434320527b84f2 0x49fe00589f2a4fb))) (q (q (w 0x3eaa0dac1b50c91 0xfbc7124a4f949e 0x115c5d88d52a503 0x9c2738460a507) (w 0x39942419270a50b 0x13c46c852718b72 0xe4414291ca9b23 0x255a943c25b2397)) (q (w 0x8541aa86c31dd6 0x4c524495783be 0x36148ab4eeb827a 0x5c13f865d215e) (w 0x132c2818aba9b0b 0x35341688ceb16ce 0x1b544a98dd10ea6 0x2aee3b8836f2072)))) (q (q (q (w 0x3502224c0150891 0x42125b3c4910a12 0x2ac26a0c77f090e 0x157c5714ab18abe) (w 0x202a571c4d104e6 0xd0617c83250682 0x8645e682b706a1 0x30cc2484dd18efe)) (q (w 0x231c2858c3389a2 0x157400687690ca2 0xcfc19250398abe 0x118219fc2f90722) (w 0x19cc33784e5235e 0x1dfc06f8c190632 0x1d3400587690ca2 0x157c06e855d0ab2))) (q (q (w 0xcfc81c869281bb 0x19443bf80d701ba 0x4a461940d78ed2 0x231c34983510a16) (w 0x1d5c1cc87a5001a 0x1dfc32882f901ae 0x13948d740dd8ed2 0xc6c5b486730cde)) (q (w 0xd0407680d11832 0xe543d2839901ba 0x1dfc06b87570736 0x35e3b482f90ca2) (w 0x194410c8dcf04e5 0x3aa206ec0d70ed2 0x37441a682730636 0x35c3b482f901a2))))) (q (q (q (q (w 0x37e3bf865101ba 0x79c33782910651 0x37c8af82918ed2 0x19443bf80d701ba) (w 0x158460f40d785f2 0x1ba4267832904e6 0x44d4337849116d2 0x3763b4800903d6)) (q (w 0x3a06fc097103d 0x1a445e6821d01ba 0xbe4328877f0d26 0x350400740dd81ae) (w 0xa44339802b16d2 0x1da417c865103ce 0x1c5c336429181ae 0x1d5c2b084cd08c2))) (q (q (w 0x231c02783510732 0x19443bf8d41043a 0x37406b876905f2 0xa4413980d7001e) (w 0xcfc0f58e9e867f 0xcfe06e87690ca2 0x13c00791350921 0x8643898dd1118e)) (q (w 0x35c17c8651067e 0x1da46e740dd81ba 0x476c58f84d0867f 0xd441cc87570aae) (w 0xbe43478491009e 0x204c19f82730ed2 0x1c143bf80dd0ca2 0xe460f5800e8683)))) (q (q (q (w 0xe561c88bb7001d 0xd0434b855f843a 0x1dfc06e865101ae 0x19442af86928683) (w 0x3763bf80dd01ae 0xd046a09135001d 0x37606b865101ba 0xd0632880d70729)) (q (w 0xe5603586b10949 0x157e3bf848f2109 0x1586007845d190d 0x2d642b083910ce5) (w 0x1a4410c829104e6 0x1da417c877f0d2e 0x3742af834101ae 0x2d648c743918ca2))) (q (q (w 0x7ac339845d09a2 0xbe43bf8291001e 0x157c1a080d70ed2 0x3741c884890ca2) (w 0x7ac22e867481af 0x1acc06b40dd8ed2 0x25640f38c9c81af 0x3032148c76916a6)) (q (w 0x311460d43418256 0x23da1c8c2f9171e 0x42ba22ec8f513fa 0x476c3364561916e) (w 0x17ec8fa46758ece 0x1c4e2ab857b0aea 0x29b2463c54921f9 0x11549354b1f85fe)))))))) (q (q (q (q (q (q (q (w 0xa6426c4bcd8ece 0x345421484250f66 0xe1c89144d99bde 0x42e479991449837) (w 0x1ad41f04c1f8dca 0x1b94364905087c3 0x321e3b38df29867 0x24826a0cde71245)) (q (w 0x389c3e94dcf8032 0x2d2a6e8c78d0e56 0x44ca5a5cfa7196a 0x21344028b33087a) (w 0x1eba21ec6fb178e 0x9ee1db842304f6 0x16141798fc92175 0x32542598621087a))) (q (q (w 0x16165f4846d13aa 0x3f6c4e7854d0879 0x2fa42c283f30f7e 0x135c77e443d88da) (w 0xa946bd45859666 0x2f023dfc9d50c43 0x19e41f04bc18ee6 0x29563b58a5487c3)) (q (w 0x480a4f1c76b13c5 0x4048564be987a2 0x28a62de8a28992b 0x30d252cc12714b1) (w 0x156c8fe4c358d66 0x1d6e3ad92269bcf 0x1b326f9c55d24a9 0x170453f46cd8eba)))) (q (q (q (w 0xa46202829094ff 0x82a5a8c6ab16a1 0x48c77a420b8d52 0x137627284dc9c4f) (w 0x3b92272c6a32279 0xd7478f4ea981f2 0x3bd6234922a9dcb 0xf5277ec6a92461)) (q (w 0xac8f843d58ece 0x3c462dc8f109e3f 0x3c8a42fc06b10bd 0xab40594f238d3e) (w 0x271205ec0c5017a 0x24ca156c9930d4a 0x1a7c4df4c47988e 0x290c77f4f33938a))) (q (q (w 0x8544b0840116a6 0x2594352896e8803 0xecc21b8a629dff 0x277e4ef818a94c7) (w 0x369a7e4c45122c1 0x40e639486930552 0x24e2753c3011d4d 0x1a9c49950518fbe)) (q (w 0x2272856c921210b 0xaa4349465b8cb6 0x42ee3bb874b1642 0x246228ac52d0a29) (w 0x17aa87ec90f0d4a 0x25d2838c8c320e2 0x423c83851238fe6 0x92413f8afea0e3))))) (q (q (q (q (w 0x27f44cd508f877a 0x3434289813ca267 0x1646478808a27b 0xd228afc13d00c2) (w 0x25da8c7c35316a6 0x195c11a5101a202 0x18fc5e38a028caf 0xcda501c9d51af6)) (q (w 0x429a1c4c389070e 0x27ec4d951f181ea 0x36a488a86cd134a 0x1b360f5845f0202) (w 0x1d6c268848d1869 0x394a3adc7710ca2 0x12ac81c49fb81d6 0x1df434881eb03c2))) (q (q (w 0x1acc85c8dd30ca2 0xdbc73144ab8ed2 0xb5e2a182d69b53 0x394e4fe81171339) (w 0x40e6297862d0c91 0x35ea82cc4f720b1 0x9ca27ac4f509e6 0xbfc8d88a7521ae)) (q (w 0xa943444a758696 0x455c2524689853a 0x1abc7df50d7894e 0x36666cc92649f7f) (w 0x381a8fec08524b1 0x7f44f452038c06 0x17d46f252278d4e 0x290c12e4de58aae)))) (q (q (q (w 0xd9e1b381e11e0e 0x2c026b3c5b91acd 0x2d946e34b0189aa 0x1dc4360839c9b8f) (w 0xacc8988222873b 0x43fe5eb90fe8567 0x1252898c3590f15 0x1d545e9522b8d7a)) (q (w 0x120c7f65231986e 0x3c3425690149fdb 0x155c2fa8e04a02b 0x495664c84b89c0b) (w 0x3e461b801f1df1 0x3948a652598ed6 0x3be2935c2f901ea 0x152c7d752898e7e))) (q (q (w 0x4a2e2b585670a92 0x3a1e09285b91d0d 0x2012551c2f91545 0x65c32c8825191e) (w 0x4f402e82c8a51b 0x224c401880510a2 0x43c0858acf196a 0x36946ff83a5076a)) (q (w 0x3bac8c943b5834a 0x43c94683b4a51f 0x230c7d343b59bfe 0x408468c82091086) (w 0x210e651838b1e76 0x30e41d38d191695 0x210c13c83ef0f1e 0x37fc087928f04f2)))))) (q (q (q (q (q (w 0xfbc64b8acf196a 0x210e1da81a51b4a 0x31a25a5c69f1a41 0x371c1c84d21888e) (w 0x1cc46c08d209b4b 0x1aec6b546af8d5e 0x3b0c4108c409a43 0x1cd42a4854b0992)) (q (w 0x4dc6be813c9b8f 0x4086079815e9afb 0x190456581772249 0x1efa0bbc61d1fee) (w 0x408c46147bf8c3a 0x230474780aa9fef 0x3a1c8a05023910e 0x144c8f184a6a283))) (q (q (w 0x1c0445d88bd10ba 0x478e45990ae917b 0x350a562c1b71589 0xc5419b446988d2) (w 0xf1e17083c6862b 0x350e26584cf0c21 0x1d44708801f15c1 0x15864278560a51b)) (q (w 0x3582947d15f0991 0x4a4645b84c90dc2 0x1ec2949d2330491 0x4a563c78b331836) (w 0x34ea94bc7671ba5 0x27c5854d3b8d62 0x9cc5908b149617 0x1bce3798674962b)))) (q (q (q (w 0x13228d3c0ef234d 0x136432252999b22 0x18fc26b87ac89b3 0x15040468a2ea537) (w 0x4a764279290945f 0x1cc419c8d450d0d 0x200a6a2c7350a8a 0x1b9c394529f87da)) (q (w 0xa4e1498c02a543 0x1a9c7f98c850675 0x3832601c3ef03fa 0x10c1124c859ef2) (w 0x4a8e67492909c1b 0x6d288dc10f2235 0x3f447ae41b58c06 0x14348084fd18226))) (q (q (w 0xe7e3d2839ea023 0x4a967d48aa513a1 0x369a32bc1f50cad 0x1ddc38186510d66) (w 0x4aa64ac8922a54f 0x1f0a783cf071245 0x34b61f781fd1a5a 0x3632955c117126d)) (q (w 0x47dc26852ad8216 0x1acc19f4de79bce 0xfcc1c751f78ca2 0x2dd21c7c79705e6) (w 0x16c464247978332 0xe42642c77d0906 0x4abe39f874706ae 0x32fa899c1172265))))) (q (q (q (q (w 0x4ac61a983d3147e 0x12f2822d04515fd 0x49414752b3a506 0x1e6e3cd8922a56b) (w 0x1dac0a481432461 0x37ae17a8dea8287 0x48c617c83571d29 0x281a95bc681164d)) (q (w 0x3d943e352b981fa 0x15aa95dc3e70f72 0x1c0c1f052bda15e 0x4afe157822487c3) (w 0x42c08786e31491 0x7f45878f2b07e6 0x80c5bb82a68dc7 0x4b061fa829f0df6))) (q (q (w 0xa9a961ceeb18f5 0xa7c37d8203196a 0x2a5c27f429f87ea 0x3362153c7a10c62) (w 0xa748b24a978756 0x4b1619c83370712 0x1974963c4db1b0d 0x253e4a787d2a593)) (q (w 0x15ac00b865d1b0d 0x456a6c3ca4916f6 0xbb42bf8339053a 0x1de43188e7ea2b7) (w 0x291e2ff8a46a597 0x2bda966c481096d 0x152400a84d5021e 0x4dc322813d0a96)))) (q (q (q (w 0x6642b3856b0c82 0x32066648c8095ef 0x33263b58dfb07c9 0x4b3e07281211c25) (w 0x6f21b3d0d506cd 0x6f60ef89d305c6 0x12e2171c3531245 0x1bd286ac0510086)) (q (w 0xefc48244e989d2 0x4b4e8e4892ca5a3 0x26bc96ac9fd1345 0x39ce21b8e72a5af) (w 0x4b6648989fd1221 0x4b6e0218041068d 0x134237ac26d0de9 0x492467f52dda492))) (q (q (w 0x1e042d88129173e 0x291e2de8a46a5bf 0x15ac3c285490155 0x62491e8190a5c3) (w 0x2f0e5e18922a5c7 0xfda69ac7671a69 0x9fc187486b90d6 0x4b9e1de824925cb)) (q (w 0x34321b3c3671f41 0xf041d68bc723a2 0x193434f8acb1076 0x18743c789a9134e) (w 0x10d28e8c61f0c32 0x355c094800f037a 0x6f61a982f914a2 0xeb41f38bc70f85))))))) (q (q (q (q (q (q (w 0x2b2c0de883b0782 0x474440b89331262 0xb9436b840106ce 0x18643c7813306a6) (w 0x149479686e086cf 0x19148b8840189ae 0x1ec432a83c11666 0x187c1b389210032)) (q (w 0x1fcc0cc8b990c3a 0xd9e3c789231252 0x64c21a82e9119d 0x45c414084010c8a) (w 0x19541d082911666 0xd4c49080190f62 0x20ee30f861d0f1e 0x4a454c84b10b4d))) (q (q (w 0x3c5a98f8f0aba 0x29441e989d3037a 0xd4c7b289050f02 0xb9436b861505f2) (w 0x1ee449487f31076 0x248c1b38e2f0266 0x4a6c50141bd926e 0x2b2c1e083ad02ee)) (q (w 0x399411141778f1e 0x28040078e1306cf 0x435474d84648963 0x3e5c2dc84b11aee) (w 0xbe43c08127069a 0x280e0f291f09077 0x20ec24285290bd1 0xd347cb85b90962)))) (q (q (q (w 0x12c617c8781024e 0x64c12b80f1212d 0x278c50184b09077 0x32fc58b89590522) (w 0xd4c3c081271f2e 0x1902258c7b905f2 0x3d941a98ac51076 0x1ee449188e90962)) (q (w 0x95c5ed92b09077 0x1ee47b283531db2 0x31f456549598326 0x95c1748a0393aa) (w 0x19040c9895901e2 0xd4c7b2883b0b8a 0x248c47484b10f72 0x3c63f989290fe2))) (q (q (w 0x64c41dc7b91ed5 0xba412b49598962 0x7945a9883b086a 0x7961a98aa523e2) (w 0x205c0f281752249 0x12c40788f6512b2 0x10640de893711d2 0x1ee449189290fe6)) (q (w 0x6f61b3800e81e3 0x17743f980f1125d 0x79603a800e81e3 0x3a078c7eb01e1) (w 0x394c4d44353803a 0x12c608b892c86cf 0x269a41dcf851349 0x21144354959a266))))) (q (q (q (q (w 0x4f254cc9d510d7 0x479258bc06b034a 0x248a709d21b21ce 0x435606b8f2d96e6) (w 0x24da8e8cf031259 0x2dcc49b50d5a1aa 0x2c568cf8b14a3cb 0x249c49287e521a9)) (q (w 0x1bcc26850d58fe2 0x3d0a379cb210f42 0x1cbc6cd519f8b76 0x4ac64fe89a4a3e3) (w 0x37d2974c5bf125d 0x319a2f1c7a50bc6 0xedc42747a5839a 0x47c68f8830a98cf))) (q (q (w 0x248a5f3c40d17cd 0xd8c49052eb8032 0x1cf471a8938a5db 0x2aee3838abaa5df) (w 0x1ca2978cda31215 0x221c70946f58dea 0x4bd65348df6a5e7 0x4bde38284890d29)) (q (w 0x369617c80ff1b49 0x381c3a88e0914d1 0x5f452c52b9a572 0x1aec3b8919f024e) (w 0x24b4492836522d2 0x29665b992ea82fb 0x1ec28cfcb3b1245 0xd6417c834111da)))) (q (q (q (w 0x435452c919f0ebe 0x2dac4909169124a 0xd0400748ed8f1e 0x85470782f912ae) (w 0x2dac796892506c6 0x24dc0be892d11da 0x2b745cb417d8fca 0x76455d436396d6)) (q (w 0x17446d28ec91a9a 0x1f948b4863b21aa 0xd643c582f90fe2 0x1aec3b8875f124a) (w 0x24ac797893091db 0xd640be90d51e1e 0x24a41b18923124a 0xe446068a5692af))) (q (q (w 0x3bd45d44a5985f2 0x245c8308a590212 0x368c3c7861d0cf2 0x24a44ab85d111da) (w 0x248c3af83590f16 0x160430e8b9706c6 0x1aec86a877102fa 0x1fc449291690c76)) (q (w 0x3b34320417d96d6 0xd645e7839d1eca 0x2dac3ed892522d2 0x2b7449b417d82fa) (w 0x5f41b1892286b3 0xd8e5d88a2282fb 0x1d7c4918add16d5 0x5f63f2893702fa)))))) (q (q (q (q (q (w 0x24e21cec75f2261 0x36e20bec7db02fa 0x12fa476c75f0ee2 0x2b4c8ee80430e36) (w 0x1c6e328817d065a 0xca24abc75f1b51 0x792511c2fd01da 0x469c8d240818102)) (q (w 0x185c8f541e582ae 0x15542d6857494b3 0xfa487a4abb8eba 0x376c0f08e9e95a7) (w 0x38e44784bcf8ca2 0x1f6c3f88939181b 0x16fc47c91ed1202 0x5f44a98e6311ee))) (q (q (w 0x16fe47a875d0d86 0x459c2df8ab31255 0x34722dfc6c30ee2 0x25e4559c3b31596) (w 0x1d6449b89571246 0x24e26d2c3791cc6 0x24dc6d287db1e06 0x497c73186f70eb2)) (q (w 0xde48b487f10d86 0x5f41978d1c8eb3 0x1d642e689290b7e 0xcbe5cb892d22d2) (w 0x1d660be8e391a39 0x16fc2b1832f08b9 0x11765e088e8865f 0x1f1a2dfc32f0d86)))) (q (q (q (w 0xfbc2ce8da58c2a 0x4240f98d469b53 0x454a6a3d1491632 0x7cc5684db9a5de) (w 0x1cf417687710d26 0x5f46dc86c322a6 0x4846d28d789cc7 0x36a43478f93001e)) (q (w 0xfbc73186f70e3a 0x1cf439f8fa31b72 0x23a41bc85bb22a6 0x5f43b885bf1246) (w 0xcbe5b5832f0d86 0xcea1bcd2b11331 0x41122dfc3371bd6 0x3324491468f8766))) (q (q (w 0x36961de923e9993 0x24826d4c5572495 0x3472347c9230d1e 0x36e65b5817d07de) (w 0x24b45b5875922d1 0x1d6435d845c8eb3 0xcbc5b58db90d1e 0x4a0446b432f82fa)) (q (w 0xcbe1978b9688bb 0x207a347c60d1225 0x1e7468e43a5874a 0xcbc46bc17d0eb3) (w 0x1c1c5714db98d82 0xbf428591f71f92 0xcb43b8800f23ba 0x194489a875f02fa))))) (q (q (q (q (w 0x121c38d4ae38d82 0x251400c8ddb15c6 0x1b044ab832f1b72 0x24fa38dd1691246) (w 0xdac19780191636 0x16043af86c10f16 0x1d442ce86151cce 0x255c0be832d1c62)) (q (w 0x1c6c8b487710906 0x44c496436b9246 0x25ec68089148e37 0x43a44a64ae3926e) (w 0x36e626f91889637 0x3edc6f5cb9b1349 0x1d442aa84910a16 0x119c0078cb30a8a))) (q (q (w 0x38c6927832f02fa 0x1dc465987511a41 0x38c44ab817d065a 0x3a6a690d24f001e) (w 0x44a23e5c4630f96 0xcbc4ab817d0eb2 0x398e35d892f1c63 0x38cc55d87cb0d29)) (q (w 0x1dc4731855524d2 0x1f2e35d8d210012 0x1e2c2bc831b1d3d 0x2aee32887710ebe) (w 0x1d6e38291db0eb5 0x398e2bb831b2229 0x407455d85570eb5 0x1f2e69086bb0f96)))) (q (q (q (w 0x2f8e5f191db1cc5 0x2f8c6f58b9b2251 0x3484247848d0aae 0x255c2a287cb08ce) (w 0x2692246c32f02fa 0x38c44a3898b1e62 0x255c197817d0d76 0x2f8e69087cb091e)) (q (w 0x194435a8abb0d25 0x1f2c028848d17c6 0x25e2246c7711a42 0x1a5235ac78f20de) (w 0x471477c47cb891e 0x24fa55dccb30202 0xee44894b1b9636 0x1fbc2464be392f2))) (q (q (w 0x2692246c36b1246 0x23b44914cb3a252 0x9cc18985e291db 0x1c1c38b8dd30cea) (w 0x47dc32886bb0ebe 0x178c6ed8ae28bc7 0x19d63ed893924ae 0x644a68b1b1595)) (q (w 0x24e433a8ae30f3a 0x23b435d87e50fb6 0xcbc24687f10fde 0x19d60be892312ae) (w 0x1224320861524d1 0x6943ce8cb309a2 0x255c493817d065e 0x24bc3ed89390d76))))))))) (q (q (q (q (q (q (q (q (w 0x37d2476c7f10fde 0x9c417e85591552 0x1c147e18da7001e 0x1dc44a386cd09a2) (w 0x1aec197817d065a 0x1c142f146cd8ca2 0x1e2c47686cd1bb6 0x1d7c3b886bb0fb6)) (q (w 0x17ec30587ef12ae 0x248c24686750c1a 0x26c400c8948891b 0x19d68bf859e8bc7) (w 0x2ab4085913d0f8d 0x251a366c1a507de 0x32cc3ce898b1e62 0x3de433a47059246))) (q (q (w 0x23b627e8a128ceb 0xcb430a895b0ce9 0x251c4bd8cd7087e 0x1dc44c589371332) (w 0x178c6e7817d065e 0x12341b587050b02 0x1aec3f887e50fde 0x1f6c49c8957065e)) (q (w 0x248233ac17d1246 0x24a4366c9270d9a 0x374c0f5846109a6 0x376c37b87171686) (w 0x5f44ab832f0fe2 0x24bc3af87db1272 0x248c1b586750fde 0x4cc89d436b891a)))) (q (q (q (w 0xde2246c36b065e 0xde61b5848d0b92 0xde41b585b3125d 0x9843258c6a86f3) (w 0x2cf2246c2171f46 0x486c64b8d3f0cb2 0x3b022d9c3ef0f32 0x4ba41bc45c983e6)) (q (w 0x1e1c46b437986d6 0x19d61bc836b065e 0x155c17d839b073d 0x1c1c3ad859304e6) (w 0x19448fb8ddb1e16 0xcb43b885ad2252 0x248c3af832f02fa 0xe6e35d837906d6))) (q (q (w 0x1fc426884d30d99 0x2d6437b845302fa 0xe6c2e8875f05f6 0xdac19781330cea) (w 0x47dc13984970c76 0xde46ed87071246 0x4a3a1cfc7710ca2 0x276454086410c3e)) (q (w 0x25344a181a507de 0xe7c00c8949127e 0x1fc419783791246 0x125c33a839b02fa) (w 0x294a1cdcd1d0fca 0x44ac022800f1a72 0x1d7c1088ceb1d6e 0x694491836f0ee2))))) (q (q (q (q (w 0x5f45b583ef065e 0xde41cd87db1272 0x3c10b87ca873f 0x453c13146cd8d86) (w 0x1b3438e800f042e 0x3fc07d80e90ba2 0x1d7c099839f227e 0xdbc24b863b06d6)) (q (w 0x2dac19781a51246 0xe6e1bc839b0d86 0x248c1bc875f179d 0x1f6c208439f8d86) (w 0xe6c3f8817d065a 0xcbc90b817c8737 0xe6c5c98aac8823 0xcbc08983790fe2))) (q (q (w 0x144c20845d182fa 0xde45c986792212 0xe6c3f8817d065e 0x37b4691888b107e) (w 0x5f408985d11dea 0xcbc3f8839b1726 0x1ad44d6441186f2 0x1bdc6cc87e51272)) (q (w 0x5f420891291bb6 0x125c1bc8923065e 0x1e3c83744118fe2 0x17446fc891c8ba3) (w 0xf8449c46b580d6 0xcbc1cd817d0d6a 0x1f941bc8ddb0dee 0xcbc20885810032)))) (q (q (q (w 0x243200cc3791246 0xe6c03580191bf2 0x661bc832f0fe2 0x25341f0c5d11271) (w 0x376c3f28e350dee 0x174649f817d0ca2 0x248c2e88b450bc5 0x160419787f10c76)) (q (w 0x16b400c894306f2 0x26fa00cc36b0822 0x2d144be89171a02 0x25dc68089108823) (w 0x34044bc437586ea 0x1e742e8c9ad1226 0x24e420883750b5a 0x5f41cf87db0fca))) (q (q (w 0xcbc3f8839b06d6 0x6600c86c306f2 0x376c71a86f707c1 0x1f9449b817d0ca2) (w 0x294c546437586f2 0x2b2c2e883a113a6 0x44a41b787db1272 0x1fc4491875f06ea)) (q (w 0xcbc1bc87e5126e 0x24a41b585b70d82 0x25e21bac0190cea 0x25d435d85b70eb2) (w 0xcbc0be87f106ea 0x6600c837906d6 0x249a0bec7f112e9 0x1fc400c8b971566)))))) (q (q (q (q (q (w 0xcbe1df87ae8033 0xdae1de91190f5d 0x27ea1b7c36f1245 0x255437843758c06) (w 0x4a7a1bcc53508a2 0x115c896439b87d2 0xf863068e06873f 0x15d21e9c3d31245)) (q (w 0x155476b4411a3b6 0xf4419145d18ee6 0x3f0449145e383ce 0x1ad630d863e8ceb) (w 0x39a235dc0f31569 0x5620d9c1b305d2 0x248a360c0f30b5e 0x18409c46c398c6))) (q (q (w 0x1c160bb91248d9b 0x248a38bc6bd1cb9 0x187c31f471d9416 0x11f473c475989ea) (w 0x1ec40578b328eb7 0x187c30c878f0b0a 0x1d7e9499032815f 0xf562e2845507a9)) (q (w 0x248a3b8c3ef13e9 0x476c85c40ff81fe 0x343a3c3c7670dca 0x18c4917479d8c36) (w 0xbf449147af899e 0xd961b28db285fb 0xa64817919d0615 0xdaa3e5c4250852)))) (q (q (q (w 0x14c4182436b8e6a 0x11b435288dc91af 0x10243408b0691bb 0x59c407493f9f12) (w 0x203e0cb902e82cf 0x10a46cd827721c9 0x38524a1c3af2466 0x4946a949498d72)) (q (w 0x97c18d8262929b 0xf5e1eb892292ab 0x248a0ecc1d91245 0xc8c491437186e2) (w 0xc9e19389228647 0x248a1a7c34f1245 0xc94491495793a2 0xf261e48922864b))) (q (q (w 0x248a1e8c3d11245 0xca449140f981f2 0xc8619089228653 0x40a4adc9d31245) (w 0x3ec4914103860e 0x41e183810681f7 0x248a074c0e91245 0x3b449140e581ca)) (q (w 0x3d607a892281db 0x248a080c1011245 0x1d94491431b8636 0x1db6183876c8ecb) (w 0x248a3b5c76b1245 0xc7c49147698ed2 0xdb61b68922863f 0x248a0efc1df1245))))) (q (q (q (q (w 0xd5449149d1940a 0xd5e1ab892286ab 0x248a17cc2f91245 0xc5c49143138626) (w 0xbee17d8922862f 0x248a1e5c3cb1245 0x78449143cd879a 0x79e0f3892283c3)) (q (w 0xe0a0f5c1eb1245 0xc1c1bf4383860e 0xdf6183837c86ff 0x7c20f6c30703d9) (w 0xc1c1bb41f1860e 0xc6618c892286ef 0x248a18ec31d1245 0x284449143db87b6))) (q (q (w 0x27d654f892293a7 0x248a502cb571245 0x2fc449145938b26 0x28465fd89229417) (w 0x248a546cb051245 0xf644914a9f971e 0x2aa6610892287b3 0x248a559cc151245)) (q (w 0x304c4914ae397a6 0x2c6e5fe8922960b 0x248a59ecbff1245 0x309c4914b4398b2) (w 0x2e3e65f892296af 0x248a5e7cd571245 0x33c44914bd3993a 0x2cb6596892297e3)))) (q (q (q (w 0x248a433c8671245 0x295c4914a099412 0x2fee6a6892294af 0x248a5fecc651245) (w 0x334c4914bff9b5a 0x305672689229827 0x248a610ce011245 0x393c4914c279bf6)) (q (w 0x318e77b892298b3 0x248a500ca011245 0x3a544914c659dce 0xf7e18383de98d7) (w 0x248a405c80b1245 0xc1c7084c9d9da2 0x32fe6ac89229967 0x248a669cead1245))) (q (q (w 0x296c4914ceb9d42 0x33c6764892294b7 0x248a256c4ad1245 0x3d6c4914d219e02) (w 0x355e6db89229a9b 0x248a6acc3071e99 0x3e74491436986d2 0x315e62b89229b33)) (q (w 0x248a5b1cb631245 0x3e5c4914d9b9ff6 0x36b67d489229b4f 0x248a6d9d02b1245) (w 0x41f44914a7394e6 0x373e84489229b6f 0x248a6edd1211245 0x436c4914c199832))))))) (q (q (q (q (q (q (w 0x27964f289229bd7 0x248a6fad10d1245 0x44444914df9a20e 0x380685f89229bf7) (w 0x248a708cfa11245 0x289c491493b9276 0x28fe51f8922944f 0x248a70ad1391245)) (q (w 0x2f944914e319e7e 0x294e529892297cb 0x248a71ad1351245 0x2fa449149e393c6) (w 0x21ce439892297d3 0x248a4b0c9611245 0x32544914e4da206 0x393e7b08922992b))) (q (q (w 0x248a72ec3072421 0xc1c7884e63a14e 0x2f065e089229ccf 0x248a6e5cdcb1245) (w 0x493c4914e699d52 0x62e183818a9cf3 0x248a74ad1d71245 0x47844914e9f9e8e)) (q (w 0x2a1654289229d43 0x248a6b9cd731245 0xc1c7524a5594aa 0x37266e489229d4b) (w 0x248a06bc0d71245 0xe4449142918522 0x37606e89228723 0x248a4efc30713bd)))) (q (q (q (w 0xc1c389433f867e 0x3aa618391f48e27 0x248a628cc511245 0x463c4914e059c0a) (w 0x12ae25589229d5b 0x4a32551caa31245 0x4a244914eb7860e 0x3b2693589229d83)) (q (w 0x248a768d2591245 0x48c44914ee7a54a 0xe761ce89229deb 0x248a77bd2af1245) (w 0x50c4914a239446 0x3be618392248287 0x248a780d2cf1245 0x2aec4914f0ba3ee))) (q (q (w 0x32ae65589229577 0xf522f1c5e31245 0x25244914307860e 0x248e4aa892287ab) (w 0x2b3c65a88931c95 0xc324a4c19707de 0x5400985690e6a 0x2556087906a8ad3)) (q (w 0x1e3c3e188ed13a9 0x13d482c84a691db 0x3c4663d81389e1f 0x284a638cc71061d) (w 0x3bc8704f2d9be2 0x3d1e0e2830e9e7f 0x404a7a6c0671e11 0xfcc176833923de))))) (q (q (q (q (w 0xfce0e581c5161e 0x3d6e3d182fb0ead 0x322a4b0ca2712c1 0xf2c1944c8b8b62) (w 0x179c0b84f6185f6 0x15543b3841082e3 0x2cf433944118b52 0x29362e08a4c9ef3)) (q (w 0x319a43ec77910f9 0x381c4fc4c67874e 0x15542d58cac9f13 0x3e5e1ab89569f27) (w 0x221c73b865f2065 0x91c8014e77833e 0x12dc394859904b2 0x113c36b86f70982))) (q (q (w 0x488426889210f82 0x18541d982490db6 0x16c449887810f1e 0x18bc2aa87811dae) (w 0x249c49c89370c56 0x4b7c31785331c82 0x37842d88e791f1e 0x390449b42478fe6)) (q (w 0x13b436d91f084b3 0x3a541d9800f0046 0x249c12c8555089e 0x91c2998a470fe6) (w 0x9662d8855510da 0x13040dd8727017d 0x9c4059853d0c92 0x17cc00e802302de)))) (q (q (q (w 0x134439d85770c56 0x480c7d98df708ae 0x1e0476b85b110da 0x96412387f30aaa) (w 0x16c42aa886d001e 0x2e0c4994023848e 0x375a0b7c5550b62 0x96624282479aaa)) (q (w 0x249449b92d113c1 0x9647c48a4689db 0x113c2aa8a290e72 0x13b212cc5b10a66) (w 0x155474a8e410046 0x96612c85b1089e 0x39742d280d309a1 0x16c439c87431bee))) (q (q (w 0xc8a069c2590aaa 0x1c9c05f80a9194e 0x31246b680470702 0x121475587490b3e) (w 0x1fcc29e85b11bce 0x492467f85a28153 0x13b62d88de7025a 0x12142d885a51809)) (q (w 0x1fcc05481ba8a67 0x964011853d0c92 0x16c42aa85751bee 0x40c00785330b36) (w 0x13b439c87731bee 0x96401185550b62 0x18ac0698e7e8153 0x39e406885a509a2)))))) (q (q (q (q (q (w 0x2a412c85b1001a 0x3c09285328153 0x34e12c8fb301ce 0x1c642f9851509a1) (w 0x14f432484bf0302 0x14cc2cd8041008e 0x9642aa85b1090a 0x3c3a180d30152)) (q (w 0x2a407585b11c0e 0x2a407584ed01a6 0x964011855501a6 0x379c45385768047) (w 0x155401185790e72 0x17ca054c5b104b2 0x13443158e7f01b2 0x1ce439d8ed70152))) (q (q (w 0x16c412c80230af2 0xeac8ad40238aaa 0xc340e881d313c2 0x2a6498893705da) (w 0x34e485866b12e1 0x2b2c49b40a98152 0xe840c0c93901b3 0x2a48778c4913a2)) (q (w 0x3e4c31681091962 0x16c430180c719fe 0x13442d280d11df6 0x18042ff92df0bea) (w 0x1fcc1c041bb8046 0x48405481bb10ce 0x31c96f85d10212 0x34477d85b10c06)))) (q (q (q (w 0x17fc2fa84d10b4a 0x2e0c49980230c02 0x17fc2fa84d10b62 0xd4a054c5550046) (w 0x6ee2b984b91d56 0x24944988c831241 0x2a409680411892 0x16c423e85a51ce2)) (q (w 0x5bc2aa8ed70f02 0x6ec503800e82df 0x6ee23e8cb10aaa 0x1bdc28a80470259) (w 0x18b42d280a902de 0x155476b878108fa 0x11c71681ba808f 0x2a401185b10c5a))) (q (q (w 0x8e0118d9d0a7a 0x22cc402858b0dc1 0x2f1c401884d1ac2 0x1a0410282f30b0a) (w 0x30e437d833b066e 0x3e32023c6a5192e 0xdb419040a99fa2 0x374053412d81ea)) (q (w 0x6bc0db83d11f5a 0x1164731802f167a 0x42840f58d99010a 0x29e7618c38805f) (w 0x2ccc30c8281178e 0x35c97540dd9596 0x167c0a2832682df 0xc9a0ddccb121de))))) (q (q (q (q (w 0x361a102c7390e92 0x9663c7856b0f0a 0xd4e5bd8c8d1b0d 0x29020cec19d0a41) (w 0x1cd42a583391b16 0x14560e2909089db 0x114437386c90cd9 0x16e409281568a67)) (q (w 0x136c6e3459b80f2 0x26b22e8c5670ad6 0x17ce1d983b10d1e 0x8f22facd070c81) (w 0x784338468f80ae 0x1b2491447398da2 0x229e2ac8cba8e87 0x2e1a4e8c39b21f1))) (q (q (w 0x8d2503c3b314c6 0x1cc42764a298842 0xa841528b0e948f 0x2e0e17e832494c7) (w 0xcec01d82f50235 0x7f43538cfd15a2 0xfbc42489ed1036 0x301607992229037)) (q (w 0x22e22f9c5f312f1 0x22e674289dd0b8a 0xc1a624c4df0c25 0x36e445c43078d92) (w 0x12f2183c3070aae 0x1d9c3688a1f09c2 0x155c3a885c508aa 0xc1c45c8e8513ba)))) (q (q (q (w 0xc1c6dc8c14860f 0x1302183c5571172 0x95c32244e19b56 0x145c602892f1173) (w 0x487427085410a7a 0x1b241838e850ece 0x26b2183c4550b8a 0x1912270c9130cd6)) (q (w 0x233647388cd0346 0x287e4718f091201 0x23e2602cacb1371 0x305648a88db1e12) (w 0x287a465c8cb0c89 0x233402a83070cd6 0x14a426885f9182a 0x145c26f853d0a82))) (q (q (w 0x115425e84b700aa 0x34a25bc6c9060e 0x1dbc643877f1492 0x184c2ab85e51c2e) (w 0x125435b8fc90386 0x1d9c2c0811724ae 0x4f2069c63b096e 0x2ee2466c6451586)) (q (w 0x287e73884551c82 0x2404466c1991199 0x1154482866b143e 0x23da561c6c9060e) (w 0x34c5618913119a 0x34e364830708aa 0x48ea300c6011075 0x125435b883b8386)))))))) (q (q (q (q (q (q (q (w 0x12dc4db891524ae 0x4f2300c0d30c02 0x2343f988cd9cde 0x19b400f828d03da) (w 0x11543b387452296 0xa3645f80550d92 0x258a561c651235d 0x292409e890b032e)) (q (w 0x7b412a8243069a 0x2ee602a81c30506 0x233602a808d1199 0x24439086470181) (w 0x2ee43388293119a 0x3c72b80d101aa 0x1b2429e8ebb060e 0x125428687f308aa))) (q (q (w 0x37942ff828d1586 0x24625b8601117e 0x21c00e8eb71c2d 0x24447440d588aa) (w 0xc1c30088bf01aa 0x1b6c19740918d92 0x1d144dc866d0f1e 0x11543b38d0313fe)) (q (w 0x1bc2146c0230aaa 0xa4e2f086131076 0x1b2406a8e5d051a 0x245450f89b71df6) (w 0x34c0488023060e 0x3bec068828c865f 0xa3638f867081a3 0x1784068800f0052)))) (q (q (q (w 0x245419784c11892 0x3bec0118a1f136e 0x1b2422a80d30122 0xa414684c08123) (w 0x3bec3648455003a 0x246c76989ca81a3 0x397457489ff1392 0x155477d830701a2)) (q (w 0x8c50f829281a3 0x339c1bc81ec81a7 0x1bc436487db0f16 0x2724069891a851b) (w 0x1bc4260801f051a 0x17842cb86131892 0x8c2418a1f01a2 0x12dc36484550ece))) (q (q (w 0x3f2424a40d18122 0x24449a40d38996 0x1fbc3f292568123 0x3440488019092a) (w 0x22fc3094091896e 0x3be43a8807b0a66 0x3aa43898e171d06 0x11543b380910012)) (q (w 0x40a048c6c9060e 0x15dc3a88559238e 0x11543b380910aea 0x1342048c6c9060e) (w 0x3c299807b1c8e 0x27ec3a885571966 0x11543b385751626 0x49d2068c0910d92))))) (q (q (q (q (w 0x1344659800f0a52 0x40e36484550ab2 0xa3626885292599 0xa3408189f91c2d) (w 0x244068860b0bf6 0x1d0a149c4550d92 0x3442fd829301aa 0x24636484550122)) (q (w 0x1d441468e35001d 0x3fc55a8e171b52 0x2446b986c90ece 0x35cc00740d188aa) (w 0xfe206ac4550122 0x2822146c28d0a6a 0x352149ce350ea2 0x2441498455051a))) (q (q (w 0x232c47c40d58d92 0x236c0328946851b 0x145c14688b9122a 0x15046f280d1060e) (w 0x1b24149800f07f2 0x35422a80911ae6 0x461438d896880cb 0x1ce43918922865f)) (q (w 0xfe4022805100ca 0x385c6b98293001e 0x1b2404880d50aae 0x95c46d406588aa) (w 0x145c146813d1f2a 0xc1c03284bd00aa 0xfe42a08de501a2 0x35cc14980d5001e)))) (q (q (q (w 0x19622a86c90122 0x191447481a3119d 0x24628b8541060e 0x24ba068c3b321d5) (w 0x24603285bd0122 0x35603285bd125d 0x3942146c07b0dd9 0x14243f08fab06fe)) (q (w 0xa36384828d0976 0xd42149c4310691 0xde625d80430082 0x19c21fcc04f1d21) (w 0x44ba218c6e903ce 0x86e139800f0436 0x1b9425bc6db2181 0x165e59989ac8a6b))) (q (q (w 0x17ce4d687eb0be5 0x19c40e18a490e71 0x17fe36484550a6a 0x14d433881c31491) (w 0x1a1a300c6c908aa 0x191e0fe823922b2 0x1bb64a289a90d4e 0x44c35381fd0151)) (q (w 0x3bc40fd8fc48153 0x3acc94d8b2714b2 0x187405489c50f1e 0x45c24b89210226) (w 0x240471c87048153 0x1bb408b861d0152 0x192c0e185ff0c02 0x14d433690b90ce2)))))) (q (q (q (q (q (w 0x1b2418384550ece 0x35404880650b56 0x115432389328153 0x42b449080910d92) (w 0x19fc3d689c483f7 0x1ccc0898b9b0672 0x240229ac7310e56 0x19b436d85350f5a)) (q (w 0x1d9c0fd872b0c96 0x45c18386c908aa 0x23c4836884483f7 0x9dc38087e11176) (w 0x12ec02a823b16ee 0x32a4342846708e6 0x23f48d5890103fa 0xce229ac8eb1206))) (q (q (w 0x24ca2ffc1132146 0x1b6c2ff892103fa 0x192c36d8535126e 0x7ec0e18ae10ce2) (w 0x244364830708aa 0x1d5a0fdc1170152 0xc243c685e11bd6 0x428c3d688f109a2)) (q (w 0x7cc15787e10bfe 0x1ddc7de8587202a 0x382c83f8ebd254e 0x24dc0e189390db6) (w 0x1adc7e490b9179a 0x11543b381fb0ca2 0xc1c19680a90d92 0x1d1443241fb822e)))) (q (q (q (w 0x16ac0fd892c8613 0x49040f041fb80ca 0x16ac49645358386 0x1c6c474460180ca) (w 0x154172825e8c8f 0x7cc09c8dff124e 0x191c47489370bfe 0x45c36486710db6)) (q (w 0x16ac06a81fb0c02 0x17fe22a830700ca 0x17fc49b853521a1 0x7ee300811703f6) (w 0x2a60fd80a91271 0x23c2081c5570205 0xddc5d341fb8fc2 0x17842f387e1149e))) (q (q (w 0xdde53b87a10bf6 0x23a229acd930ce1 0x1bdc8e84557860e 0xb9459986db0e52) (w 0x16ac3648939126e 0x1f8406a809100ca 0x17cc18745ff8fd6 0x1ea484c81170386)) (q (w 0x17ce03285ab08aa 0x18064b880d112c5 0x8fe11f824f0691 0x13443058b93026d) (w 0x1bbc39481090e12 0x180453b8377047e 0x1d143a981c30fea 0x1b243b3866d0ce2))))) (q (q (q (q (w 0x3a2c05480910b7a 0x3542f9855708aa 0x8fe03285c30bfe 0x93e3c687ad126d) (w 0x1d9c3ab82eb0619 0x15b40e1824f0cce 0x1942f9823f0db6 0x26b478989828c8f)) (q (w 0x191c3bd89391666 0x19405485ab0c02 0x17fc06a85f30aae 0x18060e1823f0db6) (w 0x3eac30a8e6f0c81 0x13441468709011a 0x2363a585c306ee 0x2347b28d630c81))) (q (q (w 0x438c4b1408d8b56 0x1adc570808d12e2 0x8fc36d86e70c02 0x3a2c2ab85ff0be6) (w 0x194364830708aa 0x23605480d50122 0x24dc59990e321a5 0x115484c86710db6)) (q (w 0x2d4c149423f8d92 0x1d143a98de90fea 0x142c25b866d0e52 0x12ec004876708fe) (w 0x1b2422a81ed003e 0x24e42e1808d0122 0xa3603285bd047e 0x321c19e834316c1)))) (q (q (q (w 0x13843288b9d0efe 0x134453484950bca 0x15b406a8939051a 0x115400f84bb01a6) (w 0x1942d580910d92 0x23411f81ed0012 0x2d941a5428d8ece 0x1f843e983830e9e)) (q (w 0xddc268850b0a12 0x34c1468a770ef6 0x7b4004801f0976 0x16ac36484550ece) (w 0x1942e183070122 0x3762069c08d047e 0xa363f087cd0706 0x10cc0209239001d))) (q (q (w 0x495c95d8dd906a2 0x2a3c38a87f50976 0x1d143a9828d1272 0xa24159866d0dee) (w 0x2f3437481e90506 0x11543b380d304da 0x2442de85ab0d92 0x1942e1830701aa)) (q (w 0x236046823f1d4a 0x1fac6d890751225 0x158c04681170c1a 0x8fc0e180650b56) (w 0x25c2046c0a9124a 0x25cc08b861d1c5e 0x16ac183896911de 0x23403280a901aa))))))) (q (q (q (q (q (q (w 0x3c425887f481a7 0x170c2d5849701a6 0x34e04680650b7a 0x15b43b3824f1d3d) (w 0x34c3ea808d00ca 0x1ecc49b41e98db6 0x7a43338bf10742 0x15c466985c301e2)) (q (w 0x19404680d30faa 0x1b6c24b8767060e 0x18545d78dd083d3 0x30f448386410d4e) (w 0xc2211fc8e71726 0x3b3438486410c2a 0x8fc30585fb09a2 0x1ecc3d689270772))) (q (q (w 0x185c5d79022847f 0x19046f78cc309ae 0x24cc76686a70c8a 0x192c3dc892111d2) (w 0x19b449b823f124e 0x29dc3b3892d03d2 0x1dec22a86c90862 0x15c466985ab01ae)) (q (w 0x23424b80f1060e 0x24406987d501aa 0x236054892500ca 0xc22054c0a91249) (w 0xa0a069c4150e12 0x19b43388753051a 0x9b47458bcd0dd2 0x1b2418384550ece)))) (q (q (q (w 0x1dec04880650b86 0xfe41bc41e98152 0xaec02584ba847f 0x1c2c168820d00f6) (w 0xbfc570827303da 0x1b2422a823f0ea6 0x7a453b877b0122 0x1dbc1a8404b8152)) (q (w 0x1d9c0f68a750482 0x2a40f48a770ef6 0x1942d5804b025e 0x34c24a4241860e) (w 0x92c3f0838281a7 0x46c41a880d30976 0x4bc1208ae10ea6 0x1b2418384550096))) (q (q (w 0x24403285c30b56 0x2a40f48a770ef6 0x2b8406984ba8097 0x12c0048029003a) (w 0x1942d586c908aa 0x2a40f48a770122 0x12c3288b148097 0x2a4364876703d2)) (q (w 0xc32025c0650ade 0x138423380d3a40e 0x7a612b8640825f 0x138430e812f145e) (w 0x70c03285ab01d6 0x35402589390dca 0x115433686e903da 0x1d9c3648ae10052))))) (q (q (q (q (w 0x1b245708029001e 0x34491b8978825f 0x12ec23380d3135a 0x7b4097821300f6) (w 0xa449c86e50dd2 0x1d9c570866d0386 0x35404886c908aa 0x1942d5804b0152)) (q (w 0x8fc1f38fb881a3 0x13844d680eb001e 0x1d1405480910d92 0x24e43fe80290ea6) (w 0x1942d5804b01aa 0x199c04684550386 0x1bbc0f640d381a2 0x1bdc1f381090506))) (q (q (w 0x18743e087c513ee 0x1b24186872f01a6 0x70c06880a90122 0x35402589390052) (w 0x3c1f3823e8053 0x19ac47380eb0f8a 0x1b243c787530e8a 0x240406880a90122)) (q (w 0x187422a80292132 0x35403285ab11ee 0x34e183804b1206 0x34c07e866b11cd) (w 0xa484c83071202 0x2ccc48f40d388aa 0x18745cc412f8cd6 0x4bc4e6891d0483)))) (q (q (q (w 0x261207ec0fd09c2 0x92e1f38b531f72 0x8fc00780eb025d 0x3f449b8d6f0496) (w 0x19c436d86e901a6 0x1d143a980292132 0x1b2422a804b01a2 0x35404880650b56)) (q (w 0x2c1c2cb40298152 0x10542858fab1272 0x2400f84bb08ce 0x1b6c37286e91c12) (w 0x1d342a285870206 0x2b8433685330e8e 0x1d9c0148f751e1a 0x1942d586c908aa))) (q (q (w 0x2a404680d50122 0x7044f981e88053 0x12ec7b28075014a 0x3c11f848114ee) (w 0x38d43a385590b0e 0x3dd47868dc90a66 0x2442de83070ece 0x1b24218808d01aa)) (q (w 0xbe424b80f108aa 0x1942d580a90052 0x19b418e8fdc8097 0x11543b386e52132) (w 0x12c014808d0d92 0x29dc7dc893880eb 0x473449c408d87ce 0x2963a2877b0cda)))))) (q (q (q (w 0x234052823f14ad 0x1b2421880910ece 0x12c2d582f908aa 0x194054802901aa) (w 0x24d4014c075126e 0x1ca2025c0650b86 0x187477840658e1a 0x2362de853e80eb)) (q (w 0x491a048c61d02ed 0xa44a040a58a7a 0x1d7c21240a99296 0x163408983f681a3) (w 0x2b6c838854d10de 0x3562918da081a7 0x200c68386211501 0x49cc45988b50156))) (q (w 0x182c43140eb8dc2 0x40e3ba839c81fb 0x3aa097c03d040d 0x2ccc94d83870502) (w 0x3ae3c789d50f62 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,220453289377796),(8,2213753419977885687813),(12,2040039),(13,544758906216522944908151144581),(17,123709488275657),(20,125908377215097),(23,567041827403423752361128009780),(35,21104030033898617981571921893212233750),(36,13825794191),(37,15369674953),(50,8707908152267560583343),(54,2109625640724954896890133483814928),(58,572017632325853206),(64,110510717673609),(70,68010268698600647618175121),(72,38388006895679900590964765),(75,563003285440143392),(76,468430992672219143),(81,71334740861516989435453573),(82,8302034749398053027997),(83,314474552969038610054706028588),(84,1035945023558852713),(85,4021840617514677665836),(87,314474552747722727613100793926),(94,62871743399174749788635270),(100,1022374296796299300),(104,14905541237433833062432),(105,1416248422427171174350860178514279040777830425),(106,436900845800923153),(107,127008962437172),(108,16912474172),(109,69823915677937673894011027),(110,2576175535807002440221877250506807),(111,2535541388028047405901083754987552),(112,7748474768760792842387),(114,84122639949876),(116,86321663205428),(117,4686035999657739141193),(118,117107988783156),(120,869295341517209652),(122,84122639835188),(124,117108257234996),(125,86321663090740),(126,64382863906313925882445969),(127,117108525670452),(128,117107988668468),(129,1121523865061089332),(130,7822243731756700311687),(131,7822122130718134927413),(139,139102516093015),(140,270245116848054277),(150,6936736970222039244852),(151,21460573363691889757585447),(161,64382088985431893978685492),(178,1270064574820999191),(179,1193503383168974875),(183,69822218027972258880102425),(184,121508518396059),(188,65288783485251954930679940),(189,69826370846779),(190,136902620020800),(191,4021840617514879008812),(192,17047715900),(197,5111711971772292256281481385705525),(206,53331481567249),(217,7674768878700193783944),(218,68010268680586249578455185),(221,4503229787094710572013413173723188),(222,532374971835372787530464280708),(227,8485894127209840713753),(236,95119098552372),(239,92919806599220),(240,125905424130100),(242,534838459797035636284502196369),(243,125905692565556),(245,125905155432500),(246,774711505958502453),(248,1026915284114505781),(253,140197933613080),(258,1112490274037334068),(259,17531416839961858464342022),(261,3800421132488487018521),(269,609136625549358421578225959044),(288,572010484828708889),(290,833265998501306502),(291,4990007617582904262690735348285575),(292,69827377856572),(296,47832447057945),(299,85771571437601),(300,38388006841628458121338924),(309,220455974060076),(317,563017027993190445),(321,1071984268623061157),(327,8523368657784918950023),(328,1031430430359216180),(335,572013781216280623),(339,631415919036265033522105000068),(342,9298194951023394496617),(348,16040190086),(361,106115355779217),(362,12953534641),(363,8301823051074750234764),(367,7822068058931142991945),(369,106115288719412),(379,311992023466418580665611681865),(380,12282388532),(381,12550823988),(382,12013690932),(386,7674552683927042113669),(387,125908377215129),(388,1148548762098712766),(392,42207248647614553676782130088520089747),(393,101716839407668),(394,391851654649405462),(395,98417364869172),(396,103916265316404),(397,101715899752500),(399,134701248585780),(400,846777896022474804),(401,9002857885867223318580),(402,9002857885867223187508),(403,9002839868169239298100),(404,9002857882567748780084),(405,8486403099393105141824),(407,117659958190103),(415,1044961022799355956),(416,8523364137141049639047),(419,855785096552431766),(423,828757449729155124),(425,4612068863981824417836),(426,101717107875892),(427,101717107744820),(428,138546988458037),(431,6789122479188067024919),(433,69823436044574059461533828),(434,616568496471843373035147133063),(435,1139537163924217958),(436,7859218305039585189940),(437,563017029201076269),(438,101716168220724),(439,136901614182452),(440,136901614051380),(442,9003024536647970824339),(445,9187586561773334364313),(446,9150449853405433495605),(447,9150449853405433364533),(449,9150449853404493840437),(450,14905752932454842638377),(452,33539064520726),(454,772460822158370038920660011595139405365856999921949130756),(455,571990141984759834),(456,609140250887782074881311670324),(458,4464440867097980248089),(461,1751935993403334700),(463,4706088545755149238312969694134405),(466,222852783929048801468572074013),(474,4685909879623900176409),(481,5111771402567281864138860839272596),(483,12483698833),(484,106115557187636),(485,103916399468596),(486,139100906020916),(487,139100905914525),(488,106115557072948),(489,106115556941876),(490,571997516975338937817461235764),(491,103915459944500),(492,139100905914420),(493,139100905775156),(494,139103053660317),(495,1135012671898640437),(496,9335025395928023670917),(498,9002984003701568995476),(505,38385424153325907137044505),(509,4648867771589467684908),(510,106115690905654),(511,4648863265240792809516),(512,32946918298147842523758608),(513,140200686117036),(516,69825297276990),(520,69219305198682468769243342),(523,139650796011693),(534,77077544414117043620905126),(535,14757823148216879308818),(542,2576175538225112369901912153579564),(546,55531042127949),(547,3837377684775725506565),(548,11953868503918762827785),(549,30225949719762040749342724),(553,127008962699471),(558,524930102672417253277450035241),(564,3837359664329499680776),(573,125352446599209),(582,38552297646750837566106188399002820676),(589,8486529200182671515712),(597,589330793846625478553500041268),(598,66498779337646440899985460),(599,74355948493304302285168775),(601,3800421132488084480022),(602,802216581217963559589350285382),(612,224306412503116),(620,37782510936674313141977120),(622,76775349870719781284741294),(626,463926289976598566),(628,1135037413527888044),(630,17282053276055325211179728296827092996),(634,69827377635407),(637,38387453479846891496267846),(639,968384434159108228),(640,161084493905996),(643,7637744768020833730696),(649,1787969185918369801),(650,4021858611570007154696),(653,53332622827537),(656,53331481591825),(661,534852666298923245296348700805),(666,8560320682279046193212),(668,8302025743848334164063),(671,68010268698602296885616785),(681,3837386693622905561120),(687,8560329705974398378119),(688,4021840605968463151148),(692,46732801024005),(699,990910679573102740),(702,109959283810345),(703,34088551882774),(706,4686036001855420047430),(707,117112150016204),(709,3837377671030823395333),(713,103915527053364),(717,7933005263191407755399),(719,999917878962077846),(722,1013428127551529110),(729,314474551308673998739841744921),(735,2287643987311497232388),(740,1148545463832068135),(744,314469716380293918000402497560),(750,1581182),(753,73752924474574033730773044),(756,628947897159993720095716720790),(757,13503588686185123004494),(759,3837251556495415623687),(760,628949711360505988119847649435),(762,1824027674583597088),(766,9335151509363181977757),(772,139103053717710),(775,463926291520200745),(787,311992325771687482215172071449),(788,106113342095388),(794,1008928926910300366),(807,224307217989731),(811,3837170492802037260324),(812,22542136057861),(813,490950090522583125),(815,292758717542432797),(818,436884902009765913),(821,8389042205),(824,1062977070777794724),(826,65289853418943271457202228),(827,21103522817663573781386730943262277636),(836,468430990793498671),(837,13503588675189469765710),(838,9187586561773334503608),(839,3837138962656105013255),(842,1071984270166769830),(844,8486403077402872586264),(848,8265100717856723771444),(855,309515538334610672296990679046),(858,53332153073743),(861,7969952819276588228761),(864,64987621946012021313183894),(865,9002857885867223064628),(870,40133852315653),(881,4685936895723972141081),(888,125907840344228),(889,631425288691045456954275774638),(890,623993719446414914264226988207),(894,9408947490108965724326),(907,1071983719337238694),(910,833201118925619224),(914,8596975459853730431112),(929,8449590689238487695496),(940,69827377766479),(941,65289927291497307480203399),(946,16980549684),(948,16443547700),(949,16443416628),(950,9298276040562678857781),(951,98417364869254),(952,572017630178107414),(962,68727664648261),(963,9335092958719668560078),(964,62870636653085369849487502),(971,436889298781052953),(972,572025876515348512),(973,77078282130749906077515828),(974,436896997912944672),(975,9335151509363249086651),(978,4612172464368526991401),(981,1819489987478298665),(983,77078097834465200302645448),(989,4685972948162437439538),(991,572025878663061551),(996,138555311210687),(997,27203708975713964955967520),(1003,16979574880),(1004,8456732736),(1006,9335025395928627650713),(1011,17046675516),(1019,213856219611140),(1020,14351814601070975533060),(1021,216055242866692),(1023,571992890025566240),(1024,8389099571),(1025,213858904293420),(1026,222652312633348),(1027,3318039),(1028,224851335888900),(1029,7748326147773932134452),(1031,292763115857354777),(1032,3318025),(1033,1044962122311065775),(1034,9408879931166014644374),(1035,12684615805),(1037,1416262035217067225583749476978046786330763288),(1039,3320765255823988736044),(1040,3350807),(1041,3219739),(1042,14905261975772418277405),(1043,3350811),(1047,3318049),(1048,3350817),(1050,3252517),(1052,3350821),(1055,3252519),(1056,139098421985304),(1057,38387158345440414719606809),(1058,216057927548972),(1059,14646976032994075500562),(1060,217707194990636),(1061,51682885181459),(1062,222105241501740),(1063,224854020571180),(1066,1480737233094692327419541605974025),(1067,3285297),(1069,8389009453),(1070,216060075294796),(1071,257522661627167865630718369801),(1073,66498484090639526938181777),(1075,65289853477490067149840436),(1076,3187007),(1077,2361467000100808409132),(1078,7969961829224622252167),(1080,8560329682882506645654),(1081,611611296037914189754841374772),(1082,1148536116775297159),(1083,3252549),(1084,3318085),(1086,9408839394920943370390),(1088,3252551),(1089,3318087),(1091,222657145061452),(1092,14647120165776485146642),(1093,217709342736460),(1094,33249297426088228964261943),(1095,15052948535398095282194),(1096,218259904036963),(1097,1819489987679600669),(1099,3173159765939943784452),(1100,314465183056012789434441646124),(1101,3318097),(1102,6107603012),(1103,1787976884513071108),(1104,3187055),(1105,3318111),(1106,4422080338314117699579800034803847),(1107,604183655912936424537983180932),(1108,70126220505415531740192793),(1109,1134992872366907445),(1110,1026930674324283433),(1111,2213848004917117108228),(1112,2213848004917117394950),(1118,20937592538597162213973322437239185426),(1122,1031448023216103557),(1123,563001636575420442),(1124,4538394495273078022217),(1131,7637659195779623010437),(1134,38387859348748909282779161),(1142,38388006891177951707627582),(1156,139646365868085),(1181,4462585730052564090721055274074164),(1182,4362559541),(1183,38387195238944507204976679),(1185,562985691106353184),(1188,14905541204447812886553),(1189,1035953269896061033),(1190,8523364153085175996551),(1191,631423777755140872551546732710),(1192,76773504597268779843895321),(1193,1121523864994226360),(1194,30239321432071),(1195,9076653869361651695668),(1196,1139536064412590180),(1197,6936804526965497307188),(1198,14942191480071398768646),(1199,105561640116277),(1200,77077544220446314779017268),(1255,463922444504809545),(1256,247607655226182268162763169796),(1257,8117540287063797211188),(1258,69827377741886),(1259,6383316631413488566420),(1260,68726255427661),(1261,905307647540011142),(1262,110511187443849),(1263,41875144485144063628145144922815725621),(1264,4026982453),(1265,7859182273494391136308),(1266,8449478078354129362996),(1267,9408879927867479834831),(1268,3837386676579804168214),(1269,463922444504735766),(1270,4095636594410358423596),(1271,1071984270166614182),(1272,139104865656919),(1274,7969862720892540354612),(1278,712789),(1279,9408839395470833500310),(1280,84122639843380),(1281,58337459990946486665846878),(1282,9002857885867558862900),(1283,8560320643241081315381),(1284,7969952822025367101492),(1285,846777894210412596),(1286,495453140528439366),(1287,977347095474798616),(1288,7969952822025031721012),(1289,3542202753600629358668),(1290,106113677860960),(1291,534845713204365852970920181800),(1292,64987179143083960426365063),(1293,468429892288585764),(1294,8006751703236677795904),(1296,833201119059836952),(1297,9002970478055991173172),(1298,1139527816062410804),(1299,77076068480920418014887988),(1300,31434469661452060592472097),(1301,119307280056392),(1302,468429892288651341),(1304,8486529217774857560160),(1305,106113677860892),(1306,88521223381056),(1307,4021840609816753848364),(1308,2140043014223769698320),(1309,689132662241525788),(1310,86321931657268),(1311,1112492474402766900),(1312,3172948079714691497988),(1313,106115355779241),(1314,106115288473640),(1315,2109625640422907954463209425141764),(1316,3691421732),(1317,7379386762146062336052),(1318,73752776990693435192320148),(1320,7932928714643804070023),(1321,9002857885865813893172),(1322,959370087072161844),(1323,117107988676660),(1324,53332421566486),(1325,990910129816936500),(1326,9408695262688423854230),(1327,8412616123098266935360),(1328,468429891483115525),(1329,61026586763311),(1330,9335025395928627650708),(1331,995415378712182941),(1332,121510330744989),(1333,70125667499474967975755911),(1334,105015844151461),(1335,7969952819276588228755),(1336,74355727132368820700758148),(1337,1139511321576022068),(1339,140200551833772),(1340,8560158546095726952584),(1341,725165861937872960),(1342,88520954478620),(1343,8301994186211859808392),(1344,69825498669118),(1345,950360688727212182),(1346,9408663729242681434164),(1347,9076626847212990808115),(1348,9187586568370605596856),(1349,5704810547),(1350,968391031027605556),(1352,109959484866624),(1353,73752518749803148616515732),(1354,74355690162263947768733721),(1355,8389091381),(1356,314474552378625695109095997484),(1357,16980287575),(1358,118207768879236),(1359,9002839868169843277876),(1360,84122774044758),(1361,7932928714642998607924),(1362,100615582834820),(1363,7416460413525734768776),(1364,9408668240540165390388),(1365,68727664451613),(1366,328785314934104086),(1367,55529364168745),(1368,74357940935342691024519315),(1369,9076626847213594787892),(1370,7969952819276588228756),(1371,65894427121817116365529236),(1372,5704745013),(1373,73752592536779441709293620),(1374,959350843269759108),(1375,117108257235078),(1376,65289410570967669760229521),(1378,65289410719603500095029393),(1379,3578997148809330630678),(1380,139650863194285),(1381,8523849788),(1382,1121498015665127448),(1383,571992890495336480),(1384,571992890495352870),(1385,562985691509088288),(1386,7121289990348647751840),(1387,707149264137011332),(1388,86321931657350),(1389,4095636601008770613294),(1390,69827377504309),(1391,65288783381671362859958405),(1393,604180027954728311956192665652),(1394,8560262140434176311432),(1395,8560262144832491298952),(1397,609122116668293274852361936928),(1398,3800421132487614603289),(1399,702640713217089569),(1400,38387195238940657437827113),(1401,999917329071923353),(1402,3837377660034230853670),(1403,436895896790343705),(1404,4649007398023202455628),(1405,1613909),(1406,68723839262773),(1407,32989040255012),(1408,30226466269133452689842180),(1409,563007134804353069),(1410,8449437545956878884916),(1411,572010484829143110),(1412,8523368657785120546951),(1413,7674624745370176069774),(1414,76473634987712128386293907),(1415,34088551882790),(1416,468430992873914404),(1419,436889300391763993),(1420,571992890495377446),(1421,1022420481855488052),(1422,16712114228),(1423,860288146155643045),(1424,140204578291884),(1425,562985691106377760),(1426,38387195238940657974698009),(1427,4685909891719534927897),(1428,83015275585544),(1429,3726571094801937383432),(1430,8412688192242478899252),(1431,55531042127945),(1432,14026547232),(1433,8523849836),(1434,15905824890),(1435,73753035317191151377686650),(1436,1007701),(1437,68727664549941),(1438,1022418281489924148),(1439,218254266122244),(1440,696371),(1441,9334876752947507666996),(1442,6778691657),(1443,1026930679088848960),(1444,5704687652),(1445,544994935452770372),(1446,73753035317191151377686613),(1447,136901614297140),(1448,4464566976134219612168),(1449,106115691372716),(1450,139103656788032),(1451,8449437541009076674612),(1452,74357940935341591244529842),(1453,8412616117598292582454),(1454,1026930671908069381),(1455,3837251556495415623705),(1457,73751411801016595033145396),(1458,117657945956485),(1459,631424986976031819071848169606),(1460,604184865318429938479321612437),(1461,2039872),(1462,16845348972),(1463,553978492522766369),(1464,53331213426705),(1465,8389140533),(1466,40134926139417),(1467,468430989786751023),(1468,68727664549933),(1469,8389492821),(1470,563007134804615245),(1471,38083524775852071021019158),(1472,69825297080375),(1473,9002857885865209913396),(1474,8389287996),(1475,68725181546556),(1476,436884902009708561),(1477,105565935550637),(1478,1139538264443338916),(1479,9076667383459068690484),(1480,7084252354570109820981),(1482,69825297104947),(1483,2039932),(1486,70126220757660545743331415),(1487,972895730301067411),(1488,14966071328),(1489,328793011515498503),(1490,1753173),(1492,38387896237737305700835372),(1493,8523364151435908800665),(1494,30240126844950),(1496,118209782145156),(1497,3726571094801937383449),(1498,117112149426308),(1499,8560320698775009263749),(1501,75566940623001156706558099),(1502,69825498636320),(1503,8523260544995784310824),(1504,1121523864993734708),(1505,959372835784204340),(1506,9076694401758298259591),(1507,38387490413869084560539692),(1508,3837386689776091471910),(1509,8560302678878136598664),(1511,7932969250889076490292),(1512,7969822193993922060423),(1513,9002880406064718970932),(1514,4990042272347147856988088550359193),(1515,65289410679057909577621637),(1516,609136323133165828765366542398),(1517,105011884302430),(1518,3837386668332527419400),(1519,7969822190145161576581),(1520,9187586560124268249257),(1521,7896071240446439505981),(1522,9334881253798960111668),(1523,9408879910273146044591),(1524,9002880400566489784372),(1525,896273507364388902),(1526,9408708773487305965734),(1527,9076811516241478590614),(1528,5030641754480161604681891822338100),(1529,1035937873579024425),(1530,68010010282024888819695752),(1531,463918595878494230),(1532,9076843046387410083975),(1533,7859141735599918260276),(1534,4624934140076169104380334099824692),(1535,65289410679057909309022260),(1536,463926292795432998),(1537,4503229787092090940668270696914985),(1538,1144037459043811388),(1539,9408812373322910736582),(1540,1040457422433992870),(1541,3837359656632179826705),(1542,475414918952767379477702828056),(1543,4058752127208035786790),(1544,1144019871287713966),(1545,8117535783463565893684),(1547,4058752127208975163439),(1548,8523251547150365147188),(1549,32945590051500394952376348),(1550,117659959222405),(1551,76473561142190688398115016),(1552,76472417308931985159430196),(1553,66497856797758229383905413),(1554,544992186539229222),(1555,73751743860435316169031732),(1556,9335151509363249086587),(1557,463926292258414633),(1558,8523409190730717511816),(1559,9076897086833086054523),(1560,1139534415213011092),(1561,1139536614974365860),(1562,1108012517295775942),(1563,73752444949314401802985605),(1564,69827377872958),(1565,9297978754048064987190),(1566,9298194926832661831741),(1567,9298059818841827450941),(1568,84023517582450822507331602),(1569,125355601207437),(1570,9408668240540568223894),(1571,126459139006569),(1573,32946549349750620708782124),(1574,2109620692289712716710386317246500),(1575,569514685130579030131716055190),(1576,8449568153646620778548),(1577,9371972920119111884869),(1578,824242854582960260),(1579,959367337286344756),(1580,968358592548855860),(1581,3173213809135472132100),(1582,125357748330601),(1583,4464607518428148318249),(1584,7047444454062500708488),(1585,9335065929424986906676),(1586,64382089098022983503421492),(1587,1842040971433844782),(1588,3136320334185749331972),(1589,7859141735599247138868),(1590,486445391383175204),(1591,9076766473646993752159),(1592,46733271146501),(1593,31131979875570177766735876),(1594,752158315597078564),(1595,14160666692),(1596,1040453574143418569),(1597,1787959290313760772),(1598,7121271971551084273725),(1599,4990022472863264961743147158880390),(1600,454916894382882841),(1601,495452590638030889),(1602,71939646596775861007605961),(1603,75566940564456010818404530),(1604,3173083187703512612868),(1605,70126220946838673564442760),(1606,7315562573),(1607,30238717452307),(1608,212949263467218826628199448582),(1609,10133700633),(1610,8560320691626237272116),(1611,34088551653395),(1612,14631444681),(1613,69825498669088),(1614,959351393092788276),(1615,4990042282926429514364092131991689),(1616,37479061866046405432672284),(1617,37478951172067865758367772),(1618,1026918033095172228),(1620,3837386691973973729321),(1621,73752592536779443454320692),(1622,9408812373322977894601),(1623,40134926082070),(1626,69822679752751),(1627,3726625152843020312601),(1628,391843407506776071),(1629,604183655912936430039030988932),(1630,65289927250955564112724121),(1631,968391031362986036),(1632,106113677893648),(1633,3837386691975785865248),(1634,968374535333232772),(1635,19345063877848428137775132),(1636,534855084593248318369779728436),(1637,4648867771589669011500),(1638,125357748953229),(1639,574474001627545014367587459225),(1640,7084252355671836254233),(1642,314456114820962973672685223952),(1643,572025878461554743),(1644,8389099579),(1645,8389091357),(1646,30224768984008543076139012),(1647,9408965508355497582782),(1648,69827176046639),(1649,69825296998447),(1650,2072640),(1651,76775349870719781553152165),(1652,55531444805705),(1653,8449437548706731819060),(1654,3542180230654153293840),(1655,35736879570961),(1656,9187437916044307701812),(1657,3320778767723590647824),(1658,896324634721984520),(1659,743151115872550920),(1660,3837138962656239099909),(1661,2361444477154332344336),(1662,3837386676580274069545),(1663,981902929958609095),(1664,69827377504285),(1665,9076798001594171465878),(1666,17531453724441157293981700),(1667,1824027674583752780),(1668,109953914503193),(1669,14942434723934132338750),(1670,1783495277937418316),(1671,436900846203641888),(1672,70126220825214540153864254),(1673,563007134804648013),(1674,8389140539),(1675,1581180),(1676,572024229395554366),(1677,34088820334630),(1678,2039934),(1679,105007051849766),(1680,9187523500929902125108),(1681,53331481927712),(1682,139100435251254),(1683,59930162405413),(1684,69825297129531),(1685,139654956302400),(1686,4685968447310448222249),(1687,1071983720276877513),(1688,1148544913740849353),(1689,468430992873545735),(1690,8449599695888791928980),(1691,628938526951513701686440427536),(1692,103908211408928),(1693,4464472393944773500953),(1694,572024229395554336),(1695,247720521641435143),(1696,1013428127953821748),(1697,1135030266232471759),(1698,609133602643964089856338354214),(1699,4706091023448653364388929567383605),(1700,108312969494662),(1701,103912238129220),(1702,65289927187891973176582196),(1703,3837377657284981891077),(1704,1148555359436914878),(1705,1040449725718405270),(1707,65288783381669163299807284),(1708,954848892909838389),(1709,122604070346814),(1710,1843320),(1711,1015872),(1712,8389492827),(1713,105559626096665),(1714,105011884277854),(1715,8523395679382079217814),(1716,574473094970082794893887996036),(1717,609136625549358428175966994566),(1718,8560262138234951311495),(1720,574473094970082798742581878982),(1722,3837386668332997222436),(1723,8191327264457543311495),(1724,8523395679932774531204),(1725,69827377872990),(1726,1842020079102066713),(1727,3837359659931050475552),(1728,4612154448320548937801),(1729,807170154911494033511581073480),(1730,490938544308133925),(1732,463906499438460975),(1733,3837386691972967055367),(1734,2089231806845254059076751080964100),(1735,468430992672694351),(1736,468430991934496847),(1738,1148538315999994054),(1739,6778691589),(1740,65289410719590305955356724),(1741,1112492474402897972),(1743,436900845800595473),(1745,53332622712861),(1746,309503447969474753250602401796),(1747,9076622339214444511284),(1748,9002997515050206601364),(1750,1031424930250530868),(1751,65289927228437014676447380),(1752,9335016377178527531072),(1753,9076653868810956357684),(1754,8191327264458147291289),(1755,9408663730891948998708),(1757,75264118746180302954217619),(1758,69521167687169556727668870),(1759,4990042280206309504225034221305990),(1760,609136020532996765652469596294),(1761,40136536694801),(1762,7969822190145161560199),(1763,2576078971043255406898245378867224),(1765,7859159753297231028276),(1766,3732416491514292810961997271851081),(1767,9408663727593414115380),(1768,631423777164660360175984369734),(1769,1099008066954502308),(1770,463922444504834121),(1771,9076770979996407218326),(1773,628947897897719350260078379060),(1774,1842020078028251140),(1775,232759931426677612220204130308),(1776,1031445275377049801),(1777,1121522215726686392),(1781,9408839381174766108724),(1782,53332421566496),(1783,68723839180832),(1784,6376087637),(1785,9076770979995400216723),(1786,8449514115398290702388),(1788,1040432130579152948),(1789,8523220017003157962804),(1790,53328260309014),(1791,53330676228118),(1792,58337091002015214977056792),(1793,40878264097695863098152565067800059912),(1794,1013430326977044532),(1795,8117540287063193264261),(1796,1108012517094449353),(1798,1035927981531652233),(1799,968375087236694163),(1800,1031427681043161140),(1801,14905541204447678767136),(1802,6789185535630768283700),(1804,70126220946839223790018693),(1805,9335178530960543547549),(1806,9335065929974743187604),(1807,9076770979996205965462),(1808,1013431426824708302),(1809,9002984002601856114836),(1810,436884902143926289),(1811,65289927228437014676447367),(1812,8449622214436684669076),(1813,9076798002144061571207),(1814,8191327264457945718919),(1815,4686035998008270028825),(1816,611612505554079163135789662260),(1817,9076770979996205637767),(1818,8560320698774203703348),(1819,139096341798996),(1820,4686035998007800373303),(1821,79169199546393),(1822,574473094970082794893888102536),(1823,35737685082141),(1825,1139528917520195737),(1826,68723168157725),(1828,10805321822),(1829,292768064666312729),(1830,4949363559028308842917982860976180),(1831,7121204412059384610868),(1833,1139537157682937943),(1834,8302007728900203028615),(1836,7969714099905612644361),(1837,571992890830938160),(1839,571992890495352854),(1840,9076798003793396162695),(1841,7121289979352054923316),(1842,1040449724912705683),(1843,41210429085107108116559043130914144309),(1844,616563056195096252046170423348),(1845,7563957791726800871560),(1846,56825417187140972093513861),(1849,1062977070776754213),(1850,70126220906302428560302216),(1851,2576106207235092483328596299292701),(1852,990910679572701236),(1853,999917878961823879),(1854,1121522215726538905),(1856,9076784491345178968159),(1859,7933005276386017091719),(1860,65289410679070554162667655),(1862,7932955736241568268438),(1863,906210194384796718875747663942),(1865,8486529178192438960152),(1867,7969880750134456926341),(1868,65289927187904617560219783),(1869,139653010940109),(1870,1121523864859762841),(1872,8117526774614708133940),(1873,1035953266741813289),(1875,8080498149338322731155),(1877,999917878961578119),(1878,74356059173768746019110964),(1879,4612122903329531928601),(1880,65289853509024612403519621),(1881,423386197419933718),(1882,16979533911),(1884,8523251547150365376678),(1886,140203236565190),(1887,589329584920792348176835461254),(1888,950360687451996212),(1890,727940178971584252433408524294),(1891,70125556787483129102409863),(1892,74356280539203977664962612),(1893,79171347292193),(1894,83569393803297),(1895,76473561164703735578198173),(1896,65289853400911828973822004),(1897,69827377405981),(1898,68727664451629),(1900,41210611658986026705897795244264685713),(1901,8302034750497363517593),(1902,1764713253186938012756388855562244),(1903,68723503636517),(1904,68723033915437),(1905,463918596079820822),(1906,65289115526652428863848584),(1907,74357387370870549771395124),(1908,9408852905718818726041),(1909,247727118711201797),(1910,68009936535594184767242373),(1911,1040457422434017446),(1913,1148544913942175945),(1914,959367336950964276),(1915,63777921358638847949439028),(1918,3800358072196287201305),(1919,8486403093895547002934),(1920,64987179224159199817785396),(1921,572025879535558743),(1922,7933059319581075726472),(1923,1031430430090666036),(1925,127008962355252),(1927,4686036001855554265096),(1928,1787959290313637892),(1929,572010484829003801),(1930,114905475432480),(1931,954875284611965093),(1932,7969961822626344124548),(1933,1103499020117516429),(1934,69219305180665321144688788),(1935,66498963746517840032841861),(1936,544996034964398118),(1937,36573806527539157284364295),(1938,55529028624425),(1939,55528894382085),(1940,3837386660635610390535),(1941,463901001746030614),(1942,3542202751401538994252),(1943,55531176370249),(1944,391853303446970393),(1945,9298194966416557285481),(1946,47833453633555),(1947,463918595274121235),(1948,121332028120386467543837097988),(1949,33539064520742),(1950,604185167070210948325499510932),(1951,59243416400322270162124933),(1952,4058752127208774099017),(1953,9187577554574280941721),(1954,47832447000584),(1955,32988905971753),(1956,811093),(1957,38387896246718663949074440),(1958,40134120775697),(1959,31133160660864922755940356),(1960,4649011904371877331020),(1961,47832447107091),(1962,563017029335531597),(1963,722988418703555085364703068164),(1964,14315123789751604518916),(1965,77078097897519442973646900),(1966,423386197419933721),(1967,65289853400915678338285701),(1968,9002853371271070253108),(1969,53331213131793),(1970,139652338819167),(1971,16913014973),(1972,38387896246718663948828679),(1973,139652338819104),(1974,572017629976780822),(1975,38386900045993434027507756),(1976,4464566973385440542788),(1977,4027015221),(1978,1022438075987951764),(1979,76473044561290229835415580),(1980,604184865318294815094921658420),(1981,4381525423837087609684344062410884),(1982,1144037465621504206),(1983,71939646596753318401589398),(1984,29140413915141),(1985,9298059812248247607377),(1986,1139533859148005463),(1987,21762140573662811898560516),(1988,66498890031621679220957318),(1989,85768417058849),(1991,999917878961954963),(1992,55528894382121),(1993,1148536116775346377),(1995,9076653868809882615860),(1996,67103352950413652806238343),(1997,7933050317332106633369),(1999,534854177714488233604045406340),(2002,64987179116064012466552977),(2003,1648378493358686257),(2005,9408965508355497320620),(2007,27203967239142594794635270),(2008,4649142491166938611741),(2009,990909029500002437),(2010,3763527634444456624153),(2012,9371909829592087273534),(2013,562985690569449504),(2014,140203236565158),(2015,3726571094802407170056),(2019,74356870835014338048475289),(2020,1099005318041018569),(2021,4612122903328390979609),(2022,4685936901221664596009),(2023,4464575966839121977352),(2024,4685972942113311342617),(2025,15052980062794107060241),(2026,3210048751038498021398),(2027,14647264289761727758386),(2028,60755311558116503454924933),(2029,51682885427219),(2031,65289927187904618030112904),(2032,4685909891719199383577),(2033,572008833883758630),(2034,391851654649405465),(2035,1783494176277905440),(2036,38387232159450402621153321),(2037,1842007985816510510),(2038,70126220901798828529885329),(2039,31131795439656287464644612),(2040,436884902143983641),(2041,38387232159441056772317225),(2042,25993934493259411985842180),(2043,1652882090032988199),(2044,30225285519868054475153412),(2046,1004372540053184550),(2047,3837251556495415607321),(2048,1035941177416278183),(2050,4058752127208505663561),(2051,69825498636368),(2052,65289853441461269392728214),(2053,65288783381669163635449991),(2054,454896551270432809),(2055,1728597),(2056,126457260597391),(2059,68723436593188),(2060,572024229798355023),(2061,572013783632502857),(2063,4464575992130506661895),(2064,65289853400915678606860424),(2066,3837283095438514528281),(2067,110511187370000),(2068,68726724976693),(2070,702645111263600673),(2071,35737685041184),(2072,30829748429675369062522886),(2073,1819524072808636460),(2074,8117540287059971874949),(2075,8523409194030192042134),(2076,68010194893611054184792209),(2077,554003234286264358),(2078,31435871762645741338026025),(2079,240189082819664412155060797484),(2080,15052980061144839979040),(2081,65288783381669163500634128),(2082,2398355985748178935849),(2083,468430992672546863),(2084,65289853400911829846261893),(2085,954875284611965065),(2086,9076798001593164652694),(2087,46733606690845),(2088,1843326),(2089,468412297619251205),(2090,123616465476733266517180420),(2091,906210194384828244073138995238),(2092,69827377619015),(2093,1843324),(2094,1015904),(2095,8389353532),(2096,563017030409134125),(2097,16979329088),(2098,12953026656),(2099,2109623154869799301617614323761156),(2100,123709890871453),(2102,68726725025851),(2103,572024230267854903),(2105,55617340012335922936791142),(2107,53331683188761),(2108,55529699713069),(2109,2072672),(2111,140203236565127),(2112,15100510272),(2113,441397847553171506),(2114,126451958226985),(2115,74356059178275094828253334),(2117,1148544912062988454),(2118,35737685041193),(2119,572025875844210733),(2121,69825297096763),(2122,9408695262138332397718),(2123,65289115526649130328965268),(2124,1139536613296603300),(2125,222855504012178968679329153063),(2126,30240126869509),(2127,68724644683836),(2128,106115288473652),(2129,8389492787),(2130,562979093835259945),(2132,2089084),(2133,29140078370845),(2135,1639370194458026028),(2136,13429792690594187280428),(2137,382848854380511257),(2138,4058752127206894788649),(2139,2662693),(2140,1099008066954502340),(2141,77078282337941882249027756),(2142,441397847553171511),(2145,869283249036984348),(2146,123158255353952),(2147,1819489987813892140),(2148,69827377356839),(2149,1843264),(2150,68726724984883),(2151,140203168415808),(2152,2089024),(2153,1032256),(2155,802216581217963555740656402436),(2156,106115288604724),(2158,968374535534575763),(2159,68726255222829),(2161,68726725025845),(2163,1819489987679658030),(2166,4612176966316739493941),(2168,88520953921552),(2169,117661972742198),(2170,562985691710447648),(2171,140199947370550),(2173,1013398437112578076),(2174,8486403079601895841820),(2175,343040519089412104530918533594488014602294),(2176,117661972824128),(2178,572024227247915055),(2181,1581152),(2183,55617081744409742328144007),(2185,123707272953910),(2187,125352647884864),(2189,40135865606151),(2190,123703581974581),(2191,5172482445883365844188034225176712),(2193,123708480487488),(2195,572025878663061566),(2199,9076843046387410395302),(2201,1139536058171293783),(2203,1026930678417760310),(2208,534855084150508433008705609864),(2209,572024227046481959),(2210,139103724937380),(2211,3837386691974577856580),(2212,571992890495377430),(2214,74356280539203979342659716),(2216,1035927981732978822),(2218,4648867771589668995111),(2219,11953940565911451246596),(2221,255033179546553311831286497284),(2222,88255274473445787856863236),(2223,1842012383460196377),(2224,1099005318041018564),(2225,35737819324445),(2226,37479061866046405432614940),(2228,2039904),(2229,3837359658831538847752),(2230,797194311400980488),(2231,56825601668094157741260933),(2232,53329065615377),(2233,28715308972093318854197292),(2234,2213848004916915970054),(2235,139101174472756),(2236,127007486189734),(2237,696339),(2238,4685909879624235933725),(2240,125355600846953),(2241,8781695141206782714022),(2242,100061396803607),(2243,2072696),(2245,8264843959344669401113),(2246,314473646016437503046470606892),(2248,436900846203306001),(2249,19647295310230786880356356),(2250,38386715538020300755558444),(2251,391835709717291015),(2252,65288783485255803556921476),(2253,534850852282945979700842012808),(2256,1035942826683719814),(2257,122608030015634),(2259,65287897924442826694860933),(2260,67405731997284298554245260),(2262,70126220505421030774784055),(2264,1022421581367271574),(2265,8389304380),(2266,1819487788119474205),(2267,69826370822199),(2268,8412417925680926089244),(2269,1035953272043544681),(2270,3557064723),(2271,47830903496723),(2272,1013427027301343385),(2273,1139529467276009619),(2276,1736791),(2277,12819341489),(2278,15905841277),(2279,1026935627428962436),(2281,571983915489803958286568579094),(2282,423386197420032007),(2284,3837251565841264443409),(2285,1031444175731146949),(2287,436884902144081945),(2289,1747456585514917932),(2290,16911966261),(2291,75566055071188231870718099),(2292,564563529583925776382690467982),(2294,16979787863),(2295,571987392802971689),(2297,8523265057949247438998),(2300,1139531116745236676),(2301,125348016988201),(2302,65289410570969868984828037),(2303,8486403073003550941265),(2304,900799096821628960),(2306,7084369465202650300469),(2308,4989943235330579381096770515427401),(2309,2361444477154198085648),(2310,3800484190580187258921),(2311,463922444773285961),(2313,8264789916149677891593),(2314,950316152532951113),(2316,8486204919017993150497),(2317,571992889958408224),(2319,70125556787483128968192145),(2320,563005482785480745),(2323,4464575975085928947734),(2325,8597146621932096512134),(2326,76775239122697494245392486),(2330,8560329707622524969126),(2332,6936696433976968110220),(2333,68723033800733),(2334,121508518387858),(2336,562985691240636452),(2337,4464440855001540362265),(2338,12396648908482947579920),(2340,9076811514592278274198),(2342,73752592536779443454320793),(2344,3557171245),(2345,38386973868998525884678188),(2346,8043753304171084284040),(2347,1135030266232430748),(2349,62871780468309880617443461),(2350,38385719337267581029810204),(2352,9039863975001919627396),(2353,9076798001594171441305),(2354,9408879935014238273736),(2355,210474894029341685010047090692),(2358,544758907139085354416674603140),(2359,9335178535360335151292),(2360,574474001627504458328219648134),(2361,69825498570825),(2363,8523395679932775022742),(2364,38387896273771601955930159),(2365,292768064733552672),(2366,1783495277937262624),(2367,66498963579883003948662917),(2368,4685909879623900274705),(2369,8523364153085176357047),(2370,116561655931021),(2371,57733181584613656612864136),(2373,46734479269894),(2376,15053106169081231933484),(2378,38388006747047917942849564),(2379,1062976521022120100),(2380,123314270987379752888311884),(2381,563017030140936269),(2382,37782621563094459889336364),(2384,8781695140107338227888),(2385,1010196854346423531748914176044),(2388,106115557081140),(2389,117106310848599),(2390,2089231806845254059076751081005060),(2393,4706091021635264702561671072637064),(2394,8523368657784918974599),(2395,314470321470447071964445335577),(2396,609140252326772244314829594757),(2398,1639370194458157100),(2399,1035932929870848134),(2400,4685941425712012869679),(2401,14646962521644095184919),(2402,307028474806638644704122732566),(2403,4021840607618468773892),(2404,4021714505177957179396),(2405,1148538315999994006),(2409,1753300),(2410,139652204838999),(2411,139652339761278),(2412,117661972529180),(2413,855785096552194183),(2414,74357239914028594380767382),(2416,309521886080683929680843751468),(2417,56826376431345253139759244),(2418,59927410679853),(2419,69827377405997),(2421,8412152194057900466201),(2422,136901614297128),(2424,6715317457704769298486),(2425,314463973687462303788863660064),(2426,73752444949314405359919237),(2427,1044962121573064870)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2749861 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2bfa0bbd05f103d 0x17f426841c184ee 0x8fe279929083d3 0x2522125c0d70955) (w 0x128a127c19712ba 0x1092146c4390a3a 0x4af45994293a4f6 0x338414b903a8567)) (q (w 0xc7637d8c388577 0x1e042ae81290b4d 0x152421c8500867b 0x159c2b5801703aa) (w 0x80466343439692 0x80608783890676 0xdde58780390afd 0xde62b584d52165))) (q (q (w 0xecc87190ed170d 0xfe63808d82873b 0x3fc220ac87f1176 0x70c58844318586) (w 0x12a42788b508867 0x125635885ee88ab 0x1f0c3e385db0c49 0x12de07c892a8963)) (q (w 0x12ee86c81df0641 0x93a058c0b104e5 0x2c3a127cba3192e 0x384a270c3f52286) (w 0xd22278c659100a 0x21dc25a4501a50e 0x13ea299c88b19da 0x13ee27a86f90c46)))) (q (q (q (w 0x32122abc01d07c9 0x22dc159456d8d7a 0x1aac47942b398ce 0x16c429f456f91f6) (w 0x15c670889208a7f 0x29e22cbc10b0ff1 0x156c617437386e6 0x176e79484f08b7b)) (q (w 0x348c0308c7b24f9 0x1ba2f2c13d026e 0x1ffa2f7c11d0006 0x13240688c6719c2) (w 0x69c2908c9b110e 0x187c28d40d18f1e 0x2a742428dd68a37 0x21cc4338a09001e))) (q (q (w 0x16bc8508369060e 0x28540af43698aaa 0x1dac8508cbb186e 0xda42aa85af01f2) (w 0x5c462c4369925a 0x309c00783d30792 0x42845468a5b0ed6 0x45dc30943c981f2)) (q (w 0x3aac6eb85e1147e 0x56c80481b9008a 0x3e485081251b8a 0x296c54684e30b5e) (w 0xf2422f83688be7 0xda64968a8d0be6 0x1aba2fec2651241 0x314c4e0856508aa))))) (q (q (q (q (w 0xe843f344558d62 0x24dc3f185ff9416 0x6e43f685b502be 0x24b485080f5125e) (w 0x6e46a6800e8c03 0xc82310c5b52142 0x1884497464787a6 0x4312300c92d0c02)) (q (w 0x3d5494e46219596 0x19b67bd875a8ccf 0x26c233fc6a519f9 0x1aac4d9892107aa) (w 0x26c2357c6a50d62 0x1d4c19246b7968a 0x188449b46e18e7a 0x45b2310c3a122ee))) (q (q (w 0x188419084350386 0x15403b89210d62 0x26d44c590a102aa 0x1d540e183228ddb) (w 0x2484147823d0e7e 0x49402a8077029e 0x1df439386968ddf 0x1ada382cb1b091e)) (q (w 0xb4c909470b8ed2 0xc8c0f982fb0476 0x248415e898b0e0a 0x8d40f98c088e0b) (w 0x248438281c3194a 0x1c1615e848f0012 0x10fc19182530919 0xf5452189b105f6)))) (q (q (q (w 0xaf4377870b0e0a 0x26d44c586af086a 0x1fc48508e870dda 0x94e31081251332) (w 0xb4c17d870b0645 0x8d403481c311b6 0xaf485081fd1f9e 0xb9449042d38d4a)) (q (w 0x188421a82d307ab 0x2f3c4b582531366 0x4284743898b024a 0x94e4cc87f1136a) (w 0x26c4191843f0865 0x105a169cf0705f6 0x1d5402885a70f9e 0x7645f48d9b1c9e))) (q (q (w 0x1dc38582d304e6 0x4284743898b024a 0x11ac94542d3865a 0xc416989210cfe) (w 0xf9c8508e871316 0x1a6a169c7f1136a 0x1b840218bf90e32 0x1df409290a102aa)) (q (w 0x403c3ab4417891e 0x19440f382730732 0xc7c18b8a1b1362 0x262c3be81c3082e) (w 0x2da218bd0a11d0e 0x1adc58d87690d66 0xb4c4d983171cc6 0x4284743898b0d5e)))))) (q (q (q (q (q (w 0x266412987f1136a 0x1b840a785a285a7 0x123c34d80530ea2 0x248218bc1250efa) (w 0xc7e02a807717ba 0x26c41ccc1e11241 0x14c2338a1b0cfe 0xc8a029c1c3063e)) (q (w 0x7f4385833505d6 0x26cc029910f1242 0xadc15a82ab062e 0xf9c09282d315aa) (w 0x3a1c4c586af04a6 0x26643f889b52142 0xade3858bd280a7 0x26c415b81c31435))) (q (q (w 0x1abc029896b0522 0x26d48508e871316 0x285412989990fe2 0x14e49683690c02) (w 0xf4449b84031809 0x94c02983a122ee 0x18041b4892d142a 0x22b46048bf280a7)) (q (w 0x14e3f9805284a7 0x18fc50180b711c9 0xaf485080710c82 0x3c03e88e4856f) (w 0x190431f8a03016e 0x3b441e442d3857a 0x353415b82d2862f 0x428418b42b7a142)))) (q (q (q (w 0x3aac2ff800e85a7 0x42846a682b70c2a 0x23947b1891e856f 0xf4c18bcacb132a) (w 0x4284505807d0742 0x336c14a8cfa863f 0x2794192891f2552 0x2d1442d89c10ed2)) (q (w 0x3c4d1899505fa 0x1bfa191d0a10832 0xb2c0fe88511142 0xf9c0e187c30472) (w 0x49cc1d084350642 0xaf420c885b1596 0xc8c4948cb50f1e 0x1548508093016a))) (q (q (w 0xadc2d7831f029e 0x1d54192431f9242 0x28fc2d383698e7e 0x2b2c50183a10c2a) (w 0x1d248264403a142 0x247c31f89e50c2a 0x23947b1852308aa 0x11420189a3132a)) (q (w 0x52418f803100e2 0x15415b85af029e 0x24a215bc2bd1242 0x6dc51988cf1ec6) (w 0xade3f082b7063f 0x25c3208cdb01b9 0x146c0c98a331266 0x24ac0078d4d1cca))))) (q (q (q (q (w 0x16e485088cf1272 0x1e404582d30fc2 0x24b415b80850b72 0x399449940dd80a6) (w 0xb4e03c82b7801e 0x46cc4cd4403810a 0x1e4c13f8d05039e 0xe843b487b10f66)) (q (w 0xbf41e48e63064e 0x428400580c701ca 0x135c0bb44178386 0x19143c9827f09e6) (w 0x95c3d887b30c82 0x282c03e83a107a6 0x105c0074433a142 0x8f411d81f50866))) (q (q (w 0x3b0220bc92100aa 0x1df475585a7029e 0x191432091ff0c2a 0x10ce0228071024a) (w 0x115651e83d31cc5 0x105c03882570865 0x11547e784032142 0x154490823d0386)) (q (w 0x376029892d01ba 0x1b9c01083c908c1 0x1df45fc8dd30ce6 0x22b45f987690ca2) (w 0x399400744038d3a 0x10ce17e8326882f 0x3c3b4846181ca 0x21403c84171296)))) (q (q (q (w 0x100e49090a10806 0x7c49086a705a5 0x17c462c42d38806 0x3c3f082fd0aba) (w 0x1da4328877d17f2 0x7c16988ad17e6 0x24b406e869d0806 0x259206ec7a91242)) (q (w 0xc92169c6b101e2 0x2b2c4b683a10ed2 0x39417e8973168a 0xf2400789670fc2) (w 0x242a1e4c9652142 0x1f422a88d11ec6 0xf264b283c9003e 0x338449886dd15b5))) (q (q (w 0x186430f87c31666 0x8dc191878f1406 0x42840998e010386 0x394007423785a6) (w 0x2d40db82dd046e 0x19e450589e30126 0x88c1f3829107a2 0x2d4c202840703e6)) (q (w 0xbe40938aa3179e 0x15449090a10792 0x28fc3aa8c6e846f 0x242c51e89e50c7e) (w 0xb4e29190a11ec6 0xb4c7b183d31215 0x25944b388d1226e 0x1c402180451546))))))) (q (q (q (q (q (q (w 0x428411b81250be6 0x2f3c20281bc846f 0x1e449281271546 0x428406e8237010a) (w 0x3c206ec053125a 0x352425c41bd892e 0x49409085b90376 0x27a423386450a2e)) (q (w 0x64c084893303fa 0x3d4017894b1b32 0x6f449285b91242 0x2e84029892d01ba) (w 0x14c2dc8d990326 0xbe4968a9d125a 0x1df46b592711679 0x3c07a86bd0906))) (q (q (w 0x42840908125005e 0xbe49680dd037a 0x39427f8ba10b3d 0x2b140ad825701ea) (w 0x42842dc89f5005e 0xbe06e8053125a 0x24a45a285190155 0x135c14085670a92)) (q (w 0x46cc30a863f16f6 0x6ee029802f096e 0x3b240ded00f0b4d 0x8de09290a10f02) (w 0x152c3fb91e30f59 0x159c5a284410e5a 0x242c8d983c10ad6 0x28f44968031046e)))) (q (q (q (w 0x24b4500823712ca 0xb4e3ac8dc6846f 0x119c2478ca9131d 0xb764ca87790b4e) (w 0x207408d838924cd 0x49416e8441000e 0x15142b581330062 0xa042b3854b0e62)) (q (w 0x24b409982d3001e 0x1ec4140856b09b6 0x14c5bd85670e5a 0x2fcc3b490b8800f) (w 0x15ac21b8007115a 0x3d411b8b7b0db6 0x3e40dd892b01ca 0xc5a003c02f1242))) (q (q (w 0x57c1d081b70fc2 0x16bc2f98cc913ea 0xb7c32241bba142 0x24aa11bc193036e) (w 0x7f491641bb8376 0xe8419c8acb03e6 0x7ac5828e6305d6 0x2d1400787e11262)) (q (w 0x165449489212142 0x57c0848121024a 0xc7c0dd90a102aa 0xb765a2893085a7) (w 0x2f3c14882df9252 0x6ec1698925024e 0x24b406e802f000e 0x2f3a003cd1700a6))))) (q (q (q (q (w 0x13fc6b4402f96a6 0xdcc6fa81df01bb 0x3c042dc808f0dae 0x2cbc4ca41bba142) (w 0x2b2c5c289c11346 0xdcc1d086cb05a7 0x1a8407a81df0976 0xf045e343178c76)) (q (w 0x152421c868519b6 0x3d2448b89c11376 0xc7e5a285670ad6 0x1b7437d92531405) (w 0x2ccc66d83c11e42 0x24444cd899d046e 0x8de850831f1346 0x40640188b5d18d1))) (q (q (w 0x159c2b5878f1a26 0x26544c6898f001e 0xc8407282371496 0x1b2c0f982d30742) (w 0x42841b9825b0d7e 0x24b40dd831705ca 0x18ec00386a10fc2 0xb74495423780a6)) (q (w 0x8dc0f0831f9252 0x24b431d86a10376 0x317211bc053000e 0x8dc34e826503c2) (w 0x24b40dd82e52142 0x14c31d80070d42 0x6bc54e815483c3 0x428418b81e1147a)))) (q (q (q (w 0x18ec35081bb0fc2 0x345c496800700a6 0x1a840dd831e83c3 0x42840728b570c76) (w 0x7840418077001e 0x1e029892d000e 0x369a029c0e51705 0x1c49a41bb824e)) (q (w 0x6dc80540078fe2 0x1141b485a2836f 0x19020f0c12502b6 0xc9211bcd2315f2) (w 0x2482132c73b0e9e 0x16047dc431797c2 0xb5421a83e7125e 0x173c4f1893905f6))) (q (q (w 0x1fac49b87e10b02 0x472218fc0072142 0x4284003831f0cea 0x3dac497431f8fe2) (w 0x1f8418f81930b02 0x64c5de431f800e 0xf9c21a80070647 0x3d9485082e513aa)) (q (w 0x1f8449780070b02 0x329460e8fd885cb 0xba417d825713ca 0x1c2c090a105aa) (w 0xb546b2843485ab 0x42840038e49177a 0x3d9473182e50f1e 0x16043f0831f125e)))))) (q (q (q (q (q (w 0xb563f08939000e 0x125c16a80f11269 0x1fcc68b831f0fe2 0xb9612b892e85ab) (w 0x12dc16a91771ecd 0x2482003c00713fa 0x1b54490407780ee 0x640908dba85ab)) (q (w 0xc1c4b2431f8b76 0x3cc526436992da 0xe261df87b286e7 0x242c4688f6312c9) (w 0x6dc8048ee512d6 0x375c27f815d0372 0x3c1400781251c66 0x6dc3c08924836f))) (q (q (w 0x9861308920836f 0x24da1e4caa71241 0x28cc3f589e1077e 0x6dc092815d000e) (w 0x119c0f98fd4836f 0x100e08986910d26 0xcec202c4670b91 0x100c18483e71fca)) (q (w 0x101e3bb87030226 0x5ea22aca570651 0x1c1c38b417b870e 0x12de0938db6891b) (w 0x10a41f582c5109d 0x12ee90d8feb084a 0x41bc26dc4fd13d9 0x152e3978b950a37)))) (q (q (q (w 0x10944078299115d 0x4f409b84290066 0x83428045958762 0x2d0c361801d07b2) (w 0x77c1aa82f90eca 0xd2410685928a03 0x2ea2e4c35505f2 0xac4007809b00fa)) (q (w 0x2f541a48123023e 0x164c53b8aa90b92 0xd5c3bd82f907ae 0x24a42dc90428be3) (w 0x24c44fe8b45125a 0xc946e587691256 0x233c1ab82f90be2 0x69c7668905147a))) (q (q (w 0x4b8a2f8c193033e 0x9bc1eb809f2472 0x24b40938bf48be7 0x31ac497892b13fa) (w 0xd5c0c982f903b2 0x3cbc49545ff8112 0x355c62b89311456 0x64c496800f1b5a)) (q (w 0x2aa408f84b7150a 0x23a41ab85f10bfe 0xd142e492d88bff 0x4b40aa911f024e) (w 0x3d40ef8c570106 0xd5c3bd819305f2 0x289c3b592d8825b 0x1dec6d983570722))))) (q (q (q (q (w 0x17242da82e48b93 0x36cc0728159144e 0x1064096800f023e 0x2a141ab877b0326) (w 0x17260cd88ce825b 0x4b647485ff025a 0x2f4477485c125a5 0x369c6e7822300a2)) (q (w 0x47222ffc3570ef6 0x24b40078d570b82 0x17fc0938123023e 0x64c0cd892f119e) (w 0x4b447483570be2 0x2fdc2a3892a8c03 0x151e49785c11456 0x233c02a82c70475))) (q (q (w 0x7cc2a38d5702be 0x24c453b86a30692 0x24b40078dad069e 0x4240938123023e) (w 0x24cc48285ff147a 0xd5c3bd82f9125e 0x23a409686011242 0x24ba096c1930be2)) (q (w 0x4b40d2834f8fbe 0x24140cb88e8825b 0x17fe766892e8a8f 0x1f7c2ff4601824e) (w 0x3544205923c8c43 0x350c62186350312 0x2fec70a826517fa 0x28f45f389610b26)))) (q (q (q (w 0x18841ab811f14e6 0x4b406b819305f2 0x24ba132c7df0c02 0x9943ef86359f16) (w 0x40b48c588f884cb 0x19fe765892e8ceb 0x12430884df0f12 0x29b44eb8d430bce)) (q (w 0x28f45fd8e151276 0x64c17c863514e6 0x30646e78dfb1bf2 0x18846db826f06ae) (w 0x4b63ef812d04ca 0x9962e085b525a5 0x3c0cd807d119d 0x37140af811f120a))) (q (q (w 0x4b6226fc19302b2 0x57455180710b92 0x3e4500810517a2 0xd5c0c9826509be) (w 0x64c1328158820b 0x9960828a3d06ae 0x49c552814325a5 0x4b4a132c35704ca)) (q (w 0x57c2e08155024e 0x41451e819304ca 0x3b8c494410586ae 0x171c2e689331256) (w 0x24b408489350032 0x31944954265824e 0x24b475a893713fa 0x19fc6ab82651272)))))))) (q (q (q (q (q (q (q (w 0x49c091811f001e 0xd5c096819305f2 0x66c48a4265820a 0x369c70a8aef11b6) (w 0x55403e801f040a 0x4141ab819301ea 0x1dd46ed419b84ca 0x41449744df963a)) (q (w 0x179e51e8f8a8b93 0x8f2308cf8b0b91 0x24840549127083e 0x2a602a8089125a) (w 0x237c46a8dcd11b1 0x24dc0aa81a70152 0x5642e285af14e6 0x3bd40e189390326))) (q (q (w 0x184417c8bfb1bf6 0x179c1ab812d04ca 0x179c26f89350b92 0x4b41ab82650b92) (w 0x255c188800e8153 0x1c476c87811b4e 0x137c77b815505f2 0x1844054867f06ae)) (q (w 0x4b40c985c90bce 0x66c13281050832 0x41615882d68153 0x27540cdc6150379) (w 0x4ac5e2895707ce 0x24a2132c93905f2 0x35c8c08b5f0ada 0x27f449689210446)))) (q (q (q (w 0x157440542d783e6 0xb5c4ad800f01d2 0xb5e4fe892d1546 0x4a400780fb1cd9) (w 0x1064209839705ae 0x27f44968e3b0326 0x1ea40c084210742 0x275430a8c390dee)) (q (w 0x2a4474905b07ce 0x2ea16bc12d1272 0x4a4007809b1416 0xb5c55982b50556) (w 0x38ec0c981810742 0x27f449682650f52 0x4b405488e920b6 0x70c5148aca8557))) (q (q (w 0x256c19089212302 0x2c1404d81050b26 0x4a40f9800f01f6 0x99415589570692) (w 0x64c17c89fd125a 0x2a4474905b1c76 0xc92082c12d1272 0x24ac3b580ff102e)) (q (w 0x24e482d82f9020a 0x205c51f4105825a 0x24b44fe892b01fe 0x24e482d81050f02) (w 0x41605485ff025a 0x3572132c0a90bfd 0x23a2082c265020a 0x4142a342658152))))) (q (q (q (q (w 0x131431241058152 0x1b743c28b4a8557 0x33a429f892885af 0x24b44ea88ed0c2a) (w 0x3c62188c9d913fa 0x28c38b821d0906 0x463426886f71266 0x14fc30a862b0f82)) (q (w 0x13d465b89290b62 0x417c0bb86db09de 0xfc420e83eb0492 0x24b471d85430622) (w 0x27643c7906113fa 0x13bc79689d48147 0x181456584d1083a 0x27f44ec80a30bee))) (q (q (w 0x60437d82b28147 0x1e3c3d48c3904f6 0x107456541779272 0x35c49981770303) (w 0xd5449080a31262 0x4b449c85471d9a 0x99405485ff020a 0x490c0e18bf08147)) (q (w 0x2b2c49483a10842 0x6044ea8615011a 0x24ac301876b01fe 0xd5449084190146) (w 0x24e471d85470bfe 0x2d3c49a812d04ca 0x17fc82d80a9020a 0x8c495408d8152)))) (q (q (q (w 0x2a602589288147 0xa406685671255 0x15c02f89291912 0x4bac09e813716ea) (w 0xcb4490907b1d6a 0x24dc3f28935011a 0x194c58682728053 0xf645028e1103b2)) (q (w 0x4a42ae8ab31bf2 0xd545288501001e 0x3ad449687810052 0x24dc3b287e5126a) (w 0x45c879402985f2 0x41dc477405792d2 0x4b61bb928a820b 0x288a0bbc6d71241))) (q (q (w 0x6b48d341818ed6 0x50e0a38142843b 0x1d6a0a3c76b1955 0x1de43d742658b72) (w 0xc463b485e28567 0x6ca26fc76b1575 0x1f479f41b38a76 0x14fe3b08c1e8a03)) (q (w 0x3b222a1c2f91d59 0xd5c773454786ae 0xd963ba83648adb 0x3de22e4c4590e85) (w 0xecc72645e38ed2 0x17de37d8c168bcf 0xaea302c6a92079 0x1dac22a42bb8536)))))) (q (q (q (q (q (w 0x18460058f1e88ab 0x4412310c69f1d1d 0x6b40f246358f1e 0x11ce23984fa8d23) (w 0x10f227dc1cb1db9 0x1934791443d8d4a 0xb6616c89208d37 0x248216dc2db1241)) (q (w 0x76449041db83b6 0xb36166892083b3 0x2482350c6cf1241 0x1b2c49046af8db2) (w 0x1ae635c89208d6f 0x2482365c6d11241 0x1b1449046bf8d7e 0xd6e1ad89208d8b))) (q (q (w 0x2482367d0d91241 0xb4449042e785ce 0xb3e167892085a3 0x2482044c0891241) (w 0x20c490408f811e 0x1fe03f89208107 0x2482039c0731241 0x77c490407b80f6)) (q (w 0xd861b0892083bf 0x24821aac3551241 0x834490424d849a 0x83e1078920841b) (w 0x2482108c2111241 0x8544904217842e 0x7760ee8920842b 0x24820f1c1e31241)))) (q (q (q (w 0x90c4904087810e 0x95612a89208487 0x2482109c2131241 0xdbc490436d86da) (w 0x97612e892086df 0x248212dc25b1241 0x97c490426384c6 0x886113822084bf)) (q (w 0x88a10fc227043d 0x89c0f74223844e 0x7b611381ec83df 0x24a1c0c2270701) (w 0x89c04a4093844e 0xe0e1138382812b 0x2e3a113c22706f9 0x145412442918522))) (q (q (w 0xe64339437d877a 0xf5413145158ed2 0x1b5610a86968da3 0x1b5e2dc808f0979) (w 0x25da36cc6fb24f1 0x1b864be8975060e 0x3a376c77b1271 0x5342fe46ef8426)) (q (w 0x80c342414b8296 0x148c253414d94c6 0x1c1668385ea8407 0x372a157c2af043d) (w 0x1452385c2f906ae 0x1dfc36a470d8d6e 0x8e4581920a8dab 0x4b9c4354713847a))))) (q (q (q (q (w 0xecc8cb88b08e2b 0x1c6e6708a388e33 0xcec17982a10a95 0x417c26c454b866e) (w 0x2be226cc64509e6 0x190238fcd611666 0x4154461472189b2 0x11b417b86210a9a)) (q (w 0x13e406947239e6e 0x3c0c593929b1702 0x187471c91270f7e 0x41842a540d38f1e) (w 0x13e63c783ef20de 0x152e09c80130619 0xb9c10a86bf04bd 0x1ce6707800e8e4f))) (q (q (w 0x1ce200fc01f04aa 0x1b4212ac3610106 0x14f464546d186b6 0x3ae40ed8b528e73) (w 0x3f1a3a1c35b04c2 0xca23acc78106c2 0x4642ca475b8ed6 0x16560cb81198762)) (q (w 0x25fa3afd17b1009 0x17f23d7c0190fe2 0xb4413947cd85b6 0x84c65e47d385b6) (w 0x49c0ad8ad9090a 0x1f8e1b0808f0b72 0x5640ab8227011d 0x242e2839e8fcf)))) (q (q (q (w 0x23c0bb84be873f 0x1dc1268a708ff3 0x3e22126c3610106 0x18342d58a6510da) (w 0xd6c5f647fd8aaa 0x116c33847ff842a 0xd6c1a4445b8dce 0x31401f80c08dcf)) (q (w 0x30607f8646807f 0x425a00ec01d0129 0x20c77640c581ce 0x31608f80c481cf) (w 0x40240af80211549 0xd740dc91c101e6 0x45c47a46478b82 0x1d4c5ec480b9202))) (q (q (w 0x4241a3834d07ce 0x203e3bf821523a6 0x20768cc8077001d 0x2b5a41dca971089) (w 0x6bc6d78bdf1c4e 0x3702428c12706ba 0x1e041a38f9b1c66 0x1dc0db4865824e)) (q (w 0x84c095834690cf 0x375c70f8c4e90df 0x419a439c7810aaa 0x4e41788fef0072) (w 0x1ac0e68f9114c2 0xec09c48779766 0x29a47034037806e 0x36542fd82a69143))))))) (q (q (q (q (q (q (w 0x632153cf931142 0x22d61d083b314f6 0x88a45cc3b32441 0xc047078a5d081a) (w 0x23c03c800f1cca 0x22fe093815b010a 0x88a070c16b01c1 0x35dc111416b9cf6)) (q (w 0x1344319859e8447 0x3a465d2cb19fe 0x21ca466c08700f6 0xd940074873824e) (w 0x35421b2c7550ab2 0x1d4469848eb87ce 0x347c66f49079756 0x42d465486f70e66))) (q (q (w 0x85c34a491183fa 0x20c824491b890e 0x12427380be9243 0x5dc17382630982) (w 0x6fc024c5370996 0x23c465815d09cf 0x248e17385fc9197 0x2eda49dcdbf1bad)) (q (w 0x78e35c865103c6 0x250636284832565 0x6da4a2c45f07c9 0x15541ae80091d32) (w 0x15dc81a9260836f 0x251e74d8f7d0af2 0x219a4a4d2610aed 0x219e0048555148a)))) (q (q (q (w 0x7b24a5c3d50bf9 0xbfc3a141ed99ce 0xb6416681f104e6 0x1b1410a826304c2) (w 0x84c55f815a83e3 0x5dc1cf86d1154a 0x2eac10a8a8285b3 0x1f4a1cfc361024e)) (q (w 0xd843ac826305fe 0x1d661758e3e8e87 0x114622886c915c9 0x40c24abc45f1519) (w 0x3ff4601495b8542 0x25867af919892bb 0x34824dac5092001 0x77c19049d78732))) (q (q (w 0xd9479e49e381ea 0x40c58e80f91dea 0x2796357878a86cb 0x27924f4c55d09fd) (w 0x155449d49e5a5da 0x27ce0228dd69277 0x27ca010c0210aad 0x85412a45578082)) (q (w 0x1dac1ab8dda93e7 0xbf41cc832693eb 0x27de3b5836d165a 0x2afa4fcc04b1315) (w 0x27ee0ac815d00ee 0x2b62350c6a113ad 0x275e0ac815d00ee 0x280e2fe915104c1))))) (q (q (q (q (w 0xd1c1a68b1f04c5 0xd1c10682729417 0x28566228a7705fe 0x33aa16cc08f05b1) (w 0x1afc1314a1f8732 0x1ab457a4a23842a 0x28a600b8a48944f 0x29244f083ab09f5)) (q (w 0x163c27b858c89f7 0x163e5908faa8b1b 0xb143d590c71a35 0x7cc67b86729457) (w 0x28be7de86510d66 0x28e610a86b92469 0x982346c6af0d19 0x472c12e46af9416))) (q (q (w 0x1fc4914a438692 0xc761f8831c80ff 0x2792002c005115d 0x1d763ae87750b86) (w 0x28346bd904722e5 0x1e3c3268bc70f86 0x1b7c0e8866093cb 0x28c435289f883a3)) (q (w 0x8342a146619366 0x2d221e8c3d12552 0x110466e4543839a 0x1a1c26184768883) (w 0x1cc4639844b10fe 0x159c2b5917b0ff6 0xeec1d48b490396 0x1b421ddc6a71572)))) (q (q (q (w 0x112e03d81770426 0x21fe0bb87031235 0x10c13981d90bf9 0x76412e491b841e) (w 0x3ccc02582ac93f3 0x2e7c4da8f8e9497 0x54412a800f136b 0x44ba0a8c0770106)) (q (w 0x3f3a526c6bf0422 0x1fb44bb4a4f858e 0x92e372824a94a3 0x297635b83990ce1) (w 0x162c2538d910e45 0x1a94236885f1b02 0x3fdc31047238c9a 0x972310cc25141a))) (q (q (w 0x39c40e485f9236 0x17040dc80c506ba 0x15347c08dde81cf 0x4a5a48dc9cf0e6a) (w 0x3a506c1dd0dd2 0x298e03b8a618106 0x76e50581db0ddd 0xe42505c30114c5)) (q (w 0x2072532c11f01ca 0x207617c836d15c6 0xe446e780f50ddd 0x1bbe1b6877b14ca) (w 0x29b6109807304b5 0xd54109812b1545 0xb9c04485fc94e3 0x25b446886b70732)))))) (q (q (q (q (q (w 0x24dc1d9872094eb 0x245a53dc7d514f3 0x6ec2b881d91c2a 0x1de41b68a75096e) (w 0x466225bcb71168a 0x43cc5f18089035a 0x2dc425b88d90b9e 0xe841dc89e31252)) (q (w 0x1f5449b864109b2 0x27f43c18a7b06da 0x24a45a28a748113 0x1f548f2836d0be2) (w 0x2072044c089034e 0x1bbc5328141027e 0xd843bd8769143e 0x26ec1cc8e14827f))) (q (q (w 0xfb42138b771232 0xdb4948884f052a 0x12de5a289288283 0x13cc26c83b90282) (w 0x37bc32286411a2a 0x1f5453c8937012e 0x1f548f240898112 0xc8421b8d4a8283)) (q (w 0x24c435b83990bc6 0x10dc52e45cf86da 0x15ac48b85e38db6 0x12dc2e78a3d16f6) (w 0x67c3ea8141126e 0x178c2b540898112 0x1f541568a0716f6 0x226044869d2376)))) (q (q (q (w 0x4ab2156c5ff14f1 0x22415645cfa05e 0x178c4b642ad8faa 0x2be4674889d1ac2) (w 0x1904279809713fa 0x15c416e45f18c8a 0x13641d087b90be2 0x23ba2f8c9290c82)) (q (w 0x24dc2f881a5011a 0x10dc32585148be3 0x23ea28acd7f1986 0x33a444e8d610bc6) (w 0x8da2f1c9fd15f2 0x27f42f1915f2546 0x19042798def012e 0x42cc47942378c8a))) (q (q (w 0x191432084f3046e 0x17c449b85ff012e 0x2243ea82ad0f72 0x15ac24f84008113) (w 0xb0c14b83352146 0x4a4442783ed084e 0x25c6f7864509e6 0x17f211bcd150c82)) (q (w 0x3d84168885f14c2 0x118435b8a3d1c2a 0xa5e1cc836d0ed2 0x214a044c0891255) (w 0x250c14c82c91076 0xab60d28eaf1646 0x2264978089124d 0x31fa161c3611fbd))))) (q (q (q (q (w 0x1e842ad849323ce 0x127e3bc84cf099a 0x81a044c7df0111 0x1f8404444cd8542) (w 0x178e0d78ade8113 0x25b22f8c6a51315 0x5dc87b839d140e 0x33fa377c08912c6)) (q (w 0x76c71e80e309ce 0x5dc16d814b03ba 0xb0c45f8a152596 0x1de43778361024e) (w 0x52e04485b9011e 0xd4a0edcdf3001d 0x260c1a9c2ed1dc2 0x22424b87d523ca))) (q (q (w 0x17fc53d414b8296 0x52e0a5892f124e 0x52a273d2c3026d 0x28dc871414b8fbe) (w 0x1e4c59d46ef952e 0x1994212829907fe 0x20761d981a51286 0xfe20a5c14b1255)) (q (w 0x52c5d243f99186 0x23c1b0919a8297 0x24aa2e5c5cb0362 0x11dc762414b8296) (w 0x46ca503c64d0d36 0x77c0074a618772 0x4940908a0314eb 0x30ec8d94a7986da)))) (q (q (q (w 0xdb453c815b147a 0x29ee3d4808f0b72 0x2a0e32084f306f1 0x29ec4778105034a) (w 0x151c71e410592d6 0x23c2dc813f117e 0x23a209fc3550ef2 0x191432084f306f2)) (q (w 0x7643e64547811a 0x4fc2a3892e8f9b 0x2248548177020a 0x2412082c9270296) (w 0x2c422a3c8e915ee 0x37c405548bf802a 0x19146f78b7b09e6 0x5740c980970c82))) (q (q (w 0x23c2dc836d14f2 0x29ee0bb88e9065a 0x29ec0d28a8320ed 0x167c4f489fe94f7) (w 0x16e41b68a7913c6 0x22041fc49e9811e 0x19342a98fe7109e 0x13641d089e911fa)) (q (w 0x19146f7861509e6 0x34544fe84970c82 0xfe619681770f72 0x16e41b68a7902b9) (w 0x64c2ff8881811e 0x29ec196817707f2 0xfe40d28c8087f3 0x232a1fcd0a914f6))))))))) (q (q (q (q (q (q (q (q (w 0x232e53c815b147a 0x52c04483f9125d 0x16e44654105820a 0x5dc478871d011e) (w 0x2e94082892687f3 0x232e57d8670820b 0x1f7c08249e98db6 0x290c1068592820b)) (q (w 0xbe436583990ae2 0x29e40ad46cb86aa 0x16e41b6813f147a 0x17fc11b4a7b811e) (w 0x3a4c34f86cb11de 0x1a7453d88f911fa 0x1f5449b8779020a 0x1fe253dc14b0112))) (q (q (w 0x6fc2a0804919fe 0x4fc4408a792596 0x220604785b906da 0x13661dc84d91b45) (w 0x220447c867511ce 0x24dc082869d14f6 0x22060a580890faa 0x2204478813f07f1)) (q (w 0x41434e814b0112 0x17fc11b892e827f 0x196c38f42378266 0x190483b84f315f2) (w 0x19544ec8a31034a 0x1ee449b8925046e 0x1b2c62343f98b02 0x4143bc87d507f2)))) (q (q (q (w 0x22609f80890296 0x26dc4b88af71239 0x28c457b891887f3 0x249411b86550d3e) (w 0x1542fe423787f2 0xe84214813d057a 0x311c1aa83990ae2 0x22433a82370d3a)) (q (w 0x41409f87d50266 0x2263ef89270296 0x4165c384370a69 0x1c8209fc2d10bf9) (w 0x2e920a5c3b9033e 0x37b2044c92b0112 0x472c12d4237833e 0x1445014345868a))) (q (q (w 0xef47fc405184c2 0xfe64f08a49152e 0x1aba044c7e10111 0x854093836113e6) (w 0x14d635c86510abe 0x1b1436b8459082d 0x196e77782170906 0x249a365c4e71091)) (q (w 0x301c667471f8282 0x1c5c35f85b90e43 0x34c43a884830e06 0x298c3e98a229103) (w 0x3dfc75c811f0816 0x1afc10a89ef06c2 0x1f8438f49ef8e06 0xe643b48b4c8e3f))))) (q (q (q (q (w 0xbec1934a318ca2 0x1da45268b6904e6 0x1afc3288f0b0732 0xb7c35c8a3094f3) (w 0x3fc459088ea9463 0x1ca415e82db05a2 0x13cc57c8d610db6 0x190404b85170c2a)) (q (w 0x1c0c3dc81a520ee 0x220447448eb8d7e 0x42a42c088eb1462 0x226044871f124e) (w 0x1afc168821104c5 0x4b4c044892e8e3f 0x35c201896a8113 0x1f8404444038ca2))) (q (q (w 0x2b641af40898fbe 0x85e0f98217175a 0x27e2044c0891255 0x3ae42058a770fa6) (w 0x1afc17c8355042a 0x102e0ff849486bf 0x22061868e730ad5 0x167c3a684671221)) (q (w 0x3cac08487790b42 0x218e0d688628e9b 0x45ec59f8a971091 0x24467ad827291d7) (w 0xca24fcc08d1249 0x2f2518c0fb1846 0xbec5ac4095812a 0x2a0e67c823a94f7)))) (q (q (q (w 0x25b2199c333113e 0x3e94494489f9de6 0x25ba542c1930cfe 0x3a8a44fc965113e) (w 0x15b635388fd0ada 0x35c456890711f5 0x22435687790ada 0x241e1db90de8adb)) (q (w 0x358400984a12591 0x2be411a823b113a 0x19041ff84f3053a 0x2343228def012e) (w 0x2243dc8d15124a 0xa7685481410b02 0x227c2b6816f1265 0xa7435386b10d5a))) (q (q (w 0x50404483e70b02 0x5be84280888283 0x26c20a0c1411749 0x1a9c35689b301ae) (w 0x5060a0892e853b 0x15b64b1800711dd 0x434244fc1271f2d 0x42942b041418282)) (q (w 0xbb41ce90e3170e 0xe6c7ac45618766 0x2a3c1db8ede951f 0x3f3c0fe82350026) (w 0x2a9e8588b86951f 0x25c320823f0c89 0x213c4598aa7083a 0x8fe1f683e90736)))))) (q (q (q (q (q (w 0x7cc4998fbd1261 0xedc3d9827f046a 0x42a42b08a8f047e 0x2240a083e907da) (w 0x1394223838c84ff 0x320c615864d184a 0x37c440f438d83fa 0x1074320864509e6)) (q (w 0x344c1f683e92366 0x504854827f120e 0x8fc1db91b284ff 0x224854827f0d5a) (w 0x1ac1a9423f8282 0x45ec84e80331482 0x8ec358835284ff 0x42946828bad04fe))) (q (q (w 0x42741768a9722f6 0xe6e95e8b7a84ff 0x8d40eb8839116e 0x15aa279d1b322aa) (w 0x195c1fd4839a0a6 0x1ecc39787930cba 0x2dea32ec7b1170e 0x455411a87939a4e)) (q (w 0x20e413f84f30cba 0x1a40d4864484ff 0xa045bd44f38942 0x9fe13f865da366) (w 0x1ab45bd92c70ad5 0xe6a3d9c27f0d62 0x8ca1cdc8031166 0x7d42b58017002a)))) (q (q (q (w 0x46cc1c387b30736 0x160432e827f0d5a 0x8fc0a080890f72 0x1f7c4978ba52152) (w 0x8ce1d989f88283 0x50421384232152 0x159a11fc7e1124e 0xb7a13fc1fd1a8a)) (q (w 0x1e343d686db0956 0x24cc3818d51102a 0x20e42df810904fe 0x42a41d9832d0ef2) (w 0x8fc0a080890846 0x14640558b7a870f 0x58454288c7168a 0x2842df81890212))) (q (q (w 0x3e2c41c863f147a 0x108c1d983a10326 0x134c21385ff0cfe 0x18c4268892f02c3) (w 0x42a41c386150c66 0xe1e11f80890282 0x2c3c54b917b1a09 0xe1e1c390d08737)) (q (w 0xff63dc83fd124d 0x8ce21382330845 0xff2269c05b1f5d 0xe1c0a090a90466) (w 0x3ef483f82ae8467 0x24cc40a82df055f 0x224196877904fe 0x58426842df8212))))) (q (q (q (q (w 0xb7c30a86330c62 0x1f5449b88390b7e 0x8cc0a08089070e 0x1f845a34161925e) (w 0x9fc49982af102a 0x424044832d0ef2 0x50441c85bf0f9e 0x5841198089070e)) (q (w 0x42a20b0c9fd125a 0x5840a08423076e 0xbb48524161a1a2 0x1ec414087ac8467) (w 0xb7e6a890ce84ff 0x42140b0c7df02c1 0x3d5451b43878112 0x1cbc39a83fda146))) (q (q (w 0x7cc10f8335052a 0x16fe1968fbd20fe 0x16fa32ec47b0111 0x7cc49b8f3b076e) (w 0x5bc32e8fbd0faa 0x58435681410846 0x29222dfc23f0112 0x5840a08b0f045a)) (q (w 0x25d20a0c23f0112 0x1976779823f8fc2 0x4bac3d9c00711f5 0x1ac42c0865d12fa) (w 0x5045d280890d5a 0x58449785bf070e 0x146494841418fbe 0x108404b8645248a)))) (q (q (q (w 0x213c44d88b3154e 0x58668a884d1006 0x1eac44d89f92489 0x34541ce89d9168a) (w 0xb1415f82c702c2 0x224854892f070f 0x37fa1ced0d10282 0xfea2dfc8050216)) (q (w 0x2a5c1cd82990ac2 0x24ca1cdc85b213a 0x5844ec8b45071a 0x50442d82c7057e) (w 0xff22b0c7b90112 0xff6397873505e6 0xcd41fd8ccb19b1 0x216c0fe8b7707fa))) (q (q (w 0x111c2768b2e87f7 0x276432692eb071a 0x7f45bb83fb0caa 0x1ee41cd85611266) (w 0x24bc4fe80890282 0x5821c6c39d2152 0x58642d82c7057e 0x4a820b7c16f0719)) (q (w 0x18c431f84d10a2e 0xe1c868438d8c2a 0xe1e04481412152 0x2d1492284212365) (w 0x345442689d91136 0x216c16382bf02c2 0x1b6c5b682de873b 0x114c15784ab071a))))))) (q (q (q (q (q (q (w 0x1c0c33c82bd0d66 0xe74496832d02de 0x42a41c387b90736 0xb7e4fe80890282) (w 0x33ea1c6c7b312f9 0x1cd479d83350532 0x2cbc5c38c0b0452 0x1c82114c43f1436)) (q (w 0x34c424185b90ea2 0x23c44ba86bd0e2e 0xe3411487e10e06 0xe7449682df25d6) (w 0x1ee41c3839b10b6 0x27f40b781410112 0x21220b7c92f2152 0x15047f642299e22))) (q (q (w 0x5bc356816085bf 0x434485480890282 0x22649587df125e 0x46420a0c2bf0e31) (w 0xccc52c88870c36 0xe9c1f690c71092 0xb1c5c48e250a42 0x5020b7c1a71f76)) (q (w 0x5060d286651286 0x3e43da81e11991 0x37fa0f0c5af14b6 0x6941768d890b9e) (w 0x1274594887c8667 0x19c42a438788ce 0xe6e5bb8892871b 0xe762d7836110e5)))) (q (q (q (w 0x348c40f83e91249 0x109482f89290532 0xfee1d98b231286 0xfec7c583051d95) (w 0x124c00784ef126e 0x38ac80891a10242 0x1de42d792630b42 0x2402182c0890aaa)) (q (w 0x1f5418288ef15fa 0x61c010815e87fb 0x138c3098cc9001e 0xdb41598e2b13ee) (w 0x16bc5468a5b01f2 0xace3b585550ef2 0x2243ea83fd11d2 0xe321fec927125e))) (q (q (w 0x35fc7018015000a 0xe8c19940058a32 0x560d28eeb13c2 0x2072199c9c512e2) (w 0x24bc3dc833315fa 0x169a199c3fd0faa 0x97a1c6d001009a 0x480212fc3990d6e)) (q (w 0x97c2eb807315f2 0x3d8422d87d309a2 0x1ee41cc86b70a2a 0x3fc49486a50ed6) (w 0xe1c31044478112 0x330c68a86451bde 0x69404487b90c9a 0xe3422343878d4a))))) (q (q (q (q (w 0x160426885fb093e 0x1adc22d85550ef2 0x97a1c6c3990112 0x122c2d3804d0082) (w 0x30c0c28454888f 0x14c41368deb017e 0x233c11292bf0562 0x4f402a806704be)) (q (w 0x3d843e9838d088e 0x3fc1c389310732 0x1de449489051a46 0x2243b581330aaa) (w 0x2fe49981a509b2 0x24bc19983fd2152 0x24746fe8900830b 0xe1e57988e8844b))) (q (q (w 0x774337828704b9 0x3c643830304e6 0x123c38887d106fe 0x27fc2d386930b5e) (w 0x15fc587810903e6 0x78c2aa87790f06 0xf9c32880890ece 0xf9c0f9894e850f)) (q (w 0x169c084857f175a 0x15543bc870f0912 0x61449343038112 0x13fc5378cfe830b) (w 0x3e4c2d588a1054e 0x1ec46e88932871b 0xefc7c5842507ce 0xff44f0896287fb)))) (q (q (q (w 0x24dc4978905077e 0x1674233838d07fb 0x15543bc81850b56 0x111e3f080890faa) (w 0xf9c0f983091d7d 0x16840848337175a 0x15543bc85af256a 0xc0c176808918f2)) (q (w 0x250c1f68004866f 0xecc757842907f6 0x23a44938929034a 0x1de449b8925066e) (w 0x1afc38187d50aaa 0x24bc0448c790fc2 0x2bf44784337888e 0x111e63d8bac87f7))) (q (q (w 0x12b417e8ab10785 0x194c27f8a57071a 0x12c65f8e2b0b3a 0x15543bc85ab08ab) (w 0x614245c76b0faa 0x6163f08089066e 0x20c03f81bf02bd 0x13440078d491b52)) (q (w 0xdb44f38e2313ee 0x16bc95a8a8d01f2 0x1f8435f876b0aaa 0xc245268b2080ff) (w 0x3542249c7031aa2 0x2e2c1eb875b0e9e 0x1fc47443d783b2 0x29d224ec08918f2)))))) (q (q (q (q (q (w 0x123c1398f6101c2 0x42479c85a7052a 0x4dc2138293192e 0x15543bc849307ce) (w 0xf5c04480ff0ed6 0x4f407f806100ce 0x17fc0a58ba3120a 0x249424e89271252)) (q (w 0x1fc3ea87e1126e 0x22419b818518f2 0xccc195407f925e 0x12c623418580fe) (w 0x1f84044807f030a 0x2fc3f0832a830b 0x61424582b30d32 0x1fc33087d51496))) (q (q (w 0x46e448c40bf8112 0x12c2ce838d0cd6 0x292c2aa87790b56 0x31720c2c0890faa) (w 0x1684090800f03c6 0x15543bc85af256a 0x23ba149c08918f2 0x1ee440e42b387f6)) (q (w 0x24a435589d08667 0x2c8c13b8eaf1dd6 0x17fc15983332482 0x22463c87e10526) (w 0xa4e03f80bf2152 0xa1c10886f31aa1 0x25f47de865108a6 0xa4c4b189750d56)))) (q (q (q (w 0x31e43f0807f0d3a 0xa1e4978089017e 0x194478582111221 0x1dac62e82939f7a) (w 0xa1c3bc80890aaa 0x22403f80bf18f2 0x2be406a82ac80ff 0x1de43dc8581000a)) (q (w 0x109414c80890aaa 0xecc82f89430852 0x22457988e91a46 0x22457985ff1252) (w 0x40a2002c07f2152 0x434205fc2670156 0x26da002c92f000a 0x46448a4225844a))) (q (q (w 0x1f84598897b11f2 0x21c260854105ca 0x3e3c007838d08ae 0x5dc2d58e2b0b3a) (w 0x2bcc2aa8779000a 0xcaa002c07f0112 0x6143f08699103a 0x1f543dc8a4b0cc2)) (q (w 0x1fc196808915e6 0x3abc4974119800a 0x297c2b7830907ce 0x8547de8693126e) (w 0x46438187e118f2 0x1f543bc80050d3a 0x16044807f15e6 0xe4419381df1761))))) (q (q (q (q (w 0xd5417c876b14ae 0x1fc00287e114e2 0x163ef87790112 0x25fa03fc7671289) (w 0x1e845494119860a 0x4641818d510e76 0x24943a6857f07ce 0x42400286b10faa)) (q (w 0x1684090800f01ee 0x16bc2aa87791c56 0x7ea08cc7e10112 0x42a408c88ef15fa) (w 0x263445c823e8233 0x48400780f700fe 0x23cc2d785a11c56 0x2242aa87790232))) (q (q (w 0x1208cd0a9000a 0x25d20c2c927162e 0x1f840c2896515fa 0xff208cd0a90232) (w 0x3a8c233838d0fc2 0x16ac63c804b0b3a 0x142aa87790232 0x23a208cc0890faa)) (q (w 0x22408c8af3030a 0x24320fdc7e11252 0x1f8433589171172 0x1674084838d044a) (w 0x7ec2d5804b1a06 0x15543bc811915e6 0x24bc04487d5000a 0x4bd428b925a8233)))) (q (q (q (w 0x48400784a311a2 0x119c21b8b711216 0x2a340a585a11c56 0x23bc2b685af24c6) (w 0x24120fdc76b0aaa 0x24cc0a5848914d2 0x119c0849227124e 0x16bc9318a5b0b42)) (q (w 0x46404485550ef2 0x7ec47480052152 0x42a408c80890ef2 0x23a20fdc0050d62) (w 0x4640fd8225800e 0x7ec3f0818483f7 0x31e422a41859252 0x1dac2aa87790b56))) (q (q (w 0x7ec1c3818483f7 0x42a404481190f52 0xa1e0468b74847f 0x8fc3f08927000a) (w 0x42a43d481fb030a 0x7ec49481190112 0x46404490a90f52 0xd1a002c7df125e)) (q (w 0xd84093839d042a 0x6168ed8d348233 0x7ee4938afd1249 0x493211fc7e12152) (w 0xd3447487410b5e 0x134430585550ef2 0x22400286330c62 0x36f2095c12b0426)))))))) (q (q (q (q (q (q (w 0x3e2c21242ad93de 0x46415683e70256 0x249c47483b306c2 0x8fc85484970112) (w 0x249c2ff86408233 0x1854099862f0257 0x18bc4978119000a 0x388a08cc7e1000a)) (q (w 0x1dac2aa85af01f2 0x18bc30a812a847f 0x18c42688119047e 0x24bc04480050c66) (w 0x4663f080050c5e 0x24c2095cba10009 0x488430580f3030a 0x134449383b31f16))) (q (q (w 0xab42ff88f0855b 0x18bc854812b0fc2 0x1431986310232 0x8fc47442ad8112) (w 0x18c42688089055a 0x49fa156c0050c66 0x182c01f8095003a 0x14ec17481b30142)) (q (w 0x6646b188cf120a 0x190409984d10326 0x185404482ad1b3e 0x125c00286310c66) (w 0x390c48a401d8232 0x2561d983b1136e 0x14317801d125d 0x5dc0478ae6803b)))) (q (q (q (w 0x4661d98b908143 0x24a20d9cf8b124d 0x27455e42ad803a 0x12142cc80bd02ae) (w 0x95c04585370972 0x16bc156844f0d76 0x18cc31884d10112 0x4ac4748193000a)) (q (w 0x3e2429b8246813b 0x113c305838d156a 0x24a448288cf0b56 0x13443bc81990346) (w 0x27409586330c62 0x24bc00e80050112 0x2aa002c0050c5e 0x298a00ecb331daa))) (q (q (w 0x1afc10a87431c1e 0x2f60028938813b 0x4ae1b0812702a9 0x1c6a096c3ef0259) (w 0x2412123c79901a2 0x7212bc9371da6 0x186430f878f168a 0x3c077812a803b)) (q (w 0x21bc1a5830114c6 0x1fea156c3610f02 0x310440c856b1452 0xace8bd82ed06ee) (w 0xd0a172d0931ee5 0x2d2455c8b4504fa 0xc0e002893924e6 0x45ec2b58b450881))))) (q (q (q (q (w 0x24ac1818928860b 0x1f045b787c68607 0x15a48bd8c888613 0xcce09b813d0066) (w 0x446c1824337834a 0xd0e1ea8434860b 0x23a20bdc17b1941 0x207a1a3c109195e)) (q (w 0x129c6f884f70546 0x348c05c83a3075e 0x3894034852301aa 0x2e60d382c71712) (w 0x2ae494584210815 0x18f497942a38c8a 0x129a1c3c6190a3a 0x31da1c6c4a309a6))) (q (q (w 0xe1c15143d79f5e 0x102c94542a3a4e6 0xff644387ab07f7 0xff4540841f07f5) (w 0x1904694863f0a3a 0x642151d2730546 0x157c94283cf15b2 0x194435990b91026)) (q (w 0x286a1fdc6eb0ec2 0x2e446743fd839a 0x3c5c85c40b98606 0x4514372876107f6) (w 0x8e40e1850087f7 0x1264018803d001e 0x15142b284371f5e 0xe3423385a7067a)))) (q (q (q (w 0x1e0430a8619070e 0x14fc1fd403d824e 0x8f40e28898867b 0x4a2c24a805b03ee) (w 0x7de69488870f56 0x107c25081c50479 0x1e54540889d1752 0x190431f851d03ee)) (q (w 0x2e48bd9273007a 0x249405e83030546 0x234c3f588e2807b 0x11ac3958c5e8173) (w 0x8e20fbd0190df2 0x22ba0ffc05b03fe 0x424c1658c710816 0x169a11ec26704d2))) (q (q (w 0x99e233847107ae 0x7fc13b82bb0595 0x148c42c928b0816 0x99c146838d1a0e) (w 0x45ec0fb86150c32 0x11c434483f684cf 0x215c9458a81047a 0x20a4416885d10d2)) (q (w 0x148c28e81a91056 0x7dc133863f0c82 0x1e0405e81750606 0xf449281270266) (w 0x99e19e8b54847b 0x49cc1c684670379 0x24da0dec6190c2a 0x147400e911704ce)))))) (q (q (q (q (q (w 0x1e0405e8a35037a 0x8f401e8925024e 0x7618183fd22f6 0x1ba458582b90e51) (w 0x194435991f30abe 0x260c4e2835d05d2 0x64c05c911704ce 0x18fc32085170a46)) (q (w 0x8f41fe801d01d6 0x2f41818127007a 0x2c5c474401d924a 0xd1c80785a0807b) (w 0x459205cc7810c2a 0x4a2c01c872d1e96 0x2d2417285671572 0x3ac474806b195e))) (q (q (w 0x49cc1fe803d0172 0x2f4492801d0baa 0x5d4181863b0f06 0x1fac486401d9252) (w 0x19ac82787d8807b 0x413c48240b9923e 0x207a11ec01d037b 0x10e41d4805b1ed2)) (q (w 0x15ac55c928b0e5a 0x186401e90ab0ace 0x1f04152886a807b 0x2ae439684090752) (w 0x1fac48690ab0ace 0x8f412b9273007a 0x14181801d0172 0x19ac8278a90807b)))) (q (q (q (w 0x7600e803d121e 0xf605e92730259 0x23ac6d2803b1759 0x2b2c84780eb015e) (w 0xff48bd909d1abe 0xc0c01e80bd23de 0xddc8c9401d803a 0xee8f783ef208a)) (q (w 0x24ac00ec01d1251 0x16e09388e8807b 0x27b2057c0990239 0x3e2455b40b98536) (w 0x16ac43a8cad054e 0x1ae433740eb8aaa 0x1b947e481e8825b 0x8f60d68fa483d3))) (q (q (w 0x3e42133c2a90441 0x3f34492428d9516 0xa8e04791408537 0x1132152c3bd1e8d) (w 0x18b420842b9802e 0xef442442cb8c56 0xa9c53342e58756 0x3ae2d580eb1f26)) (q (w 0x1eb42a484390155 0x4b1a153c5670ad6 0x15ac3d687351f02 0x4b7219ecb390ace) (w 0x2f2a1a3c5b10b4a 0x3c04385fd1a92 0x3dc03f408782ee 0x2761b0809c81ef))))) (q (q (q (w 0x1144378808503d9 0x11f43fc41ed8d92 0x39521c3c5b90a52 0x14a46b8438d8b6a) (w 0xf5e35e84cb186a 0xfde0fc82bb0475 0xb2e3168e210595 0xfee00781251c3d)) (q (w 0x412a1fec3b122f9 0x7742fe867109ba 0x77613682db0dd2 0x17f216dcb6b1269) (w 0x24da204c25d1c1a 0xb6c49a87e51212 0x24ba16dc9350fb6 0x72c6ee44118046))) (q (q (w 0x35f40d5923b195e 0xd6c46681f08873 0x4b20f8c7ff0602 0x1a4a096c6510ece) (w 0x110632882150d72 0x2f22227c5c52041 0xd8440744518d52 0xd3450586ae88ab)) (w 0xd843bf86bf042a 0x8fb 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,17114521721),(3,12953264180),(8,2213753419977885687813),(10,3800466164085841895449),(12,2040039),(13,544758906216522944908151144581),(14,532378297340395715772730220597),(15,64986515060305552884154408),(16,9002984003701568512133),(17,123709488275657),(20,824226905892225049),(23,7932969247040047595572),(27,4764934151),(29,38385793097221177853755396),(30,64987585124560023898038325),(31,7674638256168252833927),(35,21104030033898617981571921893212233750),(36,65289558329584886253420584),(37,15369674953),(40,574473698805677192465142054952),(41,9002857885865545457716),(43,1139528365683712054),(45,118209782145048),(50,8707908152267560583343),(54,2109625640724954896890133483814928),(57,79723788034088),(58,572017632325853206),(59,84121834545192),(61,110510113611816),(63,8449581681490282053765),(64,110510717673609),(65,84121834528808),(67,557138307089100190409538191400),(68,17114497145),(70,100609676443681),(71,110511187370024),(72,38388006895679900590964765),(73,7379346223155702169641),(74,554662125221656728397125492789),(75,563003285440143392),(76,468430992672219143),(78,1040449723704746024),(80,7969952819276588195880),(81,123709488177236),(82,8302034749398053027997),(83,314474552969038610054706028588),(84,15369674824),(85,4021840617514677665836),(87,688326097714452092432729432082),(88,932347388990988431),(92,4095636594410358448172),(94,14429438073),(95,37782621617138756137476149),(96,7859182271294428389428),(98,65289853441460719838240915),(100,1022374296796299300),(104,4686035998007196393489),(105,38388006918203397829484569),(106,436900845800923153),(107,127008962437172),(108,16912474172),(109,69823915677937673894011027),(110,4706083593995028985776418560475268),(111,2535541388028047405901083754987552),(112,7748474770410060284051),(114,84122639949876),(115,8301994206005082398760),(116,86321663205428),(117,1148536116775297181),(118,117107988783156),(120,869295341517209652),(122,84122639835188),(123,8449581681490282094725),(124,117108257234996),(125,86321663090740),(126,64382863906313925882445969),(127,117108525670452),(128,117107988668468),(129,1121523865061089332),(130,8560320664684242575420),(131,7822122130718134927413),(139,139102516093015),(140,864776898751209525),(149,64986515033277358788378664),(150,8707903660213207859240),(151,21460573363691889757585447),(159,8560118008750942519336),(160,309514329482496959272414683161),(161,7859002109165579575348),(163,8117540287063797243956),(165,68725986828317),(166,3837386691972967079983),(168,569517405213601089508321861672),(176,37782621648667801081487401),(178,1270064574820999191),(179,1193503383168974875),(181,69521425955105633276846121),(183,309516445471715248288376889361),(184,121508518396059),(187,15638011944),(188,65288783485251954930679940),(189,314474250737466603459238527004),(190,136902620020800),(191,4021840617514879008812),(192,959370085729984564),(194,69219120722232883017269396),(197,5111711971772292256281481385705525),(205,9076766467046702309461),(206,53331481567249),(217,105563586043937),(218,68010268680586249578455185),(219,65289927318514506325500039),(221,9076766458802043297844),(222,85767611752501),(224,270246217769164845),(227,8485894127209840713753),(232,4612154448320548741165),(236,95118829191208),(237,74356907868122318575288452),(238,5152306513027436895630176055304232),(239,90718635196456),(240,76473634857100590621859892),(241,1040457422299242536),(242,534838459797035636284502196369),(243,125905692565556),(244,626471412876826111110282707101),(245,125905155432500),(246,5152301560964568652334852999651369),(247,1026915284114505769),(248,631419243914247312285203079208),(251,38387859348754407243718697),(253,105565331103797),(255,3837386678228132069383),(256,1298227737636726419469286296985607),(257,3837359656632313847816),(258,1112490274037334068),(259,17531416839961858464342022),(261,3800421132488487018521),(262,100617059360808),(263,96218475716648),(264,127005338427432),(265,100616522227752),(266,127005875298344),(267,38385190755176853684523796801396318248),(269,609136625549358421578225959044),(270,7969700589106730508421),(271,819750800901324841),(272,1035927981531652137),(273,4665503919507254170815735641989161),(274,12952436760),(275,9150449853405432553513),(276,17531453733450004876558340),(281,562980193548214313),(283,436899197473005597),(286,64987179102553213584441489),(287,968391031631585332),(288,572010484828708889),(289,91820295004200),(290,833265998501306502),(291,21104030036372684855894208736691290144),(292,69827377856572),(293,76473339781261803480842292),(294,74357534913280897411260456),(295,314458835273050539804672106521),(296,47832447057945),(297,64987142393719795766599721),(298,64986515060298955814387752),(299,138548935122997),(300,38388006841628458121338924),(301,6789194543930004275240),(302,8560118009300832780328),(303,8449401510561984184360),(304,8560118003803140194344),(305,8560118009300832550952),(306,7933032307332046069895),(307,1035927981732978729),(309,220455974060076),(317,563017027993190445),(319,8389607469),(321,1071984268623061157),(323,6751837129488111837209),(326,454910296172437545),(327,8523368657784918950023),(328,9076829514694921470004),(329,631423777976501805285156225064),(331,1031410636598706216),(333,6715186856612164182057),(334,67706597951743497194602537),(335,572013781216280623),(337,534855084150508433008705609768),(338,68723033874473),(339,37783433318917844056481836),(341,12913153249393488019533),(342,532371647621374206332428795944),(343,9408879935012694573097),(345,3173222820734921252888),(347,7933005259341841858662),(348,11953940565911115702309),(349,572014334193311791),(353,65289927183388373549121576),(357,8449622218285310992597),(358,106114751782952),(359,97318524297256),(360,11879702568),(361,9371972926721148035132),(362,16712015912),(363,4612235524109293625421),(364,38219686409193439637293675776390144040),(365,983093),(366,15301517385),(367,8560329699926144655505),(369,106115288719412),(370,1783494176009527342),(371,11879456808),(379,311992023466418580665611681865),(380,12282388532),(381,12550823988),(382,12013690932),(385,64987585124560023427915816),(386,25692367139167803002888217),(387,125908377215129),(388,4685968442362645880865),(392,8449478081654073696308),(393,101716839407668),(394,391851654649405462),(395,9187586560124268249128),(396,103916265316404),(397,101715899752500),(398,572025879065534511),(399,1121514518138265747),(400,846777896022474804),(401,88519209656407),(402,9002857885867223187508),(403,9002839868169239298100),(404,9002857882567748780084),(405,8486403099393105141824),(407,117659958190103),(409,3173222816336740352025),(411,29319624348477141608210457),(414,37782621594617457922113577),(415,1044961022799355956),(416,8523364137141049639047),(417,7121298999747529670696),(418,472950223541218124266982146088),(419,9076811512392449597590),(423,2089056),(425,562996687497781301),(426,101717106917416),(427,101717107744820),(428,138546988458037),(429,106115288719400),(431,1148544910853832744),(432,101717107744808),(433,69823436044574059461533828),(434,616559429417592362816523763764),(435,1139537163924217958),(436,7859132714651801419830),(437,563017029201076269),(438,101715093651496),(439,136901613223976),(440,136901614051380),(441,9003024534996757225625),(442,9003024536647970824339),(443,34088551882759),(444,382850503782170649),(445,9187586561773334364313),(446,38388006927186405009727496),(447,9150449853405433364533),(448,9150449853405433364521),(449,9150449853403419287593),(450,14905752932454842638377),(451,968387732828266536),(452,68726724927517),(454,1013428127551135879),(455,571990141984759834),(456,609140250887782074881311670324),(458,4464440867097980248089),(460,125905154768936),(461,1000286987614219289175777484829),(462,569517405693293012563367501864),(463,8523364146486898270248),(466,222852783929048801468572074013),(474,4685909879623900176409),(477,20106662772050031598192298704307986438),(481,5111771402567281864138860839272596),(483,12483698833),(484,7416460413525533196328),(485,103916399468596),(486,139100906020916),(487,139100905914525),(488,9076667382909312073768),(489,106115556941876),(490,12953460776),(491,74357461274955829695029446),(492,139100905914420),(493,139100905775156),(494,139103053660317),(495,1135012671898640437),(496,9335025395928023670917),(498,9002984003701568995476),(505,38385424153325907137044505),(507,4685941425711475925000),(508,37782621459499023270739972),(509,609131789255712106652380577924),(510,4685909879623900373021),(511,4648863265240792809516),(512,32946918298147842523758608),(513,40878588658345834333469803795362250777),(514,1148545463831027751),(515,77077581330136376671658009),(516,574473698252265859756737200168),(517,4464575976734726627335),(520,118211795820640),(522,7951016556957226502676187510800430),(523,8523364146484884848772),(534,77077544414117043620905126),(535,14757823148216879308818),(536,3578961118363446878225),(537,9002839860471584153652),(540,556749807026042494438337080331192034861072),(542,2576175541247685173355517024067628),(544,9076870067985376010280),(546,55531042127949),(547,14646962521644497838084),(548,11953868503918762827785),(549,905329640255578152),(551,64382716314346937696592008),(552,3800452665382795550758),(553,127008962699471),(554,69822218280196380820168744),(557,1044961021927202980),(558,524930102672417253277450035241),(560,9002839860471919697972),(564,3837359664329499680776),(569,572025879065714767),(573,125352446599209),(574,1040432129505411112),(582,1040449724912885926),(589,8486529200182671515712),(597,589330793846625478553500041268),(598,66498779337646440899985460),(599,74355948493304302285168775),(600,105785695184723516353790014),(601,3800421132488084480022),(602,802216581217963559589350285382),(603,13422600277),(605,15090008645184774283296),(612,224306412503116),(614,33549831559837081724575750),(621,4095636603756207259692),(623,8117540287062052216884),(624,572024226576769071),(626,463926289976598566),(627,1787959292192882713),(628,1135037413527888044),(632,314456416978594864540265103366),(633,5841574148284744592772211176308745),(634,69827377635407),(636,38388006918205595376345110),(637,37782141844153106822406162),(639,968384434159108228),(643,7637744768020833730696),(649,1787969185918369801),(653,2576168107864461350941290377101356),(656,53331481591825),(661,534852666298923245296348700805),(665,17281992423875962987930555386316767248),(666,74357461333504272507281448),(668,8302025743848334164063),(671,9335092958719869878472),(673,55531041890345),(675,702645111263764535),(677,238718269719232517),(681,3837386693622905561120),(683,9076770979996406718599),(687,8560329705974398378119),(694,819690320177823768),(696,1031427681042202664),(699,990910679573102740),(702,109959283810345),(703,34088551882774),(706,4686036001855420047430),(707,117112150016204),(709,3837377671030823395333),(710,47834259382294),(711,9408911456361258533036),(713,103915527053364),(714,35737684910105),(715,1751930493294796804),(717,7933005263191407755399),(719,999917878962077846),(729,314474551308673998739841744921),(734,74357940935341591244456059),(735,122407318197095717618630660),(740,8449590689238487203973),(741,8301940157310250983464),(744,314469716380293918000402497560),(749,21103604058719614348968641140684431378),(750,1581182),(753,65289115531151080688779397),(754,4685909884021946712089),(755,604170356326697856801511579709),(756,628947897159993720095716720790),(757,13503588686185123004494),(759,46196027622608640038666204618059489286),(760,8265042131474853978208),(761,52291945363584463420923956),(762,1824027674583597088),(763,4685941425715099918383),(766,8560118009300698333224),(767,123155503390753),(768,8265109719557211693089),(770,3800452665382795665449),(772,139103053717710),(775,463926291520200745),(776,8117549285463603519621),(784,2555883222985489329609869976092716),(787,311992325771687482215172071449),(788,106113342095388),(794,572025876515356719),(803,8301994206005082431641),(807,224307217989731),(811,3837170492802037260324),(812,22542136057861),(813,8523427204579470811176),(815,292758717542432797),(816,8486511197329034125408),(818,436884902009765913),(819,2535603288052326241976796079046700),(821,8389042205),(822,2408773159505620448431105152438176864378347652),(826,1008892088639037473),(827,21103522817663573781386730943262277636),(831,123154966519841),(836,468430990793498671),(837,13503588675189469765710),(838,9187586551327168593960),(839,3837138962656105013255),(840,65287787225962336526418065),(842,1071984270166769830),(844,8486403077402872586264),(845,4464575992126815543303),(848,9187509990130280988712),(855,609136623815170812868958421032),(858,53332153073743),(859,15638241320),(860,128108608659496),(861,7969952819276588228761),(863,15638257704),(864,64987621946012021313183894),(865,9002857885867223064628),(866,128108608430120),(869,17531453764976303055044633),(870,40133852315653),(871,106115287646248),(872,8560158545545769582632),(874,8560329705973257527336),(875,70125630542932577147363368),(876,4686022491058282971183),(880,7084238830028674629696),(881,4685936895723972141081),(883,74356059205296692592427048),(886,16577388670),(887,37782621554081212985098284),(890,623993719446414914264226988207),(894,9408947490108965724326),(898,1002842053219675251196144762956),(901,959370087005102132),(902,1031448572635545640),(905,2535558722512368551832727704436744),(906,314474551271816547086895587374),(907,1071983719337238694),(909,38387896039554180803002384),(910,833201118925619224),(911,1040432680737505320),(913,2555893131643738346019191165206553),(914,8596975459853730431112),(915,8523220010955307024424),(924,8560329705424642711688),(940,98410653196317),(941,7859159749997756579892),(942,1121513418693992488),(943,222656808927236),(946,16980549684),(948,16443547700),(949,16443416628),(950,9298276040562678857781),(951,98417364869254),(952,572017630178107414),(962,68727664648261),(963,9335092958719668560078),(964,62870636653085369849487502),(969,68726255427621),(971,436889298781052953),(972,572025876515348512),(973,77078282130749906077515828),(974,436896997912944672),(975,9335151509363249086651),(978,4612172464368526991401),(981,1819489987478298665),(983,16710942784),(989,4685972948162437439538),(991,572025878663061551),(996,138555311210687),(997,27203708975713964955967520),(998,8560118007649551155240),(1001,12483698728),(1003,16979574880),(1004,8456732736),(1006,9335025395928627650713),(1009,7933005275836059951144),(1011,41210449367516711768229467078165430325),(1019,213856219611140),(1020,7969930299079226761256),(1021,216055242866692),(1022,9335020892328396513437),(1024,8389099571),(1025,213858904293420),(1026,222652312633348),(1027,3318039),(1028,224851335888900),(1029,5608368711287790272536),(1031,69822255308792517060386856),(1032,3318025),(1035,12684615805),(1037,1416262035217067225583749476978046786330763288),(1038,38085775440764147998302233),(1039,3320765255823988736044),(1040,3350807),(1041,3219739),(1042,14905261975772418277405),(1043,3350811),(1047,3318049),(1048,3350817),(1050,3252517),(1053,1769983376590487596),(1055,3252519),(1056,139098421985304),(1057,38387158345440414719606809),(1058,216057927548972),(1059,14646976032994075500562),(1060,217707194990636),(1061,51682885181459),(1062,222105241501740),(1063,224854020571180),(1064,7969961819877565243545),(1070,216060075294796),(1071,574460400068223070638363279400),(1073,66498484090637877402304657),(1074,4665489063923997853001620215226521),(1075,65289927318514504312086568),(1077,2361467000100808409132),(1078,7969961829224622252167),(1080,8560329682882506645654),(1083,257522056241772224847162974233),(1084,3318085),(1087,1148544912062472232),(1088,8707908163804244385842),(1089,3318087),(1091,222657145061452),(1092,14647120165776485146642),(1093,217709342736460),(1094,33249297426088228964261943),(1095,15052948535398095282194),(1096,218259904036963),(1097,1819489987679600669),(1099,3173159765939943784452),(1101,3318097),(1103,9076766462650870865972),(1104,7969952819826344042629),(1105,3318111),(1106,4422080338314117699579800034803847),(1107,604183655912936424537983180932),(1108,70126220505415531740192793),(1109,1134992872366907445),(1110,1026930674324283433),(1111,2213848004917117108228),(1112,2213848004917117394950),(1114,4462518872524992528125962727432245),(1116,563005483121025065),(1118,20937592538597162213973322437239185426),(1119,3837386693620959092741),(1122,1031448023216103557),(1124,4538394495273078022217),(1125,1062977070777532501),(1126,110510717607976),(1131,7637659195779623010437),(1134,38387859348748909282779161),(1142,38388006891177951707627582),(1165,2089320948200522316165638569402393),(1168,65289853400911829846237224),(1169,8560118002702353498152),(1181,609136020532996767301737037958),(1182,4362559541),(1183,38387195238944507204976679),(1184,571993588077164205907767263272),(1185,562985691106353184),(1187,345764107699067652617572151408804045684873),(1188,606657118139867958031944941700),(1189,8560158546095391178792),(1190,8523364153085175996551),(1192,76773504597268779843895321),(1193,1121523864994226360),(1194,30239321432071),(1195,8449577176787116400692),(1196,1139536064412590180),(1197,33551454891329966674599942),(1198,35893516918730857462395918892006711334),(1199,105561640116277),(1200,65289853400928323191906440),(1242,69521204589664903401627795),(1255,463922444504809545),(1257,8117540287063797211188),(1258,69827377741886),(1259,65288783381671362860073000),(1260,68726255427661),(1261,905307647540011142),(1262,110511187443849),(1263,41875144485144063628145144922815725621),(1264,4026982453),(1265,6936804518167793008680),(1266,2576175536109455283082613892792364),(1268,1044961018638082133),(1269,463922444504735766),(1270,4095636594410358423596),(1271,1148544910854660136),(1272,139104865656919),(1273,69823399006939383589814312),(1274,628947896754016697597784391732),(1275,534854479650565519360508985384),(1277,65289853400915678338400296),(1278,712789),(1280,84122639843380),(1281,574473698252265853157117050920),(1282,9002857885867558862900),(1283,29781374234875278603019583498642243884375584538649),(1284,7969952822025367101492),(1286,1040457422299570216),(1287,977347095474798616),(1288,7969952822025031721012),(1289,3542202753600629358668),(1290,9408668240540165390376),(1291,534845713204365852970920181800),(1292,64987179143083960426365063),(1293,468429892288585764),(1294,8006751703236677795904),(1295,8449437548705657290792),(1296,833201119059836952),(1297,8523224525002375233576),(1298,1139527816062410804),(1299,4464566958540355608614),(1300,37936842579973),(1301,14905261975772955222054),(1302,468429892288651341),(1303,631423173033967626705810300936),(1304,604181237028121879175312220212),(1305,106113677860892),(1306,88521223381056),(1307,4021840609816753848364),(1308,1040457421293019176),(1309,689132662241525788),(1310,86321931657268),(1311,1112492474402766900),(1313,4990047223805073543605530114949160),(1314,106115288473640),(1315,2109625640422907954463209425141764),(1316,3691421732),(1318,1108012517094187048),(1319,36573806365385931802943496),(1320,1139534415010627648),(1321,9002857885865813893172),(1322,959370087072161844),(1323,117107988676660),(1324,53332421566486),(1325,990910129816936500),(1326,1062975419294580776),(1328,68725181521949),(1329,84122438541352),(1330,609140250887782074881512988724),(1332,121510330744989),(1333,70125667499474967975755911),(1334,55617340003327623834951720),(1336,968374534258720808),(1337,1139511321576022068),(1339,140200551833772),(1340,609136323244053498928696819752),(1341,74357940935341591244529716),(1342,88520954478620),(1343,8301994186211859808392),(1344,69825498669118),(1345,468400752277372933),(1347,9076626847212990808115),(1348,9187586568370605596856),(1349,5704810547),(1350,968391031027605556),(1354,74355690162263947768733721),(1355,8389091381),(1356,314474552378625695109095997484),(1357,16980287575),(1358,118207768879236),(1359,9002839868169843277876),(1360,84122774044758),(1361,7932928714642998607924),(1362,100615582834820),(1365,68727664451613),(1366,328785314934104086),(1367,55529364168745),(1369,9076626847213594787892),(1372,5704745013),(1375,117108257235078),(1376,65289410570967669760229521),(1379,3578997148809330630678),(1380,139650863194285),(1381,8523849788),(1382,1121498015665127448),(1383,571992890495336480),(1384,571992890495352870),(1385,562985691509088288),(1388,86321931657350),(1390,69827377504309),(1393,604180027954728311956192665652),(1397,609122116668293274852361936928),(1398,3800421132487614603289),(1399,702640713217089569),(1400,38387195238940657437827113),(1401,999917329071923353),(1403,436895896790343705),(1405,1613909),(1406,68723839262773),(1408,30226466269133452689842180),(1411,572010484829143110),(1412,8523368657785120546951),(1413,7674624745370176069774),(1415,34088551882790),(1416,468430992873914404),(1419,436889300391763993),(1420,571992890495377446),(1421,1022420481855488052),(1422,16712114228),(1426,38387195238940657974698009),(1427,4685909891719534927897),(1429,3726571094801937383432),(1430,8412688192242478899252),(1431,55531042127945),(1433,8523849836),(1434,15905824890),(1435,73753035317191151377686650),(1438,1022418281489924148),(1439,218254266122244),(1440,696371),(1442,6778691657),(1444,5704687652),(1447,136901614297140),(1448,4464566976134219612168),(1449,106115691372716),(1450,139103656788032),(1453,8412616117598292582454),(1455,3837251556495415623705),(1457,73751411801016595033145396),(1458,117657945956485),(1459,631424986976031819071848169606),(1460,604184865318429938479321612437),(1461,2039872),(1464,53331213426705),(1465,8389140533),(1466,40134926139417),(1467,468430989786751023),(1468,68727664549933),(1469,8389492821),(1470,563007134804615245),(1471,38083524775852071021019158),(1472,69825297080375),(1476,436884902009708561),(1477,105565935550637),(1478,1139538264443338916),(1483,2039932),(1486,70126220757660545743331415),(1487,972895730301067411),(1488,14966071328),(1489,328793011515498503),(1490,1753173),(1494,30240126844950),(1496,118209782145156),(1497,3726571094801937383449),(1498,117112149426308),(1499,8560320698775009263749),(1501,75566940623001156706558099),(1502,69825498636320),(1503,8523260544995784310824),(1504,1121523864993734708),(1505,959372835784204340),(1506,9076694401758298259591),(1507,38387490413869084560539692),(1512,7969822193993922060423),(1515,65289410679057909577621637),(1517,105011884302430),(1522,9334881253798960111668),(1525,896273507364388902),(1527,9076811516241478590614),(1529,1035937873579024425),(1531,463918595878494230),(1533,7859141735599918260276),(1535,65289410679057909309022260),(1536,463926292795432998),(1537,4503229787092090940668270696914985),(1540,1040457422433992870),(1541,3837359656632179826705),(1542,475414918952767379477702828056),(1543,4058752127208035786790),(1544,1144019871287713966),(1545,8117535783463565893684),(1549,32945590051500394952376348),(1550,117659959222405),(1552,76472417308931985159430196),(1554,544992186539229222),(1555,73751743860435316169031732),(1556,9335151509363249086587),(1558,8523409190730717511816),(1560,1139534415213011092),(1561,1139536614974365860),(1562,1108012517295775942),(1564,69827377872958),(1565,9297978754048064987190),(1566,9298194926832661831741),(1567,9298059818841827450941),(1570,9408668240540568223894),(1571,126459139006569),(1573,32946549349750620708782124),(1574,2109620692289712716710386317246500),(1576,8449568153646620778548),(1578,824242854582960260),(1580,968358592548855860),(1581,3173213809135472132100),(1582,125357748330601),(1584,7047444454062500708488),(1585,9335065929424986906676),(1587,1842040971433844782),(1590,486445391383175204),(1594,752158315597078564),(1596,1040453574143418569),(1597,1787959290313760772),(1598,7121271971551084273725),(1604,3173083187703512612868),(1606,7315562573),(1607,30238717452307),(1608,212949263467218826628199448582),(1609,10133700633),(1610,8560320691626237272116),(1611,34088551653395),(1612,14631444681),(1613,69825498669088),(1614,959351393092788276),(1615,4990042282926429514364092131991689),(1616,37479061866046405432672284),(1617,37478951172067865758367772),(1620,3837386691973973729321),(1626,69822679752751),(1628,391843407506776071),(1629,604183655912936430039030988932),(1631,968391031362986036),(1632,106113677893648),(1633,3837386691975785865248),(1634,968374535333232772),(1635,19345063877848428137775132),(1636,534855084593248318369779728436),(1638,125357748953229),(1640,7084252355671836254233),(1642,314456114820962973672685223952),(1643,572025878461554743),(1648,69827176046639),(1649,69825296998447),(1650,2072640),(1652,55531444805705),(1654,3542180230654153293840),(1655,35736879570961),(1656,9187437916044307701812),(1657,3320778767723590647824),(1658,896324634721984520),(1661,2361444477154332344336),(1662,3837386676580274069545),(1663,981902929958609095),(1664,69827377504285),(1667,1824027674583752780),(1668,109953914503193),(1669,14942434723934132338750),(1670,1783495277937418316),(1671,436900846203641888),(1672,70126220825214540153864254),(1674,8389140539),(1675,1581180),(1676,572024229395554366),(1678,2039934),(1680,9187523500929902125108),(1681,53331481927712),(1682,139100435251254),(1684,69825297129531),(1685,139654956302400),(1686,4685968447310448222249),(1687,1071983720276877513),(1689,468430992873545735),(1691,628938526951513701686440427536),(1692,103908211408928),(1693,4464472393944773500953),(1694,572024229395554336),(1695,247720521641435143),(1696,1013428127953821748),(1699,4706091023448653364388929567383605),(1700,108312969494662),(1703,3837377657284981891077),(1704,1148555359436914878),(1705,1040449725718405270),(1707,65288783381669163299807284),(1708,954848892909838389),(1709,122604070346814),(1710,1843320),(1711,1015872),(1712,8389492827),(1715,8523395679382079217814),(1716,574473094970082794893887996036),(1718,8560262138234951311495),(1722,3837386668332997222436),(1723,8191327264457543311495),(1724,8523395679932774531204),(1726,1842020079102066713),(1728,4612154448320548937801),(1730,490938544308133925),(1732,463906499438460975),(1733,3837386691972967055367),(1734,2089231806845254059076751080964100),(1735,468430992672694351),(1736,468430991934496847),(1739,6778691589),(1743,436900845800595473),(1745,53332622712861),(1748,9002997515050206601364),(1750,1031424930250530868),(1752,9335016377178527531072),(1754,8191327264458147291289),(1758,69521167687169556727668870),(1761,40136536694801),(1762,7969822190145161560199),(1766,3732416491514292810961997271851081),(1769,1099008066954502308),(1770,463922444504834121),(1771,9076770979996407218326),(1773,628947897897719350260078379060),(1774,1842020078028251140),(1776,1031445275377049801),(1777,1121522215726686392),(1782,53332421566496),(1783,68723839180832),(1785,9076770979995400216723),(1790,53328260309014),(1791,53330676228118),(1793,40878264097695863098152565067800059912),(1794,1013430326977044532),(1796,1108012517094449353),(1799,968375087236694163),(1801,14905541204447678767136),(1804,70126220946839223790018693),(1805,9335178530960543547549),(1806,9335065929974743187604),(1807,9076770979996205965462),(1810,436884902143926289),(1812,8449622214436684669076),(1814,8191327264457945718919),(1815,4686035998008270028825),(1816,611612505554079163135789662260),(1818,8560320698774203703348),(1819,139096341798996),(1820,4686035998007800373303),(1822,574473094970082794893888102536),(1823,35737685082141),(1825,1139528917520195737),(1826,68723168157725),(1828,10805321822),(1829,292768064666312729),(1833,1139537157682937943),(1836,7969714099905612644361),(1837,571992890830938160),(1839,571992890495352854),(1840,9076798003793396162695),(1842,1040449724912705683),(1843,41210429085107108116559043130914144309),(1844,616563056195096252046170423348),(1845,7563957791726800871560),(1850,70126220906302428560302216),(1851,2576106207235092483328596299292701),(1852,990910679572701236),(1854,1121522215726538905),(1856,9076784491345178968159),(1859,7933005276386017091719),(1860,65289410679070554162667655),(1862,7932955736241568268438),(1867,7969880750134456926341),(1868,65289927187904617560219783),(1869,139653010940109),(1870,1121523864859762841),(1872,8117526774614708133940),(1873,1035953266741813289),(1875,8080498149338322731155),(1879,4612122903329531928601),(1880,65289853509024612403519621),(1881,423386197419933718),(1882,16979533911),(1884,8523251547150365376678),(1886,140203236565190),(1888,950360687451996212),(1890,727940178971584252433408524294),(1891,70125556787483129102409863),(1895,76473561164703735578198173),(1896,65289853400911828973822004),(1897,69827377405981),(1898,68727664451629),(1901,8302034750497363517593),(1909,247727118711201797),(1911,1040457422434017446),(1914,959367336950964276),(1918,3800358072196287201305),(1919,8486403093895547002934),(1921,572025879535558743),(1925,127008962355252),(1927,4686036001855554265096),(1929,572010484829003801),(1930,114905475432480),(1933,1103499020117516429),(1934,69219305180665321144688788),(1936,544996034964398118),(1938,55529028624425),(1939,55528894382085),(1940,3837386660635610390535),(1941,463901001746030614),(1942,3542202751401538994252),(1944,391853303446970393),(1946,47833453633555),(1947,463918595274121235),(1949,33539064520742),(1952,4058752127208774099017),(1953,9187577554574280941721),(1954,47832447000584),(1958,40134120775697),(1959,31133160660864922755940356),(1960,4649011904371877331020),(1961,47832447107091),(1962,563017029335531597),(1963,722988418703555085364703068164),(1966,423386197419933721),(1968,9002853371271070253108),(1969,53331213131793),(1970,139652338819167),(1974,572017629976780822),(1975,38386900045993434027507756),(1976,4464566973385440542788),(1978,1022438075987951764),(1979,76473044561290229835415580),(1982,1144037465621504206),(1984,29140413915141),(1985,9298059812248247607377),(1986,1139533859148005463),(1987,21762140573662811898560516),(1989,85768417058849),(1992,55528894382121),(1996,67103352950413652806238343),(1999,534854177714488233604045406340),(2003,1648378493358686257),(2008,4649142491166938611741),(2009,990909029500002437),(2010,3763527634444456624153),(2013,562985690569449504),(2014,140203236565158),(2015,3726571094802407170056),(2021,4612122903328390979609),(2022,4685936901221664596009),(2023,4464575966839121977352),(2024,4685972942113311342617),(2025,15052980062794107060241),(2027,14647264289761727758386),(2029,51682885427219),(2032,4685909891719199383577),(2033,572008833883758630),(2034,391851654649405465),(2036,38387232159450402621153321),(2039,31131795439656287464644612),(2040,436884902143983641),(2041,38387232159441056772317225),(2042,25993934493259411985842180),(2047,3837251556495415607321),(2050,4058752127208505663561),(2051,69825498636368),(2054,454896551270432809),(2059,68723436593188),(2060,572024229798355023),(2061,572013783632502857),(2063,4464575992130506661895),(2066,3837283095438514528281),(2067,110511187370000),(2071,35737685041184),(2072,30829748429675369062522886),(2073,1819524072808636460),(2074,8117540287059971874949),(2075,8523409194030192042134),(2076,68010194893611054184792209),(2079,240189082819664412155060797484),(2080,15052980061144839979040),(2081,65288783381669163500634128),(2082,2398355985748178935849),(2087,46733606690845),(2088,1843326),(2089,468412297619251205),(2091,906210194384828244073138995238),(2092,69827377619015),(2093,1843324),(2094,1015904),(2095,8389353532),(2096,563017030409134125),(2097,16979329088),(2098,12953026656),(2100,123709890871453),(2102,68726725025851),(2103,572024230267854903),(2105,55617340012335922936791142),(2107,53331683188761),(2108,55529699713069),(2109,2072672),(2111,140203236565127),(2112,15100510272),(2113,441397847553171506),(2114,126451958226985),(2115,74356059178275094828253334),(2117,1148544912062988454),(2118,35737685041193),(2119,572025875844210733),(2121,69825297096763),(2122,9408695262138332397718),(2123,65289115526649130328965268),(2124,1139536613296603300),(2125,222855504012178968679329153063),(2126,30240126869509),(2127,68724644683836),(2129,8389492787),(2130,562979093835259945),(2135,1639370194458026028),(2139,2662693),(2140,1099008066954502340),(2141,77078282337941882249027756),(2142,441397847553171511),(2145,869283249036984348),(2148,69827377356839),(2149,1843264),(2150,68726724984883),(2151,140203168415808),(2152,2089024),(2153,1032256),(2155,802216581217963555740656402436),(2158,968374535534575763),(2163,1819489987679658030),(2168,88520953921552),(2169,117661972742198),(2170,562985691710447648),(2173,1013398437112578076),(2174,8486403079601895841820),(2175,343040519089412104530918533594488014602294),(2176,117661972824128),(2181,1581152),(2185,123707272953910),(2189,40135865606151),(2190,123703581974581),(2193,123708480487488),(2195,572025878663061566),(2201,1139536058171293783),(2210,139103724937380),(2211,3837386691974577856580),(2212,571992890495377430),(2214,74356280539203979342659716),(2219,11953940565911451246596),(2221,255033179546553311831286497284),(2222,88255274473445787856863236),(2224,1099005318041018564),(2225,35737819324445),(2228,2039904),(2229,3837359658831538847752),(2231,56825601668094157741260933),(2232,53329065615377),(2234,2213848004916915970054),(2235,139101174472756),(2236,127007486189734),(2237,696339),(2238,4685909879624235933725),(2241,8781695141206782714022),(2242,100061396803607),(2243,2072696),(2248,436900846203306001),(2250,38386715538020300755558444),(2251,391835709717291015),(2257,122608030015634),(2260,67405731997284298554245260),(2262,70126220505421030774784055),(2264,1022421581367271574),(2266,1819487788119474205),(2267,69826370822199),(2270,3557064723),(2271,47830903496723),(2272,1013427027301343385),(2273,1139529467276009619),(2276,1736791),(2277,12819341489),(2278,15905841277),(2279,1026935627428962436),(2282,423386197420032007),(2284,3837251565841264443409),(2285,1031444175731146949),(2287,436884902144081945),(2292,564563529583925776382690467982),(2294,16979787863),(2295,571987392802971689),(2300,1139531116745236676),(2301,125348016988201),(2302,65289410570969868984828037),(2306,7084369465202650300469),(2308,4989943235330579381096770515427401),(2310,3800484190580187258921),(2311,463922444773285961),(2314,950316152532951113),(2316,8486204919017993150497),(2317,571992889958408224),(2319,70125556787483128968192145),(2320,563005482785480745),(2325,8597146621932096512134),(2333,68723033800733),(2334,121508518387858),(2336,562985691240636452),(2337,4464440855001540362265),(2340,9076811514592278274198),(2344,3557171245),(2346,8043753304171084284040),(2347,1135030266232430748),(2350,38385719337267581029810204),(2353,9076798001594171441305),(2354,9408879935014238273736),(2358,544758907139085354416674603140),(2359,9335178535360335151292),(2360,574474001627504458328219648134),(2361,69825498570825),(2363,8523395679932775022742),(2368,4685909879623900274705),(2369,8523364153085176357047),(2378,38388006747047917942849564),(2379,1062976521022120100),(2380,123314270987379752888311884),(2381,563017030140936269),(2388,106115557081140),(2389,117106310848599),(2390,2089231806845254059076751081005060),(2394,8523368657784918974599),(2395,314470321470447071964445335577),(2396,609140252326772244314829594757),(2400,4685941425712012869679),(2402,307028474806638644704122732566),(2403,4021840607618468773892),(2409,1753300),(2410,139652204838999),(2411,139652339761278),(2413,855785096552194183),(2416,309521886080683929680843751468),(2418,59927410679853),(2419,69827377405997),(2421,8412152194057900466201),(2424,6715317457704769298486),(2427,1044962121573064870)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2749861 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3ac492b922b243d 0x15042e28fb308ae 0x124e38791828917 0x2ca08fc11f14c5) (w 0xa1404f8789007e 0xfe0c8818b07be 0x1d9c55283750d21 0x133c28891e90c22)) (q (w 0x17040da81b10996 0x26fa059c0f32382 0x26ea0c5c901060e 0x3d3a0dac8fd060e) (w 0x44c593854b14b2 0xf7e30e884b05da 0x187403a92b71d65 0x132224ac98500eb))) (q (q (w 0x46f42ed44999a46 0x265402589c0893b 0x128631a88b0893f 0x6948cb91bf09e1) (w 0x1e746ee84988997 0x6946f68ac70cb2 0x133e3ed89348933 0xbda269c8a7001d)) (q (w 0x23ea26cc6170c36 0x264a26ec8f30096 0x1d74477418b8316 0x6642f244e391e6) (w 0x9a41048f3a89db 0x21843fd83c5107a 0x9f496285970216 0x9a681884468413)))) (q (q (q (w 0x1e3c1d584e105ca 0x3c9c13e84ed0412 0x826176911b061a 0x2e8c134c2691091) (w 0xdde1bb9030878b 0x380a220c77f0881 0x129a223cd9f0c2a 0x271227bc47100b2)) (q (w 0x45c489436786ce 0x186c45e4501923a 0xc08e86cc8a2b 0x4524085803a8a6f) (w 0x446c1de82688a77 0x2a5c114454993c2 0x152e1768f810453 0x4f402c8061115d))) (q (q (w 0x159652889a08ac3 0x4be341812f0d09 0x7522b4c20d0691 0x45c4e645378a6e) (w 0xc2a2b7c58125ae 0x1cb45974597a19a 0x152e8f7854a8b33 0x21ac4ea84db1871)) (q (w 0x207c3448c388b3b 0x406c2c292e7178e 0x2a5c23686a508e6 0x148c22345a185b6) (w 0x210c49744478346 0x26a22d2cd17124e 0x173e16d89b30606 0xb6c4cc8303132d))))) (q (q (q (q (w 0x19c0d1813c8bab 0x416c2d289248baf 0x176e05e82da8b4b 0x2f449645e5925a) (w 0x25a400289728bf7 0x16962d285e48c17 0x7c2af87530681 0xf541ad86d104ba)) (q (w 0x7e49382150d7e 0x46f40e18727119d 0x15402c80611912 0xcb42eb813d026e) (w 0x4ec44b84a48683 0x24bc0d283408c23 0x24b42d28933003e 0x1f544d74341a0b6))) (q (q (w 0x271c00289a88b4b 0x273400289ac8c27 0x18b68f689368c57 0x744ce43418682) (w 0x119c604462f85b6 0x10dc11c839503e6 0x1b948a290b90386 0x18c603586b10ec2)) (q (w 0x2c5c3f58f2512f9 0x3c944b54633924a 0x18ce1a086331362 0x403231acb1719c9) (w 0x25ec2108601150e 0x3efc0f987eb0706 0x18d45ba89b11766 0x1e0c3be86310c66)))) (q (q (q (w 0x24cc16d834100d6 0x18b449b87e9125a 0x1bfc30c80a68683 0x1e3c6918d3d0bd6) (w 0x10bc263868a814f 0xc2a4442f9112 0x9ac4488737085e 0x22ec56583ab05ca)) (q (w 0x138484782ed1076 0x82456545498f1e 0x8242b185488413 0xc14524420995ba) (w 0x423c24b82090baa 0xc1677583c48413 0x8261a08209125d 0xf161de86df0491))) (q (q (w 0x24b2104c2091249 0x82456e8933003e 0xdf42a5401f8682 0x249416d86b100d6) (w 0x8ea104c01f0682 0x15263c78ce12192 0xdf456e8a970b39 0xb6c358806b0a92)) (q (w 0x8241a0832d0a93 0x7e1a0911d003e 0x82600f8fb51249 0x24bc499861d101d) (w 0x2efc35f8b9c8a97 0x17ae196897f12f6 0x7c2f5835b0a95 0x33d47ba42098412)))))) (q (q (q (q (q (w 0x8222a5c6930d2a 0x3cc42a44209a196 0x2b7400f83410412 0x144bc401f8682) (w 0x19c2234209930a 0x111e00f85e480cf 0x3abc1f483ed0609 0xecc920866504ee)) (q (w 0x144dc4305834a 0x7c8694549934a 0xffe54b83fe8bd7 0xd0449783051039) (w 0x24e2182c5eb003e 0xc1618287df003e 0x12641a0d051125d 0x7c22383050bd6))) (q (q (w 0xc161d589e0803f 0x360439b855113c9 0x1b348ad83f90c9a 0x1a94960908f0f1e) (w 0x2cca1fcc2db05da 0x12a428e8447946e 0x31ec09a8a291e4e 0x4b0442484e707f2)) (q (w 0xc1484782ed0d4a 0x147c223449985b6 0x6ac5148f270952 0x20bc2738c7b026a) (w 0x2a5c426884907f2 0x423c17686a52582 0x4d624c82db1c8a 0x14da1fcccc104ad)))) (q (q (q (w 0x2ccc28e86dd09ee 0x201c41a89d51a0e 0x1a94426884910d6 0x111e16d92e7152e) (w 0x201c28980af0271 0x1ccc36c884d1092 0xb6c35291bd061a 0x10d41ad8924815f)) (q (w 0x1ccc1f3830b0742 0x111c37d86d91872 0x1ea435283f9015e 0x175c09a83d50f1e) (w 0x357c00f92e7152e 0x249c3f9892f05b6 0xaac18440af8bca 0x129423586810a4e))) (q (q (w 0x139c2898a290952 0x21246c6889b1146 0x9f41d190e7002a 0x29244f08b19192e) (w 0x1a9417692c107de 0x3fc209ac2db1b86 0xb243268f210f76 0x81c41a885322ba)) (q (w 0x81e16d8849108a 0xaae15d83f11fe1 0xe8c17880cd040d 0x4d46e185611912) (w 0x18402c902f026e 0x1a9415581a5027a 0x2bc00f905d05b6 0x15dc78d8578826b))))) (q (q (q (q (w 0x4d2103c5550b52 0x4ab2057c0af15ba 0x179209ac2ed1b12 0x3e144db40af815e) (w 0x45c3f989828593 0x25c21adc2c90aca 0x38dc49b405780ae 0xb6c4fe85a107f3)) (q (w 0x21e402c90d6888f 0x16641988370fee 0x1a1c5fb80390999 0xc3439987351e82) (w 0xb6c23686a503aa 0x1b3413e915a8073 0x3cdc0898a4913c2 0x133434341d5952e))) (q (q (w 0xc341de87331e82 0x1842528017061e 0x2a5c23686a50002 0x4b942cb400185b6) (w 0x16401c8061877a 0x2a5c0ea87230002 0x3cdc35289fd08da 0xb6c4fe83f905b6)) (q (w 0x600f80af088e 0xbbc15d92511941 0x72c7c08fff061e 0x2dd40d287970d4a) (w 0x19ec841403985b6 0x71402cc17b1942 0xbc48de80cd0616 0x1b8c09c80391912)))) (q (q (q (w 0x1e5c352806b07ee 0x11c416d8b75034a 0x8ec3408c388073 0x2a5c1528cfb10d6) (w 0x1ac1fb86e30072 0x2dd40d285d70d4a 0x424c185403985b6 0x102c04c8cfb0e66)) (q (w 0x3282057c2db0d4a 0x2be05788b12126 0x7160e292511ffd 0x18f40578a971531) (w 0x175c0d280391a76 0x71409c8b750f2e 0x1a9403583f70dc6 0x1e54312403985b6))) (q (q (w 0x8ec34084b0815f 0x46d467d886b1146 0x11ac01c8f4d0752 0xfdc0e284711162) (w 0xb6c35286e300d6 0x3e0462d805883ab 0x4e40ea8ca105de 0xfdc0e284711162)) (q (w 0xb6c35286e300d6 0xc2405787c280b3 0x10844518b5f0d02 0x22c402c90e7083a) (w 0x7145ba847108d6 0xb6c352806b07ee 0x1ccc04c40598072 0xae2057c8b10616))))))) (q (q (q (q (q (q (w 0x490c20590530ebe 0xea48da8cfb10f2 0x4e40e280af1e9a 0x34ec26a86a500d6) (w 0x8ea0eac2db072a 0x20c433e81ab016e 0x455c2ec887b0e6e 0x424c7c08f2d1426)) (q (w 0x328437c82ef0716 0x21dc5ba81d502f6 0x1b8c1fb80af0072 0x1a940358139038a) (w 0x1641ca8d3b09aa 0x45ec86b417b85b6 0x21e42059053167e 0x24f487384211092))) (q (q (w 0x2dd402c839502f6 0x1b8c1fb80af10ee 0x1a940358139038a 0x28dc6b0405985b6) (w 0x228c37c8625098a 0x213443587c50f86 0x1641d983ab0f1e 0xfdc43b8039015e)) (q (w 0x71403581390dc6 0xb6c2fd82db0d4a 0x420201cc001003e 0x33b46be82c90342) (w 0x406c30e84c90b42 0x364410584d51236 0xb6c23686a51a76 0x20c4160843880b3)))) (q (q (q (w 0x22dc7ff8a97146e 0xd6c6b090af1b0a 0x71426a82db13fa 0x24bc3ef856e815f) (w 0x21dc7a880af16e6 0x2bb45ba81c50c7a 0x364410584d51236 0x16423686a51a76)) (q (w 0x7c000803905b6 0x341c68788868003 0x23a200fcd231936 0x10ec38240018002) (w 0x1e3c10184a920b2 0x9f452440398a46 0x67c00f405993c2 0x5ee2af800e815f))) (q (q (w 0x6ae1d781c11cb5 0x1e040948301210d 0x71632681d08383 0x74628e909f0945) (w 0x7563c7836b160d 0xe213ec4530f0d 0x22ec05381a900d2 0x47bc422884d1056)) (q (w 0x1ac40e690171da6 0x4324513403985b6 0x29e3c782db19c2 0x11a441580690351) (w 0x2a5c32089ed108a 0x1efc769861d1e06 0x2132152c2db0d62 0x207a15cc7bf152e))))) (q (q (q (q (w 0x14cc05f806907ee 0x2fe16d86b10b0a 0x2fc0e6901713c9 0x11cc2c288870572) (w 0xb6c35889fd2036 0x358494c40bf88da 0x11b44fe8a37096a 0x13ca15cc84f10f6)) (q (w 0x74425184a7077e 0x213441782b90a3a 0xaee23682db0d62 0xdf40ea80690a65) (w 0x11cc2c280bf038a 0xb6c35889fd2036 0x1a2421140bf88da 0x1c0446441c5857e))) (q (q (w 0x213c26188c30f62 0xb6c3588a970572 0x110c7f741d5817e 0x7543078c01201a) (w 0xbbc1d4830a83ab 0x4dc019813c8573 0x4dc09e85ef0593 0xfbc1bb8b1885df)) (q (w 0xd6e49e86ca8613 0xd6c20e8377161d 0x269a1adc93d13c2 0x26c21b5c9c1000a) (w 0x46421bbc97d0fda 0xdf6873881f1a0e 0x24aa1cacba118f1 0x24b449483950666)))) (q (q (q (w 0xe560d288431266 0xb9c47187e911b5 0x68452481c304ba 0xe8c1848cb5084e) (w 0x2c641bf830b03e6 0x1e0c19682ed07de 0x23320d0c41905b6 0x24bc2d88739173e)) (q (w 0xdfe24186bf124a 0x24a21d4c3dd24dd 0x1afc0d0892d06fe 0x357c00083951266) (w 0xfb42188f868343 0x4f41ad82c9191e 0xea21adc1a51dd6 0x1d2c39e891f079e))) (q (q (w 0x2a5497b848d0e2e 0xd6c30582150daa 0x143be89950906 0x169416d86130d7e) (w 0x357c0d0862b0fae 0x24c20d0c00105b6 0xd6e5d681f31dde 0xdfe4cd8a3912cd)) (q (w 0x344219bc3371255 0x2c646a381f30c2a 0x18b40d0439587de 0xea600089288343) (w 0x24921d5c0590341 0x16ac09c80551282 0x1b9a1decd530212 0x1b543a9892716a6)))))) (q (q (q (q (q (w 0x1df413a8d25042a 0xf7649984830d8a 0x24cc83c8ab906fd 0x120c1de83dd075e) (w 0xeac0d089330752 0x47b449641a1926e 0x68649b81a106ff 0x29240e5853b16a9)) (q (w 0xeae16d85810c26 0x14ea1eec1c32289 0x40321fcc2ed1f02 0x37f41ad8b811942) (w 0x31e420881090c2a 0xd6e8f782ed1aa6 0xae46fe810b0ced 0x255479282ed1f02))) (q (q (w 0x66c5c042b99492 0x266c9628ca10212 0x292418582b907ba 0x47bc241877d1e4a) (w 0xdda0cdc35b05da 0x66c5248f2507ba 0xfe41d481a10756 0x66e02c85db0342)) (q (w 0x190215cc01d130d 0x193c7f887370f7a 0x46f40668f910462 0x4f401984f105e2) (w 0x3360d284bb026e 0x7a63b0845303d1 0x41ec0d080cd19c9 0xb6c0028d2a819b)))) (q (q (q (w 0x848fc925486b7 0x16ac3b192831762 0xdaa010c4831aa6 0x21c41e781e9051a) (w 0x247c69b86bd086e 0x4f408480550b2a 0x268c67781a5026e 0x184c4ca860b0042)) (q (w 0x8616d8581000a 0x16c45cf80811859 0x33bc47280211372 0x120c1ad84190706) (w 0x33430989950c16 0x140d080010f06 0x24dc0cd858105b6 0x269a010c93706fe))) (q (q (w 0xae416d40818096 0x10941d18134819b 0x4d61f791490356 0x45743268cc3140d) (w 0xbbc08e805d05e2 0x201c4418835107e 0xb2442688491022 0x24f48178137027a)) (q (w 0x47615581a505b6 0x66e00080150b02 0x3784007886d12d9 0x16ac30683e12386) (w 0x6864948555120a 0xb6c2ca819b0d3e 0x846728001002a 0x339400a8581066e))))) (q (q (q (q (w 0xccc4d1419b8042 0x182c2ca891f0ffa 0x1400a819b132a 0xb6c01080010b02) (w 0x4d20cdcce5034a 0x45c08e81a51dd6 0x1a7c040411d85b6 0xb6c08b8989023a)) (q (w 0x26244fe89868103 0x404092d2823b 0x2060cd802119ca 0x4d616d81170b49) (w 0x4d609a808925ad 0x20616d819b0102 0x66e16d86a70939 0x22020d0c0010341))) (q (q (w 0x25b436486e51682 0x30cc49841e992ce 0x8c421383e72362 0x69409b813d0212) (w 0x3340f481cd0386 0x16540cd81cd0342 0x10641c186a70002 0x847e681a50f06)) (q (w 0x33616d808119ca 0x265c21b8a8b1101 0x12c84c86c90dca 0x26240e181cd12b2) (w 0xb6c0d284cb0336 0x33940108001019a 0x176c09a40218102 0x11da010c02105b6)))) (q (q (q (w 0x220c0978ec50df2 0x206422883d109a 0xdc09c80351849 0x41ea01bc0811a66) (w 0x2eb2010c9370042 0x9a41148c7b006a 0xd64f082e5152e 0xc793842f1fad)) (q (w 0x211413588bb006a 0xbb49738a9705ca 0x9643c784e113c2 0xe010800125ce) (w 0xc49983bd1259 0x4b1a001c0011252 0x2d242b58793002e 0x4b9c001892b16f6))) (q (q (w 0x1c52001c0210002 0x1efc4ea8035952e 0x840018fb50c3a 0x2652001c02115ba) (w 0x244a040c989000a 0x17ea066c91f000a 0x7c2097c2db0006 0x24e449389250096)) (q (w 0x4bc4998fb51252 0x268a09ac0010006 0x27f409a819b8112 0x4d616d8003025e) (w 0x250c14c8fb507fd 0xecc0d28eaf0cca 0x84001812f026a 0x362c03782288007)))))))) (q (q (q (q (q (q (q (w 0xa7c34f864d1e4e 0x4be16d908f05da 0x4bc498804b1255 0x203427381a304b2) (w 0xbb414f88031092 0x4be4948305211e 0x1934793814d1b19 0x24b4002849f0d3e)) (q (w 0x16454b8b7f0216 0xb6c09782ed13c2 0x2241a989a280b3 0x16616d812f00b2) (w 0x311c32686d9006d 0x2a5c02586791262 0x1e3c02c82db25ce 0x401080031252))) (q (q (w 0x2d243c992e0806f 0x4b9c495856716f6 0xdc010878f2032 0xde16d85fb0006) (w 0xdc00a8add1039 0xd200ac0030042 0x2b744ea929b07be 0xd63c787bf0c3a)) (q (w 0x1e442ef884b02c5 0x190a01bc6170a9a 0xc3202cc61b1b22 0x17400984012146) (w 0x37747e98f8680bb 0x185c2c4862100ba 0xd402c86410c8a 0x434088813d152e)))) (q (q (q (w 0x24c202cc2db026e 0x1a7c02ec9290096 0xd40cd80590217 0x22fa02cc2db13fa) (w 0x59c067411183a6 0x4447c3806f05e2 0x185c2c485830272 0x208c44a406f88ea)) (q (w 0x2df46798525006e 0x19ac310806f0c7e 0xb6c0308a97006a 0xdc6c786b4806f) (w 0xd40cd805d0c9a 0x18402c81a313fa 0xd40cd810b05b6 0x401082db13fa))) (q (q (w 0x24ba001c003002a 0xd60018015a196 0xc01a8add0681 0x22449c40038042) (w 0x845b990ca806b 0x8a411583f2806f 0x18484e91ef1492 0x213436e8d0a80b3)) (q (w 0x29c3d2901710d6 0x11ec3c78931039a 0xf14498405d85b6 0x2b74025892f00ba) (w 0x17402591fa80bb 0x31b45408c4a80bb 0x167443590190c1e 0x73405383c5202e))))) (q (q (q (q (w 0x18419e406f8f1e 0x24bc56e806f1256 0x84000800300ba 0x840018059006e) (w 0x128202cc0011252 0x184377405d8766 0xb6c02c85fa814f 0xecc0a089b0819f)) (q (w 0xc01088b90096 0x1f844938037019e 0x4b52001c0591272 0x24a2010c2db0112) (w 0x33c01080010006 0x202a000c8e900b2 0x185c31f400393fa 0x48c46284908043))) (q (q (w 0x142c497847d154a 0x1dfc2208a390a6a 0x14e43e340378002 0x6c483486f709a2) (w 0x42448e86932492 0x2c648a48e3f03e6 0x18ac4b883ef05da 0x114c3f987e91306)) (q (w 0x16d43be82db0ca2 0x178c00740598002 0x275c090812514c6 0x1afc0478738819f) (w 0x2afc61889368217 0x42da8555256a 0x404e91128223 0x6c456c8e58813b)))) (q (q (q (w 0x26fc4d0891d16a2 0x123c8b187e91326 0x45241ca810908ce 0x16d456e8111013a) (w 0xb6c000810b0d7e 0x24cc49690cb0bb6 0x4462dc82a2813b 0x4be82c84f51ee1)) (q (w 0x33a04ec09d125d 0x447402c40cf948a 0x24b404e86b9006e 0x24b400289331272) (w 0x33c000403785b6 0xde01b892e80b3 0xb6c01b811706b1 0x33e08c8aca813b))) (q (q (w 0x24ac497809d2195 0x249a01bc03713fa 0x24e204ec00101ce 0x414209ac00113de) (w 0x64201bc92f006e 0x27ec0004141999a 0x3cc722890c829b 0x27cc0ad41638002)) (q (w 0x24940b3c361024e 0x155495a81a1957e 0x74e000892d0b5e 0x16bc5848abf02cd) (w 0x4d609a892482cf 0x187422a8add00ad 0xdc2c08001026a 0x4d616d81d30cf2)))))) (q (q (q (q (q (w 0xb6c08b8afd126d 0x74e16d85fb026a 0x7a62d7855524ed 0xa843e386151eca) (w 0x2b4418583a30612 0x42bf81090356 0x1ee41768679006e 0x4d60e9813507de)) (q (w 0x249a0e9c6bf2359 0x8a62ee81f1826a 0x19040d48523200d 0x213441780010266) (w 0x18745c0908f0f7e 0x28743f389748457 0x28d475981090456 0x1efc847890d2062))) (q (q (w 0x1e0c4c181631c8a 0xcb408b85630002 0x18745c082ed23aa 0xd0a0b1c2db006e) (w 0x278451983e70742 0x291430e8e4513aa 0x58c49b822b8002 0x19e401b8229026a)) (q (w 0x258a0b1c2db022e 0xdc114861d101e 0x4d40b18a210cf2 0x2492118c0010266) (w 0x47c511425982c6 0x28841ea825908fa 0x4099813502c6 0x1b0449641638462)))) (q (q (q (w 0x29140b180831542 0x85c13142318002 0x1afc0008a450462 0x28cc48281f107aa) (w 0x16210bc00103e2 0x2aac10b4231835e 0x7c210bc2290f1e 0x7c610b89370fd6)) (q (w 0x59e4bc816712c5 0x68210bc1631259 0x59c10b85af10ce 0x409a816303e2) (w 0x58e4fe8976826b 0x22496a81679c72 0x19e401b892d05b6 0x16644d341a1826a))) (q (q (w 0x70c184914509c2 0x46b42ea8a49127a 0x440496b83ef0356 0x1afc0d08937023a) (w 0x19e401b863b0112 0x265a0d0c2db026a 0x4b5c1f791ad0566 0x4cc0d086c52202)) (q (w 0x22433c80370002 0x2f40d0c2db026a 0xe5449341ab85b6 0x68418186c50906) (w 0xb6c33c8037026a 0x4d496941a18356 0x35a4016894a8357 0x23c36284830dae))))) (q (q (q (q (w 0x6ac18185b90cb6 0xdc00081a1148a 0x68616d81350cf2 0x6ac181839f1249) (w 0x19e401b81350342 0x249a01bc00105b6 0x47c0a6413595fa 0x24ca08fc00112c2)) (q (w 0x2dcc49341a1806e 0x177416d8117126e 0x7c64af81ab925a 0x7c4885822b1249) (w 0xb6c08b89370356 0x85e6e6892883e3 0x8a6000836105b6 0x8a44978add0139))) (q (q (w 0x2760f881ab0342 0xd842e28323023d 0x172c067411f8002 0x6ac04e811f125e) (w 0x68204ec00103e2 0xb6c0008361042e 0x33c2e282d8819f 0xdc04e80e7125e)) (q (w 0x40f883610356 0x24b416d8117126e 0x33e75a8936813b 0x3f8a073cadd12fd) (w 0x274969411f927e 0x47218904813b 0x2744939163126e 0x24aa0d0c92503f6)))) (q (q (q (w 0x160400081330566 0x24940d0809d07de 0xb6c04e85810bf6 0x399c00041a1924e) (w 0x3c720d5c2db0f06 0x24120f8c55501e6 0x42dc8a3300b2 0x345c0d04059813a)) (q (w 0x274118800083f7 0xc0c2d78217920a 0x27416d8ed300b2 0x2f40d081fb0002) (w 0x24ba02cc2db013a 0x391410b41fb8b6a 0x274000906503f6 0x16649281a100b2))) (q (q (w 0x19040248e8119fd 0x141c381bf0bd2 0x1e04093836105b6 0x16e404782c30326) (w 0x18ec04e80590002 0xf9c3ac834a8093 0x29f450b83b1084a 0xb0c0c987e30092)) (q (w 0x1e041b085b9011e 0x2740008059024e 0xb3c3348a6c8093 0x3cc2098463037e) (w 0x1d0417f8e9b0aea 0x2f147be81790d5e 0x248470f81510426 0x36f41ce8af31bae))))))) (q (q (q (q (q (q (w 0xc0c2d78555029a 0xb6c00280370c76 0x164093878106c2 0x104a0a6c09d0002) (w 0x383c070834b041a 0x5463c083010aba 0x1e0401b8c9f14c5 0x2740008059024e)) (q (w 0xb0c0c98aea82f3 0x164093878106c2 0x24ba0d0c09d0002 0x68210bc049029a) (w 0xb0c50b8a7d0762 0x49c1b0821702f2 0x53404e800100b2 0x1240a681fb0092))) (q (q (w 0xd2a024c09d0002 0x5dc2fe876f0856 0x56c161878107aa 0x5360938361011e) (w 0x5320d0c8671b79 0x10ac161414d8896 0xdc1b0814d10ca 0x12402c809d0002)) (q (w 0x298c4da825483f7 0xdc0a681fb1d32 0x274000805906c2 0x23c0bc41fb8092) (w 0x27400081b90586 0x26c20bcc04900b2 0x96c35b81c31436 0x4ac56c82130d5e)))) (q (q (q (w 0x49c3c08361035e 0x1fac024412b87aa 0x194c3b687568373 0x3a9c0ee87c9042f) (w 0x53c12683010aba 0xab40958b5314c6 0x26dc33590c3122a 0x1e041b087830372)) (q (w 0x262c0248059024e 0x16d42dc85d50606 0x7ec2c080010b5e 0xb6c01b809d000a) (w 0x1642dc814c8257 0x536024809d0002 0x17c20a7c5af0341 0x5340a785cf0606))) (q (q (w 0x160401b800105b6 0x4ac0248059013a 0xdc2da8178806f 0x246201bc001013a) (w 0xdc485890d1f9a 0x481479286e08093 0x16601b80010762 0x278418781cd06d1)) (q (w 0x158c079804900b2 0x16624b80370002 0x2764b3845d12ed 0x3a6c32185171f3d) (w 0x3bc27f859f0c2a 0x64c0ad800501c6 0x1e0c113800102ba 0x25da095c03705b6))))) (q (q (q (q (w 0x2c020a6c96707fa 0x15ac30f89631452 0x19048278c9b0c8a 0x4ac024814d0a86) (w 0x5740c9849700b2 0xb6c3c1822702b6 0x16042fd8001006e 0x354c095405985b6)) (q (w 0x3a5c78a84b88257 0x64c0ad812b020e 0xb6c3c1822702ba 0x120c7328d53006e) (w 0x1640008d670c2a 0x41e8a4892480b3 0x3ecc25c85051ef9 0x4ae2418c7908ae))) (q (q (w 0x4242fd8107124d 0x16616d858100b2 0x24dc073829b124d 0x473280372386) (w 0xec45c488d081cf 0x124493803707fa 0x39e0008e6501ce 0xdc4929281119d)) (q (w 0x48407181ab146a 0x362c1dd414d8002 0x25fc4b187350e62 0x12482785670a86) (w 0x1604073809d029a 0x22c24b82db006e 0x21403c800f1cca 0x2392024c00100b2)))) (q (q (q (w 0x271c3058209149e 0x1e40078e650092 0x16402a808b010a 0xdc00285810002) (w 0x45d2024c92f05b6 0x16601b921b0762 0x744b38fcd12ed 0x7616d80370c5e)) (q (w 0x2bf48b18f771389 0x249401b80011f9a 0x43c200ec927003a 0xdc000928122c6) (w 0x27400f8964813b 0x2afc0ac81931c26 0xdc0008555256a 0x7c0848106803f))) (q (q (w 0xdc3c18227124e 0xf4024801d05b6 0x16042fd804905b6 0x45ec01d401d85b6) (w 0x411404a8999213a 0x25ac2a4897b07de 0xb6c01b85810002 0x16bc2dc803c803f)) (q (w 0x400f801d0077 0x437427f401d85b6 0x18dc7be85ed1f66 0x144368abf15e6) (w 0x155470f8dd705b6 0x7e3c08001024e 0x12607989491b51 0x1247c580591209)))))) (q (q (q (q (q (w 0x474d86371efa 0xc400482db000a 0x49c2aa8e1f1276 0x7c0008af30f02) (w 0x1665c488ce8093 0x410e818f0742 0x9c3b18257006e 0x17b493685770af2)) (q (w 0x2afc74d86371efa 0x1400f80491612 0x155470f8af305b6 0x743c08001024e) (w 0x1414336401f924e 0x121474d85e90093 0x1400480791aee 0x4093878105b6))) (q (q (w 0x2761d7837c812b 0x2d4495904f21e1 0x214724815681cf 0x18dc2f690dd001e) (w 0x146da8e1f0c2a 0xb6c00081270f02 0x53600e801f012a 0x172404e84451261)) (q (w 0x326c7128b8907d6 0xdc90d892b119e 0x3c0ab819301ce 0x15142ad855d13ba) (w 0x40938095029a 0x12204ac01f003a 0x167c2f480791d36 0x38c07784ff001e)))) (q (q (q (w 0x12616d80050002 0x25402481bd1255 0x7400081270f02 0x7c01e8927003e) (w 0xec2ed892f05b6 0x7649782db0002 0x56408481070bf5 0x160401b8783044e)) (q (w 0x740d885b505b6 0xfc049401f8002 0x387c1039035239e 0x180c8e08e1d0aae) (w 0xdc2aa802303e2 0x40d885b502ae 0x40e443184d08077 0xfe00081b10b6a))) (q (q (w 0x9c4275873f1d9d 0x468c26885a304de 0x341c68f99008a 0x6440c6803f0126) (w 0x85a006c6070036 0x1e0c00087a703da 0x3843f4803705b6 0x3c73283010aba)) (q (w 0x141a3807923fa 0x6c42da81572492 0x4093803b05b6 0x6e00e801f0f02) (w 0xe8400683b3126d 0x55c3c09249006e 0x40d885b5024e 0x7400f801b01b2))))) (q (q (q (q (w 0x362ed801d0fd2 0x3c018805d20b5 0x38c0778037211a 0x17ec00e800d0002) (w 0x362006c2db0b02 0x743f4800d1156 0x249c16d85810bf6 0x1e40218252801b)) (q (w 0xdc00082db008a 0x259424783948037 0x42dc8bf30102 0xdc358869d0b02) (w 0x1df4499401d85b6 0x167c25f85050bd2 0x1a9c34e8005090a 0x4092803705b6))) (q (q (w 0x114c2f4401f8036 0x2fcc456877d091e 0xb6c0028037003e 0x2fca00fc001024a) (w 0x4cc2aa828f036a 0xdc16d86a70d5a 0x7a018c001024a 0x56c0188d590362)) (q (w 0x49400d801d02ba 0x1164498401d8002 0x24cc2418031897a 0xb6c35386ad0d3a) (w 0x1ac4494800d006e 0xee16d8037001a 0x1a9c0008085056d 0x24a401fc03705b6)))) (q (q (q (w 0x12601b82db0d62 0x24a202ec085082d 0x124499803b082e 0x89c00e86a70d62) (w 0x3401b82db0f06 0x386420b401d8002 0xdc84282da8077 0x29241168b188093)) (q (w 0x742dc808112ca 0x3435885810002 0x17a200ec2db006e 0x120c6b384bf0a0a) (w 0x400f803f0092 0x7e34e82db000a 0x6e34e801b14d5 0x6c01d81ed1d45))) (q (q (w 0xb6c34e8005068e 0x40938781006e 0x40938781003e 0x3401b82db0afa) (w 0x16e4494401b803a 0x3435880010036 0x3649382db006e 0x24ac84e8a470acd)) (q (w 0xdc000813303fa 0x16040008307124a 0x768fd80368037 0x6e499801b124a) (w 0x143c1328d2f08c9 0x25346bc85e91d36 0x1df42dc8009024a 0x734064401f8906))))))))) (q (q (q (q (q (q (q (q (w 0x2eb40f989310d2e 0x17a421b84590212 0xdc35e83d7097a 0x3c09584830efa) (w 0x16e400f805d1cca 0x249400082db000a 0x6e00687f30036 0x16e442887eb04ad)) (q (w 0xee00d8001001a 0x33433587eb0c55 0x214416d85810076 0x6c000800d0b72) (w 0xb6c01b90850037 0x3c02e80308077 0xec7328483003e 0x1a7400085b9000a))) (q (q (w 0xb6c01b801b0d5a 0x3200dc00d0fe6 0xf416d40318fd6 0xc449b403b8036) (w 0x10dc8b58a368063 0x55c1f28b3300aa 0x3c9400e81090ece 0x24cc0798a971e56)) (q (w 0x3b4c51989051252 0x8cc00d800d0002 0x34885803723de 0xec885401d8062) (w 0x16bc00e4031801a 0x16042fd80010062 0x55a00ec92505b6 0x1df470f81e9128e)))) (q (q (q (w 0x16bc2aa92b5157e 0x3c07b91fa8063 0x42d780370242 0x15e43b18936807f) (w 0x1470f81e91efa 0x4ad455f877d05b6 0x42d7801d0aaa 0x742aa92b5007e)) (q (w 0xfe31d80010b5e 0x2a7407b80391261 0x3b4c4948a330062 0xb6c00280370266) (w 0x19e400d800d0832 0x17ec31d80010b5e 0xfc119801d0b02 0x3200ec2db006e))) (q (q (w 0xec00e8031a216 0x56a00ec9250062 0x3df455f926d206a 0x2bcc0db8e1f1d36) (w 0x1e041ae85af0aaa 0x431d803d024e 0x6c00682db000a 0x343f9892f003a)) (q (w 0x1ac400d8928801b 0x3616d8037001a 0xb6c00dd2ab1259 0x38e4493401d801a) (w 0xe609a801c8063 0x249201dcaaf006d 0x3449640398072 0x18747ed84fa807b))))) (q (q (q (q (w 0x24a201fc03723de 0x1760008049860e 0x1ddc37e40859262 0x24e49c89291266) (w 0x21601b8f250109 0xbb45bf811509f5 0xfc4f080370466 0x348c3ce9040807f)) (q (w 0x20a411d80690352 0x72c40487f70532 0x7d432b8f53161e 0x32e40008133007e) (w 0x214722803705da 0x24c201fc419007a 0x442a042c929060e 0xe600e8039007e))) (q (q (w 0xfe4ca83071381 0x4cc05f8ed50549 0x2563c780370002 0xaea01cc0391249) (w 0xa8454b8735214a 0x34969409d88a2 0x228201cc039017f 0x55c55284570a56)) (q (w 0x36a48ed408b8116 0x14bc05940c98ece 0xecc02c40b38c06 0x16601b892f003a) (w 0x11b40e281d1014d 0x29e01b803d0766 0x14242868b0b0b1d 0x3ef475e85310432)))) (q (q (q (w 0x24cc066c70324ca 0xc1c0d6800d1272 0x195402e80a70002 0xe4497801d15ba) (w 0xec498405980b2 0x241400e83b300b2 0x75461a88de80b3 0x108c16382bf11aa)) (q (w 0x10c13a835107ce 0x1d5453f89df008a 0x2a9400780b30e8e 0x36a422f91db0af2) (w 0x6c48e0860306ea 0xdc20c803901e6 0xecc16d803d022e 0xc1c02c85c1003a))) (q (q (w 0x24c448287670002 0x11600e80371172 0x1d1c3aa84af14fd 0xdd42bc8aa5001e) (w 0x3cc2e0876708be 0x16630180012382 0x433a04ac0950079 0x10dc2538a2f08da)) (q (w 0xdc605852300d2 0x1f8446940a7807a 0x17404a8939014e 0x24bc00e8767008a) (w 0x2ce04a8938814f 0x4cc4e7809d2009 0x27601e80370002 0x3405980cd219d)))))) (q (q (q (q (q (w 0x27400081ad0072 0x1874869409d8caa 0x74053805d013a 0xc1c4978045007a) (w 0x31487f405d8002 0xd740d785c5212e 0x3cc19689831326 0x37145eb800e813b)) (q (w 0xd7407985c5018a 0x1bc4ca40a7835e 0x249c05387e1131a 0xe41968001013a) (w 0xdc16d803d022e 0x3e0c80387d880df 0x426a059c497007a 0x3efc59582030582))) (q (q (w 0x148c034843b0042 0xcb4469897d1816 0x177401b803d0072 0x45c03780b3012a) (w 0x8616d803d008a 0x3cc4ba8a1d0115 0x31f48934069835a 0x1f844c689952442)) (q (w 0x1a41ae82e9014e 0x27f401c8037013a 0x6b416d803d022e 0x141c53440698002) (w 0x1be04f82e10322 0x2d4a045c045124d 0x1c4c21a805500de 0x73401d90170742)))) (q (q (q (w 0x11417487e11382 0x6b405a803701e6 0x25401c800106ba 0x84034808b003a) (w 0x8602e892f008a 0x3144b08e8913b5 0x243c51985c506ba 0x8448680010072)) (q (w 0x254314405d808a 0xb6c02e8501121a 0x114010800d125e 0x1f7c2f686388043) (w 0x192c052877f1c12 0x183c33188b512fe 0x1b844ba81cd2442 0x18ec01b89fd001a))) (q (q (w 0x10dc30180f321f6 0x432389832382 0x45c02280210072 0x1922006c2db007a) (w 0x1f7c29689851ab6 0x170402c80c907ce 0x180c8e080f321f6 0xe400086471306)) (q (w 0xf408b80450042 0xe840a0405985b6 0x16424b897d0076 0x47043018647001a) (w 0x8487d803901e6 0x3648280450002 0xec40a58aaf0315 0x45c01b80010266))))) (q (q (q (q (w 0x8616d803d001a 0x488401f87e10dc1 0x400e83bf1da6 0xf4006803713fa) (w 0x1f2a010c92f0042 0xec40cf8d230f3a 0xf4497800d046e 0x7e434340398042)) (q (w 0x25fc01dc46d0576 0x1840108133252e 0x1cac1c486db152e 0x25f491d81c31556) (w 0x464000892f2442 0x260c01b800d02ea 0xe416d803d022e 0x4099803a807f))) (q (q (w 0x271a01dc037007a 0xfc3f089c1252e 0x70c1c486db1da6 0x2aac395803b2476) (w 0xefc9108061152e 0xe400e8037001a 0x24e2010c92f0042 0x1f7c006801d1da6)) (q (w 0xf44fe892b0042 0x763588084801b 0xdc16d80010d5a 0x43c48214001801a) (w 0x600080be801b 0x1adc1b68b3d1719 0x300a010c0010732 0x7f44ae40378c2a)))) (q (q (q (w 0x242c48c803987de 0x2bc4498e768077 0x191428e921b1936 0xec0cf8085007b) (w 0x18242778e430b5e 0x24e4000893714b6 0x9f40108927000a 0x17e400380f90caa)) (q (w 0x86000893714b6 0xdb44fb820507f5 0x16bc18380f90732 0xee00089570aaa) (w 0x25ac4dc80391365 0x16bc13e802112f6 0xec00285f918c6 0x1c49b8a5b0c12))) (q (q (w 0x12240ed40218002 0x27d201fc77d256a 0x843c08045824e 0x461c00080f9000a) (w 0x2a0c3fd4021926e 0x46c40d8819058a 0xcec23882f30196 0x7f47f986fb15a2)) (q (w 0xfbc3588d2d0df2 0x86010801a80b3 0x17600083db1c35 0x461a030c0010d41) (w 0x29ea010c9370042 0x476c13980698002 0x3c2c2298a4d0e1a 0x43b4877d0ca2))))))) (q (q (q (q (q (q (w 0x78c5da829280df 0x483f87770ed2 0xfbc0cb824e810b 0x295c219800e8117) (w 0x9742fe8043012b 0x1da435b83d5192a 0x31445d8409d8732 0x109a052c29105c6)) (q (w 0x19d4057917d0736 0x174473884107de 0x23e434c88fd0e96 0x1b9435b806f171a) (w 0x1448183990fd2 0x45c47b804b11e6 0x29e01089370002 0xd545388a57143d))) (q (q (w 0x8447b80a711de 0x29e0008937022e 0x43db85730eb5 0xfbc33a84248167) (w 0xe8402e87e9124e 0x1d2c3a980b322ee 0x1b9452e86b7171a 0x17ec00087690732)) (q (w 0x2d649b8021022e 0x41aa8bb11565 0x83c039825e817f 0x1842062c00105a2) (w 0x209c28981690022 0x348c64d84c91116 0x258c33a91df07d6 0x451c062800f018e)))) (q (q (q (w 0x25ac77f806711a2 0x25944b7860b1216 0xe848bb83d9017e 0x10dc22f805d0166) (w 0x1d143a587530c96 0x1adc0378b8d14ba 0x45c3b487e90dca 0x402585550732)) (q (w 0x29c49b8021016a 0x4649b8117125a 0x243202ec02111d1 0x1e0c1c08a250f2e) (w 0x2c5c3f58001065a 0x4014805c814f 0x224c81991de8167 0x69490d80af0cbe))) (q (q (w 0xe04512890a816b 0x106405a80290002 0x2a402e80a70f06 0x401089370022) (w 0x2d649b87eb124e 0x2d44b980b30411 0x45c01080a70fd6 0x2a402e8005126e)) (q (w 0x1e0414840a78022 0xe0451289148167 0xcb43c184190116 0xa1a045d0630002) (w 0x25ac83180b58002 0x843f489b90116 0x44054805d014e 0x4600d8937000a))))) (q (q (q (q (w 0x1dcc000836f062d 0x40403f401b8b5a 0x1f9400889348043 0x84c52b4011926e) (w 0xbe42b88a1f1486 0x1761b783990eea 0x134400785e11cc1 0x296c4ab820508c2)) (q (w 0x3e41b6803b0b5e 0x1da435b845b11d2 0xee49680010732 0x1adc14b833f07c5) (w 0xc8419382fb0002 0x1da407c836d167a 0x1fe1cc80110f52 0xec0088c0d0002))) (q (q (w 0x96c026815a8117 0x117c142800f00ee 0x118450882fb07c6 0xc84760832706e6) (w 0x1da407c836d0b82 0x41cc80110f52 0x3fc7b08272814f 0xee44f688e7052a)) (q (w 0x283436d824920da 0x10f431188fd025a 0x137461c827b13aa 0xe643c787690caa) (w 0x23c400083ef0022 0x22c49780a711fe 0x2c6c337403b8076 0x892045c3a10db6)))) (q (q (q (w 0xee01d80a78002 0x1ea43dc863b0fe9 0x350461e40bf8022 0x2b2c30a8c031366) (w 0x41f787a913aa 0x36c01f91da818b 0x16bc2aa92b5001e 0x31e0008957151a)) (q (w 0x16bc06380c51269 0x2fc01d892d0022 0x38e400840bf924e 0x449c1fa9294818b) (w 0x400880c50122 0xbac0e1875a818b 0x27b40fa8ad1046a 0x9ec1d083a70172))) (q (q (w 0x1e3c61c8fe91596 0x7405cc00107de 0x381426884ef0caa 0x442e080f91c52) (w 0x24d4062892f0002 0x23a401d80bf124e 0x2443df9294803b 0x7201dc001224e)) (q (w 0x404e401d814e 0x4003807e813b 0x217463381d080ff 0xfb438088bb1186) (w 0x303c30d861719fa 0x1ac40fe860508da 0x42ec59a8728817f 0x1c0c2818b670f1a)))))) (q (q (q (q (q (w 0x3af483f82af0eee 0x3163598f0b24ca 0x2fc49989390002 0x17ec2c08307065a) (w 0x3ec460d40c78022 0x22ec42e81d10f5a 0x32a4344872b0e02 0x303c30d861719fa)) (q (w 0x1ac40fe860508da 0x3144bf40c98002 0xcb406389850192 0x17ec2c08307000e) (w 0x1fc02480010022 0x1f7c4c24049803a 0x74024834080ff 0x40f58bb6803b))) (q (q (w 0x23a400e89348093 0x34487a871a803b 0xfbc7f881a504f6 0x7400889270f1e) (w 0xbf40768326818b 0x10241078094818f 0x1b3c1ea8c9504ba 0xcb43b486b7018a)) (q (w 0x406404ac0010732 0x24bc33c80110f1e 0x30636780c0818b 0x210c69e897f2432) (w 0xe64099806f012a 0x314008878f003a 0x1bc4d940958002 0x4b204ac0c5012a)))) (q (q (q (w 0x2544d480c9a39a 0x40088399018a 0x34641238ff0812b 0x1e3c1f781a504f6) (w 0x25604a85fa818b 0x34a060c0010181 0x44497811300ea 0x3360898dfe8197)) (q (w 0x27ac44686890a29 0x25fc2368f370966 0x29644c280850656 0x32c06684970226) (w 0x17f402a8f4481a7 0x1b3c1cc86b707aa 0x2a406980d98002 0x26ca069c01d012a))) (q (q (w 0x262c04286610c4e 0x32c06989b90096 0x392a042c095003a 0xfbc4878095987e) (w 0x12c4c480811a82 0x448c00080110f52 0x350449640cb8096 0x358447640d38002)) (q (w 0x119c33785850db6 0x16a45f7859f0e8a 0x11c08480d31226 0xfbc66b827b0c2a) (w 0x18ec1cc87690f1e 0x435b80110196 0x1d6c07f890481a7 0x27b4150833505d6))))) (q (q (q (q (w 0x34c56583a1074e 0x13f41f7827b0732 0x17ec66b878f20de 0x27b2069c0010022) (w 0x1b6c139906d052a 0x3d844d4812d141a 0x443b48d4101fe 0x43f206dc0010732)) (q (w 0x1a9406d891300de 0x41bc13d84fd01a6 0x17ec3c783ef19ae 0x1be00880cb092e) (w 0xee472583ef0bf5 0x214493801100de 0x4010406f803a 0x2143f9806e8043))) (q (q (w 0xbcc237895a80df 0x397c18a827b0676 0x1e3c46e83ef20de 0x4405490510226) (w 0x2374064897e8197 0x1fc00083990022 0x1bc05480d90196 0x1be49a8085003a)) (q (w 0x324203fc001018d 0x3fcc90d879920b2 0x2dd45f98081131e 0x335a042cd3f1f76) (w 0x1e3c90d87990a36 0x31c5ba8080818f 0x12c04286791f76 0x200419a40858022)))) (q (q (q (w 0x7f47e7841f0842 0x350448c40c780d6 0x31c4d489b30193 0x40cb81a51252) (w 0x27b40fa8b5e818f 0x3c3c13d83a70842 0x1e3c1f78acb20de 0x24a4358806b0bf6)) (q (w 0x4402580c70cf2 0x35044c44085810a 0x31e000890f1316 0x21600e808500dd) (w 0x26e43bb87030805 0x22a482880010d66 0x9440d281c70d66 0x1bc00e80850152))) (q (q (w 0xfdc13b8cd4810b 0x1ac40fe8efd1f9e 0x68c49980cb80d6 0x1132069c0a916ea) (w 0x5c3c28f57216e 0x3f3c06580b7204a 0x1ac35881fd1dfa 0x26a200bc0010f1e)) (q (w 0x34c49780170192 0x158c00880a916ea 0x5e2fd80010caa 0x2de4bf87f31365) (w 0x32c10487f30a91 0x5c0cc8195016e 0x2a200bc0a916ea 0x5b410d40b796ea)))))))) (q (q (q (q (q (w 0x29a40c2818d00d2 0x3c2c3b480ff07a6 0x114c32886b30092 0x249c48280010efa) (w 0x52024c92d0326 0x5c05b80490332 0x2fbc92482ca802f 0x5c00e40498b52)) (q (w 0x409200bc08500de 0x9fc05584d70f0a 0x1a6358878f1666 0x5c0378f310151) (w 0x2b2a00bc935003a 0x3e4022401d9876 0x23a4022c0010f02 0x5e00b892480df))) (q (q (w 0x21600088170e15 0x1dec6228a6518a9 0xd5c0f380851272 0x1da40038ef51b5a) (w 0x23a400082f90022 0x1a205bc017010b 0x1ac7878e2f0c32 0x4b6a034c0010d62)) (q (w 0xd5412e82612396 0x32635b80010426 0x31443b4807f001e 0xe642b882f906aa) (w 0x2d449340cb8002 0x405480cb1786 0x3312069c0b7002e 0xc4401781c118a2)))) (q (q (q (w 0xbe4489890d05c6 0x2cc496402f8002 0x2ab403481090412 0x1a600086550332) (w 0x16a402480211761 0x2944bd40218f02 0x417c87810042 0xbc0088069125a)) (q (w 0x32c06980a9016a 0x243a010c0b7002e 0x48542bd402f8296 0x82c69d84370c7a) (w 0x3fc4bf8b7508da 0x406b87691786 0x1243cb89048093 0x1604099863b0ba6))) (q (q (w 0x8405480b5092e 0x5405b80170196 0x5c06580a9016a 0x23a200ac935016e) (w 0x5436380011782 0x2c5c4974017925a 0x5400d804b1252 0x5200dc0150fde)) (q (w 0x6c49640219a3a 0x2dac00a4017802e 0xb4442f4017802e 0x5471c91688037) (w 0x249401080170022 0x10947e590328093 0x1bec44384c918ce 0x3c0c80c8ded1a46))))) (q (q (q (w 0x23c2034c78f034a 0x54030836f013a 0x187430240618002 0x12c0be80610042) (w 0x5402487af002e 0x1f6c24a897e8043 0x12400c836f013a 0x5400b80210226)) (q (w 0x71c0be40618002 0x5400c804b00c2 0x5e00b80210092 0x5c010d1690029) (w 0x1260428017924a 0x12e000805d0029 0x24b405480691271 0x1b1c4a9804b0092))) (q (w 0x5400b8b4f0fb6 0x6449980010022 0x543f88927002a 0x1b9446540118042) (w 0x5e4f48b32802b 0x2244818015126e 0x441b688ff11ea 0x8600086b70732))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,53),(1,684615321202122776),(2,17114521721),(3,12953264180),(6,65288783350141212229337104),(8,1876181),(10,1139538264442830933),(11,8560320664684377120853),(12,2040039),(13,574460400068218567038735908904),(14,76169041953195837530578998),(15,76775312950215533927800967),(16,1117018614084730904),(17,123709488275657),(20,824226905892225049),(23,7379400259751677329473),(24,7084121750183130882103),(26,14228111481),(27,4381532826993512873844119693615145),(28,534855081420106551980911419433),(29,572025878663061568),(30,314466089307633118590231904285),(31,69823436044574059863941252),(34,1144032517147779225),(35,21104030033898617981571921893212233750),(40,574473698805677192465142054952),(41,9002857885865545457716),(43,963870384137904182),(44,2576165632286282229723716410220568),(45,118209782145048),(50,8707908152267560583343),(51,609131486839312320218980884497),(54,2109625640724954896890133483814928),(55,1144032517147779096),(57,79723788034088),(58,38387195238940656766492694),(59,84121834545192),(61,110510113611816),(63,1098995419416133779),(64,900789202827526216),(65,84121834528808),(67,557138307089100190409538191400),(68,17114497145),(69,604184865318240760900585234484),(70,100609676443681),(71,110511187370024),(72,38388006895679900590964765),(73,1017904783707390024),(74,623982231846520835916733587481),(75,563003285440143392),(76,468430992672219143),(80,7969952819276588195880),(81,123709488177236),(83,1581080),(85,4021840617514677665836),(87,14942434710188626288669),(88,932347388990988431),(92,35393697498869278310950777543725604905),(94,14429438073),(95,20937876534425504383015261436434112553),(96,959372834509135912),(98,38388006895667805358981145),(99,7859213748108073173020),(100,8449460066704868565032),(102,436896996973273113),(103,8322490455),(104,4686035998007196393489),(106,436900845800923153),(107,127008962437172),(110,4706083593995028985776418560475268),(111,2535541388028047405901083754987552),(114,84122639949876),(116,86321663205428),(117,1148536116775297181),(118,117107988783156),(120,869295341517209652),(122,84122639835188),(124,117108257234996),(125,86321663090740),(126,64382863906313925882445969),(127,117108525670452),(128,117107988668468),(129,1121523865061089332),(130,8560320664684242575420),(133,8523409190180961329192),(136,64987179224154252283945000),(139,139102516093015),(142,117661972889672),(143,38387195238944507204976695),(151,38388007003773989236056132),(159,8560118008750942519336),(161,7859002109165579575348),(163,8117540287063797243956),(165,68725986828317),(168,42207350059660456499340799918726078504),(176,37782621648667801081487401),(177,116561118158912),(178,1270064574820999191),(179,64080152561325529390309431),(181,69521425955105633276846121),(183,309516445471715248288376889361),(184,121508518396059),(187,15638011944),(189,70126220951342271513641092),(190,136902620020800),(191,4021840617514879008812),(192,959370085729984564),(205,116556689252436),(206,53331481567249),(217,105563586043937),(221,9076766458802043297844),(227,8485894127209840713753),(233,69820151992636553837338664),(236,95118829191208),(239,90718635196456),(240,76473634857100590621859892),(242,534838459797035636284502196369),(243,125905692565556),(244,8523395679382884524182),(245,125905155432500),(247,1026915284114505769),(251,38387859348754407243718697),(255,3837386678228132069383),(256,1298227737636726419469286296985607),(260,864760405808562240),(262,100617059360808),(263,96218475716648),(264,127005338427432),(265,100616522227752),(266,127005875298344),(271,819750800901324841),(272,1035927981531652137),(273,4665503919507254170815735641989161),(286,64987179102553213584441489),(287,968391031631585332),(288,572010484828708889),(289,91820295004200),(290,833265998501306502),(293,76473339781261803480842292),(302,8560118009300832780328),(304,8560118003803140194344),(305,8560118009300832550952),(307,1035927981732978729),(317,563017027993190445),(319,8389607469),(321,1071984268623061157),(328,9076829514694921470004),(331,1031410636598706216),(334,67706597951743497194602537),(339,37783433318917844056481836),(358,106114751782952),(360,11879702568),(361,9371972926721148035132),(362,16712015912),(363,4612235524109293625421),(366,15301517385),(367,8560329699926144655505),(371,11879456808),(379,311992023466418580665611681865),(380,12282388532),(381,12550823988),(382,12013690932),(393,101716839407668),(396,103916265316404),(397,101715899752500),(398,572025879065534511),(399,1121514518138265747),(400,846777896022474804),(402,9002857885867223187508),(403,9002839868169239298100),(404,9002857882567748780084),(407,117659958190103),(416,1032288),(418,472950223541218124266982146088),(423,2089056),(426,101717106917416),(427,101717107744820),(431,1148544910853832744),(433,69823436044574059461533828),(434,616559429417592362816523763764),(435,1035945570361876582),(438,101715093651496),(439,136901613223976),(440,136901614051380),(441,9003024534996757225625),(444,382850503782170649),(445,9187586561773334364313),(448,9150449853405433364521),(450,14905752932454842638377),(451,968387732828266536),(455,571990141984759834),(456,609140250887782074881311670324),(460,125905154768936),(466,222852783929048801468572074013),(474,4685909879623900176409),(481,5111771402567281864138860839272596),(483,12483698833),(484,7416460413525533196328),(485,103916399468596),(486,139100906020916),(488,9076667382909312073768),(489,106115556941876),(490,12953460776),(492,139100905914420),(493,139100905775156),(514,1148545463831027751),(515,77077581330136376671658009),(522,7951016556957226502676187510800430),(534,77077544414117043620905126),(548,11953868503918762827785),(551,64382716314346937696592008),(553,127008962699471),(560,9002839860471919697972),(569,572025879065714767),(581,41875225656878787500975886538978148485),(585,9408884439712907468966),(589,8486529200182671515712),(597,589330793846625478553500041268),(598,66498779337646440899985460),(603,13422600277),(612,224306412503116),(615,2089080),(617,604183655912936424537983074436),(620,311992023466450110261653766217),(621,4095636603756207259692),(623,8117540287062052216884),(625,75263491268572795797569560),(626,463926289976598566),(628,1135037413527888044),(630,4685909884021946687513),(636,38388006918205595376345110),(639,968384434159108228),(643,7637744768020833730696),(656,53331481591825),(671,9335092958719869878472),(675,702645111263764535),(677,334877398289169072139296025474582815776776),(681,3837386693622905561120),(692,74355948497810652570968104),(694,819690320177823768),(696,1031427681042202664),(707,117112150016204),(709,3837377671030823395333),(710,47834259382294),(713,103915527053364),(717,7933005263191407755399),(719,999917878962077846),(729,314474551308673998739841744921),(734,74357940935341591244456059),(735,122407318197095717618630660),(744,314469716380293918000402497560),(755,604170356326697856801511579709),(761,52291945363584463420923956),(762,1824027674583597088),(763,4685941425715099918383),(765,8456708182),(766,8560118009300698333224),(767,123155503390753),(772,139103053717710),(773,819724409534857270),(777,1035897191648772182),(812,22542136057861),(813,8523427204579470811176),(815,292758717542432797),(819,2535603288052326241976796079046700),(831,123154966519841),(838,9187586551327168593960),(839,3837138962656105013255),(845,4464575992126815543303),(859,15638241320),(861,7969952819276588228761),(863,15638257704),(865,9002857885867223064628),(871,106115287646248),(886,16577388670),(890,623993719446414914264226988207),(901,959370087005102132),(910,833201118925619224),(911,1040432680737505320),(914,8596975459853730431112),(941,7859159749997756579892),(942,1121513418693992488),(943,222656808927236),(946,16980549684),(948,16443547700),(949,16443416628),(952,572017630178107414),(972,572025876515348512),(973,77078282130749906077515828),(975,9335151509363249086651),(981,1819489987478298665),(983,16710942784),(998,8560118007649551155240),(1001,12483698728),(1006,9335025395928627650713),(1020,7969930299079226761256),(1026,222652312633348),(1028,224851335888900),(1035,12684615805),(1037,1416262035217067225583749476978046786330763288),(1039,3320765255823988736044),(1040,3350807),(1042,14905261975772418277405),(1043,3350811),(1050,3252517),(1056,139098421985304),(1057,38387158345440414719606809),(1058,216057927548972),(1059,14646976032994075500562),(1060,217707194990636),(1061,51682885181459),(1062,222105241501740),(1063,224854020571180),(1071,574460400068223070638363279400),(1087,1148544912062472232),(1091,222657145061452),(1095,15052948535398095282194),(1103,9076766462650870865972),(1106,4422080338314117699579800034803847),(1108,70126220505415531740192793),(1110,1026930674324283433),(1126,110510717607976),(1131,7637659195779623010437),(1142,38388006891177951707627582),(1169,8560118002702353498152),(1181,609136020532996767301737037958),(1192,76773504597268779843895321),(1193,1121523864994226360),(1257,8117540287063797211188),(1258,69827377741886),(1260,68726255427661),(1265,6936804518167793008680),(1270,4095636594410358423596),(1272,139104865656919),(1278,712789),(1280,84122639843380),(1281,574473698252265853157117050920),(1282,9002857885867558862900),(1284,7969952822025367101492),(1287,977347095474798616),(1290,9408668240540165390376),(1292,64987179143083960426365063),(1294,8006751703236677795904),(1295,8449437548705657290792),(1297,8523224525002375233576),(1301,14905261975772955222054),(1302,468429892288651341),(1304,604181237028121879175312220212),(1307,4021840609816753848364),(1309,689132662241525788),(1310,86321931657268),(1311,1112492474402766900),(1321,9002857885865813893172),(1322,959370087072161844),(1323,117107988676660),(1325,990910129816936500),(1326,1062975419294580776),(1328,68725181521949),(1330,609140250887782074881512988724),(1332,121510330744989),(1336,968374534258720808),(1337,1139511321576022068),(1339,140200551833772),(1340,609136323244053498928696819752),(1344,69825498669118),(1348,9187586568370605596856),(1350,968391031027605556),(1357,16980287575),(1358,118207768879236),(1359,9002839868169843277876),(1360,84122774044758),(1361,7932928714642998607924),(1362,100615582834820),(1366,328785314934104086),(1376,65289410570967669760229521),(1380,139650863194285),(1381,8523849788),(1382,1121498015665127448),(1383,571992890495336480),(1384,571992890495352870),(1385,562985691509088288),(1393,604180027954728311956192665652),(1398,3800421132487614603289),(1399,702640713217089569),(1400,38387195238940657437827113),(1403,436895896790343705),(1405,1613909),(1416,468430992873914404),(1421,1022420481855488052),(1422,16712114228),(1426,38387195238940657974698009),(1430,8412688192242478899252),(1433,8523849836),(1435,73753035317191151377686650),(1438,1022418281489924148),(1439,218254266122244),(1442,6778691657),(1447,136901614297140),(1453,8412616117598292582454),(1457,73751411801016595033145396),(1458,117657945956485),(1460,604184865318429938479321612437),(1461,2039872),(1464,53331213426705),(1466,40134926139417),(1467,468430989786751023),(1468,68727664549933),(1476,436884902009708561),(1477,105565935550637),(1478,1139538264443338916),(1483,2039932),(1487,972895730301067411),(1488,14966071328),(1490,1753173),(1496,118209782145156),(1501,75566940623001156706558099),(1502,69825498636320),(1504,1121523864993734708),(1512,7969822193993922060423),(1515,65289410679057909577621637),(1517,105011884302430),(1522,9334881253798960111668),(1525,896273507364388902),(1529,1035937873579024425),(1533,7859141735599918260276),(1535,65289410679057909309022260),(1544,1144019871287713966),(1545,8117535783463565893684),(1550,117659959222405),(1552,76472417308931985159430196),(1555,73751743860435316169031732),(1556,9335151509363249086587),(1561,1139536614974365860),(1564,69827377872958),(1566,9298194926832661831741),(1567,9298059818841827450941),(1571,126459139006569),(1574,2109620692289712716710386317246500),(1580,968358592548855860),(1582,125357748330601),(1584,7047444454062500708488),(1587,1842040971433844782),(1594,752158315597078564),(1596,1040453574143418569),(1606,7315562573),(1609,10133700633),(1611,34088551653395),(1612,14631444681),(1613,69825498669088),(1614,959351393092788276),(1617,37478951172067865758367772),(1626,69822679752751),(1629,604183655912936430039030988932),(1631,968391031362986036),(1632,106113677893648),(1633,3837386691975785865248),(1635,19345063877848428137775132),(1636,534855084593248318369779728436),(1640,7084252355671836254233),(1643,572025878461554743),(1649,69825296998447),(1652,55531444805705),(1656,9187437916044307701812),(1657,3320778767723590647824),(1661,2361444477154332344336),(1664,69827377504285),(1668,109953914503193),(1670,1783495277937418316),(1674,8389140539),(1675,1581180),(1676,572024229395554366),(1680,9187523500929902125108),(1684,69825297129531),(1686,4685968447310448222249),(1692,103908211408928),(1694,572024229395554336),(1695,247720521641435143),(1696,1013428127953821748),(1700,108312969494662),(1703,3837377657284981891077),(1704,1148555359436914878),(1707,65288783381669163299807284),(1709,122604070346814),(1710,1843320),(1715,8523395679382079217814),(1718,8560262138234951311495),(1722,3837386668332997222436),(1726,1842020079102066713),(1728,4612154448320548937801),(1739,6778691589),(1745,53332622712861),(1748,9002997515050206601364),(1750,1031424930250530868),(1752,9335016377178527531072),(1762,7969822190145161560199),(1769,1099008066954502308),(1770,463922444504834121),(1773,628947897897719350260078379060),(1777,1121522215726686392),(1783,68723839180832),(1785,9076770979995400216723),(1796,1108012517094449353),(1804,70126220946839223790018693),(1807,9076770979996205965462),(1810,436884902143926289),(1814,8191327264457945718919),(1816,611612505554079163135789662260),(1818,8560320698774203703348),(1820,4686035998007800373303),(1822,574473094970082794893888102536),(1833,1139537157682937943),(1839,571992890495352854),(1842,1040449724912705683),(1844,616563056195096252046170423348),(1845,7563957791726800871560),(1850,70126220906302428560302216),(1851,2576106207235092483328596299292701),(1852,990910679572701236),(1854,1121522215726538905),(1859,7933005276386017091719),(1862,7932955736241568268438),(1870,1121523864859762841),(1872,8117526774614708133940),(1882,16979533911),(1884,8523251547150365376678),(1891,70125556787483129102409863),(1896,65289853400911828973822004),(1901,8302034750497363517593),(1914,959367336950964276),(1929,572010484829003801),(1936,544996034964398118),(1940,3837386660635610390535),(1942,3542202751401538994252),(1946,47833453633555),(1949,33539064520742),(1953,9187577554574280941721),(1961,47832447107091),(1962,563017029335531597),(1966,423386197419933721),(1968,9002853371271070253108),(1969,53331213131793),(1974,572017629976780822),(1975,38386900045993434027507756),(2003,1648378493358686257),(2009,990909029500002437),(2013,562985690569449504),(2024,4685972942113311342617),(2032,4685909891719199383577),(2034,391851654649405465),(2036,38387232159450402621153321),(2040,436884902143983641),(2041,38387232159441056772317225),(2042,25993934493259411985842180),(2060,572024229798355023),(2063,4464575992130506661895),(2067,110511187370000),(2075,8523409194030192042134),(2079,240189082819664412155060797484),(2088,1843326),(2091,906210194384828244073138995238),(2092,69827377619015),(2093,1843324),(2095,8389353532),(2096,563017030409134125),(2103,572024230267854903),(2105,55617340012335922936791142),(2107,53331683188761),(2114,126451958226985),(2117,1148544912062988454),(2122,9408695262138332397718),(2124,1139536613296603300),(2140,1099008066954502340),(2142,441397847553171511),(2149,1843264),(2152,2089024),(2168,88520953921552),(2169,117661972742198),(2176,117661972824128),(2201,1139536058171293783),(2210,139103724937380),(2214,74356280539203979342659716),(2224,1099005318041018564),(2231,56825601668094157741260933),(2232,53329065615377),(2236,127007486189734),(2238,4685909879624235933725),(2242,100061396803607),(2250,38386715538020300755558444),(2251,391835709717291015),(2260,67405731997284298554245260),(2262,70126220505421030774784055),(2267,69826370822199),(2276,1736791),(2278,15905841277),(2284,3837251565841264443409),(2308,4989943235330579381096770515427401),(2310,3800484190580187258921),(2311,463922444773285961),(2317,571992889958408224),(2334,121508518387858),(2350,38385719337267581029810204),(2353,9076798001594171441305),(2360,574474001627504458328219648134),(2361,69825498570825),(2368,4685909879623900274705),(2378,38388006747047917942849564),(2388,106115557081140),(2394,8523368657784918974599),(2396,609140252326772244314829594757),(2410,139652204838999),(2421,8412152194057900466201),(2424,6715317457704769298486)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2749861 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3c072856b11e9 0xf3401582d110be 0x2c6c59e843707b2 0x443728b8d14ba) (w 0xae00086b70732 0x280c6b681bf17a1 0x196c047805104c2 0x414b86b70732)) (q (w 0x2e842d340498b72 0xbec1938b690ea2 0x14417387d315de 0x1da403b81250bfa) (w 0x1adc1cc8e3114f2 0x18ec20c82970092 0x280a025c0010022 0x41202ec00f0106))) (q (q (w 0x1864d1891f0772 0x38c453c804b00b9 0x443b484610092 0x18ec20c86b70732) (w 0x22c082404b8002 0x12c47a89031666 0x1adc1cc80110ed2 0x24b4010802b126e)) (q (w 0x2dc4470402b8002 0x17403b85fd05ce 0x1184024899114f2 0xac044877911fe) (w 0x443b486b70042 0x24b41cc84190c76 0xdc4ea402b8002 0x7c007403787de)))) (q (q (q (w 0x1b243288e651c6a 0xdc4ce404b8002 0x17ea034c9a312ce 0x35d2042c6c9002e) (w 0x8f446f408b8d4e 0x22c30989192502 0x70c0f5831b1542 0x5844928001010a)) (q (w 0x4432a814b00d2 0x24d431d804b0b72 0x261c02c899c80d3 0x406440d409d9346) (w 0x1e3c696831d16f2 0x29649b85fb1a2a 0x2ccc93983b70ba1 0x294309898f1596))) (q (q (w 0x2960088937013a 0x41bc37b91cd0955 0x2a600080110f1e 0x134418985bd0f59) (w 0x42e48b086730db6 0x1acc05489a315f6 0x294328877d08a6 0x400889370ed2)) (q (w 0x1e3c1db82a68167 0x182c4b28acb24e6 0x4432a80b312ce 0x24dc0348935126e) (w 0xe449940698056 0x18ec02585fb0b72 0x30a483740b3924a 0x46c4108884816b))))) (q (q (q (q (w 0x19ec17a809908ee 0x3fcc568833b0df2 0xfbc0fe8d2d00b2 0x67c057882480b3) (w 0x2fcc02c89328133 0x1bdc18c80b4815f 0x2bc29f824b228a 0x400886e50ed2)) (q (w 0x2d63cf8272815f 0xf2057c0af0bf5 0x2bc492403d833e 0xac03489350166) (w 0x2be044893480d3 0x24ca034c0690022 0x58404281c30116 0x12c4958655126e))) (q (q (w 0x21600880890c76 0x3c27f81250b45 0x42643a2875108b2 0x16e43b484611866) (w 0x13fc25f40b38002 0x23940ad854101ca 0x8e454e82c700aa 0x1a9c0fe80390116)) (q (w 0x7ac49980010b72 0x1b2404280b30386 0x18ec00880890096 0x17ea042c9250002) (w 0x22449b80a50152 0x17ea052c011010a 0x1da46e98bf300b2 0x2462059c0010dca)))) (q (q (q (w 0x2cc309898f0132 0x1b943b48dd317ca 0x18c3af40998002 0x28ac02c808103fe) (w 0x2740fe808b0472 0x18e4998bf30112 0x92c38383d90169 0x70c0f380630a7e)) (q (w 0x1da405286e50132 0x18e00080850022 0x2492040c1f70079 0xac034893500c6) (w 0x122015c8e9125a 0x18ec4748001000e 0x25da024c0010e3a 0x234a031c011002e))) (q (q (w 0x1747b180771246 0xa5c2308975121a 0x38c453c8769000e 0x400886b70732) (w 0xe840218b6280d3 0xf5456585fd04ba 0x1da449b806911e2 0x438e86b70732)) (q (w 0xf3400d805c8087 0x23c458d846107b2 0x29e402187eb171a 0x443b480491c62) (w 0x435b871d0732 0x82400389028037 0x6c49640438002 0x6e00880890086)))))) (q (q (q (q (q (w 0x331c67d819d146d 0x70c11a8f3b16ee 0x7f459980630502 0x12c4bf87b10d4e) (w 0x22431d8655000e 0x43c780110d92 0x224021893711d2 0x1c49340498022)) (q (w 0x18e420804b8002 0x9fc15340498092 0x25dc4ba8069a4e6 0x4449b878f0caa) (w 0x23d403488f2810b 0x24dc3c78085000e 0x18c00080110caa 0x4404480430092))) (q (q (w 0x6e000856d0036 0x447b800712f1 0x260200dc02b0036 0xac00d88ff000e) (w 0x4fc1ec401b8002 0x2e3402e8b1b00ee 0x1da423086b7228a 0x4bc2015c0010732)) (q (w 0x24dc030861d1c72 0x1adc01082970056 0x6c00880890732 0x46b472940218002) (w 0x10e1f78fe90057 0x1b2402186a70055 0xae71c893707de 0x1ac472986b30085)))) (q (q (q (w 0x24dc015811d15e2 0x43cc2c080111c72 0x8496a85810022 0x8600d80110112) (w 0x23bc4818e390005 0x6c00880890042 0x1c0b14003926a 0x23d2010c0010022)) (q (w 0x6c010801113fa 0x4449540038006 0x18ec00a87f48037 0x1adc1cc84190112) (w 0x5600080110036 0x1904322861f06f1 0x2247f089a28043 0xae044895113fa))) (q (q (w 0x46dc0fe8d3d1f4d 0x10943d58a2b0716 0x23040d283ef159e 0x34fc32c85bf0bf6) (w 0x440158015034a 0x8200ac9250006 0x18640bf4021834a 0xae69e86410c8a)) (q (w 0x2a0468c8c8d0155 0x1ec413f8b3324ba 0x195457b89370f1e 0xe00080030036) (w 0xc3f58015124d 0x5600880348007 0x2cda001c9250006 0xedc2d940439636))))) (q (q (q (q (w 0x10a024c1a51596 0x24d2021c0010ed2 0x1f544e440038006 0x1865cb800280bb) (w 0x24b4031c9fd0035 0xc3638bc100d3 0x3a042c8e90002 0x28f40d68dc51aae)) (q (w 0x12449c408b8002 0x2b2c1d080428093 0xdbc3ed89390f1e 0x10e00086c70732) (w 0x10e02187db0091 0x1840218b6b0005 0xe4928003010a 0xc92021c001064d))) (q (q (w 0x419440498002 0x216000832080c3 0x39204cc00101fd 0x4076409d8002) (w 0x2ae00080f4814b 0xbf2059c0010201 0x458e40b58002 0x32e0008764816f)) (q (w 0x1da2069c0010ed5 0x417c40d98002 0x386000831281b7 0xf2a071c00105f5) (w 0x40eb40e58002 0x3b6000831881cf 0x28ea077c00107b5 0x44e940f38002)))) (q (q (q (w 0x3de0008a0481eb 0x164a07fc0011599 0x495441018002 0x41e0008a8c820b) (w 0xf6208ac001153d 0x457141198002 0x476000879a8237 0x2cb2095c001108d)) (q (w 0x4651412d8002 0x4fe0008a08826b 0x2fea0a0c00125d5 0x45ff414d8002) (w 0x56600086c2829f 0x30820aec0011825 0x461341618002 0x5a60008c5882c7))) (q (q (w 0x32fa0b6c0011939 0x452d41798002 0x6160008cf082ff 0x34820c5c0010959) (w 0x46d6418d8002 0x6560008a72831f 0x28fa0cbc0011bb5 0x4529419d8002)) (q (w 0x6860008d40833f 0x39e20d1c0011cd1 0x492e41a98002 0x6be0008ea08357) (w 0xe420d8c00114a9 0x452b41b58002 0x35e00080d6836f 0x4a520dcc0011545))))))) (q (q (q (q (q (q (w 0x476841bd8002 0x7160008ef48383 0x3322081c0010205 0x450041cb8002) (w 0x3c600080f0839b 0x50a0c0c0010301 0x404841438002 0x51e00081468123)) (q (w 0xd5a074c00101d1 0x45a741d18002 0x75e000837083ab 0x3e20edc0011479) (w 0x426f40f98002 0x78e00083d283bb 0x3d8207dc00101f5 0x410041e78002))) (q (q (w 0x7b6000836e83d7 0x1a0f8c0010731 0x41b640078002 0x7e600086ce83ef) (w 0xa20fdc0010521 0x402940298002 0x7fe00085f280a7 0x2320efc00103bd)) (q (w 0x41aa408d8002 0x76600081d88403 0x6ea101c00106c9 0x423041bb8002) (w 0x81e0008570840b 0x1c2a105c001143d 0x44f142178002 0x8760008a648437)))) (q (q (q (w 0x1d6a112c0010f99 0x453842278002 0x8ae00083d08453 0x28c2116c0010539) (w 0x40f042318002 0x8ce000823e83c3 0x227a11bc00106bd 0xe449a40018002)) (q (w 0x1f542fd89ca8073 0xe001892e847b 0x199a0f2c1db03c9 0x416413d873505e6) (w 0x3fcc1f78ad1063a 0x8fe353878f03fa 0x30e41d383b709b5 0xa123cacb13aa))) (q (q (w 0x5c4954249a0b6 0x7c435b82490022 0x5c05e8934802f 0x3a00bc0030fde) (w 0x1744e540fb81f6 0x2a411f893280bb 0x416c00886551256 0xc6ae8003002e)) (q (w 0xc3f78935017a 0x1cd47aa8f2c802f 0x5c03440a995a2 0xe49280032196) (w 0xe3c41381651cbd 0x207c26482f3074e 0x1a60718272802f 0x267a05ac0b5001d))))) (q (q (q (q (w 0x2244d740bd8336 0x8244c041659356 0x23d406481cc8337 0x82c10381f10022) (w 0x3a064c0030402 0x7c406c818f040a 0x8a447480030402 0x3260648ba50006)) (q (w 0x4f402a86b70bf9 0xe840f88429057a 0xc0468201040e 0x83412e40c98192) (w 0x249a082c3d5020a 0xc10387810456 0x80408242058192 0x7c400886b72202))) (q (q (w 0x8140648003040e 0x3a1c6b681be8023 0x8742dc800f229a 0x3640c781d1032a) (w 0x1b24001878101b6 0x32649b841911d2 0x24bc49480811209 0x23a40088003032a)) (q (w 0x35c49989370192 0x24d400180290006 0x272a064c0150103 0x32402e41058faa) (w 0x2cca02ed05b0102 0x6d2015c78f0056 0x23e448a81d103b6 0x1ec41dc805b0056)))) (q (q (q (w 0x1e0420c80d90caa 0xc0468fbb0f1e 0x3ca43af402b8022 0xc06b89b3045a) (w 0x25c2fa40818022 0xac32c80e70102 0x486c424884d106a 0x23432a8fbb0f32)) (q (w 0xae00880030036 0x63c0e8914d1db5 0x356c001878101b6 0x744000821d07ce) (w 0x23a4001878101b2 0x91a015c02b0832 0x1d7c794868f0836 0x212441a80e7109a))) (q (q (w 0x1e3c32a87b10cb2 0xac90d87991f76 0x44001808d0036 0xc00880d7210a) (w 0x5649a805d002a 0xc00a8e7d11d1 0x7546f1808d1a12 0x560088003002a)) (q (w 0x24b200dc9fd0179 0x12c00ac063002a 0x54493402b91d2 0x1ac084813880bb) (w 0x4400180f103f6 0x544968781124e 0x18c01589350006 0xc3f8805c8007)))))) (q (q (q (q (q (w 0x99c13688a48007 0x1e450c81bf0442 0x7bc0c040118b36 0x5a40b8826f0726) (w 0x4200ac00302fe 0x3c0928e2d0a22 0x3e40bc8529002a 0x1ed403040118466)) (q (w 0xb4004893b0e92 0x18240088cbb020e 0x3e42aa817f0bf2 0x2492004c00301a6) (w 0x86a008c1f70072 0x34c1c38cbb0f6a 0x5fc30480f90aaa 0x1ed40e540158006))) (q (q (w 0x5fc00a8009024a 0xdc49a400981f2 0x564998927124a 0x79c0b988170311) (w 0x37cc6a48027028a 0x4ad401f84891c3e 0x29a449b80150efa 0x1554069860d1b52)) (q (w 0x7dc2d7810701f2 0x44493402b82fe 0x2e8493140118b5e 0x6cc499877d0912) (w 0x46008817f0c12 0xc49884f91249 0x19e40f48109124e 0x24dc1e180150bc2)))) (q (q (q (w 0x16bc0fb802b0022 0x155406980f902fe 0x61c0af401191d2 0x32ec0e0821b0057) (w 0x3e42aa80d3070e 0xc0bf8a690b5e 0x17668089048073 0xfc0e581c10055)) (q (w 0x29a401c8015256a 0x5fc2d780f90aaa 0x5402e8926802b 0x1df40f04015926e) (w 0x16bc00a87dd0012 0x24b400888e90aaa 0x1af416f4009925e 0x26004892a8023))) (q (q (w 0x202200ac0c51249 0x223c34089290b16 0x3cec85e91b702ba 0xed448281350c1a) (w 0x325c4998c470c9a 0x109413c8a81196a 0xfbc09b810f1fe2 0xae00181a51262)) (q (w 0x249401586791085 0x50400a8937126a 0x249c496892b0006 0x1ba004c92f0012) (w 0x56400740158f72 0xa2015c0d30362 0x8a401583a11596 0x36c00a81410402))))) (q (q (q (q (w 0x10a00ac92b0006 0xe606980b303be 0x2ec400780a50369 0xfe10082290072) (w 0x5649680150011 0x1e0406980db007d 0x5600a892e807f 0x11401f814111e1)) (q (w 0x544bb897b12f2 0x2600187b90012 0x7dc10d805301b9 0x56001808f0b72) (w 0xe84077917d1209 0x12dc0bb8014808b 0x24c42b180cb008a 0x43c408840158006))) (q (q (w 0x3464482892901a2 0x24dc3c7814b168a 0x24c447481f7002a 0xb7200ac00307de) (w 0x4449480458006 0x389402c88cf1266 0x23a449283ef002a 0x28b41d28e76802b)) (q (w 0x5600a800880a7 0x38f433f8d390109 0x120c00881f724e2 0x1ab42dc808f003e) (w 0x23a44988c5d188e 0x1ee41f780030d3a 0x249400a80090ac6 0x2ac27f8e3c8023)))) (q (q (q (w 0x5dc047815b013a 0x23b200ac0030b72 0x24ba00fcce913b2 0x8449740118022) (w 0x4d2008c0090022 0x4449a402184f2 0x7ac59f4011924e 0x276413f81ab1a1a)) (q (w 0x365c57b878f1596 0x1640d58c9680b3 0x2bdc3c78acb04fe 0x2754671802080b3) (w 0x109c2128d291b46 0x36c02d834b07ce 0x56a010c08d0f02 0x49c2dc808f039a))) (q (q (w 0x9ca031c2290402 0x5a4042839703b2 0x1be10d800f013a 0xe8408c82d3126d) (w 0x40dd806300de 0x1ee4100822911d2 0x1e600187810ac6 0x4d474681c918e9)) (q (w 0xb1c7128b8907ce 0x744474408181b6 0x202052c021013b 0x23490d8e2507d6) (w 0x24dc0ca88e88103 0x31600189308167 0x3263c78c670f61 0x1324064808119e5)))))))) (q (q (q (q (q (q (q (w 0x191406286ad145a 0x16c0ba80a50c3e 0x125c0468c9b2436 0x368c0e888e68103) (w 0x88c0dc40218042 0x7440dd85b91ace 0x14c32240a58f02 0x23ec47386ad0cbe)) (q (w 0x8430a861f014a 0x326c90d805b0102 0x1902029c003011a 0xe9c06f4081811a) (w 0xc2b18fbb05a6 0x20430f80b3014b 0x23464d921b0f72 0x2b240f740b380a6))) (q (q (w 0x6d408c80ab01ee 0x1e040e880010376 0x23ca055c0030196 0x24dc05588e7007a) (w 0x2cc010861f014a 0x16c90d8c9b00a6 0x8604687b900f2 0x25c0688b4519e5)) (q (w 0x187c014893120ee 0xc0468c9b0102 0x24bc00880090042 0x30440374009924e) (w 0x24b400489348023 0x860fc83c88013 0x6dc00781df0109 0x83c010403d8362)))) (q (q (q (w 0x8ac015402180f6 0x7e406d87810452 0x241427689288057 0x1be68b800880a7) (w 0x38c0ec802104e5 0x77c00780990092 0x7e40f1819f0182 0x1c94131402181a6)) (q (w 0x233c6608073015a 0x844948c5d00ce 0x9cc00782cd041e 0x6740ec81df01c6) (w 0x3040f1819f0092 0x34c0fc89050132 0x17da010c0030aaa 0x221c4268933188e))) (q (q (w 0xf041d686dd18f2 0x24c430a86190c3e 0x14c3208acb1666 0x2494001819902ea) (w 0x3a010c02b0042 0x84495402b83be 0x24bc00480a700de 0x240a080a68043)) (q (w 0x14e0a088e88093 0x24bc00180490041 0x12605380088043 0x16413f81ab13a9) (w 0x5d468b878f0f62 0x1c20c85471262 0x8402480090006 0x16607889248093))))) (q (q (q (q (w 0x162033c0e901f5 0x240108049008a 0x2649a892d125e 0x8606284b71255) (w 0x1dcc4a9878b0b6e 0x2416a81ed016e 0x1260298045925a 0x14e00481d70006)) (q (w 0x16dc3b980b71512 0x49c0cb40598012 0x69c567896500df 0x76c04588d5058e) (w 0x30fc3d840738f72 0xc7c4c9878f00e6 0x23cc2dd81d70fca 0x2dc02c89750282))) (q (q (w 0xc0048773008a 0x22c71288ce80b3 0xfbc24b85bb063e 0x1dcc0ed806f124a) (w 0x11449387b9016e 0x16402980490012 0x17449b40498006 0x12449387e500a7)) (q (w 0x1140a080a70012 0x26496892f0006 0x25f48998e39126d 0x3a022c003137a) (w 0x3d40d485870902 0x17140508fb30ff2 0x1664f880088093 0x160488083ef023d)))) (q (q (q (w 0x24dc02c80090c3a 0x17671c800880b3 0x275404885f70379 0x2430e89810936) (w 0x16402e80030cf2 0x22022c009008a 0xfbc0e940599536 0x242c09101133a)) (q (w 0x27f449b804500b2 0x1a40a640458012 0x16635f871f044a 0xc602280310011) (w 0x15c022c08d1779 0x27f42c08db10b02 0xc40048935126e 0x11602289248063))) (q (q (w 0xc4034c7a90fe9 0x1be5cb80318f72 0x29a4274852900c9 0x51c08a8cbb05a2) (w 0xc01c8099029a 0x1940d98bbc80cb 0x171c1bd87470e92 0x2416a805d11e2)) (q (w 0xc43d481ed016e 0x1d24032407380de 0x2dc2e1868d0e8e 0x25d2032c2d503da) (w 0x25fc6688065164a 0x6400480731c72 0x1ce03787a90062 0x1bc03981670011)))))) (q (q (q (q (q (w 0x1d7403292f080e7 0x77c0d140658f52 0x7b41bd818d0e8e 0x2f6c90440798006) (w 0x24606d877500f7 0x23ec47e88ef09c6 0xc0f680190c3a 0x1e40328962812f)) (q (w 0xb5430e80971d3a 0x1ec4ba40659e26 0x25fc06d87750eba 0x1874032897d12c6) (w 0xc0f680190012 0x196039806f0062 0x3d0c6ea85cd02f9 0x11447887af12c6))) (q (q (w 0x3c4c05b861d1256 0x194493800905aa 0x24da018c03100e6 0x24ac022c00913e2) (w 0x772032c00913fa 0x192037cbd7030e 0x7ba032c7b900d2 0x2e5c0324069822a)) (q (w 0x4545b281ee80e7 0x6741bd4079832e 0x4fc0f7407b83ae 0x63403d87470512) (w 0x3e40eb85c306f6 0x25e369807b8006 0x170c081807b11dd 0x2430e8cd70da6)))) (q (q (q (w 0x1ee03980650062 0x259404580d511a1 0x171c096808125e2 0x24447940818006) (w 0x20447d88fd11de 0x187403d805d01fe 0x1cc03280190012 0x3c4c004405d8006)) (q (w 0x26403c818480e7 0x176039805c80f3 0x80c32081930235 0x25d4906896301b6) (w 0x18740eb85c7012e 0x25f400c897f016e 0x44c03a40738006 0x170c369810312c6))) (q (q (w 0x1cc478801912fe 0x1dd40ea807880eb 0x9044b1890d01b6 0x23c403a897515da) (w 0x1ee402e897f00e6 0x6401880090b02 0x47240018065016e 0x106401d40318012)) (q (w 0xc402280090077 0x27f4067899e808b 0x2401d80450012 0x2601887f10062) (w 0x24ba018d16f03dd 0x153462640098012 0x4ac0e78d4f0e6e 0x1ac23c403b900a))))) (q (q (q (q (w 0x153c79a813b0b1a 0x22022d197021a 0x484015405d8fd2 0x23c00a848500a2) (w 0x8c29e87f902ee 0x2a200ac1f70b6a 0x13f4004863b0542 0xae3c7906f19ae)) (q (w 0x340449681a11209 0xdca032c00900a3 0x19449b406b83ee 0x24da032c0090fd2) (w 0x42c00a405d80ba 0x56004832d0042 0xd2c49483e7003d 0x24ac06d80630f02))) (q (q (w 0x7dc31d892500b6 0x19406280150012 0x3fd200ac92d00ba 0x8d456880130066) (w 0x13e415f81f50476 0x1741f78037048e 0x5aa009c0c50d5a 0x275412386150cf2)) (q (w 0x40dd834d07ce 0x1e0409381d12436 0x242da80db011a 0x242da8013124a) (w 0x23a4496801500ba 0x4c6ae80088027 0x3cb2009c8e90096 0x13f4004863b13b2)))) (q (q (q (w 0xfbc0628c3913aa 0x167c1988bea802b 0x11c2ec81090e6e 0xc7416b80c7002e) (w 0x185431d864d1a02 0x9ec61c89d509fa 0x16a406283ef0f1e 0x4c00a892b0046)) (q (w 0x42481b40178012 0x5c56584f9187a 0x185400a892b0342 0xfbc062800913aa) (w 0xe9c4f640158f52 0x9ec47684c720be 0x18ec61c89d90056 0x1e3c1f780c50012))) (q (q (w 0x68404a80c6802f 0x1aac00b892b0046 0x1743d480150d3e 0x314004863b07de) (w 0xa449240158026 0x2200bc013002a 0x39404240218146 0x21c00787d303be)) (q (w 0x4a40a8402380ce 0x1ee448280670046 0x8a410080090b62 0x10640108a61124a) (w 0x259c0d0801c8047 0x24aa00ec7a90012 0x7620c801d007e 0x7c674812f2329))))))) (q (q (q (q (q (q (w 0x2431d896516b6 0xc4ec878f20c2 0xfc4097881e8057 0x24a400f843f19d2) (w 0x1e3c83080090c76 0xac046879913b2 0x314011801d003f 0x1d7a00ec015002e)) (q (w 0x1d440bd40238d36 0x38642418363173e 0x24ca015c5b10d7a 0x1964426802b0046) (w 0x249404687992436 0x1e3c83080090042 0x24028892a8043 0x4c00e8021003e))) (q (q (w 0x4e00b8015018a 0x5649387f30011 0x288a009c92d0026 0x4ec2138055057a) (w 0xf9c1a68109011a 0x8043bf82150692 0x4c49a401781b6 0x22009c0090fde)) (q (w 0x6ec008401d8fde 0x1c11487810002 0x460fb88e88003 0x24ac00fc0d306e5) (w 0x4c00489fd0022 0x4c75a80528043 0x8647480210047 0x24d4010804b11d1)))) (q (q (q (w 0x13e43408fe48043 0xae3b883ef1fa2 0x4c8c280c5124a 0xce0098927019e) (w 0x1a041b386bf1151 0xfbc7b6833b1fca 0xde2c080570226 0x31400981130055)) (q (w 0x4c01480368057 0x212c0958736806f 0x207c7b788490a9a 0x193416b831d08e6) (w 0x23400b87991266 0x418401584190066 0xdc06280130f1e 0x8649a8021002a))) (q (q (w 0x2e201bc0cf0025 0x3143568cd70c46 0xe0407c89250026 0x8401b809d0832) (w 0x23a400f8022808f 0x27f449580470012 0x212c01d40098026 0x193416b84731ede)) (q (w 0x4c3c780c50d5a 0x2cfa00fc84d1092 0x221400f80450cb2 0x4c8cb884f1092) (w 0x4184046921b0f32 0xcc01580c50f1e 0x8401b80090832 0x8e42248b108013))))) (q (q (q (q (w 0x213443d8805039e 0xa2c0f74013909e 0x34c0c88231044e 0x5200fc0030132) (w 0x182004c9350012 0x10a00ac0030062 0x22010c00300d2 0x77c1a24009803a)) (q (w 0x7dc047844e803b 0x23dc00289028047 0x2482b8f208057 0xce00481048063) (w 0x24dc4f880090479 0xae004802a806f 0xcc00480370069 0x242fd4033926e))) (q (q (w 0xee0048414806b 0xea021c0351269 0x2449c403b908a 0x61c2408162808b) (w 0x14a402487f90982 0x8c0478da909a2 0x34c0fb85c50d76 0x40fa011c1770132)) (q (w 0x330c29086411bde 0x1a7c3268ad30aa6 0x2f401188e8808f 0x8e004804313fa) (w 0x24a2023c1a7008d 0x136490740238046 0x11c036851905ee 0x2434f864d1b02)))) (q (q (q (w 0x23a4069806a8093 0xcc0118049125e 0x31402189fd017a 0x11c00640238012) (w 0xbc0fb80f30b8a 0x27f40a5804911ce 0xbe0049050801b 0xcc011800d125e)) (q (w 0x31402189fd017a 0xd02006c9250012 0x344928009019a 0x2852006c9350086) (w 0xe408a89af154a 0x36c069803f01f2 0x592011c0090402 0xac01180890002))) (q (q (w 0x600484190402 0x6dc007811d1775 0x2a9437681b48047 0x34c01c88e901f2) (w 0xce004820101b6 0x3420c80010036 0x10342b440018012 0x6e3bd820101b6)) (q (w 0x8e3bd80d30045 0x8c1098c930699 0x1143bd801b029a 0x19e432984190072) (w 0x34046820101b6 0x17ea000c0030002 0x405e800d93fa 0xd1407b40018012)))))) (q (q (q (q (q (w 0xd240208a7703b2 0x5340118213069a 0x80406d80d30072 0x24d200dc01b0ef6) (w 0x29a40c540018002 0x24ca011d08b22f2 0x90c01140398002 0x21fc466855900fe)) (q (w 0x22401c80d300b2 0xd3a008c9050022 0x24dc00880398296 0x11401a8089022e) (w 0x24a462e854a8023 0x5240b682110306 0xf4269800f0202 0x16402a808300ee))) (q (q (w 0x7dc06986bf0e06 0xc3bb808901f2 0x11400880011266 0x24dc01c88e9120a) (w 0x1140448035022e 0xe6002892c8023 0x18547ae84050b21 0x24cc08986bf080e)) (q (w 0x4401a80450002 0x222008c935124a 0xce00489c70066 0x2a94041801d0435) (w 0x8548398eb911d2 0x2410080db0066 0x271c00d8088803b 0x5c00180090ca6)))) (q (q (q (w 0x4420c8001003a 0x272c11b89c2802f 0x240008011002e 0x43ed80448003) (w 0x602287e1124e 0x2f2008cb97006d 0x264200bc0090fb6 0xea00dc00501d6)) (q (w 0x2b0200ec3ed07d2 0x389408488d9035a 0x7f4272801d0676 0x435689890c9a) (w 0x87c15486f4803b 0x1af48bc847f1d8e 0x14a4384801d0c26 0x36a435d84d109de))) (q (q (w 0x66c4d589890b8a 0x6c04c87a901a6 0x6e00480010006 0x171404c902702ad) (w 0x4a00ec17521e2 0xfb41f4872f05ae 0x74084833b0672 0x3d4c272892702de)) (q (w 0x4351901f03fa 0x31400d89351252 0x5bc0004013802e 0x1af473a401d924e) (w 0x13442948933204e 0x1aec04c80d31b52 0x1ab400e89290b8a 0x91437a401d8002))))) (q (q (q (q (w 0x1d4c7638021043e 0x4ae4704849308fe 0x1c0c35e8c9909a2 0x270c6d486bb0eee) (w 0x4c00e8a0f1322 0x3143d480d30036 0x400180170132 0xac47f401391d2)) (q (w 0x760a589048037 0x44009892f124e 0x29c4978045002e 0x4602287db124a) (w 0x61c0df81610915 0x26242e2814f1f66 0x840168123024e 0x74410b81c5036a))) (q (q (w 0x36c069800701f2 0x4e00d80010ef6 0x2ea00dc5c500dd 0xac400d88d5035a) (w 0x3e40698021029a 0xaf416389050002 0xe8404684290296 0x7440108025042e)) (q (w 0x71406d80f901a6 0x122c0df402b8002 0x25d400dc11b0036 0x45c49b802b143a) (w 0x85c0098581125e 0x6d401081430246 0x45453b8349000e 0x1dec00b80f901a6)))) (q (q (q (w 0x440e880db008a 0x1f5400d402b8002 0x48c0158a0f1322 0x74410b81b50042) (w 0x36c069800701f2 0x4400985810ef6 0x23a40008045002e 0x1143ef80450fb6)) (q (w 0x40668140800f 0x2008d0d10006 0x444924013a2e2 0x464978007008a) (w 0x4f200bc4cf0089 0x42541f38ff1045e 0x4240d280db03e6 0x35f4461401b8002))) (q (q (w 0x6942a9801b0062 0x40a089310d5a 0x121c011401b8006 0x24cc049908b0ea2) (w 0xe1411a40238012 0x17c0e18283100a 0x864080813d00c2 0x1c0c35e802303e6)) (q (w 0x233c2a0801b1266 0x34c49886ad0026 0x2640d2919701b6 0x1c0a0810d008a) (w 0x69409b80030002 0xa40034013800e 0x4c48240078022 0x249c00880070296))))))))) (q (q (q (q (w 0x5c497801101e2 0x1e495802f1252 0x13c0f387510859 0x7fc0f78cbb009a) (w 0x4b40f28c1d0262 0x400180f901a6 0x9c8d48d508023 0x161c0d787a108c6)) (q (w 0xc07c8a6909a2 0x30c04f80b08027 0x39ac00985310a0e 0x1fc0074017878e) (w 0x34c0a9807d00e2 0x29a42c381ae801f 0x26c06184630a62 0x5c2078c61056a))) (q (q (w 0x79c1e3800f1cd6 0x3e00180f901a6 0x3544009851111ad 0x9bc3d180fd03de) (w 0x3e40aa801701da 0x82009c0030002 0x54c03e8071016a 0x2c91e40178002)) (q (w 0x5400f81ef072e 0x4c07080ed1716 0x407c80d302aa 0x7fc0f7400b8006) (w 0x3c00b800b183a 0x5bc87888cf0022 0x23a4482893301f2 0x1420c80d3017e)))) (q (q (q (w 0x24dc0a58497115a 0x44978039022e 0x1c49280090006 0x2e02284cf008a) (w 0xac446790f10175 0x942148349057a 0x179c8ec8a770286 0xa240da8021029a)) (q (w 0x7140e882170386 0x1dec06d841901a6 0x5d424b88ad011a 0x23a400180010132) (w 0x24da007c7d5126e 0x24bc00787d5003a 0x114003800b099e 0xcbc2ff8aac8017))) (q (q (w 0x1600280010266 0xc00081c70281 0x1c49a8019124a 0x1c0228005125e) (w 0x2dd400340038016 0x2c0018001011a 0x486880448003 0x158c000c02f1256)) (q (w 0x4004800c8007 0xc05780091396 0x450fb6 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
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
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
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
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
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
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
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
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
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
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h10 h15 h28 h44 h46 h58 h59 h64 h79 h120 h128 h188
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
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
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u53 := (R (R Z3975 u15 15) u79 79)
  have u117 := (R (R Z3976 u15 15) u79 79)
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
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2749861 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3322,(R u1 Z3 1),(R u1 Z3 1)⟩,Z953,Z1580,Z2367⟩,⟨⟨Z180,Z3645,Z180,Z180⟩,(R u21 Z1085 21),Z1798,Z2613⟩,⟨⟨Z505,Z3938,Z505,Z505⟩,(R u121 Z1277 121),(R Z1983 u167 167),(R (R Z2830 u53 53) u56 56)⟩,⟨⟨Z698,Z4076,Z698,Z698⟩,Z1445,Z2170,(R u121 Z3041 121)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3430,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z984 u81 81),Z1620,Z2394⟩,⟨⟨Z288,Z3701,Z288,Z288⟩,(R u21 Z1142 21),Z1831,Z2650⟩,⟨⟨Z542,(R (R Z3963 u15 15) u79 79),Z542,Z542⟩,Z1335,Z2026,(R u128 (R u120 Z2900 120) 128)⟩,⟨⟨Z794,Z4122,Z794,Z794⟩,Z1500,Z2219,(R u121 Z3143 121)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3505,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1017,Z1727,(R (R (R (R Z2458 u44 44) u46 46) u64 64) u176 176)⟩,⟨⟨Z403,Z3824,Z403,Z403⟩,Z1188,Z1870,Z2681⟩,⟨⟨Z595,Z4022,Z595,Z595⟩,Z1375,(R u120 Z2056 120),(R u121 Z2934 121)⟩,⟨⟨(R Z828 u79 79),Z4147,(R Z828 u79 79),(R Z828 u79 79)⟩,Z1520,Z2262,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩⟩,⟨⟨⟨Z156,Z3598,Z156,Z156⟩,Z1039,(R Z1760 u97 97),(R (R Z2563 u58 58) u178 178)⟩,⟨⟨Z455,Z3915,Z455,Z455⟩,(R u120 Z1224 120),(R u101 Z1934 101),(R (R Z2776 u53 53) u56 56)⟩,⟨⟨Z618,Z4049,Z618,Z618⟩,Z1428,(R Z2112 u97 97),(R u121 Z2977 121)⟩,⟨Z924,Z1549,(R u101 Z2304 101),(R u128 (R u120 Z3299 120) 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3327,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z959 u17 17),Z1588,Z2372⟩,⟨⟨Z184,Z3663,Z184,Z184⟩,(R u85 Z1107 85),Z1808,(R (R Z2619 u59 59) u179 179)⟩,⟨⟨Z512,Z3944,Z512,Z512⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u101 Z1995 101),(R u120 Z2840 120)⟩,⟨⟨Z718,Z4104,Z718,Z718⟩,(R u21 Z1452 21),Z2188,(R u128 Z3097 128)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3469,(R u65 Z69 65),(R u65 Z69 65)⟩,Z990,(R (R (R Z1632 u28 28) u64 64) u160 160),(R Z2408 u15 15)⟩,⟨⟨(R Z298 u69 69),Z3752,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1156 85),(R (R Z1844 u44 44) u164 164),Z2657⟩,⟨⟨Z554,(R (R Z3969 u15 15) u79 79),Z554,Z554⟩,Z1339,(R u120 Z2043 120),(R u120 Z2908 120)⟩,⟨⟨(R Z798 u15 15),Z4126,(R Z798 u15 15),(R Z798 u15 15)⟩,Z1506,Z2250,Z3158⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3521,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1022,(R Z1734 u33 33),Z2483⟩,⟨⟨(R u1 Z417 1),Z3868,(R u1 Z417 1),(R u1 Z417 1)⟩,(R Z1205 u56 56),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u120 Z2685 120)⟩,⟨⟨Z600,Z4026,Z600,Z600⟩,Z1389,(R u57 Z2070 57),(R u121 Z2938 121)⟩,⟨⟨Z896,Z4165,Z896,Z896⟩,Z1527,Z2266,(R u128 Z3241 128)⟩⟩,⟨⟨⟨Z160,Z3606,Z160,Z160⟩,(R u21 Z1050 21),Z1770,Z2583⟩,⟨⟨Z491,(R (R Z3919 u15 15) u79 79),Z491,Z491⟩,(R u120 Z1228 120),(R u101 Z1939 101),(R u120 Z2792 120)⟩,⟨⟨(R (R Z644 u5 5) u15 15),Z4055,(R (R Z644 u5 5) u15 15),(R (R Z644 u5 5) u15 15)⟩,Z1432,(R (R (R (R Z2141 u10 10) u44 44) u58 58) u170 170),(R u121 Z2981 121)⟩,⟨Z928,Z1554,(R u101 Z2313 101),(R u128 (R u120 Z3304 120) 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3357,(R u1 Z36 1),(R u1 Z36 1)⟩,Z969,(R Z1602 u79 79),Z2376⟩,⟨⟨Z188,Z3670,Z188,Z188⟩,(R u85 Z1111 85),(R Z1813 u97 97),Z2641⟩,⟨⟨Z521,Z3950,Z521,Z521⟩,Z1315,(R u101 Z1999 101),Z2850⟩,⟨⟨Z723,Z4111,Z723,Z723⟩,(R u85 Z1475 85),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u57 Z3111 57)⟩⟩,⟨⟨⟨Z88,Z3475,Z88,Z88⟩,Z1001,(R u128 Z1650 128),Z2420⟩,⟨⟨Z336,Z3774,Z336,Z336⟩,(R u85 Z1167 85),Z1853,Z2667⟩,⟨⟨(R Z564 u79 79),(R (R Z3973 u15 15) u79 79),(R Z564 u79 79),(R Z564 u79 79)⟩,Z1355,(R u120 Z2047 120),(R u57 Z2926 57)⟩,⟨⟨Z816,Z4133,Z816,Z816⟩,Z1512,Z2254,(R (R (R (R Z3181 u46 46) u58 58) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3545,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1027,Z1750,(R u121 Z2516 121)⟩,⟨⟨(R u65 Z434 65),Z3902,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u120 Z1215 120),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2689⟩,⟨⟨Z609,Z4034,Z609,Z609⟩,Z1393,(R u57 Z2083 57),(R u121 Z2942 121)⟩,⟨Z901,Z1537,Z2271,Z3252⟩⟩,⟨⟨⟨Z172,Z3613,Z172,Z172⟩,(R u85 Z1066 85),Z1775,Z2590⟩,⟨⟨Z497,Z3925,Z497,Z497⟩,(R u57 Z1245 57),(R u37 Z1959 37),Z2797⟩,⟨⟨(R (R Z668 u69 69) u79 79),Z4063,(R (R Z668 u69 69) u79 79),(R (R Z668 u69 69) u79 79)⟩,Z1436,Z2156,(R u121 Z3027 121)⟩,⟨(R Z934 u81 81),Z1562,(R u101 Z2322 101),(R u128 (R u120 Z3308 120) 128)⟩⟩⟩,⟨⟨⟨⟨(R (R Z61 u10 10) u130 130),Z3424,(R (R Z61 u10 10) u130 130),(R (R Z61 u10 10) u130 130)⟩,Z980,Z1606,Z2385⟩,⟨⟨(R Z271 u5 5),Z3692,(R Z271 u5 5),(R Z271 u5 5)⟩,(R u21 Z1131 21),Z1822,Z2645⟩,⟨⟨(R Z533 u15 15),Z3954,(R Z533 u15 15),(R Z533 u15 15)⟩,Z1325,Z2016,(R u128 (R u120 Z2890 120) 128)⟩,⟨⟨Z790,Z4115,Z790,Z790⟩,(R u85 Z1488 85),Z2214,(R u57 Z3124 57)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3496,(R u1 Z102 1),(R u1 Z102 1)⟩,(R (R Z1013 u28 28) u148 148),Z1723,(R Z2434 u79 79)⟩,⟨⟨(R Z378 u136 136),Z3818,(R Z378 u136 136),(R Z378 u136 136)⟩,(R u85 Z1171 85),Z1866,Z2677⟩,⟨⟨(R (R (R (R Z589 u10 10) u28 28) u44 44) u140 140),(R (R Z3980 u15 15) u79 79),(R (R (R (R Z589 u10 10) u28 28) u44 44) u140 140),(R (R (R (R Z589 u10 10) u28 28) u44 44) u140 140)⟩,(R (R (R Z1365 u28 28) u59 59) u155 155),(R u120 Z2051 120),(R u121 Z2930 121)⟩,⟨⟨Z822,Z4140,Z822,Z822⟩,Z1516,Z2258,Z3211⟩⟩,⟨⟨⟨Z150,Z3550,Z150,Z150⟩,Z1032,Z1754,Z2548⟩,⟨⟨(R u65 Z443 65),Z3908,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1219,(R u37 Z1909 37),Z2693⟩,⟨⟨Z614,Z4040,Z614,Z614⟩,Z1424,(R u121 Z2100 121),(R u121 Z2973 121)⟩,⟨Z920,Z1544,(R u37 Z2287 37),(R u128 Z3294 128)⟩⟩,⟨⟨⟨Z176,Z3639,Z176,Z176⟩,(R u21 Z1078 21),(R Z1788 u33 33),Z2594⟩,⟨⟨Z501,Z3931,Z501,Z501⟩,(R u121 Z1265 121),(R u37 Z1970 37),Z2823⟩,⟨⟨(R (R Z692 u10 10) u142 142),Z4069,(R (R Z692 u10 10) u142 142),(R (R Z692 u10 10) u142 142)⟩,Z1440,Z2166,(R u121 Z3037 121)⟩,⟨Z943,(R Z1576 u15 15),Z2361,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3323,(R u1 Z5 1),(R u1 Z5 1)⟩,Z954,Z1583,Z2368⟩,⟨⟨Z181,Z3649,Z181,Z181⟩,(R u85 Z1103 85),Z1799,(R (R Z2615 u59 59) u179 179)⟩,⟨⟨Z506,Z3939,Z506,Z506⟩,(R u121 Z1280 121),(R u101 Z1985 101),(R u120 Z2837 120)⟩,⟨⟨Z707,Z4077,Z707,Z707⟩,Z1446,Z2181,Z3052⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3443,(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z985 u81 81),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2399⟩,⟨⟨Z291,Z3703,Z291,Z291⟩,(R u21 Z1143 21),(R (R Z1839 u44 44) u164 164),Z2651⟩,⟨⟨Z546,(R (R Z3964 u15 15) u79 79),Z546,Z546⟩,Z1336,Z2029,(R u120 Z2901 120)⟩,⟨⟨Z795,Z4123,Z795,Z795⟩,Z1501,Z2220,(R u121 Z3144 121)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3506,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1018,Z1728,(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨Z404,Z3825,Z404,Z404⟩,Z1190,(R u37 Z1873 37),Z2682⟩,⟨⟨Z596,Z4023,Z596,Z596⟩,Z1381,(R u120 Z2057 120),(R u121 Z2935 121)⟩,⟨⟨Z883,Z4151,Z883,Z883⟩,Z1521,Z2263,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩⟩,⟨⟨⟨Z157,Z3599,Z157,Z157⟩,Z1040,(R Z1761 u97 97),(R (R Z2565 u58 58) u178 178)⟩,⟨⟨Z486,Z3916,Z486,Z486⟩,Z1225,(R u101 Z1936 101),(R (R Z2777 u53 53) u56 56)⟩,⟨⟨(R (R Z639 u5 5) u15 15),Z4050,(R (R Z639 u5 5) u15 15),(R (R Z639 u5 5) u15 15)⟩,Z1429,Z2117,(R u121 Z2978 121)⟩,⟨Z925,Z1550,(R u101 Z2307 101),(R u128 Z3300 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3328,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z962 u17 17),Z1592,Z2373⟩,⟨⟨Z185,Z3665,Z185,Z185⟩,(R u85 Z1108 85),Z1809,Z2630⟩,⟨⟨Z515,Z3945,Z515,Z515⟩,(R (R (R (R Z1311 u10 10) u28 28) u58 58) u154 154),(R u101 Z1996 101),(R u120 Z2841 120)⟩,⟨⟨Z719,Z4105,Z719,Z719⟩,(R u21 Z1456 21),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3102⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3470,(R u65 Z70 65),(R u65 Z70 65)⟩,Z992,(R u128 Z1642 128),Z2409⟩,⟨⟨(R (R Z322 u5 5) u15 15),Z3755,(R (R Z322 u5 5) u15 15),(R (R Z322 u5 5) u15 15)⟩,(R u85 Z1157 85),Z1845,Z2661⟩,⟨⟨Z558,(R (R Z3970 u15 15) u79 79),Z558,Z558⟩,Z1340,Z2044,(R u57 Z2923 57)⟩,⟨⟨(R Z801 u15 15),Z4130,(R Z801 u15 15),(R Z801 u15 15)⟩,Z1507,Z2251,Z3167⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3522,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1023,(R Z1735 u33 33),Z2488⟩,⟨⟨(R u1 Z420 1),Z3895,(R u1 Z420 1),(R u1 Z420 1)⟩,(R Z1206 u56 56),(R u101 Z1889 101),(R u120 Z2686 120)⟩,⟨⟨Z602,Z4027,Z602,Z602⟩,Z1390,(R u57 Z2074 57),(R u121 Z2939 121)⟩,⟨⟨Z897,Z4166,Z897,Z897⟩,Z1532,Z2267,(R u128 Z3245 128)⟩⟩,⟨⟨⟨Z161,Z3608,Z161,Z161⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z1771,Z2586⟩,⟨⟨Z492,Z3922,Z492,Z492⟩,Z1235,(R u101 Z1941 101),(R u120 Z2793 120)⟩,⟨⟨Z650,Z4056,Z650,Z650⟩,Z1433,(R (R (R (R (R Z2143 u10 10) u44 44) u46 46) u58 58) u170 170),(R u121 Z2982 121)⟩,⟨Z929,Z1557,(R u101 Z2316 101),(R u128 (R u120 Z3305 120) 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3373,(R u1 Z38 1),(R u1 Z38 1)⟩,Z970,(R Z1603 u79 79),Z2379⟩,⟨⟨Z190,Z3689,Z190,Z190⟩,(R u85 Z1112 85),(R Z1814 u97 97),Z2642⟩,⟨⟨Z522,Z3951,Z522,Z522⟩,Z1316,(R u101 Z2000 101),Z2851⟩,⟨⟨Z777,Z4112,Z777,Z777⟩,(R u85 Z1481 85),Z2198,(R u57 Z3112 57)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3488,(R u1 Z90 1),(R u1 Z90 1)⟩,(R (R Z1010 u28 28) u148 148),(R u128 Z1651 128),Z2425⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z3810,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R u85 Z1168 85),Z1858,(R u120 Z2674 120)⟩,⟨⟨Z565,(R (R Z3974 u15 15) u79 79),Z565,Z565⟩,Z1358,Z2048,(R u57 Z2927 57)⟩,⟨⟨Z817,Z4134,Z817,Z817⟩,Z1513,Z2255,(R (R (R (R Z3184 u46 46) u58 58) u64 64) u190 190)⟩⟩,⟨⟨⟨Z139,Z3546,Z139,Z139⟩,Z1028,Z1751,(R (R (R Z2537 u81 81) u97 97) u117 117)⟩,⟨⟨(R u65 Z437 65),Z3903,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1216,Z1905,(R u120 Z2690 120)⟩,⟨⟨Z611,Z4035,Z611,Z611⟩,Z1421,(R Z2086 u33 33),(R u121 Z2943 121)⟩,⟨Z903,Z1538,Z2274,Z3263⟩⟩,⟨⟨⟨Z173,Z3632,Z173,Z173⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z1782,Z2591⟩,⟨⟨Z498,Z3928,Z498,Z498⟩,(R u57 Z1248 57),(R u37 Z1960 37),Z2798⟩,⟨⟨(R (R Z670 u69 69) u79 79),Z4064,(R (R Z670 u69 69) u79 79),(R (R Z670 u69 69) u79 79)⟩,Z1437,Z2161,(R u121 Z3028 121)⟩,⟨Z936,Z1566,Z2325,(R u128 (R u120 Z3310 120) 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3425,(R u65 Z62 65),(R u65 Z62 65)⟩,Z981,Z1608,Z2387⟩,⟨⟨Z284,Z3694,Z284,Z284⟩,(R u21 Z1133 21),Z1824,Z2646⟩,⟨⟨(R Z534 u15 15),Z3958,(R Z534 u15 15),(R Z534 u15 15)⟩,Z1328,Z2020,(R u128 (R u120 Z2893 120) 128)⟩,⟨⟨Z791,Z4116,Z791,Z791⟩,(R u85 Z1490 85),Z2215,(R u121 Z3132 121)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3498,(R u1 Z103 1),(R u1 Z103 1)⟩,(R (R Z1014 u28 28) u148 148),Z1724,Z2435⟩,⟨⟨Z400,Z3820,Z400,Z400⟩,Z1180,Z1867,(R u120 Z2678 120)⟩,⟨⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z4017,(R (R (R Z590 u28 28) u44 44) u140 140),(R (R (R Z590 u28 28) u44 44) u140 140)⟩,(R (R (R Z1366 u28 28) u59 59) u155 155),(R u120 Z2053 120),(R u121 Z2931 121)⟩,⟨⟨(R Z824 u79 79),Z4141,(R Z824 u79 79),(R Z824 u79 79)⟩,Z1517,Z2259,Z3226⟩⟩,⟨⟨⟨Z151,Z3551,Z151,Z151⟩,Z1036,Z1755,Z2553⟩,⟨⟨(R u65 Z446 65),Z3909,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u120 Z1221 120),(R u37 Z1911 37),Z2753⟩,⟨⟨Z615,Z4042,Z615,Z615⟩,Z1425,(R u121 Z2102 121),(R u121 Z2974 121)⟩,⟨Z921,Z1545,(R u37 Z2290 37),(R u128 (R u120 Z3295 120) 128)⟩⟩,⟨⟨⟨Z177,Z3641,Z177,Z177⟩,(R u21 Z1080 21),(R Z1791 u33 33),Z2606⟩,⟨⟨Z502,Z3932,Z502,Z502⟩,(R u121 Z1268 121),(R u37 Z1971 37),Z2824⟩,⟨⟨(R (R (R Z693 u10 10) u46 46) u142 142),Z4070,(R (R (R Z693 u10 10) u46 46) u142 142),(R (R (R Z693 u10 10) u46 46) u142 142)⟩,Z1441,Z2167,(R u121 Z3038 121)⟩,⟨Z944,(R Z1577 u15 15),Z2362,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3325,(R u1 Z9 1),(R u1 Z9 1)⟩,Z956,Z1584,Z2370⟩,⟨⟨Z182,Z3651,Z182,Z182⟩,(R u85 Z1104 85),Z1800,(R (R Z2616 u59 59) u179 179)⟩,⟨⟨Z507,(R (R Z3940 u15 15) u79 79),Z507,Z507⟩,(R Z1282 u81 81),(R u101 Z1986 101),(R u120 Z2838 120)⟩,⟨⟨Z711,Z4078,Z711,Z711⟩,Z1447,Z2183,(R u128 Z3091 128)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3446,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z988 u81 81),(R (R (R Z1629 u28 28) u64 64) u160 160),(R Z2404 u15 15)⟩,⟨⟨(R Z296 u69 69),Z3706,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u21 Z1144 21),(R (R Z1842 u44 44) u164 164),Z2655⟩,⟨⟨Z547,(R (R Z3965 u15 15) u79 79),Z547,Z547⟩,Z1337,(R Z2034 u56 56),(R u128 (R u120 Z2902 120) 128)⟩,⟨⟨Z796,Z4124,Z796,Z796⟩,Z1503,Z2221,(R u121 Z3150 121)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3517,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1020,Z1729,(R (R (R (R Z2461 u44 44) u46 46) u64 64) u176 176)⟩,⟨⟨Z405,Z3854,Z405,Z405⟩,Z1193,(R u37 Z1875 37),Z2683⟩,⟨⟨Z597,Z4024,Z597,Z597⟩,Z1384,Z2064,(R u121 Z2936 121)⟩,⟨⟨Z894,Z4152,Z894,Z894⟩,Z1524,Z2264,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩⟩,⟨⟨⟨Z158,Z3601,Z158,Z158⟩,Z1041,(R Z1763 u97 97),(R (R Z2567 u58 58) u178 178)⟩,⟨⟨Z488,Z3917,Z488,Z488⟩,(R u120 Z1226 120),(R u101 Z1937 101),(R u120 Z2790 120)⟩,⟨⟨(R (R Z640 u5 5) u15 15),Z4053,(R (R Z640 u5 5) u15 15),(R (R Z640 u5 5) u15 15)⟩,Z1430,(R (R (R (R Z2138 u44 44) u46 46) u58 58) u170 170),(R u121 Z2979 121)⟩,⟨Z926,Z1552,(R u101 Z2310 101),(R u128 (R u120 Z3301 120) 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3351,(R u65 Z25 65),(R u65 Z25 65)⟩,Z967,Z1597,Z2374⟩,⟨⟨Z186,Z3666,Z186,Z186⟩,(R u85 Z1109 85),Z1810,Z2636⟩,⟨⟨Z516,Z3946,Z516,Z516⟩,(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),(R u101 Z1997 101),(R u120 Z2842 120)⟩,⟨⟨Z720,Z4106,Z720,Z720⟩,(R u21 Z1462 21),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3105⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3472,(R u65 Z71 65),(R u65 Z71 65)⟩,Z993,Z1646,Z2413⟩,⟨⟨Z332,Z3756,Z332,Z332⟩,(R u85 Z1158 85),Z1846,Z2662⟩,⟨⟨(R Z559 u79 79),(R (R Z3971 u15 15) u79 79),(R Z559 u79 79),(R Z559 u79 79)⟩,Z1341,(R u120 Z2045 120),(R u57 Z2924 57)⟩,⟨⟨Z814,Z4131,Z814,Z814⟩,Z1510,Z2252,(R (R (R (R Z3179 u46 46) u58 58) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3524,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1025,(R Z1737 u33 33),(R u57 Z2490 57)⟩,⟨⟨(R u1 Z421 1),Z3896,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1213,(R u101 Z1891 101),Z2687⟩,⟨⟨Z603,Z4032,Z603,Z603⟩,Z1391,(R u57 Z2076 57),(R u121 Z2940 121)⟩,⟨⟨Z898,Z4167,Z898,Z898⟩,Z1533,Z2269,(R u128 Z3246 128)⟩⟩,⟨⟨⟨Z162,Z3610,Z162,Z162⟩,(R u85 Z1060 85),Z1773,Z2588⟩,⟨⟨Z495,Z3923,Z495,Z495⟩,(R u57 Z1239 57),Z1957,(R u120 Z2794 120)⟩,⟨⟨Z651,Z4057,Z651,Z651⟩,Z1434,Z2144,Z2998⟩,⟨(R Z930 u81 81),Z1558,(R u101 Z2317 101),(R u128 Z3306 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3380,(R u1 Z39 1),(R u1 Z39 1)⟩,Z971,(R Z1604 u79 79),Z2382⟩,⟨⟨Z191,Z3690,Z191,Z191⟩,Z1129,(R Z1817 u97 97),Z2643⟩,⟨⟨Z528,Z3952,Z528,Z528⟩,Z1319,Z2009,(R Z2858 u117 117)⟩,⟨⟨Z788,Z4113,Z788,Z788⟩,(R u85 Z1482 85),Z2205,(R u57 Z3117 57)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3491,(R u1 Z91 1),(R u1 Z91 1)⟩,(R (R Z1011 u28 28) u148 148),Z1653,(R Z2430 u79 79)⟩,⟨⟨Z353,Z3816,Z353,Z353⟩,(R u85 Z1169 85),Z1859,Z2675⟩,⟨⟨Z570,(R (R Z3978 u15 15) u79 79),Z570,Z570⟩,(R (R (R Z1363 u28 28) u59 59) u155 155),(R u120 Z2049 120),(R u57 Z2928 57)⟩,⟨⟨Z818,Z4138,Z818,Z818⟩,Z1514,Z2256,(R u128 Z3200 128)⟩⟩,⟨⟨⟨Z141,Z3547,Z141,Z141⟩,Z1029,Z1752,Z2541⟩,⟨⟨(R u65 Z440 65),Z3906,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u120 Z1217 120),(R u37 Z1906 37),(R u120 Z2691 120)⟩,⟨⟨Z612,Z4038,Z612,Z612⟩,Z1422,(R u121 Z2093 121),(R u121 Z2944 121)⟩,⟨(R Z906 u17 17),Z1539,Z2275,(R u128 (R u120 Z3292 120) 128)⟩⟩,⟨⟨⟨Z174,Z3633,Z174,Z174⟩,Z1076,Z1785,Z2592⟩,⟨⟨Z499,Z3929,Z499,Z499⟩,(R u57 Z1251 57),(R u37 Z1961 37),(R Z2804 u117 117)⟩,⟨⟨Z671,Z4067,Z671,Z671⟩,Z1438,Z2164,(R u121 Z3029 121)⟩,⟨Z941,Z1571,Z2356,(R u128 Z3313 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3427,(R u65 Z63 65),(R u65 Z63 65)⟩,Z982,Z1609,Z2388⟩,⟨⟨Z286,Z3696,Z286,Z286⟩,(R u21 Z1140 21),Z1825,Z2647⟩,⟨⟨(R Z538 u15 15),Z3959,(R Z538 u15 15),(R Z538 u15 15)⟩,Z1331,Z2022,(R u128 (R u120 Z2894 120) 128)⟩,⟨⟨Z792,Z4117,Z792,Z792⟩,(R u85 Z1493 85),Z2217,(R u121 Z3137 121)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3500,(R u1 Z104 1),(R u1 Z104 1)⟩,(R (R Z1015 u28 28) u148 148),Z1725,Z2444⟩,⟨⟨Z401,Z3821,Z401,Z401⟩,Z1182,Z1868,(R u120 Z2679 120)⟩,⟨⟨(R (R (R (R Z591 u10 10) u28 28) u44 44) u140 140),Z4018,(R (R (R (R Z591 u10 10) u28 28) u44 44) u140 140),(R (R (R (R Z591 u10 10) u28 28) u44 44) u140 140)⟩,Z1369,(R u120 Z2054 120),(R u121 Z2932 121)⟩,⟨⟨(R Z825 u79 79),Z4145,(R Z825 u79 79),(R Z825 u79 79)⟩,Z1518,Z2260,Z3227⟩⟩,⟨⟨⟨Z152,Z3557,Z152,Z152⟩,Z1037,Z1757,Z2560⟩,⟨⟨(R u65 Z447 65),Z3910,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1222,(R u101 Z1932 101),Z2770⟩,⟨⟨Z616,Z4043,Z616,Z616⟩,Z1426,(R u121 Z2106 121),(R u121 Z2975 121)⟩,⟨Z922,Z1546,(R u37 Z2291 37),(R u128 Z3297 128)⟩⟩,⟨⟨⟨Z178,Z3642,Z178,Z178⟩,(R u21 Z1081 21),Z1796,Z2607⟩,⟨⟨Z503,Z3933,Z503,Z503⟩,(R u121 Z1271 121),(R u37 Z1972 37),(R (R Z2827 u53 53) u56 56)⟩,⟨⟨(R (R (R Z694 u10 10) u46 46) u142 142),Z4071,(R (R (R Z694 u10 10) u46 46) u142 142),(R (R (R Z694 u10 10) u46 46) u142 142)⟩,Z1442,Z2168,(R u121 Z3039 121)⟩,⟨Z945,(R Z1578 u15 15),Z2365,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3326,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R Z957 u17 17),Z1586,Z2371⟩,⟨⟨Z183,Z3661,Z183,Z183⟩,(R u85 Z1106 85),Z1801,(R (R Z2618 u59 59) u179 179)⟩,⟨⟨Z510,Z3943,Z510,Z510⟩,Z1288,(R u101 Z1988 101),(R u120 Z2839 120)⟩,⟨⟨Z713,Z4103,Z713,Z713⟩,(R u21 Z1449 21),Z2185,(R u128 Z3095 128)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3449,(R u65 Z68 65),(R u65 Z68 65)⟩,Z989,(R (R (R Z1631 u28 28) u64 64) u160 160),(R Z2406 u15 15)⟩,⟨⟨(R Z297 u69 69),Z3750,(R Z297 u69 69),(R Z297 u69 69)⟩,(R Z1154 u151 151),(R (R Z1843 u44 44) u164 164),Z2656⟩,⟨⟨Z548,(R (R Z3966 u15 15) u79 79),Z548,Z548⟩,Z1338,(R Z2035 u56 56),(R u128 (R u120 Z2903 120) 128)⟩,⟨⟨Z797,Z4125,Z797,Z797⟩,Z1504,Z2222,(R Z3155 u117 117)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3519,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1021,Z1732,(R u128 Z2477 128)⟩,⟨⟨Z406,Z3866,Z406,Z406⟩,Z1199,(R u37 Z1879 37),(R u120 Z2684 120)⟩,⟨⟨Z599,Z4025,Z599,Z599⟩,Z1388,(R u57 Z2067 57),(R u121 Z2937 121)⟩,⟨⟨Z895,Z4153,Z895,Z895⟩,Z1525,Z2265,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩⟩,⟨⟨⟨Z159,Z3602,Z159,Z159⟩,(R u21 Z1046 21),Z1765,Z2574⟩,⟨⟨Z489,Z3918,Z489,Z489⟩,(R u120 Z1227 120),(R u101 Z1938 101),(R u120 Z2791 120)⟩,⟨⟨(R (R Z642 u5 5) u15 15),Z4054,(R (R Z642 u5 5) u15 15),(R (R Z642 u5 5) u15 15)⟩,Z1431,(R (R (R (R (R Z2140 u10 10) u44 44) u46 46) u58 58) u170 170),(R u121 Z2980 121)⟩,⟨Z927,Z1553,(R u101 Z2311 101),(R u128 Z3303 128)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3352,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,Z968,(R Z1600 u79 79),Z2375⟩,⟨⟨Z187,Z3668,Z187,Z187⟩,(R u85 Z1110 85),Z1811,Z2639⟩,⟨⟨Z520,Z3949,Z520,Z520⟩,(R (R (R (R Z1314 u10 10) u28 28) u58 58) u154 154),(R u101 Z1998 101),Z2849⟩,⟨⟨Z722,Z4107,Z722,Z722⟩,(R Z1470 u157 157),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u57 Z3106 57)⟩⟩,⟨⟨⟨Z87,Z3473,Z87,Z87⟩,Z995,(R u128 Z1648 128),Z2414⟩,⟨⟨Z333,Z3769,Z333,Z333⟩,(R u85 Z1166 85),Z1848,Z2663⟩,⟨⟨(R Z560 u79 79),(R (R Z3972 u15 15) u79 79),(R Z560 u79 79),(R Z560 u79 79)⟩,Z1353,Z2046,(R u57 Z2925 57)⟩,⟨⟨Z815,Z4132,Z815,Z815⟩,Z1511,Z2253,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3525,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1026,Z1749,(R (R (R Z2511 u17 17) u33 33) u53 53)⟩,⟨⟨(R (R Z429 u10 10) u137 137),(R (R Z3897 u15 15) u79 79),(R (R Z429 u10 10) u137 137),(R (R Z429 u10 10) u137 137)⟩,Z1214,(R u101 Z1895 101),Z2688⟩,⟨⟨Z606,Z4033,Z606,Z606⟩,Z1392,(R u57 Z2080 57),(R u121 Z2941 121)⟩,⟨Z899,Z1536,Z2270,(R u128 Z3247 128)⟩⟩,⟨⟨⟨Z164,Z3612,Z164,Z164⟩,(R u85 Z1062 85),Z1774,Z2589⟩,⟨⟨Z496,Z3924,Z496,Z496⟩,(R u57 Z1242 57),Z1958,Z2796⟩,⟨⟨(R (R Z665 u69 69) u79 79),Z4058,(R (R Z665 u69 69) u79 79),(R (R Z665 u69 69) u79 79)⟩,Z1435,Z2147,(R u121 Z3026 121)⟩,⟨(R Z932 u81 81),Z1560,(R u101 Z2320 101),(R u128 (R u120 Z3307 120) 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3382,(R u1 Z45 1),(R u1 Z45 1)⟩,Z972,(R Z1605 u79 79),Z2383⟩,⟨⟨(R Z270 u5 5),Z3691,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u21 Z1130 21),Z1818,Z2644⟩,⟨⟨Z532,Z3953,Z532,Z532⟩,Z1322,Z2011,(R u128 (R u120 Z2887 120) 128)⟩,⟨⟨Z789,Z4114,Z789,Z789⟩,(R u85 Z1487 85),Z2213,(R u57 Z3118 57)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3495,(R u1 Z92 1),(R u1 Z92 1)⟩,(R Z1012 u148 148),Z1712,(R Z2432 u79 79)⟩,⟨⟨Z373,Z3817,Z373,Z373⟩,(R u85 Z1170 85),Z1865,Z2676⟩,⟨⟨(R (R (R (R Z588 u10 10) u28 28) u44 44) u140 140),(R (R Z3979 u15 15) u79 79),(R (R (R (R Z588 u10 10) u28 28) u44 44) u140 140),(R (R (R (R Z588 u10 10) u28 28) u44 44) u140 140)⟩,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2050,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨Z820,Z4139,Z820,Z820⟩,Z1515,Z2257,Z3209⟩⟩,⟨⟨⟨Z149,Z3548,Z149,Z149⟩,Z1031,Z1753,Z2547⟩,⟨⟨(R u65 Z441 65),Z3907,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u120 Z1218 120),(R u37 Z1908 37),(R u120 Z2692 120)⟩,⟨⟨Z613,Z4039,Z613,Z613⟩,Z1423,(R u121 Z2096 121),(R u121 Z2945 121)⟩,⟨(R Z908 u17 17),Z1543,Z2276,(R u128 Z3293 128)⟩⟩,⟨⟨⟨Z175,Z3635,Z175,Z175⟩,(R u21 Z1077 21),(R Z1787 u33 33),Z2593⟩,⟨⟨Z500,Z3930,Z500,Z500⟩,(R Z1256 u17 17),(R u37 Z1969 37),Z2806⟩,⟨⟨Z674,Z4068,Z674,Z674⟩,Z1439,Z2165,(R u121 Z3036 121)⟩,⟨Z942,(R Z1574 u15 15),Z2359,Z3317⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3428,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z983 u81 81),Z1614,Z2390⟩,⟨⟨Z287,Z3697,Z287,Z287⟩,(R u21 Z1141 21),Z1830,Z2649⟩,⟨⟨Z541,Z3960,Z541,Z541⟩,Z1334,Z2024,(R u128 (R u120 Z2899 120) 128)⟩,⟨⟨Z793,Z4121,Z793,Z793⟩,Z1496,Z2218,(R u121 Z3138 121)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3501,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1016,Z1726,(R (R (R (R Z2456 u44 44) u46 46) u64 64) u176 176)⟩,⟨⟨Z402,Z3823,Z402,Z402⟩,Z1187,Z1869,(R u120 Z2680 120)⟩,⟨⟨Z592,Z4019,Z592,Z592⟩,Z1372,Z2055,(R u121 Z2933 121)⟩,⟨⟨(R Z827 u79 79),Z4146,(R Z827 u79 79),(R Z827 u79 79)⟩,Z1519,Z2261,Z3231⟩⟩,⟨⟨⟨Z155,Z3560,Z155,Z155⟩,Z1038,Z1758,(R (R Z2562 u58 58) u178 178)⟩,⟨⟨(R u65 Z450 65),Z3911,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u120 Z1223 120),(R u101 Z1933 101),Z2771⟩,⟨⟨Z617,Z4048,Z617,Z617⟩,Z1427,(R u121 Z2109 121),(R u121 Z2976 121)⟩,⟨Z923,Z1548,(R (R Z2299 u46 46) u173 173),(R u128 (R u120 Z3298 120) 128)⟩⟩,⟨⟨⟨Z179,Z3644,Z179,Z179⟩,(R u21 Z1083 21),Z1797,Z2610⟩,⟨⟨Z504,Z3937,Z504,Z504⟩,(R u121 Z1274 121),(R u37 Z1974 37),(R (R Z2829 u53 53) u56 56)⟩,⟨⟨(R (R (R Z697 u10 10) u46 46) u142 142),Z4072,(R (R (R Z697 u10 10) u46 46) u142 142),(R (R (R Z697 u10 10) u46 46) u142 142)⟩,Z1443,Z2169,(R u121 Z3040 121)⟩,⟨Z946,(R Z1579 u15 15),Z2366,Z3321⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
