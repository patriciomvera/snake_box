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
private def s2749861 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326247) (lf 57349) (lf 57349)) (lf 56628540137479) (lf 35738356162593) (lf 140202699579599)) (node (node (lf 110511187370119) (lf 3211625) (lf 110511187370119) (lf 110511187370119)) (lf 1433647) (lf 360328107062231048) (lf 66527500509225)) (node (node (lf 83417800140907063963435012) (lf 1753174) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 33538661720085) (lf 12396644407632502292552) (lf 1007667)) (node (node (lf 720662262378037388) (lf 126458199326806) (lf 720662262378037388) (lf 720662262378037388)) (lf 12819341499) (lf 119311441666201) (lf 2089087))) (node (node (node (lf 9463472261) (lf 3309885) (lf 9463472261) (lf 9463472261)) (lf 1384489) (lf 55531042021381) (lf 15436906723)) (node (node (lf 112710479126669) (lf 3187075) (lf 112710479126669) (lf 112710479126669)) (lf 16040452263) (lf 745549) (lf 136904835899561)) (node (node (lf 117108525670533) (lf 138549740404776) (lf 117108525670533) (lf 117108525670533)) (lf 9002857885867424645268) (lf 5839167571) (lf 2056371)) (node (node (lf 10625756950164750401552) (lf 139654889193596) (lf 10625756950164750401552) (lf 10625756950164750401552)) (lf 35738221912093) (lf 1794139) (lf 2089185))) (node (node (node (lf 9597689991) (lf 3293511) (lf 9597689991) (lf 9597689991)) (lf 101716168319113) (lf 1026937276964839556) (lf 8707908163813707907236)) (node (node (lf 7674638247921714299016) (lf 98966247473176) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 106114751783057) (lf 15906480325) (lf 139104127590573)) (node (node (lf 1253401) (lf 123157516910646) (lf 1253401) (lf 1253401)) (lf 9076653869361651826838) (lf 5704818709) (lf 16712130791)) (node (lf 29140078370853) (lf 139100905971885) (lf 6107602973) (lf 3260675))) (node (node (node (lf 40133852209159) (lf 3178845) (lf 40133852209159) (lf 40133852209159)) (lf 1417261) (lf 127007486189767) (lf 9076870068535266394310)) (node (node (lf 1220629) (lf 105563585773596) (lf 1220629) (lf 1220629)) (lf 3959857203) (lf 14966989007) (lf 140203773452495)) (node (node (lf 7969822190145161576584) (lf 117661166649416) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 136901614280857) (lf 122609976533143) (lf 8523833435)) (node (lf 125905424130181) (lf 11732696719620923932726) (lf 12839492374437837766684) (lf 3293467)))) (node (node (node (node (lf 1106053) (lf 3260715) (lf 1106053) (lf 1106053)) (lf 100617059377319) (lf 35738289045536) (lf 1144036915530088654)) (node (node (lf 110511187370117) (lf 3195245) (lf 110511187370117) (lf 110511187370117)) (lf 4228243495) (lf 114912455614661) (lf 128108608659657)) (node (node (lf 99516071190675) (lf 2031736) (lf 99516071190675) (lf 99516071190675)) (lf 32988905898004) (lf 15101206735) (lf 67076786634802)) (node (node (lf 1318945) (lf 125359358771296) (lf 1318945) (lf 1318945)) (lf 16845889723) (lf 123709622493337) (lf 69827176546366))) (node (node (node (lf 10000375941) (lf 3277119) (lf 10000375941) (lf 10000375941)) (lf 26940786663433) (lf 117111747322053) (lf 55531981545509)) (node (node (lf 918828892453707908) (lf 1179664) (lf 918828892453707908) (lf 918828892453707908)) (lf 1450033) (lf 1794253) (lf 15638012073)) (node (node (lf 7822122132367603810436) (lf 109963242962996) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 4161200178) (lf 6107586579) (lf 9224480056518695862450)) (node (lf 106113677893785) (lf 68723570810925) (lf 6376087635) (lf 2072801))) (node (node (node (lf 10134610055) (lf 3244363) (lf 10134610055) (lf 10134610055)) (lf 8560081976655523119240) (lf 43435608825863) (lf 61029942616135)) (node (node (lf 1204243) (lf 116558433779736) (lf 1204243) (lf 1204243)) (lf 97318390276241) (lf 1695823) (lf 69826438291535)) (node (node (lf 2147688456) (lf 138550679928886) (lf 2147688456) (lf 2147688456)) (lf 101717107974297) (lf 972894631594852500) (lf 17114783959)) (node (lf 55528088969221) (lf 9298023808194401697948) (lf 6510256157) (lf 3178761))) (node (node (node (lf 40134925950981) (lf 3293533) (lf 40134925950981) (lf 40134925950981)) (lf 4094009381) (lf 127007083520135) (lf 9076870068535266164902)) (node (node (lf 29139004465171) (lf 123155772080156) (lf 29139004465171) (lf 29139004465171)) (lf 3959840787) (lf 16040714439) (lf 1958125)) (node (node (lf 102814874558611) (lf 136352864600136) (lf 102814874558611) (lf 102814874558611)) (lf 7084382990303170461848) (lf 9076798002144061571222) (lf 16980599003)) (node (lf 810742502202318980) (lf 106115691405495) (lf 53332690001999) (lf 3244321)))) (node (node (node (node (lf 1089541) (lf 3211569) (lf 1089541) (lf 1089541)) (lf 127005875314855) (lf 1613893) (lf 53332689952801)) (node (node (lf 110512261177481) (lf 3342701) (lf 110512261177481) (lf 110512261177481)) (lf 7449600047) (lf 119310502109321) (lf 15638257833)) (node (node (lf 117110136283283) (lf 100066832859176) (lf 117110136283283) (lf 117110136283283)) (lf 103916265447589) (lf 14027432137) (lf 2007251)) (node (node (lf 35736342732817) (lf 139653010145376) (lf 35736342732817) (lf 35736342732817)) (lf 1548349) (lf 136904298930377) (lf 17114816703))) (node (node (node (lf 13221666949) (lf 3178821) (lf 13221666949) (lf 13221666949)) (lf 468396903785332744) (lf 117111478853765) (lf 486445941139456036)) (node (node (lf 113261375774854) (lf 117657408552976) (lf 113261375774854) (lf 113261375774854)) (lf 35737416605737) (lf 5436448837) (lf 68726792429613)) (node (node (lf 100615582834823) (lf 126455917625396) (lf 100615582834823) (lf 100615582834823)) (lf 105015777091751) (lf 14295916691) (lf 16980549861)) (node (lf 123708011454621) (lf 106115557187765) (lf 16846151899) (lf 2040001))) (node (node (node (lf 13355901063) (lf 3211601) (lf 13355901063) (lf 13355901063)) (lf 385069) (lf 56630687948871) (lf 61029808136231)) (node (node (lf 10134659219) (lf 126454038577176) (lf 10134659219) (lf 10134659219)) (lf 11879686289) (lf 6375989319) (lf 1648378493358686254)) (node (node (lf 119307280507017) (lf 117660629778496) (lf 119307280507017) (lf 119307280507017)) (lf 101717107875993) (lf 1098997070629994644) (lf 16577650871)) (node (lf 10773132750418941878276) (lf 35738356244535) (lf 8389304397) (lf 3162383))) (node (node (node (lf 40134926082057) (lf 3318163) (lf 40134926082057) (lf 40134926082057)) (lf 11879686309) (lf 963883583378350214) (lf 57731273498697)) (node (node (lf 29139004497941) (lf 138548935098396) (lf 29139004497941) (lf 29139004497941)) (lf 12148170899) (lf 16040714383) (lf 1958065)) (node (node (lf 1286173) (lf 123159530176596) (lf 1286173) (lf 1286173)) (lf 1531963) (lf 123709622509781) (lf 16846119099)) (node (lf 1368103) (lf 140200551833775) (lf 69825364418639) (lf 3195173)))) (node (node (node (node (lf 2483200005) (lf 3277107) (lf 2483200005) (lf 2483200005)) (lf 127005875298439) (lf 55531042054213) (lf 1859683)) (node (node (lf 7379454317793297612932) (lf 3285391) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 11879702671) (lf 8560262138234951729288) (lf 16712016101)) (node (node (lf 99516071190661) (lf 117659019165736) (lf 99516071190661) (lf 99516071190661)) (lf 9002857885867424759972) (lf 123709085524113) (lf 2023635)) (node (node (lf 53328528744465) (lf 139653278580836) (lf 53328528744465) (lf 53328528744465)) (lf 68723570860085) (lf 9150593986187843240136) (lf 2089213))) (node (node (node (lf 4764803079) (lf 3293509) (lf 4764803079) (lf 4764803079)) (lf 97318121824393) (lf 125907840311429) (lf 128108474179749)) (node (node (lf 2951695242168969052172) (lf 139647641436176) (lf 2951695242168969052172) (lf 2951695242168969052172)) (lf 11215908654132681342992) (lf 7315497029) (lf 15906676941)) (node (node (lf 118209782145159) (lf 105565330604086) (lf 118209782145159) (lf 118209782145159)) (lf 7010591510958326464662) (lf 981902380739747986) (lf 16443547829)) (node (lf 864779649611399312) (lf 106115557138605) (lf 6510305365) (lf 3187075))) (node (node (node (lf 13745036271623) (lf 3162451) (lf 13745036271623) (lf 13745036271623)) (lf 1433773) (lf 12027736546106405347334) (lf 495453140528185382)) (node (node (lf 10403111059) (lf 1277980) (lf 10403111059) (lf 10403111059)) (lf 12953460881) (lf 6375989263) (lf 16040911023)) (node (node (lf 6789122479188201341064) (lf 136352327729216) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 106115288703129) (lf 6308946002) (lf 9187586568371679461560)) (node (lf 95119098552453) (lf 69823350956079) (lf 12839366270349736509468) (lf 3277077))) (node (node (node (lf 84122371432583) (lf 3228003) (lf 84122371432583) (lf 84122371432583)) (lf 15906218149) (lf 57729259987013) (lf 57731273269289)) (node (node (lf 46732801155093) (lf 1490998) (lf 46732801155093) (lf 46732801155093)) (lf 1482805) (lf 53331750412305) (lf 1712305)) (node (node (lf 4093878285) (lf 138552693194836) (lf 4093878285) (lf 4093878285)) (lf 4228341811) (lf 123709622509769) (lf 8389615677)) (node (lf 30239321546759) (lf 1144019321196298414) (lf 123710025195735) (lf 3211559))))) (node (node (node (node (node (lf 155653) (lf 3162411) (lf 155653) (lf 155653)) (lf 10846928735012546469894) (lf 35738221944865) (lf 1144037465621479638)) (node (node (lf 110512261111943) (lf 3228009) (lf 110512261111943) (lf 110512261111943)) (lf 3288719399) (lf 468414498119122952) (lf 13282128667113555558440)) (node (node (lf 83418980732527781374738436) (lf 1835104) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 32988906012708) (lf 12396576851988690042896) (lf 811091)) (node (node (lf 846764701413228692) (lf 136353804124246) (lf 846764701413228692) (lf 846764701413228692)) (lf 12685107355) (lf 136903762043033) (lf 69827243532351))) (node (node (node (lf 10000343173) (lf 3326269) (lf 10000343173) (lf 10000343173)) (lf 26940786663461) (lf 11953868503918762827780) (lf 1876069)) (node (node (lf 112710479093893) (lf 3219847) (lf 112710479093893) (lf 112710479093893)) (lf 12819226767) (lf 745551) (lf 128108474212521)) (node (node (lf 117110136348821) (lf 139649252048936) (lf 117110136348821) (lf 117110136348821)) (lf 1499191) (lf 5704933395) (lf 1859795)) (node (lf 10625756967207516209176) (lf 68723839311917) (lf 778331) (lf 2089153))) (node (node (node (lf 10134560903) (lf 3342663) (lf 10134560903) (lf 10134560903)) (lf 101716705222793) (lf 1630279) (lf 9003056068993060733092)) (node (node (lf 7674638256168252850316) (lf 100065759117336) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12953460911) (lf 13758931085) (lf 130307497500845)) (node (node (lf 18143619751945) (lf 125356540198966) (lf 18143619751945) (lf 18143619751945)) (lf 9076653868811560468630) (lf 46734747664404) (lf 16712130775)) (node (lf 55528357437477) (lf 139100905971869) (lf 8389353501) (lf 3293443))) (node (node (node (lf 40134925950983) (lf 3195229) (lf 40134925950983) (lf 40134925950983)) (lf 3288703013) (lf 113812943986823) (lf 9076870068535266394278)) (node (node (lf 15944596496403) (lf 109961632350236) (lf 15944596496403) (lf 15944596496403)) (lf 3557187603) (lf 16040730831) (lf 140203773452463)) (node (node (lf 7969822190145161560200) (lf 123158724870216) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 106115288604825) (lf 135804653068439) (lf 8523833403)) (node (lf 99517413499013) (lf 11732696719620923932718) (lf 1826911) (lf 3326235)))) (node (node (node (node (lf 1204357) (lf 3309867) (lf 1204357) (lf 1204357)) (lf 96218610196615) (lf 35738154827808) (lf 1843297)) (node (node (lf 110512261111941) (lf 3244397) (lf 110512261111941) (lf 110512261111941)) (lf 3154436111) (lf 119310502125765) (lf 128108608659625)) (node (node (lf 117108257235091) (lf 2064508) (lf 117108257235091) (lf 117108257235091)) (lf 103916265447603) (lf 123709085573265) (lf 2023669)) (node (node (lf 18143888220177) (lf 126458870415456) (lf 18143888220177) (lf 18143888220177)) (lf 12550824091) (lf 136903762026697) (lf 69827176415294))) (node (node (node (lf 11074117765) (lf 3309887) (lf 11074117765) (lf 11074117765)) (lf 26940786647049) (lf 125907840344261) (lf 57731139018789)) (node (node (lf 1215997189231337478) (lf 100065222246416) (lf 1215997189231337478) (lf 1215997189231337478)) (lf 35737416622121) (lf 1794255) (lf 136904835670185)) (node (node (lf 7822230220957683957892) (lf 116560312827956) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 3691397158) (lf 12470404365078758055954) (lf 16712114405)) (node (lf 123705863938201) (lf 68723570810909) (lf 8255168603) (lf 2072769))) (node (node (node (lf 11208351879) (lf 3260747) (lf 11208351879) (lf 11208351879)) (lf 8560118005452542083208) (lf 56630687899719) (lf 57731273252903)) (node (node (lf 3422724115) (lf 117657945423896) (lf 3422724115) (lf 3422724115)) (lf 11879686313) (lf 5436465223) (lf 69826438291503)) (node (node (lf 17593863929864) (lf 139650191573046) (lf 17593863929864) (lf 17593863929864)) (lf 136901614297269) (lf 1098997070630109332) (lf 17114783927)) (node (lf 55528894341157) (lf 9298023808194401632412) (lf 8389402701) (lf 3211529))) (node (node (node (lf 22541666230281) (lf 3342685) (lf 22541666230281) (lf 22541666230281)) (lf 7315234853) (lf 127008023109831) (lf 9076870067985174806694)) (node (node (lf 46731190509587) (lf 125354795368476) (lf 46731190509587) (lf 46731190509587)) (lf 11289668611578937106450) (lf 13893165199) (lf 16040960177)) (node (node (lf 120407060603027) (lf 138551887888456) (lf 120407060603027) (lf 120407060603027)) (lf 9150449853405433594024) (lf 9076770979996205891734) (lf 16980598971)) (node (lf 1026915284316102788) (lf 106115691372719) (lf 69825498701911) (lf 3293473)))) (node (node (node (node (lf 1409359877) (lf 3244337) (lf 1409359877) (lf 1409359877)) (lf 127004935774343) (lf 46734412161093) (lf 6510223393)) (node (node (lf 110512261243017) (lf 3162479) (lf 110512261243017) (lf 110512261243017)) (lf 4058562945784431820814) (lf 8560262142083443769540) (lf 136904835915977)) (node (node (lf 86321931657349) (lf 105564391079976) (lf 86321931657349) (lf 86321931657349)) (lf 101716973625493) (lf 114912724066449) (lf 2007219)) (node (node (lf 53328528777233) (lf 126459138850916) (lf 53328528777233) (lf 53328528777233)) (lf 35738222026805) (lf 123709622395033) (lf 17114718399))) (node (node (node (lf 13221798021) (lf 3195205) (lf 13221798021) (lf 13221798021)) (lf 468400752277372936) (lf 125907571875973) (lf 468429893160960036)) (node (node (lf 1187857) (lf 123154966773776) (lf 1187857) (lf 1187857)) (lf 35737416605713) (lf 663629) (lf 1639370194458083372)) (node (node (lf 118207768879239) (lf 136351522422836) (lf 118207768879239) (lf 118207768879239)) (lf 101717107859607) (lf 14698602707) (lf 16980549845)) (node (lf 106113677861009) (lf 103916399665309) (lf 14967070875) (lf 1843393))) (node (node (node (lf 13356032135) (lf 3260753) (lf 13356032135) (lf 13356032135)) (lf 483373) (lf 47834057990151) (lf 495453140528414790)) (node (node (lf 10403094675) (lf 136349643374616) (lf 10403094675) (lf 10403094675)) (lf 106114751733905) (lf 7449731143) (lf 1648386740299874350)) (node (node (lf 119307280490633) (lf 123158187999296) (lf 119307280490633) (lf 119307280490633)) (lf 136901614297257) (lf 1761367) (lf 2039929)) (node (lf 10773348923201055662084) (lf 69823350956091) (lf 5704884253) (lf 3178773))) (node (node (node (lf 79790579942186610048679940) (lf 3342687) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 12685025453) (lf 1035941177416278150) (lf 57731273498665)) (node (node (lf 46731190542357) (lf 139648446742556) (lf 46731190542357) (lf 46731190542357)) (lf 12550856883) (lf 8781650092566125265038) (lf 1941713)) (node (node (lf 2214830101) (lf 125358553464916) (lf 2214830101) (lf 2214830101)) (lf 4228358203) (lf 119311441764553) (lf 1144052860663316666)) (node (lf 30239724216359) (lf 864796144299327662) (lf 12913153249393756520526) (lf 3227941)))) (node (node (node (node (lf 4630683653) (lf 3309875) (lf 4630683653) (lf 4630683653)) (lf 819750800968704134) (lf 46734143692805) (lf 6913040483)) (node (node (lf 9887797121271134789636) (lf 3309935) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 16040468655) (lf 8560262142083443769480) (lf 15638241481)) (node (node (lf 117108257235077) (lf 123156577386536) (lf 117108257235077) (lf 117108257235077)) (lf 9002857885867424759956) (lf 14027399313) (lf 2023603)) (node (node (lf 53330676293657) (lf 138553901154406) (lf 53330676293657) (lf 53330676293657)) (lf 35738221977645) (lf 8265118743802991411352) (lf 17114833121))) (node (node (node (lf 4764852231) (lf 3342661) (lf 4764852231) (lf 4764852231)) (lf 101716168335497) (lf 125908377182341) (lf 130307497435301)) (node (node (lf 97317584773261) (lf 85772107743256) (lf 97317584773261) (lf 97317584773261)) (lf 106114751783081) (lf 893005) (lf 15906676909)) (node (node (lf 819738705199775878) (lf 109963377180726) (lf 819738705199775878) (lf 819738705199775878)) (lf 9076653869361651925158) (lf 1744981) (lf 16443416757)) (node (lf 1008911880453062800) (lf 106115557138589) (lf 8389402715) (lf 3195139))) (node (node (node (lf 22541129293831) (lf 3227987) (lf 22541129293831) (lf 22541129293831)) (lf 1532077) (lf 12027736550504451858438) (lf 128108608413863)) (node (node (lf 14161207443) (lf 92369446043676) (lf 14161207443) (lf 14161207443)) (lf 7084346957107568115856) (lf 7449731087) (lf 17114718415)) (node (node (lf 7969714099905612644488) (lf 138551351017536) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 136902151184565) (lf 5839142982) (lf 2056315)) (node (lf 125905692598437) (lf 69823216705591) (lf 12839492374438240485404) (lf 3293461))) (node (node (node (lf 92918464454791) (lf 3309923) (lf 92918464454791) (lf 92918464454791)) (lf 12684992653) (lf 40136939708425) (lf 66527500738633)) (node (node (lf 46731190509573) (lf 1572928) (lf 46731190509573) (lf 46731190509573)) (lf 33538661834789) (lf 53331750395977) (lf 1071986469257216176)) (node (node (lf 88521223397525) (lf 139652204838996) (lf 88521223397525) (lf 88521223397525)) (lf 4228341787) (lf 136904298930391) (lf 8389500989)) (node (lf 56628540153895) (lf 1581121) (lf 123710025162959) (lf 3227943))))) (node (node (node (node (node (lf 155655) (lf 3195179) (lf 155655) (lf 155655)) (lf 10847144907794660253702) (lf 35738289143856) (lf 1144037465621479630)) (node (node (lf 84122371432581) (lf 3342697) (lf 84122371432581) (lf 84122371432581)) (lf 4228259887) (lf 468418346611163144) (lf 15638257893)) (node (node (lf 83418980840616371454885892) (lf 1867876) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 32988906012692) (lf 12396644407632502292496) (lf 811059)) (node (node (lf 846763051944411276) (lf 138552827412566) (lf 846763051944411276) (lf 846763051944411276)) (lf 16845873339) (lf 123709622493385) (lf 69826438225983))) (node (node (node (lf 11074084997) (lf 3211583) (lf 11074084997) (lf 11074084997)) (lf 22542605918217) (lf 11953940561512800755716) (lf 59930162520133)) (node (node (lf 918820095555379332) (lf 3309947) (lf 918820095555379332) (lf 918820095555379332)) (lf 16040583343) (lf 181425459019852) (lf 16712016073)) (node (node (lf 117110136283269) (lf 100067638165556) (lf 117110136283269) (lf 117110136283269)) (lf 34638307680295) (lf 6107619411) (lf 1859763)) (node (lf 10625756967207516209168) (lf 68723839311901) (lf 745555) (lf 17114603713))) (node (node (node (lf 11208302727) (lf 3162443) (lf 11208302727) (lf 11208302727)) (lf 6789194545579406164104) (lf 47834058006599) (lf 9003074085041038983332)) (node (node (lf 7674638256168252850312) (lf 105563317338136) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 11879702673) (lf 15906480269) (lf 1135037413527748780)) (node (node (lf 2147688468) (lf 126456051843126) (lf 2147688468) (lf 2147688468)) (lf 106115288719541) (lf 119311307530389) (lf 16712130743)) (node (lf 29139809902597) (lf 139100905906333) (lf 6510256205) (lf 3326211))) (node (node (node (lf 22541666164741) (lf 3244381) (lf 22541666164741) (lf 22541666164741)) (lf 4094042157) (lf 127008023060679) (lf 8781695141208057757862)) (node (node (lf 29138736029715) (lf 116558702215196) (lf 29138736029715) (lf 29138736029715)) (lf 3959873587) (lf 14027448463) (lf 131407143362735)) (node (node (lf 1270064574820999186) (lf 125357748158536) (lf 1270064574820999186) (lf 1270064574820999186)) (lf 136902151184537) (lf 9076798002144061571270) (lf 13946306041455445753914)) (node (lf 125906229502117) (lf 11732696719620923899950) (lf 53332690034775) (lf 3178785)))) (node (node (node (node (lf 1204359) (lf 3326251) (lf 1204359) (lf 1204359)) (lf 127005338443943) (lf 12953575585) (lf 6510338129)) (node (node (lf 92919001391241) (lf 3260781) (lf 92919001391241) (lf 92919001391241)) (lf 7449468967) (lf 119310502125705) (lf 16712016103)) (node (node (lf 99516339626131) (lf 2080894) (lf 99516339626131) (lf 99516339626131)) (lf 101716973740197) (lf 14027448465) (lf 2056437)) (node (node (lf 35736342732825) (lf 136354475212896) (lf 35736342732825) (lf 35736342732825)) (lf 16845856923) (lf 119311307448473) (lf 69826371108926))) (node (node (node (lf 13221601413) (lf 3326271) (lf 13221601413) (lf 13221601413)) (lf 216195324652584968) (lf 112713432342661) (lf 59930162274341)) (node (node (lf 96216999387271) (lf 105562780467216) (lf 96216999387271) (lf 96216999387271)) (lf 26941189333009) (lf 14631420108) (lf 1941613)) (node (node (lf 100615582834835) (lf 117659824472116) (lf 100615582834835) (lf 100615582834835)) (lf 4161200166) (lf 14430150867) (lf 16712114389)) (node (lf 106113677893777) (lf 95509714830349899919622172) (lf 6376087579) (lf 16980385985))) (node (node (node (lf 13355835527) (lf 3293515) (lf 13355835527) (lf 13355835527)) (lf 8560118009301034123400) (lf 47833655336967) (lf 61029808365639)) (node (node (lf 5570207763) (lf 123155503644696) (lf 5570207763) (lf 5570207763)) (lf 106114751766673) (lf 6376005711) (lf 69826438094895)) (node (node (lf 88520954929289) (lf 109964048269376) (lf 88520954929289) (lf 88520954929289)) (lf 106115288719529) (lf 9002984002601856041108) (lf 16577781975)) (node (lf 55528357404677) (lf 9298023808193998979228) (lf 6510190621) (lf 3326217))) (node (node (node (lf 40133852274697) (lf 3162463) (lf 40133852274697) (lf 40133852274697)) (lf 4094009357) (lf 118211393151111) (lf 1908841)) (node (node (lf 46732801122323) (lf 126454307012636) (lf 46732801122323) (lf 46732801122323)) (lf 12282405043) (lf 16040845519) (lf 1958121)) (node (node (lf 102265051635858) (lf 139651399532616) (lf 102265051635858) (lf 102265051635858)) (lf 9150449853405433495704) (lf 9076798002144061472918) (lf 17114816731)) (node (lf 1026919682362613892) (lf 140200686117047) (lf 69825498701903) (lf 3326241)))) (node (node (node (node (lf 2483101701) (lf 3326257) (lf 2483101701) (lf 2483101701)) (lf 127005875364007) (lf 55530505183301) (lf 53332622835744)) (node (node (lf 6198790635083801870468) (lf 3211631) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 11879702695) (lf 7969930299079227113608) (lf 136904835915945)) (node (node (lf 99516339658901) (lf 109962437656616) (lf 99516339658901) (lf 99516339658901)) (lf 103915996881045) (lf 14027432081) (lf 2056439)) (node (node (lf 53330676293661) (lf 136354743648356) (lf 53330676293661) (lf 53330676293661)) (lf 35738222026781) (lf 136904298930329) (lf 17114587327))) (node (node (node (lf 1105927) (lf 3227973) (lf 1105927) (lf 1105927)) (lf 468400752277356552) (lf 125908377247941) (lf 486445941139210276)) (node (node (lf 44533509529617) (lf 126453501706256) (lf 44533509529617) (lf 44533509529617)) (lf 35737416572945) (lf 7315529805) (lf 1639378441399271468)) (node (node (lf 118209782161559) (lf 138550545711156) (lf 118209782161559) (lf 118209782161559)) (lf 135802102669463) (lf 14430134419) (lf 16980549813)) (node (lf 123705863905425) (lf 139100906021045) (lf 14698569883) (lf 1144052860462039232))) (node (node (node (lf 7305658333200028598407) (lf 3293521) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 483375) (lf 56630687883271) (lf 495453140528414758)) (node (node (lf 12013707411) (lf 138548666662936) (lf 12013707411) (lf 12013707411)) (lf 12953460905) (lf 5302181903) (lf 17114718439)) (node (node (lf 119307817394313) (lf 125357211287616) (lf 119307817394313) (lf 119307817394313)) (lf 136901614297241) (lf 52232641470535) (lf 16712130777)) (node (lf 10773348927599370608644) (lf 35738356211759) (lf 8389304349) (lf 3195157))) (node (node (node (lf 79791760533807327459983364) (lf 3162467) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 12684992677) (lf 1035945575865442438) (lf 66527500755017)) (node (node (lf 29138736029701) (lf 1376296) (lf 29138736029701) (lf 29138736029701)) (lf 12282388627) (lf 1712209) (lf 1908945)) (node (node (lf 4093911069) (lf 126458065109076) (lf 4093911069) (lf 4093911069)) (lf 4094124083) (lf 136903762043093) (lf 2072701)) (node (lf 25841275035655) (lf 9371810785588751548590) (lf 12913288357932669026382) (lf 3309861)))) (node (node (node (node (lf 4630814725) (lf 3178813) (lf 4630814725) (lf 4630814725)) (lf 1035923583082487942) (lf 55530236715013) (lf 194620404039779)) (node (node (lf 86321394720901) (lf 3342703) (lf 86321394720901) (lf 86321394720901)) (lf 12819226791) (lf 8560262142083443753096) (lf 15638241449)) (node (node (lf 117110136316053) (lf 125355600674856) (lf 117110136316053) (lf 117110136316053)) (lf 9002839869819446395028) (lf 15101206673) (lf 2056419)) (node (node (lf 53330676293649) (lf 139653412798566) (lf 53330676293649) (lf 53330676293649)) (lf 35738221977629) (lf 9150593986187843240088) (lf 17114833089))) (node (node (node (lf 4765048839) (lf 3211591) (lf 4765048839) (lf 4765048839)) (lf 128104447402121) (lf 954875284611965060) (lf 9003074085041039229124)) (node (node (lf 6493974569610265067656) (lf 1245208) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 97318524493969) (lf 14027432133) (lf 16980484269)) (node (node (lf 963853893275631750) (lf 116560447045686) (lf 963853893275631750) (lf 963853893275631750)) (lf 9076653869361651925142) (lf 5704933445) (lf 9298276040562678857908)) (node (lf 1008911880453030032) (lf 139101174472885) (lf 6510305309) (lf 3227907))) (node (node (node (lf 40133315338247) (lf 3277139) (lf 40133315338247) (lf 40133315338247)) (lf 1532079) (lf 12027736550504854511622) (lf 127008828350631)) (node (node (lf 14161240211) (lf 98966515908636) (lf 14161240211) (lf 14161240211)) (lf 1466419) (lf 4058707078566841466894) (lf 17114718383)) (node (node (lf 7969822190145161576596) (lf 139650862661696) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 101716973658265) (lf 6308945990) (lf 8523849851)) (node (lf 99517145063557) (lf 69823216672815) (lf 12839492374438240419868) (lf 3326229))) (node (node (node (lf 110510650499207) (lf 3342691) (lf 110510650499207) (lf 110510650499207)) (lf 15906349229) (lf 44535120453641) (lf 66527500738601)) (node (node (lf 46732801187861) (lf 1638472) (lf 46732801187861) (lf 46732801187861)) (lf 33538661834773) (lf 44535388905489) (lf 1007715)) (node (node (lf 103914654638221) (lf 123159664394326) (lf 103914654638221) (lf 103914654638221)) (lf 8254906427) (lf 123709622509721) (lf 68727664902204)) (node (lf 56627600613383) (lf 35738356260913) (lf 140202833862871) (lf 3260711))))) (node (node (node (node (node (lf 141838207991812) (lf 3244331) (lf 141838207991812) (lf 141838207991812)) (lf 10847144912193109417990) (lf 35738289143840) (lf 1144037465621446862)) (node (node (lf 92919001325701) (lf 3178861) (lf 92919001325701) (lf 92919001325701)) (lf 7449485359) (lf 468418346611146760) (lf 136904835916005)) (node (node (lf 86321931657363) (lf 1884262) (lf 86321931657363) (lf 86321931657363)) (lf 29140413874196) (lf 14027448521) (lf 679987)) (node (node (lf 846764701413179532) (lf 139652339056726) (lf 846764701413179532) (lf 846764701413179532)) (lf 12819325083) (lf 136904298930389) (lf 69827176546398))) (node (node (node (lf 13221568645) (lf 3244351) (lf 13221568645) (lf 13221568645)) (lf 57727112241189) (lf 11953940565911115702276) (lf 59930162520101)) (node (node (lf 918828891648401540) (lf 85771570872336) (lf 918828891648401540) (lf 918828891648401540)) (lf 8781505959783715618958) (lf 1695949) (lf 16712016041)) (node (node (lf 6641530511650192507012) (lf 105565196386356) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 34088551858214) (lf 5839151123) (lf 1728691)) (node (lf 88521223381137) (lf 33538661785629) (lf 1007707) (lf 2072825))) (node (node (node (lf 13355786375) (lf 3195211) (lf 13355786375) (lf 13355786375)) (lf 8560118009301034123428) (lf 56630151028807) (lf 1892455)) (node (node (lf 7674638256168252833928) (lf 109961363914776) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 106114751766697) (lf 1062963875027648652) (lf 1957999)) (node (node (lf 1677885448) (lf 136351656640566) (lf 1677885448) (lf 1677885448)) (lf 101717107974313) (lf 1098997070630109380) (lf 17114783975)) (node (lf 55528894308389) (lf 9298023808194401697964) (lf 8389402709) (lf 3350935))) (node (node (node (lf 40133852209157) (lf 3277149) (lf 40133852209157) (lf 40133852209157)) (lf 7315267629) (lf 118210990497927) (lf 9076843046387410583718)) (node (node (lf 46730922074131) (lf 117658213859356) (lf 46730922074131) (lf 46730922074131)) (lf 3691405331) (lf 14966972615) (lf 1144045712428351662)) (node (node (lf 1270064576834273307) (lf 126457259802696) (lf 1270064576834273307) (lf 1270064576834273307)) (lf 136901614182553) (lf 8191327264458147414166) (lf 17114833147)) (node (lf 125906229436549) (lf 11732696719070832541742) (lf 69825498701915) (lf 3211553)))) (node (node (node (node (lf 9798992004) (lf 3178801) (lf 9798992004) (lf 9798992004)) (lf 100616656707719) (lf 7121298999747529801888) (lf 6510338081)) (node (node (lf 110511187435657) (lf 3309933) (lf 110511187435657) (lf 110511187435657)) (lf 4228243471) (lf 128107668906181) (lf 15638257865)) (node (node (lf 117108525670547) (lf 98967321215016) (lf 117108525670547) (lf 117108525670547)) (lf 103915996995749) (lf 123709085556937) (lf 2007267)) (node (node (lf 53328528777241) (lf 138553498501216) (lf 53328528777241) (lf 53328528777241)) (lf 9224227824150620029082) (lf 136903762026649) (lf 17114816735))) (node (node (node (lf 11074183301) (lf 3350935) (lf 11074183301) (lf 11074183301)) (lf 468400752277372964) (lf 125908377215173) (lf 486445941139456068)) (node (node (lf 113811198713999) (lf 109960827043856) (lf 113811198713999) (lf 113811198713999)) (lf 35737416622097) (lf 1679437) (lf 68726792429645)) (node (node (lf 118207768879251) (lf 123157382692916) (lf 118207768879251) (lf 118207768879251)) (lf 101717107957927) (lf 14698586323) (lf 16712114357)) (node (lf 123705863938193) (lf 95509714816837451367415836) (lf 14967070931) (lf 2040033))) (node (node (node (lf 11208417415) (lf 3342667) (lf 11208417415) (lf 11208417415)) (lf 8560118009301034107016) (lf 56629748359175) (lf 56631493189671)) (node (node (lf 369322658980069395) (lf 125354526933016) (lf 369322658980069395) (lf 369322658980069395)) (lf 12953460909) (lf 7449747535) (lf 1648386740300070958)) (node (node (lf 101715094462601) (lf 116561118134336) (lf 101715094462601) (lf 101715094462601)) (lf 106115288719513) (lf 1098995421161226388) (lf 16577781943)) (node (lf 55528894275589) (lf 1564735) (lf 8389402653) (lf 3178765))) (node (node (node (lf 40134926016521) (lf 3211615) (lf 40134926016521) (lf 40134926016521)) (lf 7315365933) (lf 127008023044231) (lf 66527500755045)) (node (node (lf 15944596496389) (lf 136349911810076) (lf 15944596496389) (lf 15944596496389)) (lf 12550840499) (lf 14966972559) (lf 1958097)) (node (node (lf 119859250946194) (lf 117661971955796) (lf 119859250946194) (lf 119859250946194)) (lf 9150449853405299277976) (lf 9076798001593970114710) (lf 17114816699)) (node (lf 1026919682631049348) (lf 140200551866551) (lf 69825364451415) (lf 3178789)))) (node (node (node (node (lf 4630585349) (lf 3227955) (lf 4630585349) (lf 4630585349)) (lf 127005338427527) (lf 42336097181701) (lf 1013431976446263456)) (node (node (lf 7379454313395251101828) (lf 3244399) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 12819243183) (lf 8560226109437932765320) (lf 128108608430249)) (node (node (lf 117108525703317) (lf 116559507521576) (lf 117108525703317) (lf 117108525703317)) (lf 6936804533563976614036) (lf 15101206729) (lf 2023651)) (node (node (lf 35736342700049) (lf 138553766936676) (lf 35736342700049) (lf 35736342700049)) (lf 68723839311931) (lf 136903761928345) (lf 9408965512754617893054))) (node (node (node (lf 2617319431) (lf 3260741) (lf 2617319431) (lf 2617319431)) (lf 101716168335525) (lf 117111747289221) (lf 130307497681061)) (node (node (lf 2951695233922430500872) (lf 138548129792016) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 11215841098488869093392) (lf 630853) (lf 16980484325)) (node (node (lf 118209782145171) (lf 139650057355316) (lf 118209782145171) (lf 118209782145171)) (lf 105015642742935) (lf 14698569875) (lf 16443547861)) (node (lf 123708011454617) (lf 139100906021021) (lf 1126021967331868826) (lf 3162371))) (node (node (node (lf 1122313) (lf 3342673) (lf 1122313) (lf 1122313)) (lf 163831125229612) (lf 12027664488512367419398) (lf 468430992672604198)) (node (node (lf 14161191059) (lf 139648178307096) (lf 14161191059) (lf 14161191059)) (lf 11879653521) (lf 7449862223) (lf 16040911055)) (node (node (lf 119309428007049) (lf 126456722931776) (lf 119309428007049) (lf 119309428007049)) (lf 106115288703145) (lf 51682885648454) (lf 16711884985)) (node (lf 99517413531813) (lf 69823350956087) (lf 8389238813) (lf 3227925))) (node (node (node (lf 79791760605864921497911300) (lf 3195235) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 11611185293) (lf 1646665) (lf 66527500754985)) (node (node (lf 46730922074117) (lf 1474612) (lf 46730922074117) (lf 46730922074117)) (lf 12550824083) (lf 53331750412361) (lf 1908913)) (node (node (lf 4093878293) (lf 136353669906516) (lf 4093878293) (lf 4093878293)) (lf 8254890043) (lf 119311441764505) (lf 8389615725)) (node (lf 56628003282983) (lf 1144019871287689390) (lf 12913288357382577635406) (lf 3326245)))) (node (node (node (node (lf 2508919334607006007301) (lf 3277117) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 1035927981531652230) (lf 55531042086981) (lf 15504023779)) (node (node (lf 95118293082253) (lf 3252619) (lf 95118293082253) (lf 95118293082253)) (lf 11745419407) (lf 647245) (lf 136904835899593)) (node (node (lf 99516339626117) (lf 126455112319016) (lf 99516339626117) (lf 99516339626117)) (lf 9002857884217955877012) (lf 1728595) (lf 2056403)) (node (node (lf 10625612834976674545680) (lf 139654620758136) (lf 10625612834976674545680) (lf 10625612834976674545680)) (lf 68723839311925) (lf 9150593986187843141784) (lf 2089209))) (node (node (node (lf 315272865576452103) (lf 3227975) (lf 315272865576452103) (lf 315272865576452103)) (lf 128104984289445) (lf 1026932878649892996) (lf 9003074085041039229092)) (node (node (lf 7674566190327676371080) (lf 92369177608216) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 11879702697) (lf 15906513101) (lf 139104127590605)) (node (node (lf 963870385950048390) (lf 117659958689846) (lf 963870385950048390) (lf 963870385950048390)) (lf 9076626847213796245654) (lf 5704933397) (lf 17114800375)) (node (lf 1351717) (lf 103915996946589) (lf 8389353557) (lf 3252619))) (node (node (node (lf 22541666164743) (lf 3342675) (lf 22541666164743) (lf 22541666164743)) (lf 12483674284) (lf 118211393167559) (lf 131407143297191)) (node (node (lf 7748434236364146507923) (lf 100066027552796) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 3691421747) (lf 14027448519) (lf 16040714415)) (node (node (lf 7969822186296669536392) (lf 116561655005256) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 136901614280873) (lf 119311441649815) (lf 8389615675)) (node (lf 125906229469349) (lf 11732417495893935570990) (lf 12839492371139302883356) (lf 3195163))) (node (node (node (lf 92919001325703) (lf 3178857) (lf 92919001325703) (lf 92919001325703)) (lf 8707709976289488437388) (lf 468418346611163204) (lf 57731139051561)) (node (node (lf 46732801122309) (lf 1736788) (lf 46732801122309) (lf 46732801122309)) (lf 29140480991253) (lf 53331750363153) (lf 1007699)) (node (node (lf 103914386137229) (lf 125358687682646) (lf 103914386137229) (lf 103914386137229)) (lf 4501284810151336230938) (lf 136903762043081) (lf 1139548161054703804)) (node (lf 56628540203047) (lf 35738356260897) (lf 140202699612375) (lf 3309863))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xd024d1c44b0aad 0xc8219cc3390e36 0xefc18bc3170e26 0xcf20f1c11f03c6) (w 0x1d743c5434185da 0x269e2908558934b 0x3a4d4c6ff0f15 0x26b604089ab8112)) (q (w 0xc124d7c4c3014d 0xd6418d49b181f2 0x1d2430085649367 0x26de225855c936b) (w 0x1a4dcc0f90289 0x19124ddc05f00ca 0xc9a320c6410e1e 0x74c12b83dd03e6))) (q (q (w 0x1ee43df87ef100e 0x191600387b70f7a 0x26f638d87250cc5 0x6040c3838302dd) (w 0x27063808328937f 0x3a4e1c7070ab1 0x152c01889c5821e 0x1c442a449c78a8e)) (q (w 0xb7c19445498aa2 0xbdc17a83f48aa3 0x42408c800e87eb 0x159c38c856c9393) (w 0x15b62fd845f0acf 0xcd638583350635 0x272e09284310a99 0x1ff24e6c0f10609)))) (q (q (q (w 0x1adc4b947fd9132 0x186c32949cf92f2 0x25342c5894e93a3 0x165c4af49d392b2) (w 0x16344bb49d58b1e 0x23224eac9d512d2 0x275446988c70b16 0x24a42c6892a93ab)) (q (w 0x276608e854a93af 0x22324edc8a3108d 0x6dc481488d9132 0x254c1b1816113bb) (w 0x6dc47d49df9236 0x18ca4efc16113be 0x1adc31e49e18e06 0x25342c6894e93c7))) (q (q (w 0x279e351863c93cb 0x27a648983511271 0x27a41a783631221 0x22fc1a688c493d3) (w 0x15aa4f5c9e91186 0x1bfc3c349ed88ca 0x151a4f8c55713df 0x164c48149f38852)) (q (w 0x1cec4ec49f591fa 0x27de1eb878a93b3 0x1f7a4fcc66f1311 0x27ee43787df9146) (w 0x23ec4fec1a911b1 0x28060eb825e93ff 0x280e46e811d11c9 0xc6a502c11511ed))))) (q (q (q (q (w 0xb1c12f4a078e36 0xd8e1b188f49413 0xa2e147828b064d 0xc1a147c4290a91) (w 0x4744944a0b85be 0x4744bb4a0d92be 0x21c442649339266 0x283e12b84a51016)) (q (w 0x97a06ac0d5001d 0x83c19f4a118dba 0x2856178831a9427 0x27c250bc111001d) (w 0x3a26ac4d509b6 0x75c18b49f188ce 0x95c3e3880c9433 0x286e296854a901b))) (q (q (w 0xce250ec74b0679 0x1c143194a1f841e 0x45408b892a9443 0x1ccc2a5492b9406) (w 0x243c1a889249407 0xd741a489109447 0x12f424d4a239446 0x9c412f4a258932)) (q (w 0x10a40878548944f 0x28ae17a800e9453 0xce2516c3c30635 0xfbc12f4a2f8412) (w 0xc7c393854e9463 0x28ce39d81df085e 0x254a51ac5c711a9 0x240a51bc1ab0352)))) (q (q (q (w 0x14842a14a398356 0x28f60d5815a9477 0xcfa51fc7610f15 0xcfa520c7190e4e) (w 0xb7419f4a438e96 0x291e3838542948b 0xcfa405c80b04ad 0x5ac2db4a2b9456)) (q (w 0x26a42ac4a498a6e 0x4cc097800e9497 0xcfa527c901149b 0x1cd45164a518ea2) (w 0x4b40074a2d85da 0x93252ac13114a7 0x285a52bc6a905aa 0xb7c1824a17824a))) (q (q (w 0x296e0e3830894b3 0x14bc52ec28f0959 0x298650b8a5f8a96 0x3c21481210a91) (w 0x271c2978531095a 0x299636286fa94c7 0x299e08d810b001d 0x152a534c7b112a1)) (q (w 0x29b62968a6b94ce 0x29be460834b1185 0x29bc1aa83611249 0x29c61eb840894df) (w 0x103a539c3d7064d 0x3a53ac29d052a 0x29e60898a77820e 0x190a53dc11302c5)))))) (q (q (q (q (q (w 0x1dc43944a7d885e 0x2a06288849c94ff 0x162c5304a838852 0x3440074a618e5a) (w 0x12944ed8894950b 0x271a544c6d1150f 0x2a2e02984710a5a 0x17ac539870113ed)) (q (w 0x2a3e44f87bc951b 0x8ba548c3c104bd 0xed45484a93838e 0x1c54788489523) (w 0xf643684a8f894a 0x2a5e356877c952b 0xc7254cc3890ee5 0xb7c1814a9b9402))) (q (q (w 0x2a7e44f8848953b 0xc72550c6fd0c61 0x17ac2ab4aa385da 0x2a9e177825e954b) (w 0x1ca235fc6bf0c79 0xc9a554c2f70ed6 0xf1412f4aab85be 0x71c31943b7876e)) (q (w 0x1f163e387c4955b 0x3a3e3c2f101bd 0x2ac608f8aaf821a 0x1e22559c2f30e51) (w 0x43450a4ab58da2 0x2ade179825e942b 0x2aaa55cc5210aad 0x1da43944abb87ae)))) (q (q (q (w 0x2afe39788f6957b 0x23fa560c6b90c79 0x1dbc12f4ac38e5a 0x2b1e1cf840a958b) (w 0x8c2564c5eb0ab9 0x201c12b4acb8cfe 0x1c3de87bf100f 0x1efc3de8006959b)) (q (w 0x2b46395863c959f 0x2b4e038867f0905 0x52256ac34b11ed 0x12f421e4ad780d6) (w 0x2b6e2998a7e95b3 0x227256ec03303d1 0x106449d4adf901a 0x1c44714ae19286))) (q (q (w 0xbb418c4ae391b6 0x2b9e038823295cb 0x97a574c2f1001d 0xefc1d98aeb841a) (w 0x2bbe1e7878895db 0x10f2578c0f91415 0xd2c5514af38982 0x2bd63d888fa9547)) (q (w 0x1ca257bc7010609 0x1e7c4ae4af985ee 0x2bf6382832695f7 0x120a57fc6fd0c5d) (w 0x21242524b0180e2 0x2c0e1d8825e9093 0x2c161df83b304bd 0xc8418d81dd15d1))))) (q (q (q (q (w 0x2ba63cf88f28643 0x2a6e39083851535 0x2c1e3cf87a71341 0x18fa584c25b07e5) (w 0x9d418d4b0b8d6e 0x2c3e07c8306961b 0x2b92588c2dd063d 0x1ef44dd4b138696)) (q (w 0x10442a147bd8f7e 0x66c0c788e08f7f 0x2c56380878a9377 0x1ede3dc87b7000d) (w 0x171c3dcc7a71215 0xc6c0178aae962f 0xbb41a58b051626 0x2c4e3d8895a955f))) (q (q (w 0x2aba58cc5210ab5 0x171c4854aaf842a 0x2c7607081449637 0x2b7a58fc5c911bd) (w 0x1e2c14886d107a6 0x19c0a54b218f0e 0x2c9616f832a9647 0x522565c1c71595)) (q (w 0x11845304b2780ae 0x162c3ac4a6180a6 0x153c013800e9653 0xc74127872705e2) (w 0x285c19081d704e6 0x2cb6298800e9657 0x285c18e872903ba 0xc8454d8b2b154e)))) (q (q (q (w 0x196c3a0820d06be 0x14c50b872f0cba 0x156c383832a8643 0x2a9e3cf87729537) (w 0x14c23884ab0f4e 0x2cbe21d86429657 0x14c4598c00f14ca 0xc2c1888b2b0e52)) (q (w 0x197432f865b0e82 0x97412c87a70e5e 0x11c426f84a7052a 0x2cc2185c05314c2) (w 0x285c18e8b2b85e2 0x1cbc23884df094e 0x2cce0f38a649663 0x1ca42988b35801e))) (q (q (w 0x1cbc23884df094e 0x29841858b31061e 0x19743d38259052a 0x1d04029865b0cbe) (w 0x12ac12e87a7154e 0xc2e0298a6108e2 0x271c3ac835b0795 0x1d0418585750a5a)) (q (w 0x1cbc3d3865b00a6 0x286a185c25d04b2 0x285c397830f8aea 0xbc459a4aa780a6) (w 0x2cc6397831b062e 0x1bea595c30d1655 0x7ac298854d0c76 0x2cac18f8b33001e))))))) (q (q (q (q (q (q (w 0x197c32d8b310eae 0xc8450b872f0cba 0xc2c14a82590f4e 0x2a9c23884df094e) (w 0x2542185c05314c2 0x102c4ae4a618816 0x2cae0388148954f 0xaa45308ac9154d)) (q (w 0x3c0f386c50df6 0x26ec3cb87290a62 0x97c1d883850702 0x129c26f84e7155e) (w 0x15d42c5839108e2 0x2a8c3ac831b04ea 0xc2c10d834b05da 0x1d042218a170642))) (q (q (w 0x197432f865b00a6 0xc2e39787a7117a 0xc2c190cb1711fd 0x26ee1dd831a8617) (w 0x2382530c0f50295 0x1cb402987b1138e 0x2a9c2e78b12954f 0x237a553c52d0aea)) (q (w 0x25244e38aaf8b9e 0x7c45538abb0a5a 0x1e9c2ba872d00a6 0x2aec53449c78642) (w 0x110c0f889c71592 0x11c42c58a62938f 0x23e2531c72d00a6 0x27c06149c7938e)))) (q (q (q (w 0x11942ba8a8a94d3 0x1e7c4a54a8b94c6 0x1cb45454aa7938e 0x1e7c54d89869517) (w 0x7c42218a8b08d6 0x2aee55389c70642 0x273455d89c715d1 0x22f455382df073e)) (q (w 0x271c57d89c7160e 0xb7419e49c78f62 0x2aee16880c2954f 0x52a57dc43b0a91) (w 0x173c46d8b0780e2 0x23f4545854b01c2 0x119423585750a5a 0x271c10883210e5a))) (q (q (w 0x2bd43dc88bd0336 0x10bc52d88ea9627 0x162c2a5854701c2 0x14c531847111b6) (w 0x296e38f839f0e5a 0x2bd4531c19b0289 0x61446c4b31917a 0x61405d81829667)) (q (w 0xe341c282db15c6 0x1e7c37d877304b6 0xfec3be86ad0292 0x23d205dc75b0336) (w 0x2ea16dc8fd00e2 0x118459880e1073e 0x196c52d84ab09be 0x84419087a70cbe))))) (q (q (q (q (w 0x1ee445e89c7042a 0x1bea05dcb1315ea 0xe7c20582a9152e 0x137c486875d0336) (w 0x1ee432d865f117a 0x2b8e0388aca94b7 0x248a52dc79f14b5 0x1ca2598c9190bd6)) (q (w 0x23da59ac53105ea 0x296e57a830b14b6 0x2cde49c82111225 0x2ce654585cf11b9) (w 0x1e9c2388b13126a 0x14c1908a5b0616 0x249454d892c9627 0xc2c22181f1138e))) (q (q (w 0x2ce2496cb1308ca 0xc2e1908a5b0616 0x1ca428f8aa515d1 0x2a2c2e780bb11ce) (w 0xcbc232865d0886 0x162c3ac8a5b125a 0x1cb432d87411626 0x2ee3dc830b0642)) (q (w 0x1ad2185c5c911e1 0x21405f4321910e 0x24b60b483f68cbb 0x1d624e3c7a712f1) (w 0xc1252dc58f0e5a 0x171c5614a8b81fa 0x23ea574c7b91587 0xd961b288f913ee)))) (q (q (q (w 0x23fa56fcadf0da1 0x1d041aa8b1394b6 0x2c4a59cc0bb0cb6 0xd9c52d436586ca) (w 0x1d0459c83649627 0x1ee43ae80bb0cb6 0x14b42b44365962e 0x163c53689008cb7)) (q (w 0x17ac47f80bb00a6 0x2ee5748b1706ca 0xd961c6838b0e51 0x24321c5c5c711fd) (w 0x276c43740bb8176 0x276e2fb838d894a 0x1972536c29f0179 0xe0c1e3465d813a))) (q (q (w 0x2ce6049816295d3 0x238259dc2b50815 0x1e7c05d4b3d8756 0xd8439787588177) (w 0x2c0e1dc8b02967f 0x23925a0c2750795 0x96c1e64b438b9e 0x10442a443c98792)) (q (w 0x2ec3d78990879b 0x2d1e296854c968b 0x2d261d2818d0815 0x18c25a2c79f1689) (w 0x2d361838b4b8e0a 0x1d62594c72d1651 0x1d625a7c72d0aea 0x1c0c3294b518d4a)))))) (q (q (q (q (q (w 0x96c1fb4b538ab6 0x187c3334b5584b2 0x97a5abc7410d0e 0x4f21f4c3e907d6) (w 0x97a5acc00b0012 0x14d42b54b5b8dc6 0x150a5aec751026e 0x3a4f0c41913c2)) (q (w 0x228c4194b5f826e 0x144029833e9067 0x1b243658a0e96c3 0x2d96381865696c7) (w 0x198a5b3c5170939 0x1140b04b698c3e 0x58c012831c96d7 0x4c410e4b6d8232))) (q (q (w 0x2dbe19d833d052a 0x26925b8c08914f5 0x8c0ae4b73879e 0x1cac3ac4b7582c2) (w 0xc6c1c08b4096ef 0x45418b4b41863a 0x2dee10a833a96f3 0xcea5becb650ab5)) (q (w 0x196a5bfc74b07da 0x9418b4b818ae2 0x1b1c3304b838046 0x1a0433b8966970b) (w 0x2e262be8160970f 0x289a5c5c44b0ab5 0x11c3334a27852e 0x2e3e08e854c971b)))) (q (q (q (w 0x2e4638787250631 0x2e4e38787250639 0x159a3e2c7c5000d 0x1d343334b958bf2) (w 0x2e6630f8685172f 0xcfa5cdc06f090d 0x112c32c4b9d8432 0x2e861c083f6973f)) (q (w 0xc72518c3f11461 0xcfa5d1c73903ce 0x2e961768341053a 0x2dea5d3c61b0ca9) (w 0x1d3c1a04b7b8e9e 0xd045d28ba09753 0x2c36586831c9757 0x2eb60058009027d))) (q (q (w 0xd025d7c3850e51 0xac0c34bb19462 0x2ed630d86569767 0x1d6c3bf4bb78896) (w 0xbb45d5831a9773 0x2ec63a58bb09757 0x126a5ddc42f03d5 0x18f25dec5170d1e)) (q (w 0x2e125dfc6b90856 0x187c3304b858886 0x2f0e013854c9783 0x2ef25e2c75d0f11) (w 0xe9446f4bbd88d2 0xe944714bc79292 0x2a7c41a4bc992d6 0x7aa54fc425094a))))) (q (q (q (q (w 0x26ba5e5c02b04ee 0x15e42b649af805a 0x2a8e3978aa28adb 0xcd25a7c743169d) (w 0x1cdc53e43358e36 0x19760d3865c94fb 0x2e3a597c737165d 0x19c45db4b8f8e76)) (q (w 0x13562f884d4976f 0x1a3e1c7c3000d 0x1f0400347bb8f76 0x1f064018256800f) (w 0x95a401c80504ad 0x205c17542579012 0x202640c82ea900b 0x1292175c81b05d5))) (q (q (w 0x211c2524817908a 0x206e42584a49033 0x1292422c84d0949 0x216c29544a5909e) (w 0x212e42e852a908f 0x14aa426c85f0a55 0x21e430e452b90b2 0x216643e861c909f)) (q (w 0x187242dc8770c39 0x21d430e485d90f6 0x1d9645287648c3b 0x21b23e8c8a10fa1) (w 0x2284449485f9142 0x1f0645087c090db 0x14aa40bc8a1102d 0x228430e452b9142)))) (q (q (q (w 0x1f5645187d48c3b 0x218a3f8c8a30fe1 0x228c44448639146 0x1eee45187ba90eb) (w 0x2062401c8a31005 0x228c42d48199146 0x1f5e44f87d690b7 0x1fea3f9c89f0fe5)) (q (w 0x227c41a47fb913e 0x20fe44f883e906b 0x201243bc89f1105 0x227c4234805913e) (w 0x213e44f884e908f 0x214a41bc899106d 0x226400348539132 0x95e44c8256800f))) (q (q (w 0x1f6a40dc8991035 0x21c43f047db90e2 0x1fae43887ea8fc3 0x210241cc8711071) (w 0x21c442a484190e2 0x21a6438886890ab 0x21123e1c8710f85 0x20bc416484590e2)) (q (w 0x1fde41787f6905b 0x20023f1c82f0fc5 0x20bc3e64801905e 0x1f7641787dc8f9b) (w 0x1fb2411c82f1045 0x20bc40a47ed905e 0x20be0e38b4c902b 0xc0a438c1c70c69)))))))) (q (q (q (q (q (q (q (w 0x2ef243cc1c71442 0x10c4007487b8102 0xe741cf88f090fb 0x1a0433e89649107) (w 0xb8c1708acc9113 0xc2418281c51127 0x1a6c217849c9133 0x2c3401281ea913f)) (q (w 0x10cc24e48a1863a 0x199a451c69b0a2e 0x288610888a58e9e 0x18fc17786bb0795) (w 0x1ce45c98317063a 0xc6a5a6c69d03be 0x1c843b78b0d0796 0x28765188a1c979b))) (q (q (w 0x3a5e7c39d0815 0x1aa424d4bd18236 0x12e45074bd38a2e 0x18c431982670973) (w 0x149c2268ace97ab 0x3a5ebc5590aba 0x77418e4bd98262 0x2f7639a82ed17b7)) (q (w 0x2f7e4b6867b1331 0x2f86482867b11f9 0x27625e6c70d1799 0x8443314be3965a) (w 0x1d2c34e861f0daa 0x2f9e208854e97cb 0x2fa614b82a30179 0x61a5f5c02f0631)))) (q (q (q (w 0x2fbe18b8bed9796 0x18ca5a5cb4b0651 0x291c1824bf1837e 0x7dc0fe8acc948f) (w 0xb34160825e97e7 0x2fd61e7840e859b 0xcb251fc5e7147d 0x52a5fbc1470452)) (q (w 0x7ec5d34bf981de 0x2ff61728acc97f7 0x5125ffc7850c29 0xb9c1944c0181ce) (w 0x30160f988069807 0xf92603c34511f1 0x24321f0c3e104aa 0x2b921f2c8f907da))) (q (q (w 0x1c1c19443ed868a 0x302e12b881e9813 0x1c3ec4c0d875e 0x303e13881ea8fb3) (w 0x108a608c4c30151 0x304e31786310392 0x38c0a24c158dfa 0x5243de8806982f)) (q (w 0xe8420483d107aa 0x195a60bcc170816 0x48c2a54c1983f6 0x26d260ec7351837) (w 0x4942a549b588be 0x308607187c2983f 0x121a611c701064d 0xcaa612c0710832))))) (q (q (q (q (w 0x7e45fe4c2783f2 0x2fdc196832901ee 0x1e7447d4bf79806 0x63c46c4bfd921a) (w 0x30ae1a2833c9853 0x51a616c1ad1151 0x72419582e7020a 0x3a617c7d70462)) (q (w 0x39c5674c318272 0x95c4144c3381ee 0x30de1b98c3587c6 0x130e261802d087d) (w 0x1cec09181870a9e 0x30ee2b9854a9873 0x23844a68c3d8246 0x108a61fc52d0e76))) (q (q (w 0x310611a863500ca 0x272a621c7c30fe9 0x4e45af49cb8e76 0x20441ed8802988b) (w 0x2fde13382b917ee 0x311e14282870f11 0x312614282870f19 0x66c625c7ab11f5)) (q (w 0x52a627c90b189b 0x20644284c5181c2 0xc7c176836c98a7 0x17c0a44c55862e) (w 0x316607988d898af 0x204262dcc530a05 0x317615c86b510ea 0x23f262fc267096a)))) (q (q (q (w 0x205c1904c618832 0x318e03282308643 0x8c2190c2670641 0x308c6234c65837e) (w 0x1e1a611c2850506 0x2f5437e861b0da2 0x225415c825304c6 0x203a633c8191022)) (q (w 0x31ae15c8c698f82 0xc9a636c01b0c69 0x11942b24c6f87b6 0x99c35a4c718e9a) (w 0x31d622f84ac98e7 0x20ea637c2e518dd 0x31de00d84230f8a 0x31e617683450635))) (q (q (w 0xcaa63dc7991219 0x52a63ec1490452 0x6fc5884c7f8036 0x32063cc896c9623) (w 0x195a641c79912b9 0x20542524c858e0a 0xeec603840e990f 0x30a447d83e5180f)) (q (w 0xcb2644c19b0312 0x1c22645c2850506 0xa141934c8d86ea 0x324630d8708991f) (w 0x412313c6270e11 0xa0c5d347d98fb2 0x3dc0a54c93850e 0x186c3184c9580ca)))))) (q (q (q (q (q (w 0x326626b8652992f 0x19463f4c9b89a2 0x3276115814898ff 0x327e1de83bb11e1) (w 0x328639a83bd18f1 0x242a651cacf1025 0xf8c5a54ca58f56 0xae4129826704c6)) (q (w 0x209e64588271026 0x8ac3828c5f0c61 0x2d2e0a48c7d1916 0x2e5a653c4b10845) (w 0x18ba5cbc68f08ca 0x1c41184ca98c36 0x7246364cab840e 0x1edc64e8c6298db))) (q (q (w 0xef45724c63910e 0x140a656c3450e6a 0x24e2657c4a30942 0x18d2658c9490f56) (w 0x177a659c4b70976 0x219c65ac0e701c6 0x32de424881b159e 0x94c65cc3df0f11)) (q (w 0x226c62382b90da2 0x211437e8829102a 0x325c318881b094a 0x183c64e8cb30642) (w 0x183c56b85ed0b46 0x1694066852a9977 0x39c3db40cd8a7e 0x136c26985df007e)))) (q (q (q (w 0x186c368849f0946 0x21b40a380cd0e12 0x136e1a288fa807f 0x1e2c3c38379007d) (w 0x2044407876310c6 0x88c0e482b918d6 0xfe62482630456 0xcea29fc26718b9)) (q (w 0x136e176875109b6 0x20441bd80cf0f75 0x59a431c2b918d6 0x1eec21180cf0b72) (w 0xf7c41287df1066 0x17c0a1886304a6 0x7c4118807100ca 0x1c0c3c583cf09b6))) (q (q (w 0x18c431a87050dfa 0x66401f8cb30a7e 0x329a01fcc49031e 0x16e441988011956) (w 0x1b446338895113a 0x1bf463f8787099e 0x315c64b86310c6a 0x12cc6248c5f193a)) (q (w 0x14b461d44db8c2a 0xfc56b84da90c7 0x31f201fccb11976 0x32cc19086310e0a) (w 0x183c2d185ed193a 0x15045fb862e89b7 0x51c1958c2f0e0a 0xae440982230456))))) (q (q (q (q (w 0x11742424bf784c6 0x226c41988410846 0x108a617c6d1112a 0x177c2428867106e) (w 0x150461784a309a6 0x8a40fc814718da 0x1c1437e87870656 0x14fc64b86310c6a)) (q (w 0x6643098bf71966 0x18ba29fcc23031e 0x2d2a5fbcc130a82 0x136c29f861515ae) (w 0xc8201fc2f9007e 0x66c64e44db8976 0xf4c44a8ab48a7f 0x325c37e8a0f1032))) (q (q (w 0x14fc55accb30c62 0xaac2d185ed09b6 0x22425a5c03f0562 0x412609cc73101a) (w 0x28fa082c5b90b7a 0x136e60984db07a6 0x18c464b86fd1641 0x304c31844db89b6)) (q (w 0x1e343c383d30dfa 0x14fc25984db099e 0xaac0cd8b4b0c2a 0x1e2a01fc03f0562) (w 0x276a26dc3d30ec6 0x150463b4b4b8b46 0x31ac172832a9827 0x256c3d189a0985f)))) (q (q (q (w 0x8a40a34c3b97fa 0x30fc4a74c5d8656 0xd1464f8316987f 0x31fe25d862e98bf) (w 0x38c41a88650bbd 0x21962a08c130846 0xb9c0388c130c65 0x31f40a481450e0a)) (q (w 0x30ea609ccb318ae 0x11943304c7d807e 0x1f540828818994f 0x153a082c50310a2) (w 0x14fc63e47d58a5a 0x2d2e6598b4a8a7f 0x21d42118c730c69 0x140c07388511066))) (q (q (w 0x32cc5a58615020a 0x5240328071028a 0x318c4348cb4820b 0x219431a8c73111e) (w 0x19411481050946 0x315c0a4814500e2 0x325c10341059966 0x2d2e1c884068453)) (q (w 0xbe40cd82b50209 0xfe63e803f0a7e 0x30fa082c3d1100d 0x1c4242453f980e) (w 0x319c269853f180f 0x30a44d28787079e 0x6240cc86130c1e 0x16ec2e585c70552))))))) (q (q (q (q (q (q (w 0x14fe3ae8c470b9e 0x1e1a61fc6b10c69 0x318e2f68615099e 0x319e35882650ef9) (w 0x14fc63583db1349 0x1d7462381990c1e 0x203c56b82b88a7f 0x172c29f8c63102e)) (q (w 0x1d746338c470b76 0x31f61e984068a7f 0x327455a8a0f0ef6 0x172c29f819b18c6) (w 0x1d746338c470b76 0x1cec2968c3c8a7f 0x32246458c2e956b 0x98c29f82a90332))) (q (q (w 0x1ddc3134c2f8446 0x2bfe57f877c8c4f 0x1212615c2ed1855 0x30bc0a44c3d89ee) (w 0x66c0a44c2f8456 0x30be1158c2f193b 0x2362655c033001d 0x23f447f8ab5956a)) (q (w 0x1c42e385cf196b 0x32ee01f819b0292 0x52465ec0711969 0x32261548c89197f) (w 0x319a660c4ff090d 0x116a633c6b11542 0x1df426e8625090e 0x30dc05586cf0e12)))) (q (q (q (w 0x3340a181f903f6 0xca440c87d110da 0x20444078c5d0656 0xae441f875f05ca) (w 0x319c645882718d6 0x304c0cc86130c1e 0x14fc6178cbb1912 0x171c2e585bb0b9e)) (q (w 0x8c201fc905007e 0x318c1f340ab8032 0xdcc5078803104a 0x1e5a066c40b0812) (w 0x32f4119445b8daa 0xe8c20480cd0512 0x16ec2e787790816 0x8a2066c40b0b96))) (q (q (w 0x70c137822f18ae 0x209441488030ffa 0x1c460a8c628453 0x17340a488450d6a) (w 0x20c444383af0b7a 0xf9c3e0880b103a 0x102420583730452 0x81c400883a8453)) (q (w 0x315c5958c971882 0x70c137822f1966 0x8d2114c40b0452 0x185229fc1c900ca) (w 0x1852367c5a3195e 0x177c24f84b30bee 0x217c42988690d9e 0xebc40e881f1042))))) (q (q (q (q (w 0x14b42b989ec8bef 0x17dc0bb81448fa3 0xa24119807100d6 0xdcc17c825107b2) (w 0x334114840b0812 0x89419540cd85f2 0x20c43e18c4105ce 0x1c429f87c11016)) (q (w 0x8a62e5877b0746 0x51442886cf10c9 0x18d46598c411066 0x315c29f81c304de) (w 0x1b3c60b85f68d9f 0xf5c038806b0452 0x33462b814907aa 0x102c204837305f2))) (q (q (w 0x18d42a08144819b 0x207c1d781c304de 0x17246008c57000e 0xdcc29f80cd0b8e) (w 0xfc17c840b0812 0x3362e78cbe807f 0x2692114c7511855 0x329447d45f78bc6)) (q (w 0x33601f80cd0d9f 0x13dc3568bf70289 0x1d6c37e86150efe 0x21244188c630bda) (w 0x2b3c3db83c31876 0x315c4ad88e10e6a 0xb0e161825e8ffb 0x32546008ca50ff9)))) (q (q (q (w 0x171c2e285c90b72 0x153a01fc03f019a 0x23fc066c52d0246 0x30a465a84870822) (w 0x1ff60c78613197a 0xfc3fe873b11fd 0x203e5f68c548ffb 0x313a40ec19b11f5)) (q (w 0xfe01f87fd0b8e 0x1e223fec8970da1 0x1864319481f8ec6 0x209e162825e9043) (w 0x23ca419c7a31219 0x1b1c57748538f46 0xfe01f890490bf 0x2196422888f0d65))) (q (q (w 0x2412436c89d0da1 0xfe01f8aef8cfa 0x2fb634786d50cc5 0x202a5fbc39718f9) (w 0x3152600c2ab0562 0x1022609c1230786 0x8543314c1587b2 0xfc4804c178db2)) (q (w 0x20a41f3403f9212 0x20a61ea840887cf 0x15aa614c71d0f2d 0x30be3a884670272) (w 0x12b428884290929 0x15942b585ff0086 0x119c2968749136a 0x313e1d0880a9883)))))) (q (q (q (q (q (w 0x283a62ec3d307b2 0x1dac3bf4c7d89b6 0x322630d86328ed7 0x1cec1dd812318f1) (w 0x32d60fd8230995f 0x31c62b9852d18e1 0x15ba65dc6c70f0d 0x1b5c2564cbd8276)) (q (w 0x330e232849a997f 0x12b2662c8411015 0xb6a663c5070a22 0x4442a542db8442) (w 0x332e1eb89a49993 0x522666c6d90cd1 0x70c61f42db85b6 0x333e0fa8232987f))) (q (q (w 0x33462f685e71089 0xaac4144cd38f16 0x17b42f388489053 0x335e27b861499ab) (w 0x243266cc2e5064d 0x15d42a34cdb8f3e 0x31442a54cdd8a5a 0x3386274879699bf)) (q (w 0x2522161c2cf0585 0x1ec440e42cf8b8e 0xe2a671c2db007e 0x2ad63d3890b156a) (w 0x2ad43d385cf1215 0xb1616280c2956b 0xfe01f8ab519c5 0x126a55ac4650acd)))) (q (q (q (w 0x110424c4ce380fa 0xa8410d4ce5944a 0x126a150c6670cc2 0x124a673c07d0a36) (w 0x1532674c49b004e 0x2fac18d4ceb8222 0x33b60fd822e97d7 0x159a677c0430929)) (q (w 0x3a678c4670272 0x1d743c34cf38a6a 0x33de050818699eb 0xc6a01fc03f1201) (w 0xc7a67cc123160a 0xada5e5cbcb0e4e 0x1b46604c87990e 0x11fc26886149983))) (q (q (w 0x324c2044cfb89ee 0x33fe2238c9899fb 0x340620a86af0c5d 0x185267fc61b19fd) (w 0xf422b4c9b9936 0xf540ff83269a07 0x341e100832a9a0b 0x342e4058d098f86)) (q (w 0x343626784cb0ca5 0x1b4c5d34c9b9936 0x344644a86d29a1f 0x344e06280210185) (w 0x102a68ac6d50df5 0x82419d4d178566 0x346e2ff85649a33 0x198a0e8c26b03a1))))) (q (q (q (q (w 0x1cfc3c08661168a 0x2d161cf877c8e7f 0x1aca3c8c7911531 0x34763e08a99910e) (w 0x347e0cc84ff0c29 0x11d2690c3d7080d 0x1cb42a64d2389ce 0x349e2f185569a4b)) (q (w 0x5725cec74f1739 0x11c2394d29826a 0x34ae2b4856b0bf6 0x57a5c6c0451719) (w 0x18ba696c33f008a 0x4d42b44d2f8d5a 0x34ce04281629a63 0x34d609a8a410ad5))) (q (q (w 0x15a469bc4e708e5 0x14d469dc56b1a73 0x19d448f4d3d8e86 0x18e40f54d3f922a) (w 0x10c0b14d418066 0x10c45dd4d4382ba 0x1edc41884249777 0x351e58681ea9a8b)) (q (w 0x14bc2a74d49863a 0x353639d831a9a97 0x18fa5b2cb651345 0x198a6a7c6bb03ca) (w 0x18fa6a8c6610176 0x2140ac4d538c3e 0x14b42b54d558226 0x2eee5dd85489aaf)))) (q (q (q (w 0x8726acc21916ad 0x187c6a84d5b809e 0x21226aec7410d0e 0x135426e4d5f97ae) (w 0x1376296854689ab 0x358634f857f0eb1 0x2eea6b1c4190c65 0x15c450d4bbb8b0a)) (q (w 0x2eee5dd831c9acb 0x1ca26b3c1391aad 0x35ae3958d698c3e 0x35b62a380310a95) (w 0xc5c18d82f11955 0x35c607881449adf 0x35bc2a74d73831e 0x35de2c489d89aeb))) (q (q (w 0x35e609084310a91 0x198222dc74708b5 0x1d1c3708d7b88c2 0xd740ef83169afb) (w 0x36060ef82469aff 0x7a26c1c74d0ad5 0x1d344f64d8584f2 0x77c1ab831693db)) (q (w 0x3626217854c9b0f 0x33a6232851719d1 0x29f26c5c7330efd 0x10bc3204d8d8c3e) (w 0x61c010815a9b1f 0x139c2b540218226 0xad42044d918ad2 0x365616f87089b27))))))))) (q (q (q (q (q (q (q (q (w 0x365e2b280510ad1 0x12b26ccc46d0acd 0x15ac2b384e10a66 0x1d0c2bf849b144a) (w 0x15aa6cdc045009e 0x1b5439f4d9d809e 0x2a360fd8a8c8e7f 0x15226cfc5eb1995)) (q (w 0xc126d0c30501c2 0x1cdc6c44da3873a 0x369639989f29b13 0x152a6d3c52d0ae6) (w 0xeac1824da9822e 0x36b6283849c9b57 0x152a6d7c4671449 0x6342034db18b6a))) (q (q (w 0x36ae16f8daa9b67 0x15226dac0e11475 0x36e608e8db7885e 0x424178853501bd) (w 0x14c42a54dbb825e 0x17ec0998d989b7b 0x36fe2988d889b33 0x19a26e0c61f0c85)) (q (w 0xca26e1c74d08ca 0x1d743844dc587ae 0x372634a87589b8f 0x199a6e5c53513d9) (w 0x11943a182a11b36 0x373630f8d9b8d26 0x31a450c0931141 0x374628a8dcf8142)))) (q (q (q (w 0x124a4e6c2df1399 0x118424d4dd3885e 0x375e0ca84069bab 0x159c04084e10929) (w 0x16346dc44958266 0x4742bb8a1a9b73 0x137621784dc9437 0x15a26ecc35516ed)) (q (w 0x1c8c31e4ddb8a66 0x190c6c2863c9bbb 0x36fa6c2c7110e46 0x2040b04dbf8216) (w 0x34b26f0c1311bbf 0x1aec3204d2d8262 0x37963a883429bc7 0xcfa6f3c28d0da5))) (q (q (w 0x1cec18e4de98422 0x11c69a4deb823a 0x18126f6c751008a 0xd5452d4def8952) (w 0x1d4432d4df18e8a 0x37ce374863e8cb7 0x37d617687390639 0x37de2c9809302c1)) (q (w 0x81a450c8a102bd 0x5ac06f4df98ff6 0x1aec31f4dfb8a6e 0x37fe1a3831a9bfb) (w 0x38061a381df1be9 0xcaa701c39f080d 0x11bc6794e059386 0x33ce3a685670ad2))))) (q (q (q (q (w 0x1d4434c85831bb1 0x77c17783189c0f 0x282615d8a089c13 0x382e10682bf0499) (w 0x1982706c74f0675 0x1d342384e0f8e8e 0x1292708c6630cca 0x1f42709c4bb0b46)) (q (w 0x1d3c55947d18e9a 0x1b543a386689567 0xf6c1ee8a0e9c2b 0x38661e188e09c2f) (w 0x194c32b828d0405 0x387630f8a209c37 0xbb41a581230639 0x6744544e1f8e5a))) (q (q (w 0x388e0cd88bc9c43 0x389612f83b70ed5 0x389e07680ff0f89 0x38a629881110f8d) (w 0x384a715c9c30651 0xc143be80190f8a 0x224c1824e2d8606 0x137639b84dc9127)) (q (w 0x346e3a485331a35 0x38be049858d02c5 0x5640ae808f0b31 0x4d42be85669c63) (w 0x38763458e1c9c67 0x12ec313826b1a39 0x309c0e94e358efa 0x202c40387c30fe6)))) (q (q (q (w 0x96412e83c69c6f 0xcac01e855a878f 0xf5c2f58a4a9c73 0x38ee2908b8a9497) (w 0x38f639d811d0a9d 0x2f6e39d812517b5 0x38ca509c1391425 0x8545b44e3f8bfa)) (q (w 0x39062328b9896d3 0x52a721c9ef0ab1 0x37b40b04e4580d6 0x3926393831c9c8f) (w 0x392e29685731b11 0x212a653c61f194d 0x1c6c6f54e4d9036 0x17ac3c34e4f94b6))) (q (q (w 0x1acc3be4e518eba 0x33361068ccc9ca7 0xd5c39c83b11c11 0x382654386d28763) (w 0x395633184e908e1 0x395e098807f02b1 0x396639b842f0a9d 0x296a72ace551441)) (q (w 0x1d6272dc7410d1a 0x2ce272ec74506a6 0x17ac4db4b398b26 0x398607083cc9cbf) (w 0x177a6ecc7451bb1 0x1bfc5524e638966 0x2da2732cc630996 0x1a3439f4b698e9e)))))) (q (q (q (q (q (w 0x372e0978dca8e7f 0x152a733c58113d9 0x39a629687330ae2 0x152a735c7370985) (w 0x103419c4e6d8e6e 0x1cb41874e6f82c2 0x13762b984dc861f 0x286a6dfc58d1b7d)) (q (w 0x16046e54a1b8e76 0x2f761a38bdc9b97 0x33243dc59310f5 0x19bc5da40cd8e76) (w 0x35463a08d50976b 0x359a6b5c7411ad5 0x1cec60f4d678ea2 0x284e3a88a12983f))) (q (q (w 0x393a705c6911c15 0x1a446664e4f86c2 0x395e1a88e56999b 0x325a3b3c7671799) (w 0x1cec6644bcd8cde 0x34d63a88d349993 0x309269ec00d1a79 0x15cc6204c258cfe)) (q (w 0x33e639d8cf89883 0x364a6bac73b1ae9 0x98c6334e71832e 0x2eee5868bba98cf) (w 0x180e30184ab0c0d 0x181e33287170cd1 0x3322332c67317f5 0x1cec5dd46698a62)))) (q (q (q (w 0x12640188ce49777 0x19dc33e899297f7 0x39ce0e38a0a9993 0x39d62dc85c50949) (w 0x3082556c61b1559 0x2e1c69f40ef81de 0x34fe0fd8b249843 0x1b4a73bcc93045d)) (q (w 0x73c1834e79912e 0x7f402f82309cf7 0x39fe0fd832a9cfb 0x156a740c071028d) (w 0x3a162258e838a4e 0xa1c1428afd0ca9 0x3a1e225865295fb 0x147c5f34e898c36))) (q (q (w 0x1ca25f3c55708fe 0x83c1254e8b8e96 0x240954e8d80fe 0x1144547412b801a) (w 0x206443785f49d1f 0x122e245854a9d23 0x1292749ca170a9e 0xcaa74ac7c50b7e)) (q (w 0x1f4c0804e9785ce 0x98c0ea4e998f6e 0x34ce08c8d329d37 0x3a76097810902b9) (w 0x47439d8d471bd5 0x16240db81629a8f 0x3a8616a82449d3f 0x2404751c5eb1219))))) (q (q (q (q (w 0x3a9e2e788d89d4b 0x2362754c5cf11c5 0x19aa0c9c8a90326 0x20ba5adc74716b6) (w 0x16a44254eab81f2 0x212e1768dfe8b53 0x159a6ffc1971a2d 0x159a756c04f00a6)) (q (w 0x1e1a757c043008e 0x1e22758c7610bde 0x210c22c4eb39382 0x17bc2f88a0e9d6b) (w 0x3ae633d847e9d6f 0x153a4d8c2e11361 0x185275dc70f0e46 0x13dc5074ebd8966))) (q (q (w 0x39763508e5c9d7f 0x1ffe3e187ff0409 0x3b064a1866f1289 0x398c761c81b10cd) (w 0x25fc6c689809cc7 0x1a246534d8d92c2 0x316c1598a0e994f 0x3b1e4de833e9d8b)) (q (w 0x187c108868b0cc5 0x1bec27880c09d93 0x1bea278c6bd04ee 0x9c437d46bd8dce) (w 0x1edc3e44ecb84f2 0x74a767c0771d9b 0x1fec1014c439886 0x17ac3c64ed1900e)))) (q (q (q (w 0x102c1e88c009da7 0x111423f4ed5880e 0x1c1432a4ed789ee 0x15a276dc32b1db3) (w 0x3b7629a8751026e 0x3b7e1268025048d 0x2e92770caeb0c0d 0x3abc0ad4ee38692)) (q (w 0xd3c19e4ee58266 0x3b9e3938719026a 0x176232dc1350cb5 0x310a774c81710c2) (w 0x310e18183050032 0x3bae2f884450aad 0xc0a1f3c25707cd 0xd1c5724eed8396))) (q (q (w 0x84c23786669ddf 0x17944244ef18e9a 0xa1c3684ef38bd2 0x4641a48ba29deb) (w 0x3be651887969def 0x2a3a545c39d1515 0x1d3c6f44efb8826 0x3bf62c685489bd3)) (q (w 0x2f6a77fc4310236 0x1d3c7644bdb868e 0x3c0675289a49d93 0x198a781c04708e1) (w 0x71c11a4f058d0a 0x35bc3938b8e9e0f 0x1cec08e8d430636 0x212441f84589adf))))))) (q (q (q (q (q (q (w 0x3c2e09a833e9e13 0x3c360b080d102c5 0x3582787c1fb1555 0x8ca6b0c7430e56) (w 0x356c19e4f1183f6 0x1e141964d5b8676 0x3a7e08d8e9e9e27 0x181a78ac11b02c5)) (q (w 0x1f1475a4f178886 0x3c66221855c9d6b 0x2b7631f8add0c79 0x34a25b5c04f16d5) (w 0x42c0af4d29869e 0x4d40b04f1b825e 0xc4069800e9e3b 0xbb41a48d469e3f))) (q (q (w 0x3c8658a83269a8f 0xcea791cc090ab5 0x9bc3184f2585da 0xe6c4064f2784d2) (w 0x1c4c19d4f298726 0x3cb6047849a9e57 0x3cbe17082e317e5 0x29ca798c19b0811)) (q (w 0x3cb2799c1fb190a 0x112c5b24f2d8b02 0x3b36766807496cb 0x102a5bec45516f9) (w 0x1fcc4034f3584d2 0x7ec64283269e6f 0x3ce60fd832c990b 0x3cee385871b0631)))) (q (q (q (w 0xcb279ec0710469 0x367279fc1fb07ae 0x14c2394d9d80a6 0x3d0e3ae877c9e83) (w 0x3d162f583d70f19 0x3a1a7a3c5bb16c5 0x572743c9a30e06 0x71c1814f49822e)) (q (w 0x3d3602684729e97 0x342a7a7c4190a85 0x7a2685c0f501ca 0xf3c51f4f51805e) (w 0x18cc0e8862e9ea7 0x3d560728a8e83a3 0x31aa7abc2e10605 0x1b243c34c6f98de))) (q (q (w 0x10645234f598bda 0x17bc2ab4f5b81f2 0x14127aec44b0a4a 0x3e41844c5398a6) (w 0x3d8607381469ebf 0x3d8e0e484210c65 0x3d960fe84551769 0x328a431c73310c5)) (q (w 0x328e15b806700c2 0x121a7b3c3d3103d 0x146430b4f6980e2 0x201c0fc8ace8a33) (w 0x3db62938ace9ed7 0x3dbe3af83990ef9 0x11c27b8c3470681 0x104451d4f7380a2))))) (q (q (q (q (w 0x3dde0cd8e029eeb 0x3de601c80371535 0x1fe21bdc37b02cd 0x202a7bdc2051006) (w 0x15227bec3d907a6 0x134c2524f7f804e 0x2bee0908afa9f03 0x2f4a7c1c1f10659)) (q (w 0x1bf432a4f858126 0x2d960fd8b649f0f 0x2aaa37ac6f50189 0x2df27c4c4050446) (w 0xa4432a4f8b8402 0x46c0af4f8d8512 0x3e46013843c9f1f 0x364a7a4c1a91e91))) (q (q (w 0x1cc431f4d93833a 0x3e5607f8ace9f27 0x8ca7cbc05f028d 0x116401c8f99807a) (w 0x317662e840a9f37 0x3e7600981c90469 0x7527cfcf090ab5 0x8cc11781431e6a)) (q (w 0x1f1422a855a9e6b 0x3e8e22a8b189f43 0xbac1bc83750809 0x107c709862e9f4b) (w 0x156c26885ab1092 0x3e943848521134e 0x14847d087c3159e 0x186c7d180e701ee)))) (q (q (q (w 0x107e20f8c7e9f4f 0x2e9c5da84d30da5 0x22746398bcd0446 0x136a63fcc931122) (w 0x1b2440584a50bde 0x31cc5e68223174e 0x3e843e1889118fe 0x31fe7b282ab0562)) (q (w 0x186c20f80e701ee 0x135c5d34fa98a42 0x18cc42489a70446 0x2b3c30d85410b7e) (w 0x3ea4111c0e701ee 0x3ea630d8f65083e 0x17727d5c5a70e11 0x168c2688fad9d86))) (q (q (w 0x150c25b89a70ab6 0x114464c4faf8a42 0x14847d084a5134e 0x283c3588bcc9933) (w 0x2d8a7d8c1f7044a 0x3ec45d3822f0386 0x186c3ae870905d2 0x269c2ad84d11d22)) (q (w 0x14842df8c991ec2 0x6340a24fb18c36 0x12dc7d88faf1f67 0x3ebe29085430842) (w 0x155c7d8c4d319e9 0x65c03b4fb58be2 0x13441908bcc9f6f 0x269c2ad822b0b46)))))) (q (q (q (q (q (w 0x108425b8c7f1ec2 0x1c22190c5210a86 0x2f345ea877705d2 0x269c2ad822b09a2) (w 0xc842df8c991ec2 0x150c21084b70c36 0x241a190c2ab0a42 0xc844834bcd9f5e)) (q (w 0x145c2ce4321979a 0x156a2cec499092e 0x14ec3a9859d0886 0x150c20881410aa6) (w 0x51a2cec68f0a42 0xc86190859d00ae 0xc842908c610a85 0x167626888168643))) (q (q (w 0xc8647a8a630641 0xc847d482f91f4e 0x156c02f8f98979b 0x13447cd4c618f8a) (w 0x210c29089a70ab6 0x39c07b852118c2 0x12942d189a69f33 0x10642598ad3088a)) (q (w 0x14846308f99184a 0x242a7ccc0e701ee 0x3ebe4818fa98f52 0x17c47dccef5103d) (w 0x3ee44034fbb9efa 0x1bf43c44fb9912e 0x22742528ef5083e 0x1c1420f88189f7b)))) (q (q (q (w 0x1d8c368837f112a 0x1f8c4068165103e 0x16fc7dece911f7a 0x17c0a484010806) (w 0x269c2ad84d11d6a 0x3cc2908faf0ba2 0xaac15880e701ee 0x215c2824fbf9f32)) (q (w 0x2b4c22684450f8a 0x3efc61284190966 0x3e6415a80e701ee 0x12cc2d18cb690af) (w 0x134407b8c25089a 0xc845e6885695a7 0x107c1118c7e90af 0x148430d8f651f4e))) (q (q (w 0x3ad2111c0e701ee 0x5242f4805f00e2 0x66c29089a70ab6 0x3dc17c88570446) (w 0x88e47a832101ce 0x2a3a190c6b10ef9 0x3c2442bc1fb1d2e 0x12dc20c84211ef2)) (q (w 0x13442a181470b46 0x2f364d385210ab6 0x2b3c1ea83d71cf1 0x31fe7b28f390cca) (w 0x309456984b31d29 0x39c07b84d11d6a 0xcb4200823295a7 0x2b4c62b81f900be))))) (q (q (q (q (w 0x2f3407b80e718fe 0x269c290855b09a2 0x3862111c22311ea 0xde41754c7f877a) (w 0x39e63d489529c33 0x39e474ac7ad1205 0x8d414182069f33 0xbc0944fa78462)) (q (w 0x2502656cca1195a 0x5c46568fbf8f5a 0x14ec3ba8e790bba 0x256c2ea81a4995b) (w 0x3f0630781a49cf3 0x3f042ea87b3131d 0x1fb44308cad1cf2 0x134430784a5102e))) (q (q (w 0x3d842ad814500d6 0x5042d18c990192 0x107c7b189a70446 0x3efa656c5210c36) (w 0x1cd463f88fb18f2 0x39e62df895a98ff 0xcec47983bb0669 0xcd61a28b7f0672)) (q (w 0xcd619a81f11a1d 0xcd44a587a51281 0x95463f8e7907ca 0x225438482dd05d6) (w 0x128c2f285ab0bde 0x39c64c87bb0f86 0x107c65680e101e6 0x148430d8f651ec6)))) (q (q (q (w 0x9564d3822305f2 0x177458c859d10c1 0x14842a184b70b46 0xf967cb87c4866b) (w 0x20f42ad800508b1 0x1676252881907ca 0x14842d5c4d10ab5 0x12dc20c84210b3a)) (q (w 0x167629085430b46 0x156c3d2c03d0461 0x2b4c2ad4c7f80be 0x1df264cc52118fe) (w 0x207c70c83730c4e 0x1d74623880b0da2 0x88c47d4cad8386 0x17ac3ce894a9a1f))) (q (q (w 0x328665087ad1282 0x218444a8cad0bb9 0x205c40c884518c2 0x32b62f785f1094a) (w 0x32b262fcc5f1291 0x39c07b80f30a42 0x3a42656c5d11932 0x17446568e798b56)) (q (w 0x6fc6508c5f0b46 0x16740798c9901c2 0x317c2e3852105f2 0x32640df8d0f1942) (w 0x9542ce80e101e6 0x20941f14255934e 0xa443c282e507c7 0x3ce4332832b0f76)))))))) (q (q (q (q (q (q (q (w 0x3dc4d381fb1eca 0xf8a2cecbcd01ce 0xa1420f88031d6e 0x1c1417282330386) (w 0x38e402f8c7f065a 0x2f342ce8ad303f2 0x9544d385210ab6 0x33a111c8f50446)) (q (w 0x300c173818b06f6 0x1f8c3e687c500ee 0x10642108f79094a 0x5140a385a3096e) (w 0x14842ad84d10a86 0x21842ee4255934e 0x1dfc3ad878686f7 0x16763d4899087c7))) (q (q (w 0x16762ce879b1205 0x221c332c75f1ca5 0x16fc40b8a0f15a7 0x317e3af877c979b) (w 0x7541198251040d 0xdea128cfa71d36 0x242a1bdc817179a 0x19454f4bcd9d2a)) (q (w 0x156c0a384d100e2 0x14842a185a3096e 0x199264cc9a70446 0x3a6c63f4665872e) (w 0x31863fb8c610f8a 0x8c43b186510f11 0x1fd474d8c010802 0x9a43c184049943)))) (q (q (q (w 0x3e9432781d50e12 0x1fd46508233046a 0x328626887c31d6a 0x3a6c20087f31f71) (w 0x31fc7cd82630556 0x13440a48ca108aa 0x328663088430ab6 0x207c203864d1919)) (q (w 0xac46008f7d0ec6 0x1e0c3278708991b 0x32342048f351f4a 0x50c3e18eb50fea) (w 0x17d447d8ca100be 0x12942598f6910e6 0x88c07b80e718c2 0x14842ad84d105f2))) (q (q (w 0x32642a089a70b46 0x269c2ad84d11cea 0x326407b80e718c2 0x323629082f90446) (w 0x3cfc19681f91d69 0x12cc7b488fb07ae 0x168c2fa8c8d0a82 0x21cc4d3855b09a2)) (q (w 0x326407b80e718c2 0x323629082f90446 0x1292650c3d70f11 0x31842ad84d1191a) (w 0x88c64c80f701ce 0x269c2d1852105f2 0x3dc0738c611cea 0x134417c82231932))))) (q (q (q (q (w 0x32364d385210ab6 0x7e425284131d69 0x17bc1eb8f3f065a 0x32b6290855b09a2) (w 0x343e4c487ad132d 0x343c39c8c7911f1 0x318425285d1193e 0x3a562d1852105f2)) (q (w 0x2c4671c8b1118fd 0xcb419587851db1 0x1ce45888eb503f6 0x12942e88c9f1a1e) (w 0x13442d185f51d2a 0xbe463088730ab6 0x12cc25248738a42 0x15042d188731ed2))) (q (q (w 0x156c26880f301c2 0xbe407b80e718c2 0x17bc25248738a42 0x8c474d82329623) (w 0x327e134823498ff 0x31846468e7510e5 0x3dc073855b09a2 0xbe429089a71932)) (q (w 0x11ec6a242238446 0x11ec54f4873802e 0x156c0a384d1002e 0x88e11188f498c3) (w 0x269c646c5a318c1 0x32662908543096e 0x3aac0e3877b0611 0x1d2c4ce4d0f91ee)))) (q (q (q (w 0x102274ac33f0e9e 0xeb262ecc0118ba 0x302e13283ad9816 0x1ad274dc0f911ed) (w 0x323276cc30904de 0x32362908543096e 0x3c9c1f288910d69 0x1894587830905c6)) (q (w 0x12dc47b8eab038e 0x343c64685210a86 0xf964d38223191a 0x17bc2f885d10949) (w 0xf941118e9a8c4b 0x1fe43298fa68447 0xa0c507880309ae 0x51a1f2c231046a))) (q (q (w 0x88e11180f700ca 0x32361cd81cb0611 0x1e2c3c685a71f01 0x3aae11188f49a1f) (w 0x51c0a280391f6d 0xcd279ac7cd0ab6 0x62c171861b1b8e 0xe403b87c508b2)) (q (w 0x20fc2ad8147028a 0x17c425288490f9a 0x106421085a3096e 0xcd629080f90a86) (w 0x1162190c3a30641 0x3aac45e4c919922 0x3e063d489029ec3 0x263a7dbc3491761)))))) (q (q (q (q (q (w 0xeec5f74fb98f56 0x28b27dfc359022a 0x290a7e0c1150692 0xe5c1bd4a438692) (w 0x317a1bdc5bf141e 0x19944014c5f872e 0x11447d387f910ea 0x8c414182b106f6)) (q (w 0x12dc00b801d046a 0x106c2228a8e8ccb 0x3f0e3d6890a90eb 0x3f164c7879d1321) (w 0x256c4708fc11271 0x11440fb8a0e9f8f 0x37e66fc88069f93 0x3f2e4798fc11295))) (q (q (w 0x1c22641cc8312b5 0x3f0446c4fcd86ee 0x3f462698f089f9f 0x235a7e9c7ab11a9) (w 0x3efa7eac8d50f3a 0x1e744794fbf8352 0x23127ebcfbf11e2 0x3f5c7ea4fc79f8e)) (q (w 0x199a7e3cfc71fab 0x3efc4754fd78432 0x3f6e1f4833c9fb3 0x3ec2e085d3151d) (w 0x2ae00980aa81f7 0x170600980190469 0x235a547c2ed1485 0x1a3c70a4fdd8f42)))) (q (q (q (w 0x1e647e588d69fbf 0x3f863fc8fa69f97 0x3f8e0e0839b0611 0x8d27f2c7610949) (w 0x3b644174fe784ce 0x2e47664ed9838e 0xb7c0e086448173 0x1fec7d34645838e)) (q (w 0x3b3611888071f92 0x3fa63b183730f15 0x1a1436a861f1c1d 0x20dc22284249c1f) (w 0x17744308867102e 0x211442e45dd896e 0x187241bc4450896 0x109454f883108a2))) (q (q (w 0x17743bc8709106e 0xd3c0ae45dd896e 0x17442df88489fd7 0x1adc34d86409fdb) (w 0x3d5e1cc8f569fdf 0x81a05cc0b90465 0x111422584a51002 0x3fc61128486840f)) (q (w 0x282a602cc05045d 0x30127f9c0ff038a 0xc0c1cd83931802 0xf544034c0585be) (w 0xad4384840506fa 0x3b5473f81a110ba 0xb7c602839f0382 0xd6447b437d8fd2))))) (q (q (q (q (w 0x30167dc89528fd3 0x301473fcfc311f5 0x24dc3cc89349f73 0x3fde7ef899a9feb) (w 0x242a7fcc359062d 0x113443a4ffb8f32 0x3a944c844138826 0x154c7fd89a10f52)) (q (w 0xe43d24ffd934e 0x17ac7c047a58ab6 0x37a7fecffd134e 0x3ff4485492d925a) (w 0x7041d383089ffb 0x384c17187c4874f 0x150c41783070842 0x384e29085ab038e))) (q (q (w 0x7147f187b71531 0x2a6618282e30612 0x283c0318c01199d 0x2a642d58a9f108a) (w 0x71438082e10efa 0xe7c7f18309060a 0x351443a855a9533 0x196243ac52105c6)) (q (w 0x21bc0fb85f516c6 0x212440c8a0f109e 0x19641128484999f 0x351641d8859084a) (w 0x8ae11582250525 0x18747ffc1f70cb1 0x8ac24284251062 0x3514416880d07c2)))) (q (q (q (w 0x133426c84d70be2 0x1de42ee8709199e 0xc1c18281c10732 0x2a642e385d510ea) (w 0x14842a185a30ba2 0x8cc15685048457 0x18c42881f5090a 0x2a7c40c8a0f089a)) (q (w 0x1e940e082e10b56 0x17762ee855a87c3 0x175411583e1060a 0x150c2d185d10b8e) (w 0x3b341f2422b8a42 0x1c1417083a90506 0xc1c1848231046a 0x8ac00081c5002e))) (q (q (w 0x14842a185a30ba2 0x2b3c2d58fec8457 0x3b407f85210f4a 0x187c36a8f0487c3) (w 0x16ac25243e58e8e 0x120a416c5211c4e 0x394a43ac44d00c6 0x223c43785f50eba)) (q (w 0x168c2e388451032 0x70418085ab0ba2 0x3ff44d3822b07c2 0xf84709422b8a42) (w 0x148411581c70f4a 0x1772115cffd134e 0x150c2d183050b8e 0x148416f8ff30baa))))))) (q (q (q (q (q (q (w 0x17760fd865887c3 0x7cc55582850171 0xb7c0e0809b1c6e 0xc0a04dc7b70f9e) (w 0x1c243af809b0ef2 0xdf40d185dd10b2 0x133426c84d708fe 0x15042e88fed09a2)) (q (w 0x1f0c71385d50b8e 0x3b43db87e5159e 0x148416f8e3907c2 0x3ff44d38eab1fe6) (w 0xa14555409b8456 0x1f0c40581f31526 0xc0c07683990752 0x38e404d81c71416))) (q (q (w 0x3ff411582df1fe6 0x11ec128409b8a42 0x2e6212855b1716 0x156a0d1c8390fe9) (w 0x16ac54f822b889a 0x3f2c7fa42518002 0x17ac1bec90b0b92 0x26c4d38eab1f5e)) (q (w 0x3ae07580fa87c3 0x3ee49b879d124d 0x18f226cc7830e11 0x187c35b87798d0a) (w 0x1cd43cc8999133a 0x3a4426884d70bba 0xac47dd8c008f07 0x1f1400e8017046a)))) (q (q (q (w 0x94442284a51136 0xf5c79f8c030be2 0x300a3c1c4110f06 0x156a173c2e709b2) (w 0x1f1420d84d988b2 0x17c4290885d05ce 0x7400b82308f3b 0x3e623e7ce970f8a)) (q (w 0x12dc2d188f70f06 0x1e0e48585210a86 0x7c40fd83e51335 0x2a660fd845890b3) (w 0x32b419681f90f89 0x200a656c3d71806 0x3a6444a85c10562 0x7e40f980eb0da2))) (q (q (w 0xca41968eb305ca 0x5cc2034ccf87ae 0x3cfc6674d4582ee 0x1e0c2f883d71806) (w 0x333c63d890a999f 0x3aac4d3809b07c2 0x1de630f8778999f 0x1dd466787a91809)) (q (w 0xb943844c058442 0x3a5c05581009c27 0x30142f58bfc9ca7 0xb947e64bfd934e) (w 0x102419287089d57 0x1d967558c010eca 0x1f7442e8ed51ca6 0x183c2e28e75108a))))) (q (q (q (q (w 0x88c04d85210b92 0x17ac5fe85e50bd2 0x269c3ba83e1180a 0x1d943e74eab8442) (w 0x2114128885d1daa 0x150c30785c51cea 0x1dd41f085211d56 0x269c2f285eb0bd2)) (q (w 0x1d966028bfd0442 0x2ff605585c91d31 0x150c2e287cf0949 0x7ec74b8b7d17fa) (w 0x30142f485e50eca 0x269c290877507c2 0x1d9611082230136 0xd644614bfd9636))) (q (q (w 0x16ac40b4c05868a 0x4755c1010fa6 0x371c7484ecd800a 0x32c2688f09106e) (w 0x206241bce990ab6 0x647d387f90b56 0x20de76688370026 0xf842ea85a30ba2)) (q (w 0x269c111809b0a42 0x242a6e3cbfd0442 0x3c162d18e910ba2 0xc942e08ef50f11) (w 0x226c17387091d32 0x394c422884f03f2 0x17542e88fed0fba 0x26c29086250eba)))) (q (q (q (w 0x8844d385a30446 0x269c782890b05cf 0x371e6e38bfd0eca 0x371a782c3e511a1) (w 0x371e29089a70b56 0x3a62709c75f1c25 0x884111809b1f46 0x31e61dd8c789f97)) (q (w 0x3f360d481b711d1 0x1ecc4a08c7911d1 0x26ea63ccfd90e72 0x233c45d82ed0e72) (w 0x23ec6028c791186 0x26c11185d511ee 0x26ee5fe80e10442 0x88c05585d51d31))) (q (q (w 0x3a5c5be82210136 0x242c4dd8dc703f6 0x7ec3ce49bb8eca 0x39e23cec7cf107e) (w 0x171c2e889a70b46 0x1d944858b7d8a42 0x236408a8c7897fb 0x301647b8221117a)) (q (w 0x3fb442282510f39 0x17c42f785210c4a 0x30143cec5d1134e 0x88c29085d50a86) (w 0x17ac47d89bb0136 0x301611089a717fa 0x17ac602878307c1 0x26c4d389bb17fa)))))) (q (q (q (q (q (w 0x148473c47838442 0xe8c71a822e9377 0xf641e98f7d056a 0x193463f8bc500ea) (w 0x156c5c587090c9e 0x21147668fcb0196 0x1d742e888370be2 0x26c2f785c70baa)) (q (w 0x18943e687f70a42 0x1e0c4d3822316fa 0xac41bd40758442 0x171c03a85c10556) (w 0x2df42e889a70be2 0xb9a03ac5d50f06 0x2df42f880751e7e 0x156a03ac783134e))) (q (q (w 0x9442ea85c70cca 0x1d42d185d10a86 0xb9e29089a70f06 0x2e21bdc06f0341) (w 0x21243fb8801106a 0xb9c5be85f10c4a 0x168c2a1809b04a2 0x148403a85d1134e)) (q (w 0xf5440540b98442 0x150c3ce8e7885cf 0x14842e885c70b46 0x1d64d380750172) (w 0x88403a85c9199d 0x21644cb40b98f06 0x9443e746659342 0x1f743328e530a86)))) (q (q (q (w 0x179405c85c51cea 0xf8466785e90bd6 0x14843b2878300ea 0x884111809b134e) (w 0x2e67e48e7680eb 0x24bc4a98fbf11d1 0xa245e24251919a 0x311c11783e1851a)) (q (w 0x186c7d346658eba 0x400980191ec6 0x2e440547658202 0x1ddc358870905d2) (w 0x23ea05cc61b0c62 0x175412887778f66 0x88c04d86230b8e 0x26ea3c1c0750442))) (q (q (w 0x189c317479d8ba2 0x81a3e7c61b0172 0x20de11784050512 0x1d963eb87fb0ec9) (w 0x1442280b91e11 0x2d8c7cf40b98ab6 0x3df4384878905d2 0x106405c81c30c52)) (q (w 0x17c4422875d0a42 0x269c2d180750ba2 0x3eec41b40b9800a 0x1994358877b1d6e) (w 0x3c24422889b0c6a 0x1022174c5a30be2 0x3004146823306f6 0x2bfc3c48397141e))))) (q (q (q (q (w 0xba40e186271efa 0x32c2ad87cf1e12 0x148400280b90a86 0x17c4422875d0b8e) (w 0x1fb42d180750ba2 0x269c1118b7d0c4a 0x201205cc2210f06 0x18b4384877d072e)) (q (w 0x108456787a50c52 0x212405c87650a86 0x168c5be85f10eba 0x88c04d89a70a42) (w 0x8843c180750ba2 0x385c74840b98baa 0x3c2420c8c3f05d3 0x300c2ad81fb09a2))) (q (q (w 0x174429080051d2e 0x168c2e380750172 0x1c043be437b934e 0x269c1748fbc8c53) (w 0x199603a80b90ba2 0x14842108cad1cf1 0x1e0c03a80b90ba2 0x2e64d385a30b8e)) (q (w 0x3e7415585ab0cc9 0x18cc3d2861b1d32 0x171c3c182230136 0x175411089a70b46) (w 0x148405c854306f6 0x16ae3bd80750d62 0x88c2d580191d55 0x269c2d185d10136)))) (q (q (q (w 0x150c1bd85d50442 0x3aaa2d5c5210172 0x2e42a185ab18da 0x14842d185d506f6) (w 0x88404d89a70446 0x136205cc0750ba2 0x202a1bdc00510ae 0xcb40e18f9b050a)) (q (w 0x1e947b2855b05ca 0xdec5678e3903f2 0x17947798845107e 0x3f1c07d44d98bd2) (w 0x3ee2f585c91216 0x3ee22d5cfc512a5 0x269c04d822301f6 0x2e403a86230442))) (q (q (w 0x23dc7ea8c8281f7 0x88c04d85eb0b92 0x8844d380b90c46 0x3f0c2d5466580ea) (w 0x25723b2c0b90cca 0x16ac3b2895b0f36 0x242a2d5c6650172 0x6fc18c47658172)) (q (w 0x1e0e71c87a505ba 0x108420c837b159d 0x20fc3c180eb0a86 0x9441ac85d31092) (w 0x88c04d8521119a 0x1d407d85a30c46 0x269c2d585f10cca 0x1d9439a83bd0442)))))))))) (q (q (q (q (q (w 0x24d207dc7650f5a 0x26c07d892f0f5a 0x23ec11086650172 0x26c111837c81f7) (w 0x8844d385eb0172 0x108420c84d884a3 0x94403a89a70a42 0x31cc63643598b8a)) (q (w 0x9bc1d7437b9f3a 0x300c11283d10c6a 0xdec26c8101090e 0x3b541ac85431ca6) (w 0x21143ee8823111e 0x183430785c51cea 0x17a42f282510b92 0x88c04d89a70a42))) (q (q (w 0x88407d80b900ea 0x255a03ac7651f02 0x1e8c47d409b8f46 0x23d207dc90d0173) (w 0xb7c71c422380ea 0x1aa45b342519c4e 0x3a6c45e43598126 0x1a740ed8dfc86f7)) (q (w 0x1a740ed8de286fb 0x13661ab88f6875f 0x1e5a2d5c70b140d 0x174e39082ef1422) (w 0x199649280f91185 0xc0a128c52104a1 0xd1c7b047658e02 0x1a2c6e047838692)))) (q (q (q (w 0xe4c1cd880a8f37 0x1f5e2c98f848f9f 0x208e34e86b70c81 0x23621acc59306b1) (w 0x69c45448379472 0x171c7fd485791b2 0x23647e0890a90b3 0x25ac1ae8b389377)) (q (w 0x101a503c921131e 0x77c3cd4a11872e 0x2164481479b8e72 0x2bfe5188d189473) (w 0x286251cc7a11471 0x28661f88a31160a 0x57a521c20f1485 0x5225bec0930b26))) (q (q (w 0x4c450f405980b2 0xafc165825e943f 0x95612a8c9897fb 0x74a0d8c1b111f5) (w 0x6ac4704c058fde 0x77c7774c3f836e 0x28e44864c6d8e72 0x208e0ef88229473)) (q (w 0x244446d8fc1121d 0x24bc700898898e7 0x2ac655888ba925f 0x2522521c2ed1485) (w 0xe6c7764c7997b2 0x32b617a8de89907 0x23ca667c5d511e5 0x1a445104d198b92))))) (q (q (q (q (w 0x37a26e0cde90e4a 0xa241024dc785da 0x38d674b8c031bc7 0x28e4729c5eb134d) (w 0x39e61088e0c9cef 0x39dc74cc7b31205 0xe4454b4e9b91f6 0x1ab431a4a978c7e)) (q (w 0x82c03f82448c6b 0x3b363a78ee29d57 0x21b2776c5931bc1 0xa3401e82051002) (w 0x156c759832d0ca2 0x28e41eb85f10a42 0x106c77d480180ea 0x15042108f3490db))) (q (q (w 0x1f12210c0750a42 0x3182777c0e701ee 0x18942f784218842 0x318651c85d10a42) (w 0x326277dce9b0a82 0x3bbc7a74f358832 0xcec42f86069ec3 0x241c3a782110d2e)) (q (w 0x3bec2a18eef08aa 0x18943ae844311fa 0x28e447c85210ab6 0x3bec2268f609df7) (w 0xbb43c18e01120a 0x88c31288bd11f2 0x3bee2908a390ab6 0x242c0798a2d11b1)))) (q (w 0x1292079c783117a 0x17bc2a184b70842 0x3cd42908a390be2 0x23e445e80f30a86) (w 0x3ce74d85211df6 0x2412210c7a91291 0x2e4c54b47839c02 0x516c739062e)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,220453289377796),(16,65288930955623952536486021),(31,8412530502476195242009),(44,17593863905287),(58,544992735355641897),(77,140203168415808),(85,468396903785209861),(92,2089024),(93,1121523314164293729),(102,968391031027835037),(106,98416291004548),(117,382848851226304518),(119,1823973793681547270),(121,3671492516767615008571732880171062),(125,1032256),(130,14610114074992051601452),(149,954862087519248519),(201,85771571437601),(209,2662693),(216,123705863938112),(232,722988418740655753939327975428),(241,828761848849604741),(259,1825632288867770111421064421892102),(273,756671264831758421),(276,7932969250889076744342),(277,47834259333127),(296,15089828512194930057237),(298,3210116305033042796564),(299,220455974060076),(325,30239925592079),(327,972894631259349140),(336,609136625549358428175966994566),(353,12953534641),(354,7674633752568625479820),(358,106115355779217),(359,1135007168165748790),(365,109953914503193),(371,14905261980171605827628),(372,237713202851774116047855476780),(373,14905230450026009223186),(389,1134992876326625365),(391,136903627808916),(395,846777897163456660),(400,563017030409134125),(410,2576116112569422734641835926683673),(412,855785096552431766),(416,9076653869361651949718),(428,1013420430231675033),(433,106115288473640),(434,9076897086833086128283),(445,98966247743509),(446,1099004218327802025),(453,14228103265),(454,192970331111500),(467,238715522013962260),(470,37479061866046405432672284),(471,125907236135081),(472,1031430430090764457),(475,139100905914525),(483,1135012671898681519),(484,1135012671898681500),(486,118761551200325),(496,69827377356839),(497,76473561164686140237529182),(498,140203236565158),(499,4648863265240792809516),(500,106115691372716),(502,9002880406064719110308),(506,9371810785588281720979),(521,27204041057644087159070738),(527,468429893161099341),(528,123707272953910),(557,1148555359436914878),(581,73752334255334215948738708),(586,534855084371945943980223701127),(594,224306412503116),(604,32946549349750620708782124),(609,125357748953229),(618,38387453479846891496267846),(620,106115288604724),(621,69825297129531),(622,125908511531209),(632,5132024096773881398442093855252616),(652,8302034751047320469649),(661,14351972260597132320786),(671,3837377657284981891077),(676,118761551593620),(680,4161200181),(691,999917878962077846),(694,1013428127551529110),(718,16979574880),(724,14757823148216879308818),(725,1112492474403037332),(736,468400752277233669),(745,77078097798420458015973548),(750,4058752127206894788649),(763,122604070346814),(769,139653010940118),(771,1071984270166769830),(782,213861857525859),(786,15053115190025522962517),(787,4612176966317611827237),(788,68726724984883),(794,1067410293070004260),(800,1062977070777794724),(802,2576009637333004807194080471728132),(813,8191327264458348617881),(814,7674552683927042113669),(818,6715425574331791884309),(820,118761551470739),(862,628944875140655635248625090734),(863,76473561146694288360972484),(871,1015872),(890,8596975459853730431112),(927,140204444541154),(946,67623992074276),(947,77078282130749907755303060),(949,1139544861982556347),(955,1843264),(956,1099008066954502340),(961,824258248953725028),(968,138555311210687),(973,1040457421158785193),(974,38085775436277043461546069),(978,3837314625581896466439),(987,213856219611140),(988,2039932),(989,216055242866692),(990,1787951593732325385),(991,108307600261140),(992,213858904293420),(993,222652312633348),(994,224851335888900),(995,7748447747163028619411),(998,3350793),(999,1819489987679658030),(1000,1040449725718405270),(1002,1098996520874180756),(1003,1013420430365892761),(1004,25389360799403214108672004),(1005,3318037),(1006,3350805),(1007,3219739),(1008,3318043),(1009,3350811),(1012,106115288473652),(1013,3318049),(1014,3350817),(1016,3219749),(1017,3252517),(1019,3350821),(1021,3252519),(1022,1783486482179801134),(1023,30829305680793252013326340),(1024,36573843393999663182389303),(1025,216057927548972),(1026,14646976032994075500562),(1027,217707194990636),(1028,14757656497436332810258),(1029,222105241501740),(1030,224854020571180),(1031,337600654064307211123649619308150107865236),(1034,3350833),(1035,213861052039244),(1036,216060075294796),(1037,220458121805900),(1038,105559626096665),(1039,69826370846779),(1040,1022374296796299300),(1041,1139536612960936105),(1043,102266461061265),(1044,292764215503298592),(1046,235235811505279897966051762182),(1047,3984965149811403989012),(1049,1581182),(1050,3252549),(1051,88520954478620),(1052,3318085),(1055,3252551),(1056,3318087),(1058,222657145061452),(1059,14647120165776485146642),(1060,217709342736460),(1061,9002857885317668872340),(1062,15052948535398095282194),(1063,218259904036963),(1065,106113342095388),(1066,3318097),(1067,88520953921552),(1068,17113555029),(1069,216060880781411),(1070,222108194734179),(1071,131404458352762),(1073,1139528917520556180),(1074,4021840617514677665836),(1076,3318109),(1078,27203967239142594794635270),(1080,3984965149812410720297),(1081,30225949715258441121996806),(1082,3837314620635906121735),(1083,3252585),(1084,3837377668281373466665),(1085,1040455222470844551),(1086,959377234770149510),(1089,1134992872366907445),(1092,1026930674324283433),(1094,3285357),(1097,18135842856281024290144260),(1100,18135842856281025699545094),(1103,8449581680390435315848),(1104,40546078795680418987359757708767182996),(1105,8449622214435878797445),(1106,8560329705973257527462),(1173,689132662241525788),(1174,42207248647614553676782130088520089747),(1175,67706598167939919077179444),(1177,9150274193224595308596),(1233,463922444504809545),(1234,69827377741886),(1235,6308946005),(1236,69825297276990),(1237,905307647540011142),(1238,110511187443849),(1239,108313439240333),(1240,382838957635182617),(1241,73751596286481079238598804),(1242,9408812373322977894601),(1243,56631157776457),(1244,46732801212441),(1245,824258247879786524),(1246,1071984270166614182),(1247,8043501078399339872396),(1248,8254898231),(1249,6308945971),(1250,959353042293014660),(1251,136903425753172),(1252,99516071190662),(1253,7969952822025367494789),(1254,270246217769000985),(1255,1067469668241670228),(1256,495453140528439366),(1257,8006751685094735937600),(1258,977347095474798616),(1259,8006697660041149349940),(1260,972894631594729625),(1261,4649007398023202455628),(1262,106113677860960),(1263,534845713204365852970920181800),(1264,3837377677628094578708),(1265,9335151507164830122180),(1266,8006751703236677795904),(1267,73753182891143743537709225),(1268,833250047998476328),(1269,833201119059836952),(1270,8523368657784919367830),(1271,69826371108947),(1272,968384434159108228),(1273,9002984002601856114889),(1274,119307280056392),(1275,572024229194113079),(1276,8412724170455587283040),(1277,2875675),(1278,106113677860892),(1279,88520954216476),(1280,837769048171552933),(1281,1139529467276443796),(1282,86321931657268),(1283,5111615402777120409366863932882984),(1284,106115355779241),(1285,30240126828564),(1286,7379386762146062336052),(1287,3320765255823988736044),(1288,562985691710447648),(1289,7932928714643804070023),(1290,9002857885867424587923),(1291,117110136283270),(1292,631407153032656616115714367636),(1293,118211795656857),(1294,9408668240540568223894),(1295,7010591510957722378375),(1296,8560329705973257527465),(1297,833250047327371304),(1298,8560262140434176327816),(1299,105015844151461),(1300,7969952819276588228755),(1301,74355727132368820700758148),(1302,574473396020806445901001236602),(1303,7010591510958125162646),(1304,140200551833772),(1305,69218862391239811863486612),(1306,1134990675491332120),(1307,725165861937872960),(1308,1032277),(1309,47834460618772),(1310,68010047053911997807755400),(1311,69825498669118),(1312,950360688727212182),(1313,77075773324008039138902151),(1314,9076626847212990808115),(1315,382843355748802580),(1316,1126021967331434643),(1317,572010484829003831),(1318,118207768879236),(1319,84122774044758),(1320,7932928714643804045462),(1321,824242854582861956),(1322,100615582834820),(1323,7416460413525734768776),(1324,32989040254996),(1325,9187586561773334364313),(1326,8043753310768690962580),(1327,9002984002601587646612),(1328,238708374114467845),(1329,53330676228116),(1330,623993719446414914264226988204),(1331,117108257235078),(1332,62870636653085369849487502),(1333,9002984002601855688838),(1334,53199193175658590463164552),(1335,1121498015665127448),(1336,571992890495336480),(1337,571992890495352870),(1338,7121289990348647751840),(1339,707149264137011332),(1340,86321931657350),(1341,65288783381671362859958405),(1342,8560320698775009566884),(1343,74357940935341590908985522),(1344,8560262140434176311432),(1345,8560262144832491298952),(1346,83023128215684),(1347,201766424133708),(1348,4095636601008770613294),(1349,382841706011574301),(1350,38387195238940657437827113),(1351,9408663735840623763606),(1352,139100905971886),(1353,3837377660034230853670),(1354,110621398467688930677891135),(1356,807160482324201356930176049158),(1357,47833453879334),(1358,32989040255012),(1359,30226466255621554296102916),(1360,554002134774620196),(1361,1121496924677243028),(1362,572010484829143110),(1363,9076653869361651695667),(1364,76473634987712128386293907),(1365,34088551882790),(1366,3837386693623106936873),(1367,819740902477799478),(1368,6678405983748827086872),(1369,75566866777478066511241399),(1370,8523395679932774949014),(1371,100617327853740),(1372,51682885673030),(1373,7674624745369370738828),(1374,76473634987712128990462130),(1375,16712114228),(1376,9003056068993060806852),(1377,136905640353889),(1378,140204578291884),(1379,562985691106377760),(1380,69825498636358),(1381,3726571094801937383432),(1382,2140029502323630850052),(1383,218254266122244),(1384,9187541525778134745284),(1385,117270416639039205540323372),(1386,136901614297140),(1387,22542136057873),(1388,954878033391034500),(1389,74357940935341591244529842),(1390,604186074354943536044875022504),(1391,4095636594410358423596),(1392,8412616117598292582454),(1393,3726571094801937383449),(1394,9002857885867559002276),(1395,3837251556495415623705),(1396,9298023808193998979227),(1397,1040433780048076967),(1398,8523247041900530950301),(1399,125352446599209),(1400,382836208453320729),(1401,1067469673342738564),(1402,2039872),(1403,67623992074260),(1404,75566940623001156505264275),(1405,1031443076219117701),(1406,3837386668333064380454),(1407,631423775762676315618001911977),(1408,3837251568591855493145),(1409,106115557138606),(1410,103915996954781),(1411,328785314934104084),(1412,864796144030826669),(1413,9335151507164830122148),(1414,9002839869819446468756),(1415,382835108740366361),(1416,15053115173532311601228),(1417,9187586561773334241433),(1418,69825297104947),(1419,16710901845),(1420,5839167558),(1421,16912228437),(1422,9999482905),(1423,819740900598652982),(1424,38387896237737305700835372),(1425,328780366661976069),(1426,3691421734),(1427,9194176537),(1428,9187586561773334503608),(1429,40134926139417),(1430,117112149426308),(1431,8560320698775009263749),(1432,9371909852130196578344),(1433,846761402274250780),(1434,75566940623001156706558099),(1435,8523260544995784310824),(1436,68009493773195773224362132),(1437,292766963879641105),(1438,7084252354570109820981),(1439,9187586561773535666329),(1440,5111771392894879038909064716451988),(1441,954848891298914388),(1442,563017030878896181),(1443,9002984003701568995476),(1444,562985690770677785),(1445,103908211408928),(1446,623990997887383082222459519124),(1447,1121523864994226360),(1448,9187586568370605596856),(1449,495453140528324678),(1450,139650863194285),(1451,1121523316177813670),(1452,117657945956485),(1453,77077544414117043620905126),(1454,972895730301067411),(1455,968374535333134468),(1456,9076694401758298259591),(1457,38387490413869084560539692),(1458,31435871762645741338026025),(1459,8560302678878136598664),(1460,8781695141208258961583),(1461,7969822193993922060423),(1462,604180027954741832651149353093),(1463,4990042272347147856988088550359193),(1464,65289410679057909577621637),(1465,105011884302430),(1466,7969822190145161576581),(1467,9187586561774408368312),(1468,6936804533563037032601),(1469,8523251547150365376687),(1470,68009493773195772754575508),(1471,9408708773487305965734),(1472,9076811516241478590614),(1473,846777897163235461),(1474,9076843046387409870919),(1475,1035937873579024425),(1476,68010010282024888819695752),(1477,56630687973449),(1478,9076843046387410083975),(1479,7969952822025031950489),(1480,1022420481855627428),(1481,1022418282630906004),(1482,8302021240249378193558),(1483,1040455773166575782),(1484,1040457422433992870),(1485,3837283095438514528273),(1486,8523224525002509566087),(1487,4058752127208035786790),(1488,1144019871287713966),(1489,8449437547608159715461),(1490,9076626847213997645974),(1491,495453140528439334),(1492,8523251547150365401238),(1493,5152341179578412069757485218709652),(1494,117659959222405),(1495,74357940935336641697374386),(1496,9408668240540769550486),(1497,6936718953624775065733),(1498,544992186539229222),(1499,463926292795432998),(1500,1139544861982556283),(1501,557137400394735482188583993492),(1502,8523409190730717003911),(1503,9003056068993060806857),(1504,9076870068535266418886),(1505,73752444949314401467441285),(1506,69827377872958),(1507,9297978754048064987190),(1508,9298059818841827450941),(1509,604183655728356383366185123981),(1510,12953026656),(1511,292763116058705949),(1512,959350843269857414),(1513,8302007721203017785480),(1514,2109620692289712716710386317246500),(1515,1787980734951661572),(1516,824242854582960260),(1517,7859137233649826865285),(1518,9334876759545986842757),(1519,9371972920119112179817),(1520,125357748330601),(1521,7969952806079227281540),(1522,1148544913941913769),(1523,4949435350481835827335046489514054),(1524,7047444454062500708488),(1525,9002857885867424759941),(1526,9408947490108965724326),(1527,564557484216872355952596328596),(1528,743151119899574340),(1529,31131979875570177766735876),(1530,7121289990348714803263),(1531,572025876515348512),(1532,144131132672245765),(1533,574473094970082794893888102536),(1534,12483698857),(1535,4685972947612547407904),(1536,1819489987478298665),(1537,4161200147),(1538,14315123785353289572356),(1539,3837283095438648746009),(1540,5570543671),(1541,37479061866046405634015260),(1542,37478951172067865758367772),(1543,1026918033095172228),(1544,887303695062114436),(1545,42041866008458791650373058561016307864),(1546,571992890025566240),(1547,9076843046387410460847),(1548,3837386691973973729321),(1549,9002984002601855918237),(1550,9335025395928627847325),(1551,972894631594729605),(1552,1035937876733272169),(1553,69822679752751),(1554,3726625152843020312601),(1555,30239925542919),(1556,9408947493957323702462),(1557,9076667383459068944534),(1558,106113677893648),(1559,7969961829224622252167),(1560,968374535333232772),(1561,1787975782988161030),(1562,4648867771589467684908),(1563,4648867771589669011500),(1564,564565040962561218607280554141),(1565,8456732736),(1566,3837359659931050491912),(1567,1013398437112578076),(1568,1148536116775297159),(1569,247606143699950350403966746630),(1570,118209782145156),(1571,69827176046639),(1572,69825296998447),(1573,2072640),(1574,139094730743833),(1575,14905261979072094126109),(1576,81915763957768),(1577,3542180230654153293840),(1578,5030641754480161663230886806749332),(1579,22542136057863),(1580,85767611424789),(1581,3320778767723590647824),(1582,122106193546838133239447581),(1583,68726725025851),(1584,170161290143511312268775767548241671036948),(1585,572024229395554336),(1586,743151115872550920),(1587,563007134804353069),(1588,167679415926828),(1589,2361444477154332344336),(1590,1031427681043259561),(1591,314456114820962973672685223952),(1592,1040453574143418569),(1593,76470756885714495001133084),(1594,981902929958609095),(1595,25390246441303524251942918),(1596,76167972019532010070442038),(1597,2072702),(1598,314465183056012789434441646124),(1599,722988418703555085364703068164),(1600,139101643718728),(1601,454899300049502253),(1602,3837386676580274069545),(1603,222852783928976735628062687248),(1604,468430992873914404),(1605,3691388975),(1606,454899300049461268),(1607,247725470584791078),(1608,6612367618688432753611712451985414),(1609,468430992873758767),(1610,382828510462550021),(1611,486445941273698340),(1612,450407797197316116),(1613,3837386691975785865248),(1614,53330676228104),(1615,3837197513300155637768),(1616,572024230267854903),(1617,1480737233094692327419541605974025),(1618,1581180),(1619,9076870067985376272585),(1620,486445941273698372),(1621,108312969494662),(1622,8523224525001905586323),(1623,959372835784401053),(1624,100063880151094),(1625,57181383270436),(1626,3837386668332527419400),(1627,307036333451750000147088588804),(1628,787368252881775604444546121774),(1629,131400163344478),(1630,4990022472863264961743147158880390),(1631,131407143452876),(1632,3837359656632179695633),(1633,70126220906306276918108296),(1634,179774043832364),(1635,14631444681),(1636,1035953266741813289),(1637,572025878461554743),(1638,1108012515215138985),(1639,1144000075715813461),(1640,1824027674583752780),(1641,14942434723934132338750),(1642,1783495277937418316),(1643,436900846203641888),(1644,34088820334630),(1645,2039934),(1646,1121530462063993028),(1647,73752444949314393681895432),(1648,77078245480477032680317118),(1649,70125667467947571359654023),(1650,574473094970082794893887996036),(1651,8560262138234951311495),(1652,70126220946839223790018693),(1653,73752444949314404689027219),(1654,3837386668332997222436),(1655,65289669010057028514799751),(1656,8191327264457543311495),(1657,8523395679932774531204),(1658,69827377872990),(1659,7564011834922329342097),(1660,7859141737249454276765),(1661,3837359659931050475552),(1662,31435871794158843363450912),(1663,3837386693624919089225),(1664,4612154448320548937801),(1665,12027664488512367419431),(1666,463906499438460975),(1667,56628540227591),(1668,14942326600706281324548),(1669,2089231806845364757556692634509333),(1670,468430992672694351),(1671,15053115172981817532478),(1672,1765480330611507246),(1673,7674638256168252850309),(1674,9408902454662783434928),(1675,292766964148076561),(1676,1144000075715584085),(1677,1148538315999994054),(1678,4021840609816753848364),(1679,436900845800595473),(1680,571992890830938144),(1681,1035950524204638342),(1682,9187451443338951557268),(1683,122601385640006),(1684,65289927228437014676447380),(1685,4990042282926429514369593045598345),(1686,609131788111892360949530787975),(1687,1067410293070250052),(1688,74357129233564152391721113),(1689,65288783476248604302254213),(1690,65289927250955564112724121),(1691,1035950523265114246),(1692,4990042280206309504225034221305990),(1693,609136020532996765652469596294),(1694,75264118746180302954217619),(1695,56628540252201),(1696,1049447026616762533),(1697,7969822190145161560199),(1698,35738288889877),(1699,68916630855267512113897604),(1700,604183654732200676539210301572),(1701,1098998719897436308),(1702,7859159753297432559764),(1703,9003056068993060610221),(1704,9187550532977523703905),(1705,9003074085041173471396),(1706,55616491367525793297211525),(1707,9076770979996407218326),(1708,9187519006128649724039),(1709,609136019573626447386241253544),(1710,1121527164602982497),(1711,28413077566733106960474116),(1712,1121522215726686392),(1713,3837377684775725768740),(1714,1099002018566676628),(1715,7969961830873688367239),(1716,75566940623003906559590578),(1717,9224493560170953719986),(1718,1098997070630109317),(1719,65289853418943272866545817),(1720,29139205857305),(1721,53329870954521),(1722,64383048373767858728108166),(1723,1013427028241064089),(1724,972894630990553221),(1725,74357719601440902302261449),(1726,9408884439714182586569),(1727,8449455562006065258644),(1728,70126146975196100158628006),(1729,8523368657784919343254),(1730,70126147096801536703266948),(1731,8449478083853298245780),(1732,8449581680390569533588),(1733,1139548160517644476),(1734,574468863618817452035002777672),(1735,8707908163812835532964),(1736,9076770979996205965462),(1737,436884902143926289),(1738,549493036112338997),(1739,9076798002144061571207),(1740,8302007728900203028615),(1741,75264155684704446714396840),(1742,9076770979996205637767),(1743,4686035998007800373303),(1744,7969952814319322701874),(1745,292763116192899092),(1746,9335025395928628043977),(1747,1139528917520589001),(1748,9002984002601855721625),(1749,562980193548083220),(1750,8560262141533687939208),(1751,70125667499474967975755911),(1752,9002997515050206584980),(1753,292768064666312729),(1754,81919455436868),(1755,1031443076219478164),(1756,1031441426146566297),(1757,968373436022988947),(1758,1098997070629601427),(1759,1031441426146336915),(1760,8523287575947384266902),(1761,8781695141207319584934),(1762,69823350890546),(1763,8523224525002711048342),(1764,75264709168100248393285801),(1765,1040449724912705683),(1766,75264155698215245596508328),(1767,62871706577752443885592712),(1768,7563957791726800871560),(1769,70126147119328882568274118),(1770,70126220906302428560302216),(1771,436884902144081949),(1772,9187523509729485054105),(1773,9076798003793396162710),(1774,9003074085041039106244),(1775,65289410679057909309161607),(1776,65289410679070554162667655),(1777,10847144917140509089798),(1778,7932955736241568268438),(1779,1648386740299874343),(1780,8523224525002509721750),(1781,7859141737249454194841),(1782,65289927187904617560219783),(1783,1144037465621381325),(1784,1121523864859762841),(1785,9003087595839921340580),(1786,8449437548707872800916),(1787,68009493773195773224362134),(1788,30829748465705265861550086),(1789,8080475631340185878675),(1790,9003056068993060544676),(1791,292766964148019217),(1792,1031424932129874068),(1793,562985691710398496),(1794,51682885427238),(1795,1121522215726538905),(1796,4649079455616703496238),(1797,1040432680737775752),(1798,8523251547150365376678),(1799,140203236565190),(1800,589329584920792348176835461254),(1801,563003834994483255),(1802,1148545463832068262),(1803,38386715538020300621275180),(1804,14905252968024146075666),(1805,727940178971584252433408524294),(1806,1040457421293019305),(1807,9187437916045448609949),(1808,79171347292193),(1809,83569393803297),(1810,9335151509360161947805),(1811,1842018980395655174),(1812,959366236768223379),(1813,51682885484599),(1814,2535603286540910613948541442342918),(1815,64382716314351885700243604),(1816,41210611658986026705897795244264685713),(1817,8302034750497363517593),(1818,10847144912742462414854),(1819,2028384578034299047804910132412420),(1820,391858251249369095),(1821,56630687998025),(1822,959382182505652377),(1823,9408852905718818726041),(1824,1040457422434017446),(1825,69826371108951),(1826,184665178586120209),(1827,534855083523314630902685024391),(1828,9002961468658854166676),(1829,1031442526463664276),(1830,27204004159657838140555282),(1831,9187523500931043066009),(1832,572025879535558743),(1833,69825498636373),(1834,40878466961410820634091620507504132230),(1835,6752269527285920596103),(1836,1031441426750709908),(1837,1121523315103957145),(1838,9187577552925013500073),(1839,572013784035156041),(1840,118761550553109),(1841,37480021200333676290342940),(1842,4685909891720273322016),(1843,8523364151435908554902),(1844,1139534415213011092),(1845,1103499020117516429),(1846,1031443076219551892),(1847,534848434431306753740759023752),(1848,292768063391211537),(1849,454893802491289620),(1850,224306882322510),(1851,6510272597),(1852,8523251547150365376681),(1853,454892702778163205),(1854,3837386660635610390535),(1855,15100510272),(1856,40134926082068),(1857,5839044627),(1858,56630687899667),(1859,4058752127208505663561),(1860,4058752127208975425609),(1861,77078245471472032650027186),(1862,70124486763719268796407943),(1863,255042852133805447216663412740),(1864,4649011904371877331020),(1865,73752334255334215948607622),(1866,55617340012335922936791142),(1867,3691298835),(1868,1581152),(1869,5839167552),(1870,65289927187903518518485139),(1871,68009936535594184767242373),(1872,7121271967703197057160),(1873,139644487065687),(1874,139652338819167),(1875,10470006881),(1876,900805695770468424),(1877,55617081744409742328144007),(1878,999917878961823879),(1879,999917878961578119),(1880,69826371084375),(1881,69826370846775),(1882,30830486416546749686530052),(1883,38386900045993434027507756),(1884,4464566973385440542788),(1885,124808865546388),(1886,53332622811168),(1887,240187571441019956135555612716),(1888,8486529194685113376822),(1889,191870819483724),(1890,1825617434191872281639170223775790),(1891,609138438975003848568770707606),(1892,1071983720276615337),(1893,1071984268623061157),(1894,8523220020303169265814),(1895,21762140573662811898560516),(1896,17531416839961858464342022),(1897,572017632325853246),(1898,14905261978522136944672),(1899,3837359664329499680836),(1900,901257829137542566309928443924),(1901,495453140528062502),(1902,999917878961954963),(1903,8560118009301034123397),(1904,71939646596761015184359593),(1905,9076622342514455814294),(1906,67103352950413652806238343),(1907,7933050317332106633369),(1908,3542180232303420735516),(1909,572004986935435337),(1910,68009493773203469805756551),(1911,1842018978516606982),(1912,8560329705974398263431),(1913,1783478785128718412),(1914,1648378493358686257),(1915,8449433044008532385925),(1916,77078245480485829779841196),(1918,959377234703098004),(1919,117111478493317),(1920,9371909829592087273534),(1921,963883583378350217),(1922,9408870893176205656088),(1923,3837377660034230853640),(1924,30830929165428868883472390),(1925,74356870835014338048475289),(1926,7969822190145161552008),(1927,463904850171043881),(1928,3837386668332997222408),(1929,572018181947187238),(1930,65289853400915678338285701),(1931,1071984270166507591),(1932,13355434071),(1933,65289927318509556509859976),(1934,65289927187904618030112904),(1935,108312298430598),(1936,572008833883758630),(1937,47833453936695),(1938,9076653869361651949734),(1939,468429893160902701),(1940,1842007985816510510),(1941,9076901570639759335590),(1942,70125630574459423940616337),(1943,31131795439656287464644612),(1944,436884902143983641),(1945,38387232159441056772317225),(1947,161082346160172),(1948,56629010030633),(1949,1112492474403037348),(1950,3837251556495415607321),(1951,572013781887410217),(1952,1035941177416278183),(1953,69827377856572),(1954,4685968444013389815863),(1955,314474553005990655442641436716),(1956,65289853441461269392728214),(1957,454896551270432809),(1958,1035941177416278159),(1959,454910297112125460),(1960,810742502202318997),(1961,105011884073051),(1962,222852783928994738480156295172),(1963,68723436593188),(1964,572024229798355023),(1965,3726625148993857298457),(1966,572013783632502857),(1967,382838957232390169),(1970,4464575992130506661895),(1971,69826370871355),(1972,3837283095438514528281),(1973,143617668984422448746939432964),(1974,1787976886391980036),(1975,68726724976693),(1976,9076653868811761819798),(1977,963883583378350231),(1978,108307734503444),(1979,4612122903329531928601),(1980,47832446869511),(1981,30829748429675369062522886),(1982,1819524072808636460),(1983,972894627433619589),(1984,2072672),(1985,11207688247),(1987,554003234286264358),(1988,19647332235249081842475045),(1989,468430991934283783),(1990,468430992672546863),(1991,65289853400911829846261893),(1992,954875284611965065),(1993,9335115478367811158180),(1994,14647097629632178044934),(1995,22541666254855),(1996,16979329088),(1999,252566972055261712116812939270),(2000,15089900570890291265540),(2001,56630687997959),(2002,122103906101030099490308114),(2004,1843324),(2005,53882177339442),(2006,4575224925327454732316),(2007,1015904),(2008,572025878461669447),(2009,35736074264596),(2010,572025877991931983),(2011,9408663735841026416790),(2012,8322285632),(2016,1139511323186667673),(2022,869283249036984348),(2023,1139511323186634780),(2024,33551455035462749084246022),(2025,106113073643544),(2027,74357498236005667501957255),(2029,74356059178275094828253334),(2030,123705259704344),(2031,1148544912062988454),(2032,970576426634427123838486642694),(2033,292763115857453076),(2034,1837538475210555468),(2035,4021858607171692167176),(2036,69825297096763),(2037,65289115526649130328965268),(2038,217711691604046),(2039,1139536613296603300),(2040,31435023117832311015792677),(2042,98964503232564),(2043,77078319064778147395240038),(2044,7121289988698641997972),(2045,2089084),(2046,8322211925),(2047,4058752127206894723113)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2749861,get4 s2749861 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2749861 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3cc54bc8011d35 0x318423d814681e7 0x22f429085430ab6 0x3ecc45e447b81c2) (w 0x12dc2f5847b1f5a 0x3842a185f10bde 0x3a6c0798a390a42 0x250459c893a81e7)) (q (w 0x24bc59c896488f7 0x140658c90925f 0x64644845898c3 0x24bc63081010002) (w 0xd740a0847b1c02 0xcec42f866a925f 0x1864483874f0422 0x217e17680cb0e12))) (q (q (w 0x294e4838a531b8d 0x395c42f81010022 0x110c4978b8b11f2 0x20f43ae835d0ab6) (w 0x17bc0a085f11032 0x15042ea85eb106e 0x1f742e882230a42 0x40651c80f30c4a)) (q (w 0x25140ef868b1459 0x10645c5878315c2 0x18961ae852108ee 0x23f23eec087001d) (w 0x1894481885f9672 0x150c2ea883706ba 0x17ac290875d0202 0x40607982231472)))) (q (q (q (w 0x58c2cc89bb0841 0x14ec23b848700ae 0x18961ae87530aa6 0x18945038fcf08f5) (w 0x1d441b8fad0966 0x1154529447b86ba 0x2f742ad803506ba 0x11ec075890b11f2)) (q (w 0x17bc2f585210a82 0x3cc1118a390be2 0x10643c140eb8202 0x29545be447b91f2) (w 0xd745ee890311fa 0x150c23d890b11f2 0x17ac290810101d6 0x3ae11180f31472))) (q (q (w 0x912080c5d511b1 0x287c1078a91052e 0x3c0ef8c6d00fe 0x4241ae890b120a) (w 0x208c4a4447b8232 0x11dc20c847b15c2 0x148407085430822 0x18961ac88fc88f7)) (q (w 0x1044080847b1206 0x3ac07081150a86 0x88c51c85eb0a42 0x3ae74d880101e6) (w 0x121a079c2910da1 0x186c20f42238966 0x23dc07589a6883f 0x6fc348824a81d7))))) (q (q (q (q (w 0x84470e89051966 0x121c2218057120e 0x20b4259855b1716 0x3ac290822b0a86) (w 0x11ee1a88a390bde 0xbe4290837b0a85 0x11ec47c478381d6 0xd4442f447b8f06)) (q (w 0x38407e88371003 0x17ac07585210a86 0x17ac4818a3908f6 0x9ac181447b9472) (w 0x20b67be8bc49047 0x217e3c48ef50809 0x23d447c847b0f05 0x9ac0e9447b80ea))) (q (q (w 0x1e0e1cf83090efa 0x2a2c17184130ab5 0x28e42f780eb0a42 0x10643c187768827) (w 0x1d7407580750836 0x2dc454247839472 0x27d44008df71dda 0x20dc46c878311fa)) (q (w 0x15041a885eb0baa 0x17bc25b84a50fee 0x1b3a3c1ca390be2 0x12dc2f88fad0826) (w 0x28e43c185eb0bde 0x1e0e62384048827 0x11ec20884130c49 0x23e451c85eb1206)))) (q (q (q (w 0x1d419a8c988827 0x28e42a085eb01d6 0x23d4209847b117a 0x11fa03ac9a700ea) (w 0x2a5c03a40eb8966 0x99405b4075934e 0x1ebc48440b784da 0x6ac2ca815c84db)) (q (w 0x9141398a30866b 0x2422209c74b0676 0x316445e447b80ea 0x2c347ed8baa8967) (w 0x171c481462585da 0x1d43dc826d0fef 0x4c4094480188f6 0x2d02094c0d10012))) (q (q (w 0x3b7a497c31b1522 0x9324ddc6a7057e 0x1b643314a079e06 0x28b602b8482943f) (w 0x28e615f820b0499 0x103a529c3c316f1 0x1ebc3fb4a85835a 0x2a5e579863e8fef)) (q (w 0xc5a59cc5d511d1 0x3d3a08ac115160a 0xf475a4b798a42 0x37225bec32d0ab6) (w 0xc45794c598e82 0xc74579c6430c7e 0x166a630c7170e36 0xbbc5004c918f5e)))))) (q (q (q (q (q (w 0x2c14500c31b062e 0x37de2f589a49b93 0x190272bc28d0f11 0x2bca74dc6b90856) (w 0x18ca6c3cd871722 0x2ff45034edf85fe 0x370417989bd09d2 0x1e0a503c2111bd2)) (q (w 0x1840a3478387b2 0x127426f84749b83 0x1b1c3034de98932 0x3bee1eb85509ddb) (w 0x3a79ac01d148d 0x15c0a54f6196c2 0x3e1601b86569ec7 0xa5410f4f9b8906))) (q (q (w 0x17442df8a0e9f3b 0x2dde3508b769f4f 0x30da5fac39117e9 0x125a61bc32b0512) (w 0x9327d6c0570886 0x12361088a21091a 0x2b32747c4551d1d 0x110c7764fbb8402)) (q (w 0xc1c1cd81d29ddb 0x3cdc0e94fbd860a 0x138e27184ac9e6f 0x97a173c3d105cd) (w 0xb7c5454fbf943e 0x3f0e13483ac9517 0x240a1b3c3671179 0x32ec6a84fc58f5e)))) (q (q (q (w 0x3f1e2c888fc9977 0x8d2322c1c50c89 0x13fc5cd4fc98552 0x2b5e0cc8ad69737) (w 0xc227e5c1991c89 0xe9c44c4fcf8722 0xef61de88f6874f 0x3a7eac6d70c0d)) (q (w 0x79c3214fd988d2 0x19f447a4ff38866 0x1cc45855001920a 0x1efe07087be9617) (w 0x361e1ab81df1b0d 0x1afa7eac4611fa9 0x1e9c48446bf8856 0x3b1e3a78ec6a007))) (q (q (w 0x12b26bdc6d71af5 0x19cc64b50058a0e 0x3c3e1eb8f0e992f 0x18fa803c18d11d1) (w 0x1dfa804cadd04e2 0x7c4776500b8ed2 0x1e1c1e98b62a01b 0x305c12f500f8f16)) (q (w 0x354e3428d52a023 0x32ee38e875b1975 0x1f3a809c4f90c29 0x21147be50158f86) (w 0x406652a8160a02f 0x66c583501b96e2 0x407e1708a0ea03b 0x2da2810c1a702b1))))) (q (q (q (q (w 0x70418146e38dc6 0x5be2d9816ea047 0xe3c06e85b50a71 0x8ca06ec2f31566) (w 0x1e400745b580c6 0x30460168c10a04b 0x329a5edc2ed17b5 0x15dc32d4ca78e9a)) (q (w 0x3bde1768ef68cb7 0x27fa6e3c3471b8d 0x1a6c74d49ff82e2 0x3f563478fd49d37) (w 0x2ab2746c3511d19 0x15dc78d4aad8ce6 0x3fce39c8ff29e37 0x35ea60bc74f182d))) (q (q (w 0x19dc7884d7b8d1e 0x3be63a58ef89e23 0x174a749c73b1d25 0xd1c50c45d38e36) (w 0x31863858c609433 0x361a246c6970919 0x7fc57e4d878e72 0x13c616884f095fb)) (q (w 0x281a71ac0051c69 0x11341034a078d22 0x1cd41e18a14840f 0x12442478a38a04f) (w 0x97c2a584c1087e 0x2413c81eb05de 0x1c9c2a7863b1aea 0x1cd418d87210efe)))) (q (q (q (w 0x9e61e18123062e 0x21ca247c6711d11 0x143427844918072 0x19c65b08d5889e3) (w 0x3dca439c71d0efd 0x3b2470e8a0709d2 0x278e34d89e2940f 0xc1a51cc0810935)) (q (w 0x66c45d4d59838a 0x2c9c24b4d75832a 0x3a262e488ba964f 0x125a764c1951a41) (w 0x2140ad4f7380ae 0x40ae2d98180a053 0x300c29080f716f9 0x2ff4104824c96fb))) (q (q (w 0x1cd442583b51522 0x28065488a0097fb 0x247a816d00100e9 0x40be664891d0cde) (w 0x40c645f867711a1 0x40ce49186771339 0x156257bc3ff15ed 0x40343c650358bd6)) (q (w 0x40de2f58aa51e42 0x1dfa81ccd7b0959 0x122456c503b8e62 0x1c5c392833c8913) (w 0x354c13a8adc95b3 0x17c45be503d8c3e 0x32664d38c9916fb 0x267281fc4431631))))))) (q (q (q (q (q (q (w 0x262a820c9990cde 0x394c48149f993f2 0x240a821c7a918f6 0x3e45315045a06a) (w 0x41263248556a08f 0x269a500c7351401 0x19bc4754b7d96fa 0x19ec3378966a097)) (q (w 0x259433a8992a09b 0x3c0c770504fa09a 0x3b8612e86d91c16 0x224a781c2e3060d) (w 0x32366468309039e 0x2114828c5a50ab1 0x41560178548a0a7 0x23fa82bc43b165e))) (q (q (w 0x14945525059a086 0x19c27b847d1abe 0xc141e78aa6a0b7 0x31340a24aa7880e) (w 0x29f282ecf81117a 0x22a282fc61f0d12 0x1ae0a588f500d6 0x357a830c29704bd)) (q (w 0x1d3c72a506389ee 0x3c643034e558422 0x40d437f87870d8e 0x1f3c64650658bd6) (w 0xe561ca8c4ea0cf 0x10fa627c2e3019d 0x1a448325069897a 0xb84182506b8422)))) (q (q (q (w 0x19ac3928e0ca0db 0x26a422186c7079e 0x1d3c2ac855d1c86 0x1b1c78b8f22a0df) (w 0x1ffa78bcf831d66 0xdcc7bd50718a4e 0x29641448f7904d2 0x282c2a8832b028e)) (q (w 0x4034721507385be 0x41c2806cac91c0a 0x38ac702855907ba 0xc24131840aa0e3) (w 0x17ac80650758736 0x41de3498b28a01b 0x40de2f589a9206d 0xcac83cc03d0ab9))) (q (q (w 0x41f60348acea0f7 0x36da0d8c1b111c1 0xad411a4db78b0a 0x420621a84aca0ff) (w 0x1ff2841c19b080d 0x15747218bd709a6 0x421603081488ffb 0x390c26980391d69)) (q (w 0x17ac07280f50aba 0x422628f8558a10f 0x3842a9859f1406 0x3272845c5eb0c16) (w 0x11dc47d8647210e 0x410c7c088ff2116 0x1eec7f0505da0ba 0x421e41884269fc3))))) (q (q (q (q (w 0x120a82ec7ab20b9 0x417447b508b8962 0x156414889a8a0bb 0x23ea846c7fd1c86) (w 0x70471b508f9df6 0x41e48384e37838e 0x1e9c82e50719c0a 0x101c1e98c00a0bb)) (q (w 0xb7c71b50798816 0x424652484ac9c6f 0x2fa82ed05d18f5 0x424e21f802d004e) (w 0x425618181c1100d 0x40a84bc5ef20a1 0xc0a84cc7b70fa6 0x22f284dd0990032))) (q (q (w 0x149c2ac505da0ba 0x2aaa84fd099213b 0x26fa850c3dd03e6 0x4b465650a3805a) (w 0x12f42714cad86a2 0x21e4730830889c7 0x42963988d529cc3 0x3622853c2df1e95)) (q (w 0x1adc217869b1bba 0xb8c63b4d898e66 0x14bc2a34c778612 0x1a1481e4ddd8e66) (w 0xcea854c6b7207b 0x155a855c7190e4e 0x63c0a250ad8e06 0x22a427f88fca15f)))) (q (q (q (w 0xd5c0eb8318a163 0x42d62c689d8a167 0xfe612c825b07f1 0x2a92584c2591611) (w 0x7c45db50b78e0e 0xa0c63550b98676 0x21c62088870a177 0x26ca85ec1fb176d)) (q (w 0x14944d149b3823a 0x43063fd8896a17f 0x2a6a6d2c58d1b49 0x49a861c1fb0896) (w 0x1bc45950c581a2 0x432628f89a2a18f 0x1f0a865c3db1015 0xb8c00d8c010f4a))) (q (q (w 0x21e4184870705c2 0x6e33e81c71e96 0x2f3a858d0b10c29 0x6e0ca839d0036) (w 0x72420e8069003d 0x23b40c788d0803f 0x433e1ca8ed4a19b 0x433a868c2ab0811)) (q (w 0x211462e48299052 0x268c5904c5d8b7a 0x2362867c5250ec2 0x399462e50d3832a) (w 0x1bc83f4c5d8c2a 0x43561ca840aa0ff 0x28e286bceff1a8d 0x186c64d4a398b1a)))))) (q (q (q (q (q (w 0x102c7c68394a1b3 0x211462d82b51b26 0x12d431750db832a 0x19f430d90db0962) (w 0x17062e0909e896b 0x316c50783a11bfd 0x22ea86fce6521bb 0x237646e88df21ae)) (q (w 0x185475e85bd21bd 0x434286bc5eb09b6 0x16342a350d187b2 0x433c28150df885e) (w 0x3df47328855108a 0xad420386151d7a 0x140e2f5840b0562 0x357a867c7991661))) (q (q (w 0x3cc282dd05b17f2 0x416c86b83d91892 0x16f475e86151cca 0x154c3cc89231662) (w 0x416e45f8b31832a 0x2f2e61c8bcb030d 0x32cc61ccec30bbd 0x1634844854a9d87)) (q (w 0x3d2c63b8878a113 0x270c83d4c77838e 0x32da86bd09d0f8a 0x43860a2814900be) (w 0x29825fcc06517f1 0x11444e850e380ca 0x439e7328614a1cb 0x12d42478de7176d)))) (q (q (q (w 0x5dc0bc801e896b 0x7e0ca8ed521ae 0x252c6a3801117ad 0x7e00d8937003e) (w 0x1a3c5f184691471 0x7c4b6858d1dfe 0x129444a84b5133a 0x3af440c88451092)) (q (w 0x65430a84f50b7a 0x42d200fc01b126e 0x13dc2ab896d0a3e 0x6c49b801f0996) (w 0x317200dc1950c2a 0x65475e801f89b6 0x5e43cc801a82f3 0x170200dc8f51896))) (q (q (w 0x3b645498235006e 0x1dd461c44b5838e 0x2f5e00d85c1a086 0x2f2a46ec8dd11c5) (w 0x41445eb4bcba112 0x1bf430d8b2097af 0x32cc25b862f0386 0x2f5c63d862f8976)) (q (w 0x2f5e47a867d1896 0x11145f384b51255 0x2f8e24f81410cfa 0x237447b83c31795) (w 0x2f8c52584b51256 0x219c434888d1802 0x1ccc82187750bbe 0x127c0a088f50cfa))))) (q (q (q (q (w 0x439c0c484db0946 0x2f5c00d8799121a 0x27bc552401b9896 0x243400d84cb099e) (w 0x3a9200dc79917ae 0x6c25ac5530f32 0x219e265855c8037 0x235c2de8bf921c2)) (q (w 0x6540bc8ebd0c2a 0x154c3ba87991d4a 0x5e6625801b11ea 0x24322e0d0510b82) (w 0x17043cc86151cca 0x48c1e1880e911b 0x1b24872480f8e66 0x22ec407905d11a2))) (q (q (w 0x22340c4819b11ae 0x312c1fd87530b82 0x5e400d88f50cfa 0x18bc46b45c18f32) (w 0x170424f8ebd0336 0x6c47a867d1896 0x304c49b449f8f32 0x3b0c39981bf038e)) (q (w 0x17ac2f485e511e6 0x410c3ba8799093e 0x19f462583fb0ea6 0x6e0bc801b11ea) (w 0x7e0ca85eb003d 0x5e60ca839d0a05 0x437200dc01b1209 0xad420483d307b2)))) (q (q (q (w 0x17ac2de861518b6 0x17ac873449f8336 0xe84158840a8b83 0x17ac0ca8ebc8743) (w 0xf8c36386fa8c5f 0x1a1430f90a92012 0x3cc3c343e38d6e 0x203e37f89a901e7)) (q (w 0x38c02f8fa11d69 0x2fe42ad81450292 0x45c2a4488d894a 0x1a422587fc91bb) (w 0x1e1c148848717ce 0x153c20889a90dfe 0x45c84447fd8a3e 0x10bc2c688dc93df))) (q (q (w 0x354a46ec96d11e6 0x7c4864bcb837e 0x1734625879911ea 0x3af400f8c8097af) (w 0x36e434d8d8497c7 0x304e2178eff21be 0x27dc1f182f918e5 0x102a48fc923123e)) (q (w 0x243459082b1193e 0x155c4d1847d123e 0x13dc73185250b4e 0x6c39990430eea) (w 0x13d46258ebd17ae 0xbec384491f8c2a 0xff4328864d045e 0x24a41f1850312ce)))))))) (q (q (q (q (q (q (q (w 0x28fc7588fc10aae 0x398c49d85250b4e 0x237447185c11496 0x3af427a891f122a) (w 0x1ccc82187750c2a 0x312c3cc8bd70036 0x304c2a987991d4a 0x2f8a17dc01b0e66)) (q (w 0x7c46b8bf920c6 0x18542de879920b6 0x326c86d43e39d7a 0x7c30c861f133a) (w 0x1adc34d905b0c7a 0xf8c23b842f0f32 0x6c39986151d7a 0x7e62585bd05f6))) (q (q (w 0xf8e4b68b2b11ad 0x140e2f5879920b6 0x17a44468f6d1de5 0x110c59345a797f2) (w 0x39f42e685a68c9b 0x18f40df861f133a 0x1a6c7f7905b11ae 0x17ac2de87990d6e)) (q (w 0x140c217850308ee 0xbec00d8733003e 0x219c61c401f9896 0x3af430a90430eea) (w 0x169e81a890c8a07 0xf0c60e871f1b15 0x140c29285a690cf 0x433a281c01f0f32)))) (q (q (q (w 0xf8a446c5030aa6 0xc247fa43e38bd6 0x362c07081230722 0x18f40df871d1d76) (w 0xf8c217869b1fde 0x1dd43cc86b711e6 0x140c44685eb0e66 0x7e00d82fb003e)) (q (w 0x5c29380630f6d 0x3b5c4308557090a 0xbee61c85df088a 0xf8e225908d11e5) (w 0x1e6439987fd1219 0x8648324503822e 0xf8c28185a68bbf 0x12dc23f848700d2))) (q (q (w 0x654821877505f6 0x1e6447a8c4b003e 0x23b45e5823480d3 0x30042ae844b08fa) (w 0x241a17dc8f309b6 0x300411a81bf1aa6 0x112c23e890d09b6 0x120a1f1c6b70e66)) (q (w 0x153c208887520fa 0xf8c2ab851f0a4e 0x211442482fb022e 0x1ccc03484f709f6) (w 0x23d4625801f032a 0x41443cc801b0d6e 0x13c4256406991fa 0x7a44538da50102))))) (q (q (q (q (w 0x46c08b8723001e 0x36246ee863d023a 0x16346df869b1fde 0x1ccc35b8069085e) (w 0x7c0ce81950036 0x10bc77e40699896 0x7c0348e2285f7 0x2eaa00fc4b51896)) (q (w 0x10ec52a874f0692 0x18f450689291276 0x25b430f81791496 0x1a0433683fb1842) (w 0x6c3998c1280d3 0x5e403488e282f3 0x1e6462587332086 0x23d4340801b0d6e))) (q (q (w 0x1a0447e4069803e 0x45c17d88f502f3 0x1a600f801b00d2 0x312c45f8b3111b5) (w 0x170424f42fb80d2 0x238c4b683e38c5e 0xf8c476449f918e 0x18f430f903311a2)) (q (w 0x19dc336849f085e 0x1ccc17d8d750d02 0x1e64034801f1896 0x417217dc01b0d6e) (w 0x154c610859f10ce 0xf140f443e38ea6 0x3aec6c581210246 0x10bc7f7863d0e3a)))) (q (q (q (w 0x1ccc35b82fb07c6 0x7c336801b0c16 0x5cc52c401b80d2 0x426c52c401f82ea) (w 0x31ec52588fa80d3 0x26dc48342fb8f56 0x6c63d88f920d6 0xa1476243c585f6)) (q (w 0x16f41ce8bcf080e 0x127e8288c3887c7 0x439c47d84db07c6 0x2ff21f1cebd0c2a) (w 0x249c04986a9023a 0x884511894d1272 0x1aa478c849a89e3 0x140e49489d70126))) (q (q (w 0x28041408ec521a9 0x16f44228503023a 0x185427a8ebd21ce 0x13c426d82211446) (w 0xf143ba904307c6 0x31ec00d87ab05f6 0x1dd48738ebd093e 0x2f421f1cc7b2086)) (q (w 0x24c7178de11e1a 0x27a44a689e51272 0x27bc46c449f8442 0x62424f819511fa) (w 0x410c17d83c507c6 0xbee3d5801b0e66 0xbea1e2ca5502bd 0xa3468842fb896a)))))) (q (q (q (q (q (w 0xf8e2478bb71032 0x121423f8017084d 0x127e1e88802891f 0x13c624788351de5) (w 0x1cc3e58e830f75 0x3e2c23f8485002e 0x1c7433540738896 0x9e613c88f68a07)) (q (w 0x169e07a80e50f89 0x157426585bd196d 0x3bca317c6151d7a 0x38c567862f0b9a) (w 0xbec45e40e38026 0x203c86082048c5f 0x243472184d30ca2 0xf42ac801b0442))) (q (q (w 0x38ac70282890aba 0x8163cc8ea30f32 0x1ff6351842f092d 0xd1c1e08aff1521) (w 0x3b3a430c74b05da 0x5140a4852701ea 0x219e2ae84550ab2 0x51429280f5196d)) (q (w 0x255a43acebd0ab2 0x81447c488d8f56 0x13e401c8874840b 0x185443381490aba) (w 0x38c29387d890cf 0x15642ae80130072 0x219a071c149028a 0x18bc00d8221136e)))) (q (q (q (w 0x3ac2433c8f70eea 0x226c7318a3f152a 0x26742e090531ae2 0x3af443389310f32) (w 0x410c3ba8c4b0c2a 0x12d417d905d0c5e 0x410c3ba80e285f7 0x38e17d82f90c5e)) (q (w 0x212a25ac6a314f9 0x1ccc1028861163a 0x3a94317801b05f6 0x18bc626855301c6) (w 0x38e33789048037 0x8164ab866f12a9 0x231217dc67511f9 0x19ec4a645c18f56))) (q (q (w 0x19ec475462f92aa 0x255c33a894c9097 0x219e29784ac90c3 0x25b243ac0f11f65) (w 0x231a46dc99d0cea 0x3f3a46ec8d10cea 0x1ccc75d877f01c2 0x430c48349158e3a)) (q (w 0x275e2258b00923f 0x6e3d4801b1205 0x124a4f4c11b1b09 0xd0a4f7c49d008e) (w 0x30245c549f7808a 0x283668482e69403 0x157254ac0e50289 0x6bc28c4aff88aa))))) (q (q (q (q (w 0x2d4c3c2855c8a33 0x19c2414b019e46 0x3a4443787bb082e 0x157429284d70bea) (w 0x112c7c5855b16a6 0xf5c78b44179d0a 0x21be1ec84048beb 0x2c8e0778b230f85)) (q (w 0x8441a3874f1e49 0x26f414d8248964f 0x3c575825f171a 0xa6e38d82f105de) (w 0xada598c01b1211 0x6c8014bcb98d2 0x2f460388c9c979f 0x229e0ca819d114d))) (q (q (w 0x2f5e3b183db0f15 0x45415e8a6d0489 0x2340d3809d03ba 0x4d47334a6d86ba) (w 0x71c33f8d6297c7 0x30267a0833897fb 0x2e8a609c0891f1d 0x19dc3294ba3824a)) (q (w 0x313629a8d2a983b 0x3b2a5e0c6d71781 0x96425385110dce 0x316e0f98f6a8dcf) (w 0x426262ec6ad1689 0x2b3c4248fed0b86 0x15244f4854698d3 0x343426690ac93d3)))) (q (q (q (w 0x32060ce861498e7 0x1b5c2af8b6108e1 0x157e3318667067e 0x39407a8c5b0655) (w 0x7fc5d34c9f85be 0x1984029821a974f 0x6c4a84cb78cc6 0x6c47f4d09929e)) (q (w 0x34ae0cb88a89a23 0x3caa6a3c0530685 0x410c6884d638e16 0x369622f85649b13) (w 0x8d26eecb5d001d 0x71c0388acb0506 0x137c25f84ac9bcf 0x18fc13b8adc897f))) (q (q (w 0x38be82189009c57 0x36962fd85791b49 0x11025cacb950959 0x1812731c49b0d36) (w 0x16be2b3856b0b5e 0x155a4e6c3ab1399 0x512732ccf51dda 0x2a6a733c1490026)) (q (w 0x102a100c20108aa 0x66c748c2b10746 0xe8c1cb8eb69d47 0xbcc50483f69d63) (w 0x3ad619c833f052e 0x23f4761c08f1151 0x14c1f24ec582c6 0xea48114ecf9c1e))))))) (q (q (q (q (q (q (w 0x79c5c98b2e9dab 0x3b66134822e9daf 0x195a776c5bb0949 0x3bf60a480370072) (w 0x359639d81231ac9 0x14d417a813701bd 0x322e64584089e1b 0x52417280371599)) (q (w 0x322c194832d1cce 0x410c49e4f199806 0x1d44a84f25927e 0xe94495831a9e57) (w 0x4f27b5c2f90722 0x3174320413d81a2 0xc2418281bf0e02 0x12f435e4c5d873e))) (q (q (w 0x3a343ee44bd894e 0x32b41a882110496 0x410c00d89708d7b 0x3a361cf83028fbb) (w 0x3d3a750c3571d41 0x115a5fecbfd0e06 0x99c1174cc5998a 0x42920e1c1c3192e)) (q (w 0x168c2ab4f4f8d6e 0x12dc0754f6d8a4a 0x3ece25d8ee881d7 0x15aa1c6c38d0be5) (w 0x1d4409a865b1a6e 0x11fa69bc5770a5a 0xe32686cd0d088e 0x13445074fcf8d92)))) (q (q (q (w 0x3e560768f949feb 0x207a804c4df08e5 0x3e45fe481f87b6 0x1954681865297fb) (w 0x39160cb8e449a07 0x3c4811d0970bb1 0x1f0a81ac86901f2 0x151a073c0e701ee)) (q (w 0x1a4c15040f78e76 0x1cec50b854ea0a7 0x3a2e1768e8aa0b7 0x151a829c74120a5) (w 0x16242a450638b16 0x42262fd8d96a0fb 0x156a84dc5f91b2d 0x1cec6a546ff8dfe))) (q (q (w 0x290e0988a429a97 0x1eea6a6c11d1a99 0x3e3467e47bb81ca 0x67459d4cfd8c36) (w 0x42962e389a09677 0x175c50750a9a086 0x1d0483b50ad8b86 0x42d62358bc0a0ef)) (q (w 0x2f282ac03320a9 0x1272272c0c709ca 0x17a42ae4cc7998e 0x433e0388cb4a183) (w 0x102a675c73b19d5 0x2292137c26f04ce 0xd3452b50d58c3e 0x33ae2988ceaa1af))))) (q (q (q (q (w 0x3d462dc39918b5 0x282c54e8ed501ca 0x3c2286dc2df0656 0x3bc41450dd89a2) (w 0x439616f8e8ca1c3 0x1f0c4088059056d 0x101c142880b1006 0x1a0479e40598816)) (q (w 0x43a62c28616a1cf 0x61a608c2771821 0xca20c0c18115d2 0x12c42134ae9986e) (w 0x391e1a78e46986f 0x2662875c5f91bb5 0x10441848c5d0c56 0x267c03a8a3b0cda))) (q (q (w 0x2cfa315c39f01f2 0xb541234b3f8b06 0x45c83e50ed86ae 0x35601780d4a0fb) (w 0x58c2a580271659 0x43be0d5907d1a86 0x152a34fc69f1ba5 0x374e29d85cf1256)) (q (w 0x56a878c4350a91 0x1bc78850f38226 0x359e2378d66a1eb 0x2e1667a8b850aad) (w 0x42d217bc2f701bd 0x1ae43bc50b58e9a 0x43e6256908121ef 0x43ee0338061159d)))) (q (q (q (w 0x159287ec737087d 0x12d287fc52d0aee 0x1d4469844b583c2 0x383c76784709a63) (w 0x440e35d8778a203 0x44162a490fd0a95 0x3282883c6e90efd 0x32ac24c49c19382)) (q (w 0x37be2538deea213 0x28e21680a3098d 0x1e2a216c6852169 0x134c23f40f381e6) (w 0x42d62f684f70f0e 0x1172885c19b0815 0x117623f84870072 0x360a054c27b0151))) (q (q (w 0x66c690427b88de 0xbd409b833e9a43 0x118c3fe4d838ea2 0x46c5e1510d8106) (w 0x443e08d8f7e9787 0x44460d982d9018d 0x15a251ec1171479 0x3e343c451138e9a)) (q (w 0x283c1d183dea22b 0x1e2c67a82911fd2 0x20ae422882b0eba 0x3c7e2a38f1f0b6d) (w 0x348488bc2650811 0x44660cd83d71e32 0x3c6288dc00b137d 0x1cb48314f1984ca)))))) (q (q (q (q (q (w 0x6be0d78616a0c7 0x44762188c450fa1 0x186c6498efd1599 0x1eee07a87ba9927) (w 0x16046e584652211 0x132e2658c72a213 0x31ce1c0827320c1 0x1c2c5f65061848a)) (q (w 0x545054bed8e1e 0x299288fca6101ea 0x333477084a709be 0x35443928cf9057e) (w 0xd7c83b86a7169e 0x5c2114a658e82 0x11c42738ce08847 0x178425085da99c3))) (q (q (w 0x1d3c2348fd68943 0x97c29b8a7e8bb7 0xccc3e345e1895a 0xd0a3e3c2ed0636) (w 0x1d3c10a8b69054a 0x12b45df847094ff 0x187c45284e9177f 0x14dc29a800d0e72)) (q (w 0xe04198831a9dc3 0x40e421e438185da 0xc44321863f0982 0x187c3a780dd1752) (w 0x14c438f800b0e72 0x36e29b80db0a6a 0x36c1c08ee10cc5 0x1ce430f874f01ae)))) (q (q (q (w 0x13a409b8bbe81af 0x3445286630686 0x35c39483890ee2 0x1ce43a7861f05da) (w 0x18fc260903881b7 0x2ea41898af30c86 0x36c3e3811101a2 0xd941c287710712)) (q (w 0x187c3a780d70e52 0x97a06bc73905da 0x1ce430f82151a9e 0xc4c6fe40db81ae) (w 0x34453f833f04be 0x36c06b873905da 0xc7a06ec74f0c3e 0x1ce40f2863f04fa))) (q (q (w 0x36c06e8fbf04fb 0xbb430f874f01ae 0x97c29c8bae81af 0x2bcc35d84ab063e) (w 0x79c7f9863f08e2 0x86400787390012 0x1d3c331866116d2 0x36e06b82ed0c3e)) (q (w 0xc457985db001d 0x187c0f2827d0c86 0x37606b873905da 0x12a421e86e90c79) (w 0xd0c1c487290a72 0x176c10c88a500a2 0x1ce4176861f0e9e 0x35c00780db01ae))))) (q (q (q (q (w 0x37ca13ec0dd04be 0x1ce430f827d03ce 0x3fcc238427d81b6 0x29fc4528051001e) (w 0x187c13e82150dca 0x36e06d80d705da 0x12b213ec7391a9d 0x1ca429790811582)) (q (w 0x11c402883430712 0x97c39c82ed0cbe 0x36c30f8c1704fa 0x3a189c6d70e9e) (w 0x2cbc007436583ce 0xe1610c838186ca 0x187c06b83130cce 0x198a189c74f01b6))) (q (q (w 0x36c06b861f070a 0x3fcc00740db8e9e 0x187c06d83130bb6 0x35c1c040db81ae) (w 0x1a0424143138c3e 0x11bc7eb438180e2 0x10e465f43858e9e 0xd943214389801e)) (q (w 0x37412f8adb0712 0x1d3c3338661042a 0xc4c06b873905da 0xd9630f80db070a) (w 0x10e42568adb2021 0x37400781e70c86 0x35c39c82ed0e9e 0x11ac30f83850626)))) (q (q (q (w 0x2af206bc0db06ca 0x1a1406b40db8a66 0x7941e0831e81af 0x7941f640dd8e72) (w 0xc4e39c83e91606 0x2e721b2c1311739 0x28745d543898272 0x18f21e0c2ed161a)) (q (w 0x68221cc7372102 0x129413787ed0baa 0x84473241a1941e 0x155c67a864911a2) (w 0x10f603a85210cda 0x1e2a238c2670809 0x221c40b8bc509ae 0xe7c3ae84710d66))) (q (q (w 0xe7c7a185d10b7e 0x135c2d18a8888e3 0x10143c58789050e 0xe7c3ae8b450976) (w 0x14e61798a268a6f 0x8c6a887231a49 0x126428d86ef012a 0x2562c5868f0926)) (q (w 0x440a324c58d1825 0x2b3a32fc737085e 0x198a372cbf918ae 0x31846bf8b4d15da) (w 0x187c39c81df15e6 0x2a1a3b8c69106ba 0x1d743be885f0976 0x2f144d284d70b46))))))))) (q (q (q (q (q (q (q (q (w 0x2296383822a8f8f 0x289e35b869b1f25 0x192e791864b0659 0x23da53fc7371ad1) (w 0x16ec75f4a879aca 0xcaa55ecebd0c2a 0x3fb2560c3291bc6 0x3ac5b14aed9866)) (q (w 0x1014133877c95e7 0x14945794b4d8746 0x28041ed87851346 0x3adc2ae4af38896) (w 0x26941488cf496d3 0x12c14f821a973b 0x198430384f30e9e 0x2cfe3a18b3e9753))) (q (q (w 0x26ca35fc7310d7d 0xee485949b38e76 0x2efe39b90de975f 0x27ca5fcc1251dad) (w 0x1a145e049f38b0a 0x304e299909a9783 0x28f234fc58b0d3d 0xfac1894a3d8b12)) (q (w 0xfae33c89d68627 0x17724ebc1311c8d 0x130425e45dd8cee 0x70e33981c2897b) (w 0x4302619c34f1cdd 0x19e48674c61888a 0x353e0728f029a4b 0x322a4f4c73713d1)))) (q (q (q (w 0xc48514c8b87aa 0x157e3a7855e9acb 0x324a6b4c66f1df9 0xa640584c938cde) (w 0x266a05fc0c7017e 0x241a14cc96b0cea 0x19bc4cb40e381c6 0x19d44a24d7f9336)) (q (w 0x124458c4de39276 0x124651d84b7028e 0xcac505822720e5 0x89e03a80f905be) (w 0x3e46fecf7518b9 0x37f2723c0750cda 0x6026fec0750cda 0x17d44d049af935e))) (q (q (w 0x383c7f6895b1292 0x410c58c844308a6 0xc741ab80750cda 0x21dc44280e11dde) (w 0x11dc31182210d06 0x9f414d80d70c8e 0x1d4336861f1fe6 0x43b21abc73903be)) (q (w 0x9f40ef83b115d6 0xd5c51d44538c3e 0x3f721abc79b0822 0x36d418e4aeb86ba) (w 0xe447a14db58822 0x235451d80e1063e 0xd5c6da835d15d6 0x354c208829b0d5a))))) (q (q (q (q (w 0x77c3cd827d1fe6 0x1d433690430e72 0x94451d429b8c3e 0x17c47f6890a84a3) (w 0x410c3eb84430aae 0x1d746ca43578a42 0xd5c46a88c31182 0x2062575c5212086)) (q (w 0x17442d08d958be2 0x235423084ad087a 0x410c57586bd1c3a 0x1a0c440885b10ee) (w 0xa6c32386230442 0x3a6c03a866d08ee 0x24dc128894a9b6b 0xd6435e84110f42))) (q (q (w 0x1a0c4428db51fba 0xa6c32386230442 0x94603a866d08ee 0x26844a590e512b9) (w 0x1ecc6568357126e 0x17446ca4357a086 0x235446b8aeb087a 0x21ec0074359a086)) (q (w 0x3c2ed8aea8d7b 0x1d433686bd11ae 0x2bac2f7843c8bb7 0xd5c46a88d706b2) (w 0x7843d090430bb6 0x21dc30f8251037e 0x884341888110b6 0x191c311847700ea)))) (q (q (q (w 0x89c4a542518536 0x188c2484227926e 0x17bc6ca435781f2 0x410c49a89a70ba2) (w 0xd5c064800e86b3 0x84c108822706b2 0x188c11086831102 0x94414d864708ee)) (q (w 0xd5e03a87a103c2 0x25247f685f11cc9 0x1484821835915e2 0x39e221ec0750cda) (w 0x3872248c3e9069a 0x220421e85dba07e 0x188c110868310ee 0x10f6323847700ea))) (q (q (w 0x257412f82f30921 0x2684113862b182e 0x1e841ab843d126e 0x410c3a981bf03b6) (w 0x187c32380750cda 0x91a1abc2510536 0x18ac4ae82d5069a 0x2f9410889371342)) (q (w 0x1e84113443da086 0x1d43368753087a 0xd5c128829b0c8e 0xd5e3d98938844f) (w 0xd6482189491c8e 0x220412882270536 0x1d431182210d06 0x3e4839864708ee)))))) (q (q (q (q (q (w 0x220414d822706b2 0x1d431182210d06 0x176c128864708ee 0x19b481f90d4844f) (w 0x325454f425180ea 0x28ec6fe890f1182 0x62441b81b106f6 0x2c620d8c6230c16)) (q (w 0x654f80011e12 0x16c0d0429b8ba2 0x3d0c60083d9045a 0xbf417f88c508e2) (w 0x182c07c82e11c4e 0x3d9a02dc845094a 0x249c4048fa51dea 0x1a0c38480cb00b6))) (q (q (w 0x21fc42788951476 0x212440c88450536 0x185c2c988171036 0x17c42ea87b30362) (w 0x17445c285e30bde 0x9440f88ffd0eba 0x148419180d70e9e 0x145c23b80750cda)) (q (w 0x89c30f86470c46 0xb7c2fa892680b7 0x1c2430b85930cca 0x3fb42f1884f0362) (w 0x11dc03a866d0ab2 0x89c32386230a2e 0x28ec02d875d0ba2 0x68629085d50b7e)))) (q (q (q (w 0x6844d385ef0001 0x1744323862308ee 0x242c3d985211f6a 0x11845d44001a086) (w 0x6c621590f68343 0x3c15087151491 0x23842218f09006a 0x269c2fa855b0bc6)) (q (w 0x191c03a866d0a42 0x3ed42e884770b42 0x2a7c51d422d8a42 0x217a001c0030196) (w 0xc4048e1906ea 0x211442788950e12 0x946424881b1032 0x1754323822d1272))) (q (q (w 0x1d742e88fb50b42 0x185a116c52108ee 0x8b214dc593106e 0x182c14d422d8f66) (w 0x12b436b81a08537 0x1d433685590bc6 0x3ff411685210a2e 0xbe439c8ff30362)) (q (w 0x1d4336805b0002 0x6113861f0c46 0x1bec3318295196d 0x68617a8dfa80b7) (w 0x4113c7a11219 0x182c3ce89a68003 0x241a116d0431342 0xbf647a82a18cee))))) (q (q (q (q (w 0x129412a84551ddd 0x192c64c435992ae 0xd621bdc07507ae 0x1d44ab86770ba2) (w 0xd664d38b1909a2 0x10f64ab86771225 0x2b4a14dc5d50535 0x1b2c40b8b631d62)) (q (w 0x190222ac845105a 0x11c60ef8e010f7e 0x11c41c886ad1e85 0x412467a447198da) (w 0x1e842df822c8923 0xd6449c422d9ffa 0x192e1d18dfe86b3 0x1ecc1ac837b11f1))) (q (q (w 0x11dc31185bf0002 0x2d3422a43599ffa 0x1ecc4628ccb07ae 0x3ed41ac88c311a2) (w 0x8b43ae85bf0ba2 0x3ff400086230a42 0xd660008906845b 0x24dc6368b05199d)) (q (w 0x360222ac7530c56 0x24dc15f8209068e 0x235c4ae862b08aa 0x19dc3d087b31246) (w 0x1d4336875306b2 0x23da22ac22d1ffa 0x19b411684711c8e 0x1d42908ffd08aa)))) (q (q (q (w 0x3e8c713466591f6 0x199446288c11bfa 0x16fc2e88fb5094a 0x1d4336822d08e2) (w 0x19967fe84550a42 0x23444ab8e471261 0x19b429084710cca 0x1154116800100ea)) (q (w 0x391c12844719ffa 0x174431185bf11a2 0x9462908fb50eba 0x10f4128867711e9) (w 0xc8c000807508e2 0x3ff423b8455045a 0x1e84819422d8f66 0x155c24884430fae))) (q (q (w 0x8b47fe80010a42 0x145c14d400180ea 0x42f1822d1ffa 0x19bc482800186b2) (w 0x3dca116c075120e 0x19b451d81470822 0x94658c844300ea 0x155c2f1829b1215)) (q (w 0x148482187d70886 0x1ac47be429b8a2e 0xd663ae8537168a 0x40b214dc29b1179) (w 0xa6e14d843d8002 0x3d0c5a2839705d5 0x3d7c7d242eb8eba 0x1dec359826704d6))))))) (q (q (q (q (q (q (w 0x221c384800305d6 0x3fb440b8845109e 0x1d742e8895506f6 0xe29085bf1f6a) (w 0xbae7d280cb04a1 0x2c642218a2111f1 0x17d429087090c32 0xdee3ae80750cda)) (q (w 0x3df41758ef51789 0x2064422889506b2 0x17442908fb50b7e 0x17d41bd875d0642) (w 0xbae32380750cda 0x333438783471b91 0x3d0a1acc74f1442 0x2df470b86b1016e))) (q (q (w 0x249c0d283591272 0x38407c803b0292 0x9442218f090072 0x1fb442885011632) (w 0xbac47084a51032 0x16fc2ea8fb50ba2 0x1d433685210c16 0x8b4323851708ee)) (q (w 0x242c21e87b30536 0xc4cb403ba086 0x11dc82187b30076 0xa6c11686470002) (w 0x2b1414a86628003 0x89a001c7470e3a 0x142427940018002 0x238c33a88ec8077)))) (q (q (q (w 0x3f607e8a0a816f 0x1ce43cd81df152d 0x389c51d422d8c3e 0x176c49d84a510da) (w 0x39942e88fb50bde 0xb8c03a866d0a42 0x94610980351ffa 0xd444ae862b11ad)) (q (w 0x26844a58a07069a 0x211214dd0430aa6 0x3bac73282eb8bde 0x1d742e8870910ba) (w 0x9442ed893b1292 0x14843a990430536 0x188c32380750cda 0x3ed417542518426))) (q (q (w 0x1744384885d1cca 0x1d433685210eba 0x84c3118ffd0c8e 0x43d0825105be) (w 0x8b447b87a1121a 0x403a866d0a76 0x5e403a42518012 0x94612888f50002)) (q (w 0xa6e49d80d71251 0x1a0448880d7121d 0x2c44079429b8536 0x9445f042eb913a) (w 0x1d2128c00100ea 0xdee000835997c2 0x10f607f80ed18d1 0x1d451d84791631))))) (q (q (q (q (w 0x23f4290822a88ab 0x1ecc4a6422b8002 0x3ed42e88f9e88e3 0x1e84290896d0b7e) (w 0x11e6000822b0c8e 0x191c22a8eef05d5 0x1d742e885211f6a 0x2bb2248c4790456)) (q (w 0x252c2ad8255088a 0x1a0424889231caa 0x19b4290855308f2 0x9443d0800100ea) (w 0x956115837b0c3e 0x18fc01386eb049d 0x1e6c0ef822d0ee2 0x23da23cc61f0e72))) (q (q (w 0xd74248c455087a 0x14062e885211f6a 0x14ec28084790921 0x3ed403a866d2086) (w 0x8b2280c5d10a42 0x300c46087c50022 0x23141eb82eb0a6e 0x1d4336853b0a02)) (q (w 0x17442908fb50c8e 0x1d434088f50eba 0x24945118478845b 0x10f414d8e551186) (w 0x14ec2a9822d08aa 0x1a0430f866d2086 0x17442908fb500ea 0x19b42298490845b)))) (q (q (q (w 0x8b42e885211f6a 0xdec115825500ea 0x23d4113800104a2 0x447e80750d02) (w 0x8b67f282ea8457 0x241c821822b1215 0x447e80750cea 0x3d0c1358a9c8003)) (q (w 0x410c4b9422b8752 0x184777814484a3 0x98c31842558292 0xd141f4833a8537) (w 0x253c000895085d7 0x323c117437b92b2 0xdd41b98328887b 0xdd60878dbc86e7))) (q (q (w 0x79c0ef848900b5 0x354c30f874d0cc2 0x16e39c86850ef2 0x114e2ad90dd0ab1) (w 0xb1222ac35f18b1 0x6c4ba42c58a3a 0x17ec30b4479a086 0x13447d844898a16)) (q (w 0x133c2668cf48923 0xdf61be825e899b 0xdf2267cad9145e 0x133a1bec72505e6) (w 0x1962267c33d05e6 0x120a280c2890522 0x3c1a2abc485186e 0x22487945db8cfe)))))) (q (q (q (q (q (w 0x19963288e428c57 0x157a341c5811569 0x3522246c211091a 0x2dc463c455f96b2) (w 0x1bae1a587588d7b 0x85c303804d054d 0x1c9c5b647718d0a 0x1194796479b9786)) (q (w 0x39647498f508f3b 0x1f5e2978d768f7f 0x377a3f6c7111c91 0x2942404c1330b02) (w 0x19bc654481b85da 0x16fc2e88c52905b 0x157e2af83c090a3 0x3d0a42dc11702c5))) (q (q (w 0x2e7242ec6b11e4e 0x422c242485f8bd6 0x225444b881921f6 0x11a467148778da6) (w 0x21fe2228c3c90f7 0x209a21bc4370a91 0x1cac72e42d185a2 0x22062e58844904f)) (q (w 0x3d0a12ac2550949 0x1cdc6a9488584de 0x243e3408c069183 0xdf2488c09f1575) (w 0x349c3cb437d8e26 0x2aca491c71f0a3e 0x10e2492c25f158a 0x44c81446c38d86)))) (q (q (q (w 0x24a6389877e924f 0x1962498c4cb0949 0x14042048283050e 0x146c04887fc8cb3) (w 0x1ff61ea87c08123 0x381249ac045043d 0x13ac7a649379e26 0x10f60f9843c934f)) (q (w 0x23da503cb0311ed 0x6c48543b18762 0x304c84484ac9443 0x2ae05587d8945f) (w 0x9f23b0c76101e5 0x309a51dc61f0d0a 0x63c59548a5914a 0x2a5e2e4897894a3))) (q (q (w 0x1c4438c83490781 0x574046836a953f 0xf540824ab382b6 0x1fcc3ed81031806) (w 0x41600c81d30fea 0x9423edd07b213d 0x3e2454e42518036 0x2ad639b90f88feb)) (q (w 0x9ea55dd11d0931 0x1d9c47b4ad38266 0x5440a6879a8ecf 0xd246f5414d8e76) (w 0x35b4007415185da 0x48c52f479b8cd2 0x19445644aeb8e76 0x2c46717890a9607))))) (q (q (q (q (w 0x2db676a8f4b1a39 0x23925bec29d043d 0x385a5c2c9012086 0x2ea611589a50b96) (w 0x1b2c0ff8afd0525 0xa4a5e1c3dd0516 0xa2c36581ff1846 0x29244f8428b87ba)) (q (w 0x436a149c76d0bfe 0xa247e14a49838e 0x2f96195832906e6 0x21c63bd88710a91) (w 0x3eea281c5030f2d 0xb7c2a8832b0512 0xa2c7ac8a0e8f2f 0x304e2318492980f))) (q (q (w 0x206a61bc34511ed 0xeac7a14345868a 0x31a61d588d8987b 0x240463cc00111fd) (w 0x261c000897a991f 0x239c00088e49933 0x114021833891cb 0x1ae070806a995b)) (q (w 0x12b2362c2590d89 0x43ac63a4cb7a1d6 0x1d442bc813716ba 0x338e2c2828e999f) (w 0x23da693c49115bd 0x1cdc3ea4d49995e 0xf7e41283de8fab 0x36062f686cd19e9)))) (q (q (q (w 0x3d0c6cac26b0611 0x32bc47f4db58752 0x15cc617879a995f 0x23623cdc73b0a5a) (w 0x23dc2e385cf195e 0x171c5a14caf9216 0x1ecc65789029bbf 0x3f542564caf8f56)) (q (w 0x37f682c89009bf7 0x3d1a70cc4791301 0x200c1ef4e1d8b96 0x38be07a8f5487bf) (w 0x391e86887cf20f1 0xd4c378837d0919 0xdf630f8687182e 0x35c47b82dd1d19))) (q (q (w 0x1d04338448d837e 0x3642e78b328ce3 0xf3c7bb4b3381a2 0x19c40078b33067a) (w 0x40f47158033091a 0x1ba43ab8ad10c7e 0x35441be872b0e82 0x35c47b86870c3e)) (q (w 0x23fc2c788bc86fb 0xdf6485837d0b8e 0x2584297807119bd 0x25bc48c842f0872) (w 0x16c43b944398336 0xbd429a8d6b0ad2 0x10e41c28c451956 0x22f42e3890d1ca2)))))))) (q (q (q (q (q (q (q (w 0x18fc56e803304b6 0x209c6ec86e915a2 0x1cfc36b890b06fa 0x1b1c06b872b0e82) (w 0xdf6343861f1aa2 0xdf221cc6e31249 0x1ec447d88f90f4e 0x1db436184ac86fb)) (q (w 0x1c045a2448d958a 0x19c6821897c8b63 0x3f12361c5871205 0x384438437d86fa) (w 0xe8c40646e3905e 0x16c62d883048dd3 0x2dea395c1c71cc1 0xfc47b475787e2))) (q (q (w 0x20be39189ec904f 0x23fa438c35311e9 0xf64646492581f2 0x3dda568c39f080e) (w 0x3d407287c31efa 0x2b460cd908515a2 0x964532c6d914c9 0x2b4256ec1231b92)) (q (w 0x1b1437d4ad18642 0x19fc8428fe08d8b 0x52c07280f500e2 0x2dee0e380711667) (w 0x2da6590844516d1 0x1b5e36b846b0c0d 0x157e17681230abd 0x1c40cd81c71665)))) (q (q (q (w 0x191c01f88f7120a 0x23d47e28af506fa 0x23fa599c8fd117a 0x1a341a98901169e) (w 0x23fa66fc7f711f2 0x337c59983551cb6 0x1e9c48588f90fee 0x1d74568891c8fef)) (q (w 0x23e48358fc4923b 0xdf45e8891d0fee 0x24767e287b915ea 0x23e43468df11179) (w 0x1ee47e2838b123a 0x75c532491d91fa 0x166c2af8e1f19f2 0x1e9c7e2860b06fa))) (q (q (w 0xd2c3ac82ed0f62 0x1a343a0872f11f2 0x3f1472d838a8abf 0x23dc47c834b0f72) (w 0x31845904a65923a 0x17ac32388eb0642 0x29942af85cf0eba 0x1ee448e88f711fa)) (q (w 0x3f141be87f70aa6 0xe2c485455f95ea 0x3f141a590770fef 0xd2e2af87a711f2) (w 0x24763d387f71f89 0x11946b3911d0129 0xd4c2c58df11f8a 0x23e43a0868d1652))))) (q (q (q (q (w 0x29962af891d1202 0x299434685df11f1 0x1a3483245df9f8a 0x97a568cfc514ca) (w 0xf24052838f04fe 0x37a052c10f01a6 0x1bcc25680a51b62 0x14c4283851b0df2)) (q (w 0x10c46de800e814b 0x37c42ef8353012a 0x2ec47c87411652 0x162c3468fc515a2) (w 0x15c628855f123a 0x3c65d80a50936 0x254218842903da 0x2ec1988333065e))) (q (q (w 0x66c2ef8ad1042a 0x2bd43d887a706fa 0xd4c2c58df10696 0x157c346891d1652) (w 0x3f142f588f90e82 0x24746f888bd14ca 0x27b204ac8f90d1a 0x2b0c7e240a5988a)) (q (w 0x2563d3890b012a 0x243205dc72f0dd5 0x126a04ac79f012a 0x2d5c82980450dde) (w 0x34e30f80950646 0xc7a06fc72f08a9 0xda20f6c2f10222 0x9fe77f8549024a)))) (q (q (q (w 0xcbe0ad89272049 0x3372198c5e520a1 0x10dc25643338e5a 0xd4e1cf8a588697) (w 0x22ea1b4c3d11421 0x1e9c48585cf15ba 0x31642c388cd0c46 0x37ca1bec8c90e5a)) (q (w 0x233c30f8d5d03be 0x161c466869506fa 0xdf6464872d18b2 0x24341c7cd9f1189) (w 0x417446a879f0f62 0x232c2c388cd06fa 0x1a5404a8b4f18b2 0x23fa1bec8c90e5a))) (q (q (w 0x1d041b3837d1626 0x1ee47e285c70d2a 0xdf66cf8cda86cf 0x2cfc45e43c9812a) (w 0x11563388970886f 0x316a2afc39f0fe9 0x152a2c3c3030752 0xf5c2af45df8a5e)) (q (w 0x23dc2af88f48ce3 0x2541eb8cda8dd7 0x2a845a246ef95ea 0x2bd41e48fc48df3) (w 0x20bc6cd43c99202 0x1fd604a83230afe 0x1bac1e4868d086d 0x2541b38af50dde)))))) (q (q (q (q (q (w 0x403466d43678f72 0x10de34980950793 0x28ec0d886d90bc1 0x3c82982f109d2) (w 0x1cbc04a83230e82 0x1786349861f1fe6 0x35742f0846901a5 0xd9c21b8919007e)) (q (w 0x3f1447b869301be 0x24842e3891681a7 0x154c3d38367007e 0x37c04a83231b9a) (w 0x34e47b80d31f8a 0x1e7c48683d71ce1 0x339c1b380951166 0x3c234891b0d26))) (q (q (w 0x254c334852f1396 0x1cbc349875906b6 0x37ea21bc0df0e82 0x199c39180f70852) (w 0x178634984370e82 0x11424d8a252009 0x10de21b86930bc2 0x414c00787231395)) (q (w 0x37c04a8323086e 0x10c413f44378cd2 0x3c234843684ff 0x1d641ad827f0cd2) (w 0x37c3a0872f0d26 0x42ba21bc0950646 0x2bac52f88e101c2 0x1d641ad83670a0e)))) (q (q (q (w 0x11a63a0872f0d26 0x17861b380e114c5 0x1c8c29784e30cc1 0x11a42f0854b0a92) (w 0x11a634987410e5e 0x2464271cf4519b5 0x138c01f45e1812a 0x37c1b380950bc2)) (q (w 0x2b5c456403f8d8e 0x1fd4303803f1226 0x21ec24d8043008a 0x37c1b384690d3e) (w 0x1cbc349875906b6 0x19a400784370e82 0x1a4c3ac835b04fe 0xc8c06f87410e5e))) (q (q (w 0x19a413f8fd9012a 0x1d641ad80d30f5e 0x25419187410d26 0xfe47b80df0e5e) (w 0x3922069c46f0c0d 0x9fe60f812520aa 0xd6e4a883a511cd 0x23d221bc4d70719)) (q (w 0x23f4234c8fb17a2 0x240c06f83670f62 0xfe47b803f0f5e 0x324206fcca10129) (w 0x138e01f83670282 0x17864a7904312a1 0x198a06fc75d01bd 0xf5c06f86c71f06))))) (q (q (q (q (w 0x1154485873f121a 0x1d04271859112a6 0x1a1c30f803f012a 0xfc2bd890281bf) (w 0x2fc206fc0df09c7 0x84c778824b0c32 0x1b1c7c186068af7 0x2c64650844307ae)) (q (w 0x1a4c3cf890d0eba 0x11544be80951216 0xd9c0a089530b36 0xfa22ac4e3007e) (w 0x2bb45bc45919f8e 0x3852303c44d088a 0x181c1b3468783e2 0x2404290855b0b22))) (q (q (w 0x37c22a89051622 0xfc36188ff09c6 0x1ec423440df8f62 0x285222ac0df06ce) (w 0x26ec023800f1696 0x1cbc1068ccd1c16 0x66c47b835f0e82 0x25457a83d706ce)) (q (w 0x37c22a879f121a 0x3c10980d288d3 0x3d8c12640d38d2a 0x34c378800f0426) (w 0x48c08f810d0b36 0x5042348dc901c2 0x11dc305803f0e5e 0xd9c0cd88f706be)))) (q (q (q (w 0x37c22a869515ea 0xc2e2e3830a81a7 0x239a1b3cb43138d 0x138e4c284698b9e) (w 0xc2c1b38575201a 0x2543cf87a7121a 0x1a5406f80d3007e 0xdf406f40d388aa)) (q (w 0x257c2bf896f012a 0x274c4e3803f01a6 0xfc3a980d30f62 0x15d41e489608617) (w 0x37c04a830b0b16 0x2c5c01f80d30d1a 0x1da453f403f81be 0x19c53040d38a5e))) (q (q (w 0xb7c2c3832a81bf 0xd9e3d8894c8617 0xc3a1bece170aa1 0xe7c47f830501c2) (w 0x25416f8b1711f6 0x3f143d8803f0f72 0x327c740403f9202 0x115640b90868793)) (q (w 0x161e1d488230ef9 0xf2616f8ed50791 0xb7c76a8c9f14b1 0xfc80689028b23) (w 0x1a343d7890d012a 0xd7c47b403f8f3e 0xd7e1e887fc812b 0x23da2cdc4311bd1))))))) (q (q (q (q (q (q (w 0x42042a343bb8776 0x7941dc83188c0f 0x1a4e6b788f68d1b 0x373a34ac117051d) (w 0x23da0d6c1ad05b2 0x15dc0ae469fa0b6 0x2fac47b46c3822e 0x19c07a81468dd7)) (q (w 0x1bbe3478dc280cf 0x1bc64d28e171055 0x1252397c5f11dd1 0x344c04c445f88be) (w 0x22147be4495818a 0x163421789e88e7f 0x1da61eb89c08e83 0x335a091c12311ed))) (q (q (w 0xbc447b47f58bd2 0xd561aa8d2c85e3 0xa1483a901f0609 0x161a3fec4070816) (w 0x1d447f48238e0e 0x112c33a8b009057 0x26a43288aa4905f 0x98c3b2487b9da6)) (q (w 0xe6c137840b168a 0x22163458d868ecb 0x23da3e8c1330fa1 0x75c47b43bf877e) (w 0xd861b088f683af 0x23da18cc31911ed 0x78c47b431d863a 0xd061a088f683c7)))) (q (q (q (w 0x23da18dc31b11ed 0x47447b43b98772 0xc7e18f88f6823b 0x49a18bc31711ed) (w 0x47c47b412785f2 0x43608688f6823f 0x23da084c10911ed 0x46447b41118222)) (q (w 0x49609288f68233 0x1cf239ac73511ed 0x1cec47b473d85f2 0x1ce639c88f68e77) (w 0x23da1aec35d11ed 0xd1c47b41dd83ba 0xd261a488f6868f 0x23da176c2ed11ed))) (q (q (w 0xbbc47b430d861a 0xece1d988f685df 0x23da1dac3b511ed 0x79447b41df83be) (w 0x79e0f388f683cb 0xdaa1b7c2f906dd 0xbe40f4436b85f2 0x7be17c81ee83d3)) (q (w 0x23da188c31111ed 0xf0c47b4315862a 0x244e4ec88f68787 0x23da48bca3311ed) (w 0x2c1447b491b95ca 0x26a655188f6923b 0x23da4ddcb8311ed 0x2c3447b49c1971e))))) (q (q (q (q (w 0x274e5a088f6938f 0x23da4ecca9111ed 0x2ec447b49e99756 0x28965d288f693db) (w 0x23da519cb9111ed 0x2f7447b4a5f9726 0x299661588f694c3 0x23da114c22911ed)) (q (w 0xfb447b40cd819a 0x29fe62a88f687db 0x23da334c66911ed 0x285c47b49cb9396) (w 0x2a4667c88f6942f 0x23da550cbef11ed 0x2eec47b4aa39b72 0x2b466bb88f69587))) (q (q (w 0x23da56bcdbb11ed 0x38f447b49c99392 0x2b966f588f695bb 0xf1a450c8a111ed) (w 0x38a447b43c785f2 0x2bb617c8d8495d7 0x23da580ce0111ed 0x286c47b4b059bea)) (q (w 0x2c3670f88f69437 0x23da588ce9311ed 0x3a7447b4b139c9e 0x2c6669988f6962f) (w 0x23da095c2f90255 0x3cec47b4b2197b6 0x2d0677188f69667 0x23da5a1cef711ed)))) (q (q (q (w 0x3f0447b4b579ee2 0x2e0e7db88f696f3 0x23da547ca8f11ed 0x174c47b46258c4a) (w 0x2ac655888f68ba7 0x23da5c7cdc711ed 0x24bc47b4b919d9a 0x2e4e63688f6925f)) (q (w 0x23da50cca1911ed 0x45447b45ab8b56 0x294e52988f6822b 0x23da50aca1511ed) (w 0x3fcc47b4ba5a04e 0x26ce4d988f69757 0x23da5d7cbaf11ed 0x29b447b4b27964e))) (q (q (w 0x2ec67b588f694db 0x23da5ddcbf911ed 0xbe482e4bdb9d42 0x2fae17c90c497bb) (w 0x23da5f7cff911ed 0x353447b4b3f967e 0x60617c818097e3 0x23da07bc0f711ed)) (q (w 0x290c47b4bf99d16 0x307e67588f69487 0x23da615cd4b11ed 0xc4c47b40d781ae) (w 0xf061e088f68627 0x23da4d7c2f9135d 0x37447b427d84fa 0x2e8e5d188f681bb)))))) (q (q (q (q (q (w 0x23da3ebc7d711ed 0x16c47b42eb85d6 0x206e40d88f680b7 0x23da3f6c7ed11ed) (w 0x2ec47b415182a2 0x1e6e3cd88f68177 0x2aca54fca9f11ed 0x7b447b4ab385f2)) (q (w 0x5360a688f683db 0x23da51dca3b11ed 0x9fc47b4345868a 0x306e60d88f684ff) (w 0x1d02346c68d11ed 0x221447b42f985f2 0x308c1ca8db28e83 0x22160c683d714e2))) (q (q (w 0x23de2a18707161d 0x2c3e4bb803f12e9 0x1d743c484371349 0x13342488484886f) (w 0x3fc79a830898a3 0xe362d1838c81ff 0x191262ac1730291 0x3d46ac464587b6)) (q (w 0x2c3c821898098b3 0x1dbc1778728961f 0x2c9e50c8b268edf 0xc7a62dc5791985) (w 0x181a636c2ef0766 0x181e2b8852d0e6e 0x1ba2648c58921dd 0x35e44e246e9872e)))) (q (q (q (w 0x32ee1a48340938b 0x3df20bbc1771c89 0x6544228dd70742 0x315c07781449987) (w 0x6546eb83a11efa 0x90c11c8eb481df 0x127424986fb0ac2 0x1e1c21486a90d8e)) (q (w 0x1ab439584ad11ea 0x1d742f1839f1e86 0x15e448280e30ea2 0x17f429687511b4a) (w 0x2424486890b0bf2 0x369c21488fb20c6 0x333c2fe84650a1e 0x15e43348edd16ba))) (q (q (w 0x8e63d984dd0a5a 0x16c2121cda71215 0x3c01484c70d5a 0x10a407b839f01c2) (w 0x1ecc47d82430a5a 0x30bc11c850f19c6 0x302121c5790a5a 0x185c24e81b90dee)) (q (w 0x5b412e80b10a2e 0x17e42db80230052 0x10c4256870d0a92 0x30bc6bc8eff1ada) (w 0x14b43a88da50af2 0x3c12182390f66 0x8e42bc852d185e 0x5b66778d568053))))) (q (q (q (w 0x31a452c423988ce 0x338a121c8f91216 0x27cc3858239138a 0x15e428784290a5a) (w 0x369c01482428473 0x10a429680e101ee 0x8e611c8ce30af2 0x2fac2b68f1f0959)) (q (w 0x15e438587151ada 0xc62121c2390a5a 0x1bdc06080a91822 0x2f4c673804906da) (w 0x119c757871b0ace 0x1ecc28b8579145e 0x43ac63a856a8153 0x4ee2bc8a2f0276))) (w 0x119c2bc856d1729 0x927 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,123703179010133),(1,77078282337941882249027756),(3,220453289377796),(13,139102516093015),(15,30240126803997),(16,65288930955623952536486021),(20,1013428127954182327),(29,8781663611061588770958),(31,2040039),(44,1318505194573120701241747661012996),(45,589330793846625478553500041268),(51,40135731388421),(52,1703870976136140161012897509687302),(53,756686660678451225),(57,2109625640724954896890133483814928),(58,66527433515093),(72,8449568162993812086929),(74,136901614182452),(77,140203168415808),(81,8707800064226833440901),(82,69823436044574059461533828),(84,12455265727040329096329926347043798400755080465767834630258740),(85,2109578588423922127133101053329414),(91,8486403079601895841820),(92,2089024),(93,9187586561773535682612),(95,62871743399174749788635270),(102,968391031027638324),(105,76473634929166983102111922),(106,98417364869254),(107,127008962437172),(109,76473634987712128990503090),(110,9335083923479846879284),(111,328791912003870725),(113,126459139006569),(115,1824004580007124998),(117,57179772624966),(119,38386973733881739829551129),(121,13503588686185123004494),(123,972894631594852404),(125,1032256),(126,382836208453320733),(127,46733271146501),(128,10470006869),(130,16617053830666984612225979525030412309),(132,84122639949876),(134,86321663205428),(136,117107988783156),(138,6789185535630768283700),(140,84122639835188),(142,117108257234996),(143,86321663090740),(145,117108525670452),(146,117107988668468),(147,5756068780064155664437),(148,7822243731756700311687),(149,954848892909838389),(157,4990029900503500701056841691627666),(158,963853893275656326),(166,64382088985431893978685492),(168,959367336950964276),(182,4990007617582904262690735348285575),(183,122608030015634),(187,2398351471701446041617),(188,109959283810345),(192,623979814585573784367605579829),(201,85771571437601),(208,8080498149338322731155),(209,2662693),(214,7674768878700193783944),(215,8302034751047790207121),(216,1099005318041018569),(225,463926289976598566),(232,722988418740655753939327975428),(235,95119098552372),(238,92919806599220),(239,125905424130100),(241,828757449729155124),(242,125905692565556),(243,125905155432500),(244,774711505958502453),(246,9002970478055991173172),(247,1026915284114505781),(256,56630687752199),(258,8486529200182671515712),(259,222855504012178968679329153063),(273,468416697343705096),(275,1843326),(276,7932969250889076490292),(277,572025875844210733),(278,15053115177380602298444),(284,1013428127954215113),(289,336236367558495963271019267592403333201973),(296,1139536058171293783),(298,27203967239144244330627097),(299,220455974060076),(310,1843320),(311,59927746158624),(316,1139527816062410804),(317,8523368657784918950023),(318,1044961022799355956),(319,9002984002600110694452),(325,572013781216280623),(327,972894631259349140),(329,77077101642721328830324868),(332,9298194951023394496617),(333,3984965149814423953453),(336,126451958226985),(353,12953534641),(354,8301823051074750234764),(358,106115355779217),(359,1135007168165748790),(360,12483698833),(365,109953914503193),(371,1819489987813892140),(372,237713202851774116047855476780),(373,74356059173768746019110964),(374,12282388532),(375,12550823988),(376,12013690932),(379,7748474768760792842387),(380,70126147105811483931648053),(381,109959283810407),(382,126455112474729),(389,37780961243518592415318020),(390,101716839407668),(391,136903627808916),(392,103916265316404),(393,1031430430359216180),(394,103914923008052),(395,846777896022474804),(396,9002857885867223318580),(397,9002857885867223187508),(398,9002839868169239298100),(399,9002857882567748780084),(400,563017030409134125),(407,534838459797035636284502196369),(408,6510305367),(409,136903627808964),(410,75263934134592488791523476),(412,855785096552431766),(416,9076653869361651695668),(418,7932969247039644942388),(419,101717107875892),(420,101717107744820),(421,8043753310768690528389),(425,562985691240636436),(426,616568496471843373035147133063),(427,123707272462390),(428,1026930674324136021),(429,7896071240446439505981),(430,101716168220724),(431,1751935993403334700),(432,136901614051380),(433,106115288473640),(434,8523224525002509590663),(435,136902620020800),(436,562985691509088288),(437,9150449853405433495605),(439,9150449853404493840437),(441,4094124087),(442,1098997070629675155),(445,9150598488138068787264),(446,38386715538020300084387884),(448,4464440867097980248089),(450,8560329705974398378119),(452,8523364137141049639047),(453,14228103265),(454,432397796801888332),(455,475414918952767379477702828056),(458,1819489987679600669),(464,292758717542432797),(467,18135842856279375626797062),(470,37479061866046405432672284),(471,125907236135081),(472,1031430430090666036),(473,103916399468596),(474,139100906020916),(475,139100905914525),(476,106115557072948),(477,106115556941876),(478,139101174472756),(479,103915459944500),(480,609140250887782074881311670324),(481,139100905775156),(482,65288783485251954930679940),(483,1135012671898640437),(484,37781625348830941818462233),(486,118761551200325),(495,2361467000100808409132),(496,69827377356839),(497,311992023466418580665611681865),(498,140203236565158),(499,4648863265240792809516),(500,106115691372716),(501,3800421132488487018521),(502,9002880406064718970932),(506,9371810785588281720979),(508,139650796011693),(521,5172482445883365844188034225176712),(523,311992325771687482215172071449),(527,468430992874053709),(528,123707272953910),(529,11953868503918762827785),(534,127008962699471),(539,38388006891177951707627582),(540,5172618633796568188539819372503212),(542,3837170492802037260324),(553,30830929205964564333133830),(554,30226466282644251840389124),(557,1148555359436914878),(558,807168341448901064183173947460),(559,65289927291497307480203399),(564,963856090553655382),(568,123708480487488),(572,1139537157682937943),(573,136346421878869),(580,8302007728900203085969),(581,73752334255334215948738708),(582,631425288691045456954275774638),(583,802216581217963559589350285382),(584,69827377619015),(585,8302003219252859027591),(586,4219236426774196490002951008534662),(591,14499433610549794291756),(592,1567320846488993820),(594,224306412503116),(601,85772108210197),(602,8449626716386238996613),(604,32946549349750620708782124),(606,76775349870719781284741294),(607,130306759336135),(609,125357748953229),(613,468430991934496847),(614,69827377635407),(615,609140252252868158485553291414),(618,38387453479846891496267846),(620,106115288604724),(621,69825297129531),(622,125908511531209),(625,1135024764311314518),(626,7637744768020833730696),(632,17281992426353354334483322461829537862),(640,468430990793498671),(641,631423777755140872551546732710),(652,8302034751047320445073),(661,14351972260597132320786),(667,4686036000755103023157),(668,860288146155643045),(671,3837377657284981891077),(676,118761551593620),(680,4161200181),(683,802216581217963555740656402436),(687,4611978786491718869033),(691,999917878962077846),(694,1013428127551529110),(701,38552297646750837566106188399002820676),(707,563017027187785773),(712,37781145733485025370120217),(717,4706088545755149238312969694134405),(718,16979574880),(723,1842001386330562566),(724,14757823148216879308818),(725,1112492474402766900),(727,628947897159993720095716720790),(728,4612172442925298786324),(730,3837251556495415623687),(736,139098421985304),(745,9408839381174766108724),(749,3726571094802407170056),(750,4464607518426269147177),(751,1098998720098902164),(752,1139528367697559616),(762,8560329651539981901879),(763,122604070346814),(769,139653010940118),(771,8449622215536330580174),(782,213861857525859),(786,628947897897719350260078379060),(787,4612176966317611827237),(788,68726724984883),(789,65289410570969868984828037),(791,8412616123098266935360),(794,1067410293070004260),(800,1062977070777794724),(802,314455812589526081664652034054),(804,7859218300090709098629),(805,562985690569318417),(806,70125372288514437312413721),(812,3837386676580475330592),(813,999917329071923353),(814,7674552683927042113669),(815,1040457422299799725),(818,4685936917166730829863),(820,118761551192116),(824,4686035980413466746921),(833,8523395679382079217814),(835,1148545463832068135),(838,73752924474574033730773044),(841,65289853418943271457202228),(842,7969952819276588228761),(847,959382182505267252),(862,343040519089412104530918533594488014602294),(863,9335097462319832735945),(865,64987621946012021313183894),(866,623993719446414914264226988207),(871,1015872),(875,1044962121573064870),(881,4381527874628413211676686955225129),(882,14646899459704238579730),(883,76775349870719781553152165),(884,1842040971433844782),(885,9002857885867223064628),(887,1071983719337238694),(888,314474552378742799696000426028),(890,8596975459853730431112),(892,37782916828106973918961700),(895,8255103046),(917,65289853040595266313822249),(919,314465787703444086730242228252),(922,16980549684),(924,16443547700),(925,16443416628),(926,9298276040562678857781),(927,122106193817057960648998944),(928,571997516975338937817461235764),(939,9408879910273146044591),(944,13503588675189469831246),(946,562985691106353184),(947,77078282130749906077515828),(948,69826370871351),(949,1139544861982556347),(951,77078097897519442973646900),(952,71939609694261269792940167),(955,1843264),(956,1099008066954502340),(961,572024227247915055),(968,138555311210687),(971,31131979925116371073122308),(973,968391031363395636),(974,70126220901798828529885329),(978,3837314625581896466439),(987,213856219611140),(988,2039932),(989,1769943792292634630),(990,1787951593732325385),(991,4645199225168990116277585605599366),(992,213858904293420),(993,222652312633348),(994,224851335888900),(995,4686036000755103023164),(998,3350793),(999,1819489987679658030),(1000,8523364153085175996551),(1002,1031442526463623316),(1003,1013430326977044532),(1004,25389360799403214108672004),(1005,1906761929699564254969570930106372),(1006,1139533859148005463),(1007,3219739),(1008,3318043),(1009,3350811),(1012,106115288473652),(1013,3318049),(1014,950360687451996212),(1016,3219749),(1017,3252517),(1018,436896997912944672),(1019,16913170529),(1021,3252519),(1022,222852783929048800919285923860),(1023,30829305680793252013326340),(1024,6980034645),(1025,216057927548972),(1026,14646976032994075500562),(1027,217707194990636),(1028,7933005276386017091719),(1029,222105241501740),(1030,224854020571180),(1031,13503588675189469765710),(1034,3350833),(1035,213861052039244),(1036,216060075294796),(1037,7932928714642998607924),(1038,105559626096665),(1039,69826370822199),(1040,1022374296796299300),(1041,563017029201076269),(1043,8412152194057900466201),(1044,14905261975772418277405),(1045,116556353568855),(1046,544994935452770372),(1047,4686017986907825840183),(1049,1581182),(1050,3252549),(1051,88520954478620),(1052,3318085),(1055,3252551),(1056,3318087),(1058,222657145061452),(1059,14647120165776485146642),(1060,217709342736460),(1061,8412417925680925843484),(1062,15052948535398095282194),(1063,218259904036963),(1064,4612118410726296109072),(1065,106113342095388),(1066,3318097),(1067,88520953921552),(1068,17113555029),(1069,65289853400915678606860424),(1070,4686036001857030864941),(1071,572025878663061551),(1072,8486403099393105141824),(1073,1139528917520556180),(1074,4021840617514677665836),(1075,117112150016204),(1076,3318109),(1078,27203967239142594794635270),(1079,571992890830880815),(1080,136901614297128),(1081,1139544861982875836),(1082,35737684910105),(1083,20937592538597162213973322437239185426),(1084,3837377668281373466665),(1085,38387195238944507204976679),(1086,959377234770149510),(1087,3837359664329499680776),(1088,1824026575072084046),(1089,1134992872366907445),(1090,14905541204447812886553),(1092,1026930674324283433),(1094,139103656788032),(1097,18135842856281024290144260),(1100,18135842856281025699545094),(1103,8449581680390435315848),(1104,40546078795680418987346233165788381236),(1105,8449622214435878797445),(1106,391853303446970375),(1107,702640713217089569),(1120,1062976521022120100),(1133,9371981927318366920809),(1134,8486403077402872586264),(1138,8301998720048258031644),(1147,3136252766444759228436),(1159,4464472393944773500953),(1160,7674624745370176069774),(1161,972894631594500148),(1162,76473265976262312763760676),(1163,69218862391239811058008116),(1165,9002857885867558862900),(1166,103915527053364),(1167,1035875747950420009),(1169,77078097870489597529219142),(1170,116551789518869),(1171,65287897924442826694860933),(1172,1139548160517439667),(1173,689132662241525788),(1174,42207248647614553676782130088520089747),(1175,4949383369999090259622760438464564),(1176,123314270987379752888311884),(1177,9150274193224595308596),(1178,1035927981531652233),(1179,572018181410316326),(1233,463922444504809545),(1234,69827377741886),(1235,126457260597391),(1236,1121496923536261172),(1237,905307647540011142),(1238,110511187443849),(1239,5111655026530485128788836026023989),(1240,382838957635182617),(1241,7859182273494391136308),(1242,9408812373322977894601),(1243,56631157776457),(1244,46732801212441),(1245,846777894210412596),(1246,1071984270166614182),(1247,8043501078399339872396),(1248,7969952822025031721012),(1249,6308945971),(1250,7969952817074612117638),(1251,9002839868169843277876),(1252,84122639843380),(1253,7969952822025367101492),(1254,562980193548083225),(1255,1067469668241670228),(1256,495453140528439366),(1257,5111771392894879038907413972549684),(1258,977347095474798616),(1259,65289927228437014676447367),(1260,139100905914420),(1261,4649007398023202455628),(1262,106113677860960),(1263,534845713204365852970920181800),(1264,3837377677628094578708),(1265,9335151505515361149124),(1266,8006751703236677795904),(1267,73753182891143743537709225),(1268,5152341179578412069757483138318388),(1269,833201119059836952),(1270,9408668240540165390388),(1271,8560262142083443753095),(1272,968384434159108228),(1274,119307280056392),(1275,74355948493304302285168775),(1276,8486529217774857560160),(1277,2875675),(1278,106113677860892),(1279,88521223381056),(1280,463918595274424375),(1281,1139529467276443796),(1282,86321931657268),(1283,106115557081140),(1284,106115355779241),(1285,30240126828564),(1286,255035295461894553110961078276),(1287,3320765255823988736044),(1288,562985691710447648),(1289,7932928714643804070023),(1290,9002857885865813893172),(1291,117107988676660),(1292,77076068480920418014887988),(1293,118211795427380),(1294,9408668240540568223894),(1295,9076843046387410395302),(1296,117106310848599),(1297,833250047327371304),(1298,9076626847213594787892),(1299,1139536614974365860),(1300,7969952819276588228755),(1301,74355727132368820700758148),(1302,617050328453922884),(1303,74357239914028594649202823),(1304,140200551833772),(1305,1022420481855488052),(1306,1134990675491332120),(1307,725165861937872960),(1308,70125556787483129102409863),(1309,127008962355252),(1310,8301994186211859808392),(1311,69825498669118),(1312,950360688727212182),(1313,9408663729242681434164),(1314,9076626847212990808115),(1315,382843355748802580),(1316,4612140912229879193625),(1317,572010484829003831),(1318,118207768879236),(1319,84122774044758),(1320,436889298781052953),(1321,9334881253798960111668),(1322,100615582834820),(1323,7416460413525734768776),(1324,32989040254996),(1325,9187586561773334364313),(1326,8043753310768690962580),(1327,1022418281489924148),(1328,9334876752947507666996),(1329,53330676228116),(1330,9076667383459068690484),(1331,117108257235078),(1332,62870636653085369849487502),(1333,9002984002601855688838),(1334,6235706646177697013812),(1335,1121498015665127448),(1336,571992890495336480),(1337,571992890495352870),(1338,7121289990348647751840),(1339,707149264137011332),(1340,86321931657350),(1341,65288783381671362859958405),(1342,8560320698775009566884),(1343,5030641754480161604681891822338100),(1344,8560262140434176311432),(1345,8560262144832491298952),(1346,58337681405931764137042065),(1347,1013428127953821748),(1348,4095636601008770613294),(1349,382841706145816605),(1350,38387195238940657437827113),(1351,9408663727593414115380),(1352,7859141735599918260276),(1353,3837377660034230853670),(1354,29139205824531),(1355,1135023662652203037),(1356,807160482324201356930176049158),(1357,47833453879334),(1358,32989040255012),(1359,63777921358638847949439028),(1360,564557484216813804759192600628),(1361,1031441426146336820),(1362,572010484829143110),(1363,4989928379746658507590548987314196),(1364,76473634987712128386293907),(1365,34088551882790),(1366,463926291520200745),(1367,819740902477799478),(1368,5608481308422950846488),(1369,41210449345230767934855319467030880309),(1370,1040457422635442382),(1371,100617327853740),(1372,51682885673030),(1373,4706091021635264702561671072637064),(1374,309514329740787404001386004512),(1375,16712114228),(1376,10847144912743133675526),(1377,557137400394735480538645299252),(1378,140204578291884),(1379,562985691106377760),(1380,69825498636358),(1381,3726571094801937383432),(1382,2140029502323630850052),(1383,218254266122244),(1384,1013427028240834612),(1385,8523368657784918974599),(1386,136901614297140),(1387,968358592548855860),(1388,1022421581367271574),(1389,74357940935341591244529842),(1390,959382182505422900),(1391,4095636594410358423596),(1392,8412616117598292582454),(1393,3726571094801937383449),(1394,7859141735599247138868),(1395,3837251556495415623705),(1396,4648867770489754763308),(1397,959351393092788276),(1398,70126147096801535897665589),(1399,125352446599209),(1400,382836208453320729),(1401,314470321507367581710836752428),(1402,2039872),(1403,4538191810746502094868),(1404,75566940623001156505264275),(1405,1031443076219117701),(1406,468430989786751023),(1407,56631157776391),(1408,1031424931324395572),(1409,4685972950912223338535),(1410,8449437548706731819060),(1411,328785314934104084),(1412,105565935550637),(1413,1139538264443338916),(1414,9187437916044307701812),(1415,9335088446873300566118),(1416,7859258841836291145780),(1417,9187523500929902125108),(1418,69825297104947),(1419,65289927187891973176582196),(1420,65288783381669163299807284),(1421,16912228437),(1422,9999482905),(1423,819740900598652982),(1424,959367337286344756),(1425,122406432604747098205863942),(1426,3691421734),(1427,77077544220446314779017268),(1428,9187586561773334503608),(1429,40134926139417),(1430,117112149426308),(1431,8560320698775009263749),(1432,139104865656919),(1433,1112492474402897972),(1434,75566940623001156706558099),(1435,8523260544995784310824),(1436,1008892086827352149),(1437,436884902009708561),(1438,7084252354570109820981),(1439,1121523864993734708),(1440,9076622339214444511284),(1441,1031424930250530868),(1442,563017030878896181),(1443,9002984003701568995476),(1444,562985690770677785),(1445,103908211408928),(1446,563017027993190445),(1447,1121523864994226360),(1448,9187586568370605596856),(1449,495453140528324678),(1450,139650863194285),(1451,9076653868810956357684),(1452,117657945956485),(1453,77077544414117043620905126),(1454,972895730301067411),(1455,968374535333134468),(1456,9076694401758298259591),(1457,38387490413869084560539692),(1458,31435871762645741338026025),(1459,8560302678878136598664),(1460,172883715191810998003252928883207413547052),(1461,7969822193993922060423),(1462,2535571094356827459098052686889001),(1463,4990042272347147856988088550359193),(1464,65289410679057909577621637),(1465,105011884302430),(1466,7969822190145161576581),(1467,9187586560124268249257),(1468,1139511321576022068),(1469,252570296084630703747365077017),(1470,1035932929870848134),(1471,9408708773487305965734),(1472,9076811516241478590614),(1473,9408663730891948998708),(1474,1139528367697264668),(1475,1035937873579024425),(1476,68010010282024888819695752),(1477,56630687973449),(1478,9076843046387410083975),(1479,1040432130579152948),(1480,8523220017003157962804),(1481,1031427681043161140),(1483,1040455773166575782),(1484,1040457422433992870),(1485,3837359656632179826705),(1486,69827377741871),(1487,4058752127208035786790),(1488,1144019871287713966),(1489,8449568153646620778548),(1490,1139511871331786804),(1491,4058752127208975163439),(1492,314474552489441285133971152949),(1493,8560320698774203703348),(1494,117659959222405),(1495,9002880400566489784372),(1496,4949363559028308842917982860976180),(1497,6936718953624775065733),(1498,544992186539229222),(1499,463926292795432998),(1500,1139544861982556283),(1501,8560320691626237272116),(1502,8523409190730717003911),(1503,1031441426750709913),(1504,1108012517295775942),(1505,4685941425712012869679),(1506,69827377872958),(1507,9297978754048064987190),(1508,9298059818841827450941),(1509,2140043014223769698320),(1510,12953026656),(1511,16980287575),(1512,436889300391763993),(1514,2109620692289712716710386317246500),(1515,69825297080375),(1516,824242854582960260),(1517,7121204412059384610868),(1518,1139537709519003701),(1519,9371972920119112179817),(1520,125357748330601),(1521,8523364151435908800665),(1522,37479061866044756433608732),(1523,4949435350481835827335046489514054),(1524,7047444454062500708488),(1526,1148552610657673382),(1527,7121289979352054923316),(1528,7859159753297231028276),(1529,31131979875570177766735876),(1530,7121271971551084273725),(1531,572025876515348512),(1532,77078245471472032650027060),(1533,574473094970082794893888102536),(1534,3726625148993387438105),(1535,4685972947612547407904),(1536,1819489987478298665),(1537,4161200147),(1538,14315123785353289572356),(1539,21103969142102152850809888762241630252),(1540,569514685130579030131716055190),(1541,37479061866046405634015260),(1542,37478951172067865758367772),(1543,1026918033095172228),(1545,70125667467950870096281735),(1546,571992890025566240),(1547,1044962122311065775),(1548,3837386691973973729321),(1549,9002984002601855721524),(1550,4464607518428148318249),(1551,972894630654926900),(1552,1035937876733272169),(1553,69822679752751),(1554,3726625152843020312601),(1555,30239925542919),(1556,9408947493957323702462),(1557,986405429537046580),(1558,106113677893648),(1559,7969961829224622252167),(1560,968374535333232772),(1561,65289115526652428863848584),(1562,4648867771589467684908),(1563,106115288719412),(1564,4575197900431155626012),(1565,8456732736),(1566,572025879400980509),(1567,1013398437112578076),(1568,1148536116775297159),(1569,247606143699950350403966746630),(1570,118209782145156),(1571,69827176046639),(1572,69825296998447),(1573,2072640),(1574,4990042282926429514364092131991689),(1575,369324308247511059),(1576,4686036001855554265096),(1577,3542180230654153293840),(1578,15944596496392),(1579,22542136057863),(1580,238718270792998917),(1581,70126220946838673564442760),(1582,70126147029208501911461908),(1583,68726725025851),(1584,53332153065545),(1585,572024229395554336),(1586,743151115872550920),(1587,563007134804353069),(1589,2361444477154332344336),(1590,9002853371271070253108),(1591,314456114820962973672685223952),(1592,1040453574143418569),(1593,12819341489),(1594,981902929958609095),(1595,2109620688057955812204622354128902),(1596,123709286195287),(1597,2072702),(1598,314465183056012789434441646124),(1599,722988418703555085364703068164),(1600,436900846270685201),(1601,454899300049502253),(1602,3837386676580274069545),(1603,222852783928976735628062687248),(1604,468430992873914404),(1605,35737819275296),(1606,30527775292244086690578438),(1607,123709421158521),(1608,73752776990693435192320148),(1609,20106662774517447867734071207283277828),(1610,382828510462550021),(1611,486445391383175204),(1612,9371959417022582866041),(1613,3837386691975785865248),(1614,53330676228104),(1615,17531453764975203342032917),(1616,572024230267854903),(1617,1480737233094692327419541605974025),(1618,1581180),(1619,1071983720276877513),(1620,486445941273698372),(1621,108312969494662),(1622,855785096552194183),(1623,12953509940),(1624,100063880151094),(1625,57181383270436),(1626,3837386668332527419400),(1627,74357239914028594380767382),(1628,787368252881775604444546121774),(1629,9076653868809882615860),(1630,4990022472863264961743147158880390),(1631,131407143452876),(1632,3837359656632179695633),(1633,2576106207235092483328596299292701),(1634,212949263467218826628199448582),(1635,8560271153680745005192),(1636,1035953266741813289),(1637,572025878461554743),(1640,1824027674583752780),(1641,14942434723934132338750),(1642,1783495277937418316),(1643,436900846203641888),(1644,34088820334630),(1645,2039934),(1648,631424986976031819071848169606),(1650,574473094970082794893887996036),(1651,8560262138234951311495),(1652,70126220946839223790018693),(1654,3837386668332997222436),(1656,8191327264457543311495),(1657,8523395679932774531204),(1658,69827377872990),(1659,7564011834922329342097),(1661,3837359659931050475552),(1662,3837386693622905561120),(1663,3837386693624919089225),(1664,4612154448320548937801),(1665,807170154911494033511581073480),(1666,463906499438460975),(1667,56628540227591),(1668,9335016377178527531072),(1669,2089231806845364757556692634509333),(1670,3837386691974577856580),(1671,15053115172981817532478),(1672,139096341798996),(1674,9408902454662783434928),(1675,292766964148076561),(1676,1144000075715584085),(1677,1148538315999994054),(1678,4021840609816753848364),(1679,436900845800595473),(1680,4685909879624235933721),(1681,1035950524204638342),(1682,3800358072196287201305),(1683,314474553005986137548154847276),(1684,65289927228437014676447380),(1685,79169199546393),(1687,1067410293070250052),(1688,8191327264458147291289),(1690,65289927250955564112724121),(1691,69521167687169556727668870),(1692,4990042280206309504225034221305990),(1693,609136020532996765652469596294),(1694,75264118746180302954217619),(1695,56628540252201),(1696,1049447026616762533),(1697,7969822190145161560199),(1698,35738288889877),(1699,74356280566225577106915463),(1700,959372835784204340),(1703,29139474259987),(1705,1099008066954502308),(1706,55616491367525793297211525),(1707,9076770979996407218326),(1709,609136019573626447386241253544),(1711,28413077566733106960474116),(1712,1121522215726686392),(1713,1103486374659940518),(1714,8043667713235424002181),(1715,8523368657785120546951),(1716,36573806527539157284364295),(1718,1098997070630109317),(1720,29139205857305),(1721,53329870954521),(1722,702645111263600673),(1724,972894630990553221),(1725,1108012517094449353),(1726,9408884439714182586569),(1727,9298194966416557285481),(1728,572025878662996015),(1729,968375087236694163),(1732,16979533911),(1733,1139548160517644476),(1734,574468863618817452035002777672),(1735,8707908163812835532964),(1736,9076770979996205965462),(1737,436884902143926289),(1738,490925348289355796),(1739,9076798002144061571207),(1740,8302007728900203028615),(1742,9076770979996205637767),(1743,4686035998007800373303),(1744,7969952814319322701874),(1745,292763116192899092),(1746,9076811512392852299977),(1747,1139528917520589001),(1748,9002984002601855721625),(1749,562980193548083220),(1750,8560262141533687939208),(1751,70125667499474967975755911),(1753,292768064666312729),(1754,572025875709927444),(1755,1031448024021803156),(1759,1031441426146336915),(1760,40133852299271),(1762,69823350890546),(1765,1040449724912705683),(1768,7563957791726800871560),(1769,604180029024783579569252474932),(1770,70126220906302428560302216),(1771,436884902144081949),(1773,9076798003793396162710),(1774,7969961822626344124548),(1775,116558702551137),(1776,65289410679070554162667655),(1777,8486403093895547002934),(1778,7932955736241568268438),(1779,31435797881075160882421785),(1782,65289927187904617560219783),(1783,139653010940109),(1784,1121523864859762841),(1787,572025878663061566),(1788,30829748465705265861550086),(1790,16980295892),(1791,292766964148019217),(1793,562985691710398496),(1794,51682885427238),(1795,1121522215726538905),(1796,4649079455616703496238),(1798,8523251547150365376678),(1799,140203236565190),(1800,589329584920792348176835461254),(1801,563003834994483255),(1803,38386715538020300621275180),(1804,1139537163924217958),(1805,727940178971584252433408524294),(1806,38388006958739093681815596),(1808,79171347292193),(1809,83569393803297),(1810,9335151509360161947805),(1811,1842018980395655174),(1814,2535603286540910613948541442342918),(1815,27203708975707365537128454),(1816,41210611658986026705897795244264685713),(1817,8302034750497363517593),(1818,1324114369231257619),(1819,143617669242685872977993678852),(1820,391858251249369095),(1821,56630687998025),(1823,9408852905718818726041),(1824,1040457422434017446),(1825,69826371108951),(1827,14905541204447678767136),(1829,1031442526463664276),(1830,27204004159657838140555282),(1832,572025879535558743),(1833,69825498636373),(1835,572024227046481959),(1836,1031441426750709908),(1839,572013784035156041),(1841,4381525423837087609684344062410884),(1843,2147688453),(1844,1139534415213011092),(1845,1103499020117516429),(1846,1031443076219551892),(1849,454893802491289620),(1850,224306882322510),(1851,6510272597),(1853,454892702778163205),(1854,3837386660635610390535),(1855,15100510272),(1856,40134926082068),(1857,5839044627),(1858,56630687899667),(1859,4058752127208505663561),(1860,702645111263764504),(1863,31133160660864922755940356),(1864,562985690569449504),(1866,55617340012335922936791142),(1867,3691298835),(1868,1581152),(1869,125907840344228),(1871,68009936535594184767242373),(1873,4612122903328390979609),(1874,139652338819167),(1875,10470006881),(1876,900805695770468424),(1877,55617081744409742328144007),(1878,999917878961823879),(1880,314474552415622775944287592494),(1881,69826370846775),(1883,38386900045993434027507756),(1884,4464566973385440542788),(1885,124808865546388),(1886,53332622811168),(1888,8486529194685113376822),(1889,110511187370000),(1890,65288783381669163500634128),(1891,71939646596753318401589398),(1892,4685909879624235933725),(1893,1071984268623061157),(1895,140203236565127),(1896,17531416839961858464342022),(1898,562979093835259945),(1900,3837197513300155637798),(1901,495453140528062502),(1902,999917878961954963),(1903,31435797993673398306627605),(1906,67103352950413652806238343),(1907,7933050317332106633369),(1908,3542180232303420735516),(1909,572004986935435337),(1910,1837537373954097228),(1911,1842018978516606982),(1913,1783478785128718412),(1914,1648378493358686257),(1916,9408965508355497320620),(1917,69823350890549),(1919,117111478493317),(1920,9371909829592087273534),(1922,9408870893176205656088),(1924,30830929165428868883472390),(1925,74356870835014338048475289),(1926,968374535534575763),(1927,4685936901221664596009),(1928,4464575966839121977352),(1930,65289853400915678338285701),(1931,8560329651539981877303),(1932,19647332239752681201336345),(1933,7933059319581075726472),(1934,65289927187904618030112904),(1936,572008833883758630),(1937,47833453936695),(1938,1139528367697477686),(1940,1842007985816510510),(1941,7896071221203576725568),(1943,31131795439656287464644612),(1944,436884902143983641),(1945,38387232159441056772317225),(1947,30225285519868054475153412),(1948,56629010030633),(1950,3837251556495415607321),(1951,572013781887410217),(1952,1035941177416278183),(1953,69827377856572),(1956,65289853441461269392728214),(1957,454896551270432809),(1959,139103724937380),(1961,105011884073051),(1963,68723436593188),(1964,572024229798355023),(1965,3726625148993857298457),(1966,572013783632502857),(1968,74356280539203979342659716),(1970,4464575992130506661895),(1971,69826370871355),(1972,3837283095438514528281),(1974,6107619398),(1975,68726724976693),(1979,4612122903329531928601),(1980,47832446869511),(1981,30829748429675369062522886),(1982,1819524072808636460),(1983,972894627433619589),(1984,2072672),(1986,3837386691973973352455),(1987,554003234286264358),(1989,468430991934283783),(1990,468430992672546863),(1991,65289853400911829846261893),(1992,954875284611965065),(1994,1787975784867209222),(1995,22541666254855),(1996,16979329088),(1997,31435871780652443064893447),(1998,1035927981732978822),(2000,15089900570890291265540),(2003,4612068867280560570412),(2004,1843324),(2005,53882177339442),(2006,8560226109437797523465),(2007,1015904),(2009,4021822603116570853404),(2010,572025877991931983),(2012,8322285632),(2014,722987208486467894123423760388),(2018,2039904),(2020,797194311400980488),(2021,436871705521192977),(2022,869283249036984348),(2023,314470321470442572765213671500),(2024,33551455035462749084246022),(2025,106113073643544),(2026,127007486189734),(2029,74356059178275094828253334),(2031,1148544912062988454),(2033,292763115857453076),(2035,4021858607171692167176),(2036,69825297096763),(2037,65289115526649130328965268),(2039,1139536613296603300),(2040,31435023117832311015792677),(2042,28715308972093318854197292),(2043,77078319064778147395240038),(2045,2089084),(2046,8322211925),(2047,4058752127206894723113),(2048,125355600846953),(2049,2072696),(2051,8264843959344669401113),(2052,1035942826683719814),(2053,1139544861982810300),(2054,8560329651540653170743),(2055,314473646016437503046470606892),(2057,436900846203306001),(2058,19647295310230786880356356),(2059,38386715538020300755558444),(2060,65288783485255803556921476),(2061,534850852282945979700842012808),(2062,3578997148809330630676),(2064,55616380669045303128760456),(2065,105181232211860859046690844),(2069,8228234233164321685644),(2071,1035953269896061033),(2072,8486258962214796730392),(2074,1002769818758097504249401516053),(2075,70126220505421030774784055),(2077,1139548160517775548),(2080,9371981942711529709673),(2081,16979255381),(2082,123153825849426),(2083,436895897461628953),(2085,8412417925680926089244),(2086,1035937873579024485),(2087,1035953272043544681),(2090,118761551339653),(2091,8560320698775210991749),(2095,1040457422299799716),(2096,57733181584613656612864136),(2098,8560329672983143260247),(2099,122105234316143551899140102),(2100,1026935627428962436),(2102,32989308690452),(2103,69822255308813959751778391),(2104,38387158331941710465400836),(2105,30830818381368988665061396),(2106,292763115857379348),(2109,423386197420032007),(2110,1013427027301343385),(2111,3837251565841264443409),(2112,1031444175731146949),(2113,436884902144081945),(2114,40134322102279),(2118,4685932413567103475716),(2119,105561639542837),(2120,9224371949235441213587),(2121,564563529583925776382690467982),(2122,119685870012375052243550249),(2123,8523571287),(2124,25388475337673277540712452),(2126,6308945939),(2128,571987392802971689),(2130,1144052852273717333),(2131,454896551404675113),(2132,1143983581094928469),(2133,950363987329343654),(2134,4612037331087247376413),(2136,900799096821628960),(2138,38387896246746154290192452),(2139,572010484829044787),(2140,4989943235330579381096770515427401),(2141,2361444477154198085648),(2142,3800484190580187258921),(2143,463922444773285961),(2145,463918595274367017),(2147,8264789916149677891593),(2148,950316152532951113),(2149,14905541203348301398060),(2150,8486204919017993150497),(2152,571992889958408224),(2153,85768417058849),(2155,7416460412975978954888),(2156,3837386693625053306912),(2160,160948829349896282064893943814),(2161,238713322386694149),(2162,562985691240636452),(2163,4464440855001540362265),(2164,8302034749398523125920),(2165,9076811514592278274198),(2168,1031443076219510932),(2170,36573806401414729291866129),(2173,1787969185918369801),(2174,9039863975001919627396),(2175,9076798001594171441305),(2176,9408879935014238273736),(2178,65289853518033461059944580),(2179,1139548161054728380),(2180,574474001627504458328219648134),(2181,436884902009765913),(2182,69218862422775455957721223),(2183,972894627769163909),(2184,7674714813513627435144),(2185,8523395679932775022742),(2186,38387896273771601955930159),(2187,292768064733552672),(2188,572010483352526873),(2189,8043501078399339823237),(2190,8523364153085176357047),(2191,247727118711201797)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2749861 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x185c3d980a90371 0x35b411c80290a2e 0x158c2bc852d0a8e 0x35b4093800f0926) (w 0x15e409d870b0e86 0x2a611c80290a5a 0x12b42fc82431bb5 0x3433480d10ada)) (q (w 0x2a605482390af2 0x42c00781330925 0x12b2068c2391dfe 0x5ec37685b70076) (w 0x12428b86170936 0x119c24985630086 0x2a411c852d0af2 0x35e4007871501a2))) (q (q (w 0x344054810f0af2 0x344054810f0276 0xa611c80290a5a 0x1c2c517887d0a91) (w 0x8e429680290a96 0x3642db403b8af2 0xec25685f91bb6 0x152c385870d1b4a)) (q (w 0x14b42bc82390052 0x3ac2d18b628053 0xcb4194865105ca 0xee33a89a5178a) (w 0x2f144d285c31f9d 0x168c7d940498bae 0x24dc76d40a99e86 0x3663828c1881a3)))) (q (q (q (w 0x4ee08c835d062d 0x2f120bdc2670535 0x99c7a141b99c2e 0x8e60e083a9045e) (w 0x315c193845701b1 0x3af442440d983f6 0xf647dc4243959e 0x124e06b88268537)) (q (w 0x256433d8ab512a9 0x1c6c18e44c7807e 0x2394477450f8e16 0x125628e84948ac3) (w 0x18f22b1c1c11fcd 0x168e21586b90d36 0x2d142dbc4bb0d65 0x1c566688abc8d67))) (q (q (w 0x8d238dcc63141d 0x77c320405f80be 0x6cc20748e58d46 0x1a6c66341b38582) (w 0x23be16e831c8583 0xc6a4f9c35f1809 0x2aaa517c3c3140a 0xc6a148c28d0522)) (q (w 0x28140b14ab585e2 0xf5c79c8ade972b 0x3dbc0e385b697a7 0x227a2dbc2531eae) (w 0x227e6df89ad0b1a 0x126217cc69b05f1 0x1cdc35189e7097e 0x14bc391858d085e))))) (q (q (q (q (w 0xbe444f8dbf135a 0x190217ccbbf1546 0x415c09344bf8de6 0x151c2a487230a62) (w 0x1a6c17c842f0e6e 0x20c6d684ac824f 0x14bc576800f0b46 0x151c57d83750e46)) (q (w 0x49c34d842f0e6e 0x3c283910c824f 0x10bc29884ad15da 0x141c609489f8d36) (w 0x307c00749e7895a 0x27ba551c42f024e 0x272a4f3c9e70a22 0x2a8a4f7cbab0e46))) (q (q (w 0x49c4f7842f13ce 0x14bc07b49e78d36 0x49e217812713ce 0xbe445e81991151) (w 0x1ac72c49e78a36 0x146c4f388bd0a5e 0x141c28884ad05f2 0x17ac09188e680d7)) (q (w 0x3964017861503d2 0x1de24f3c5730b9e 0x27be21787370de6 0x38445a8db51c39) (w 0x394430a8ebb0332 0x2a8e7ab89010bd6 0x387475d80e11b69 0x2a8c46588d11ca2)))) (q (q (q (w 0x1cdc379863d1eae 0x13d42b9869b05f2 0x49c4f7842f0a36 0x1bce03581df037e) (w 0x31744f7c0e11cb1 0x10bc34d80b91547 0x1bcc486806b03be 0x2a8e2178aa28de7)) (q (w 0x10bc34d86f3097d 0x18f40df8914897f 0x1cdc35b8fef11ca 0x1ac485869b085e) (w 0x141c4338903097e 0x1ae09385850a22 0x12fe09385851205 0x125c02280430685))) (q (q (w 0x1bce0288d468a23 0x2bb635d81e50c81 0x97c0078217143d 0x12443288a88842f) (w 0x16ec7028ac91c86 0x17ac6fb83dd0b96 0x2efe35b890b15f7 0x7ec5b182651db1)) (q (w 0x2efe5df84be97d7 0x39640708a0b0245 0x2a240df84c910ce 0x1a6c23b86231b1a) (w 0x2faa602c1270ae6 0x26941ee8c050cee 0x3625f5cbd719ea 0x315c22b85dd0f0a)))))) (q (q (q (q (q (w 0x1c646bd886681b3 0x26046c6861f13ce 0x12fc34d84770c46 0x1adc4c286bb0d72) (w 0x3622eec1270ae6 0x183c41f85dd0cee 0x2fac30685ed19aa 0x172c2dd88e71e86)) (q (w 0x232c4c289190b9e 0x15cc17c8477177e 0x1ae435684bf024e 0x3dbc60340d98d6e) (w 0x172c3ae82df0456 0x48c48b45dd8b76 0xdf62f6837c8f0b 0x1bc467a8d811809))) (q (q (w 0x1e1411585dd06fa 0x16ec4738f430722 0x15cc4c285cf0b96 0x1ae435684bf024e) (w 0x2bec06cc0d90d6e 0x19444cd437d897e 0x40347028ac91c86 0x1adc06c85eb06fa)) (q (w 0x41c206cc4bf0d36 0x17ac7028ac90cca 0x27bc505437d81ea 0x18f439188e50bbb) (w 0x36432081bf0e6e 0x195a332c69b085e 0x1bc60fd82311f5a 0x1e1648c89810cee)))) (q (q (q (w 0x34633b81fb01a1 0xcc472181f91fa1 0x266c70285cb1592 0x11dc47a85eb01a2) (w 0x6fc33287850036 0x18f43bc86410c32 0x1a6c217873701b2 0x12fc03581270ae6)) (q (w 0x10bc378890681a3 0xbf447a806b0d36 0x114c2e5899a81b3 0x156c19583310c9e) (w 0x1c0c71c87030e0a 0x12fc23b80d90e0a 0x317c40140d98036 0x1b4c3d18895118a))) (q (q (w 0x15c1198afd04c6 0x19542218451092e 0x40c446a81fb1832 0xbf645f88d711a2) (w 0x1c1c2ad860f0c99 0x241a229ce050656 0xbf422988f503f6 0x29f432086190d5a)) (q (w 0xbe421780d9037e 0x34425f806b0d36 0x219c3df40d98036 0x24346be8ecf1c1e) (w 0x187c82f81b10cbe 0x34434d873701b2 0x6c638b8c2881b3 0x49c2b980d91201))))) (q (q (q (q (w 0x6fc87281de81b3 0x49c2b9890085fb 0x15c16a82488c9b 0x3840a38a6311f6) (w 0x22f422981f11d76 0x364326806b0d36 0x114e21782f9097e 0x114c48582fd0171)) (q (w 0xbf6326801b01b2 0x34617e80d11219 0x177217ec52f113d 0x29f40ef82fd037e) (w 0x168c06c84b50d36 0x2312068c73701a2 0xdbc6ad40d98f46 0x23e2229c7a30f26))) (q (q (w 0x1b6c0d840d181a2 0x114c76544b59a46 0x1aec31e86410e4a 0x1cdc12c83af0cbe) (w 0x162c34d82f9085e 0x3443a5806b024e 0x114e3798510875f 0x20c153804d092d)) (q (w 0x7a436e82bf0412 0x1c941798a7d04be 0x1ac34d842f08a6 0x3441d78a310e96) (w 0x8dc06a8342809b 0x1d2c39b81e9099e 0x4f406883af1462 0xbe40938573009a)))) (q (q (q (w 0xa9e25a8474846f 0x125c11d87a306dd 0x1c9456c8343054e 0x13409e823714fa) (w 0x15cc34d82f9085e 0x1d2c03581270b16 0x13606883af1462 0x8c53e82a7092d)) (q (w 0x10bc0268009005e 0x1ac09385730d36 0x13606883af1462 0xebc026861f0871) (w 0x1514068869b0e6e 0x173c45d404d824e 0xc1a11bc8d5027b 0x138c221823ba16e))) (q (q (w 0x64c0a58236854f 0xa9c24b809100ae 0x38403582f9021e 0x1adc0df81270ae6) (w 0x7a425f804d121a 0xbc217863d0d76 0x3c39b869b14fa 0x24634d8a7d005e)) (q (w 0x261455190d712a1 0x20c24b84430476 0x1aec0f48091041e 0x6fc017890d0d6e) (w 0x10bc39b8a7d0c7a 0x34425f806b0d36 0x15cc026854501c2 0xf3c7804091824e))))))) (q (q (q (q (q (q (w 0x2614087800f08a6 0x344035869b09c6 0x245401787250e2e 0x15cc02684bf121a) (w 0x18dc21781bf024e 0x17ac4e1402f8122 0x6fc0708307005e 0xbe25f804d121a)) (q (w 0x1e2c00783cf08a5 0x1c5c2e788bb021e 0x1ac34d875d0e4a 0x3fbc46a809101a2) (w 0x232c2f5842f005e 0x235c25f81270ae6 0x4f211dc2f9009a 0xbe446a823b0242))) (q (q (w 0x10bc0178fef097e 0x36d470e8e50827b 0x173c7b788f311da 0x16f457f82428477) (w 0x266c47885eb031e 0x3a0c264823b1342 0x125c271844308ea 0x2400880230242)) (q (w 0x3c044ae401181c2 0x138a121c3cf07d2 0x114c007810f0476 0x444858c5d0486) (w 0x190435686bb027a 0x1c9430f802f1fde 0x38402680910e2e 0x49c2b9869b085e)))) (q (q (q (w 0x4606884bf00d6 0x129470e8fff1019 0x19dc2dd85cb0752 0x260448c8f6f1e86) (w 0x3be44868aa5130a 0x125c2218d2309d2 0x13246bd8009004a 0x78435686b70d76)) (q (w 0x1c7c28f886705fa 0x29f431e85a30e32 0x1cdc0088ebb1cb2 0x49c2b9869b085e) (w 0x4606884bf00d6 0x22dc478817701dd 0x2f1446a892112b6 0x6f427989bf0d8e))) (q (q (w 0x180c03e8041014e 0xf3c5188497121a 0x1adc007845308c6 0x2eac38c853110ce) (w 0x30ac580863d0b46 0xbe439b8ebb1cb2 0x2bb425f806b0b0a 0xbb4657842f0d36)) (q (w 0x49c2b980d10022 0x18f418a8872805f 0x10bc39b86b71fde 0x13601780110d36) (w 0xf3c5188f011219 0x3d641d18c7c80fb 0x23b4470885f0bd6 0x16ec2e785cb06b6))))) (q (q (q (q (w 0x2434356875d1e86 0x24638b874b0c7a 0x1f40488453142d 0x1a6c576806b0e6e) (w 0x15cc06b82ed085e 0x32bc25f802f0246 0x242c09380d10022 0x162c4848011809a)) (q (w 0x315c2d3402f824e 0x17ac721404d828a 0x1f62c2851880d7 0x3082048c51721d1) (w 0x101a008d02f0022 0xe43e240a78e7e 0x3be27f8c8081a3 0x16ec1338bf70e35))) (q (q (w 0x66c3c1840b0b96 0x43e3ae839f168a 0x3b4205dc7450175 0xe4c8364127807a) (w 0x27408f8186827b 0x16e06b805a82ef 0x18fc20881bf11ed 0x22120dec0f90c7a)) (q (w 0x101a11dc18d1646 0xa0c7c34243a22e 0x1b2c5e24267988e 0xa9e61183948507) (w 0x340a17ecd9f1ff9 0xc5641e88950da6 0x1dfa1adc1bf1911 0xebe3ad86fd1a5e)))) (q (q (q (w 0x241a217c6810b69 0x23fa21cc909007e 0x2bc12f4453823a 0x4214601823a815f) (w 0x1fe41ea849e8477 0xb7c0028ac10aa2 0x127e7428a0c88eb 0x12d64098191056d)) (q (w 0x2b4482a8a55153d 0x2282267c151023a 0x138e08e82ed0692 0x13a61ee8e571555) (w 0x13ce87187c31c8d 0x123a288d0610675 0x14be4248c53106a 0x133436485f109a9))) (q (q (w 0x15161908f7c89ab 0x168e467867b118d 0x23d228cc5790a31 0x4c06845b59726) (w 0x14da009c48708fe 0x8ac86540d187ae 0xb3c49e45dd87ba 0x377c54b88f0859f)) (q (w 0x18de58f893c8c07 0x18f64bd9043130d 0x250449e8001127d 0x1ba46238c148c9b) (w 0x16ec42284a5014e 0x29e3ae819d0b96 0x23d232fca1b1201 0xeec0804665849e)))))) (q (q (q (q (q (w 0x58c48588ff1376 0x240c0db87ad0afa 0x197c48087e90232 0x6dc58b800e8dbb) (w 0xc5a378c57d0fd2 0x1bc448146f38776 0x117a36ec9010dba 0x19d464246f19cc6)) (q (w 0x23d43a089888e37 0x19d4340867b1316 0x1c3c392831a8e3f 0xeec59c890a8e7f) (w 0x6fc7e44785877a 0x1a043c28317081e 0x56402b807f11ea 0x1e4e4c689630fd2))) (q (q (w 0x1c4439381bf0631 0x54c47a827b046a 0x1efe099805700fe 0x11bc3a686f70ccd) (w 0x175448546f79466 0x431a439c7351027 0x7c41778233059a 0xaa44b186f70632)) (q (w 0x7c45cc46f791ea 0x1bdc0df8c0f045e 0xaa4237800911ea 0xc6411f857a8def) (w 0x28244c482ef0832 0x1efc43986f70e82 0x258c38f840f0552 0x1e4c50288e9131a)))) (q (q (q (w 0x25c43d887e91012 0x8fe4b887850266 0xaec45990f511e9 0xc620d9c2a90366) (w 0xb3447482ef10e6 0x1bc0df88b3022a 0x1fa40fd8f11045e 0x23d2166c6750552)) (q (w 0x6cc16682d585aa 0x8fc4c58785081e 0x258c09982291282 0x1ec44c687e91012) (w 0x10641ad41b392e2 0xec417789890632 0x15bc3ca83f8847f 0x2ccc5ed872700a6))) (q (q (w 0x8fc12f81d7175e 0x56450288e910e6 0x20244b1813300fe 0x23d211fc3230fd2) (w 0x8fe1e7823f1e72 0x1145c686ed0cd5 0x1fa450281590e7e 0xb36237874d0266)) (q (w 0xb3447487ab1025 0x258c38f823f1316 0x1ec44c687e91012 0x15aa11fc9710366) (w 0x154391873f02a6 0x4cc3a6846f0cd6 0x1fc65a88f4859b 0x77c47a435b80ae))))) (q (q (q (q (w 0x278438d898903bf 0x56402a80e10886 0xc6202ac1bf06b6 0x7ec439832705ba) (w 0x3aac50288f511d2 0xb344c5805517de 0x29d415282a3052e 0x6cc1e78133047e)) (q (w 0x1fa440489630e3e 0x1564b887b1131a 0x278211fc87307d9 0x2814474823f037e) (w 0x1144c4815901c2 0x1544a083450626 0x20244b181330e3e 0x25c43d8898d0fd2))) (q (q (w 0x197c36e89dd0366 0x197c4b887851202 0x22245cc8b8680ab 0x1563d980548367) (w 0x1544808a1b0715 0x3c6e5890680ab 0xa5e6e5800e847f 0x424152c2f10639)) (q (w 0x15602a8ca4859b 0x3392114c3e90451 0x212c471431993e2 0xd6e0848ab4868b) (w 0x23d21d8c1351681 0x31e448443ed96ee 0x240c2a98f0087f3 0xbbc161840f079e)))) (q (q (q (w 0xb0e2cc89b3121a 0x1eac48587a30aa6 0x23fa2bdc0550fd2 0xd6c39c890906b2) (w 0x15ec3498d43001e 0x2fbc01287e900aa 0xd64161816286b3 0x154c3d5890b0f62)) (q (w 0xb0e3d187e900aa 0x6a41accea71205 0x374a161cca50586 0x1cec4d9858d0e4e) (w 0xb0c48185c711fe 0x2422161c7b3194a 0x64c481457b8002 0xeec7538e988327))) (q (q (w 0xb0e16183bd1216 0x197e2f884cd17cd 0xb0c08e8c7900a9 0x1ec42bd89328cd7) (w 0x19ae33582c300aa 0x3ff2229c4530585 0x47450289031bbe 0x15433584530586)) (q (w 0x1fe03f88f480ab 0x23d2161c2ed06c9 0x4bc69e43658d4e 0x24ea229c583007e) (w 0x3242335c94305f2 0x173c6584693822e 0xfec619894111be 0x36740b081b71e92)))))))) (q (q (q (q (q (q (q (w 0x1a9e78d800f0266 0x1a9e353875111f1 0x23d2125c24b11e9 0xeac48546dd94ae) (w 0x3844fe87ab14b2 0x4cc0b0815f00aa 0x7c454d46a78d4e 0x198633086630886)) (q (w 0xcb4343c4430d0d 0x19840d883cf1e46 0x1be2376c7470daa 0x285c18f46f7838e) (w 0x1c6e36c86ee8df3 0x203238fc1351705 0x101c20583d30562 0x2b7a39fd0d11e52))) (q (q (w 0x1e16650874189ae 0x14423c9c701162a 0x1bac01189d90412 0xd1c176873514c2) (w 0x82448e451183ba 0x1bae1a382ed0676 0x1e562df85d1086d 0x243448587bf8002)) (q (w 0x21405e47e99206 0x4b414f800f013a 0x1bac5b7833b0262 0xefc48e8a3113da) (w 0x204e1a4874b05da 0xbb44098bf10715 0x2de448588a90692 0x6540ce8e2311b2)))) (q (q (q (w 0x27c0c348138312 0x2e22439c3bf1097 0x23fc4008901026a 0x93c572866d1206) (w 0x62417682c903ae 0x23fa127c08d0692 0x1444590890b0baa 0x4b4521874b001e)) (q (w 0xd24409824f13da 0x29b400742c9917a 0x26a42b0480191b2 0x2c8453681dd11d2) (w 0x4b4164800f0232 0x204c127871f13da 0x93e45e8a430692 0xcdc37585610325))) (q (q (w 0x5644d48413026a 0x77459080870276 0x1d2c0c482ed0232 0x15842cc413b8692) (w 0x24c50c8abf0e76 0xd240ac83c102ba 0x64a164c74b16ae 0x57450c82c90afa)) (q (w 0x3c0968b570212 0x1d2c0c483fb0276 0x22a209dca430692 0x93c09d82c98322) (w 0xfe4480413b917a 0x38fc2c48595049f 0x2a3c10e805316d6 0x14e1a4874b1682))))) (q (q (q (q (w 0x1654339847b11fd 0x2d0c58c89050b12 0x4c40968901001e 0x241c4548053026a) (w 0x204c0c481911206 0x4ec47a88bd0692 0x2e2c29088fe87f3 0x104e481858913ea)) (q (w 0x22a402b82b50465 0x7c42098b1902c6 0x241451886730676 0x24040078b4303c6) (w 0x281409a8131025a 0x240c48388d900a6 0x23d41a4874b05da 0x204c45e813b07f2))) (q (q (w 0x1e8448140538312 0x22f2029c0530336 0x78e46c813b831a 0x4d41fcce231205) (w 0x11ee3d083f88827 0x1d5c593891d1541 0xbb423d8349140a 0x14e02980d70312)) (q (w 0x14c3d090d31205 0x35d480388cc80a7 0x1666710890288f7 0x16242ca857d049d) (w 0x64404288a88e3f 0x58c09688d9001e 0x1d5e0c4815d1a86 0x1e43a282c90ac1)))) (q (q (q (w 0x2dac0b0833f1036 0x1d5c08e89c90252 0xd240c482ed0e3e 0x15f42c4824e8253) (w 0xd240c4833502ba 0x323a127c129140a 0x1ebc4848a55029a 0x93e1a4824f026a)) (q (w 0x16240ac8135191d 0x28140c4824f02c6 0x165448483490252 0x4a4502824f02c6) (w 0x23f2094c3490312 0x165c48388ff1c76 0x2404484803f0b1e 0x32ac56e424f826a))) (q (q (w 0x156447f851f02a2 0x3a94400900100ea 0x93c4818901032a 0x3c5a185991632) (w 0x62409a8131025a 0x93e094834900a6 0x229c459819111d1 0x942878b41022a)) (q (w 0x62408c8159010a 0xb2612781290692 0xcd655f87450c49 0x434a287c1291205) (w 0x434c287451f940a 0x37dc20082348ac3 0x23448088f50022 0x397c458401180ae)))))) (q (q (q (q (q (w 0x67400888b5115e 0x15dc5bc890b02b2 0x24340c4815d0b1a 0x2a445c88151037e) (w 0x14c127856105da 0x2424287851f0692 0x93c287851f066a 0x3a008c0530692)) (q (w 0x1d445a08341125a 0x56417680791c62 0x16641a48335153e 0x143c28f85610022) (w 0x4a41fd80530312 0xb12008c2c9049e 0x1b2c7d34129853e 0x2f145a6837109ae))) (q (q (w 0x28941e783f7134a 0xe2409c89070682 0x24343ae83fb05da 0x1dd430587e8849f) (w 0xb160298fa9079e 0x274094891d02ed 0xd0419d8137001e 0x4480824f058a)) (q (w 0x3ea4695818905da 0x4a60298011117a 0xa7c14a8ac30929 0x62419d86eb009e) (w 0xbb418d8a911a56 0x1cec1fd812313d2 0x22f409488ff00a6 0x17bc39741778022)))) (q (q (q (w 0x12ec0bb83cf134a 0xc6c48083911e86 0x23fc39d8123150e 0x182c0b882ed0252) (w 0x4a6029890d1f52 0x12ec26a8f6d1dd1 0xe4447e8f430896 0x48c2a585ab0b0a)) (q (w 0x241c480800111fe 0x1c2c38c874f0ea2 0x14c4868fa90252 0x441fc860b02e2) (w 0x5de00883f88253 0x4a60bb812904d9 0x78a0bbc0111179 0x20b2094c0110252))) (q (q (w 0x2a2127c6af096e 0x269436586c91d62 0x2b3a162c75d0f12 0x3adc403853f213a) (w 0xb141ec840107a6 0x6347b28321049e 0x197a162c6770eba 0x35c48342c9888a)) (q (w 0xcd647a86772002 0x4a456a8909068e 0x8642328ddc8683 0x1b1c48380a30dde) (w 0x17e43c3900f095a 0x23f42bc85190bc6 0x1ab426484cd184a 0xf4c7a185bf1f4e))))) (q (q (q (q (w 0x14743df83d907fe 0xc8400089011a56 0x2432051c5d10eba 0x379210cc0010f2a) (w 0x7c42bc88a3188a 0x8d411788fd00ae 0x174468e826b21ce 0xffc20083d31e86)) (q (w 0x241410c83cf07b2 0xbb400089010146 0x78c711834711ea 0x2424029890d0682) (w 0x441fc812915aa 0x439c47e40a382ee 0x241468e84bf04d6 0x8b425185d88433))) (q (q (w 0xc847be880d10d2 0x3d0c25d8219058a 0xf641ff840107a6 0x29fa10cc8ff0eba) (w 0xe4420190e7037e 0x17c403e80a911fa 0x240410c89a50bc6 0x23fc39d8123150e)) (q (w 0xd1c47a83fb0146 0x4ec0f183f91c46 0x14c0bb890d1a56 0x440948ad51212) (w 0x4600883f91f52 0x23f2029c02911fd 0x3bbc73a407d805e 0x1bec36f8e248147)))) (q (q (q (w 0x3da487384f50552 0x10448408d4111fa 0x28c47f80cd005e 0x39f43bf875b1eb2) (w 0x402c53f890d037e 0x23d439a83c30f32 0x1ea448186b701c2 0x24240a08d891202)) (q (w 0x2a601782da8147 0x241c05184b311fe 0x240c413849301ba 0xfec17680e10f52) (w 0x23d46c481410022 0x5143d38909066a 0x97a051c90b0022 0x2e4c0eb86211552))) (q (q (w 0x28945c789d91236 0x144400781370a6a 0x1d4405183471426 0x1e9c4848d891202) (w 0x28e176890b0e6a 0x37649f801b1e49 0x153a094c73113c5 0x23d209dc73301c2)) (q (w 0x1cec0f641778d52 0x7b670c8b0e83c7 0x249a10cc3490585 0x69c6aa422d834e) (w 0xb1602a8a9e8587 0x532090c1210695 0x1cec60d414d829e 0xcd62c0845e829f))))))) (q (q (q (q (q (q (w 0x9fa1a0c7390d19 0x14540d6427f8e76 0xd2e39a8a2e835b 0xbaa1b8c67f1bcd) (w 0x1b643b842eb85da 0xd563a28354888b 0x2ec2160c4330581 0x1b2c5d3445f873e)) (q (w 0x125633c8b648927 0x16c2133c28704cd 0x15426744b3873e 0x133e17c84e2897f) (w 0x3592271c73b0df1 0x171c428450f8016 0x146638c89228a23 0xcba28ec75d0f05))) (q (q (w 0xfd4496451f834e 0x135622884d487eb 0x2bca2a7c1c51c6d 0x186c6b445618cea) (w 0x165e371872a8b2b 0x23d2163c2c711e9 0x76447a42cb8596 0x75e0eb88f483b3)) (q (w 0x23d215dc2bb11e9 0x1a8447a42d385a6 0x176635588f48b63 0x23d232fc69d11e9) (w 0x1a8c47a46798d16 0x1a2e34888f48cff 0x23d2346c69711e9 0x136447a434d869a)))) (q (q (q (w 0xb5e16b88f489b3 0x23d215fc2bf11e9 0x23447a42bd857a 0x24e04988f4811b) (w 0x23d2043c08711e9 0x20c47a407b80f6 0x7760ee88f48107 0x23d21a8c35111e9)) (q (w 0x8f447a4347868e 0x82610488f4847b 0x23d2105c20b11e9 0x84c47a420d841a) (w 0x84610888f48427 0x23d20edc1db11e9 0x22c47a41e183c2 0x90612088f48117))) (q (q (w 0x23d2107c20f11e9 0x25447a435d86ba 0x91e12388f4812b 0x23d2122c24511e9) (w 0x92447a424d849a 0x86e110821a8493 0x7aa10ec2210439 0x8840f441eb8442)) (q (w 0xdb6110836c83d3 0x26204bc221012d 0x8841b740998442 0x886110836a86df) (w 0xdae2048f19080d 0x2992348c2e517a5 0x158c7a143138626 0x77c32146978752))))) (q (q (q (q (w 0xb54126469d8e72 0x1a8e10886668d43 0x1aa62c080930931 0x253a355c6cb2229) (w 0x1b7e4aa894d05f2 0x3a371c74b1219 0x1be649c86eb841e 0x7fe14881ff0ca9)) (q (w 0x3ca148c4ff0909 0xa7410d470b99a2 0xbb41a48bf0853b 0x1cbe32f869c8e3f) (w 0x18c2351c74f0d45 0xc1c18487050ef6 0x8c463390ba8eaf 0x176c16a4235846a))) (q (q (w 0x1c1c3d247718552 0xf7a3bdc30318ee 0x16dc60047839b6a 0x224444c80e50f86) (w 0xe7c0268c5721c6 0x1fa66238bca8f7f 0xcb4172828d0f25 0xf5c65083210652)) (q (w 0x19c3ff47938eba 0xc1a400c03d0896 0x5607a8147002a 0x904183cd83001d) (w 0x21c1834025804a 0xd34350424186a2 0x1a86049824c860f 0x204e1a880930495)))) (q (q (q (w 0xfa228bc51718b5 0xd341258e0d03b2 0x1d441a88f0a83b3 0x214639d831e905b) (w 0x255a434c6c913a1 0x1992442c03f0f62 0xafc12f489f8596 0x83c69a48a18596)) (q (w 0x4d40af8a7908ce 0x228e1a880930b02 0x166e004858d0b35 0x229e04981770935) (w 0x21c03f823d1455 0xd345bf423d86a2 0x10d432048b18422 0x10406144358d72))) (q (q (w 0x48c3794041818e 0x8e01180988187 0x3a7a063c10b1fd5 0x4b406346f3810e) (w 0x58c0138a54818f 0x6dc83e81171e92 0x2322013c589069e 0x7b2459c8d50036)) (q (w 0x7b62a98bdd0036 0x3a45fc21120dd 0x257a472d01900fe 0x640e948f58036) (w 0xb847ab830511ef 0x1fc63f888030732 0x34a45ba89d714ed 0x245609a834f0352)))))) (q (q (q (q (q (w 0xce47738d9d1a75 0x1a9a48bc1350ea2 0x4e419c491980fe 0x36446044921841e) (w 0x248e3a8852d1aae 0x346a01cc039028d 0x60a149cd790526 0x249e1c8839f146e)) (q (w 0x24b633e839f0e55 0x8720b4c16905ed 0x33c410e42f79d5a 0x22c041800e843b) (w 0x248e09a89229267 0x1c9c2988355001d 0x26ce0ee8150931b 0x355a4ddc0871f1d))) (q (q (w 0x78459749bf9a72 0x2aea0f0c6790c3e 0x2d1a4ebc68d08ca 0x37b435349e38876) (w 0x1a9e296834f0012 0x152c2a4910f21f9 0x43f42a449e79bde 0x14b41b1891893d3)) (q (w 0xb5433249198012 0x1b9e37381e893db 0x7bc12f82f303b1 0x93412582c70576) (w 0x57a0ecc68d0422 0xc1c52a820f14ce 0x2902163c1770b36 0xd4409a8be30422)))) (q (q (q (w 0x93417988a093df 0x368a416c351105a 0x1a6c54049f585ba 0x3bec0ef442b8856) (w 0x28361468f7a9413 0x3d02509cf152031 0x77418b4a1989ce 0x26342a54a2b8232)) (q (w 0x1d624c6cabf023a 0x26fa517c8710bb2 0x11c6ab49bf8a5a 0x8441204a378086) (w 0x1cec1a486249483 0x26365a1898c9487 0x299a52bc02f12c5 0x29860ae816100fe))) (q (q (w 0x5740b0807f14f1 0x19947ce824a94cb 0xcfc29c824c94db 0x82412f45398672) (w 0x287451882f30672 0x29f62588c5294eb 0x2c12163c093058d 0xf5c3e34a7f83be)) (q (w 0x844345824c9503 0x2a4e33e8a92951f 0x282c52c83990a9d 0x2a6e1cc906c952f) (w 0x13462ad84d10ab1 0x3be2192c325093d 0xb9c66c449f958a 0x190a2acc2b11802))))) (q (q (q (q (w 0x187c34281f118ca 0x12ec68e455b87ca 0x17662ec8b288c87 0x20c29cc5390495) (w 0x31cc1234a9f841e 0xf641414aa18676 0x1407288928507 0x1d142c58a2e800b)) (q (w 0x3e347fa472d8e5a 0x2d8c3c489d119ea 0x18c23c4c75d0c36 0x2bfa318c6b10396) (w 0x19d452b49d18bd6 0x4a24fcc98b13f2 0x82417541298c3e 0xc1a175c3b9140e))) (q (q (w 0xee60418177041e 0x11412f81d70cc9 0x75c1234a2f8416 0x35fc017829894af) (w 0x9140df8a0a9547 0x2d7450c8edc9553 0x554120800f1433 0x287a0aac07f010e)) (q (w 0x253a50fc68b041a 0x1adc02d4ab58f5a 0x197c0ef864080b7 0x1ae684086b91577) (w 0x2392517ca2f048d 0x6dc063834f0de6 0x31646af46f38b12 0x23964d187070a4a)))) (q (q (q (w 0x2b060ed86bb1181 0x1cc436081db0c7d 0x2b0e043800e8d83 0x2b6617a8ad180fe) (w 0x2bb609681090781 0x2bce107807b0489 0xd1c10781391035 0x2c16795894e9603)) (q (w 0x3b607685410025 0x222e0e987f31115 0x326c20886190d39 0x16947d5469d99f6) (w 0xf446a29066961f 0x2c3c50788451872 0x283a58ac2df1906 0xf444f98abd19fe))) (q (q (w 0x380c3b285cb0b76 0x439400c82df1a0a 0x199258fc67506a6 0x31b415f8a2f1586) (w 0xb3432f8a05022a 0x4560ef835d0e72 0x102c203817b05cd 0x5ee25288450dd2)) (q (w 0x1fc242cc85911fd 0xadc408881921b2 0x2b1c3b285bb050a 0x1e5a590c19b1eee) (w 0xe7c3b2840707a2 0x216642c89029647 0x32f2593c3511e39 0x1db429984732122))))))))) (q (q (q (q (q (q (q (q (w 0x12a63a484ab0952 0x1aca42cc7a110b1 0x6a453d46b39116 0x29ee33a89629117) (w 0x12ca594c5c712b5 0x3d5a599ca9b1a3a 0x3d41f3875f0d66 0x101c14285cb1666)) (q (w 0xe7c0cd87652216 0x2d1e73b89009683 0x6ac04983512035 0x183c3b245938b26) (w 0x6416f81050fb6 0x386a082c35321ca 0x2d5e30d859508ae 0x236244fc1d7113d))) (q (q (w 0x6ac5ca4b658b92 0x2dbe15f866496d7 0xcde19b8c730489 0x3cda169c2d31509) (w 0x29645058a9b0752 0xd445208538950b 0x187c1c28211026a 0x10cc14b4b758cf2)) (q (w 0x84c232868d0d52 0x228454742139c82 0x383409683ef15a2 0x8444de83511d8e) (w 0x9324dec6d50d16 0x2dde34582bf041a 0x25025bfcdfd1215 0x2e0e30f80d70cc2)))) (q (q (q (w 0x40c2a8835f0fa5 0xd7e23a81038032 0x2b3a0e5c1050396 0x2c9223ac7fb1c6a) (w 0x72c1a947d383e2 0x295a0e5c5cf21ca 0x38341f78a311142 0x1a2c17683470422)) (q (w 0x7f60fe842e87df 0x282a3fdc1a719ed 0x15047f84225844a 0x1a2435f4a578606) (w 0x1dbc12f46898c3e 0x47c5d9831e8d7f 0x26604c80be863f 0x150a05fc2ef15b5))) (q (q (w 0x35c4c44425884a 0x150e33b867d1316 0x34723b7c1351975 0xa7256dc77d0ba2) (w 0x3b5214ec3e51d9e 0x1e8c4a64b8985be 0x2e3e2a08308971b 0x21e25c9c0e714c5)) (q (w 0x2e3e1cf81c7171e 0x16423cec51b0f39 0x1efa2c8c3d1073e 0x71c3bd47bf8556) (w 0x21142f490128ef7 0x364c2e582e70662 0x1efa5cac19d1d22 0x1efe0cd910b0eca))))) (q (q (q (q (w 0x123a5d3c06d1945 0x2bf41ca4baf9072 0x15dc1a8892295fb 0x15ac78d89f09247) (w 0xd4409a80930c92 0x23e2324c5730a5a 0xa142e58a0f07a2 0x2b1c3b284070b76)) (q (w 0x19747104bb1873e 0x13244858bb121a6 0x40240978473001e 0x43fc2b48d97134e) (w 0x216429687490aee 0x23541fc8b1e88e7 0x11cc46188c711a2 0x286c45e465d8f32))) (q (q (w 0x240c42c865d134f 0x145d3465d91f6 0x1667d8149002e 0x102c54e826305cd) (w 0x3943e187cf2106 0xb7c88f8d0514c6 0x266c4a4896b210a 0x330459040178336)) (q (w 0x172c7ab8f6f0c5a 0x378c49d83e71682 0x3ddc1428765128a 0x259a5d9c19b158e) (w 0x39459187c3210a 0x2ecc1a9911f05ce 0x66c00b8f770eca 0x19743cc89030f02)))) (q (q (q (w 0x3d04027856e802f 0x77c32f824885cf 0x1ec4ed90b08493 0x228425682490b42) (w 0x197c34e8c6d086a 0x19d439d878103be 0x1a7642c812311fa 0x186c64d85bb02f5)) (q (w 0x19d40cd85cb19fa 0x12a4173869c9647 0x14b43a48553095a 0x77c42c865f086a) (w 0x13c021824885cf 0x138a21ac46d0ade 0x174c06080c502fa 0x2df414f850d04b2))) (q (q (w 0x1b412488a9043e 0xb9c21a814900ae 0x24140ef8c6d1142 0x23642e581231646) (w 0x504296874911fa 0x66c2e788590e76 0x19747fd88f9120e 0x235200bc903002e)) (q (w 0x1542060c8f11ae6 0x7c4281417d879e 0x11ac2a88b25079e 0x120a10fc7490dc2) (w 0x5c47d42e7a1f6 0x27c45148c74802f 0x10d62b98d790526 0x10d4235c3591215)))))) (q (q (q (q (q (w 0x5c236c5730aca 0x21643cc852d0e92 0x6c470844a98f46 0xca459283cf03e2) (w 0x31c4296857715a6 0x87e10f82df10b2 0x2ec43b283d50009 0x66c1cf8f770816)) (q (w 0x87c45e88fb11fa 0x1b543cc890b11f2 0x216463887a30d16 0xd4a10fc4a91206) (w 0x231487285cf06be 0x365c588856486bf 0x138e29687490ae6 0x1e8c42c821f002e))) (q (q (w 0x6c450f8ac4802f 0x116a281c6d508b6 0x2c241df88510e42 0x269c42c43bf83ae) (w 0x140c1e7836a8adf 0x236409183bf0e92 0x15bc47d83f90b9e 0x1e643d1890b11f2)) (q (w 0x216410f80171436 0x412c47640179206 0xbc2b284350b9e 0x2a8c29687490ae6) (w 0x2f8210fc8590f32 0x15a4097800f03c2 0x14b43a4857715a6 0xd7a1b5c85918e2)))) (q (q (q (w 0x230c8728ac704c6 0x24ec33d8b4086bf 0x12a463880170f02 0x19ec4f943bf90b2) (w 0x98c7bb911f11fa 0xd7c1df90e5158e 0x191c29d836b07f2 0x3fec42c8c710f46)) (q (w 0x116a1b5c0170952 0x10b40be820d091a 0x19ec4aa83e50c3e 0x19b41b58939129a) (w 0x12a463887a3002e 0x1afa0bec90310b2 0xf9430f8a3b041a 0x14b439d8be1041b))) (q (q (w 0x5f41b5c74910b2 0x216400b84a918e2 0x276c0778b20802f 0x1e042a98005120e) (w 0x1d942058407050a 0x22f42e5839f0b76 0xfe447e88590cb6 0x5c7fd88590cb6)) (q (w 0x94c4328f6e800b 0x240c00280b882fb 0x306060898e800b 0x173c2a48b1d1175) (w 0x23a21dfc8590cb6 0x3041df88cd1ae2 0x22c24e851b0326 0x3b7400784350862))))) (q (q (q (q (w 0x5dc2b98d970aca 0x1e642968749000a 0x1600b88590cb6 0x22f44818f7711f5) (w 0x198c0d883cf1216 0x1b5434587a30422 0x196c3cc8749000a 0x2182002c01710b2)) (q (w 0x41343d188dd1682 0x1e0455189f9043e 0xc8c42c865b0f32 0x240a0c9c005002e) (w 0x168c0d883cf1eee 0xf94331890b0c5e 0x1b543d18c710422 0x1d24002866d0326))) (q (q (w 0x216400b865b0f32 0xc740ee8c44800b 0xbb439d8a170782 0x143d18b01068e) (w 0x1e843a48859002e 0x5e39b89e2800b 0x255a0c9c5910abd 0x1c342a541b188e6)) (q (w 0x15441e781b108b6 0x143cc88f91a7e 0x15a4097800f0236 0x15dc29687491b2e) (w 0x3c120d8c7a310b2 0x233c74b81f103f6 0xd4c2e790a70206 0x216429d839f21ca)))) (q (q (q (w 0x6c446180d91712 0x1206ccffb000a 0x2532081c8fb17a2 0x14081893b0326) (w 0x11b47fd80d90f46 0x21643cc852d0e92 0x196c08188bc81b3 0x1e8c47e885901b2)) (q (w 0x23ac49688e08327 0x87e49688ce8363 0x3043d185cf0361 0x15cc0178565086a) (w 0x1d2406c865b0326 0x21643cc80050a5a 0x286c42c40059206 0x22f2060c8bd000a))) (q (q (w 0x1e8c08140d980aa 0x1427188fd0182 0x44595400590b2 0x1e8400289028183) (w 0x248c1088338800b 0x1f52081c351026a 0x4845264193a102 0x215c45488d91566)) (q (w 0x173c1a980ef01c2 0x17fc30085e30ea6 0x240c42c8577000a 0x23ec00285fd11f2) (w 0x2c7c1af41219ff6 0x48446288cd07f2 0x17f47fd88f90a76 0x2ec2090c859000a))))))) (q (q (q (q (q (q (w 0x5041fc890319ae 0x17f42f1812111f6 0x4863d18ffb000a 0x22f438985771b51) (w 0x21642968749067e 0x34da09cc139041e 0x434c20341b1937a 0x40c0d883cf0272)) (q (w 0x23ec45e839f06a2 0x4847fd847710b2 0xa1427b8c868207 0x102c3b286150b76) (w 0x23ec1cf83f92106 0x17fc25684af0bfa 0x347c0a08ffb0c02 0x240c08180050bc6))) (q (q (w 0x40e3d180050bfa 0x413a090c68b1a29 0x17fc25686b906d6 0x4e642c80050c02) (w 0x241c67e861b02f5 0xb5c06684c10242 0x23642dd84f509ee 0xfe42e786152162)) (q (w 0x4e447d88f9120a 0x11dc25785fd0bc6 0x40c35c8a1b1ff6 0x1430085ff095a) (w 0x1e3c5fc40cd90b2 0x1ae406683ef0c42 0x18042ff84ad0a5a 0x2164081873b000a)))) (q (q (q (w 0x1e8c00285fd1206 0xe7c600840a819b 0x211444385b711f6 0x17fc25684af102e) (w 0x16ec30a84f70c02 0x3fec00285e3019a 0x64c48241038f46 0xe7c869872b022e)) (q (w 0x2312090c57711f6 0x40c3d1812107f2 0x33434085fd1ff6 0x216400286010bfe) (w 0x446a090c859134e 0x28402080990046 0x236428a82d9035a 0x6240c7881d1152))) (q (q (w 0x209a011c141095a 0x2c1c08180e10326 0x154c0908d1f0046 0x17fc30085e310b2) (w 0x240c0668477000a 0x231a011c0050bfa 0x2a0a04cc8d51b4e 0x23f4050c1770126)) (q (w 0x17fc25688590aee 0x22f401180050c02 0x43c449689648207 0x17fc2568ea9022e) (w 0x15dc01180050c02 0x3fec011894d10b2 0x4e61cf8b3c8243 0x48417c892d1209))))) (q (q (q (q (w 0x5ee7fd88590aee 0x5ec0d6c5cf11c1 0x12b42bb81210d2a 0x216400286010bfe) (w 0xbc10f41219ff6 0x8c46385730132 0x1430085ff095a 0x40c09088c510b2)) (q (w 0x8c47e40998f46 0x15cc21480f68207 0x14b404c8a1b118e 0x18042ff84ad10b2) (w 0x152204cc023000a 0x10a42b98099163a 0x18042ff84ad0206 0x5b207bc859000a))) (q (q (w 0x10d414789c50a26 0x236445485730852 0x1d240c7819911fa 0x3dc30085ff095a) (w 0x8c00288590132 0x1600285fd1206 0x3ca2011cd1912f5 0x3df4203840904ce)) (q (w 0x360c5684099a0ea 0x3de3458211105a 0x1fa2081c0051219 0x10241578fbd0e02) (w 0xe4c3e7841b0832 0x41d43fe845d1efa 0x16e425280ed0132 0x1fcc41f86cf0b8a)))) (q (q (q (w 0x17142a98cd519a2 0x56204cc5c70bda 0x262090c351026a 0x102204cc1030c1a) (w 0x211463e8f7d1892 0x3cc2278f9a82db 0x98c18187010e0a 0x41d42058e270a82)) (q (w 0x226c252816d0736 0x16e430a84f7108a 0x197c0f7416d8b8a 0x2aa4658417b905a) (w 0x3c169804b07d2 0x564070810702fe 0x31404e809f149a 0x1eac45b808d2222))) (q (q (w 0x23ec1b182d50352 0x2312025c61509ea 0x14440b6804b1fa6 0x26430a84ff09ee) (w 0x23fa025c8ff0206 0x23f402580999372 0x5fe753890a8097 0x12e47f804b16c9)) (q (w 0x2341618a770241 0x2d540bd41b186a2 0x6c4490820f15e6 0xb5c1a881350586) (w 0x1445488f9011a 0x3c089812082f7 0x248419e82f515a2 0x5ea0d8c3510ea2)))))) (q (q (q (q (q (w 0x6741fd81891df6 0x12c081860b07f2 0x87e2e386ce82f7 0x171c652417b82f6) (w 0x5ee0bd88fe8587 0xb4e3c38af70f19 0x12c8698c4b02fd 0x1d345ba404b82f6)) (q (w 0x19d447c8be1120e 0x5ee45e804b11fa 0x1adc3608a1f1c49 0x1b0471242d78e62) (w 0x5ee823817a86bf 0x87a1b5c775059d 0xb5c4d0417b82f6 0x2f7c2e3874d0c3e))) (q (q (w 0x12c336800511b6 0xefe10f817b1df6 0x2dc4788a091e9d 0xd1654585c7068a) (w 0x238205bc5c9016d 0x3d3c3d581bf01fa 0xd1405b8be11216 0x3f616a840e816f)) (q (w 0xefc0818ddf016d 0x12e47f804b02f6 0x39d205bc0ed1fc5 0x5ee2f6860f0e7e) (w 0x1b245b180b71ce9 0x3e1a05bc5c50b72 0xb4c1ff870114ae 0x184c05b878d0f0e)))) (q (q (q (w 0x2de0bd816d09b6 0x1c0421780cf10d9 0x203c22e8a0f051a 0x59c7f182d301e6) (w 0x3b444d8c01107a 0x39d442288190fc6 0x184c26d85c50b72 0x313a067c17b02da)) (q (w 0x18c3f08acf02ce 0x202c403841b0a7a 0x134c366847f090a 0x4252031cfe305a6) (w 0x1c041ec83ff1f2a 0x11fc85a8d0f0892 0x33c031854101da 0x5ec0b684db0c26))) (q (q (w 0x18e05b85b90b8a 0x40c0b885530096 0x111c37e8c1c816f 0x87a067cf590d92) (w 0x18a05bc8fd016e 0x1eac47040638b92 0x8c30185c900c6 0x2dc2a9804b000a)) (q (w 0x18c2e488e280c7 0xf6c2a84063816e 0x18e03188fe816f 0x219441c84272169) (w 0x3d5c7a5888f038a 0xb847b783990b6e 0x16ec2e5875d04a6 0x59e09a88bc81db))))) (q (q (q (q (w 0x1a2c35b861f06bd 0x17b4364878c82db 0xb4e390892882f7 0x2972143c28715bd) (w 0x31044da8293138a 0x18fa149c52d0ae6 0x296447c43458cf2 0xd945a7887101c2)) (q (w 0x242447f839f061e 0xd7e801890b0b8e 0xc3c070901d11f9 0xd7c2e3890911fe) (w 0x241c5568904877f 0xfc19984dd0822 0x171c48483bf11fe 0x45c46c433386be))) (q (q (w 0xccc47f830f117a 0xc3e2e385cf1212 0x187c34286b70379 0xcce3dc8908837b) (w 0x1aca187cfc5061e 0xc3c484435f8836 0x63c0788b06861f 0xc3e1878af4877f)) (q (w 0xfbe4a78b2912a5 0x25ea20dca351191 0x113c7174429a14a 0xc3c484442f888e) (w 0x10c60d08c74861f 0x10d62fc85fb0c0d 0x7be126827103dd 0x58c0ae80871499)))) (q (q (q (w 0xe641d4880682bb 0x111e635823284e3 0x11262bc856d196d 0x22c3328cab16cd) (w 0x5a045c177001e 0xd4407b411b8236 0x3a6c04486e681ef 0x35ea215c69b0856)) (q (w 0x4d45f185af0e46 0x11b6232874d0b02 0x8ca239c57d1b31 0x196a0fbc1f704ce) (w 0x12f47c8448d886a 0x1aec0ed86650c82 0x24220edc2590596 0x24d4332425995ea))) (q (q (w 0x39f43e142cb848e 0x25ec5fe8998893b 0x3f1448444a992da 0x12f60148902895f) (w 0xf7a260c6711335 0x134e2f789a5173a 0xbd41a6893303b1 0x1cdc1a241d99162)) (q (w 0x3ecc3be43458c3e 0x9ac1af44dd8eba 0x12cc5238f5b0612 0x71c599426b873e) (w 0x101c6ff8f7c86bf 0x1c8c2458eba89c7 0x8447ef8bed0cc6 0x122e0bb874b0daa)))))))) (q (q (q (q (q (q (w 0x22fa281c58d10b5 0x2b6429c451186a2 0x1d3c3458211067e 0x2a7c533451386a2) (w 0x4b4568451582be 0x29a402080b0825b 0x6041e38273013e 0xdd428f4041830e)) (q (w 0x424c287873714aa 0x6ac25384ab09de 0x45c83e8589035e 0x234417c89928163) (w 0x6d40468a12835f 0x541988e8e836b 0x17ac84e82df1592 0xf1e33588c2802b))) (q (q (w 0x2642253c30f1201 0x3a3a255c97b1cee 0x13be2e5860f213a 0x17ac0358b031c09) (w 0x9aa287c95d00d7 0x3a3c2ae426b81f2 0x16ec53180f501ca 0x3a9228fc5eb0b96)) (q (w 0xbc4cc453d861e 0x147444c454192da 0x10e428f83328acb 0x13ca253c259094e) (w 0x13ce0cd8c57152a 0x195a253c4a7095d 0x1e7c48444af851a 0x1e7c253890c8a3f)))) (q (q (q (w 0xb7c03444a79212 0xc3c72f890080d3 0x15b625388bc8ad3 0x13c221cc5690871) (w 0x10e448644f18c1a 0xf8a21cc9090f3e 0x233a2b4c5e50bd2 0x230a2b7c8c7005e)) (q (w 0x24322c8c8c70e5a 0x14f419982591996 0x16446f888f884b3 0x10e4484836504b2) (w 0x24243cf88ff094e 0x14f63528df084b3 0x16464848d3f1109 0x242401f84c11339))) (q (q (w 0x3c3c85385408983 0x1dd42c8839f0982 0x231429e89388983 0x25122c8c7b106ce) (w 0x14f601f89670a7a 0x37c434c86a512c9 0x19cc39543c7878e 0xe7c2b6853d078e)) (q (w 0x242419984c10b22 0x964253843913aa 0x3f1447f89090f3e 0xc3c5a342599212) (w 0x24243d7890304b2 0xc3e1be907284b3 0x4214199cf7b1649 0xf1e0758cd086fb))))) (q (q (q (q (w 0x187438485a50a55 0x12120e9c1d30fde 0x210a21cc44f00c2 0x266a009c45d0026) (w 0x6c473445d9c32 0x17a443b44a791e2 0x14ae3d689508983 0x1c473480e1028d)) (q (w 0x37041d483328a7b 0x7e4322456d94b2 0x39459283290616 0xc2e16f8c59028e) (w 0xc22194cab512f1 0x19522c8c9b11e6e 0xcea093c653024e 0x14ac4c245a38412))) (q (q (w 0x14ac73483288a57 0x169631483048a57 0xf7c4d287411789 0x69427e84808bf3) (w 0x22442db41a5896e 0x3a0445283c90b4e 0xbfc0fa8e2c8793 0x17c487382330602)) (q (w 0x9643408b9d188e 0x7d63ae80e500e2 0x16dc25d9035111d 0xf242fc82ff9ede) (w 0x964340869703ea 0x14045e241f580e2 0x3ac6da8b63141e 0x112c33a84d51eba)))) (q (q (q (w 0x3ba2180c2591536 0x3d74075830101e2 0x964225867509aa 0x13f60cc81488903) (w 0x329447d91191205 0x262c02589808bf7 0x12c4b745fd84b2 0x52a2ffc25912e2)) (q (w 0x23e2300c06d0332 0x9622fdcfa90bf6 0x183648086078206 0x252a309c1031201) (w 0x183230ec93f000a 0x1c941c445fb8bf6 0xc1c1238025070a 0x84434582d5069a))) (q (q (w 0x1d821c4c8fb004b 0x43ec44b884919aa 0x33ec00984fb0292 0x514072813b0822) (w 0x14b41c489030336 0x4e2fd890b120e 0x11dc009804b1205 0x4e7d4890104b2)) (q (w 0x261409dc799130d 0x144c045fb8c0e 0x4c2fd4629933a 0x187c16b88e08027) (w 0x1eac4a9862f1ae6 0x1d34336825908ee 0x3bec47c42d7920e 0x242c00982d70bf7)))))) (q (q (q (q (q (w 0xe14655877885af 0x187c35b8f4f05ea 0x11dc263862f01a6 0x34e399874d0cda) (w 0x23a430f8c1702d9 0x2adc06d416d9312 0x187c5608193182e 0x1ccc10886d70e9a)) (q (w 0x5b453180e117c2 0x1b5c39980d310ea 0xb5c10880251216 0x96433d866d08ee) (w 0x34e4808013120e 0x262406dc7310379 0x36c4bf416d931e 0x17fc0b6804b130a))) (q (q (w 0x96433d847701a6 0x4e7d48013120e 0x31ec4d080cd1309 0x144c240cd84b2) (w 0x4c06640d39342 0x33610890648027 0x4c06dc1ed1215 0x110c5cc401384b2)) (q (w 0x1044118838103e2 0x1adc7a78779037e 0x5b603886810e62 0x429c2ed83731815) (w 0x1c45e887ab12aa 0x6f647c90a1077e 0x3d41b982651599 0x429c2ed81f91a9e)))) (q (q (q (w 0x2b8c0e38e7306e2 0x1c40de89891282 0x327462541bd8026 0x29147a541ed80e2) (w 0xdbc4a984030826 0x2b8c2ed81f10f56 0x6f40f68b2b1312 0x1c43a9874d02da)) (q (w 0x240448382590026 0x30ea0dec90b0f52 0x6f4002899117a2 0x7b648082590026) (w 0x140b6853d0951 0x7b4480825908ee 0x9640de862901a6 0x19c84640138026))) (q (q (w 0x96406d801282db 0x1b442f381b88027 0x1d742e58c6301e6 0x3d407281d2837b) (w 0xb7c3ae8a59153a 0x128c40741d38456 0x15b20f6c8470b52 0x213c38481ed01ca)) (q (w 0x74c1cc827104ae 0x8ac16f87f1112a 0x3ca0e9c75d09d2 0x3ac2428cd1099a) (w 0x74e29d81d281e7 0x18401e889d01e5 0xf6c2ee8f7b101a 0x74c33d8551164a))))) (q (q (q (q (w 0x1d7412c84e90456 0xf42e385fe807b 0xf6009890308ee 0x3d0a079ce4d0c4d) (w 0x23e20e9c3a90d62 0xe24480403d807a 0xf4481810f120e 0x1c4185403d8026)) (q (w 0xdc47ab85f883f3 0x1a040388697038e 0x7e447c42d784b2 0x8ca0fcc03d0026) (w 0xc2e3ae8c4707c2 0x43c2fc85c701d9 0x1a04038830b0d2e 0x23044b8436f84b2))) (q (q (w 0x3dbc4d881bf0d5a 0x17e44c483991eae 0x1c4185869705ae 0xdbc4c582590d02) (w 0xc8c1b7890285af 0xf601e81f90026 0x4c01e80d10eed 0x1ddc01e41f991f2)) (q (w 0xb8c87d814686e3 0xdce6da8305100e 0x201c87d8be10905 0x1a8c48284430642) (w 0x152438787370822 0xdcc07080e50a96 0x15c4345853707a6 0x1d7423b89070a5a)))) (q (q (q (w 0xdce12c839f0a3a 0x23fa135c75d04d5 0x120a1b9c26b06e6 0x43ec33d8c8d0072) (w 0x201c68e82e30c5a 0x14746da83050612 0xe7c3ae8b450976 0xdcc480438184b2)) (q (w 0xf400981f906e2 0x176c2008b7a807b 0x14dc25d83d31a3a 0x7e41918371168a) (w 0x1a0403886970616 0x964009875d007a 0x1fac03081a4807b 0x421440085f105d2))) (q (q (w 0x2c940b685dd0f86 0x13a407a80e5212e 0x2734839822b0aa2 0x4c47c875d061e) (w 0x2a6c2fc416d807a 0x17ac45f41a59b6a 0x41920fcc903120e 0x255c4a98b370d16)) (q (w 0xd340fc42e98646 0x1ddc0b6803d05d2 0x7e61e482d682db 0x1c418581f50349) (w 0x182c12c83c90d02 0xf4009816d03f2 0x2db 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,123703179010133),(1,77078282337941882249027756),(2,17114521721),(3,220453289377796),(8,100609676443681),(9,5608368700841490030617),(10,314467903397401871777993760793),(11,8449581681490282053765),(13,139102516093015),(15,30240126803997),(16,65288930955623952536486021),(17,1144030864054665313),(18,1040449724376080424),(19,8301994206005082431641),(20,123709488275657),(23,15369674953),(28,39034340671495),(29,314474553374925523721753387052),(30,45943867077765076756111385),(31,2040039),(32,41874901118511740072501528988069494837),(36,38388006922706447633989661),(37,64987585124560023427915816),(38,1842001387404394521),(41,123709488177236),(42,12953264180),(44,1318505194573120701241747661012996),(45,76473339781261803480842292),(47,3837138962656105013255),(49,64987585124560023898038325),(51,40135731388421),(52,207992062516618659903748325382),(53,572013784035156023),(57,2109625640724954896890133483814928),(58,66527433515093),(61,79723788034088),(62,15369674824),(63,84121834545192),(65,110510113611816),(67,84121834528808),(69,557138307089100190409538191400),(70,84122371432488),(72,1013431976244879520),(73,110511187370024),(74,136901613223976),(75,7379346223155702169641),(76,116551789576217),(77,140203168415808),(80,7969952819276588195880),(81,824226905892225049),(82,69823436044574059461533828),(83,4686035998007196393489),(84,1031441415407927321),(85,2109578588423922127133101053329414),(87,932347388990988431),(88,4564069586150141890213012730749073),(91,69822948237365),(92,2089024),(93,1121523865061089332),(95,74357940935341591244529716),(96,6751837129488111837209),(97,7859182271294428389428),(99,65289853441460719838240915),(102,70126220757639103253241896),(103,38387859348754407243718697),(104,4686036000755102965813),(105,1134976383652405334),(106,98417364869254),(107,127008962437172),(108,12952436760),(109,5608368711288796930101),(110,1139528365683712054),(111,328791912003870725),(113,126459139006569),(115,1824004580007124998),(117,57179772624966),(118,2576175536109233845583188723146793),(119,436900845800923153),(121,170159296240658026381350225396700841025554),(123,1040449723704746024),(125,1032256),(126,7121298999747529670696),(127,46733271146501),(128,10470006869),(129,14429438073),(130,170157800778025701690986824958767591030808),(132,84122639949876),(134,86321663205428),(135,4686035998006323879961),(136,117107988783156),(138,1031410636598706216),(140,84122639835188),(141,8449581681490282094725),(142,117108257234996),(143,86321663090740),(144,64986515033277358788378664),(145,117108525670452),(146,117107988668468),(147,2231322579063310783884993268908072),(148,1139537714687320260),(149,954848892909838389),(150,824242854582886440),(156,864776898751209525),(157,139102583242838),(158,35738087759892),(166,7859002109165579575348),(167,972894631594532916),(168,959367336950964276),(170,569517405213601089508321861672),(174,65289927187891973176590376),(179,118209782145048),(180,7748474770410060284051),(182,45943867077757929326551065),(183,122608030015634),(187,15638011944),(188,109959283810345),(189,572013784035090494),(190,37782621617138756137476149),(191,16912711777),(192,623979814585573784367605579829),(201,8449590688689537269908),(208,8080498149338322731155),(209,2662693),(210,314474552673773598089358458900),(214,864776898751504448),(215,8486461651134788173848),(216,532371647621374206332428795944),(217,64987142393719795766599721),(218,557138307531822052027327979560),(220,314474552969038610054706028588),(222,7423676389489185297382120318402592),(225,463926289976598566),(229,20771256480105547841791388050602131480),(232,722988418740655753939327975428),(233,572025878931218477),(235,95118829191208),(236,631419243914247312285203079208),(237,5152306513027436895630176055304232),(238,90718635196456),(239,125905154768936),(240,1040457422299242536),(241,959370085729984564),(242,125905692565556),(243,125905155432500),(244,774709854475821097),(245,1026915284114505769),(246,8113946876473259188664908760375314),(247,4706083584321814436235244072247336),(251,4685941425711475925000),(254,4464575976734726627335),(255,3837386691972967079983),(256,56630687752199),(258,8486529200182671515712),(259,222855504012178968679329153063),(260,100617059360808),(261,96218475716648),(262,631423777976501805285156225064),(263,100616522227752),(264,127005875298344),(265,8523427204579470811176),(267,609136625549358421578225959044),(268,1040432129505288244),(269,819750800901324841),(270,4665503919507254170815735641989161),(271,6510256192),(272,9150449853405432553513),(273,468416697343705096),(274,2029380561430907093001),(275,1843326),(276,7932969247040047595572),(277,572025875844210733),(278,7969700589106730508421),(282,2535558722512368551832727704436744),(283,1134992878205673496),(284,38388006927186405009727526),(285,314458835273050539804672106521),(286,74357534913280897411260456),(287,7933005259341841858662),(288,64986515060298955814387752),(289,35738289020960),(290,6789194543930004275240),(291,8560118009300832780328),(292,8449401510561984184360),(293,8560118003803140194344),(294,8560118009300832550952),(295,563016480787832909),(296,1139536058171293783),(298,27203967239144244330627097),(299,220455974060076),(300,983093),(307,572014334193311791),(309,314474552046624838027193942041),(310,1843320),(311,59927746158624),(312,1783494176009527342),(316,1139527816062410804),(317,8523368657784918950023),(318,1044961022799355956),(319,972894629849505844),(321,572025879065534511),(323,4095636594410358448172),(325,572013781216280623),(327,972894631259349140),(328,3837359656632313847816),(329,1148536116775297181),(331,8523364146484884848772),(332,9298194951023394496617),(333,572025328839942191),(334,9408879935012694573097),(336,126451958226985),(338,9002839860471584153652),(339,122106193546839783446552605),(349,106114751782952),(350,97318524297256),(351,11879702568),(352,8449590689238487203973),(353,12952805461),(354,7785350241959946649652),(355,38219686409193439637293675776390144040),(356,4949435350482684517183371896021065),(357,574473698252265859756737200168),(358,9002839860471919697972),(359,1135023666544517174),(360,12483698833),(361,139104060145843),(362,12953460776),(365,109953914503193),(371,119989724848320537444950034),(373,9076667382909312073768),(374,12282388532),(375,12550823988),(376,12013690932),(379,69521425955105633276846121),(380,125908377215129),(381,109959283810407),(382,4685909891720541642807),(383,2576175533691013158871469173973013),(384,38388006922701498959175700),(387,8560158545545769582632),(390,101716839407668),(392,103916265316404),(393,9076829514694921470004),(394,7951016556957226502676187510800430),(395,846777896022474804),(396,4706083593995028985776418560475268),(397,9002857885867223187508),(398,9002839868169239298100),(399,73751411773992799587835956),(400,563017030409134125),(402,2089303612808252278287980057387012),(404,1013426472713093184),(407,534838459797035636284502196369),(408,6510305367),(409,252557299467982552382476451846),(410,7933032307332046069895),(411,472950223541218124266982146088),(412,855785096552431766),(416,8449478081654073696308),(418,8707903660213207859240),(419,101717106917416),(420,101717107744820),(421,9334881261495541506100),(422,106115288719400),(424,101717107744808),(425,562985691240636436),(426,75263602088707107264299143),(427,123707272462390),(428,15033663613),(429,9002857885865545457716),(430,101715093651496),(431,2535489386989430311594503245701140),(432,136901614051380),(433,106115288473640),(434,16712015912),(435,136902620020800),(436,562985691509088288),(437,954863184950075446),(438,9150449853405433364521),(439,2576175535504770886225832471502873),(442,1098997070629675155),(445,9150598488138068787264),(446,16949137705776413194150362795380834329),(448,314474551603866947612854919188),(450,8560329705974398378119),(453,14228103265),(454,432397796801888332),(455,475414918952767379477702828056),(458,1819489987679600669),(464,292758717542432797),(467,18135842856279375626797062),(470,37479061866046405432672284),(471,76473560948477622452265028),(472,9076766458802043297844),(473,103916399468596),(474,139100906020916),(475,139100905914525),(476,905329640255578152),(477,106115556941876),(478,139101174472756),(480,609140250887782074881311670324),(481,139100905775156),(482,65288783485251954930679940),(483,122408425177403620101529670),(486,118761551200325),(495,2361467000100808409132),(496,69827377356839),(497,311992023466418580665611681865),(498,140203236565158),(499,4648863265240792809516),(500,106115691372716),(501,3800421132488487018521),(502,9187586560124268249128),(503,1135030265628328000),(506,5152252032179510928849073786224787),(508,123155503390753),(523,311992325771687482215172071449),(525,1135023664531251224),(527,468430992874053709),(528,123707272953910),(529,11953868503918762827785),(530,802215371738732613350342164484),(532,1144052858045317217),(533,5152301560964568652334852999651369),(534,127008962699471),(535,255042851727963566798520131605),(536,4361223205077002640322323838828691),(538,1031448024693006549),(539,38388006891177951707627582),(540,3837386682078570160135),(542,3837170492802037260324),(546,8523427190833897922695),(547,2109529072635923935813531676573704),(548,9076811512392449597590),(553,1121514518138265747),(554,30226466282644251840389124),(557,1148555359436914878),(558,1035945570361876582),(559,604170356326697856801511579709),(564,963856090553655382),(565,16913268892),(566,76775312950215533928046745),(568,123708480487488),(569,1013428127551135879),(570,14647174191926629941252),(572,1139537157682937943),(573,1008892088639037473),(576,2576175535806965510708231145955353),(580,8302007728900203085969),(581,77077544355571897531007016),(582,8449622213886928674969),(583,802216581217963559589350285382),(584,69827377619015),(585,4685941425715099918383),(586,3800452665382795665449),(590,1002762867692681949588609974276),(591,9408911456361258533036),(592,1567320846488993820),(594,224306412503116),(595,7896165816038547464220),(597,1144037464882528343),(599,4095645615356193062959),(601,563009331411722260),(602,980468157966578024442530897949),(604,32946549349750620708782124),(606,118211795820640),(607,8302007727799080788020),(608,1405098050160273728765800054509012618500579346),(609,125357748953229),(613,468430991934496847),(614,69827377635407),(615,604180029024743063667160039476),(616,5839142991),(617,314474552268048816757071593516),(618,572025879065714767),(620,106115287646248),(621,69825297129531),(622,314474552452529779289507725340),(625,122106193546839232147038225),(626,7637744768020833730696),(628,572024226576769071),(631,309516143240273867525666906116),(632,2109618216107587199033608430493766),(633,4685909879623766056985),(638,53327991808008),(640,468430990793498671),(641,64382716314346937696592008),(647,76773873559177350833766455),(648,69822218280196380820168744),(649,1040432129505411112),(650,334876401043609108209082869384417014513704),(651,8560329705424642711688),(652,9408911450314413629510),(654,572025876515356719),(655,2089080),(661,76472859792059384942198848),(663,17281992423875962987930555386316767248),(667,4686036000755103023157),(668,609136623815170812868958421032),(671,3837377657284981891077),(672,1144031411797000264),(673,67706597951743497194602537),(674,122106193817089299280568383),(676,118761551593620),(679,17531453764976302853758994),(680,4161200181),(683,802216581217963555740656402436),(684,14905261975772955222054),(685,631423173033967626705810300936),(687,4611978786491718869033),(688,314473344080171035315707240492),(689,4021858611570007154696),(690,2576175524320841905651567187623942),(691,999917878962077846),(692,311992023466450110261653766217),(695,959350290225102872),(701,136354542051413),(707,563017027187785773),(712,16617074100696583481937785751116873732),(713,8301940157310250983464),(714,4464575992126815543303),(715,534854476883351222128501760041),(716,123154966519841),(717,574473699359210129510244614277),(718,16979574880),(721,74355948497810652570968104),(722,563009331076177940),(723,1842001386330562566),(724,14757823148216879308818),(725,1112492474402766900),(727,628947897159993720095716720790),(728,136904835899432),(730,1031427681042202664),(731,1639378987799453737),(736,139098421985304),(745,9408839381174766108724),(748,9187586551327168593960),(749,3726571094802407170056),(751,1098998720098902164),(752,1139528367697559616),(762,8560329651539981901879),(763,122604070346814),(764,314474552673773600288448823340),(765,100064081485877),(766,569520125739493608946569486376),(767,67707668218673696745103400),(768,436889297707237393),(769,138552693456993),(771,14429438005),(774,8456421429),(777,8456708182),(782,819724409534857270),(786,628947897897719350260078379060),(787,4612176966317611827237),(788,1035897191648772182),(789,65289410570969868984828037),(792,4612154448320548741165),(794,1067410293070004260),(795,954863187030450230),(798,1144053407936053374),(801,490947338857463852),(804,74356870965628623182307368),(805,562985690569318417),(806,7896161326732369723446),(812,3837386676580475330592),(813,999917329071923353),(815,15638241320),(816,74357719601440902301278263),(818,8560118009300698333224),(820,118761551192116),(821,7859132714651801419830),(828,128108608659496),(831,128108474212392),(833,8523395679382079217814),(835,1148545463831027751),(836,1139537714687353033),(837,15638257704),(838,128108608430120),(840,2576140865928935305203199806636073),(841,9003024534996757225625),(842,7969952819276588228761),(843,38388006927186405009727496),(847,959382182505267252),(848,70125113957525222973448232),(849,8560329705973257527336),(851,65289927318514506325500039),(852,70125630542932577147363368),(853,4686022491058282971183),(862,343040519089412104530918533594488014602294),(865,64987621946012021313183894),(866,623993719446414914264226988207),(871,1015872),(878,7416460413525533196328),(879,7084238830028674629696),(881,16577388670),(882,14646899459704238579730),(884,1842040971433844782),(885,824250550828695592),(886,9408884439713913167927),(887,1071983719337238694),(888,2408773159505620448431105152438176864378347652),(889,8301994206005082398760),(890,8596975459853730431112),(891,37782916828106973918961705),(892,58034601211620937035071528),(895,8255103046),(901,1002842053219675251196144762956),(906,67294743462145358904603691075447914528),(909,1040449724912885926),(911,959370087005102132),(917,65289853040595266313822249),(918,1121513418693992488),(919,1031448572635545640),(922,16980549684),(924,16443547700),(925,16443416628),(926,9298276040562678857781),(928,4095636603756207259692),(939,4612154448317528702996),(946,562985691106353184),(947,77078282130749906077515828),(948,69826370871351),(949,1139544861982556347),(951,9076766462650870865972),(952,7121240405116168085512),(955,1843264),(957,2109620688964945342841769637093417),(961,2576175524018721153735848651767828),(962,2576168107864461350941290377101356),(964,2576175536109455283082613892792364),(968,138555311210687),(969,4686036000757518966839),(970,4686035997457977614398),(971,31131979925116371073122308),(973,968391031363395636),(974,8560329699926144655505),(978,3837314625581896466439),(987,213856219611140),(988,2039932),(989,1769943792292634630),(990,1787951593732325385),(991,37782510824074426047602713),(992,213858904293420),(993,222652312633348),(994,224851335888900),(995,4686036000755103023164),(998,3350793),(999,1819489987679658030),(1000,8523364153085175996551),(1001,11207630901),(1003,1013430326977044532),(1004,25389360799403214108672004),(1005,1906761929699564254969570930106372),(1006,1139533859148005463),(1007,3219739),(1012,38387896039554180803002384),(1014,950360687451996212),(1017,3252517),(1018,436896997912944672),(1019,16913170529),(1021,7564011833272793464977),(1022,222852783929048800919285923860),(1023,30829305680793252013326340),(1025,216057927548972),(1026,14646976032994075500562),(1027,217707194990636),(1028,7933005276386017091719),(1029,222105241501740),(1030,224854020571180),(1033,70125113953016125653721128),(1034,3350833),(1035,213861052039244),(1036,216060075294796),(1037,7932928714642998607924),(1039,69826370822199),(1040,1022374296796299300),(1041,563017029201076269),(1043,8412152194057900466201),(1044,14905261975772418277405),(1045,116556353568855),(1047,4686017986907825840183),(1049,1581182),(1050,3252549),(1051,88520954478620),(1052,3318085),(1055,3252551),(1056,3318087),(1058,222657145061452),(1060,217709342736460),(1061,6936754982421794029713),(1062,15052948535398095282194),(1064,7859159749997756579892),(1065,106113342095388),(1066,3318097),(1067,88520953921552),(1068,2089172),(1070,4686036001857030864941),(1071,572025878663061551),(1072,8486403099393105141824),(1073,1139528917520556180),(1074,4021840617514677665836),(1075,117112150016204),(1076,4685941425715100115014),(1079,571992890830880815),(1081,6383294111765480218676),(1082,35737684910105),(1083,20937592538597162213973322437239185426),(1084,3837377668281373466665),(1085,38387195238944507204976679),(1086,959377234770149510),(1087,3837359664329499680776),(1088,1824026575072084046),(1089,1134992872366907445),(1092,1026930674324283433),(1093,65289115531151080688779397),(1094,139103656788032),(1097,18135842856281024290144260),(1103,8560118007649551155240),(1104,12483698728),(1105,7933005275836059951144),(1107,7969930299079226761256),(1113,5608368711287790272536),(1119,69822255308792517060386856),(1133,9371981927318366920809),(1134,8486403077402872586264),(1138,2089320948200522316165638569402393),(1143,9002839860471583375411),(1146,9334953287748799856712),(1147,10773348923201055662101),(1159,4464472393944773500953),(1160,7674624745370176069774),(1161,972894631594500148),(1162,7969961819877565243545),(1163,4665489063923997853001620215226521),(1164,65289927318514504312086568),(1165,9002857885867558862900),(1166,103915527053364),(1167,1035875747950420009),(1169,569517405693293012563367501864),(1170,116551789518869),(1171,388759721625034857567444508725),(1173,689132662241525788),(1174,534854476883409767271974215721),(1175,4949383369999090259622760438464564),(1176,123314270987379752888311884),(1177,110510717607976),(1179,572018181410316326),(1222,75264081852691054882660404),(1233,463922444504809545),(1234,69827377741886),(1235,118211794599960),(1236,1121496923536261172),(1237,905307647540011142),(1238,110511187443849),(1239,5111655026530485128788836026023989),(1241,7859137218253643218984),(1243,56631157776457),(1245,65289853400911829846237224),(1246,1148544910854660136),(1247,609136020532996767301737037958),(1248,7969952822025031721012),(1249,6308945971),(1251,9002839868169843277876),(1252,84122639843380),(1253,7969952822025367101492),(1255,1067469668241670228),(1256,572013784035155975),(1257,5111771392894879038907413972549684),(1259,571993588077164205907767263272),(1260,139100905914420),(1262,106113677860960),(1263,534845713204365852970920181800),(1264,3837377677628094578708),(1266,8006751703236677795904),(1267,42207532678108844313668472212080984201),(1268,74054676404214763715985540),(1269,833201119059836952),(1270,8560158546095391178792),(1271,8523364146486898270248),(1272,968384434159108228),(1274,806180070984228884),(1275,74355948493304302285168775),(1276,8486511197329034125408),(1277,2875675),(1278,106113677860892),(1279,88521223381056),(1280,463918595274424375),(1281,1139529467276443796),(1282,86321931657268),(1283,106115557081140),(1285,30240126828564),(1286,33551454891329966674599942),(1287,3320765255823988736044),(1288,562985691710447648),(1289,65289853400928323191906440),(1290,9002857885865813893172),(1291,117107988676660),(1292,69521204589664903401627795),(1293,118211795427380),(1294,9408668240540568223894),(1295,1108012517094187048),(1296,117106310848599),(1297,833250047327371304),(1298,9076626847213594787892),(1299,1139536614974365860),(1301,6936804518167793008680),(1302,617050328453922884),(1303,574460400068223070638363279400),(1304,140200551833772),(1305,1022420481855488052),(1307,9076770979996406718599),(1308,70125556787483129102409863),(1309,127008962355252),(1310,8301994186211859808392),(1311,69825498669118),(1312,69823399006939383589814312),(1313,628947896754016697597784391732),(1315,382843355748802580),(1316,4612140912229879193625),(1317,572010484829003831),(1318,118207768879236),(1319,84122774044758),(1320,436889298781052953),(1321,9334881253798960111668),(1322,100615582834820),(1324,32989040254996),(1325,9187586561773334364313),(1327,1022418281489924148),(1328,65289853400915678338400296),(1329,53330676228116),(1330,65288783381671362860073000),(1331,117108257235078),(1333,9002984002601855688838),(1334,574473698252265853157117050920),(1335,1121498015665127448),(1336,571992890495336480),(1337,571992890495352870),(1338,9408668240540165390376),(1340,86321931657350),(1341,8265042131474853978208),(1342,3542180230654153236496),(1343,8449437548705657290792),(1344,4686036000755103006775),(1346,309515234996215998633901981700),(1347,1013428127953821748),(1348,4095636601008770613294),(1350,38387195238940657437827113),(1351,8523224525002375233576),(1352,7859141735599918260276),(1353,4464566958540355608614),(1355,37780961243521341529948178),(1356,807160482324201356930176049158),(1357,68723436593172),(1358,32989040255012),(1360,4990047223805073543605530114949160),(1362,572010484829143110),(1363,4989928379746658507590548987314196),(1365,34088551882790),(1366,463926291520200745),(1367,819740902477799478),(1368,5608481308422950846488),(1372,51682885673030),(1373,1062975419294580776),(1374,309514329740787404001386004512),(1375,16712114228),(1376,1040457422299570216),(1377,689131016531525672),(1378,140204578291884),(1379,562985691106377760),(1381,3726571094801937383432),(1383,218254266122244),(1384,84122438541352),(1385,8523368657784918974599),(1386,136901614297140),(1387,968358592548855860),(1389,309521885748574968614087933996),(1390,959382182505422900),(1391,4095636594410358423596),(1392,8412616117598292582454),(1393,3726571094801937383449),(1394,7859141735599247138868),(1395,3837251556495415623705),(1396,4648867770489754763308),(1397,959351393092788276),(1398,609140250887782074881512988724),(1399,125352446599209),(1400,382836208453320729),(1401,55617340003327623834951720),(1402,2039872),(1404,75566940623001156505264275),(1405,572025878663061559),(1406,1000286987614219289175777484829),(1407,56631157776391),(1408,968374534258720808),(1410,7896161332229927927872),(1411,328785314934104084),(1413,1139538264443338916),(1414,9187437916044307701812),(1415,6577414194),(1417,9187523500929902125108),(1418,168796837484116401102050541631995415740422),(1419,65289927187891973176582196),(1420,65288783381669163299807284),(1421,16912228437),(1422,9999482905),(1426,3691421734),(1427,65289927183388373549121576),(1429,40134926139417),(1430,117112149426308),(1431,8560320698775009263749),(1432,139104865656919),(1433,309515235771033296773925142548),(1434,75566940623001156706558099),(1436,1008892086827352149),(1437,436884902009708561),(1439,1121523864993734708),(1440,2555893125296656269965773613891609),(1441,1031424930250530868),(1442,563017030878896181),(1444,562985690770677785),(1445,103908211408928),(1446,563017027993190445),(1447,1121523864994226360),(1448,9187586568370605596856),(1449,495453140528324678),(1450,139650863194285),(1451,29781374234875278603019583498642243884375584538649),(1452,117657945956485),(1453,77077544414117043620905126),(1454,972895730301067411),(1455,968374535333134468),(1456,9076694401758298259591),(1458,10469777493),(1459,8560302678878136598664),(1460,172883715191810998003252928883207413547052),(1461,68010047175511386971242548),(1462,2535571094356827459098052686889001),(1463,8560118008750942519336),(1464,65289410679057909577621637),(1465,105011884302430),(1467,1040432680737505320),(1468,1139511321576022068),(1471,14363033724),(1472,9076811516241478590614),(1473,4990062092083231730159888158613556),(1474,1139528367697264668),(1475,1035937873579024425),(1476,562980193548214313),(1477,56630687973449),(1478,140201154904128),(1479,37782769240634789267415081),(1480,8523220017003157962804),(1481,14942299595602198208518),(1482,37782510923156366763040785),(1483,1040455773166575782),(1485,3837359656632179826705),(1487,4058752127208035786790),(1488,1144019871287713966),(1489,8449568153646620778548),(1490,1139511871331786804),(1491,180754056774254434499455762441),(1492,314474552489441285133971152949),(1493,8560320698774203703348),(1494,117659959222405),(1495,1002762867582195164123008409670),(1498,544992186539229222),(1499,463926292795432998),(1500,1139544861982556283),(1501,8560320691626237272116),(1502,8523409190730717003911),(1504,1108012517295775942),(1505,4685941425712012869679),(1506,69827377872958),(1507,9297978754048064987190),(1508,9298059818841827450941),(1510,12953026656),(1511,16980287575),(1512,436889300391763993),(1514,2109620692289712716710386317246500),(1515,69825297080375),(1516,824242854582960260),(1518,1139537709519003701),(1520,125357748330601),(1522,37479061866044756433608732),(1524,7047444454062500708488),(1529,31131979875570177766735876),(1530,7121271971551084273725),(1531,572025876515348512),(1533,574473094970082794893888102536),(1535,4685972947612547407904),(1536,1819489987478298665),(1537,4161200147),(1542,37478951172067865758367772),(1555,30239925542919),(1558,106113677893648),(1559,7969961829224622252167),(1560,968374535333232772),(1562,4648867771589467684908),(1563,106115288719412),(1564,4575197900431155626012),(1565,8456732736),(1566,572025879400980509),(1567,1013398437112578076),(1569,247606143699950350403966746630),(1570,118209782145156),(1571,69827176046639),(1572,69825296998447),(1573,2072640),(1574,4990042282926429514364092131991689),(1576,4686036001855554265096),(1577,3542180230654153293840),(1578,15944596496392),(1579,22542136057863),(1583,68726725025851),(1584,53332153065545),(1585,572024229395554336),(1590,9002853371271070253108),(1591,314456114820962973672685223952),(1592,1040453574143418569),(1593,12819341489),(1596,123709286195287),(1598,314465183056012789434441646124),(1599,722988418703555085364703068164),(1601,454899300049502253),(1602,3837386676580274069545),(1604,468430992873914404),(1605,35737819275296),(1607,123709421158521),(1609,20106662774517447867734071207283277828),(1610,382828510462550021),(1611,486445391383175204),(1612,9371959417022582866041),(1613,3837386691975785865248),(1615,17531453764975203342032917),(1616,572024230267854903),(1618,1581180),(1619,1071983720276877513),(1620,486445941273698372),(1621,108312969494662),(1622,855785096552194183),(1623,12953509940),(1625,57181383270436),(1628,787368252881775604444546121774),(1631,131407143452876),(1633,2576106207235092483328596299292701),(1634,212949263467218826628199448582),(1636,1035953266741813289),(1637,572025878461554743),(1640,1824027674583752780),(1641,14942434723934132338750),(1643,436900846203641888),(1645,2039934),(1648,631424986976031819071848169606),(1650,574473094970082794893887996036),(1651,8560262138234951311495),(1652,70126220946839223790018693),(1654,3837386668332997222436),(1656,8191327264457543311495),(1657,8523395679932774531204),(1658,69827377872990),(1661,3837359659931050475552),(1662,3837386693622905561120),(1664,4612154448320548937801),(1666,463906499438460975),(1667,56628540227591),(1668,9335016377178527531072),(1669,2089231806845364757556692634509333),(1670,3837386691974577856580),(1672,139096341798996),(1675,292766964148076561),(1678,4021840609816753848364),(1680,4685909879624235933721),(1682,3800358072196287201305),(1683,314474553005986137548154847276),(1688,8191327264458147291289),(1691,69521167687169556727668870),(1695,56628540252201),(1697,7969822190145161560199),(1698,35738288889877),(1700,959372835784204340),(1703,29139474259987),(1705,1099008066954502308),(1707,9076770979996407218326),(1711,28413077566733106960474116),(1712,1121522215726686392),(1713,1103486374659940518),(1715,8523368657785120546951),(1721,53329870954521),(1722,702645111263600673),(1724,972894630990553221),(1725,1108012517094449353),(1729,968375087236694163),(1732,16979533911),(1733,1139548160517644476),(1735,8707908163812835532964),(1736,9076770979996205965462),(1737,436884902143926289),(1738,490925348289355796),(1743,4686035998007800373303),(1744,7969952814319322701874),(1749,562980193548083220),(1751,70125667499474967975755911),(1753,292768064666312729),(1754,572025875709927444),(1755,1031448024021803156),(1762,69823350890546),(1765,1040449724912705683),(1768,7563957791726800871560),(1770,70126220906302428560302216),(1771,436884902144081949),(1775,116558702551137),(1776,65289410679070554162667655),(1777,8486403093895547002934),(1782,65289927187904617560219783),(1783,139653010940109),(1787,572025878663061566),(1788,30829748465705265861550086),(1790,16980295892),(1793,562985691710398496),(1794,51682885427238),(1795,1121522215726538905),(1796,4649079455616703496238),(1798,8523251547150365376678),(1799,140203236565190),(1801,563003834994483255),(1805,727940178971584252433408524294),(1806,38388006958739093681815596),(1810,9335151509360161947805),(1817,8302034750497363517593),(1824,1040457422434017446),(1829,1031442526463664276),(1832,572025879535558743),(1833,69825498636373),(1839,572013784035156041),(1843,2147688453),(1845,1103499020117516429),(1846,1031443076219551892),(1849,454893802491289620),(1851,6510272597),(1853,454892702778163205),(1854,3837386660635610390535),(1855,15100510272),(1856,40134926082068),(1857,5839044627),(1858,56630687899667),(1859,4058752127208505663561),(1860,702645111263764504),(1863,31133160660864922755940356),(1864,562985690569449504),(1866,55617340012335922936791142),(1867,3691298835),(1868,1581152),(1873,4612122903328390979609),(1875,10470006881),(1876,900805695770468424),(1881,69826370846775),(1883,38386900045993434027507756),(1884,4464566973385440542788),(1886,53332622811168),(1888,8486529194685113376822),(1889,110511187370000),(1890,65288783381669163500634128),(1892,4685909879624235933725),(1895,140203236565127),(1903,31435797993673398306627605),(1906,67103352950413652806238343),(1908,3542180232303420735516),(1909,572004986935435337),(1910,1837537373954097228),(1913,1783478785128718412),(1914,1648378493358686257),(1917,69823350890549),(1919,117111478493317),(1924,30830929165428868883472390),(1926,968374535534575763),(1928,4464575966839121977352),(1931,8560329651539981877303),(1936,572008833883758630),(1937,47833453936695),(1940,1842007985816510510),(1943,31131795439656287464644612),(1944,436884902143983641),(1945,38387232159441056772317225),(1950,3837251556495415607321),(1951,572013781887410217),(1953,69827377856572),(1957,454896551270432809),(1959,139103724937380),(1961,105011884073051),(1963,68723436593188),(1964,572024229798355023),(1966,572013783632502857),(1968,74356280539203979342659716),(1970,4464575992130506661895),(1971,69826370871355),(1972,3837283095438514528281),(1974,6107619398),(1975,68726724976693),(1979,4612122903329531928601),(1980,47832446869511),(1981,30829748429675369062522886),(1982,1819524072808636460),(1983,972894627433619589),(1984,2072672),(1986,3837386691973973352455),(1989,468430991934283783),(1994,1787975784867209222),(1995,22541666254855),(1996,16979329088),(2000,15089900570890291265540),(2004,1843324),(2007,1015904),(2010,572025877991931983),(2018,2039904),(2021,436871705521192977),(2022,869283249036984348),(2026,127007486189734),(2029,74356059178275094828253334),(2033,292763115857453076),(2036,69825297096763),(2037,65289115526649130328965268),(2039,1139536613296603300),(2043,77078319064778147395240038),(2046,8322211925),(2049,2072696),(2053,1139544861982810300),(2055,314473646016437503046470606892),(2057,436900846203306001),(2058,19647295310230786880356356),(2059,38386715538020300755558444),(2064,55616380669045303128760456),(2065,105181232211860859046690844),(2069,8228234233164321685644),(2074,1002769818758097504249401516053),(2075,70126220505421030774784055),(2077,1139548160517775548),(2080,9371981942711529709673),(2081,16979255381),(2082,123153825849426),(2083,436895897461628953),(2090,118761551339653),(2100,1026935627428962436),(2105,30830818381368988665061396),(2109,423386197420032007),(2110,1013427027301343385),(2111,3837251565841264443409),(2112,1031444175731146949),(2113,436884902144081945),(2114,40134322102279),(2119,105561639542837),(2123,8523571287),(2124,25388475337673277540712452),(2126,6308945939),(2128,571987392802971689),(2131,454896551404675113),(2132,1143983581094928469),(2133,950363987329343654),(2134,4612037331087247376413),(2140,4989943235330579381096770515427401),(2142,3800484190580187258921),(2143,463922444773285961),(2145,463918595274367017),(2148,950316152532951113),(2150,8486204919017993150497),(2152,571992889958408224),(2153,85768417058849),(2160,160948829349896282064893943814),(2162,562985691240636452),(2165,9076811514592278274198),(2168,1031443076219510932),(2173,1787969185918369801),(2176,9408879935014238273736),(2178,65289853518033461059944580),(2179,1139548161054728380),(2180,574474001627504458328219648134),(2181,436884902009765913),(2183,972894627769163909),(2185,8523395679932775022742),(2188,572010483352526873),(2190,8523364153085176357047),(2191,247727118711201797)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2749861 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x240a0faca9b0701 0x3bac26e41f9821e 0x3df42c38707212e 0x21d41e98381206a) (w 0x2d141cf84bb0a6e 0x7e430582d78eba 0x1d416b42e984d6 0x3bec174868106de)) (q (w 0x4c12c803d02da 0x25740028950807b 0xb5e03684fc82db 0xdf2174c03d0c19) (w 0x98c7bb83d107aa 0x66c1cf90e52216 0x25f400289908617 0xdbe01e80fa861f))) (q (q (w 0x357c5d385550905 0x38407283cd0c4e 0x2a6c7ab8f6f01be 0xa1433d83e705c2) (w 0x1fd43b285cb1682 0xc2c7bb910b0b76 0x240c12c839f0336 0x1d4c2cf890d10b2)) (q (w 0xf4009825908ee 0x4e1b782e90aa6 0x4c3d0803d1219 0x37e11389028027) (w 0xf4009836f17a2 0xf616f8d0a8027 0x340438485290f11 0x19c3cb8a850c36)))) (q (q (q (w 0x2f0c115875d007a 0x2dc12c82df0cea 0xba6616817e80cf 0x2a6c1ef8e1d1789) (w 0xd3447c430b9b6a 0xf3c1828391081e 0x1b2c3558bc50e0a 0x1dd433a82e90616)) (q (w 0x180403382d50eba 0xba612c86cf0026 0x1f0c4d2844f078d 0xc2e33a880b07be) (w 0x33d428085e7085d 0x19d42e586cb178a 0x3cc0be434d84b2 0xb847ab8f6f0b76))) (q (q (w 0x212422a82e681e7 0x3d640e985bb085e 0x172c07280f501f2 0xc2c12c86750eba) (w 0x3e47ac834d01e6 0x1d742e580e501ea 0x1b3c03382e904b2 0x23ec3d989030026)) (q (w 0xf6479840678c1a 0x298c7d742e784ce 0x421480a42e980ce 0x66c07280f51a42) (w 0xc2e12c867505ce 0x3948858ba70291 0x96433a82e70336 0x113c2ca8556869b))))) (q (q (q (q (w 0x201c41c87c321f6 0xd341c987cf06df 0x66c07280f501f2 0xd3612c867505ce) (w 0x386c32a847d17fd 0x1843dd87f90406 0x1c140a482590cea 0x90c88582630606)) (q (w 0x66c185834d0736 0x80e12c867505ce 0x1f0c185c44f0aad 0x2e9c649834d9072) (w 0x102c14d83d31efa 0x5921b8c675080e 0x136c3b1837f0b5a 0x20443ef880305c2))) (q (q (w 0x141215bc405056e 0x120c2ab841510d2 0x21543e1844f0872 0xdbc40543739072) (w 0xa6c204436f8cea 0x96433a836f04ce 0x21ac25042678726 0x421407880f90b4e)) (q (w 0x242c3d483f88537 0x19c17482030536 0x2fdc1b742038026 0xdcc7be429b8506) (w 0xa6c0cb8143056e 0xe7c13582830cea 0x7d407280f101ea 0x152a14dc259021e)))) (q (q (q (w 0x14b42b885491cd6 0x23640c088ff056f 0x3841fd847707f2 0x9843b289010312) (w 0x3c413587750536 0x4c033820303ea 0x1f744c740678c1a 0x6c3d9895a8303)) (q (w 0x120412c81810652 0x96433a80751cbe 0x80e06e894883eb 0x1d41808d111215) (w 0xdc2135c2590cea 0x2e2a133c25904ce 0x98c181829b8e0e 0x3a14133839b0816))) (q (q (w 0x1d472f848101ea 0x29f2133c2590cea 0x26dc24184850be2 0x397c13381970286) (w 0x19d47ae81f504d6 0x16920a1c2590896 0x21da0fac3a91b2a 0x1c0c29284d7095e)) (q (w 0x19d44db8b8b16a6 0x99e12c8e850896 0x19e00980670286 0x2fcc22341439d02) (w 0x1e1c2d4870884d7 0xae411986510c9e 0x113c3dd80071022 0x9ac3b182e101f2)))))) (q (q (q (q (q (w 0x1c407a80e503ee 0x7f2003c2590cea 0x20ec3db88150572 0x3fa47a585571062) (w 0xb84003890f0c22 0x3e4595819904d6 0x1c40fb80e501ea 0xd32003c2590cea)) (q (w 0x19d45f9880b15c6 0x3d407c807104b2 0x14ac48141fd81ca 0x1c07c80e11216) (w 0x1edc41c830a800f 0x3d2c2db8887111e 0x7f417080070732 0x7dc07280f501f2))) (q (q (w 0x1e12c867500e2 0x1c042ab86511971 0x1eec181883b104a 0x8c464b82650b4e) (w 0x7042b18f3d1cfa 0x3d407c800704a6 0x19d403881f71a7e 0x27ec0b2400784b2)) (q (w 0xdfc36485ad0be6 0xf4c3b18f672106 0x5961c982e109b6 0x7f40e082b11e79) (w 0x19d40fb800702ca 0x394078807104b2 0x4c0a182590c26 0x65c73f400780ce)))) (q (q (q (w 0x1204629804d0302 0x1d47ae85eb094a 0x132c1f584b111ca 0x9642258675121e) (w 0x4c033800704ce 0x334466b8844800f 0x22f2009c5cd0b7a 0x10543854007800e)) (q (w 0x1d7414884870922 0x9a4505404d89fe 0x654009406794b2 0x50e1c2800e8027) (w 0x5963ae8eb716d1 0x31f4507860f17ed 0x6063ae8f590b76 0x1d4409b82f51fb5))) (q (q (w 0x70630d8630832f 0x3ac26a85610371 0x96433a8f5d0896 0x1a456784b48373) (w 0xc946018e03080a 0xd4c87280190656 0x1d416f8f8b1a0a 0x1a61cf82590cea)) (q (w 0x6047be8d4509b9 0x3d741418301108a 0x1d422584d501d6 0x6061cf82590cea) (w 0x112c4db80eb09e1 0x7f612c867500ea 0x94e3ae88231549 0x3d74180817309b9))))) (q (q (q (q (w 0x96433a807509aa 0x1bfc2c34267873e 0x132134c44b05be 0x22540de819f00de) (w 0x4284401880b0fce 0x1a040e38f570b9e 0xf84549404d84b2 0x6f63ae8259188e)) (q (w 0x3b612c868101d9 0x21fc3f3806f033d 0x3b455e8adf1006 0x217c2e785eb1ca2) (w 0x9ae12c868100ea 0x14741e984bb02c9 0x202a0b2c7c71e86 0x1a0403a885f01da))) (q (q (w 0x7dc50742b184b2 0x3ac297817d00de 0x1e2215cc2590d02 0xac415c81c71eae) (w 0x3d7426a80eb108a 0x112c12c868100ea 0x123c7b689308563 0x20ec225825900ea)) (q (w 0x132c5d742b9901a 0x3db42db8865111e 0x1a0403a8f6f01d6 0x14ba170c44b04b2) (w 0x70434b825300de 0x3d7426a80eb0562 0x112c12c868100ea 0xb8407582b88383)))) (q (q (q (w 0x3ae22582590d02 0x2edc7a5841d1e5d 0x2962075c0eb155a 0x3b7a158ca9d11ee) (w 0xca44b842b98e0a 0x5141ff855085c3 0x144bf42e994b2 0x1eb44c443019332)) (q (w 0x3344809430b92aa 0x218a192c7cf141e 0x264194c14501c2 0x66c48088fd1216) (w 0x145c5ae89328133 0x1a2c47c89030af2 0x3bec48088fd08ca 0x1b3c0038099120e))) (q (q (w 0x25ec07c82e88133 0x144b6819b0652 0xedc88342e984b2 0x1bbc38e870f11e6) (w 0x84435188750e36 0x25b423282e90c3a 0x964314868b000a 0x264069859d0276)) (q (w 0x26600382590d9e 0x2c940f88e411209 0xba682388fe81a7 0x26612c80db0131) (w 0x23fa06dc00711f9 0x275c47c434d90c6 0xdbe2b9814700ae 0xdc622e8bdd1201))))))) (q (q (q (q (q (q (w 0x154c3148efb1119 0x6fc7a7437384b2 0x2f5c1d68f4a86fb 0x12f42f18d7301a6) (w 0x34e85082df18e2 0x282c1828d7317c9 0xdfe069892505be 0x2bc4739837d0615)) (q (w 0x34c1bf82e101f2 0x3bec06d809906e6 0xd3447e40998c0e 0x1c03380e101f2) (w 0x66c19440998132 0x250488e854681a7 0xa42b9873301a6 0x36c62582e90a5a))) (q (q (w 0x242c7c08099120e 0x266485825906e2 0x34e5928225028d 0x2d5a06dc02f12fd) (w 0x23f2112c61b1936 0x1c53180e110c6 0x1f3c27142e19896 0x312c17082e88617)) (q (w 0x524185807685c3 0x16543dd87c30f96 0x3d4072802f12fe 0x25840cd82e714c6) (w 0x36a173c2590036 0x6c4b082e70cde 0x312c0038dfd04b2 0xf204cc2e10132)))) (q (q (q (w 0xb7c682839b0726 0x98c1e8803c81b7 0x36c2058407153a 0xb7c682819b14c6) (w 0x96400d813a81b7 0x4ec42c863c8277 0x26617080990277 0x26604c84f31895)) (q (w 0x26604c86070275 0x49c70d86c908ad 0x200c3fc880b1082 0x51c01b8bb48277) (w 0x3e0201cc13b0072 0x23d44b040998132 0x26604c890a8277 0xccc0a380371649))) (q (q (w 0x1d742748db51536 0xdbc48040378132 0x1c47e8037120e 0x240201bc0990716) (w 0x1c2430c8907172e 0x225459281f103da 0x3944018257100e 0x13a405b822b05be)) (q (w 0xdc07c88fd0eba 0x23e201bc0070132 0x241c48088fb004a 0x2a6c3c14025806e) (w 0x17ac248855c806f 0x7b42dd8a8883db 0x217c72881ed8b96 0x2640878099004a))))) (q (q (q (q (w 0x2584002896c804b 0x23cc00288e684af 0x964012861285c3 0x76601781d885cf) (w 0x3de483d860f0291 0x39459282890ffe 0xb7c839855101ea 0x23ec0ec88f88513)) (q (w 0x241c14488fd121a 0x766003802505ce 0x764144c85912f5 0x76601282e71cee) (w 0x447c1e880e500b1 0x1d947bb839f20e6 0x122c47c40598336 0x38447e8907121a))) (q (q (w 0xa1402c83e71536 0x66c7bb910b0eca 0x39dc14481d9073e 0x264003802505ce) (w 0x341c03b8146804b 0x23fa02cc2df1cf6 0x171c02c8905005e 0x1f043e481450332)) (q (w 0x8ac16f828b007a 0x2ba202cc8fd016e 0x16416f8a5900ce 0x76633f8d8e80cf) (w 0x169c70985bb1099 0x18c40ff8d07007a 0x392c2a090410c36 0x3840728901000a)))) (q (q (q (w 0x95c16f864700ce 0xf629d825900b2 0x16401e88590851 0x1aac01c403d8eea) (w 0x191c48280e30c36 0x9646da8a9b005e 0x9447e875d007a 0x49a01cc0070132)) (q (w 0x250c30d86ab1c3a 0x1d7412c86471d82 0x2d7409b843080b3 0x15cc6bc828f001e) (w 0x19e47d83b91202 0x74c02c85cb01e5 0xbc46c80671286 0x173c01c80e101ca))) (q (q (w 0x23f43ae8f59007a 0x14ec0038099004a 0xe41c580988073 0x3ca01cc2590c26) (w 0xc04337861b1936 0x172c0df86ad03b2 0x2a6c7ab8f6f01ca 0x89201ec2590512)) (q (w 0x21043fc8b410cde 0x95c01e880b1006 0x1d9406d8285021e 0x66c2e38f772216) (w 0x2640038039073e 0x3bb201cc259004a 0x172c00a80370b4e 0x217c2f5810f134a)))))) (q (q (q (q (q (w 0x563ae89d11eb2 0x157201bc5cb1dd9 0xf6198860f09de 0x1662f484cb0c29) (w 0x23f4033c02f1209 0x1d5a079c66f01b7 0xdc3e280db039e 0x43c228855c821f)) (q (w 0xa243078aff213a 0x3cc0a28e77002a 0x96473b80150512 0x1c0c7c2814881e7) (w 0xdc74785a71f42 0x39407a85cb0b76 0xa22087c0f300b2 0x19bc73b801501b6))) (q (q (w 0x3d401e8259021e 0xe4003809901e6 0x1ddc4814025804a 0x151201ec0250073) (w 0x1d744828537206a 0x36dc1cf8f430976 0x447f80db81c2 0x408a079c8fd04b2)) (q (w 0x4f40fa880d10d6 0x12ec28e800101e6 0x21d412c839f1e86 0x9401e80df03f2) (w 0x2c3a079c0070132 0x38c26e861b0572 0x191c12c839f120a 0x16146db85490822)))) (q (q (q (w 0x425c26e410f81c2 0x41cf84d501e2 0x2bfc449412784b2 0x34740e78a0f0bde) (w 0xa0c09e81f50612 0xe7c7a184bb09aa 0x4f40938902827b 0xf401280f301be)) (q (w 0x14c48040f38132 0x3cc003812791fa 0xa4480413d81f2 0x9409e8902839f) (w 0x18b428e8590827b 0x7d42598a470612 0x3cc093839f01fe 0x26401e813d000e))) (q (q (w 0x3cc30680251206 0xf642c890c804b 0x3ce00381cf11f9 0x7d4184851d06bd) (w 0x23fc1cf80f90ba2 0x26401280f30eee 0x8d43de827081e7 0x19f40de872b1a9e)) (q (w 0x240c7e58905038e 0x7e401789010ae6 0x17e207fc2591536 0x74c7ab880b093a) (w 0x25fc0e3867d037a 0x1abc669412784b2 0x165c7ab83df1016 0x1d7448281c7037a))))) (q (q (q (q (w 0x4f612c8aef0ae6 0x240c09e81d31209 0x3d40fc802f024e 0x241207fc0ff01ca) (w 0x3fc093c02f1492 0x325c51f84b881ff 0x17e41ef8f59155a 0x71c0de81d31eae)) (q (w 0xe2c481413d8eba 0x3cc04c802501fe 0x2dc64f80d281e7 0x3cc47e40b78456) (w 0x1abc3c440f3800e 0x165c7ab85f909a6 0x19f449681bd03a6 0x159207fc259038e))) (q (q (w 0x1ecc4aa41cf873e 0x7d459941d9805e 0x36c26a810e83f3 0x147443a84bb03f2) (w 0x3fc0ec839f168a 0x964000860b0eba 0x73a05bc0b70b0a 0x137206dcf9703ea)) (q (w 0x2db438390971f6a 0x43e63c825881ff 0x12ec07f40b7816e 0xe7c5a2851d05fe) (w 0x23f2078c0f10eba 0x26401280f3016e 0x540d240b7800e 0x34c06d890310be)))) (q (q (q (w 0x201c7b28ace81a7 0x6f40e98f570bf2 0x25c40178989038e 0x3d407c825901e2) (w 0x540f640db81ca 0x36a00ac85f1ca2 0x3e400a8971024e 0x544b140d381a6)) (q (w 0x1c07980b701a6 0x184c00ac0250132 0x24b43bb40b784b2 0x96400082890b0a) (w 0x964000828900ce 0x1bdc25d877a80cf 0x2dc03388fc81a7 0x1c04c8025002a))) (q (q (w 0x96433e80d280cf 0x1efc4c440d3873e 0x1c069802f073e 0x19c05b80250132) (w 0x32cc3bd40258a76 0x26612c867d038e 0x24343d1802511f5 0x21642554025802a)) (q (w 0x1c01288fc81b7 0x5405b806701b6 0x2ef443e4007917a 0x16140bb893316ce) (w 0x967fe88b2802b 0x19e12c867d171d 0x4cc568888b001d 0x23e205bca65025e)))))))) (q (q (q (q (q (q (q (w 0x36e00380f701a2 0x3bec00380f70841 0x24043bb860701b6 0x133475c40db920e) (w 0x36c48140e58922 0x1c1b180b681b7 0x1c52a8512816f 0x5400588f901e3)) (q (w 0x358c0988a6a8017 0xd4410885132156 0x74c0b24015800e 0x544a1893b01e7) (w 0xe7c0058537079e 0x36c00389030b12 0x96406d801b1216 0x36c481800111fe))) (q (q (w 0x4154125400b84b2 0x8442898a55010e 0x240c2c4814113d6 0x240c1ab868b000e) (w 0x144c0968306802b 0x19341bd868b0422 0x154c3a9800b002a 0x96406d80071206)) (q (w 0x56068890a8017 0x1ddc06d82590036 0x447f800b1206 0x2e12c80db1206) (w 0x34600386f311f5 0x26f448640f591f2 0x2c11340f7800e 0x220c52c400b9206)))) (q (q (q (w 0x3e600380e1022e 0x3c207fc4c3030d 0x5447c40f183c2 0x2c06d801b01e2) (w 0x2e06f803904b2 0x43a00aca61000d 0x241c06d89030016 0x4d4520815e8017)) (q (w 0x299c47c80db86a2 0x15dc2968ad301e3 0x36a087c0071202 0x36e2bb8d6714ce) (w 0x97c562853115f1 0x3b3c50f8ac1001e 0x1cdc07b894b0e8e 0x23e2093c61f03c2))) (q (q (w 0x2c33c8127019a 0x23e2066c10f0c8e 0xe7c07940f781ee 0x14444a1893b0406) (w 0x1c06680f70bd6 0x43c323800b0aa6 0x3bfc52a40cd84b2 0xd44108874f0a72)) (q (w 0x1a34003809311f2 0x5040e540cd819a 0x242c079c00b000e 0x96429d86470036) (w 0x3de12c8613019a 0x43e2bb852d2225 0x33607b8efb0199 0x1f6a07bc68b206d))))) (q (q (q (q (w 0xc0c00c80070282 0x23ea00cc2df060a 0x27f40034127819a 0x4c64198126825f) (w 0x38120b2c1a90a05 0x256c42f822b1ef6 0x2f5c16f907b0036 0x69612c800b0bd6)) (q (w 0x27f41e7839101f9 0x17ac2e789a50032 0x242c07ec00706c6 0x4c4066853b034a) (w 0x96400d86470016 0x17ac45f8938834b 0x27ac323800b0262 0x1c0a080cd034a))) (q (q (w 0x6f60d288f88263 0x6f4289812d151d 0x3340d289eb05aa 0x4c609880070282) (w 0x21c52786c31201 0x69600383630262 0xd8c0d287d30499 0x49c16a868b000e)) (q (w 0x1c09389fd11b2 0x6f60d480b6834b 0x191c00585cf0349 0x242c3d58126834b) (w 0x36c49c4127834a 0x4c448040db92a2 0x15dc48c80f0834b 0x4c409380db034a)))) (q (q (q (w 0x253a066c007019a 0x21642148d9f1cee 0x191c00589010eea 0x3bec31e40db819a) (w 0x216406d890b0bc2 0x423c12c8103019a 0x3c6066803c81b7 0x3f45eb8d271571)) (q (w 0x8ac00585eb1ca2 0x36c480875d09d2 0x3345bf80f10c8e 0x339401989ec824f) (w 0x24c34684650d52 0x49c02585810426 0x2c00380db06c6 0xce12c80cd0c8e))) (q (q (w 0xcc003851106d5 0x191c00585eb019a 0x37f448080f11216 0x39dc49e40db819a) (w 0x12c4f788f881e3 0x2c066803301b6 0xce00382590c8e 0xcc066c0f312ad)) (q (w 0x3ce406803681b7 0x49e00c83d10bd2 0x414641839f0aa2 0xb7c00381411a0a) (w 0x14ec06d88fb0b9e 0x102c13182b081b7 0x12943f98f29153a 0x184427d85691de6)))))) (q (q (q (q (q (w 0x17942f482df1a0a 0x13c430d8b14820b 0x17a4082847f096e 0x112c16f8d051f16) (w 0x132c27d8e08820b 0x3a1c077852500e6 0x25ac68281051346 0x36c14c845d12b6)) (q (w 0x14ec01980070282 0x41612c801b05be 0x1c0a0826900d1 0x242c00588fb11fa) (w 0x20cc08282590036 0x3344cd40699202 0x36c06f40cd8066 0x36e12c801b1216))) (q (q (w 0xd8c0b2817f1d32 0x24c12c801b01b6 0x1a6480800700d2 0x1c509812d0029) (w 0xf34516824481b7 0xc1418180e1037e 0x310c02e8482820b 0xc146d080e90822)) (q (w 0x4b6019890680bb 0x186c6808569136d 0x7f447e413191fa 0x4b412c82fb0262) (w 0xaa414d81048263 0xd4406d8189158e 0xe7c5db81f111f2 0x41622580070b12)))) (q (q (q (w 0x22a41f3837900b9 0x1d94203865911b2 0x6d406d81890356 0x112c08288f906a2) (w 0x23f40038589073e 0x1743d088da80bb 0x23ec09681311206 0x242c03482590066)) (q (w 0x23e202ec2590036 0x3841e2410580d2 0x16342e58eff0ffa 0x215a098c39f000e) (w 0x4c42f4861509f2 0x62404985cf0b76 0x1c1a8858d01b6 0x17447d80df0263))) (q (q (w 0x295428a4105820a 0xd44049858d0b36 0x80c4d0874b02ee 0xcc003805d020a) (w 0x20cc12c801b00d2 0x8ac2b0405d9202 0x39444ab8939129a 0x3d74507406984b2)) (q (w 0x24ec0fe84d50d62 0x367c0968b4509b6 0x17ac42f85cb00d2 0x1a602e875d0066) (w 0x2534082c2690371 0x7c77441659272 0x101c25d85f10bde 0xf5c1cf8f43134a))))) (q (q (q (q (w 0x2c0b2853b003f 0x604133826e834b 0xe7c0d2893b1e86 0x174034800b02ca) (w 0x1a612c801b1216 0x5964a289b71275 0x69601985eb01fa 0x240c07a810511f9)) (q (w 0x17429d81a50016 0x6c485806907f6 0x2f5c70e406984b2 0x17ac72880cd0456) (w 0x136c0e98e1c819b 0x3344a289390cd6 0xcc00385eb1ca2 0x33612c801b0a76))) (q (q (w 0x33429d801f11f5 0x23e402e806908ee 0x3a6407e88f8803f 0x242c02e853b003e) (w 0x23f200fc2590036 0xacc0c040699cbe 0x34420588fd1152 0x6ac09c8189036a)) (q (w 0x1c1a8858901b6 0x17409680691206 0x27fc47040cd803e 0x163406d81310b9e) (w 0x204a068c00706a2 0x57c08586f903de 0xc8c0bb859b14aa 0x24c17c858d06a2)))) (q (q (q (w 0x7c00380cd0066 0x170c75b900e81eb 0xabc15983d30d5e 0x1d7420584071e86) (w 0x3d446c88a9120a 0x240c2c981b50272 0x36c0c480d10016 0x174066858d05f2)) (q (w 0x2e003801f06a2 0xb1a034c0690259 0x1bcc48180690b1a 0xd4402e80330016) (w 0x6c4858007003e 0x242a005c90104b2 0x31e4481401f9b12 0x1a643d8f2080bb))) (q (q (w 0xe2a066ce7712e9 0x2c12c805d0016 0x2e480800b16fe 0x23ea02ec2590206) (w 0x17602e80d18bf6 0x36e2a985fb0c25 0x3d629681171cd9 0x16044fe80b711b1)) (q (w 0x17205bc00b000e 0x6f400340fd994a 0x15dc082c8d90016 0x9642e780b70096) (w 0x17407e80070016 0x3f62be8902816f 0x4146d580e102b9 0x1c4ee83630016))))))) (q (q (q (q (q (q (w 0x2c0038bcd01fa 0x17647c805d016e 0x1d4432485c911fd 0x2364005805d000e) (w 0xf3c4fa833c816f 0x20dc4ef839d080e 0x62407088a3016e 0x16040498b2702be)) (q (w 0x17409a875106a2 0x2bca05bc00b000e 0x10fc0dd82bd0c72 0x37bc2a3811707ee) (w 0xf1429c871305e6 0x26ec0aa820f16c2 0x34dc491865b1aae 0x12c2bb852d002a))) (q (q (w 0x96400280330c16 0x17409a875106a2 0xfda00ac00b000e 0x360c0b4833d0412) (w 0x4163a882f50a6a 0x1d440198c4d15a1 0x2c003805d026a 0x6240708aa68217)) (q (w 0x1d441a88b2702be 0x2c003805d026a 0x2dc00a8902825b 0x20dc1ce812c8263) (w 0x4c40858b2713be 0x1c02e813506a2 0x3f405b80150016 0x2c00380b7002a)))) (q (q (q (w 0x354206833c802b 0x1d4416a81770cca 0xd44049815f164e 0x246469b40d5826a) (w 0x3561dc80d481fb 0x35448b840d164d 0x2c003803306a2 0x902096c01500ba)) (q (w 0x4b46f68ad11432 0x1741a8803301aa 0x35600a800b000e 0x6dc59380930215) (w 0x5402e800b000e 0x6fc4f089888217 0x83c29c82450cbe 0x6a409080e114f2))) (q (q (w 0xb5409a875106a2 0x4b63d580148243 0x4c6310873d0e51 0x14d40d081db0f22) (w 0x2b440a9823d05ea 0x23a40d8812107d2 0x4b44c785d51f9a 0x4d43a883510ea6)) (q (w 0x12c4b1801500ba 0x15dc2be85810bfe 0x1406a8553000e 0x35612c80330016) (w 0x29ea07ec57701f9 0x2dc07e85fd0096 0x154c019800704b2 0x35400a805d0016))))) (q (q (q (q (w 0x542be810a802b 0x184a005c0070016 0x5612c855301a2 0x2c868839d074d) (w 0x15dc2c080628067 0x3bfc78689f08097 0x299c32d86050b66 0x355c12c8005185e)) (q (w 0x1c09a852d1b22 0x27a42ef405d8ea2 0xcc46c40b7822e 0x2dc869910501c2) (w 0x140038def0c0a 0xd4004852d04b2 0x4d42968d91137e 0x174003865b0ea2))) (q (q (w 0x2de59d88a88067 0x1c11681850722 0xb4399817f0016 0x16cc88285490a96) (w 0x359c5338def0c0a 0x964002805d0066 0x4d42968d910cb6 0x23ec00a8751000e)) (q (w 0x17627086f08067 0x33c42338def0b5e 0x96400280090102 0x34600381350ea2) (w 0x3af406ac39b0649 0x2c86888a91676 0x23fc2e4885681fb 0x62407e80b38166)))) (q (q (q (w 0x3c34007808902b6 0x181426d85a10b66 0x146988d910bc6 0x96400381350ea2) (w 0x3f600a803301a2 0xb0406a841f1209 0x16e46c98b3b07a6 0x434447f89071152)) (q (w 0x56c0c480b30016 0x14cc29a89ad001e 0x1c09a80d101fa 0x172059c033002a) (w 0x159c2d780811bde 0x41c08989f1001e 0x17612c8005000e 0x2cc02e8b6511fd))) (q (q (w 0x5400381350ea2 0x14236405d8066 0x5402e800704b2 0x964019806311f6) (w 0xaac43740159206 0x5430340338016 0x5612c80070096 0x12ec21b83d315b5)) (q (w 0x1d7403385bf1e86 0x240a019c0330016 0x36c12c4015802a 0x41a402080968097) (w 0x28dc6c882b7221e 0xa407a907d1406 0x15f40ad800b0a5a 0x12b2020c0070356)))))) (q (q (q (q (q (w 0x6ac2be84890ff6 0x1c44712405d800e 0x15ac12d825d098a 0x3b94023816f095a) (w 0x17404b800d08e6 0x3601081870306 0x1c3b9842b0261 0x1ea400582590ea6)) (q (w 0x372c17a853502d2 0x1124040862b001e 0x15f40ad90eb000a 0x4d402082590356) (w 0x540258751000e 0x341cf890a8043 0x1d44875800b0722 0x6ac2be813502b6))) (q (q (w 0x1a5c019400d800e 0x154c30588ff1216 0x84005800d00ae 0x4d40ad87510082) (w 0x12c00381ab0afa 0x181c00a87a9002a 0xd40e78fa8801b 0x44c0058fe3001e)) (q (w 0x340708007020e 0x9642a98613002a 0x1cac2468904801b 0x236448585d511fe) (w 0x542be88830bf6 0x1ea4005800d000e 0x9642a98613002a 0x1140d9400d91f6)))) (q (q (q (w 0x1c12c80470102 0x3bec49d40158016 0x1c010c58104ae 0x96400586810aa6) (w 0x16bc3a689068067 0x119c2b3849b09c2 0x96433b866d000a 0x5400381330016)) (q (w 0x11bc21685ae806b 0xd45c388890e9a 0x4cc12c80050016 0x6bc5c34035800e) (w 0x19f40a0852d04f6 0x4cc00582590cee 0x6ac01a4041800e 0x5840af80410256))) (q (q (w 0x1c09980150066 0x126421989048067 0x19b448384650083 0x2c12c86770cfa) (w 0x3434088fd001a 0x8fa025c2590016 0x96433b80070112 0x1a0447e805d8016)) (q (w 0xa5a033c00b04b2 0xa5c47e40818112 0x1a0403389070096 0x1d4c11080330cee) (w 0x1c006800b04b2 0x12e67482968067 0x19e00582a104b1 0x154c00380210065))))) (q (q (q (q (w 0x964005800d0d02 0x126c27085ae8043 0x17403384650d06 0x9640028007006a) (w 0x546d740338cda 0x10ac66440158cda 0x1422480150096 0x1d4400582590cda)) (q (w 0x1d440198007026a 0x9640bc8007026a 0x56010800d0016 0x1c00a858111f9) (w 0x964005800d0d02 0x34fc47c400d91f6 0x110200ac9070016 0x37bc2768335194e))) (q (q (w 0x4cc3e88cf30b5e 0x11943a685810012 0x199c0e388208013 0x10cc59281f1120a) (w 0x2c34784990822 0x372c00784650e9a 0x142c080090102 0x5447c800704b2)) (q (w 0x11aa00ac00d0f66 0x342c089150f56 0x3200ac015000e 0xa8400ac0150f66) (w 0x102010c2590016 0x1194004800f0102 0x160400280211b96 0x5433e866d000e)))) (q (q (q (w 0x343d982590016 0x863d5800c802b 0xce00a806304b1 0x3ca010c0211215) (w 0x23f448380cf01da 0x2c8508b89002a 0x3474c853b04b2 0xcc74c40218042)) (q (w 0x154c3098021001a 0x56a010c8f904b2 0x2b4c533810f13ce 0x242a01ac5770a5a) (w 0x2b4c533854b0e66 0x1c2bb80210a5a 0x46c02689048083 0x23f44fe8035149a))) (q (q (w 0x1400581410b9e 0x5400683fb04b2 0x182c00385770c8e 0x2e2401085530c26) (w 0x8612c800b0082 0x8401ace990019 0x8647c80350066 0x299c882910f02bd)) (q (w 0x14b432d86a71bde 0x18c09a834f0aee 0x96400280070c16 0x240c0108015001a) (w 0x23f2006c00d0f66 0x2c0068681002a 0x2884480400d84b2 0x860068259002b))))))))) (q (q (q (q (q (q (q (q (w 0x2404019cd9f11f5 0x49a01ac021001a 0x157c1cf85cf07aa 0x183447d800b1712) (w 0xd629d8021006a 0x172c1e989c316d9 0x217c6fb85eb1e86 0x4262020c39f0016)) (q (w 0x1c1c171841d0f4a 0x71c7a588790612 0x12e00580070282 0x3a01ac03511f1) (w 0x20dc6a181631efe 0x2a742a780c901d2 0xd4c07c83d507a2 0x1dd4005855f073e))) (q (q (w 0x23ec00389030b12 0x8400587530442 0xd647c803504b2 0x2ea2026c00d1201) (w 0x17ac198855d0922 0x18e17c88fc80bb 0x2064828067800e 0xb7c0408ae9214d)) (q (w 0x13402e800b1712 0xb7c574408187f6 0x5f2044c00b1712 0xcc461a85e90b96) (w 0x2e2404485510032 0xda00cc05d0016 0x8cc037819f0fea 0x1f143db82850fca)))) (q (q (q (w 0x10f474b8aab038a 0x1c0a0801903e6 0x6600582df184e 0x2260058089214d) (w 0x20404485cf0031 0x14ec1fd804d00ba 0x23f417c89048033 0xd400c8e9880bb)) (q (w 0xbe44cc40198042 0x16ec103403592da 0x70413582530472 0x217c00580070282) (w 0x6600c88f88103 0x132044c00d16fd 0x6612c80191056 0x23c0ad8d7914a9))) (q (q (w 0x420204bc58d011f 0x2c2059c7370bbe 0xe7c05b40b18a16 0x2de00589030042) (w 0x127a068c1fd0099 0x85427384eb1222 0x44041f28e0f0a1a 0x243448380d58daa)) (q (w 0x1c17c81a7001a 0x104311806701a2 0x13400c89030042 0x25c4b24041816e) (w 0x1d400c800b01a6 0x69c08b8259009a 0x12c4824097800e 0xe7c03a8041012e))))) (q (q (q (q (w 0x2dc12c804d0042 0x2f0445a404191b2 0xad415588af01d6 0x9841a183cf080a) (w 0x28f44d78047008a 0x3c05887190e4e 0x10ec840854b14aa 0x6ac83e83750bbe)) (q (w 0x2c1fd8019022e 0xe7c12c804d0036 0xbe402085890042 0x241446c8737000e) (w 0x9640038589125a 0x10602080210016 0x1c6439389f71479 0xdd42a58a55001e))) (q (q (w 0x45c2c487370876 0x202023c00720fa 0x13400c83230b96 0x156c225809a8103) (w 0x13fc0378411090a 0x25e026800b1736 0x243404b87a31159 0x1cdc02080670102)) (q (w 0x243204bc9030042 0x26dc02640b18102 0x2c406a809a816f 0x1c0d38019001a) (w 0x17ac07d409b816e 0x8404b80670136 0xbe44818041009a 0x31c35e4067800e)))) (q (q (q (w 0xd3c0d4858d1fd6 0x45c191895b12d6 0x350c5b8800e812f 0xd3c08b858d018e) (w 0x4f44b6409b8352 0x23ec04d87a312ca 0x641918007012e 0x2c12c804d0036)) (q (w 0x30e47a9840e8163 0x105443f87710722 0x2e6c037804b1876 0x22dc4cb834f025e) (w 0x1d400c800712b6 0x2de0058259009a 0x2b2c14882ad040d 0x1bc20a85bb0bb6))) (q (q (w 0xc8c45689551736 0x20cc005804d0032 0x6c05880b70102 0x1be12c804d0082) (w 0x45c4a689e5011d 0x2fd46fb408f834e 0x1e8c4b2896d0132 0x23c1a782d90136)) (q (w 0x1d400c800b012e 0x69c12c804d0036 0x10447d408f800e 0x103c42583e8812f) (w 0x1e8c4cc804b0722 0x13408b807505b2 0x1c1a781a704b2 0x25c01080810032)))))) (q (q (q (q (q (w 0x240c020806f011e 0x37844d5406780ce 0x16341a780c71426 0x1c00c88e313fa) (w 0x1be020806711c2 0x129c470808110a5 0x34481825900de 0x1822033c04100ce)) (q (w 0x1d3c6bd87a10b66 0x249c4ab86190122 0x71c3958aad0c66 0x1d400686df129a) (w 0x30fc2c4860b0016 0x256c83e8411022e 0x19c00c8007004e 0x964026801b0082))) (q (q (w 0x25742fb861680df 0x2cc1e787a10a12 0x45c61f8589008e 0x1c013895b20fa) (w 0x6c02080670032 0x3fa023c259009a 0x1d44aa804b0722 0x11c026825908ee)) (q (w 0x45c83e802700de 0x1c0338c3f0032 0x8200cc8d90082 0x9e48180190b9e) (w 0x5cc1d08bf71a39 0x30f428e85d703f2 0x1cac48683ab0016 0xeac00380270b12)))) (q (q (q (w 0x1e8400c80210016 0x1ddc0134019804e 0x13403a88ff0032 0x1a0402e401984b2) (w 0x964003867d0043 0x3b12003c0190016 0x1c044402790ae 0x201c7ca88fe8083)) (q (w 0x309c84e8bd7152e 0x8ac85085eb05be 0x134003800b01e2 0x1c42c890d0082) (w 0x10464789028083 0x10612c8007001a 0x25b429080012089 0x64340896112be))) (q (q (w 0x96400388590016 0x9d48054047801a 0x35ec21981e9095a 0x3ff44e781291e9e) (w 0x242c34487310cfa 0x10430f874f000e 0x19dc006845d008e 0x13400c82590016)) (q (w 0x171c00388fe8083 0x31e402640418082 0x96400380411206 0x11e73b89028083) (w 0x25cc4bf804b8002 0x6433e80070082 0x1e12c800b001a 0x286a005c3951985))))) (q (q (q (q (w 0x4d4521400d800e 0x10600680148033 0x13600383c31b15 0x176003858f1319) (w 0x10648580412005 0x97c033c007017d 0x10b450f872f2102 0x1ce43a6861f1476)) (q (w 0xcc443b406f800e 0x3c8c1ea8b531d0a 0x20663086750896 0x1ce40f08b2d0419) (w 0x2260038ecf0e8e 0x23e1eb818d0475 0x24650b82a5001d 0x2eec1238665008a))) (q (q (w 0x77c39c865f05aa 0x30dc5d18c44808b 0x2bf420440978626 0xf5c23d80131d92) (w 0x1c7402688bb0b82 0x2c2c46688dd11a2 0x1ea435b865f00de 0x231c00288d703be)) (q (w 0x1c00d88cb005e 0x29fa04cc0411216 0x230c1a38b01142e 0x6c02088cb0132) (w 0x101a04cc0071216 0x1ea447d83d708f6 0x1dfc1de8391009a 0x1adc32f8b0b0e3a)))) (q (q (q (w 0x184c003873903be 0x26e48580410036 0x1c1a38c451449 0x82c03d82488163) (w 0x522059c007057e 0x17342de884921f6 0x3c064893908f6 0xb5c4558d0d0166)) (q (w 0x251446f89411bc6 0xef44ec80b11276 0x104421d804d0efe 0x2aec38b871d0c32) (w 0x1adc32f806f1616 0xbc0ef87390f52 0x242c020809b000e 0x242c00d89010132))) (q (q (w 0x26602088bc809b 0xdb413c8a5111c1 0x1eac00383230ea6 0x28c04c409b97a2) (w 0x3df484140b1800e 0x434400983a1072a 0x9e446f40b38336 0x2cc051800706da)) (q (w 0x26404d875307f6 0x104485804d00fa 0x242c3d588fb000e 0x252c058816c8167) (w 0x10404d87ab0166 0x264002890b0036 0x23a204dc04d00fa 0xfec047836d04f2))))))) (q (q (q (q (q (q (w 0x3e6400383230ea6 0x2c600380c0811f 0x264404789411f32 0x26404d80410f52) (w 0x242c002804d00fa 0x2541f64015802a 0x1062ba8743000e 0x242200bc125002d)) (q (w 0x5648587a7002a 0x29fc550820f142d 0x77c3a282ed0b6a 0x1c4d3404d812a) (w 0x9f41e5408f9202 0xbbc003865f022a 0x297c18b831d0133 0x1dd439c811d06ba))) (q (q (w 0x1c04dc1df002a 0x2ce0478015071e 0x1fc122804f02bd 0xf2c21d8273001e) (w 0x1a4c16689c105de 0x162418b87ed063a 0x1dd439c811d06ba 0x2de00381df002a)) (q (w 0xa040918c6d04bd 0x317c1d28adf1176 0xd1456086ad1e86 0x26942b085f111a2) (w 0x188c2b78bc5169a 0x540ef875d0e72 0x234c462800707ae 0x23c0598903016e)))) (q (q (q (w 0x2de00380d88167 0x3448040b38166 0x3066cf8014817f 0x172c2dd82c91511) (w 0x33d424a83dd018f 0x256436f86811bee 0x1ce431185eb0182 0x1c08e80150a76)) (q (w 0xb740df88508183 0x2b7c0f98a73045e 0x2d341c88397050e 0x1d745e28f3f0f8e) (w 0x84064c00707ae 0x1f5c25684c90c46 0x542c4811d21e2 0x24240608903000e))) (q (q (w 0x22f405980bf11f6 0x1c0224021816e 0x297c04c8316808b 0x15404d409995ca) (w 0x172c40c409b800e 0xf54059c6d3112a 0x2e7c2f485e5190a 0x1a040fd84950896)) (q (w 0x1df43748036817f 0xc14086fb0d5a 0x137c670821b0eb6 0xa743a386d50992) (w 0x440470783e51d9e 0x243400386851476 0xbe419180bf120e 0x30600a86130aa6))))) (q (q (q (q (w 0x179464285010165 0x12542258b9f0bd2 0x2142059c68103f6 0x1df41c8869f0c76) (w 0x1d6c00186fb0d5a 0x137c67085190ba6 0x1d1c36a844309ce 0x44047078ecf053a)) (q (w 0x2cc4ab8a3b0d0a 0x47419180c112ba 0x184c2a982f900aa 0x26c0318007002a) (w 0x1e844ae40038042 0x8400180de80c7 0x1c0f38b2e8007 0x22f400189088043))) (q (q (w 0x29c50887e88007 0xf5c798819b169a 0xc00a88fb0eba 0xbc4088831c8137) (w 0xb2c10580908167 0x136416a8bbb048e 0xc8c39c865f0136 0x3d64048c00703be)) (q (w 0x240c32380150eba 0x30626c80c28137 0x44646318957219a 0x77c0a0806f0122) (w 0x26c00a875d0006 0x1bc4c54091800e 0x11a2037c09b0122 0x44644a884d90186)))) (q (q (q (w 0xc0ef806f12fa 0x1be3098007002a 0x240a048c0070181 0x212204dc01515f6) (w 0x524733806108ea 0x2040cd85cb0fea 0x140426040618662 0x3a1450089b716a6)) (q (w 0x22443089570896 0x18423b833112ba 0x23ba030c0150136 0x7c40a3832b01c2) (w 0xb54332824700ae 0x13640ef87390cbe 0x1f403080c1800e 0x262a030c00300de))) (q (q (w 0x258c04489f9082e 0x26c0308991005e 0x36ca030c06f0006 0x2a1c1eb88e31792) (w 0x1dd4017896104ae 0xbc2388007002a 0xf5c5a6803a80df 0x1be00a806f0eba)) (q (w 0xb74428812311b1 0xe5c56f828d064e 0x77c03787c70722 0x328426b83d7169a) (w 0x543098ccb0eba 0xf5c309406f800e 0x5403783a51b66 0x1be001806111f6)))))) (q (q (q (q (q (w 0x1ba00bc007002d 0x2832037c0610f66 0x2d3419682e5089a 0xf5c6508dc51e46) (w 0x1f4113875d105e 0x111412f4089802a 0x5d4470409b9142 0x21440708123028a)) (q (w 0x78c007809b05de 0x1ab41e78f430722 0xd140f08ac11e2e 0x77c00a882f12ae) (w 0x22403180070cbe 0xc037807d0182 0x2ca030c90900c2 0x12446624063800e))) (q (q (w 0x259c79990d117ee 0x3a445958b8704ae 0x1e14665406f98ae 0x2263ae90d117ee) (w 0x3a440448b2b04ad 0x54017806f0c8e 0xb94321877c80df 0x100420183270e02)) (q (w 0x349478882630556 0x23b204dc07103f6 0x26044c580b3950e 0x6340cd88fd0136) (w 0x7cc573409b800e 0x2d341cb840315be 0xf5c5408ca118a2 0x1a0403886130eba)))) (q (q (q (w 0xbc04d864711fa 0x1be03780150c46 0x238c4b18a8712c1 0x1bc030409b800e) (w 0x134454c406f8006 0x2b3c2938e971d06 0x1c440380c1907e 0xda47338c571d22)) (q (w 0x30e00a81491916 0x26443a386d51705 0x34611380070d0a 0x66c48f86850bea) (w 0xc037807d0186 0x98c637406f80c2 0x7ec6928f1103ee 0x241c061c0710d02))) (q (q (w 0x34e03e8b2b0332 0x12dc63f81a3084d 0x30c05a8f69003a 0x1a040fd8d251e22) (w 0x260200ec00700e2 0x34c481801d0166 0x188c29d807d1656 0x262a00ec613000e)) (q (w 0xc3a059c9570f66 0x2cc061816d0f66 0x2cac00e818f0316 0x5ac10b401d80fa) (w 0xeec0c9818300ce 0x8451d87390246 0x1d34216861f0d0a 0x62447d88d9000e))))) (q (q (q (q (w 0x63c01c40219202 0x7600e80a90042 0xa010c4351701 0x760378061003a) (w 0x88a033cc55028d 0x2bec29d8ee9096e 0x1a040388c5100ce 0x18400a909700fa)) (q (w 0x1502033c003003a 0x2a6311802f171a 0x32fc33087471219 0x187c39c90f10bbe) (w 0x167c48380070d0a 0x11dc2a981410c16 0x2a474080e12186 0x74030806f00ce))) (q (q (w 0x34448340038006 0x18400180a92186 0xe033801d00de 0x242200ec0070155) (w 0x26dc54440038006 0x172c3fa885f0b76 0x262030c5eb1ca2 0x1dd408e80551446)) (q (w 0x22f400381df002a 0x1c48988c280cf 0x1d4408e801880df 0x26645e8019800e) (w 0xc480800511f2 0x2ae00188f88153 0x101c01a88811ef9 0xe4474880590b76)))) (q (q (q (w 0x2e1c0f28011143a 0x295438f834912ce 0xbe40a886df1686 0x35c29d862300aa) (w 0x15bc003801505da 0x31a01ac0670c46 0x1a04728885f1cbe 0x2f62059c007023a)) (q (w 0x24343a58a1d15da 0x2d0c1a481e50166 0x5439c805502a2 0xd445e800705da) (w 0xc05580671206 0x162425f40038152 0xc45e8035800e 0x31cc65640038156))) (q (q (w 0x83c1a382470496 0x2a632f8067800e 0x2e8c39c8063001e 0x77c2da82ed068e) (w 0x2c447d40b3800e 0x1c03e80b31a92 0x30c205ac0030156 0xd0411481971746)) (q (w 0xbb447388e1186e 0x5c62240c3800e 0x5e3a885710042 0x1d4400b809712a5) (w 0x173c480800705da 0x1f405880c3002a 0xc05580b3016a 0x1844864854c802f)))))))) (q (q (q (q (q (w 0x112c1f5890f0822 0x352409189571656 0x3a9c00380d70e72 0x154c0a0860b0b3e) (w 0x5c03e80b108ee 0x5400180ab0166 0x2cc03e80b10072 0xe48480030156)) (q (w 0x5e0038b3f1179 0x23e4010cf3f120d 0xe60018041007e 0xe4020ccdb0005) (w 0x2bd400140399202 0x367c7e240398072 0x10401c80150006 0x3a8c7be404191f2))) (q (q (w 0x211425286e9080e 0x3d642dd85cb0d96 0x1f63ae819b1ca2 0x1143cf850f12ad) (w 0xe4020803f012a 0xd9a022c0070006 0xfc0178045123e 0xbe01c80410006)) (q (w 0xbc01ccfc50005 0x17445e402f91f2 0xa020c02f0006 0x2432022c007009a) (w 0x114020890100fa 0x2b543cf8699169e 0x1c00a8003005e 0x23ec001803f120e)))) (q (q (q (w 0xe01c80030f62 0xe441e18d75080d 0x1adc585871d2076 0xf5c20d8015800e) (w 0xd74461885911ae 0x1c32f81df0006 0x23242e48ab0805f 0xafc517800f0212)) (q (w 0x297c4ec83b50062 0x1adc5858abb1466 0x1c32f81df0006 0xc08a8dde8063) (w 0x21c5364039800e 0xe420d4041801e 0xbc018890b0006 0x2eac004800e8063))) (q (q (w 0x1c34d861f1b96 0x11679f89748073 0x25ea026c67719d9 0xc48585c7008a) (w 0x2d343078088808b 0x191c3ae83d71996 0xc48580450852 0xc400182cf008b)) (q (w 0x25e5dc8ca080bb 0x2ae0ca80131051 0x3d3c3638311012d 0x1adc39c802100b6) (w 0x97a010c0070006 0x8430940978ed6 0x16f4868800a8043 0x2e0ca80130b9a))))) (q (q (w 0x174484802111f1 0xc42c40218062 0xc3fb40218042 0x27c4099856a80bb) (w 0x1c5c3918433001e 0x1ce41668a271fde 0x126a058c0070b02 0x57c28d810913e2)) (q (w 0x293415a80571172 0x7ec79f804d0462 0x241c00385810cee 0x17405881bf03ce) (w 0xc42c80390d36 0xe647c80070c16 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,123703179010133),(1,1876181),(2,17114521721),(3,53),(4,76775312950215533927800967),(5,38386973792435683421659165),(6,14430150809),(8,100609676443681),(9,14942434710188626288669),(10,626467786025287527258347020350),(11,136904768675864),(12,1144032517147779225),(13,139102516093015),(14,257516917126375170616282202118),(15,8322490455),(16,5030604623230195888606877059653656),(17,1144030864054665313),(18,684615321202122776),(19,65288783350141212229337104),(20,123709488275657),(23,69217829287953255643807768),(24,8449428494221832421400),(25,7084121750183130882103),(26,123709353812121),(27,224308761469006),(28,38053512595115515066741729311263825961),(29,314474553374925523721753387052),(30,1736830),(31,2040039),(32,4706088536082561869072449536049192),(34,76776087735919747552174121),(35,15033098325),(36,38388006922706447633989661),(37,8120885333),(38,4464575966839121977380),(41,123709488177236),(42,12953264180),(44,3837386691425358962720),(45,76473339781261803480842292),(47,3837138962656105013255),(48,4686035998007800438816),(49,1098995419416133779),(51,8560140531147125874728),(52,38387195238944507204976695),(53,572013784035156023),(55,7969952822024091385880),(57,2109625640724954896890133483814928),(58,66527433515093),(61,79723788034088),(62,314474552710815723167227912217),(63,84121834545192),(64,2555883222683036450724184269971481),(65,110510113611816),(67,84121834528808),(68,314474552673778102238137622560),(69,557138307089100190409538191400),(70,84122371432488),(71,14294892568),(72,959372834509135912),(73,110511187370024),(74,136901613223976),(75,9335151509361101488300),(76,1144032517147779096),(77,7859213748108073173020),(80,7969952819276588195880),(81,824226905892225049),(82,69823436044574059461533828),(83,4686035998007196393489),(84,8449460066704868565032),(85,38386973769913286567206941),(87,932347388990988431),(91,1581080),(92,2089024),(93,1121523865061089332),(95,20937876534425504383015261436434112553),(96,119989097654510183543521284),(100,4320519714217441200062284912058409),(102,1035944469373657175),(103,38387859348754407243718697),(107,127008962437172),(110,1139528365683712054),(111,1032288),(113,126459139006569),(114,38388007003773989236056132),(115,1824004580007124998),(119,436900845800923153),(121,4612122910476089016364),(123,69820151992636553837338664),(128,10470006869),(129,14429438073),(130,42207350059660456499340799918726078504),(132,84122639949876),(134,86321663205428),(136,117107988783156),(138,1031410636598706216),(140,84122639835188),(142,117108257234996),(143,86321663090740),(145,117108525670452),(146,117107988668468),(157,9335016381576574042184),(161,70126220951342271513641092),(166,7859002109165579575348),(167,972894631594532916),(168,959367336950964276),(178,8486403093893734916150),(179,118209782145048),(182,864760405808562240),(187,15638011944),(189,572013784035090494),(191,16912711777),(214,864776898751504448),(225,463926289976598566),(232,722988418740655753939327975428),(235,95118829191208),(238,90718635196456),(239,125905154768936),(242,125905692565556),(243,125905155432500),(245,1026915284114505769),(256,56630687752199),(257,963870384137904182),(258,8486529200182671515712),(260,100617059360808),(261,96218475716648),(263,100616522227752),(264,127005875298344),(268,1040432129505288244),(269,819750800901324841),(270,4665503919507254170815735641989161),(271,6510256192),(275,1843326),(283,1134992878205673496),(289,35738289020960),(291,8560118009300832780328),(294,8560118009300832550952),(295,563016480787832909),(296,1139536058171293783),(298,27203967239144244330627097),(310,1843320),(319,972894629849505844),(321,572025879065534511),(324,14228111444),(329,1148536116775297181),(336,126451958226985),(339,122106193546839783446552605),(349,106114751782952),(351,11879702568),(353,12952805461),(354,7785350241959946649652),(358,9002839860471919697972),(359,1135023666544517174),(360,12483698833),(361,139104060145843),(362,12953460776),(363,53331213099025),(365,109953914503193),(368,702630819223224348),(373,9076667382909312073768),(374,12282388532),(375,12550823988),(376,12013690932),(379,69521425955105633276846121),(382,4685909891720541642807),(390,101716839407668),(392,103916265316404),(394,7951016556957226502676187510800430),(395,846777896022474804),(396,4706083593995028985776418560475268),(397,9002857885867223187508),(398,9002839868169239298100),(399,73751411773992799587835956),(400,563017030409134125),(407,534838459797035636284502196369),(411,472950223541218124266982146088),(412,855785096552431766),(419,101717106917416),(420,101717107744820),(421,9334881261495541506100),(426,75263602088707107264299143),(428,15033663613),(429,9002857885865545457716),(430,101715093651496),(432,136901614051380),(434,16712015912),(436,562985691509088288),(438,9150449853405433364521),(445,9150598488138068787264),(453,14228103265),(454,432397796801888332),(471,76473560948477622452265028),(472,9076766458802043297844),(473,103916399468596),(477,106115556941876),(480,609140250887782074881311670324),(481,139100905775156),(497,311992023466418580665611681865),(503,1135030265628328000),(506,5152252032179510928849073786224787),(508,123155503390753),(529,11953868503918762827785),(530,802215371738732613350342164484),(532,1144052858045317217),(539,38388006891177951707627582),(553,1121514518138265747),(557,1148555359436914878),(558,1035945570361876582),(559,604170356326697856801511579709),(572,1139537157682937943),(585,4685941425715099918383),(615,604180029024743063667160039476),(616,5839142991),(618,572025879065714767),(620,106115287646248),(621,69825297129531),(626,7637744768020833730696),(648,69822218280196380820168744),(654,572025876515356719),(655,2089080),(671,3837377657284981891077),(673,67706597951743497194602537),(676,118761551593620),(684,14905261975772955222054),(688,314473344080171035315707240492),(692,311992023466450110261653766217),(701,136354542051413),(716,123154966519841),(721,74355948497810652570968104),(725,1112492474402766900),(728,136904835899432),(730,1031427681042202664),(736,139098421985304),(748,9187586551327168593960),(751,1098998720098902164),(752,1139528367697559616),(762,8560329651539981901879),(763,122604070346814),(769,138552693456993),(777,8456708182),(786,628947897897719350260078379060),(788,1035897191648772182),(794,1067410293070004260),(795,954863187030450230),(805,562985690569318417),(815,15638241320),(818,8560118009300698333224),(820,118761551192116),(833,8523395679382079217814),(835,1148545463831027751),(837,15638257704),(840,2576140865928935305203199806636073),(841,9003024534996757225625),(842,7969952819276588228761),(848,70125113957525222973448232),(866,623993719446414914264226988207),(878,7416460413525533196328),(881,16577388670),(882,14646899459704238579730),(884,1842040971433844782),(885,824250550828695592),(886,9408884439713913167927),(890,8596975459853730431112),(906,67294743462145358904603691075447914528),(911,959370087005102132),(918,1121513418693992488),(922,16980549684),(924,16443547700),(925,16443416628),(928,4095636603756207259692),(947,77078282130749906077515828),(948,69826370871351),(951,9076766462650870865972),(955,1843264),(964,2576175536109455283082613892792364),(969,4686036000757518966839),(970,4686035997457977614398),(973,968391031363395636),(974,8560329699926144655505),(988,2039932),(993,222652312633348),(995,4686036000755103023164),(998,3350793),(1004,25389360799403214108672004),(1012,38387896039554180803002384),(1017,3252517),(1025,216057927548972),(1026,14646976032994075500562),(1027,217707194990636),(1028,7933005276386017091719),(1029,222105241501740),(1030,224854020571180),(1035,213861052039244),(1037,7932928714642998607924),(1039,69826370822199),(1043,8412152194057900466201),(1050,3252549),(1060,217709342736460),(1064,7859159749997756579892),(1067,88520953921552),(1068,2089172),(1070,4686036001857030864941),(1075,117112150016204),(1081,6383294111765480218676),(1092,1026930674324283433),(1103,8560118007649551155240),(1104,12483698728),(1107,7969930299079226761256),(1161,972894631594500148),(1165,9002857885867558862900),(1166,103915527053364),(1173,689132662241525788),(1175,4949383369999090259622760438464564),(1179,572018181410316326),(1234,69827377741886),(1236,1121496923536261172),(1241,7859137218253643218984),(1251,9002839868169843277876),(1252,84122639843380),(1253,7969952822025367101492),(1257,5111771392894879038907413972549684),(1260,139100905914420),(1266,8006751703236677795904),(1282,86321931657268),(1283,106115557081140),(1287,3320765255823988736044),(1290,9002857885865813893172),(1291,117107988676660),(1301,6936804518167793008680),(1304,140200551833772),(1305,1022420481855488052),(1308,70125556787483129102409863),(1311,69825498669118),(1317,572010484829003831),(1321,9334881253798960111668),(1322,100615582834820),(1325,9187586561773334364313),(1329,53330676228116),(1335,1121498015665127448),(1336,571992890495336480),(1337,571992890495352870),(1338,9408668240540165390376),(1343,8449437548705657290792),(1347,1013428127953821748),(1348,4095636601008770613294),(1350,38387195238940657437827113),(1351,8523224525002375233576),(1352,7859141735599918260276),(1360,4990047223805073543605530114949160),(1367,819740902477799478),(1368,5608481308422950846488),(1375,16712114228),(1377,689131016531525672),(1383,218254266122244),(1386,136901614297140),(1387,968358592548855860),(1389,309521885748574968614087933996),(1390,959382182505422900),(1392,8412616117598292582454),(1397,959351393092788276),(1398,609140250887782074881512988724),(1402,2039872),(1405,572025878663061559),(1408,968374534258720808),(1410,7896161332229927927872),(1411,328785314934104084),(1413,1139538264443338916),(1414,9187437916044307701812),(1417,9187523500929902125108),(1419,65289927187891973176582196),(1420,65288783381669163299807284),(1421,16912228437),(1422,9999482905),(1429,40134926139417),(1432,139104865656919),(1434,75566940623001156706558099),(1436,1008892086827352149),(1441,1031424930250530868),(1444,562985690770677785),(1445,103908211408928),(1446,563017027993190445),(1447,1121523864994226360),(1448,9187586568370605596856),(1450,139650863194285),(1452,117657945956485),(1453,77077544414117043620905126),(1454,972895730301067411),(1455,968374535333134468),(1461,68010047175511386971242548),(1463,8560118008750942519336),(1465,105011884302430),(1467,1040432680737505320),(1468,1139511321576022068),(1474,1139528367697264668),(1475,1035937873579024425),(1480,8523220017003157962804),(1481,14942299595602198208518),(1482,37782510923156366763040785),(1488,1144019871287713966),(1490,1139511871331786804),(1494,117659959222405),(1506,69827377872958),(1507,9297978754048064987190),(1511,16980287575),(1512,436889300391763993),(1514,2109620692289712716710386317246500),(1520,125357748330601),(1524,7047444454062500708488),(1531,572025876515348512),(1533,574473094970082794893888102536),(1536,1819489987478298665),(1542,37478951172067865758367772),(1558,106113677893648),(1570,118209782145156),(1572,69825296998447),(1576,4686036001855554265096),(1579,22542136057863),(1585,572024229395554336),(1590,9002853371271070253108),(1596,123709286195287),(1604,468430992873914404),(1605,35737819275296),(1610,382828510462550021),(1612,9371959417022582866041),(1613,3837386691975785865248),(1616,572024230267854903),(1618,1581180),(1620,486445941273698372),(1621,108312969494662),(1623,12953509940),(1637,572025878461554743),(1651,8560262138234951311495),(1652,70126220946839223790018693),(1658,69827377872990),(1661,3837359659931050475552),(1662,3837386693622905561120),(1664,4612154448320548937801),(1668,9335016377178527531072),(1675,292766964148076561),(1697,7969822190145161560199),(1705,1099008066954502308),(1712,1121522215726686392),(1732,16979533911),(1737,436884902143926289),(1743,4686035998007800373303),(1768,7563957791726800871560),(1770,70126220906302428560302216),(1771,436884902144081949),(1788,30829748465705265861550086),(1790,16980295892),(1794,51682885427238),(1795,1121522215726538905),(1798,8523251547150365376678),(1806,38388006958739093681815596),(1817,8302034750497363517593),(1833,69825498636373),(1839,572013784035156041),(1843,2147688453),(1851,6510272597),(1854,3837386660635610390535),(1857,5839044627),(1860,702645111263764504),(1864,562985690569449504),(1866,55617340012335922936791142),(1867,3691298835),(1876,900805695770468424),(1881,69826370846775),(1883,38386900045993434027507756),(1886,53332622811168),(1889,110511187370000),(1890,65288783381669163500634128),(1892,4685909879624235933725),(1906,67103352950413652806238343),(1914,1648378493358686257),(1919,117111478493317),(1924,30830929165428868883472390),(1937,47833453936695),(1951,572013781887410217),(1959,139103724937380),(1968,74356280539203979342659716),(1970,4464575992130506661895),(1982,1819524072808636460),(2004,1843324),(2026,127007486189734),(2043,77078319064778147395240038),(2046,8322211925),(2059,38386715538020300755558444),(2064,55616380669045303128760456),(2069,8228234233164321685644),(2075,70126220505421030774784055),(2077,1139548160517775548),(2080,9371981942711529709673),(2081,16979255381),(2111,3837251565841264443409),(2126,6308945939),(2132,1143983581094928469),(2134,4612037331087247376413),(2140,4989943235330579381096770515427401),(2142,3800484190580187258921),(2143,463922444773285961),(2145,463918595274367017),(2152,571992889958408224),(2160,160948829349896282064893943814),(2180,574474001627504458328219648134),(2188,572010483352526873)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2749861 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x11600188590089 0x23b202ecf3f0c25 0x17431489670156 0x1adc39c8d5314a6) (w 0x408445c405d800e 0xb740078a730266 0x1c502834b174a 0x2ac79f80228157)) (q (w 0x13411882b500ae 0x241c5c3885903f6 0x1b644ec80968047 0x7940f3802300b6) (w 0x11435b805d037e 0x1c01c80030e72 0xe6067800a8047 0x84484802311f1))) (q (q (w 0x8645e89010062 0xc305805507dd 0x23ea011c8bd000e 0x1704018c00700aa) (w 0x182c1f740238046 0x860108022808b 0x8e469805512b1 0x28cc03f8b6f13b1)) (q (w 0x197c7a78b0b0082 0x1c0ef8739059a 0xc01781150c06 0x40dc23c402f800e) (w 0x11e434283d71e7e 0x1066cf890b151a 0xc02080dd059d 0x42a44bd40418aa6)))) (q (q (q (w 0xc42c802f0082 0x367c012402f8042 0x216401788c311ae 0xbe48480210006) (w 0x154c02a85e10089 0x92020c0070006 0x10400188c90b8e 0xbc011802f0042)) (q (w 0xc47f4021800e 0xf5c00a87b48047 0xfec42c81410c16 0x1c001865f03be) (w 0xf0c38e903a802b 0x197c0ef86b71616 0xb84214802f800e 0x216401180150b92))) (q (q (w 0xbc16740158006 0x8400a80030c6e 0x2164525897a802b 0x410c7298428805f) (w 0x252a017c859005e 0x2164017893d1ca6 0x7ec6318ef4805f 0x30042ac8377103e)) (q (w 0x66c1eb8a71080e 0x315c5c986131136 0xbc00a819b0046 0x5647c80210006) (w 0x5600a821f0045 0x2422010c0030079 0x2bd200ac7b9002a 0x171c011402f85fa))))) (q (q (q (q (w 0x2c640074015802a 0x1c50281a71a86 0x116003831c8083 0xc5a026c0070635) (w 0x1c091405b800e 0x1fe003810880bb 0x46204bc0070221 0x1c09240ab800e)) (q (w 0x2ce00382f08163 0x1cd205ac007157d 0x1c39d40c3800e 0x33e0038738818f) (w 0xc32068c00705d9 0x1c17740d3800e 0x36600383b281ab 0xc4206dc00703a9))) (q (q (w 0x1c1e140dd800e 0x3ae003892a81d3 0x246a076c0071225 0x1c53740f1800e) (w 0x3e6003891c81eb 0x281a07dc0071351 0x1c4e340fd800e 0x41e00389d281ff)) (q (w 0x1d9a084c00713b1 0x1c402410b800e 0x4460038668821f 0x272a089c0071819) (w 0x1c3ec4115800e 0x4660038826822f 0x2b5a08dc0071521 0x1c5754121800e)))) (q (q (q (w 0x4960038b0c8247 0x2c5a093c0071625 0x1c5a14129800e 0x4b60038b788257) (w 0x2ac2097c0070c49 0x1c5c84131800e 0x4e6003892e8267 0x294a09ec0070b55)) (q (w 0x1c50a4147800e 0x5560038a8682a7 0xf020adc00715b9 0x1c0e8415d800e) (w 0x5860038a1682bf 0x206a06bc00701ad 0x1c0a84163800e 0x2ee00380ba82a3))) (q (q (w 0x1e6a0b4c0071391 0x1c657416b800e 0x5ce00382c482df 0x53a0a6c0070299) (w 0x1c086414f800e 0x5d60038348821b 0xd820bcc00715a9 0x1c502417d800e)) (q (w 0x476003811c8303 0xeea0c1c00704fd 0x1c08f4185800e 0x62e0038c6c823f) (w 0x2520c7c0070695 0x1c0ef4095800e 0x15600380548327 0x13620cbc00706b9)))))) (q (q (q (q (q (w 0x1c0514199800e 0x67e003835a8147 0x8620d0c00710e5 0x1c0ee41a3800e) (w 0x460038010834b 0x133a0d4c007068d 0x1c0eb41af800e 0x6ce00383b08363)) (q (w 0x16d20dac0070599 0x1c53f41b7800e 0x6f6003871e8373 0x2daa0e0c0071455) (w 0x1c57641c5800e 0x72e003889e838f 0x2c020e7c00710a1 0x1c17541d1800e))) (q (q (w 0x75600389b283a7 0xc7a0ebc0070a85 0x1c3b741d9800e 0x1e64309899e800f) (w 0x77600a890283b7 0x1d020efc181065d 0x26945e283970746 0xf5c21b41e18f8e)) (q (w 0x7720f1c5d10b7e 0x1e5447f41e59f52 0x561eb80150006 0x24220f2c55303ca) (w 0x7743d781e50206 0x47e08f800e8207 0xe320f2c0031bf9 0x400a41e78ba2)))) (q (q (q (w 0x32640f2890b11fe 0x40c0ee800310b2 0x7743bb81dd04da 0x3144507401591f2) (w 0x97a036c06d0c96 0x2cc007410381aa 0x77642c89868167 0x5a20b6c16d12b1)) (q (w 0x64c00188c90152 0x540d481b9036e 0x1d4432f8aa083cb 0x8240f28ffd1202) (w 0x64c068890b0212 0x7a600a81b70352 0x7a60f480a30029 0x33c09581b5001d))) (q (q (w 0x6d600a81a90326 0x7b600a81d1117a 0x6d2025c04b1201 0x6dc0c988d30152) (w 0x175409840a9802a 0x2a42d88067036a 0x64c0f281ed0096 0x540d481b9036e)) (q (w 0x197c332404b83d2 0x102c154814b00ae 0x3840db83910326 0x5400881a90372) (w 0x824123404b8096 0x197c033c2d501fa 0x6a40c98003129e 0x2a60258015036e))))) (q (q (q (q (w 0x6dc3a881d311f5 0x19a070c04b002a 0x39dc05440678352 0x19c4a980e112a2) (w 0x540c981b70cbe 0x19c1bd40a98096 0x64c001865f0f5e 0x3840258015036e)) (q (w 0x339c0dd40038152 0x16040078f611012 0x4ac0ba812d038e 0x543a880d1019e) (w 0x242c1fd88bd0d36 0x23f401c88d88097 0xc00a812d1206 0x241c485804b117a))) (q (q (w 0x54051801501ae 0xe67d480211212 0x23a40ba818102b9 0xe940b385c7119a) (w 0xfec067862315b6 0x2fdc748875d0ea2 0x54008802321a2 0x1744212404b8006)) (q (w 0x39c3e18b070a46 0x262c0eb8e7d00cf 0xc00a80d70c46 0x12c64a80db0b8e) (w 0x201c40587f3106a 0x188c7488bf721a2 0xc00a80230022 0x5d47b08e328097)))) (q (q (q (w 0x543a880d10256 0x1c0e383cf0bee 0x543a880cf02ea 0x12e02583fb117a) (w 0x19e001862300cd 0x39f402f83fd03c1 0x36c41a880b00ce 0x2b6c64a88070fe6)) (q (w 0x2fdc748875d0c46 0x44011804b21a2 0x35c1508003002a 0xe401080150006) (w 0x381c45e40219212 0x23f201cc0150042 0x358401c890317a2 0xc00a802102f2))) (q (q (w 0xe48080210f5e 0x8c73b857b1205 0x1ebc02340218006 0xe00180230042) (w 0xc47d816f0029 0x56347879c8007 0x23e2010c08f11fd 0x8447d8023a232)) (q (w 0xa9c20440219206 0xf5c0ca80131bae 0xf6438a8f7c8027 0x318c05387e90812) (w 0x1d742e58bf70642 0x11e3c080988073 0x28c01c816b11f9 0x440238119120a))))))) (q (q (q (q (q (q (w 0x70400740398006 0xe601c88fe8097 0x31c05881a50089 0x3c04b815c80bf) (w 0x6a40e8805f188a 0x240401c802080cf 0x31c06880668073 0xe448140678ea2)) (q (w 0x19c08c88c48073 0x253c4a989510032 0xc3c080210072 0x7040cf83188033) (w 0xc0498581032e 0x3a476488d88043 0x5dc01040398722 0x6fc31a82d28043))) (q (q (w 0x106446c8147031e 0xe401088fd0026 0x65c482853b0186 0x8645e8b1b0006) (w 0x43440898a89103d 0x101c12185c519f6 0xebc3c5408f87ae 0xe404780c30c1e)) (q (w 0x241420c83d71216 0x23f400985c70006 0x3cfc4548907002a 0xf5c51f80211b26) (w 0x4e00c88bd11f2 0x2fec2cc8b4b00b5 0x119400a81972212 0x19f42c080930012)))) (q (q (q (w 0x22f44828be101c6 0x1e041eb80030cda 0x23e400980190a76 0x8c48140099206) (w 0x99408940098012 0x2600489088027 0x560cd85d104a9 0x12a004c00911f5)) (q (w 0x6040b983f501f2 0x22f409a80070366 0x7440d487510f02 0x269462480128043) (w 0x102420384db0b92 0x3440b3833d079e 0x97a009c0110ea2 0x48402d83870362))) (q (q (w 0x8e0e0800f00fe 0x6cc01181090c05 0x74401088bd000e 0x863a8853b0352) (w 0x22f201cc1751179 0x12e2e3890b025a 0x22ea03fc0031209 0x4e00985c902ea)) (q (w 0x1604341821d02c5 0x3a243a881750366 0x59c02580130bc6 0x3c45aa81ea811f) (w 0x6cc0ae81090156 0x30c3a88175000e 0x2c46340978006 0x171c48580971176))))) (q (q (q (q (w 0x23c02580130bda 0x2e3c0802102ce 0x6400585c70145 0x2647d89030012) (w 0x2402005cba10045 0x66436e40098012 0x22009c0830416 0x4c12f4019994a)) (q (w 0x17402680d50362 0x54c04881a5001e 0x4e0638199030a 0x1ec05686f50499) (w 0x23f416b88a9185a 0x3c15d820b0026 0x6c40d280d504be 0x2440c28153009a))) (q (q (w 0x31c0cc88d900ba 0x2dc00c88ff0b9e 0x2da009c9030012 0x22f200cc0090232) (w 0x6400940218232 0x22009c9030006 0x23e2004c0130586 0x43408f401382de)) (q (w 0x2600489028033 0x5200bc365002d 0x23f41eb8a3f02f6 0x23ec47f89071216) (w 0x15fc5a78009007e 0xd9404a87430eb2 0x560048017016a 0x3ec09781a516bd)))) (q (q (q (w 0x25405a81d10032 0x5416740178e86 0x5c1b28095169e 0x5648087810012) (w 0xd9404a8b4f0c05 0x5648080150012 0x1e0400b81e31281 0x2541b28b4f12e2)) (q (w 0x25c459c800912fa 0x25f404a8365169e 0x544a9890b0012 0x2200ac0090f4e) (w 0x53a00ac0150f62 0x5e00485750a5a 0x540068119046d 0x2400b87a70006))) (q (q (w 0x5e0108014801b 0x86004817d0006 0x15fc3a180b516a2 0x4d409740238012) (w 0x1e9c2e3896a8097 0x34004802312be 0x1046c988a8801b 0xf5c23b858308a6)) (q (w 0x1d0c0c0804b11f2 0x5447d8781016a 0x3401080170012 0x1e9c0bf400d8006) (w 0x46405b8009001a 0x24044818003002a 0x9446cf890a8013 0x36001899512aa)))))) (q (q (q (q (q (w 0x4444338463001d 0x28477f88a701da 0x2cc400440158b1a 0x17841eb8068802f) (w 0x5c00485eb0aa6 0x367c00440179216 0x8e42e8e1c8043 0x8144d28cf507b6)) (q (w 0x191c00485eb12b2 0x5c01080030c36 0x22006c009001a 0xf5c07b4017979e) (w 0x242a985e112ea 0x3ff4485800d002e 0x40c08d400d8012 0x5e3458b770396))) (q (q (w 0x3600680330011 0x322465481cd0d69 0x110c24b841102be 0x13d43f988870aba) (w 0x5dc0498849102e 0x4ec2de8ebd0c2a 0x19bc30d8e5f00b2 0x9440088ffd0bd6)) (q (w 0x6c101812d170a 0x2952019c0030aa6 0x5a419f8045034a 0x11740d182110e9e) (w 0x34240cb80d10066 0x3ff42a980250406 0x24484890b0186 0x5dc3504025801a)))) (q (q (q (w 0x259410482bf0067 0x250c0688e5f0236 0x8a025c003032e 0x186c4d28cf507a6) (w 0x25ca011c5eb0cde 0x23ac2e388cf0096 0x8e00185cf0046 0x22ac49d819d00c1)) (q (w 0x251400b808d0126 0x65c0194017832e 0x295409989668067 0x82415f803300c2) (w 0x34400881d50236 0x383200bc197002e 0x23b40688211020e 0x31c08e801711be))) (q (q (w 0x5e0cb85cf0eea 0x23e42f585110199 0x5e01188bd002e 0x31c0ea8a55035d) (w 0x1d4582894d13ca 0x25542a9866f1cbe 0x14444ab40238006 0x5c46289390046)) (q (w 0x2dcc19c40178bd6 0x8e0cb85eb0412 0xe0c19c81230dd5 0x8c12f811b0272) (w 0x7540de80ff14aa 0x3440cb80c7023a 0x8c73b89768047 0x9400b894711a6))))) (q (q (q (q (w 0x256a00bc00d0012 0x3ff447f801b0146 0x3448485530406 0x1ed2006c009002e) (w 0x1e0400680178eea 0x6b2011c7b9001b 0x1c640a740259b3e 0xce04a858b0bb2)) (q (w 0x940198e5f1299 0xfc0048d9f12ae 0x253a012c023001a 0x940048d9f005e) (w 0x2aba012c023001a 0x42e2017c72d0066 0x3443a2803396e6 0x1c643aa814e8097))) (q (q (w 0x1662f58164809b 0x1641048b730675 0x162030c5eb0236 0xfc026806101a2) (w 0x23aa026c02f012a 0x23b202cc0030b9e 0x1642e788e30066 0x13455780d10e8a)) (q (w 0x25401f85eb005e 0x94011800d0012 0x9673b88fe801b 0x36011800d0715) (w 0x8e0048b311215 0xbe4ac801b12b5 0x247fe802311fd 0x7aa00bc781002e)))) (q (q (q (w 0x1ee400b403381fe 0x3fc5ac81ea809b 0x4f452d4059825e 0x4540f5406182fa) (w 0x49c030871904ea 0x4740be858b14b6 0x1a635280618006 0x162c05d80611185)) (q (w 0x242f58ccb0d4a 0x1860268017001a 0x24ec02080ef1155 0x32ac2a44041955e) (w 0x104068815106aa 0x1062c7811d0222 0x2344461804b118d 0x8407a8041119e))) (q (q (w 0xfc00485eb00c2 0x86001804d002e 0x1066cf807d1289 0x3ec07f818303d5) (w 0xc0bc80d1016a 0x173c03e88ec8097 0x17402c812480c3 0x1d140bc806100b3)) (q (w 0x840a0804101a2 0x3400485530f02 0x13400b80b5007e 0x12c49c40218006) (w 0x474034894d217a 0x255401f89570b1e 0x1ac49c40418006 0x255c2c586a50176)))))))) (q (q (q (q (q (q (q (w 0x5e402c404b807e 0x24e447080d10e8a 0x12c4a690c30b9e 0x13401089570082) (w 0x3400485530f02 0xc00b80b5007e 0x251a006c009004a 0x2bec00440178406)) (q (w 0x8600680130046 0x247fe801f12ed 0x2bec00940218042 0x1ec400680090042) (w 0x2f52004c903001a 0x72429f87090a4a 0x1162006c7c3021e 0x3a0c0a484d100e2))) (q (q (w 0x302009cc570a4e 0x22010cc571cce 0x4742a540238f52 0x962be80c70a5a) (w 0x135c004860b03cd 0xfe3ae8ca11996 0x124480815511b1 0x1061eb80090c16)) (q (w 0x232c025c1970d25 0x239a026c0c702aa 0x1f1a012c8bb004a 0x1040268025074a) (w 0x241eb87a91216 0x124c3488a728083 0x26945e284d703f6 0x1d7433e832107ae)))) (q (q (q (w 0xb740e7404d80fe 0x9453981bf00ba 0xe441d281f3045e 0x2243e381e10806) (w 0x10433e8321009a 0xf5c3d4890b0eba 0x1ba012c07f0012 0x10649f852d0ae2)) (q (w 0x10402380351195 0x242a012c009004a 0x4a456140238046 0x6040d581c51dca) (w 0x23fa020c57d032e 0x26942f180410202 0x1e52020c3d70012 0x3443a8833d079e))) (q (q (w 0x182c47c816711fe 0x940208009032e 0x1e4a012c9010046 0x10603f80231e7e) (w 0x7842f1864705ed 0x6cc19f83cf134a 0x4d40ba90d1000e 0x15f406880110ea2)) (q (w 0x8c02088f90012 0x9645e8901004a 0xc4012826d0011 0xec04d4025917a) (w 0x1d745a6860b0092 0xfc47f802907ae 0x8c03f87930012 0x8c05188f88047))))) (q (q (q (q (w 0x14c0044029804a 0x69406c805a8077 0x64045800f1142 0xfc09b8104807f) (w 0x15e43c088d90032 0x23e40e881a90012 0x661fd803b0baa 0x1fa42eb85c300d9)) (q (w 0x6345a4851d17ee 0x24f40aa88d9178e 0xc843ba80091276 0x23fa01fc07f0eba) (w 0xfe1fd803f00ce 0x1e542df80e5202d 0x24305893b15c2 0xc2e8875d0642))) (q (q (w 0xf640728a0e8083 0x23f43ca84190b7e 0x1d7419080090c16 0x1040088bf70ba2) (w 0x1fc00c803f0083 0x6601280230052 0xfe2e885bf0f11 0x2945ae87230285)) (q (w 0x15e43478ce908ca 0x11c01f8906808f 0xec47c801117ee 0xee3ae83210012) (w 0x63428e8bf72159 0x55462888d9178e 0x2449d893d00e2 0x4416d403f8eea)))) (q (q (q (w 0x1fc3ae8321007e 0x6401d8041004a 0x66014802300fe 0x2447c804701c5) (w 0x2f8400180230032 0x2200cc0030032 0x64011c8fb0f66 0xaa454740199202)) (q (w 0x440a4840900ae 0x1d3c108833b079e 0x2422012c0d10352 0x6600487af0032) (w 0x2a014c7af0011 0x7443a880070366 0x65c45e400780aa 0xee06386928017))) (q (q (w 0x24000800b11fe 0x1584762403f8032 0x101c3e381890322 0xe943ae8b4d178a) (w 0x23644858589023a 0x41eb8d8911fe 0x22020c0190012 0x10447c88ff006a)) (q (w 0xd600c80090002 0x2e45e800b007e 0x242400580311179 0x1e4c3288f228017) (w 0xc63b483d7126e 0x7c00c807f11f2 0x17d200fc01911f6 0x3c8c328845d0d16)))))) (q (q (q (q (q (w 0x80c1eb8eb3065a 0xc400c403f8aa6 0x28c01f403180fe 0x43c384403f8032) (w 0x3adc4038525213a 0x93c14184d5141e 0x945fb89070c36 0xc41fd801f0022)) (q (w 0x1fc00c875d0642 0x24240058023007e 0x242c00d8c788017 0x32201fc0190012) (w 0x1fc33e8ccb0be2 0xdb408e88f90032 0x2c01f803907f6 0x22f401d80348073))) (q (q (w 0x447f80390012 0x3201ac0190012 0x93c26a8eb7213a 0x1d7403f867d0c36) (w 0x3640588070032 0x1940a586e50039 0x340098df9159e 0x440688071086)) (q (w 0x1fc33e8c570012 0x448688bf70032 0xc403f875d0642 0xfc01a83fb003e) (w 0x108c64440018016 0x20ec3e181c90462 0x7aa004c80d1016 0x61c0ec81cf04ee)))) (q (q (q (w 0x2e001805d018e 0x648480010045 0x3600180330089 0xcda000c0290001) (w 0x1446b4013834a 0x40ed40199196 0x6200ec90b1662 0x7401e40198002)) (q (w 0x4309401f8002 0xa600083148047 0xa2018c0231211 0x448640299006) (w 0x12b428380148067 0x31c2c686950bbe 0x1ba468b401580ba 0x172c2dd8037141e))) (q (q (w 0x186c1b48cfd1936 0x5445e40358cde 0x1fc33780750512 0xd200ac0010062) (w 0x5447e4035833a 0xf8c2b490be802b 0x340401a807309ee 0xe6000866f0c36)) (q (w 0x240c45e80c70095 0xa2400f80150072 0x1fc337803100ea 0xd401340158002) (w 0x3aa40cb80eb0b1a 0x1d42e780391176 0x411340278cde 0x5401389030073))))) (q (q (q (q (w 0xc403a8289003e 0x23e4000807f0cde 0x1dc3e68036802b 0x5247338081006a) (w 0x80430d819b1936 0x406f80010cde 0x1fc00f801511f2 0x29d200ac9090062)) (q (w 0x17c07f898714aa 0x3440638067023a 0x77200fc0010352 0x6400f8859000e) (w 0x1e00083fb0352 0x584007810b1669 0x2954371815c803f 0x31c02f88bd023a))) (q (q (w 0x9e00081a901a2 0xa2442c904100e9 0x191c1fd8007004e 0x1e0008003002a) (w 0x168a018c0150146 0x1d2c0d480d107e2 0x1d2c063801e806b 0xcec58e8106803f)) (q (w 0xd408d801f041e 0xc43ba80330e96 0x18841fd80c700be 0x440d480d10c8e) (w 0x1e0018007002a 0x410400ac0750c25 0x191c003828910b2 0x3c2003c0030002)))) (q (q (q (w 0x10c51881b1066e 0x7c107833f0676 0x344063805f0236 0x7e01a874b0352) (w 0x2402003c0071211 0x1a1c2ae4031800a 0x1a2c37685e31c0a 0x8c0198007120e)) (q (w 0x2162011c90911f2 0x9e000899d004e 0x295404380130381 0x84474a8e0d117a) (w 0x40d480d1004e 0x267400f88588027 0x9400180010c42 0x8c1fd80070026))) (q (q (w 0x1c3cf8032800f 0x1e01987a311f6 0xa22009c7b90039 0xa4c4b4401d8002) (w 0xf44014401f800a 0x7ec0e1832d07aa 0x8e003867d0c36 0x28e410d82950d89)) (q (w 0x18a43478fd508c2 0x132428386db0046 0x16342ef8695095a 0x31c0b6898312c2) (w 0xc00f805d0eea 0x2200fc001000e 0xcb41ea83d1049e 0x7ec74b81c311f6))))))) (q (q (q (q (q (w 0x242400386731eca 0x2600e807f003e 0x8e47d8b95000d 0x241c761868f1ba9) (w 0x31c2ef84ad0a0e 0x23f42c6869500ba 0x1fc00f80090046 0x234a004c8bd003a)) (q (w 0x241ac40198032 0x240c019801d0026 0xcc3cf88f9016e 0x4d477f89608013) (w 0x4740ba815d001a 0x1d2c06880c700aa 0x60a009c019000e 0x69c05e40198b1a))) (q (q (w 0x46c14f8019115e 0x1c08e80c7001a 0x173c15482b511b2 0x6f41c880110816) (w 0x31c0ba800d0056 0x1c0a880d1023a 0x6477f894c8033 0x4c481801b1216)) (q (w 0x1540ae800d029a 0x31c07f8a310676 0xcc3a5801d023a 0x1c004817501a2) (w 0x4c77f89688027 0x31c08e8175001a 0x1c00e800901a2 0x1e84019879f117a)))) (q (q (q (w 0x3a4440340098066 0x66c1b48c8b0042 0x3fdc00180070232 0x3a5c22181f103f6) (w 0x315c73381171d06 0x1c08c819b14c6 0x6c05c80138006 0xc00381710232)) (q (w 0x315c870401991f2 0x1c0cd8a630026 0x1d4c0d6802e8027 0x1e8c00180070232) (w 0x6408c801b0026 0xc00380090066 0x4c55780168027 0x1400487530032))) (q (q (w 0xca009c9030066 0x4e00980178a3e 0x33f4384875f01e5 0x1c33e8e910c36) (w 0x642e58f088033 0x32c74184d1120a 0x51473381170a4e 0x66c62b80a30b76)) (q (w 0xc0b880090232 0x28c0044019800e 0x6446c40098026 0x23ec00980090b9e) (w 0x5c481801302de 0x2647f803911fa 0x1440c5872316b5 0x6840f5854b009e))))) (q (q (q (q (w 0x4440ef8bad027e 0x1c001811d018e 0xb4815845a8027 0x219c0ad876d087e) (w 0x5e001811d095a 0x1394062809f015d 0xb446e880170a1a 0x1e4031800e802f)) (q (w 0x3e0638157010a 0x10fc286886702b5 0x2fa4151809d018a 0x3c6e8801707e6) (w 0x474063818b05a2 0x2cc006400f8006 0x1c0ab808500f2 0x34c06e800a802f))) (q (q (w 0x2e003811d02b2 0x2c5d681a103d5 0x22a4009800f002e 0x241c08e8b9510ae) (w 0x31c05f88bd11b2 0x173c23b800507f6 0x240c018801b1216 0x23e40008003000e)) (q (w 0xcc28f80330012 0x22a442b80bc800b 0x102c19d82a9053e 0x41fc518814d0056) (w 0x574006811b08be 0x5d40de81bf04ea 0x3441fd80c702a2 0x11dc44480110e96)))) (q (q (w 0xc003805d02e2 0x2e3cc890b117a 0x240c005879902fd 0xcc00480050a3e) (w 0x5041fc8b2a800b 0x160028009000e 0x23fc00280b90065 0x2629d80058072)) (q (w 0x44cc867d0029 0x267c0018007000a 0x1e7c00488590002 0x66) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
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
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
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
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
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
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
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
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h11 h15 h28 h44 h46 h58 h59 h64 h79 h120 h128 h188
  have u11 := negOk (f:=f) (i:=11) (fun eq => h11 ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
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
  have u110 := (R u46 Z2329 46)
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
  have u131 := (R Z3340 u205 205)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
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
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2749861 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3506,(R u1 Z3 1),(R u1 Z3 1)⟩,Z956,Z1614,Z2425⟩,⟨⟨Z176,Z3794,Z176,Z176⟩,Z1129,(R (R Z1840 u44 44) u164 164),Z2667⟩,⟨⟨Z480,(R (R Z3971 u15 15) u79 79),Z480,Z480⟩,Z1305,(R Z2032 u56 56),(R u57 Z2925 57)⟩,⟨⟨(R Z719 u110 110),Z4126,(R Z719 u110 110),(R Z719 u110 110)⟩,(R u85 Z1475 85),Z2258,Z3211⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3603,(R u65 Z62 65),(R u65 Z62 65)⟩,Z989,Z1732,(R (R (R Z2537 u81 81) u97 97) u117 117)⟩,⟨⟨Z288,Z3866,Z288,Z288⟩,(R u85 Z1168 85),(R u37 Z1875 37),Z2688⟩,⟨⟨Z503,Z4032,Z503,Z503⟩,Z1340,(R u57 Z2067 57),(R u121 Z2941 121)⟩,⟨⟨(R Z799 u15 15),Z4167,(R Z799 u15 15),(R Z799 u15 15)⟩,Z1514,Z2276,(R u128 (R u120 Z3298 120) 128)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3649,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1029,(R Z1763 u97 97),Z2590⟩,⟨⟨Z402,Z3923,Z402,Z402⟩,Z1216,(R u101 Z1937 101),Z2797⟩,⟨⟨Z565,Z4056,Z565,Z565⟩,Z1392,(R u46 Z2135 46),(R u121 Z3027 121)⟩,⟨Z894,Z1544,(R u46 Z2336 46),Z3323⟩⟩,⟨⟨⟨Z150,Z3742,Z150,Z150⟩,Z1076,Z1797,Z2641⟩,⟨⟨Z459,Z3946,Z459,Z459⟩,(R u57 Z1242 57),(R u101 Z1986 101),Z2849⟩,⟨⟨Z616,Z4104,Z616,Z616⟩,Z1436,Z2214,(R u57 Z3117 57)⟩,⟨Z925,(R Z1576 u15 15),(R u46 Z2355 46),Z3447⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3522,(R u65 Z19 65),(R u65 Z19 65)⟩,Z967,(R (R (R Z1631 u28 28) u64 64) u160 160),(R Z2434 u79 79)⟩,⟨⟨Z182,Z3811,Z182,Z182⟩,(R u21 Z1140 21),Z1845,Z2676⟩,⟨⟨Z488,(R (R Z3978 u15 15) u79 79),Z488,Z488⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),(R u120 Z2045 120),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨Z777,Z4133,Z777,Z777⟩,(R u85 Z1488 85),Z2262,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3610,(R u65 Z66 65),(R u65 Z66 65)⟩,Z995,Z1749,Z2551⟩,⟨⟨(R Z298 u69 69),(R (R Z3897 u15 15) u79 79),(R Z298 u69 69),(R Z298 u69 69)⟩,Z1182,(R u101 Z1891 101),(R u120 Z2692 120)⟩,⟨⟨Z507,Z4038,Z507,Z507⟩,(R (R (R (R Z1364 u11 11) u28 28) u59 59) u155 155),(R u57 Z2083 57),(R u121 Z2945 121)⟩,⟨Z815,Z1518,(R u37 Z2287 37),(R u128 (R u120 Z3304 120) 128)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3665,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1038,Z1772,Z2600⟩,⟨⟨Z406,Z3929,Z406,Z406⟩,Z1220,Z1958,Z2823⟩,⟨⟨(R (R (R (R Z590 u11 11) u28 28) u44 44) u140 140),Z4063,(R (R (R (R Z590 u11 11) u28 28) u44 44) u140 140),(R (R (R (R Z590 u11 11) u28 28) u44 44) u140 140)⟩,Z1423,(R Z2165 u110 110),(R u121 Z3037 121)⟩,⟨Z899,Z1549,(R u46 Z2342 46),Z3351⟩⟩,⟨⟨⟨Z157,Z3747,Z157,Z157⟩,(R u21 Z1081 21),Z1801,Z2645⟩,⟨⟨Z465,Z3952,Z465,Z465⟩,(R u57 Z1254 57),(R u101 Z1996 101),(R u128 (R u120 Z2887 120) 128)⟩,⟨⟨Z650,Z4111,Z650,Z650⟩,Z1441,Z2219,(R u121 Z3137 121)⟩,⟨(R Z930 u81 81),Z1580,Z2387,Z3471⟩⟩⟩,⟨⟨⟨⟨Z35,Z3546,Z35,Z35⟩,Z971,Z1712,Z2444⟩,⟨⟨Z186,Z3817,Z186,Z186⟩,(R u21 Z1144 21),Z1859,(R u120 Z2680 120)⟩,⟨⟨Z495,Z4018,Z495,Z495⟩,Z1325,(R u120 Z2049 120),(R u121 Z2933 121)⟩,⟨⟨Z791,Z4140,Z791,Z791⟩,Z1500,Z2266,(R u128 Z3241 128)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3632,(R u65 Z70 65),(R u65 Z70 65)⟩,(R (R Z1013 u28 28) u148 148),Z1753,(R (R Z2563 u58 58) u178 178)⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z3908,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,Z1193,(R u37 Z1906 37),Z2771⟩,⟨⟨Z546,Z4043,Z546,Z546⟩,Z1372,(R u121 Z2100 121),(R u121 Z2977 121)⟩,⟨Z819,Z1527,(R u101 Z2316 101),(R u128 (R u120 Z3308 120) 128)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3690,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1044 21),Z1782,Z2613⟩,⟨⟨(R u65 Z434 65),Z3933,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u120 Z1224 120),(R u37 Z1969 37),(R (R Z2829 u53 53) u56 56)⟩,⟨⟨Z600,Z4069,Z600,Z600⟩,Z1428,(R Z2169 u110 110),(R u121 Z3041 121)⟩,⟨(R Z904 u17 17),Z1554,(R u46 Z2346 46),Z3382⟩⟩,⟨⟨⟨Z161,Z3756,Z161,Z161⟩,(R u85 Z1103 85),(R Z1813 u97 97),Z2650⟩,⟨⟨Z471,Z3959,Z471,Z471⟩,(R u121 Z1271 121),(R u101 Z2000 101),(R u128 (R u120 Z2894 120) 128)⟩,⟨⟨Z671,Z4115,Z671,Z671⟩,Z1447,Z2250,(R u121 Z3150 121)⟩,⟨Z936,Z1597,Z2399,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3559,(R u1 Z43 1),(R u1 Z43 1)⟩,Z982,Z1726,Z2488⟩,⟨⟨Z191,Z3823,Z191,Z191⟩,(R u85 Z1158 85),Z1868,(R u120 Z2684 120)⟩,⟨⟨Z499,Z4024,Z499,Z499⟩,Z1336,Z2055,(R u121 Z2937 121)⟩,⟨⟨Z795,Z4147,Z795,Z795⟩,Z1507,Z2270,(R u128 (R u120 Z3292 120) 128)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3639,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1021,Z1757,Z2583⟩,⟨⟨(R Z377 u136 136),Z3917,(R Z377 u136 136),(R Z377 u136 136)⟩,(R Z1206 u56 56),(R u37 Z1911 37),(R u120 Z2791 120)⟩,⟨⟨Z558,Z4050,Z558,Z558⟩,Z1388,(R Z2112 u97 97),(R u121 Z2981 121)⟩,⟨(R Z824 u79 79),Z1537,(R u46 Z2330 46),Z3318⟩⟩,⟨⟨⟨Z146,Z3697,Z146,Z146⟩,(R u85 Z1060 85),(R Z1788 u33 33),(R (R Z2619 u59 59) u179 179)⟩,⟨⟨(R u65 Z443 65),(R (R Z3940 u15 15) u79 79),(R u65 Z443 65),(R u65 Z443 65)⟩,(R u120 Z1228 120),(R u37 Z1973 37),(R u120 Z2839 120)⟩,⟨⟨Z612,Z4076,Z612,Z612⟩,Z1432,(R (R (R (R Z2193 u11 11) u44 44) u59 59) u171 171),Z3102⟩,⟨Z921,Z1562,(R u46 Z2351 46),Z3417⟩⟩,⟨⟨⟨Z172,Z3769,Z172,Z172⟩,(R u85 Z1109 85),Z1821,Z2657⟩,⟨⟨Z475,(R (R Z3965 u15 15) u79 79),Z475,Z475⟩,Z1288,Z2020,(R u128 (R u120 Z2905 120) 128)⟩,⟨⟨(R u46 Z691 46),Z4122,(R u46 Z691 46),(R u46 Z691 46)⟩,(R u21 Z1458 21),Z2254,(R u46 Z3168 46)⟩,⟨Z944,(R Z1605 u79 79),Z2409,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3517,(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z957 u17 17),Z1620,(R Z2431 u79 79)⟩,⟨⟨Z177,Z3795,Z177,Z177⟩,(R u21 Z1130 21),(R (R Z1842 u44 44) u164 164),(R Z2670 u56 56)⟩,⟨⟨Z481,(R (R Z3972 u15 15) u79 79),Z481,Z481⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),(R Z2034 u56 56),(R u57 Z2926 57)⟩,⟨⟨(R Z720 u110 110),Z4130,(R Z720 u110 110),(R Z720 u110 110)⟩,(R u85 Z1481 85),Z2259,Z3227⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3604,(R u65 Z63 65),(R u65 Z63 65)⟩,Z990,(R Z1734 u33 33),Z2541⟩,⟨⟨Z291,Z3868,Z291,Z291⟩,(R u85 Z1169 85),(R u37 Z1879 37),Z2689⟩,⟨⟨Z504,Z4033,Z504,Z504⟩,Z1341,(R u57 Z2074 57),(R u121 Z2942 121)⟩,⟨(R Z800 u15 15),Z1515,(R u46 (R u37 Z2278 37) 46),(R u128 (R u120 Z3299 120) 128)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3651,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1032,Z1765,Z2591⟩,⟨⟨Z403,Z3924,Z403,Z403⟩,(R u120 Z1217 120),(R u101 Z1938 101),Z2798⟩,⟨⟨Z576,Z4057,Z576,Z576⟩,Z1393,(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z3028 121)⟩,⟨Z896,Z1545,(R u46 Z2339 46),Z3325⟩⟩,⟨⟨⟨Z151,Z3743,Z151,Z151⟩,(R u21 Z1077 21),Z1798,Z2642⟩,⟨⟨Z460,Z3949,Z460,Z460⟩,(R u57 Z1245 57),(R u101 Z1987 101),Z2850⟩,⟨⟨Z617,Z4105,Z617,Z617⟩,Z1437,Z2215,(R u57 Z3118 57)⟩,⟨Z926,(R Z1577 u15 15),Z2382,Z3449⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3524,(R u65 Z21 65),(R u65 Z21 65)⟩,Z968,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2435⟩,⟨⟨Z183,Z3813,Z183,Z183⟩,(R u21 Z1141 21),Z1846,Z2677⟩,⟨⟨Z489,(R (R Z3979 u15 15) u79 79),Z489,Z489⟩,Z1315,Z2046,(R u121 Z2930 121)⟩,⟨⟨Z788,Z4134,Z788,Z788⟩,(R u85 Z1490 85),Z2263,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3611,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1001,Z1750,Z2557⟩,⟨⟨(R (R Z321 u5 5) u15 15),Z3902,(R (R Z321 u5 5) u15 15),(R (R Z321 u5 5) u15 15)⟩,Z1187,(R u101 Z1895 101),Z2693⟩,⟨⟨Z510,Z4039,Z510,Z510⟩,(R (R (R (R Z1365 u11 11) u28 28) u59 59) u155 155),(R Z2086 u33 33),(R u121 Z2974 121)⟩,⟨Z816,Z1519,(R u37 Z2290 37),(R u128 (R u120 Z3305 120) 128)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3666,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1039,Z1773,Z2604⟩,⟨⟨(R u1 Z414 1),Z3930,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u120 Z1221 120),(R u37 Z1959 37),Z2824⟩,⟨⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z4064,(R (R (R Z591 u28 28) u44 44) u140 140),(R (R (R Z591 u28 28) u44 44) u140 140)⟩,Z1424,(R Z2166 u110 110),(R u121 Z3038 121)⟩,⟨Z901,Z1550,(R u46 Z2343 46),Z3352⟩⟩,⟨⟨⟨Z158,Z3749,Z158,Z158⟩,(R u21 Z1083 21),Z1808,Z2646⟩,⟨⟨Z466,Z3953,Z466,Z466⟩,(R Z1256 u17 17),(R u101 Z1997 101),(R u120 Z2889 120)⟩,⟨⟨Z651,Z4112,Z651,Z651⟩,Z1442,Z2220,(R u121 Z3138 121)⟩,⟨(R Z932 u81 81),Z1584,Z2388,Z3473⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3547,(R u1 Z37 1),(R u1 Z37 1)⟩,Z972,Z1723,(R u46 Z2450 46)⟩,⟨⟨Z187,Z3818,Z187,Z187⟩,(R Z1154 u151 151),Z1865,Z2681⟩,⟨⟨Z496,Z4019,Z496,Z496⟩,Z1328,Z2050,(R u121 Z2934 121)⟩,⟨⟨Z792,Z4141,Z792,Z792⟩,Z1501,Z2267,(R u128 Z3246 128)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3633,(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R Z1014 u28 28) u148 148),Z1754,(R (R Z2565 u58 58) u178 178)⟩,⟨⟨Z353,Z3909,Z353,Z353⟩,Z1196,(R u46 (R u37 Z1907 37) 46),(R (R Z2776 u53 53) u56 56)⟩,⟨⟨Z547,Z4047,Z547,Z547⟩,Z1375,(R u121 Z2102 121),(R u121 Z2978 121)⟩,⟨Z820,Z1532,(R u101 Z2317 101),(R u128 (R u120 Z3310 120) 128)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3692,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1046 21),Z1783,(R (R Z2615 u59 59) u179 179)⟩,⟨⟨(R u65 Z437 65),Z3937,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1225,(R u37 Z1970 37),(R (R Z2830 u53 53) u56 56)⟩,⟨⟨Z606,Z4070,Z606,Z606⟩,Z1429,Z2170,Z3052⟩,⟨(R Z906 u17 17),Z1557,(R u46 Z2347 46),Z3412⟩⟩,⟨⟨⟨Z162,Z3757,Z162,Z162⟩,(R u85 Z1104 85),(R Z1814 u97 97),Z2651⟩,⟨⟨Z472,Z3960,Z472,Z472⟩,(R u121 Z1274 121),Z2009,(R u128 (R u120 Z2899 120) 128)⟩,⟨⟨(R u46 Z684 46),Z4116,(R u46 Z684 46),(R u46 Z684 46)⟩,(R u21 Z1449 21),Z2251,(R Z3155 u117 117)⟩,⟨Z941,(R Z1600 u79 79),(R Z2404 u15 15),Z3491⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3560,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z983 u81 81),Z1727,(R u57 Z2490 57)⟩,⟨⟨(R Z272 u5 5),Z3824,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u85 Z1159 85),Z1869,(R u120 Z2685 120)⟩,⟨⟨Z500,Z4025,Z500,Z500⟩,Z1337,(R u120 Z2056 120),(R u121 Z2938 121)⟩,⟨⟨Z796,Z4152,Z796,Z796⟩,Z1511,Z2271,(R u128 Z3293 128)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3641,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1023,Z1758,Z2586⟩,⟨⟨Z393,Z3918,Z393,Z393⟩,Z1213,(R u46 (R u37 Z1913 37) 46),(R u120 Z2792 120)⟩,⟨⟨(R Z559 u79 79),Z4053,(R Z559 u79 79),(R Z559 u79 79)⟩,Z1389,Z2117,(R u121 Z2982 121)⟩,⟨(R Z827 u79 79),Z1538,(R u46 Z2332 46),Z3319⟩⟩,⟨⟨⟨Z147,Z3701,Z147,Z147⟩,(R u85 Z1062 85),(R Z1789 u33 33),Z2630⟩,⟨⟨(R u65 Z447 65),Z3943,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1229,(R u37 Z1974 37),(R u120 Z2840 120)⟩,⟨⟨Z613,Z4077,Z613,Z613⟩,Z1433,(R (R (R (R Z2194 u11 11) u44 44) u59 59) u171 171),Z3105⟩,⟨Z922,Z1566,(R u46 Z2352 46),Z3418⟩⟩,⟨⟨⟨Z173,Z3773,Z173,Z173⟩,(R u85 Z1110 85),Z1822,Z2661⟩,⟨⟨Z477,(R (R Z3966 u15 15) u79 79),Z477,Z477⟩,Z1293,Z2022,(R u120 Z2908 120)⟩,⟨⟨Z698,Z4123,Z698,Z698⟩,(R u21 Z1461 21),Z2255,(R u46 Z3178 46)⟩,⟨Z945,Z1606,Z2413,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3519,(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z959 u17 17),(R (R (R Z1628 u28 28) u64 64) u160 160),(R Z2432 u79 79)⟩,⟨⟨Z178,Z3800,Z178,Z178⟩,(R u21 Z1131 21),(R (R Z1843 u44 44) u164 164),(R u120 Z2674 120)⟩,⟨⟨Z484,(R (R Z3973 u15 15) u79 79),Z484,Z484⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),(R Z2035 u56 56),(R u57 Z2927 57)⟩,⟨⟨(R Z722 u110 110),Z4131,(R Z722 u110 110),(R Z722 u110 110)⟩,(R u85 Z1482 85),Z2260,Z3231⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3608,(R u65 Z64 65),(R u65 Z64 65)⟩,Z992,(R Z1735 u33 33),Z2547⟩,⟨⟨(R Z295 u69 69),Z3871,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u85 Z1170 85),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u120 Z2690 120)⟩,⟨⟨Z505,Z4034,Z505,Z505⟩,Z1352,(R u57 Z2076 57),(R u121 Z2943 121)⟩,⟨(R Z801 u15 15),Z1516,(R u46 (R u37 Z2281 37) 46),(R u128 Z3300 128)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3661,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1036,Z1770,Z2593⟩,⟨⟨Z404,Z3925,Z404,Z404⟩,(R u120 Z1218 120),(R u101 Z1941 101),(R Z2804 u117 117)⟩,⟨⟨(R (R (R (R Z588 u11 11) u28 28) u44 44) u140 140),Z4058,(R (R (R (R Z588 u11 11) u28 28) u44 44) u140 140),(R (R (R (R Z588 u11 11) u28 28) u44 44) u140 140)⟩,Z1421,Z2147,(R u121 Z3029 121)⟩,⟨Z897,Z1546,(R u46 Z2340 46),Z3327⟩⟩,⟨⟨⟨Z155,Z3745,Z155,Z155⟩,(R u21 Z1078 21),Z1799,Z2643⟩,⟨⟨Z462,Z3950,Z462,Z462⟩,(R u57 Z1248 57),(R u101 Z1988 101),Z2851⟩,⟨⟨(R (R Z640 u5 5) u15 15),Z4106,(R (R Z640 u5 5) u15 15),(R (R Z640 u5 5) u15 15)⟩,Z1439,Z2217,(R Z3129 u53 53)⟩,⟨Z927,(R Z1578 u15 15),Z2383,Z3469⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3525,(R u65 Z25 65),(R u65 Z25 65)⟩,Z969,(R u128 Z1642 128),(R u46 Z2437 46)⟩,⟨⟨Z184,Z3814,Z184,Z184⟩,(R u21 Z1142 21),Z1853,(R u120 Z2678 120)⟩,⟨⟨Z491,(R (R Z3980 u15 15) u79 79),Z491,Z491⟩,Z1316,(R u120 Z2047 120),(R u121 Z2931 121)⟩,⟨⟨Z789,Z4138,Z789,Z789⟩,(R u85 Z1493 85),Z2264,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3612,(R u65 Z68 65),(R u65 Z68 65)⟩,(R (R Z1010 u28 28) u148 148),Z1751,Z2560⟩,⟨⟨Z332,Z3903,Z332,Z332⟩,Z1188,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2753⟩,⟨⟨Z541,Z4040,Z541,Z541⟩,(R (R (R (R Z1366 u11 11) u28 28) u59 59) u155 155),(R u121 Z2093 121),(R u121 Z2975 121)⟩,⟨Z817,Z1524,(R u37 Z2291 37),(R u128 Z3306 128)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3668,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1040,Z1774,Z2606⟩,⟨⟨(R u1 Z415 1),Z3931,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1222,(R u37 Z1960 37),Z2826⟩,⟨⟨Z596,Z4067,Z596,Z596⟩,Z1425,Z2167,(R u121 Z3039 121)⟩,⟨Z902,Z1552,(R u46 Z2344 46),Z3359⟩⟩,⟨⟨⟨Z159,Z3750,Z159,Z159⟩,(R u21 Z1084 21),Z1809,Z2647⟩,⟨⟨Z469,Z3954,Z469,Z469⟩,(R u121 Z1265 121),(R u101 Z1998 101),(R u128 (R u120 Z2890 120) 128)⟩,⟨⟨(R (R Z665 u69 69) u79 79),Z4113,(R (R Z665 u69 69) u79 79),(R (R Z665 u69 69) u79 79)⟩,Z1445,Z2221,(R u121 Z3143 121)⟩,⟨(R Z933 u81 81),Z1586,Z2390,Z3475⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3551,(R u1 Z38 1),(R u1 Z38 1)⟩,Z980,Z1724,(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨Z188,Z3820,Z188,Z188⟩,(R u85 Z1156 85),Z1866,Z2682⟩,⟨⟨Z497,Z4022,Z497,Z497⟩,Z1331,(R u120 Z2053 120),(R u121 Z2935 121)⟩,⟨⟨Z793,Z4145,Z793,Z793⟩,Z1503,Z2268,(R u128 Z3247 128)⟩⟩,⟨⟨⟨Z88,Z3635,Z88,Z88⟩,(R (R Z1015 u28 28) u148 148),Z1755,(R (R Z2567 u58 58) u178 178)⟩,⟨⟨Z373,Z3911,Z373,Z373⟩,Z1199,(R u37 Z1908 37),(R (R Z2777 u53 53) u56 56)⟩,⟨⟨Z548,Z4048,Z548,Z548⟩,Z1377,(R u121 Z2106 121),(R u121 Z2979 121)⟩,⟨Z821,Z1533,(R u101 Z2320 101),(R u128 Z3313 128)⟩⟩,⟨⟨⟨Z139,Z3694,Z139,Z139⟩,(R u21 Z1050 21),Z1785,(R (R Z2616 u59 59) u179 179)⟩,⟨⟨(R u65 Z440 65),Z3938,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u120 Z1226 120),(R u37 Z1971 37),(R u120 Z2837 120)⟩,⟨⟨Z609,Z4071,Z609,Z609⟩,Z1430,Z2181,(R u128 Z3084 128)⟩,⟨(R Z908 u17 17),Z1558,(R u46 Z2348 46),Z3413⟩⟩,⟨⟨⟨Z163,Z3765,Z163,Z163⟩,(R u85 Z1107 85),(R Z1817 u97 97),Z2655⟩,⟨⟨Z473,(R (R Z3963 u15 15) u79 79),Z473,Z473⟩,(R u121 Z1277 121),Z2011,(R u128 (R u120 Z2902 120) 128)⟩,⟨⟨(R u46 Z687 46),Z4117,(R u46 Z687 46),(R u46 Z687 46)⟩,(R u21 Z1452 21),Z2252,Z3158⟩,⟨Z942,Z1601,(R Z2406 u15 15),Z3495⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3598,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z985 u81 81),Z1728,(R (R (R Z2511 u17 17) u33 33) u53 53)⟩,⟨⟨Z284,Z3825,Z284,Z284⟩,(R u85 Z1166 85),Z1870,(R u120 Z2686 120)⟩,⟨⟨Z501,Z4026,Z501,Z501⟩,Z1338,(R u120 Z2057 120),(R u121 Z2939 121)⟩,⟨⟨Z797,Z4153,Z797,Z797⟩,Z1512,Z2272,(R u128 Z3294 128)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3644,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1025,(R Z1760 u97 97),Z2588⟩,⟨⟨Z400,(R (R Z3919 u15 15) u79 79),Z400,Z400⟩,Z1214,(R u101 Z1932 101),(R u120 Z2794 120)⟩,⟨⟨(R Z560 u79 79),Z4054,(R Z560 u79 79),(R Z560 u79 79)⟩,Z1390,(R u46 Z2122 46),Z2998⟩,⟨(R Z828 u79 79),Z1539,(R u46 Z2333 46),Z3321⟩⟩,⟨⟨⟨Z148,Z3703,Z148,Z148⟩,(R u85 Z1066 85),(R Z1791 u33 33),Z2636⟩,⟨⟨(R u65 Z450 65),Z3944,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1235,(R Z1983 u167 167),(R u120 Z2841 120)⟩,⟨⟨Z614,Z4078,Z614,Z614⟩,Z1434,(R (R (R (R Z2195 u11 11) u44 44) u59 59) u171 171),(R u57 Z3106 57)⟩,⟨Z923,Z1571,(R u46 Z2353 46),Z3420⟩⟩,⟨⟨⟨Z174,Z3774,Z174,Z174⟩,(R u85 Z1111 85),Z1825,Z2662⟩,⟨⟨Z478,(R (R Z3969 u15 15) u79 79),Z478,Z478⟩,Z1294,Z2024,(R u57 Z2923 57)⟩,⟨⟨Z711,Z4124,Z711,Z711⟩,(R u21 Z1462 21),Z2256,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z946,Z1608,Z2414,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3521,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R Z962 u17 17),(R (R (R Z1629 u28 28) u64 64) u160 160),(R Z2433 u79 79)⟩,⟨⟨Z181,Z3810,Z181,Z181⟩,(R u21 Z1133 21),(R (R Z1844 u44 44) u164 164),Z2675⟩,⟨⟨Z486,(R (R Z3974 u15 15) u79 79),Z486,Z486⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u120 Z2043 120),(R u57 Z2928 57)⟩,⟨⟨(R Z723 u110 110),Z4132,(R Z723 u110 110),(R Z723 u110 110)⟩,(R u85 Z1487 85),Z2261,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3609,(R u65 Z65 65),(R u65 Z65 65)⟩,Z993,(R Z1737 u33 33),Z2548⟩,⟨⟨(R Z296 u69 69),Z3896,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1180,(R u101 Z1889 101),(R u120 Z2691 120)⟩,⟨⟨Z506,Z4035,Z506,Z506⟩,(R (R (R Z1363 u28 28) u59 59) u155 155),(R u57 Z2080 57),(R u121 Z2944 121)⟩,⟨Z814,Z1517,(R u46 (R u37 Z2284 37) 46),(R u128 (R u120 Z3301 120) 128)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3663,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1037,Z1771,Z2594⟩,⟨⟨Z405,Z3928,Z405,Z405⟩,Z1219,(R Z1957 u110 110),Z2806⟩,⟨⟨(R (R (R (R Z589 u11 11) u28 28) u44 44) u140 140),Z4062,(R (R (R (R Z589 u11 11) u28 28) u44 44) u140 140),(R (R (R (R Z589 u11 11) u28 28) u44 44) u140 140)⟩,Z1422,(R Z2164 u110 110),(R u121 Z3036 121)⟩,⟨Z898,Z1548,(R u46 Z2341 46),Z3328⟩⟩,⟨⟨⟨Z156,Z3746,Z156,Z156⟩,(R u21 Z1080 21),Z1800,Z2644⟩,⟨⟨Z463,Z3951,Z463,Z463⟩,(R u57 Z1251 57),(R u101 Z1995 101),(R Z2858 u117 117)⟩,⟨⟨(R (R Z642 u5 5) u15 15),Z4107,(R (R Z642 u5 5) u15 15),(R (R Z642 u5 5) u15 15)⟩,Z1440,Z2218,(R u121 Z3132 121)⟩,⟨Z929,(R Z1579 u15 15),Z2385,Z3470⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3545,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,Z970,Z1653,(R u46 Z2439 46)⟩,⟨⟨Z185,Z3816,Z185,Z185⟩,(R u21 Z1143 21),Z1858,(R u120 Z2679 120)⟩,⟨⟨Z492,Z4017,Z492,Z492⟩,Z1319,Z2048,(R u121 Z2932 121)⟩,⟨⟨Z790,Z4139,Z790,Z790⟩,Z1496,Z2265,(R u128 Z3240 128)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3613,(R u65 Z69 65),(R u65 Z69 65)⟩,(R (R Z1011 u28 28) u148 148),Z1752,(R (R Z2562 u58 58) u178 178)⟩,⟨⟨Z336,Z3906,Z336,Z336⟩,Z1190,Z1905,Z2770⟩,⟨⟨Z542,Z4041,Z542,Z542⟩,Z1369,(R u121 Z2096 121),(R u121 Z2976 121)⟩,⟨Z818,Z1525,(R u101 Z2313 101),(R u128 (R u120 Z3307 120) 128)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3670,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1041,Z1775,Z2610⟩,⟨⟨(R (R Z429 u11 11) u137 137),Z3932,(R (R Z429 u11 11) u137 137),(R (R Z429 u11 11) u137 137)⟩,(R u120 Z1223 120),(R u37 Z1961 37),(R (R Z2828 u53 53) u56 56)⟩,⟨⟨Z599,Z4068,Z599,Z599⟩,Z1426,(R Z2168 u110 110),(R u121 Z3040 121)⟩,⟨Z903,Z1553,(R u46 Z2345 46),Z3372⟩⟩,⟨⟨⟨Z160,Z3752,Z160,Z160⟩,(R u21 Z1085 21),Z1811,Z2649⟩,⟨⟨Z470,Z3958,Z470,Z470⟩,(R u121 Z1268 121),(R u101 Z1999 101),(R u128 (R u120 Z2893 120) 128)⟩,⟨⟨(R (R Z670 u69 69) u79 79),Z4114,(R (R Z670 u69 69) u79 79),(R (R Z670 u69 69) u79 79)⟩,Z1446,Z2222,(R u121 Z3144 121)⟩,⟨(R Z934 u81 81),Z1592,Z2394,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3557,(R u1 Z39 1),(R u1 Z39 1)⟩,Z981,Z1725,(R Z2483 u110 110)⟩,⟨⟨Z190,Z3821,Z190,Z190⟩,(R u85 Z1157 85),Z1867,Z2683⟩,⟨⟨Z498,Z4023,Z498,Z498⟩,Z1335,(R u120 Z2054 120),(R u121 Z2936 121)⟩,⟨⟨Z794,Z4146,Z794,Z794⟩,Z1504,Z2269,Z3263⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3637,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1017,Z1756,Z2574⟩,⟨⟨(R Z376 u136 136),Z3916,(R Z376 u136 136),(R Z376 u136 136)⟩,(R Z1205 u56 56),(R u46 (R u37 Z1910 37) 46),(R u120 Z2790 120)⟩,⟨⟨Z554,Z4049,Z554,Z554⟩,Z1384,(R u121 Z2109 121),(R u121 Z2980 121)⟩,⟨Z822,Z1536,(R Z2325 u110 110),Z3317⟩⟩,⟨⟨⟨Z141,Z3696,Z141,Z141⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R Z1787 u33 33),(R (R Z2618 u59 59) u179 179)⟩,⟨⟨(R u65 Z441 65),Z3939,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u120 Z1227 120),(R u37 Z1972 37),(R u120 Z2838 120)⟩,⟨⟨Z611,Z4072,Z611,Z611⟩,Z1431,(R (R (R Z2191 u44 44) u59 59) u171 171),(R u128 Z3097 128)⟩,⟨Z920,Z1560,(R u46 Z2349 46),Z3415⟩⟩,⟨⟨⟨Z164,Z3767,Z164,Z164⟩,(R u85 Z1108 85),Z1818,Z2656⟩,⟨⟨Z474,(R (R Z3964 u15 15) u79 79),Z474,Z474⟩,(R u121 Z1280 121),Z2016,(R u128 (R u120 Z2903 120) 128)⟩,⟨⟨(R u46 Z690 46),Z4121,(R u46 Z690 46),(R u46 Z690 46)⟩,(R u21 Z1456 21),Z2253,(R u46 Z3166 46)⟩,⟨Z943,(R Z1603 u79 79),(R Z2408 u15 15),Z3496⟩⟩⟩,⟨⟨⟨⟨(R Z61 u130 130),Z3602,(R Z61 u130 130),(R Z61 u130 130)⟩,(R Z988 u81 81),Z1729,(R u121 Z2516 121)⟩,⟨⟨Z287,Z3854,Z287,Z287⟩,(R u85 Z1167 85),(R u37 Z1873 37),Z2687⟩,⟨⟨Z502,Z4027,Z502,Z502⟩,Z1339,Z2064,(R u121 Z2940 121)⟩,⟨⟨(R Z798 u15 15),Z4166,(R Z798 u15 15),(R Z798 u15 15)⟩,Z1513,Z2274,(R u128 (R u120 Z3295 120) 128)⟩⟩,⟨⟨⟨(R (R Z113 u11 11) u131 131),Z3645,(R (R Z113 u11 11) u131 131),(R (R Z113 u11 11) u131 131)⟩,Z1028,(R Z1761 u97 97),Z2589⟩,⟨⟨Z401,Z3922,Z401,Z401⟩,(R u120 Z1215 120),(R u101 Z1934 101),Z2796⟩,⟨⟨(R Z564 u79 79),Z4055,(R Z564 u79 79),(R Z564 u79 79)⟩,Z1391,(R u46 Z2124 46),(R u121 Z3026 121)⟩,⟨Z883,Z1543,(R u46 Z2335 46),Z3322⟩⟩,⟨⟨⟨Z149,Z3706,Z149,Z149⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z1796,Z2639⟩,⟨⟨Z455,Z3945,Z455,Z455⟩,(R u57 Z1239 57),(R u101 Z1985 101),(R u120 Z2842 120)⟩,⟨⟨Z615,Z4103,Z615,Z615⟩,Z1435,Z2205,(R u57 Z3112 57)⟩,⟨Z924,(R Z1574 u15 15),(R u46 Z2354 46),Z3443⟩⟩,⟨⟨⟨Z175,Z3793,Z175,Z175⟩,Z1128,(R (R Z1839 u44 44) u164 164),Z2663⟩,⟨⟨Z479,(R (R Z3970 u15 15) u79 79),Z479,Z479⟩,Z1296,Z2029,(R u57 Z2924 57)⟩,⟨⟨Z714,Z4125,Z714,Z714⟩,(R Z1470 u157 157),Z2257,(R Z3209 u110 110)⟩,⟨Z954,Z1609,Z2420,Z3505⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
