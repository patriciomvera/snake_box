import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s2569962 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 1417379) (lf 122610110881991) (lf 3522847)) (node (lf 92919001391241) (lf 1387141674136125460) (lf 69825498701903) (lf 3375457)) (node (lf 10268893319) (lf 1153027620096835744) (lf 136904835915945) (lf 16912810024)) (node (lf 53330676293657) (lf 1679437) (lf 8523833435) (lf 53330676293657))) (node (node (lf 78582687194285503361908741) (lf 15906349229) (lf 136903762043081) (lf 3211569)) (node (lf 918828892453732493) (lf 35738222026805) (lf 1144037465621479638) (lf 3539303)) (node (lf 972865490711134356) (lf 8412670172895966150788) (lf 15906676941) (lf 2031811)) (node (lf 1351843) (lf 6376005711) (lf 140754602934462) (lf 1351843))) (node (node (lf 10134560903) (lf 16040452263) (lf 6376087579) (lf 3293509)) (node (lf 1220629) (lf 4362592315) (lf 9445746396616225063072) (lf 3359103)) (node (lf 1286173) (lf 127008023109831) (lf 140203773452463) (lf 125359358771296)) (node (lf 56627600613383) (lf 53331750395921) (lf 17249018049) (lf 56627600613383))) (node (node (lf 22541666230281) (lf 97318390276241) (lf 121510733455517) (lf 3375445)) (node (lf 86321931657349) (lf 35738356260913) (lf 128108608413863) (lf 117657945423896)) (node (lf 1318945) (lf 119310502125705) (lf 1007715) (lf 2064632)) (node (lf 10920940892388331929636) (lf 6107619411) (lf 3358995) (lf 10920940892388331929636)))) (node (node (node (lf 1597573) (lf 1053944579064430754) (lf 122060287959238) (lf 3375401)) (node (lf 7379382255801213173892) (lf 12819161239) (lf 6376087639) (lf 3514795)) (node (lf 14429642887) (lf 1614019) (lf 16712016073) (lf 16912908340)) (node (lf 123705863938201) (lf 7315497029) (lf 16980484317) (lf 123705863938201))) (node (node (lf 13221568645) (lf 3288719399) (lf 119311307448473) (lf 3473717)) (node (lf 1187857) (lf 106115557187765) (lf 12986944728738600452128) (lf 3342701)) (node (lf 1946378259) (lf 56630687899719) (lf 9298226494919463764140) (lf 123158724870216)) (node (lf 55528894308389) (lf 7449731143) (lf 141304359002305) (lf 55528894308389))) (node (node (lf 11208417415) (lf 26941189333009) (lf 122060556427418) (lf 3408201)) (node (lf 46732801122323) (lf 8523358271) (lf 13134568226422340206660) (lf 3473791)) (node (lf 103914654638235) (lf 8486466157489704943750) (lf 16040960177) (lf 16913268832)) (node (lf 11745435815) (lf 15101206735) (lf 3227907) (lf 11745435815))) (node (node (lf 79790579942186610048679940) (lf 11879686289) (lf 139103322218653) (lf 3490133)) (node (lf 7822230218758660702340) (lf 11806208975238779502624) (lf 127558852591782) (lf 139648178307096)) (node (lf 6509830173) (lf 7969930299079227113608) (lf 811059) (lf 6509830173)) (node (lf 792726454291169416) (lf 1531274456545771588) (lf 3424537) (lf 792726454291169416)))) (node (node (node (lf 1335443) (lf 7315234853) (lf 122060220711062) (lf 3506473)) (node (lf 24740957921293) (lf 1360022) (lf 123710025195735) (lf 3457381)) (node (lf 1261025489527685140) (lf 55531042054213) (lf 893035) (lf 117660629778496)) (node (lf 106113677861009) (lf 15906513101) (lf 2089087) (lf 106113677861009))) (node (node (lf 13221798021) (lf 7449468967) (lf 136904298930329) (lf 3375425)) (node (lf 7674638256168252850312) (lf 106115557138605) (lf 1585320401323032608) (lf 3342703)) (node (lf 102814874558611) (lf 56630687883271) (lf 69826438094895) (lf 123159530176596)) (node (lf 55528894275589) (lf 14966972615) (lf 17249067233) (lf 55528894275589))) (node (node (lf 13745036271623) (lf 35737416605713) (lf 53332555767885) (lf 3539273)) (node (lf 46730922074117) (lf 140200686117051) (lf 1062977070777794724) (lf 116557896908816)) (node (lf 121506840682637) (lf 44535120453641) (lf 15906513073) (lf 139653278580836)) (node (lf 127004935774343) (lf 123709085556881) (lf 3326211) (lf 127004935774343))) (node (node (lf 92919001325703) (lf 7084346957107568115856) (lf 8265136760400524181660) (lf 3424599)) (node (lf 47830433718291) (lf 106115691421857) (lf 57731273498697) (lf 16912711708)) (node (lf 4362346513) (lf 8560262142083443753096) (lf 2040037) (lf 4362346513)) (node (lf 1044931881915957384) (lf 1531274456545656852) (lf 3244315) (lf 1044931881915957384)))) (node (node (node (lf 872488965) (lf 12685025453) (lf 119311441764505) (lf 3244331)) (node (lf 112710479126669) (lf 12685107355) (lf 140202833862863) (lf 3408231)) (node (lf 88520954929289) (lf 117111747322053) (lf 1958123) (lf 16644571200)) (node (lf 864779649611399312) (lf 15906611405) (lf 14093884496544365527102) (lf 864779649611399312))) (node (node (lf 1543626759) (lf 12819243183) (lf 9150593986187843240088) (lf 3522881)) (node (lf 82814444134824463330082835) (lf 139101174472861) (lf 9445746397716005191888) (lf 3449251)) (node (lf 102265051635858) (lf 127007486189767) (lf 16040911023) (lf 16913170516)) (node (lf 8412526040113757855906) (lf 1712209) (lf 17249050849) (lf 8412526040113757855906))) (node (node (lf 13745036271621) (lf 11879702697) (lf 12839352759550854397980) (lf 3293515)) (node (lf 46732801122309) (lf 17114325179) (lf 13208337187768711561254) (lf 98966247473176)) (node (lf 8117414157133615890572) (lf 12101532526851584983048) (lf 1071986469257216176) (lf 2031723)) (node (lf 1384489) (lf 15101206673) (lf 3547567) (lf 1384489))) (node (node (lf 110510650499205) (lf 29140480991253) (lf 6510338139) (lf 3359067)) (node (lf 5838659603) (lf 1153027620231151792) (lf 1621353597059530792) (lf 2031779)) (node (lf 53328528777241) (lf 1794253) (lf 2072789) (lf 53328528777241)) (node (lf 483375) (lf 1540282755446358086) (lf 3440925) (lf 483375))))) (node (node (node (node (lf 1106053) (lf 1532077) (lf 122610110881943) (lf 3211559)) (node (lf 110511187435657) (lf 1387137825643986964) (lf 6510338127) (lf 3408225)) (node (lf 118207768879239) (lf 565315) (lf 128108608430249) (lf 139649252048936)) (node (lf 53330676293649) (lf 5436448837) (lf 8523833403) (lf 53330676293649))) (node (node (lf 9463472261) (lf 15906218125) (lf 119311441666201) (lf 3375413)) (node (lf 3154255887) (lf 35738221977645) (lf 1144037465621479630) (lf 3342697)) (node (lf 972861642219094152) (lf 1630279) (lf 16980484301) (lf 2064451)) (node (lf 1368227) (lf 7449747535) (lf 141304359002361) (lf 1368227))) (node (node (lf 11208302727) (lf 16040583343) (lf 104576584825608357357961242) (lf 3227975)) (node (lf 29138736029715) (lf 69823350956091) (lf 6913040483) (lf 3383707)) (node (lf 51129237069845) (lf 127008023044231) (lf 9372022478413690945710) (lf 126458870415456)) (node (lf 56628003266567) (lf 53331750363153) (lf 3162371) (lf 56628003266567))) (node (node (lf 40133852274697) (lf 11879686313) (lf 139103053766813) (lf 3391829)) (node (lf 117108257235077) (lf 11806208975238779502624) (lf 131407143297191) (lf 123155503644696)) (node (lf 2214830105) (lf 128106595147913) (lf 1007699) (lf 17047683198)) (node (lf 10920940888539839889416) (lf 5839151123) (lf 3522835) (lf 10920940888539839889416)))) (node (node (node (lf 1204359) (lf 1417261) (lf 999917878962077846) (lf 3408169)) (node (lf 7379454317793767399558) (lf 12752044182) (lf 69825364418639) (lf 3539297)) (node (lf 963853893275631750) (lf 1630403) (lf 16712016041) (lf 139650057355316)) (node (lf 106113677893777) (lf 7315628109) (lf 16980484285) (lf 106113677893777))) (node (node (lf 11074117765) (lf 4228259887) (lf 136903762026649) (lf 3506485)) (node (lf 26939175854089) (lf 106115557187741) (lf 1585320401457348640) (lf 3244399)) (node (lf 3959660571) (lf 47833655336967) (lf 1957999) (lf 16644636744)) (node (lf 55528088969221) (lf 7449862223) (lf 17249067257) (lf 55528088969221))) (node (node (lf 13355901063) (lf 35737416622097) (lf 1810525) (lf 3424585)) (node (lf 29139004497941) (lf 8523341883) (lf 13134568226422340206628) (lf 3506559)) (node (lf 121506840682651) (lf 1646665) (lf 17248936145) (lf 139653010145376)) (node (lf 127005338443943) (lf 14027432137) (lf 3252619) (lf 127005338443943))) (node (node (lf 79791760533807327459983364) (lf 12953460905) (lf 139103053717709) (lf 3539285)) (node (lf 7822230220957885309060) (lf 1441187619047604256) (lf 1071984270166769830) (lf 98966515908636)) (node (lf 2214797329) (lf 8560226109437932765320) (lf 679987) (lf 2214797329)) (node (lf 1044931881915957412) (lf 1531274456545771540) (lf 3473689) (lf 1044931881915957412)))) (node (node (node (lf 1597587) (lf 7315365933) (lf 123709622509781) (lf 3522857)) (node (lf 42333143965709) (lf 12752044182) (lf 140202833862875) (lf 3506533)) (node (lf 1261021641035644936) (lf 55531042086981) (lf 909419) (lf 123158187999296)) (node (lf 123705863905425) (lf 14832738501) (lf 1720444884832075870) (lf 123705863905425))) (node (node (lf 7231862348606289805445) (lf 7449600047) (lf 136903761928345) (lf 3408193)) (node (lf 7674638256168252833928) (lf 139101174472885) (lf 123710025212065) (lf 3482023)) (node (lf 120407060603027) (lf 98531217785703672605851654) (lf 13503516619794991923246) (lf 125358553464916)) (node (lf 99517413531813) (lf 16040714439) (lf 17249067201) (lf 99517413531813))) (node (node (lf 22541666164743) (lf 35737416572945) (lf 53332555767837) (lf 3162443)) (node (lf 46732801155093) (lf 12953575599) (lf 1892455) (lf 16644177936)) (node (lf 8117288054694580748428) (lf 57729796874309) (lf 17248690353) (lf 16644882534)) (node (lf 15503581351) (lf 14027432081) (lf 3350935) (lf 15503581351))) (node (node (lf 110511187370119) (lf 3959857203) (lf 1826911) (lf 3473751)) (node (lf 1677910023) (lf 106115691323553) (lf 57731273498665) (lf 12886237248)) (node (lf 6509830161) (lf 647245) (lf 2040021) (lf 6509830161)) (node (lf 1044931881915941000) (lf 121510330671253) (lf 3277083) (lf 1044931881915941000)))) (node (node (node (lf 2483101701) (lf 15906250925) (lf 123709622509769) (lf 3309867)) (node (lf 112711552868493) (lf 12819325083) (lf 140202699612375) (lf 3424615)) (node (lf 119307817394325) (lf 112713432342661) (lf 1941613) (lf 16913006656)) (node (lf 1008894837687255184) (lf 8707854109071898083468) (lf 141304358756543) (lf 1008894837687255184))) (node (node (lf 2617434119) (lf 16040468655) (lf 9150593986187708924056) (lf 3547567)) (node (lf 10134659219) (lf 139100905906333) (lf 9445746397716005191840) (lf 3187075)) (node (lf 119857237680274) (lf 127008023060679) (lf 17114718415) (lf 139652204838996)) (node (lf 8412526040113556504708) (lf 53331750412361) (lf 17249050817) (lf 8412526040113556504708))) (node (node (lf 22541129293829) (lf 106114751783057) (lf 139103322218715) (lf 3342667)) (node (lf 86321931657363) (lf 17114325167) (lf 13208364209916567142438) (lf 105563317338136)) (node (lf 10551960982613844508694) (lf 12101532530700077023240) (lf 1153052362329948336) (lf 2031851)) (node (lf 22542605918217) (lf 5839167571) (lf 3383707) (lf 22542605918217))) (node (node (lf 92919001325701) (lf 33538661720085) (lf 53332690001999) (lf 3178845)) (node (lf 5838659591) (lf 1153027620231151776) (lf 16712016103) (lf 2064419)) (node (lf 53330676293661) (lf 1794255) (lf 2072757) (lf 53330676293661)) (node (lf 876591) (lf 1540282755446358038) (lf 3490077) (lf 876591))))) (node (node (node (node (lf 1204357) (lf 1532079) (lf 119311441649815) (lf 3309863)) (node (lf 110512261177481) (lf 11363464594523139899412) (lf 8523620447) (lf 3440993)) (node (lf 14429659287) (lf 581699) (lf 15638241481) (lf 123157382692916)) (node (lf 88521223381137) (lf 6241787981) (lf 17249050861) (lf 88521223381137))) (node (node (lf 10000343173) (lf 8707709976289488437388) (lf 136903762043033) (lf 3391797)) (node (lf 95667176464518) (lf 35738221977629) (lf 1144037465621446862) (lf 3178861)) (node (lf 972865490711134344) (lf 47834058006599) (lf 16980484269) (lf 2064579)) (node (lf 1351717) (lf 5436465167) (lf 17249067261) (lf 1351717))) (node (node (lf 13355786375) (lf 1450033) (lf 14967087323) (lf 3342663)) (node (lf 46730922074131) (lf 4362592303) (lf 1876069) (lf 3408255)) (node (lf 85837127663781805736280084) (lf 7896134315035445444742) (lf 16040960233) (lf 15772418144)) (node (lf 10846892702916925472774) (lf 12396576851988690042896) (lf 3187075) (lf 10846892702916925472774))) (node (node (lf 40134926016521) (lf 106114751766673) (lf 139103322218701) (lf 3424597)) (node (lf 117108525670533) (lf 1441187619047702576) (lf 130857454854342) (lf 16644243480)) (node (lf 2214830097) (lf 119311039013001) (lf 1007667) (lf 17047715966)) (node (lf 10920940892388331913224) (lf 1744981) (lf 3375385) (lf 10920940892388331913224)))) (node (node (node (lf 1335431) (lf 3288703013) (lf 122060287959190) (lf 3424553)) (node (lf 7379454317793767399556) (lf 1556646) (lf 6376054863) (lf 3375461)) (node (lf 1253401) (lf 1613893) (lf 15638012073) (lf 109964048269376)) (node (lf 123705863938193) (lf 7315496973) (lf 16980353213) (lf 123705863938193))) (node (node (lf 11074183301) (lf 3288719375) (lf 136904298930377) (lf 3522869)) (node (lf 7674566190327676371080) (lf 139101174472891) (lf 12986944728738600452128) (lf 3285391)) (node (lf 6107144219) (lf 56629748359175) (lf 69826438291535) (lf 16913072200)) (node (lf 55528894341157) (lf 14027448519) (lf 141304358969569) (lf 55528894341157))) (node (node (lf 13356032135) (lf 35737416605737) (lf 53332555817045) (lf 3457353)) (node (lf 46731190542357) (lf 8523341871) (lf 13134550210374361710628) (lf 3539327)) (node (lf 121506840682645) (lf 57729259987013) (lf 17248936113) (lf 16644866148)) (node (lf 11342766215) (lf 114912724066449) (lf 3260675) (lf 11342766215))) (node (node (lf 79791760605864921497911300) (lf 11879653521) (lf 121510330736797) (lf 3359063)) (node (lf 1237015) (lf 1441187618913386528) (lf 130857387475110) (lf 116558702215196)) (node (lf 4362346521) (lf 8560262138234951729288) (lf 1666398938913718322) (lf 4362346521)) (node (lf 8560081976655523119240) (lf 1531270608053633044) (lf 3490073) (lf 8560081976655523119240)))) (node (node (node (lf 873787397950718084) (lf 7315234829) (lf 119311441764553) (lf 3162411)) (node (lf 9887797121270329483268) (lf 1531963) (lf 123710025162959) (lf 3539301)) (node (lf 1261025489527685128) (lf 55531042021381) (lf 1007723) (lf 125357211287616)) (node (lf 123708011454617) (lf 15906480325) (lf 1720444884831944766) (lf 123708011454617))) (node (node (lf 1543577607) (lf 7449468943) (lf 9150593986187843240136) (lf 3440961)) (node (lf 1812127763) (lf 106115557073053) (lf 123710025179297) (lf 3391859)) (node (lf 120409073885339) (lf 98531217821735768159698950) (lf 17114718439) (lf 126458065109076)) (node (lf 95119098552453) (lf 16040845519) (lf 17249050873) (lf 95119098552453))) (node (node (lf 40133852209159) (lf 11215841098488869093392) (lf 51132995575837) (lf 3244363)) (node (lf 29139004465157) (lf 17114341567) (lf 13208364209916567371846) (lf 16912613392)) (node (lf 8117414157133615939732) (lf 57729796874249) (lf 1153052362330144976) (lf 16913317990)) (node (lf 15503515783) (lf 15101206729) (lf 3514795) (lf 15503515783))) (node (node (lf 84122371432581) (lf 3557187603) (lf 53332690034775) (lf 3490135)) (node (lf 5838675991) (lf 106115557105825) (lf 57731273269289) (lf 14362632278)) (node (lf 6510092321) (lf 12175328519692063703106) (lf 2039989) (lf 6510092321)) (node (lf 385069) (lf 990910679573102740) (lf 3326235) (lf 385069)))) (node (node (node (lf 4630585349) (lf 12684992677) (lf 136904298930391) (lf 3326251)) (node (lf 112710479093893) (lf 104466222637210) (lf 140202699579599) (lf 3457383)) (node (lf 720660063086346376) (lf 117111478853765) (lf 1639370194860736556) (lf 139650862661696)) (node (lf 1008911880453062800) (lf 1695823) (lf 140754603065566) (lf 1008911880453062800))) (node (node (lf 4764917767) (lf 12819226791) (lf 1794139) (lf 3178821)) (node (lf 10403111059) (lf 7084401006900703232156) (lf 9445746397716005126304) (lf 3219847)) (node (lf 119859250954395) (lf 118210990497927) (lf 17114718383) (lf 16644751446)) (node (lf 1368103) (lf 53331750412305) (lf 141304224555201) (lf 1368103))) (node (node (lf 22541666164741) (lf 12953460911) (lf 123709890977949) (lf 3178833)) (node (lf 117108257235091) (lf 1144019871287689390) (lf 13208364209366475784230) (lf 109961363914776)) (node (lf 10551960982613844508686) (lf 12101532530700077006856) (lf 1153052362061512880) (lf 2064491)) (node (lf 26940786663433) (lf 6107603027) (lf 3178761) (lf 26940786663433))) (node (node (lf 110511187370117) (lf 11363464594523139899412) (lf 69825498701911) (lf 3277149)) (node (lf 10268893331) (lf 9445602264933595480224) (lf 15638257865) (lf 2064547)) (node (lf 35736342700049) (lf 1794243) (lf 17249018073) (lf 35736342700049)) (node (lf 10994736881380318609442) (lf 1540278906820018198) (lf 3522845) (lf 10994736881380318609442))))) (node (node (node (node (lf 1335429) (lf 1532067) (lf 122609976533143) (lf 3326247)) (node (lf 110512261243017) (lf 1387141674136010772) (lf 69825364451415) (lf 3490145)) (node (lf 14429642899) (lf 680003) (lf 15638241449) (lf 16644472884)) (node (lf 106113677893785) (lf 6241755205) (lf 17249050845) (lf 106113677893785))) (node (node (lf 11074084997) (lf 1433647) (lf 136903762026697) (lf 3424565)) (node (lf 113261375774854) (lf 33538661785629) (lf 1843297) (lf 3244397)) (node (lf 972865490711117960) (lf 56630151028807) (lf 139104127393965) (lf 117661166649416)) (node (lf 29140078370853) (lf 6375989319) (lf 141304359002337) (lf 29140078370853))) (node (node (lf 11208351879) (lf 35737416622121) (lf 14967070875) (lf 3375433)) (node (lf 29139004465171) (lf 69823350956079) (lf 57731139018789) (lf 3441023)) (node (lf 85837127663781805736230924) (lf 8486430125394151096454) (lf 16040960209) (lf 16644833376)) (node (lf 10847144907794593103878) (lf 14027448521) (lf 3195139) (lf 10847144907794593103878))) (node (node (lf 40134926082057) (lf 12953460909) (lf 123709890863261) (lf 3473749)) (node (lf 7822230220957885309074) (lf 1441187619047702560) (lf 130857454854310) (lf 16912678936)) (node (lf 4362346525) (lf 8560262142083443769540) (lf 811091) (lf 4362346525)) (node (lf 128104447402149) (lf 51132995510293) (lf 3408153) (lf 128104447402149)))) (node (node (node (lf 1597575) (lf 7315267629) (lf 118761685827734) (lf 3457321)) (node (lf 15944059559941) (lf 1556630) (lf 8523604055) (lf 3391845)) (node (lf 10330320810210796666888) (lf 46734412161093) (lf 136904835670185) (lf 116561118134336)) (node (lf 123708011454621) (lf 14027432133) (lf 1153060608667254972) (lf 123708011454621))) (node (node (lf 13221666949) (lf 7449485359) (lf 123709622395033) (lf 3350935)) (node (lf 7674638247921714299016) (lf 139100906021021) (lf 1585320401457250336) (lf 3309935)) (node (lf 10404369013426366930962) (lf 56630687948871) (lf 69826438291503) (lf 139651399532616)) (node (lf 55528357404677) (lf 16040730831) (lf 141304358969537) (lf 55528357404677))) (node (node (lf 1122313) (lf 26941055115281) (lf 51133398294557) (lf 3490121)) (node (lf 29138736029701) (lf 12953575611) (lf 13134568226422339960868) (lf 105562780467216)) (node (lf 103914654638221) (lf 57729796874311) (lf 15906709713) (lf 16913301604)) (node (lf 15503532199) (lf 15101206733) (lf 3293443) (lf 15503532199))) (node (node (lf 84122371432583) (lf 12953460881) (lf 139103053652125) (lf 3408215)) (node (lf 1677910035) (lf 106115691421873) (lf 1908841) (lf 16644276252)) (node (lf 6509830169) (lf 8560262142083443769480) (lf 2072825) (lf 6509830169)) (node (lf 1044928033423917192) (lf 12544200348022960848916) (lf 3522841) (lf 1044928033423917192)))) (node (node (node (lf 1089541) (lf 11879686309) (lf 136903762043093) (lf 3195179)) (node (lf 86321394720901) (lf 12819341499) (lf 140202833862871) (lf 3359079)) (node (lf 1261025489527668744) (lf 97926681079912863791333380) (lf 1941739) (lf 126456722931776)) (node (lf 123708011454609) (lf 13758931085) (lf 1720444884026638398) (lf 123708011454609))) (node (node (lf 4764803079) (lf 11879702695) (lf 8265118743802991411352) (lf 3506497)) (node (lf 5570224147) (lf 139101174472877) (lf 123709890961569) (lf 3252619)) (node (lf 120409073868947) (lf 118211393167559) (lf 16040911055) (lf 16644735060)) (node (lf 125905424130181) (lf 8781650092566125265038) (lf 141304224751809) (lf 125905424130181))) (node (node (lf 40134925950983) (lf 106114751783081) (lf 12839366271999406604316) (lf 3260747)) (node (lf 46732801187861) (lf 140200686117039) (lf 13208364209916567371814) (lf 85772107743256)) (node (lf 8117414155484147122316) (lf 12101532530700077023300) (lf 1153052362330144944) (lf 139653412798566)) (node (lf 8486285992611741450374) (lf 14027399313) (lf 3522821) (lf 8486285992611741450374))) (node (node (lf 92918464454789) (lf 1482805) (lf 69825498701915) (lf 3539287)) (node (lf 47830433718279) (lf 141300197728433) (lf 57731139051561) (lf 2031651)) (node (lf 35736342732825) (lf 1695949) (lf 2072805) (lf 35736342732825)) (node (lf 483373) (lf 1761367) (lf 3375389) (lf 483373)))) (node (node (node (lf 4630814725) (lf 15906218149) (lf 123709622509721) (lf 3178801)) (node (lf 918828891648401540) (lf 1548349) (lf 1008928926708973774) (lf 3506535)) (node (lf 7969714099905612644488) (lf 8412670172896167502018) (lf 16980484325) (lf 2031683)) (node (lf 319523) (lf 5436465223) (lf 140754603065534) (lf 319523))) (node (node (lf 4765048839) (lf 11745419407) (lf 6241869851) (lf 3227973)) (node (lf 84672462880915) (lf 1564735) (lf 9445746397715736690848) (lf 3416479)) (node (lf 119859250946194) (lf 127007083520135) (lf 140203773452495) (lf 16913186902)) (node (lf 56628003282983) (lf 53331750395977) (lf 17249018081) (lf 56628003282983))) (node (node (lf 40133852209157) (lf 106114751766697) (lf 139103053766869) (lf 3342673)) (node (lf 117108525670547) (lf 1581121) (lf 131407277777095) (lf 116558433779736)) (node (lf 10551960982613844475918) (lf 119311039013063) (lf 1153051262549885104) (lf 2064619)) (node (lf 57727649128457) (lf 5704933395) (lf 3244301) (lf 57727649128457))) (node (node (lf 110512261111941) (lf 1387141674136125476) (lf 6510338135) (lf 3318163)) (node (lf 118207768879251) (lf 1153027620231053472) (lf 15638257833) (lf 16644374568)) (node (lf 53328528744465) (lf 1053962173398220994) (lf 140754200363224) (lf 53328528744465)) (node (lf 1433773) (lf 1540282755446259734) (lf 3359007) (lf 1433773))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xfe23b3c32907f1 0x1a123b4c32f08f6 0x1db62f4876b8d72 0x8223b7c3db07f5) (w 0x1652168c2d105ae 0x1f400a47718ac6 0x1afc347477380e6 0x1dde23f83fe8eeb)) (q (w 0x10223bcc0d30501 0x1b0c336477b893a 0x55a3bfc6470efb 0xa4a0abc3970726) (w 0x82416d859f0482 0xe5e2c782af0576 0x54c0ac8299027d 0x54e3be85e4827f))) (q (q (w 0x1b023c0c56b07f5 0xcdc20547838d86 0x3d43bb4785892a 0x15d42bd87608eef) (w 0x1e2626184d48f0f 0x1ca621984310e51 0x1ca43a3842f0e55 0x1b7421686e28e53)) (q (w 0x198236ec7290dca 0x17e2394c66d0d86 0x9f40a386270d72 0x1e2e35f863284fb) (w 0x168e2d785a30e35 0x168c3b285b70e39 0x16de36186808b47 0x1e36257871d8d82)))) (q (q (q (w 0x189a3c7c72907d9 0x16a438c46278d72 0x168e2d187610ec6 0x1e4634e86b30ce5) (w 0x13323c9c50f0afd 0x1afc33147958ace 0x19b23ccc6830f2f 0x1e6e25485b78b6e)) (q (w 0x13a23cec5b707f1 0x1a24343479f839e 0x1e2e3c586248d0f 0x19923d0c33b081d) (w 0x51c1f785f90d72 0x17e62b1859287df 0x18c2332c7990951 0x189c14347a38d86))) (q (q (w 0x15fa313c2e30c6a 0x97c10447a58a12 0xc6618c83f48f4f 0x13023d4c26b0601) (w 0x15bc38447ab87aa 0x163a3d7c5750f5b 0x17542fd47b18a3e 0x17ee2bc87368bab)) (q (w 0x1a0425747b38ade 0x186c33f86588f6b 0x1c1a3dbc1fd06ea 0xa423dcc57b0ade) (w 0x9ac17c47bb839a 0x1efe19e80148f7b 0x18723e0c2bf051d 0x103a30ec1fd0ba6))))) (q (q (q (q (w 0xb5414747c3867a 0x1f1e0e6828a8f8b 0xdba3e4c5690999 0x8221c7c36d071e) (w 0x1afc31247cb842e 0x1be439080148f9b 0x1f3e291858e8e43 0x1a2431547d188de)) (q (w 0x1f5614187d38cd2 0x10cc39e47d787da 0x109439347d98846 0x199a393c7d90e56) (w 0xfb43ecc6910d66 0x72414547db899a 0x1f7e16c82088fbb 0x19a2360c7a30d81))) (q (q (w 0xc2c3df47a38d12 0x1f8628d858e8f7f 0x16523f1c6c30d2d 0x119425c47e58b02) (w 0x1fa62b583ec8fcf 0xdfa30dc61b03f9 0x13041d884450726 0x4cc22447eb897e)) (q (w 0x97c0d981f28fdb 0x1fbe13582fe8367 0x1fc629282630abd 0x155a3f9c1a30521) (w 0x1fd628681f3043e 0x1fde08080fd0029 0x1fe6286826b03e1 0x1fee0c382b90601)))) (q (q (q (w 0x1ff60b0804f024d 0x49a3ffc0c10245 0x1fdc3b9880181c2 0x36c3b947f781fa) (w 0x1dce3fb81250242 0x19c23fbc56b0501 0xb2417546718d72 0x192a402c1751007)) (q (w 0xd6c403c6850d72 0x1adc2e44809895e 0x203600086191017 0xdd4000880b0ca9) (w 0x203e35b86549017 0x1922408c47d07f1 0x2b2409c6630d7e 0xaec10440ad8132))) (q (q (w 0x6a42664815855e 0x206638e8594902f 0x206e1648485095e 0x19d22e8c5d30ba1) (w 0x6a40f045d38d12 0x114c06b83ea8ceb 0x207e28d8554903b 0x20860d484f70999)) (q (w 0x15fa411c2cf05f5 0x1b9a200c59d0802 0x1e7425548258ade 0x1c54188870c8f3b) (w 0x20a63cc84aa904f 0x20ae140878b05cd 0x8242ae821b0aa9 0x20b6344864e8437)))))) (q (q (q (q (q (w 0x17642f7482f8c22 0xfa2418c1170bdf 0x33437548338622 0x172c2e480008dd7) (w 0xfac39488108b93 0x8dc17c45cb87b6 0x15ac1f54835847a 0x20e61dc8554906f)) (q (w 0x155c2ae83910a51 0x20ee27b83588723 0x20ea41ec4850955 0x1874358483b80ce) (w 0x18363b5860c907f 0x18b2309c5d90c25 0x20340fe45d98bb2 0x186630c81fc8c5b))) (q (q (w 0x82232ac65506e9 0x16d43b242a98552 0x15bc396476b8b56 0x21060278116901b) (w 0x1894421c6bf0bcd 0x198c3f48282908b 0x34c14148478c4a 0x1936359864c9093)) (q (w 0x34c375484b8bd6 0x213604b81588dd7 0x179a427c5650b29 0x11441f448518f2e) (w 0x17142e1800090a7 0x45c42188468b87 0x1d3c06983110352 0x5bc03385710f5e)))) (q (q (q (w 0xcec39681cf0e02 0x1ebc0d4874e8b8b 0x15bc2e248438ae2 0x1acc30745c5904a) (w 0x4422f5c5eb0c1f 0xc8c3bb485581ea 0x215e22984aa8eef 0x176c2f2816f10a9)) (q (w 0x167a2edc0d30cda 0x176c3bb485585aa 0x1714412873f0f5e 0x176e2ec88488b8b) (w 0x1dde1f588510221 0x18d42f4c6b90bd1 0x216e1ed881090b3 0x20fa2e2c56f0b89))) (q (q (w 0x165411985330586 0x2114141483f8b26 0x33c08b485d822e 0x15bc2e2873890bf) (w 0x6a427b81e28b8b 0x218e2b7873890c3 0x452432c63305cd 0x20bc430484b9096)) (q (w 0x1712417c0671076 0x114c2e545c58ae6 0x207c267483b81ae 0x216c33686c30d1a) (w 0x1d94421831109ee 0x1cfc39687010e9e 0x15bc2b8859d0e72 0x3043fe481f8afa))))) (q (q (q (q (w 0x184442384af10c2 0x1ae434486bf0d0a 0xd5c325864f0c92 0x1bc2325c4f70622) (w 0x30406b8121030a 0x1a2434984ce8c9f 0xfb42ac86690a36 0x1b140f08771048a)) (q (w 0x193c42386bf0c16 0x192c1dc83c30daa 0x210c18884f70eca 0x1c043a784730b36) (w 0xafc20687390e5a 0x414147856f0ae2 0x138419181bd084a 0x17140e787af09c6))) (q (q (w 0x19bc42d876a8b37 0x1aec352851c8c97 0xdd413f86530426 0x133c22684510ad2) (w 0x198c34783e91042 0x13dc32586bf0c4a 0x1d3c1ed88430622 0x1d7439f872d0e02)) (q (w 0x15bc2b887390e46 0x1341858345073a 0x1ebc19181cf0b36 0xec41d6881e8b37) (w 0x166c2bf8425068a 0x1384026830b0646 0xeb62e281cf09c6 0x61436a82531005)))) (q (q (q (w 0x2074378877302c2 0x19b436186310cc2 0x1dac2e0885b0e36 0x1c041ed84330346) (w 0x15fc2b787390e7e 0xc2c191833b0866 0x17142b981cf0f5e 0xeb62b983ad09c2)) (q (w 0x4822cdc6c30c11 0x21c09345c58182 0xaa2325c4330c4b 0x10c42bf42a98562) (w 0xd12327c74b0563 0x1004219859d0762 0x134327830b0afe 0x68c16c821a8c9f))) (q (q (w 0xd7c2168745047a 0x167c2ce83b1068a 0x134185857f0802 0x86e1d684e309c2) (w 0x1cec3978311105d 0x15c42b9842d0ea2 0x1c0c2ba870b0afe 0x86c374874b039e)) (q (w 0x138419181bd0c9e 0x1d2a10dc3ad09c6 0x100610d83ad0b7e 0x1a32327c61303c1) (w 0x16ac20046698d86 0xb242ca421b8436 0x132a342c48f0803 0x29a347c2830ad2))))))) (q (q (q (q (q (q (w 0x15842cc423f847e 0x123c1ff46e989aa 0x97417f47038652 0x4ac09687b68e17) (w 0x1cee35c86c68e5f 0xb760ff820305b9 0x1d1600280030215 0x103a3a5c81306b9)) (q (w 0x1e541f64751820e 0x41c39047738622 0x104425a840e8ffb 0x204e2478762896b) (w 0x207e3b7872907d5 0xaae15582b50411 0x1a6215ac2670411 0x134148482f8d7e))) (q (q (w 0x14bc3db48478096 0x159c26c48678a5a 0x21ae1ea837090d3 0x15fa436c42d0f49) (w 0x1dfc1ac486f89f6 0x21ce11e81d690e3 0x21ca43ac0430249 0x103c148828f108e)) (q (w 0x16fc2bf4873820a 0xc0416982aa90ef 0xaac411487985fe 0x21e4133825d0412) (w 0x21ee12e82a89047 0x132243ec12d0885 0x1b0c2fb47d98fb2 0x4b443e81450cf2)))) (q (q (q (w 0x1cec34d45f787c2 0x1a76359869c8e77 0x1fca331c82f0cc5 0x20be43987f3820a) (w 0x21ce1e48495097d 0xa422cdc59b0d2d 0x1386082840f09c2 0x1a5e0de80ed0521)) (q (w 0x482348c6b30d21 0x21ba012c125004a 0xbfa359c4310b7e 0xb4c15a486f846e) (w 0xad617d8301059e 0xa3243ec2cf0411 0x19a4336487f85aa 0xca418883fd099a))) (q (q (w 0x8e43e546698986 0x19b602284e88473 0x167a3e5c5350b39 0x1744000423b8476) (w 0x51c048872e8ba3 0xd72048c165028a 0xb4c385416580ca 0x22060ea82908e5f)) (q (w 0xc0417f82d30551 0x1f7e16d87de8553 0x167c441c2410519 0x130c26b488585b6) (w 0x18e631d8638910f 0x8dc14542e985d2 0x222e3ef828e9113 0x223619484c309b1))))) (q (q (q (q (w 0x223e1ea84fd06dd 0x82234dc6b90d35 0x1ae615b82ad0e5e 0x1cbe15b82ad0411) (w 0x222417f423b8476 0xf6c40f488985a6 0x180631d8600903f 0x18fa19fc33f111d)) (q (w 0x18fe18b8375101e 0xaa6154887b0569 0x203e39683110e9d 0x150a023c047047d) (w 0xc2c1a4423f8a32 0xd1e18583468693 0xc7a1a2c30b0689 0xc24190431f8612))) (q (q (w 0x146620d87848643 0x14a20ebc1a303ad 0x6840dd45178a2e 0x6e60d081b88377) (w 0x8e2294c56f1085 0x16fc43642398342 0x1476288851c8a87 0x71a0e2c19f0389)) (q (w 0xc0c18b419f833e 0xc5e1828334838f 0x14ca199c3050665 0x13c444643358a26) (w 0x1e1621087c28a67 0x1fd2381c0f50e05 0xc243f547c384c6 0x8ee17b823a8fd7)))) (q (q (q (w 0x219a17bc4890bed 0x173c00045f78a26 0x171e2e380008b9f 0x82000c5cd0001) (w 0x178405c40218bae 0x2e62f180b88b9b 0x7f22ebc61503f9 0x194c1ba41fd8c2e)) (q (w 0x178e32b83748bc3 0xdd230ac65906e9 0x19e422143758cb6 0x15b635a856c8887) (w 0x17322ffc6c30bfd 0x1b0c22145cd8d86 0x15b635f856c8887 0x17f22f6c6890bd9))) (q (q (w 0x18ec01045fd8c76 0x2e631d80b88043 0x17822ebc6bb0bad 0x1af42e345e18d76) (w 0x7f635e81fc8b8f 0x230bc6b70c85 0x1ab42f140018d5a 0x18ee33f86408bc7)) (q (w 0x18522e7c67f0b9d 0x18bc2fa46158cfe 0x181e31786068beb 0x52184c3090029) (w 0xdf400a430b8616 0x56392801486fb 0xdfa009c01306fd 0x3c1bf40098012)))))) (q (q (q (q (q (w 0x5637e8014801f 0x8ea1bfc1751035 0x13c4334423b85de 0x18be0d4868e85df) (w 0x9fa320c1a9099d 0xcfa321c1a90f92 0xa94378433f80e6 0x9d4139862c8ca7)) (q (w 0x1f343ba86428caf 0x3c00987208c87 0x1c8232cc75b0012 0x6ea32dc10101fa) (w 0xdba334c1ef042e 0x172233cc3d50a1a 0xfec1ff83e30656 0x19fe1e484b887c7))) (q (q (w 0x4a42e646898932 0xb6411c45cd84ea 0x13fc0f881ef051a 0xb5c17f468f839e) (w 0x21f211dc72f0476 0xc0417d825b04ca 0x1ab616982fe84cb 0x1ad6132872f04b6)) (q (w 0x202a11dc23b05f5 0xfc235bc3df07ba 0x21441f846bb819a 0xa0235fc1170d7b) (w 0x1b0e3e687970fd2 0x18b60df81c10c59 0x1f92392c1bd03c1 0x11e425547c988ee)))) (q (q (q (w 0x14ac239859c88f3 0x1f2438e84aa8fcb 0xfa238ec44d08ee 0x11dc25547f5889a) (w 0x112c3f0481b889a 0x11e622684789087 0x214606280ef0221 0x1e5c3c1877107d5)) (q (w 0x219e25586830d02 0x21b604b80790165 0x165243dc5a90b41 0x3cc08a487d8596) (w 0x4243fe488d80a6 0x1784352851c8ffb 0x178432e488f8a22 0x83c28e465d878a))) (q (q (w 0x224e2d2859c9123 0x168244ac5a50b41 0x5bc255489785aa 0x226e01e84d89133) (w 0x227602e80d1022d 0xeae1d383ab09a9 0x132201dc03b1135 0x4bc0ae489b8986)) (q (w 0x224430e86a8913f 0x144c2c945118a22 0x160c2ca45158a2a 0xe2c26448918586) (w 0x12bc1d185928717 0x8b444f48a18902 0x228e1e1835c913f 0xfaa452c1d30525))))) (q (q (q (q (w 0xbaa05bc0c5016e 0x17ac0f248a7858a 0x14d427545eb822e 0x22862b088a09153) (w 0x22ae149804d0821 0x1672456c6ab0669 0x4c18548af8a76 0x22ce3b681149163)) (q (w 0x22d6123824d0c35 0x22de29c81d309cd 0x201e257880706b9 0x22e619e8109081d) (w 0xb9a45dc7df0b41 0x22443db48bd8c72 0x22fe1ee83e89123 0x165a42cc859022d))) (q (q (w 0x1b042cb48c18f06 0xb2443348c385d6 0x11bc2318658918b 0x231e2f7889c88df) (w 0x165a464c2c91185 0xb442cf473b8e76 0x1d822d9c5b304ce 0xf2c32c48cb8b76)) (q (w 0x12143b248cd878e 0x216642c82ea919f 0x2234428889d0b91 0x22762d587ca911b) (w 0x11de24084770c29 0x234622980cd10cd 0x1a021eec3dd0fe9 0x75c14847f59182)))) (q (q (q (w 0x99c12e82089183 0x45c3b684ae84bb 0xcdc19e88b084cf 0x22c610f85168edb) (w 0xc6e1e6831b06e1 0xe3e1c7832106d9 0xd9a03cc0790635 0xd9a014c36f0052)) (q (w 0x1e641f5431b8642 0x102a3ccc4ab079b 0x2322469c33d0212 0x18c45148c9890a) (w 0xd5c1d384ae9147 0x92c45343a78776 0x23561918408914f 0x235e1dd8483095d))) (q (q (w 0xfa21d5c3ab095d 0x135246cc6930f46 0xeac46dc3a3073e 0x23760e4828c8757) (w 0x139a46fc49b0811 0x86e2c884e50436 0x137e26f83b3068d 0x12c1d884070689)) (q (w 0x23862e0857e880f 0x215a471c4270f49 0xf04256485782f6 0x8ee16a823a895b) (w 0x16ca35cc6b90569 0x1141a345b38a6a 0x19b6021866c91cb 0x48a290c5210abd)))))))) (q (q (q (q (q (q (q (w 0xfea473c2910086 0x1032474c4ab0b6e 0x14942c748eb820a 0x8ee2d4823a91db) (w 0x13412084e303ad 0x23be2d4859e89c7 0x15fa35cc5bb0d71 0x41420748f18b56)) (q (w 0x10341d8834691e7 0x1f9426a48f5881e 0x71a3f2c3290ece 0x1d9a31ec5c30c7a) (w 0x1df43b7486990d2 0x13941d684e691ef 0x23ee191885a91f3 0x1ca63b387291065))) (q (q (w 0x220a47ec77d07f5 0x158c47e42438486 0x220e257837f0d02 0x75a35dc3110d75) (w 0x100c14748fd8092 0x12aa201c2d50b42 0x84444748199032 0xffc3c884d491ff)) (q (w 0x16be2d785a09203 0xfb2481c3d50abd 0x65c35a49058fb2 0x241e18883f08d6b) (w 0x44225fc3d5097d 0x1ec40049098d7a 0x242e06581109003 0x12e242bc47d10ad)))) (q (q (q (w 0xfd2486c3d50836 0x12f2072c0e5063a 0x13921fac5b907b2 0x14fe29f83398672) (w 0xa0204ec09d027d 0xae42c7490f81ae 0x244e13587fa9223 0x148c18dc0290635)) (q (w 0x245648183d50836 0x1a52327c64f0d29 0xec420749178bb2 0x9b40f84919881a) (w 0x247612982ea9237 0x247e204804b0819 0xb9a10dc5350435 0x125c25c492182da))) (q (q (w 0x249624884489247 0x15fa493c33b09d5 0x1e342cb49298a16 0x26604c80b28f1b) (w 0x5ec173492b87a6 0x24be1a38408925b 0x7ba498c2bf0525 0x4044734933839e)) (q (w 0x11cc1dc84bc91cf 0x24de24783f8926b 0x24e638f856f0e45 0xdc249dc105051d) (w 0x73c1484371810e 0x24fe02288f2927b 0x10bc4a0c0870249 0x22be24c88ae9287))))) (q (q (q (q (w 0xc82099c133017d 0xe561b38029072a 0x1e9a4a2c32f10b5 0x9642ab47a784ae) (w 0x251e2c788150a72 0xfce01783f30641 0x114c40e81691051 0x136411881c49053)) (q (w 0x16ec2c741c589aa 0x3642e842318572 0x116c49249498192 0x252e3ef859e924b) (w 0x7a2485c1631215 0xa02011c02b0046 0x107c20546578cae 0x174c3b7494d820a))) (q (q (w 0xbbe1ed82ee929f 0x2166030825310b1 0x1eea270c4e1105d 0xc4426647bb8212) (w 0x734080829092a3 0x255602781f292a7 0xa740e680bd0215 0x64c058410b851a)) (q (w 0x17e41fd40b187b2 0x255e03081168bf3 0x167a4acc93f0249 0x1cec26b495b8a6a) (w 0x1fbe16a87ee8e77 0x257627383b30689 0x257e08080710239 0xa123d5c42f0f55)))) (q (q (q (w 0xa7c3f04961853e 0x1896217862492c7 0x48408e80870869 0x1bec2b786f692cb) (w 0x1bee29e872e8def 0x11624b3c087023d 0x13ec10d4459870a 0x48608281208437)) (q (w 0x157c1d7c3af047d 0x13c3ff49698aae 0x148c1e7855e8fff 0x25b621187a092d7) (w 0xfca4b7c2b90fa1 0x16944ad43f38726 0x25be2dd896e92b7 0x1a2219fc42f067d))) (q (q (w 0x31c2e646898b62 0x23d600588f48b9b 0x2322453c171114d 0x16f435a48c982ea) (w 0x21660be88588d6b 0x220a468c17911a1 0x16e448a488388fa 0x251e27f8946922b)) (q (w 0x22e04580030119 0x16073800501d5 0x236250837b0949 0x39e1b6802f071d) (w 0x3ae226845106e9 0x1f92250c4c3102d 0xa0a252c6990cde 0x1bdc31e47e58362)))))) (q (q (q (q (q (w 0x205e2d3859c8c7b 0x9a629282690abd 0x3aa4b8c7d3050d 0x1bdc41983ed1292) (w 0xa0c48b84cc92e7 0x4440a9876e92eb 0x130c19484d492ef 0x1c40e681ee89ab)) (q (w 0x3c4197880a92f3 0x202e37b876f07f2 0x14724bdc32907f9 0x159c26684c90422) (w 0x25f63ba862e8423 0x1de24bfc6450665 0xe14255477984e6 0x1bdc41f4981895e))) (q (q (w 0x24637b8090907f 0x18b22fbc6f70bed 0x1bdc2e1462d8dee 0x637b80008b87) (w 0x1ada2e3c6f70b8d 0x1bdc2e846b78dee 0x172637b85c88ba3 0x186a2e7c6f70b9d)) (q (w 0x1bdc30e461b8dee 0x186637b86188c3b 0x7f22ebc6f70bad 0x1bdc1f141fd8dee) (w 0x224637b889087c7 0x22d23dbc6f70f6d 0x1bdc44648b58dee 0x144637b8510911b)))) (q (q (q (w 0x252232bc6f70cad 0xee42af46f78dee 0x248616489209293 0x260e37284190e79) (w 0x260c20b842b0dc1 0x10ae16e81ba882f 0x1b8606d80e10e41 0x24cc03d865b0521)) (q (w 0x5d44154983839e 0x26161648485109e 0x56c0ae80390ba1 0x31e06a8143018e) (w 0x4bc0ad803902b9 0x31c22c80c90dee 0xdd42f085f50cf6 0x12ac25789810746))) (q (q (w 0x1a1c31885ff0a26 0x111425140398c6e 0xcd42e486aa818f 0x1d9c40883a90656) (w 0x197412887b681ab 0xb9c49c80388287 0x1f242ca8583130a 0x1214164859702ea)) (q (w 0x1cb41e186d48073 0xe445e86cc84a3 0x147201cc1750592 0x130c25084cb0712) (w 0x170c2ee43898352 0x227a036c06d08b3 0x173c2e4861b0be2 0x11d422687988947))))) (q (q (q (q (w 0x178623e85968a27 0x196c39080710249 0xf2c2aa467b9002 0x17441ba46ab8a46) (w 0xeec1928356913f 0x26060c582fc917b 0x23ba4c2c1a90505 0x9c0f546fb8df6)) (q (w 0x8840ac498783e2 0x3d44bb42218446 0xaf24c4c16d0447 0x1722102c1ff040a) (w 0xd0c274498b81e6 0x11d432a41d183a2 0x8bc19a447588f6 0x243e152890e88f7))) (q (q (w 0x7924c6c5691041 0x185c199498f8352 0x41414843338caa 0x256608189588c2f) (w 0x2ee09280bb024d 0x1d6e3ad856f0ebd 0x44a3afc0d30225 0x41409241138bde)) (q (w 0xa3447e828e9323 0x193e32784ca91fb 0x4724bfc5d112fd 0x12443a499381c2) (w 0x3fc06e81228093 0x38406d830a81bb 0x174243ac185023e 0xa8c30e499581f2)))) (q (q (q (w 0x265e075861d8542 0xdba3c5c78b05c9 0x9d431649998106 0x247c497499b84e6) (w 0x267618884a0925f 0x1aa434c32910d1 0x604175406b88b2 0x1df43f1886888b3)) (q (w 0x136026834690d3 0x221a13dc27b05d9 0x202a2cdc6750b36 0x26861f6899f862a) (w 0x9fa4d1c0d30d85 0xc441f649a58352 0x34c18886c2934f 0x26ae31684d89353))) (q (q (w 0x13324d6c5cf1169 0x18824d7c1ab062a 0x95402f80550b8e 0x26ce3c082829363) (w 0x26d607880f70ba1 0x186a4dbc4510961 0x24424dcc2c70586 0x19e2488c5bd08d2)) (q (w 0x25c09f4679810e 0x4fe03d8992812f 0x1e52071c0e30245 0x60c48e47958622) (w 0x26ee06c85c89327 0x16824dec47f1051 0xcc41fe49bf8b4e 0xfa24e0c9b50ba2))))))) (q (q (q (q (q (q (w 0x115a1c5c3130716 0x67a22bc5e30cfa 0x178e0f181e50452 0x78a33ec9b501d5) (w 0xa9414349c3807e 0x84c28e49c58352 0x6b41434213850e 0x16e43d549c78546)) (q (w 0x26564ca83749393 0x1d6c14881a31115 0x13f41ea83669397 0xf41978994939b) (w 0x147c282855e932b 0x273e0ea84e88a0b 0xb3c16981a30411 0x27463ad828f0522))) (q (q (w 0xa1a124c2490c31 0x21f20d3c1a70546 0x16041ba487d8b06 0x6a4109862e93a7) (w 0x27561cf84ae8427 0x1bca3d5c1890f55 0x1d6c2cf894b05aa 0x92612782488de7)) (q (w 0x924114806b03c5 0x1ae49c85c90c32 0x92617282c5033d 0x24e4316806b03c1) (w 0x786354821280d7 0x1eaa127c47f0e91 0xdc4e142e588d2 0x21ea3d5c0fb07fa)))) (q (q (q (w 0x15c1ac487b85aa 0x40400a49c38656 0xb463ad82d093af 0xe5a104c75b0411) (w 0x1d6c3f543978eb6 0xe463ad83908fd7 0xaaa40ac75b1029 0x1d6c43c42ab8eb6)) (q (w 0xaa63ad82a890f3 0x1f7a11cc75b0471 0x1d6c15a47df8eb6 0x1cbe3ad872e856b) (w 0x1a3a445c75b1115 0x1d6c004468f8eb6 0x9963ad82648013 0x4a007c75b001d))) (q (q (w 0x1d6c12e40138eb6 0x16ce3ad85b284bb 0x8ea35cc75b0d71 0x1d6c411423b8eb6) (w 0x1db63ad876c9047 0x1ad245dc75b1175 0x1d6c4a546b58eb6 0x1e9e3ad87a69297)) (q (w 0x1bea4a3c75b128d 0xc8c4e646fb8eb6 0x273600980148eb7 0x21aa05cc1290171) (w 0x12e24ecc0870a1a 0x14341ea886b07e6 0xc0412f82d087e7 0x11cc43d49db85f6))))) (q (q (q (q (w 0xb443d382fe93bb 0x16a44ed82b7055a 0xbec16787a68b53 0x1e9c35642fb8602) (w 0xab617d82ad0e5e 0x205a265c4c30995 0x1ab625e858f0a8e 0x42e445810b0411)) (q (w 0x205e004800f1399 0x186a4b3c42f12cd 0x1c124e6c2a10546 0x19e2371c6e301a6) (w 0x147c2684679885e 0x147e21789d889a3 0xfca382c4c30999 0x4a42e443f3885e))) (q (q (w 0x1b62220c4410caa 0x1b5e37586d701ae 0x48a36cc8150b1d 0x19e2217c087085e) (w 0x205435649d98646 0x169c2d082db0b4e 0x1ab608087c685b7 0x1f1e12c82630411)) (q (w 0xfb24efc2c50f6d 0xfcc21749e18dee 0x91417143f3810e 0x278e076881e885f) (w 0xbe412b825f0215 0xecc2ce410b85aa 0xece1a483b104bf 0x16842cf83b5093d)))) (q (q (q (w 0x16942928396876b 0x151c29e86d8893f 0x7cc10e858e8b3f 0x169428682630a4a) (w 0x1b9a36cc88b043b 0xc3428f49e581ea 0x27a60e6801493cf 0xbe205cc2750171)) (q (w 0x6b413f49eb8e5e 0x8841cb41ad8546 0x155a110c5a708d2 0xe5e27f853504c6) (w 0x1cba4f6c2cf0411 0xfe2444c2fb1112 0xb4c4f649d993b2 0x31406885d085a7))) (q (q (w 0x27b61198334818b 0x1dd43cb84c30715 0x27c62b0859493df 0x27ce2dc83c90979) (w 0x21c6194887107f1 0x259a4fac1870d71 0x62416d49678312 0x95c15549f788d2)) (q (w 0x61c17dc2fb10f2 0x886110888a93f3 0x27ee4bd87910a65 0x2576280895d09d1) (w 0x33637780cd0dc9 0x1e4a3d6c7ad0e0d 0xc341b549fd885a 0x3f42b7801493ff)))))) (q (q (q (q (q (w 0x1e1c3d64a018202 0x28160ba88e89407 0xf321c3c38708ad 0xf361ed885708a6) (w 0x1154189809307dd 0x215e21989408127 0x139a4a0c453103d 0x117432c4a078a72)) (q (w 0x282e02783589413 0x1302502c47f1409 0x5dc3bb4a0d87b2 0x33637286ef019a) (w 0x21da507c9ef0d05 0x284e2188a118a16 0x7ba46cc8d90999 0x1e4426a4a15837a))) (q (q (w 0xd5c29588388f23 0x236226ac32909aa 0x44c33b48398626 0x181c19181c48227) (w 0xc341dc80eb06d6 0x1a041f684af0756 0x19cc3be87970d3a 0x6bc44741c58cde)) (q (w 0x202c18a87db120a 0x11f422881c5128a 0x130c0c083db0a26 0x257400181ba835f) (w 0x69450a41c5842e 0x181e1ed82ef13f6 0x7160f781c503e1 0x7c23ecc7d907d1)))) (q (q (q (w 0x191c45e46698cd2 0x24160c683f49017 0x174c34e86cb0dd1 0x122c29683f90ce6) (w 0x63c17d46e9865e 0x135428d87d885f7 0x19843f183110986 0xf6c41986670c9a)) (q (w 0x6541ea87ea89ab 0x20ca3ecc51f0cf2 0x119c50449458f46 0x203c505860693f7) (w 0x19cc32683290e9e 0x28261ed872d12f6 0x24a2505c4330f25 0x9e42664a15886e))) (q (q (w 0x1e5c3ba856d07da 0x122c197890084f3 0x15b60e7895c8917 0x1bba480c5bf0ec1) (w 0x259e06080d712ce 0x6f40e785330ea5 0xe8c11a87b6942f 0x1134441815f0b2e)) (q (w 0x1b2c15182a108a2 0x28140ba82c90c02 0x1dbc33b85d30072 0x11f439183db01da) (w 0x1e463c887669433 0x36c50dc8470615 0x21c09180e701c2 0x17dc3c8872d0866))))) (q (q (q (q (w 0x1bc401c82a30542 0xf942298451089a 0x1d3c39186fd07b6 0x35c1e64a1d88fa) (w 0x1ca61ed8728943f 0x30407383230b95 0x1cb421980870246 0x24f43aa8a1d0e52)) (q (w 0x1d94285847d1432 0x24043a48a0307ca 0x1d842d587610e9e 0x22f43bf876e8b97) (w 0x1bdc2e480eb08ea 0x11d622880c901b2 0x3b44bb847d0ed5 0x1b9c0c08a0301a6))) (q (q (w 0x1d8448087490b96 0xc443c787669443 0x1df44d04a2387b6 0x45c2f385e50f2e) (w 0x76422881af009e 0x25dc07b83db0a26 0x60450180d308fa 0x1d54511872d0f32)) (q (w 0x1d9449e850b08fa 0x34c3a7872307b6 0x172c37381811406 0x28843b089010e92) (w 0x1d842b887610b56 0x172e15185f6835f 0x2622480c93d0ea9 0x6bc38d49a188fe)))) (q (q (q (w 0x1d4a0d7c7610b82 0x28861fc8329127a 0x1b4c40e83c30cc9 0x5840c381910dde) (w 0x1d1c36e87d88ccb 0x157a3ecc72b0dca 0x23dc3304a258796 0x12fe21684be944f)) (q (w 0x203a514c16d0221 0x1e5c1f6857113fa 0x3d40b681110bce 0x284c38d86e701a6) (w 0x1d840d78a0307b6 0x15b433681c49457 0x7162b88501039e 0x287211cc2d90471))) (q (q (w 0x11f450c87290a16 0x1cb438d8a2b0e92 0x7143aa85710e9e 0x9dc0d787611416) (w 0x202a16cc3f71406 0x11fc07d897310d2 0x3b41488797037a 0xf6c2858a09094a)) (q (w 0x1cb43918a2b0e92 0x7143aa84c3101e 0xfdc50182771416 0x6bc3b085710e9e) (w 0xb6637382d90eca 0x34c51589a10e91 0xb66501871b05b2 0xc02336c2ab13b5))))))))) (q (q (q (q (q (q (q (q (w 0x2522405c1870556 0x61c33648698a36 0xb5c12b82fe8cdb 0xd943e142578cda) (w 0x207a16bc55d0722 0x11cc15580ed0dae 0xb5444b810b051e 0x68c0f542ff87ee)) (q (w 0xd840f841a18342 0x7aa1b2c1cf0f3e 0xf1c0de855f1162 0x8fc26184d706ee) (w 0x68426282ff0eae 0xd94121852b04d6 0x19843f1810d04ee 0xb5c1ed80d307d6))) (q (q (w 0x25ea0d0c4c504d6 0x27e437842ff81ea 0x7143aa83291076 0x1cb437e827707ee) (w 0x1b9c50987491416 0x1d8416c81af1406 0x71438187548723 0x1df44fe872d07ee)) (q (w 0x203a26bc2770cc2 0x27f426b83ed0ae2 0x34c3b081af07b6 0x285226bca030722) (w 0x19b61fb83e50696 0x221c34f80f5129d 0x145c10f81eb037a 0x1d541bb83c70abe)))) (q (q (q (w 0xd942958243047e 0x1644262826b05ae 0x8fe3c9850f08fa 0x1d3a16bc16f12ed) (w 0x19b43968571047e 0xe4408684d70e92 0x8fe3b082d9035e 0x95a1c8c1950fdd)) (q (w 0x13543aa4257830e 0x282c396850b0436 0x1bf412b86f108a6 0x1d5212bc3910e92) (w 0xf6c1fb81c505fe 0x19843be89fd0e5a 0xf6c4fe880f07da 0x95c37380d304ee))) (q (q (w 0x8fc3b285710e9e 0x280c0d7876105b2 0x114c15586f085ff 0x9ac0d0824305f2) (w 0x1b9c37e82d510aa 0x1e4c2b8874f04ae 0x19b439687650a1e 0x1d3c12b82ff0e92)) (q (w 0xb6411f87650ae2 0x6863b081af1406 0x6be198832f113d 0x8fe0d085b90e8d) (w 0xf6c51187ff10e1 0x1d8a121c47d0622 0x15940d642578b4a 0x176413c86cb1122))))) (q (q (q (q (w 0x174c297852d0e32 0x114422686770cde 0x1ca43b387910b76 0x280c1ed87530986) (w 0x1cac188871f0342 0x95c11f847f09fe 0x3b430342798342 0xf6c4388243009e)) (q (w 0x1b4a121c47d0622 0x19ec44181850786 0x1c6407680fd02ea 0x1d4c39585bb127a) (w 0x11f441486ef0486 0x129c21a872b07b6 0x9e412b83e507ee 0x1b940d08a03047e))) (q (q (w 0x9e62dd87188487 0x1d3216cc5b90341 0x90c0d082ff8aee 0xe9411a88908487) (w 0x1804365815f0b2e 0x1dbc1c286770ba6 0x11f41ed8883140a 0xe1616481750e3a)) (q (w 0x1c84356842b12f1 0x259409f839181b6 0x4c40ab8320874b 0x1c842a987c706d6) (w 0x21c37c897903e6 0x114441c41318a1a 0xa2c0de873b0bee 0x16440d281bb05ba)))) (q (q (q (w 0x17da0abc4c3098a 0xc8c39d879d08a2 0x55c0f78131037a 0x21c38f83db07ca) (w 0x1c74286847d098a 0x283c25541318986 0x5c2e880eb06ea 0x1d4c374811b0262)) (q (w 0x1c7423e83db127a 0xa8414f82c902ea 0x3b41d280f901f6 0x1c7c01c82a3070a) (w 0x1d1c50f86ef0a1a 0x164426282d905be 0xf941fb8a0304ee 0x48c07083908237))) (q (q (w 0xa8c1c280ed0236 0x21c38f82770072 0x1d1c50f86ef098a 0x164416f850d1406) (w 0x46e0d0827905b2 0x118c1f488cd13fd 0x46c17f41318896 0x68412182570342)) (q (w 0xc5433e411b8dca 0x55e1ed83ed07d6 0x46c06989a1047d 0x46e0d082791406) (w 0xee41a8836f0e55 0x216c257804f0646 0x17bc3be8683022e 0x10e433586610f2e)))))) (q (q (q (q (q (w 0xf9408683f7094e 0x1be416d8812847f 0x1bbc0c4846908e6 0x684501824381ae) (w 0x1d8a12bc7470dca 0x196c247807b0d1e 0x1df44bd8753127a 0x1cac18883ed0cc2)) (q (w 0xa242d042d987b6 0xc424781ef0ec6 0x14341f9851f0cb6 0x11cc26282d9010e) (w 0x1f6c2b4828483df 0x1b9408d81ee850b 0x19620f7c2570e8e 0x204a12bc45b08ca))) (q (q (w 0x1be438c81950b52 0x1f4c14242d98dca 0x174418a81b107da 0x123407d80f906ea) (w 0x1b4c15280930912 0x5840c481930dde 0xa42049c71f07b6 0xfb433087e3142e)) (q (w 0xf6c4a1872b0622 0x1b943a3824301da 0xb640f782430126 0x1b940d08a030e8e) (w 0xa84171409388fe 0x56c055843f025e 0x1a4164817102be 0x170c00085dd0be6)))) (q (q (q (w 0x20cc1ab835d0656 0x18e430087970c9a 0x1dbc33b866f0ce6 0x1c7c0ec83db0ec6) (w 0xee406c80c90126 0x12ec36e8311097a 0x1bbc0c481a108d2 0x1d1c3728a0301ae)) (q (w 0x68437c89f70236 0x1d1c50180d70dde 0x21c43a940698dca 0x13b2055c04f127a) (w 0x17dc1ce8753068a 0x6b4295838b08ae 0x213c2cb85610b02 0x280c1fb887d0d0a))) (q (q (w 0xf6c39588330e3e 0x1524275415b8592 0x251c32d8407130e 0x7be37c893d09fe) (w 0x18943958a1702b5 0x1dd434e86cb12be 0x19cc2e985d90f2e 0x1d8c3b786770cde)) (q (w 0x35c37781890182 0x196a0adc7471406 0x1be411080fd013a 0x124c32c818908d2) (w 0x1bbc034815b0932 0x68450180c101ae 0x1a63a380930dca 0xc34188851f0e55))))) (q (q (q (q (w 0x1dbc337879707da 0x24c3a3806907b6 0x289c1f640698dca 0x1bba04ec3db0622) (w 0x88606b815b9226 0x8841f683110fb1 0x1c643b7866f0f2e 0x68450183db00d2)) (q (w 0x1a604986e50236 0x24c1ed80ab0239 0x35c37781890182 0x3b44b3872b0622) (w 0x280c372874700d2 0x19843be8a208157 0x8861ed831107da 0xfb4330877d13b1))) (q (q (w 0x90e39589e707b6 0x24c37280ed0442 0x1a605580690e8e 0x2ae01c82a30709) (w 0xa163b18a030e3e 0x1d4c29581af0f11 0x1c7c10e868f1296 0x10f41da42d98df2)) (q (w 0x4c410e82d90fbe 0x19cc3cb869d13de 0xf6c1fb876f0cde 0x32408d86f90342) (w 0x280c06b86ef01b2 0x4c634787530a1a 0x10d416cc68f0766 0x3f432d867b00f6)))) (q (q (q (w 0xfdc1f2896512be 0x30414284a70236 0xb6e50180d70dde 0x11d41ae803706ad) (w 0xf6c18888330786 0xc8416c872a8643 0x19bc33987970c9a 0x46c38f83f70ede)) (q (w 0x6143698285094e 0x46450180d70dde 0x1fc208cc10105b6 0x684286813106be) (w 0x1cac04381230236 0x19cc3cb864d0642 0x129c38f876f0cde 0xb6c0c286d30182))) (q (q (w 0x222c50180d70dde 0x46637c82850232 0xecc4a5859f06d5 0x404286868f043a) (w 0x40604386f907ee 0x1ee32d807b0d1d 0xc3404381010db1 0x1e5c04e83ed0e56)) (q (w 0x1dbc40f866f0896 0xa1408d86f907b6 0x1bba04ec1190342 0x46404e81019282) (w 0x1e5c40e815a813b 0x1c641ed876f0cde 0x46c0d08a03013a 0x27603480930dca))))))) (q (q (q (q (q (q (w 0x4bc31885ff02b9 0x17c405188a70233 0x1c742e785c90c36 0xb2407d82a30542) (w 0x5840c286d30072 0x1d8c50f86ef0e3e 0x4c64b280d90192 0x129c1fb83e50182)) (q (w 0xe920adca0301da 0xb7c26282770a1a 0x1c840388125086a 0x1bbc09f896501b6) (w 0x129c5018763143e 0x1cea092c3e507ee 0x1d4c0de84c30bee 0x114438f893d0522))) (q (q (w 0xb2415182a110ce 0x4940b085130072 0x280c1ed876302b6 0xf944b2412581da) (w 0x30407684a707ee 0xa440f38556827f 0x118c32c82250a76 0x149413187d102a2)) (q (w 0x4fc44582bb093e 0x68450180d70dde 0x494076811b0df2 0xfac3318886827f) (w 0x7c4225852b037a 0x21c286821d0f86 0xe5c3a98a230e56 0xf6c445852504c6)))) (q (q (q (w 0x3b408d81a10df2 0x1d4a092c13f024a 0x6f40e7852b110e 0x9ac3fc850d0aba) (w 0x1cac25480870772 0x1e5c33287e30d06 0x58440e84530cc2 0xf6c4fc88890dde)) (q (w 0x3b409287190df2 0x280c0498069013a 0xbfc372811b0342 0x123c4c440698342) (w 0x122424683868127 0x179c3cb83ed1312 0x3d40b681110eee 0x34c38f83db0282))) (q (q (w 0x1e7a04eca0300d2 0xc8c0d787530a06 0x1734395831507fa 0x113c4d486c30efa) (w 0x3342f385e508aa 0x1bbc15280f51216 0x43438f83db013a 0x2684501806901a6)) (q (w 0xbfc501806901a6 0x21ec3b1409d8342 0x18f2066c473091e 0xfb4028805900c6) (w 0x17bc05c8797021e 0x1dbc22a86770cde 0x3d406983db103e 0x3d4066897680a3))))) (q (q (q (q (w 0x1be40d082ad02c2 0x280c03480d30236 0xbe202cc09d0e32 0x9ac292806985a6) (w 0x112c08dc58f0173 0x1be415c8125903e 0x11fc07a810108fe 0x16d402c410181a6)) (q (w 0x15bc0d0413f8342 0x3d4514415b80b2 0x79e2db87668343 0x1f5a142c4330f49) (w 0xfaa16cc1a90622 0x1e8c40e42db8faa 0x18340f243218c56 0x163c28d86408657))) (q (q (w 0x5921afc44b07ce 0x4b422141658786 0xc4c07c81af0b02 0xb5e07a82d686df) (w 0x1dd4109438581a6 0x5fc4ab42138f9a 0xe1e2b487da82ff 0x44c3b742d985b2)) (q (w 0x6a418882d88227 0x3d4247811285b3 0x25da1c5c0670227 0x3d4247816382c6) (w 0xa3441a88fc8723 0xb5e23f82d6872f 0x58e23980f502c5 0x17643ba851b0c5d)))) (q (q (q (w 0x112c33b866f0b1e 0xe761ed881f07f6 0xa7c33b85d9050d 0xe960d4839d0ede) (w 0xece14389630c5d 0xb42190c321050d 0x14dc2ae43e78a4a 0x233429b855487e7)) (q (w 0xff623185890cb2 0x82215c6f913e9 0x25fc18a808f00b6 0x12a40c8839f0da6) (w 0xf434180f90d72 0x20ec3358797103e 0x5a406b881d08a6 0x1be41ed842b0dde))) (q (q (w 0x278a010c47f0352 0xb544ad405b88a6 0x24e4010808f8ec6 0x16437f87530dca) (w 0x15ec38344358ade 0x10d62b784350873 0x19940c384530ddd 0xf6c23f86b9087f)) (q (w 0x1b9421a84390df2 0xb9437744358ade 0x65437c86b88887 0x115e372874708ab) (w 0x15bc17f856f086a 0x21c0e781f0886b 0x24e401086ff04d6 0x1d4c372843509de)))))) (q (q (q (q (q (w 0x15bc17f856f0e56 0x155a010c56f08ae 0x16cc29a895b07ce 0x841f3c5a30ec6) (w 0x1d4c37c843509de 0x13dc3a640218ade 0xab437f84758aee 0x1be41ed847d087e)) (q (w 0x16ec2b786e508ae 0x10d4277802107ce 0x1ee42b787530df2 0xf9e1dc87f08043) (w 0x222a21ac54111dd 0x1a0c07684a907ce 0x821f3c797103e 0xdba010c56f0eb2))) (q (q (w 0x1f6c330881f062a 0x35c40e883b08a6 0x115c23e842b0dde 0x1b9449c83db0352) (w 0x130c3ac80590dfe 0xdbe2bb874d0f72 0xdbc3b182d5072d 0xdbe3ac805909a6)) (q (w 0x2522215c4f305fd 0x1e5c34184a90172 0x1be423f83db103a 0x1bbc229830102c2) (w 0xb4a180c26b0ff6 0xc0437c87070366 0x21c3ec826b05f2 0x10ac37f86e50e56)))) (q (q (q (w 0x15bc010836f09de 0xf0404841b38b76 0x5840c884a90da6 0xcbc2fe86830d72) (w 0x207441d866b0f2e 0xf6c22b847d08a6 0x35c37c86e51272 0xa2a048c2270eb2)) (q (w 0x654120874700b6 0x21ec11d86f308e6 0x84048876305a2 0x1cbc37282b7053e) (w 0xae437780d70df2 0x15bc0d982b30e0e 0x1be415a405b8b76 0x1d1c23e843e8123))) (q (q (w 0xb4a0d9c3db032a 0x6cc048423b8df2 0x26743ba84a48123 0x6ce27a83db0986) (w 0x6543a3847f087d 0x6cc17f424187b6 0x1bfa048c0910ec6 0x8412080910f52)) (q (w 0x1ee42b786e500b6 0x90411d870a8043 0xadc159872f0e0e 0x1be4372805b0042) (w 0x44a010c5bb0ade 0x16e13786d300c2 0x240c048c2d70e8d 0x44e37c82d30a4a))))) (q (q (q (q (w 0x1bba048c18f0121 0x44c17e80910722 0x34c3a984fd00b6 0x18ba02dc56f0042) (w 0x1e5c3ba83eb1086 0x16c39540918f9a 0x15bc3a9808f0ade 0x3d4247812480b7)) (q (w 0x84069856f0df2 0x44e0858762811f 0xfdc02d86ff011e 0x15bc37c8021021a) (w 0x1bac1c8405b8f72 0x23e15982b90dde 0x496010856f00b6 0x1cbc15b82d10869))) (q (q (w 0x6cc09287628367 0x15bc3a986f900b6 0xe7417f405b8b76 0x3d438380d3024b) (w 0x10ac247856f0042 0x3d409241b38ade 0x1d8c069887b08e6 0x10ac01087070366)) (q (w 0x58411141258ade 0x4962bd81248367 0x15bc37c81b30559 0x10e4247802101a6) (w 0x44c2b781250dfe 0x4341fb81250dfe 0x16ec2b786f90042 0xf54282405b80b6)))) (q (q (q (w 0x16c04780208227 0x58c43d408f8ade 0x84375808f0ec6 0x16c15982b90dde) (w 0x111c14e405b8ade 0x261c0208088811f 0x10635a893d03e2 0xb62044c845050d)) (q (w 0x34c1c5412589ee 0x15bc010805b0e0e 0x73c020874682c7 0x13c43a9826b0202) (w 0x13bc37c834b021a 0x142020c75900b2 0x58437786d3019a 0x1d1c15682fb0d6a))) (q (q (w 0x58c37f80410202 0x15bc38f86f90e0e 0x15ec2dd805b0042 0xf6c09282fe8083) (w 0x1bea028c70701a6 0x1bfc08580cd85aa 0x1be408683f700a2 0x15bc2d187630af6)) (q (w 0x86020805b0042 0x176436184c7050d 0x1c62020c6770cde 0xfca010c0210ade) (w 0x14944a54051878e 0x406069809280b7 0x42e27d84fd0e55 0xa1c31585ed0341)))))))) (q (q (q (q (q (q (q (w 0x58e01081a901a6 0x145449c89d502ad 0x1e0c3d186871022 0x25dc311862b0efa) (w 0xf6c0d480d3050e 0x24c01041b388fa 0x6ce0c081b28127 0x252c29282190aad)) (q (w 0x8210cc6f90a6a 0x90614f823b8072 0x1b4c05380830161 0x189c122825300a2) (w 0x81416480d702ce 0x1d1c172833f0dde 0x1c1c14f810b05be 0x14c446140518dca))) (q (q (w 0x173c45a89b90c36 0x3c40ab83ed062a 0xa8c150823f01ee 0x34c0d9818112ee) (w 0x11f438f875907b6 0x201411a8118814f 0x22d430d85f31192 0x1c7407d85cf0002)) (q (w 0x5d405582a30542 0x287c23e82c90072 0x163a000c0c901b2 0x1aac32c844500b6) (w 0x1f2c29a82190a7e 0x112202dc6f90b4a 0x14dc19c40b1826a 0x82404680b08233)))) (q (q (q (w 0xff432c858f0a4a 0x129c50f86ef0fa2 0x1be43dc802107ee 0x22dc08c856f0ec6) (w 0xb9408086e482af 0x4062b787b90042 0x123c186875b07f1 0x1b743be87a307da)) (q (w 0xa1c0b186230c56 0x40437780d7054a 0x841ed81570e8e 0x1cac3b187b90352) (w 0x155a080c10b0ade 0x205429c8a07046e 0x58c0288a1f0dde 0x84080829f0b16))) (q (q (w 0x6a439586f90216 0x1462b787630f72 0x1b4c04181850131 0x14ac2a688c904a6) (w 0x20c0c280ac8133 0x139c2ac804704e2 0x2c446686590132 0x46437c82df0412)) (q (w 0xdf40c2886c815b 0x196412987ed0da6 0x152c2a680991192 0xa0a04cc6f90a56) (w 0x174c2ec86cb109e 0x139419183f90cee 0xb7414981d50132 0x405580ed015a))))) (q (q (q (q (w 0xfdc45b808d0592 0x1c7c3ac82df07b6 0x1bbc23e81190352 0x1d1c05386e5143e) (w 0x161c2c2874d0ec6 0x1d3402d80510b72 0x42c2b787b90e56 0x15144a540518042)) (q (w 0x19ac2f781a080b7 0x34c0c08798811b 0x1a444e081e08133 0x19ac33382750bb2) (w 0xc4c18a83eb05b6 0xf6c0d484c30fb6 0x252a053c4f301a6 0x2b640a82bb0a7a))) (q (q (w 0x1362080c4f30995 0x1b04427410b8662 0x1c1c1c286e482af 0x3e4035416388fe) (w 0x7563ac82a30542 0x1e8c080884307d5 0xa1c314862b0d22 0xc543d5876f03aa)) (q (w 0x2443ed860b0cde 0x13cc0d4802107b6 0xe220f0c5a50986 0x754354860b0eea) (w 0x6a438f80fb0dee 0x75615180d909e6 0x184c34e810b00d5 0x7543b786770ce6)))) (q (q (q (w 0x1d6415182a10c5a 0x13cc0d480210e3e 0x78406480d90986 0xdd421e88cc83ab) (w 0x2364186831306d6 0x1da41fc80eb0646 0x130c38f875907b6 0x2a429e8270840b)) (q (w 0x236c1e285550abe 0x12a428d820b0772 0x1a041af81010712 0x1df43ba89ef0d3a) (w 0x13cc0d4866f0ce6 0x1aa432f85a50986 0x1cc44288c08153 0x3ec37b80a9040a))) (q (q (w 0x1c7c16f83db01da 0x5d427981a90e56 0x1d4c23f810d03c2 0x1ce01085a50e9a) (w 0x1a7437b81c10215 0x1cc3b786730152 0x13cc38f82df07b6 0x4340f081750986)) (q (w 0x843a6875308fe 0x1a5412282e880e7 0x82c29283890ab6 0xed429d82bf0fbe) (w 0x169427986f90cb2 0x163c24f805a8153 0x2334054405b8b4a 0x1bdc354805b08c6)))))) (q (q (q (q (q (w 0x1c7c1fb80ed01f6 0x35c37787d10df2 0x10bc2ad405b8b4a 0x19641da853b057e) (w 0x146c1dc858f08c6 0x1a041af81010952 0x19bc3be86390eea 0x1cc02d876f0cee)) (q (w 0x1bbc3e8817503aa 0x58c08681e101ae 0x6a4010872b07ee 0x1443a984f30e0e) (w 0x169423f84a70e9a 0x35c190405b8ade 0x16c14f80ad0dde 0x1d340d486f907b6))) (q (q (w 0x16e2d2856f0e0e 0x34c0d080910bcd 0x512039c02107b6 0x12e42ea84410896) (w 0x11cc246862b0f56 0x182c33783150626 0x2443ed81e1050e 0x1bbc06b82a502ce)) (q (w 0x1cc37286dd05ca 0x8438f875907b6 0x169426184f30352 0x1d8c3a3872b07aa) (w 0x1dbc4ca83f880e7 0x1b7422784b908e6 0x17b43d181a107d6 0x1634311862b0efa)))) (q (q (q (w 0x1f6c14383150626 0xa7c05686ef01ae 0x16c3a383d500e6 0x1d641ed87630b4a) (w 0x8439586f90e3e 0x130c27987070352 0x15bc3a680510ea6 0x1144337899e80b7)) (q (w 0x2443ed851301ee 0x34c0c089770132 0x13cc0d4802107b6 0x223c08040738986) (w 0xb6c314844d0d22 0xa8403582750506 0x1f6c18983150546 0x1ae27984c30352))) (q (q (w 0x1a6401d87690476 0x2441d2860b0cde 0x1cc26184f307b6 0x84000847d0042) (w 0x193a039c71f0eb2 0x9d42e7862d116a 0xa1c0d388490542 0x146c08086950bb2)) (q (w 0xc54053844b0b1e 0x19bc3d584c30fb6 0x84048860b0352 0xbda04cc4f307b6) (w 0x3e40d7844f0b02 0xa940b383a507f2 0x1b9417286ef091e 0x19bc18a83130132))))) (q (q (q (q (w 0x1d641ed80910fb6 0x6a4010872b0e3e 0x2463a384c309e6 0x34c06b84430dc9) (w 0x1cc3a380910133 0x22d42cd40738e56 0x3c42fb862d0b9e 0x144c15182a101ee)) (q (w 0x11f40c081b312ee 0x6a43ed8313062a 0x24627984c307b6 0x18bc1f5844d111d) (w 0x182c3e687970eea 0x20443b4803d00d6 0xf6c0d487db0626 0x8415184f30986))) (q (q (w 0xec13a85c280d7 0x84c34e82830d4a 0x19dc33786730bb2 0xee26184f30352) (w 0xc5401d806b0071 0xf6c0d487db0626 0x8404884f30986 0x17dc245888e8077)) (q (w 0xa1c0d3862f0542 0x19bc22685d90eea 0xec3b7881f0cee 0x841ed87db0626) (w 0x11f426184f30352 0x842dc87470002 0x189a000c71f0eb2 0x64c16486d304a6)))) (q (q (q (w 0x24c37289c902c2 0x18ac3d183eb0896 0x8439583db050e 0x9043a3829f0352) (w 0x1d4c02d800100e6 0x15bc383874d00a2 0x1cc12087470132 0x1cac383805b0002)) (q (w 0x1442b787530e9a 0x15bc37f40018aee 0x9cc4d540018002 0x6f4430403b84ea) (w 0x13ac191893680a3 0x22f44e1897280b7 0x13dc1ed882d0f46 0xc8c276406b8622))) (q (q (w 0x19d41df81bd06ae 0x173c35488b50a3a 0x193429b87ab0dee 0x198433386590efa) (w 0xd7c2c7883308c6 0x1bbc06480d90fa2 0x18441ed812501ae 0x133c28d899d0ea6)) (q (w 0xa8414f81ad09ee 0x1a4c410856904fe 0x1c7c035862b0622 0x1ce01081a90eb2) (w 0x14c406a877f1179 0x1d8c23e8593107e 0x15840d680730b4a 0x1a4c410899d0ad2))))))) (q (q (q (q (q (q (w 0x1d6403586cb0c56 0x36418884f70e3e 0xf6c01081250192 0x1d8c337805a80d7) (w 0x2b432181d30a72 0x16e437c829f102a 0x27cc1d884e480b7 0x82409a86590a6e)) (q (w 0x163c0aa8525116e 0x16e437c805b0fa2 0xc9419a405b88d2 0x160c239859907f2) (w 0x93445a83f51372 0x67c03286750da6 0x173c35886050bc6 0x19bc36289c30dee))) (q (q (w 0x89c3b1860b0c92 0xa7c40a80ad0c86 0x13dc37c871f0eb2 0x32406c83110352) (w 0x1d1c0c484690b72 0x1b9406b86ef00d6 0xf6c010812501a6 0x82414a88b480e7)) (q (w 0x13b40de81d30cea 0xfe43d583230b9e 0x1a3423986130efa 0x151432084bd0d2a) (w 0x163c28d85250a9e 0x1c7c3ac805b00e6 0xc440d484f70df2 0x16e406480d90182)))) (q (q (q (w 0x1ac3a3818908d2 0x34c37280d70dde 0x134c1ed8021024a 0xfe449a835680b7) (w 0x1a34349877d105a 0x16c3a98329133a 0x1d1c2dc84690312 0x35c37286ef00d6)) (q (w 0x13dc188812501a6 0x1c1c37f82ff07b6 0xaf2000c0010ade 0x384426405b852e) (w 0x1ce0ab882a80d7 0x1282048c5a7115d 0x16e44b5409989e6 0x2a620c80dc814f))) (q (q (w 0x44a06ac5bf097d 0x13f408c40dd8b72 0x3de18386b681e3 0x2672085c20f0a21) (w 0x1694056411389ee 0x4660ba8882815b 0xcca092c3030c7d 0x140c1b24155860a)) (q (w 0x58e18281ae82af 0x245205cc5bb0171 0xf8428940dd81ba 0x67e279859a82cf) (w 0x5f60be8063022d 0x1b9401089a10e8d 0x24c37241a78ade 0x11cc4c440938ade))))) (q (q (q (q (w 0x24c3b187df0b42 0x13bc1ea87f10df2 0x1d6401085b9013a 0x15bc3728001034e) (w 0x1d3404689a68127 0x84049872b0aee 0x2362b783db0dca 0xfb4408831502c5)) (q (w 0x1b1436387970ce2 0x24f43a985f70b2e 0x1c7c05580ed01f2 0xa8c0b382c90eb2) (w 0x1e6422880390542 0x1d8c24783db02ea 0x15bc01087070e8e 0x3b447b40938002))) (q (q (w 0xf6c4d382210cc2 0x404680930486 0xbfc2b78763091e 0x14ec23740938ade) (w 0x3e62d287c3043a 0x22ec104808f0769 0x2b444280f90fbe 0x2072047c5a50df2)) (q (w 0x23c377845307ce 0x1be41ed83f7010e 0x1d6404e84ef0e0e 0x843a3817508fe) (w 0x1694000808d0ade 0x101c45440f98126 0x1d4c49e81cf0f96 0x169407c872b09e2)))) (q (q (q (w 0x1d64010809d09de 0xbfc000856f0126 0x12c44540f98ade 0x19e434787f10692) (w 0x2442d3808707aa 0x261c11c898282c7 0x24f40e7895b0cb6 0x58c39584f10ea6)) (q (w 0x13bc37c85770e9a 0x23404e809301f2 0x15bc3ac83f70002 0x1b92046c57b0042) (w 0x1cc173409382da 0x62bd800080e7 0x133204ec04f06d5 0x18243ba878313e2))) (q (q (w 0x21c04740f98c16 0x35c377800107ee 0x15bc04680d30dca 0xfdc0768130811f) (w 0x1b943ac80c107ca 0x1d1c3b1847d01a6 0x23c055c7630156 0x1d6400080210e3e)) (q (w 0x234383872b0e8e 0x22047c57b0ade 0x1d6405541318a4e 0x24f2055c7470e3e) (w 0x1d4c06986e500f6 0x2ac2bb874d09e2 0x402c808d0042 0x10e42b7808f0eb2)))))) (q (q (q (q (w 0x154425e40218ade 0x73c32d81ef130e 0x62437c8947127a 0xbfa03dc5b908d2) (w 0x13bc03d875309e2 0x1640c486250e56 0x8406b86ef0eb2 0x34c37280c10002)) (q (w 0x15bc383856f011a 0xb242cb40018af6 0x16615280388043 0x217203dc2c900e5) (w 0x1dd41d9408d8352 0x25f2047c1a90f9a 0x91c3db40ab8f9a 0x69e00087b282c7))) (q (q (w 0x6b60d484731365 0x14042b6804b0f3d 0x117c23586588097 0xa1c10682ec835f) (w 0xea445641b38546 0x7061ff85f907c6 0x1dc20e9c0010bf5 0x7042fc83fb0466)) (q (w 0x75613d81e48383 0x7063be87830381 0xbb417382c31169 0x7be05687d083c3) (w 0x75631c861303a9 0x9fa102c7450375 0x1e2c4d2420d8ad6 0x1df43c08280841f)))) (w 0x4442f385e50f9a 0x1b4c031872a8427 0x22604481168433 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,16979255381),(2,954862087519273109),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,138548264091780),(16,1720444884026638401),(17,792726454290980997),(18,972865490711134341),(20,8560262142083443769477),(28,572010483352567861),(29,3991977687542609296293890848427492571015880708),(32,103669263303120226372460564),(35,13825794191),(36,972869339471618183),(37,9187518997882446618775),(38,1035941177416278183),(40,89466672318906876014436360),(44,572010483352510493),(45,7084410015749225414812),(52,9445602263833278513314),(53,66497856775238581711151237),(54,178283314408939000453610389508),(57,314465182133603519358027694100),(60,8560262140434175893637),(61,38386863053417298377572372),(68,18135842811238431282331656),(69,900812294652559497),(70,250079908047615781915729231880),(71,8458398706495535807934369781587988),(72,140204712927439),(73,136349642924065),(75,544759509646401568347849367685),(76,13134545706772720951337),(78,8560226109437932765193),(83,1139538264174731440),(84,968391028141875336),(85,126034501659974902867107860),(86,1148557005885292701),(88,999920078253678749),(91,12544200348019135275027),(92,9335119960524209856674),(93,972865490711109768),(98,15089819494548301324294),(99,1144037465621504206),(102,1148557006153949346),(106,1121520017173192864),(110,626467785877943291241995747504),(113,7969952790685863182469),(114,8117540287063193264261),(115,574473094970082794893888102536),(117,123314344747336099095494722),(120,15503843529),(123,32039670540121858879045636),(124,735374770567666330341938282532),(128,13134568225872583925796),(133,490934144717955118),(137,107598198429891477224464425),(140,4685909891720206098454),(141,77380587498735597725753506),(144,972895727750684820),(146,262473514794756239832910438404),(152,9335119974269313196165),(153,986374640124461203),(159,9482387620504831451221),(161,144294679032498808326202026140991415001134),(169,2810137),(170,262474119257666047147497807878),(171,1040450824424521897),(173,761166618121920597),(177,17614096554156082120668583234478899241),(178,99135754568056224505733137),(179,3579078225700204052500),(190,10330505479785952739345),(191,10330613552982870097937),(207,33249260523574189116170278),(208,1261055728781828116),(211,2072663),(214,6937346722914412156900071010648084),(215,1139547059999383758),(217,96725429056282854917668884),(220,1026919682631073957),(221,1026919682631049348),(224,8376949633909195151592244694401028),(226,9187518997882446708905),(227,11953940561512800755716),(232,1044962121572753543),(233,16980574295),(234,8782540869556344792471200375939080),(235,1035923583082487942),(240,1000352270494106844473351020576),(243,13023865238483448250441),(247,9445881522746249461917),(254,1769972931565568044),(258,68916667735239912647229591),(260,102266259734690),(262,1387154318989631524),(263,250083535267882063511752671273),(264,110025384135141628253405252),(265,232759023736076107084845989908),(268,1117002668414541833),(269,17114800359),(273,3468379745756368805908),(280,1139540462862344349),(292,792370484953813609180878397446),(295,138553498263639),(296,1135017066924613713),(299,1139547060267884750),(302,106115355779234),(303,1153061707239252167),(306,9445602263832338890897),(307,29319919473846178935898120),(308,9445872504002324045969),(316,141304224743488),(318,1866130252360779871084523250941964),(322,140754200109209),(340,1153027619626959008),(341,869298643609600157),(342,9445872482559229968544),(344,1153058409375604889),(346,1153027620096721056),(361,106115691282594),(366,139650863194285),(375,31133566489239492302766102),(381,9445746381769663594653),(383,16980574308),(388,887298196832829572),(389,896305396087570564),(395,12027736550504854511622),(396,8117540287063462060180),(397,574473094970082798742581878982),(399,1026937276964864197),(405,13023869716791220797448),(418,963883583378350214),(419,1035941177416278150),(440,70125667467947571225632921),(442,15053020595190753755202),(446,986377388634980484),(447,572024229395562561),(451,257522056684620191652565516308),(455,574473094970082794893887996036),(458,586853704731496090487578239174),(459,9445768899769209946280),(467,871608923411475773052359835680),(469,886471457437845056170932953120),(470,1121523314164293729),(471,1144045712428376238),(486,38386973832974677137661972),(494,1531277205727518788),(503,1866192158128120523177374324523020),(506,9335065933273747423377),(512,1720444884831944769),(513,1153061706903773377),(523,119311306506264),(554,1139547060267655321),(556,11806353092076257017881),(570,1139547052213608489),(571,122408425186410819356295234),(572,1585320401255964704),(573,1648378493358686257),(593,214020291254243630300654520572190951057104303491694596),(598,106389051217826614702506001),(602,1013428126947221654),(616,1139538264443093156),(623,1076488417469587590),(624,1049457474862907545),(625,131404995559591),(652,1013428127551529110),(654,200118431744044),(656,9445777926760882086064),(660,16710443045),(665,13208332683068834390054),(673,16711950537),(727,1148554809076883646),(738,972865490711134229),(739,1769950938648330244),(740,1787965337157812228),(741,21103746035594396545697033529974014005),(743,1823994134176776196),(745,3514711),(746,3514653),(747,1751958533056086060),(748,3547445),(749,15975263202941212065817),(752,14093884489946423287870),(756,3449113),(757,257506036793989633953746812936),(758,3514649),(759,3547417),(762,3350811),(763,314470321470415540720478142508),(765,16980574292),(766,3547421),(768,3547423),(775,3481897),(778,14942340130748496445506),(779,14429765785),(780,1783483730447679532),(781,1819512527466643500),(782,15089914069593136472110),(787,160950945671151468505186172948),(790,2150190453584585897409895756611588),(796,3547457),(797,3318085),(800,107598382910851808959569961),(801,126034354072493372836585513),(805,9187383865151929393300),(806,3481929),(809,1134992872366907445),(810,14610298737421724516418),(811,51177427936563469212387987540404125700),(812,136354073264332),(814,262470492148165809933201719312),(820,70126110063686956488917124),(824,3449175),(826,89464348029142593159110694),(831,9445746397716005191887),(835,3514721),(836,1148541614803321039),(840,3481957),(843,319511),(845,3449191),(846,3481959),(857,136904701649049),(858,1139534413736198289),(860,139101174251680),(861,102762421323924269040902169),(862,1265562078530797588),(863,27808430103891370167140360),(865,15384967400829514850324),(875,810733705034899477),(880,1116979029519540358),(881,8264952076524132671509),(884,38387232159450403762200638),(891,15089819494550180372486),(898,13134550211474074664996),(910,4685909893919564873760),(912,136349240836228),(914,10921224649951651635236),(915,119307279974472),(916,31133566520768538924982345),(919,1139516821281816738),(933,12581147876616525348872),(936,118761685827731),(943,10330559516384411435016),(947,12618036868861838114889),(949,17249017982),(950,65894390187793823386845316),(951,1540282755446382614),(952,1720444882952806462),(953,881516070503235676836121051156),(954,3416421),(955,27808430166941764950343700),(956,11363577188362718978073),(957,1148536666665377990),(958,3383639),(960,1540282755446104086),(961,3383679),(962,1121514518205350023),(963,181),(966,38387453493361538668937248),(967,1544781406935744532),(969,1153058408301666473),(970,107598235323379625314820132),(971,3416405),(972,29319919527918515347783700),(973,12654903335411828523040),(975,127558852591785),(976,1040450275608436886),(977,3514709),(978,140754200232137),(979,869296994543542434),(982,1474612),(983,2039860),(984,1153060608197492924),(985,2072660),(986,1855536379099480096),(987,262470492037476332793191841836),(988,2072628),(989,14429790343),(990,1153027620231151785),(991,7933005284632488460420),(992,1228863),(993,9445804932963134414984),(994,17114341526),(996,1720444883154198590),(997,140754603008222),(998,3416373),(999,1153060607593390268),(1000,1153060606586618013),(1003,25692699239112873404039188),(1005,257522057164249056065618214932),(1006,104465350074518),(1008,1153060607593250925),(1009,3383655),(1010,11363649242107861958661),(1011,77380587521269540660576461),(1012,1531270607113969684),(1013,77379554463061318557016224),(1017,14429741209),(1018,1589840494832894014),(1019,1387154318989631508),(1022,136353871487108),(1024,7969754636151019479173),(1025,1441221704109391904),(1026,1441221706257014832),(1027,257520848090832965900827885576),(1028,257520848090832965900962103304),(1029,77378373691277921869865113),(1030,16711745608),(1031,1135032463845400645),(1035,138553096519884),(1036,38387896215219308503482400),(1037,12987079838376621940768),(1038,12544222866021097578525),(1039,3468402264857574031380),(1040,107598124629397786098835497),(1041,1153027618351874205),(1042,16711352344),(1043,8412616123095850721344),(1045,19647332235247982129446932),(1047,1035946675980796057),(1048,1950076232515354632),(1049,12544240884268099321929),(1051,1531274456545517588),(1054,1585336894333091872),(1056,1261083214357930004),(1059,1630343),(1060,11363577184513824161817),(1061,1481701871268839432),(1063,1720444882952634419),(1064,1261054627055607827),(1065,12544222866021097775172),(1067,9187383865151929393302),(1068,2398355975300804935697),(1069,12618144956902162473030),(1071,10330415389651463372805),(1072,89464237222577360865640456),(1073,16711843924),(1074,1873533183275270176),(1075,314466089898014508338383159316),(1076,1153049059767722065),(1077,8560302678878136598664),(1079,9445602264932722991264),(1081,9445746394417134690464),(1082,4381493223491685054086858595696774),(1083,136904768757976),(1084,9445602257235269124253),(1087,17114341542),(1088,15503376519),(1091,13208364209916567396390),(1093,140199276593302),(1094,119996218156275477900427289),(1095,4021795574921199894572),(1097,140204713033950),(1098,140204712902846),(1100,1585320401457348633),(1101,13134568226422474448964),(1102,140204444541150),(1104,115465402853036562720612384),(1105,99135754568056224505602065),(1106,127006345126038),(1107,175926222905361),(1109,999917327528149127),(1113,1589788262325731336),(1114,14905446628855839596585),(1115,15571148975),(1116,118761685852295),(1117,1153061707238965410),(1118,99135754568063921825587268),(1119,1531274456948449348),(1121,38387453479834795660148768),(1122,314466089898014508338584485908),(1123,15975263196342934249477),(1124,572017632325673008),(1125,17249009857),(1126,136354073288905),(1127,139654888955999),(1128,38386973864499874327928857),(1129,999917878962102407),(1130,122060287959111),(1131,1585320400450560032),(1134,12752117929),(1135,1148538315999994054),(1136,136904768684225),(1137,140754200207561),(1138,1035941177416278153),(1139,118757524668551),(1140,29319919527919614859411478),(1141,122060287959193),(1142,1153060607593250989),(1144,140204444549336),(1145,118761685827737),(1146,8486475169636828758163),(1148,1121527164670107745),(1149,12618469232568678670421),(1151,4021795574921199894565),(1152,138549807726694),(1153,9445795942809799827632),(1154,9335065933273747398801),(1155,12544240884268099248148),(1156,27808430103891370167156756),(1158,9445746397716005183689),(1159,11363577191111095369757),(1160,1139540463197888669),(1163,2924853),(1164,118761685901462),(1165,1044928033423761544),(1166,11806208975237504303121),(1167,122060287959175),(1168,1441221704109490201),(1169,77380661308244735987212496),(1170,1139534415481462938),(1171,8781695141207319584934),(1172,140754200232105),(1173,7563957791726800871560),(1174,11806353092076257116189),(1175,8486502191785355886792),(1176,11141300287),(1177,1044962118485704840),(1180,67),(1181,14429962393),(1182,15503532182),(1183,972895727280791687),(1184,29319919505400513654079508),(1186,15827761329388399509577),(1190,1013431976379072665),(1192,107598235323386772274618404),(1193,11342651527),(1194,1044931881915940873),(1196,972895727750684807),(1198,75264155630653002701127814),(1200,11364045558875070693396),(1204,77380624464302782478155950),(1206,1040449724912705686),(1207,139101979811997),(1208,1535760461839237140),(1210,257522057164172478927826354196),(1211,28412966877236173258014740),(1213,12618036865013211799574),(1216,77378373754336014173970577),(1218,11363649242107862130708),(1219,1044931881915957381),(1221,14647012045846229434372),(1222,107598124516805045628854313),(1223,89464348029142593159110664),(1224,972895727750684808),(1225,11806353092076256960529),(1227,17614238568164229386743457245607403566),(1228,70125667467947571359719569),(1229,2150190453584401461496005454520324),(1232,3579060210200840708116),(1233,15384967400829514850329),(1235,12544240880419607224340),(1236,126034243319974085320417305),(1238,2150098845719447346883892655210500),(1239,107598235323386772274356229),(1240,12130544221903226470881691335905116169),(1242,15089828501747556081668),(1243,12986944723789992796192),(1245,119989023840511190087385094),(1246,3579060210201981788189),(1247,1148557008301703358),(1250,93091014645392451370721300),(1251,11363649248705133256724),(1253,17114169494),(1254,14905446628856040955950),(1255,127558852591751),(1256,12953419926),(1257,123315119627687931564097602),(1259,1134991228871524484),(1262,140204712665183),(1263,2150158270771006118245676999983148),(1264,1012737713966424133435226759174),(1266,138548666359831),(1268,1135000026038288516),(1269,77380587377136757714043042),(1270,1648378493358686271),(1271,126034354081518715711144013),(1277,1117016417478754461),(1278,1153058408905646249),(1280,136899466551428),(1281,52),(1282,3579082729299630366742),(1283,127558852403366),(1286,9445746396616224669841),(1288,136904298922153),(1293,109412279795844),(1298,9445795942808457650352)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2569962,get4 s2569962 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2569962 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa1a10ec84b06b5 0x124c3e54221922e 0xffc34b8532844f 0x8ce194877d0fc6) (w 0xbaa109c0f50425 0x217a11ac2c7048e 0x27b42c9423780ba 0xfec01e81548473)) (q (w 0xb342cb403d87f2 0xf1c1e5800882ab 0x8fe167829c8477 0x187a120c5b504f1) (w 0x12ba121c2550bae 0x94c1e180650656 0xb243b142718306 0x9ee082896c84f3))) (q (q (w 0x103a140c2ab05f1 0x15ac3ed4293884a 0x6a427b831112ea 0x1f603e80e2852b) (w 0x137a071c56f0eb9 0x1674204891f0a86 0x107424b85ad0afe 0x38e0718758852f)) (q (w 0x442159c7f707d5 0x9ac14042bb81a6 0x16fc3a442818392 0x2561c68094857b) (w 0xd12168c50b11e1 0xa4429b8405108e 0x21ba16bc4e709d2 0x52409c42d9847a)))) (q (q (q (w 0x4e214cc0bd0532 0x247c1a342db840e 0x22dc0d1820885cb 0x102448f834709ce) (w 0x163c292854f0a8e 0xdec49281350292 0x52622d84b90976 0x163c167855105f1)) (q (w 0x103405e82990272 0x12ec0c784b9124a 0x12ec1ec819908b6 0x5260a4845b0972) (w 0x5240ccc56f0e79 0x116c25c83d50002 0x52447581988293 0x1f720a4c7b30002))) (q (q (w 0x46c178872f0532 0xb6e00882da8533 0xcc1be81091155 0x2842bb831f0372) (w 0xde409c82030536 0x2294104403385b6 0xadc47640a185a6 0x10441a380a10273)) (q (w 0xcc00580bd026e 0xb6c14c800b8116 0xdec0cb818f000a 0x107c492845b0af6) (w 0x12440a4841b0826 0xdec00540338b7a 0x24941fa857b000a 0x52420d8413083e))))) (q (q (q (q (w 0x16f4156849108b6 0x149416982fc8017 0xae4488813504ba 0x2e2de89250016) (w 0xae40ac8905013d 0x4400380e905b6 0x15ec1bc800b0402 0x104c20f892508b6)) (q (w 0xcc2de84910292 0xce0d3873c8017 0x15bc0e9800b0331 0xce2b780328017) (w 0x4f2045c3370811 0x41c14780bf059e 0xc2c098858e813f 0x1464206840f0966))) (q (q (w 0x12dc08d40a18836 0x12d40268495081a 0x16f4156800b0142 0xa3c4e8829105e2) (w 0x27c15687bb127a 0x28600585bd05f6 0x2f617c829d0f4d 0xc2c0da80230449)) (q (w 0x163c25984b70812 0xb4c17982890172 0x27c09d82ad017a 0x42400585bd05f6) (w 0xc4444d40238142 0xbc446e872e813f 0xab42bd80050046 0x1ecc1f285bd05f6)))) (q (q (q (w 0x16019856f0df2 0x8e24a841b0115 0x23c4c2844b106d 0x45c2f387cd0f2e) (w 0x1ee43a680d302d6 0x16f4030856f0aee 0x1ad42b786d30f66 0x1437f856f0df2)) (q (w 0xbd42c7408b8ade 0x106c260839501ba 0x1d4c39588cd0676 0x16f43a684f309ee) (w 0x28637f857709de 0x95c01184750e55 0x1bfc372808b0142 0x143d983e50016))) (q (q (w 0x1152002c0330ade 0x522002c0050ade 0x19c459400b8922 0x42408383088067) (w 0x28624b89be8117 0xfac01a801d01ed 0x2e6088811707e2 0x2fa05ec24b0cb9)) (q (w 0x18cc49040bf820e 0x3a61d6829081bb 0x61c08dc5c11045 0x4de2ba81c48263) (w 0x284209dc5011265 0x22743b2413d883a 0xa542b389a682b3 0xcec0d184e882d7)))))) (q (q (q (q (q (w 0x16ac142418f8dea 0x63e27e818e832f 0x26ea0ccc32706ad 0x170449441a38192) (w 0x71623988d48373 0xa12093c0c1024d 0x34c0b541d38b82 0x8063f084c882d7)) (q (w 0x84a101c0670ebd 0x1e541f4421381a6 0x25a2125c7970eea 0x85e0ff8217043e) (w 0x6ea10fc25b0555 0x118400441bb842e 0x130c4ba425b88da 0x159c100425d8352))) (q (q (w 0x1dd44d183ed053e 0x9ac0f542018f2e 0xa662b782fe8513 0x247214dc6b30ea9) (w 0xcdc004417182e2 0xcc257429d8eda 0xab631c81708067 0x6ae0d580d10bd5)) (q (w 0x1e4a15bc16d1005 0x87c13242cf8842 0xb9446f421f90f2 0x17c02a85c885b7) (w 0xb9621188ea80ab 0x82174c50d06e1 0xa742054021890a 0x9be137898085e3)))) (q (q (q (w 0xbce29d849d1125 0x254404f89ef11fd 0xc3c42942f58eea 0x8e611c859485ef) (w 0xd5c1ae8037062d 0xbee0838290806f 0x103419184731011 0x1e0c20042fd881e)) (q (w 0xc0e24288988603 0x176406b87f71039 0xc1634187970d16 0x2464207836311c9) (w 0xc26040891a860f 0x257400180710cd1 0x140421984250aea 0xc4e077898a80e3))) (q (q (w 0x220218fc343139d 0x10a403e43218212 0x25610a809480fb 0x2412035c18500d5) (w 0x414149432988d2 0xc2628583088527 0x972125c3110495 0x7ec05e425d89e6)) (q (w 0x6ae02e81aa817b 0x80205ec0bd0285 0x37c18c414381a6 0x1b9c069870883f7) (w 0xaac09a823e8403 0x89e2d88226826b 0xeda04ec30d0139 0x121c11c423f8792))))) (q (q (q (q (w 0x8e64e986b106ea 0x2832155c30b11e5 0xefc4db43198b7e 0xcbe24a867e8657) (w 0x25ea198c33b0ea9 0x2802199c3db0f1e 0x1bc421881891002 0x1ebc3c380d70402)) (q (w 0xcd638085730e72 0x142c25382bd0afd 0xccc39f8339883a 0x1ce43968571101e) (w 0xaf43c943338ae6 0x1c04199842d094e 0x16fc3c94333866a 0x4f40254335885a))) (q (q (w 0x1c041998755066a 0xcce19c87008097 0x13c439682bd13f9 0x1d3c3ae815b094e) (w 0x1c042b987390ae2 0x12c48083330e7e 0xaf4158404b8e02 0x1cfc4f2850b094e)) (q (w 0x12e380804b027a 0xa3209ec4f7131d 0x18a415f860f0e4a 0x94c32989c50c4e) (w 0x1bc436a871b01ae 0x5840c48193032a 0xa542b487d68327 0x15c4294874f101e)))) (q (q (q (w 0x1ce4025873f07b6 0xa362a1872d0ae6 0x10c42bf84fb060d 0x1d3c0c985c48563) (w 0x1ebc2b88529051a 0x15cc39c804b0562 0xac6218857f09de 0x14a43a782ef0535)) (q (w 0x1ce4025873f0ae2 0x3b42a1872d0ae6 0xa6e15881050562 0x15fc02581d909c1) (w 0x64c09342b18862 0x15c4294828d0e9e 0x13bc14d82b10f5e 0x12c2b9857f0e72))) (q (q (w 0xc8c4cc41278862 0xaf409341938daa 0xe4c18d4127894e 0x54c101428d86ce) (w 0x176a0a9c3db12f6 0x5ac14a866b0ad2 0x1dca0b5c0d30352 0x1eba101c7970eea)) (q (w 0x1b9c025872d02d6 0x1ce214dc74f024e 0x15c414d82b18ae6 0x189c08389308537) (w 0x138c12280150e7e 0x155448180450426 0xe6403c886b0ca6 0xec440b87eb08ce))))))) (q (q (q (q (q (q (w 0x354222828d08e6 0x15c41ea81d90632 0x1ce42ba82010e12 0x129c15e85290ae6) (w 0x238438d816d0096 0x1b9c14d8509085a 0x4041984045824e 0x914481851b072a)) (q (w 0xa5c3b282c905c6 0x17b431981a10e7e 0x18a431587cd0d22 0xf543788653138a) (w 0x1ce42ba82010e12 0x14a42b8874f0ae6 0x5b402584a7057a 0x142421688e10e36))) (q (q (w 0x1e609386e70536 0x11603c818d0089 0x1f8c4c289af0075 0x182c30487cd0eea) (w 0x1d5426184f303ca 0x1c8c3ae83230676 0x1d4401480148077 0xb2431382a30076)) (q (w 0xf5414b88b90eca 0x1ce42ba82010e12 0x14a42b8874f0ae6 0x49c373806102da) (w 0x12c02286d504a6 0x142421688e10e36 0x6b425c403b8536 0x179422587cd0efa)))) (q (q (q (w 0x3d40d087770bce 0x5b401d873f07b6 0x1c6c38482010e9e 0x23842ba85710e72) (w 0xaf42b9850907aa 0x49c373804b094e 0x1f5a01dc29b085a 0xb3c39f4045870e)) (q (w 0x12e278876f0e5a 0x1860e7815705ad 0xb3c37380f50e7d 0x13c4025872d03a6) (w 0x15cc39c80610eaa 0x15c4470826b0e9e 0x6ea025c4ef0b82 0x9ac43f8289130e))) (q (q (w 0x43c10b895480f3 0x208c140816105a6 0x19dc22985ef0de2 0x1d9423e804b103e) (w 0x80401d87490dfa 0x1cfc07a85730e72 0x1cb40e986e70842 0x1e43a7875509e2)) (q (w 0x15d413588e100c2 0x12e27785c10ae2 0xa0423989410de1 0x1e402582d50b5e) (w 0x1b9c100873f01ea 0x13c439681d30842 0x15cc03087390eaa 0x15d4470826b0e9e))))) (q (q (q (q (w 0x13bc37e85c10ae2 0x1cfa025c03b0e92 0x108437382011342 0x1ce4278872d032e) (w 0x15c42ba85730e9e 0x35601d874905a2 0x174c36587c10bc1 0x12bc1cf83a310b6)) (q (w 0x1f043c6412788fa 0x1df442d839f0752 0x49e23e81270d02 0x208a0d0c03b0ec1) (w 0x26f437841ad830e 0x79610d87608377 0x1d3a109c1a1049d 0xa26279824f8ae2))) (q (q (w 0x1c043b081e50eaa 0x1d84144870083cb 0x19842b283008513 0x1d82146c3ed0fae) (w 0xa6e3a782978ae2 0x11f44bb80ed024d 0x19da093c1a10e92 0xdd401e89b5118e)) (q (w 0x59c4bb8451024e 0x1c8c3ae81810f32 0x6843a4847d07b6 0xd9c33888fa807b) (w 0xa342cb830d0d8e 0x14a42a5852b0592 0x10cc2bf88f90f5e 0x1d841ed803d0dce)))) (q (q (q (w 0x6843a4875508fa 0x64c42d403d8e5a 0x1b1c31c86711326 0x14ac16485970d9a) (w 0x10cc2bf88f90a96 0x6843a4847d0ec2 0x49c3c38200824f 0x1d942778701007a)) (q (w 0x1cb4144875503ca 0xf6380829b09ee 0xad20b3c4f7049d 0x25dc0208161053e) (w 0x15c43a780f50ede 0x15d438482010b82 0x59c39681d30dce 0x1d8437e803d0e36))) (q (q (w 0x7943b2847d0e02 0x56201ec1a10e92 0x6843a4847308fa 0xf3437840418ec2) (w 0x6444b0826482b3 0x208406b86d50ad2 0x1a443d7852902ca 0x19ac33385d90c9a)) (q (w 0x203c37884531066 0x1bf40e981310e5a 0x1c040d0874907b6 0x15c43a785c1007a) (w 0x25c2098c71b0ec2 0xa7c22983eb0352 0xad437886d70e12 0x170437e88230552)))))) (q (q (q (q (q (w 0x1e020b3c5710e9e 0x1f343be898508fe 0x3d408885e70bca 0x1b9c2b8874f01a6) (w 0x1c6c098816702c2 0x6843a487610e02 0x4c63b087af07b6 0x88a0b3c7af0ec1)) (q (w 0x1d2437382010302 0x4c40b382770342 0x10c07388e68327 0xa4411e81d7108e) (w 0x10e2198571051e 0x114433b82ad0cb9 0x3b4474876f0232 0x1ba40ba871d0086))) (q (q (w 0x1dac09387550592 0x1c8c3ae8193050a 0x6843a483db07ca 0xd2c3808131007a) (w 0x1d2423f87610a12 0x1043aa40438342 0x8040c0815312ee 0x9dc0d087490dce)) (q (w 0x1cb4380813102ce 0x14a417740418086 0x86c2b887550e9e 0x10c39687010eca) (w 0x112c03540e78ec2 0x281414f865304a2 0x275c07380390232 0xf6c076804101fa)))) (q (q (q (w 0x59c09881a10e92 0x3e402840418086 0x47402782c90522 0x30406b86f1030a) (w 0x6a413880450daa 0xa5c396874f101e 0xf40b380430082 0x11f409883db0e02)) (q (w 0x1a3201ec1a10e92 0x1d3c089847f0466 0x1d9410d85710eaa 0x1c040d08749007a) (w 0x10c39681670ec2 0x1b9c0b5824e807b 0x1c040b38761007a 0x88a01ec0430e5a))) (q (q (w 0x6140dd404181a6 0x10e0d0874907b6 0x2ec024802f0029 0x10cc32583d705d2) (w 0xbe37383090102 0x1d2406080db02b1 0x3f408e40498342 0x1ed2028c6e70092)) (q (w 0x13c407683b90382 0xac3a7811d0166 0x1c8c00b81b7005a 0x1dac23e875d027e) (w 0x9b40f981a10e92 0x1cb428586e70102 0x27a43b0803d005e 0xf4040830900a2))))) (q (q (q (q (w 0x1dac2e0871b0dce 0x278411c40178ec2 0x216c3b38325069a 0x1e5c3be878305ee) (w 0xf0c25786830d02 0x12ba015c47d07b6 0x1cb4128875503ce 0x1d241ed8857127a)) (q (w 0xb601e87610342 0x1bc412884331001 0x275c47484530232 0x5c01680ed01fa) (w 0x17043b5871b08fa 0x1b9c0d0874907b6 0xbd200bc761007a 0x1134323866f117a))) (q (q (w 0x1ca4119876709e2 0x1d3c40787550986 0xfdc3918571026e 0xf40d0874907b6) (w 0x12a2016c72d0ec2 0x1df4341885b069e 0xbe23e86610f2e 0xd341a9879b10b5)) (q (w 0x11f41ed802f07d2 0x1d2423e802c805f 0x1d8400b82850342 0x13c40ad40518dce) (w 0x86c040c74f0eaa 0x1cb402887650ae2 0x1b9c3ae8017050a 0x1cb200bc761007a)))) (q (q (q (w 0x65c2b8821b0102 0x1d8401e86e70eba 0x4fc142802c80a3 0x1d8401e86e70eba) (w 0x1d24028876508fa 0x3ec015402d8342 0x1c6c36a82510232 0x114c3788187030a)) (q (w 0x1c8c3ae872d005e 0x52015c1a10e92 0xf3437880e112a6 0x3b409180c10092) (w 0xf437381a10e92 0x57c05189cc805f 0xef416486150072 0x11443008681095e))) (q (q (w 0x23a433b877d089a 0x10c36a802f0ede 0x21c0e984330e36 0x1d9423e802d0056) (w 0x1c8c3ae801700a2 0x1d840d0874907b6 0x1d8200bc6e7007a 0x5a015c03d0a16)) (q (w 0xb60d0874902d2 0x6843a48175002d 0x5cc18486d4805f 0x1704135880b05b2) (w 0x1d2437e802f0e36 0x1d8401e86e70342 0xb4378801702c2 0x35410d8754802f)))))))) (q (q (q (q (q (q (q (w 0x1d9423e8040805b 0x1d740ad8181005a 0xf43b081a10e92 0x13c3e1402d802e) (w 0x584169852b021e 0x1a744118281110e 0x19dc33986f10bde 0x1bf440f876f08a6)) (q (w 0x3d43a7804b0e92 0x15c413b8079037a 0x10dc13581570eaa 0x34c01585c10afe) (w 0x1d8401e802d0e36 0x4341f283f70342 0x1d843d78213002e 0x1d40378014802f))) (q (q (w 0x40c07f80148057 0xbe11d8368805b 0xb240ba84851031 0x1064468618807b) (w 0x10e19e808310e9 0x1261a084951299 0x45c08a80f30189 0x21441ba865500aa)) (q (w 0x12e23c832b11ae 0x146114822f09b5 0x12a037c1050f89 0x114c39c404b82de) (w 0x1e62dc87e680eb 0x1ce2000c001002d 0x219a00bc73f002e 0x108400b4081890a)))) (q (q (q (w 0x20342b7850911c2 0x20e40685c111c6 0xa2051c49b0819 0xd9a014c4fd0676) (w 0x424083808b0616 0x2ce15087788117 0x2ee11a89cd03c1 0x1302062c03b0e91)) (q (w 0x75432840d587a2 0x196032818302ca 0x1c54387816b0e19 0x3d64a2862a81cf) (w 0x3b401981c50439 0x1d3a019c06705fa 0xb0c10740f982d6 0x11207dc2730542))) (q (q (w 0x312084c2950ace 0x39c36d41198ade 0xee2b7803a81cf 0x4ea03dc16d00f5) (w 0xcec1b08263040a 0x13a403082d7127a 0x15c40e7857f00e2 0x5a030c4fb0aea)) (q (w 0x4762b780718ae6 0x47427d84210afd 0x1b9c212857e824f 0x49c396816b0263) (w 0x4743a787010e72 0x1eb42b885730ade 0x18603084fb0aea 0xc4427b81a90211))))) (q (q (q (q (w 0x15344c3830a8213 0x13ec47c879f063e 0x47617d80610232 0x46408280e90525) (w 0x1eb40b582b081d3 0x1b9c2b8874f0f0e 0x16d4396873f01d2 0x73c08e40e980c2)) (q (w 0x1bf439f80e90e02 0x1c2074c0610b6a 0x1842da80e907ee 0xa40c7808a80e3) (w 0x152c00b83f70f42 0x1c42b9857d11f2 0x1842da811909f6 0x18645a84588053))) (q (q (w 0x1e32038c18d01a9 0x1074388408b8776 0x108439640d58e26 0x18e422c4017802e) (w 0x4763fa84aa81d3 0x5e00b84270e59 0x49e1dd85310f19 0x5f209bc2a11055)) (q (w 0x24ba09dc0d30bce 0x4fe24b840904be 0x1c02038c46700e1 0x10540fd41538ade) (w 0x54c37f415788da 0x56627e892682a7 0x1e20adc2bf1129 0x1a0c0254079879e)))) (q (q (q (w 0x126c16d41658bce 0x1e5c17b416786f6 0x4e62dd813882db 0x16a0b9c2770dc5) (w 0x9dc100405b84ee 0xc543f487e48307 0xfb42b58848831f 0x1cd20c9c01d0036)) (q (w 0x1d820d0c7370052 0x15e43b041a7834e 0x20f20ddc573036f 0x241c14c416982d2) (w 0x12a43b086830f2e 0x71627b824a8383 0x74e37c86b90ec1 0x35c0b084850381))) (q (q (w 0x1f143b141c188a6 0xf0c0c386ef0382 0x6543a381910da6 0xaca0c8c10503a6) (w 0x1cf20cac7cd0f2e 0x13020c8c0010322 0x58a0e0c87304ae 0x1a0c17583a708f2)) (q (w 0x58e0ba86330c92 0x1cf40e9c56f0e7d 0x786348870483ab 0xa0a0f2c7bd072d) (w 0x4520edc1db1336 0x34c0be41158626 0xc3c1df835682fb 0x7ee2dc890c83cf)))))) (q (q (q (q (q (w 0x17bc025c6870095 0xfc41c180b88403 0x81614e877a8173 0x1f3a0c7c0d9031d) (w 0x124432c420f88ca 0x13c40f086668427 0x54a0f0c9070622 0x74627784f703a2)) (q (w 0x86e11b85cf0175 0x1bc204fc4f1013d 0x174044407580ea 0x221c0e3405d819e) (w 0x18ec22887d70bee 0xb0c12681df03ba 0x206c13a80b707be 0x86c17382ed0176))) (q (q (w 0x224033805300ba 0x1a1c3d186230fc6 0x17b408887cd0c66 0x14e0c082870c56) (w 0x1761bb837b08e1 0x15c01fc03f06b1 0x2de0f981528113 0x1c8205dc26b02a5)) (q (w 0x54a0e3c0ff0206 0x6e441741dd8a16 0xa407f88f48373 0x10940dc40ff884a) (w 0x218c014800103aa 0x1fcc15541b98ae6 0x40c50d840e83ab 0x2a605481d5001a)))) (q (q (q (w 0x40e37781770dc9 0x83a0bbc537047d 0x16c449141d58b72 0x542b7872083bf) (w 0x7ce2868152802b 0x4d2107c3110285 0x62c10f4135840e 0x10e21180428317)) (q (w 0x192068c0d10325 0x9840a9406584a6 0x81e13181528327 0x54a0dac1b502a5) (w 0x13fc0a9421b8a0e 0x87e1368152843b 0x54a111c25902a5 0x21c0a94085810a))) (q (q (w 0x1de03b8152810f 0x54a0e4c1c902a5 0x73c0a941cb8396 0x1fe03f8152839f) (w 0x54a0e6c1cd02a5 0x7a40a941eb83d6 0x7c60f8815283d3 0x75a0a9c1ed02a5)) (q (w 0x2ec0f841d783b2 0x79616a81e483b3 0x54a0f6c0571359 0x520a9c1cf043a) (w 0x52013c02705f6 0x15ac1f74233839a 0x6c00e801904fa 0x6e2b7871a8033))))) (q (q (q (q (w 0x81c05b401d8106 0x81c1118208846b 0xeec1bf8762840f 0x163c3b0888f0b4a) (w 0xa8c3b085610a36 0x19042258451053e 0x71432183dd1042 0x1d1c49c87970eea)) (q (w 0x71627b81a90622 0xc440b188d713bd 0x1d640ba868309ee 0x21840f6867482c7) (w 0x11340b141ed89ee 0x58a111c2a10546 0x19020b1c2a10546 0x22fc33386910a3a))) (q (q (w 0x13dc188822302c6 0x4240d186a70546 0xdcc1df803682c7 0xc4437b864502c6) (w 0x7b4316864909ee 0x32415082a30c16 0x22408480d90eb2 0xc443ac82a103da)) (q (w 0x42406c80c909ee 0x78a044c6490c16 0x19243058057007e 0x3ac07a827e807f) (w 0xefc1cf827301ee 0x4f41ae8359116a 0x1bdc27b81a90622 0x42406480d90b9e)))) (q (q (q (w 0xc5c1b9851c80af 0x18a434881130c82 0xc440fb827304fe 0x92207ac4f70352) (w 0x171c3018633064e 0x3d40f685cf116a 0x68c35386f70c8a 0xc440d484f7007e)) (q (w 0x32406c860b0112 0x32649c87590212 0x199c314820d1065 0x3ac01b80990d22) (w 0x1bdc32283510192 0x13dc01f80570212 0x192404483110352 0xde49c87590c16))) (q (q (w 0x1764348898d04fd 0x3ac1f4866b0cce 0xd5c0f383bb01ee 0x22401f86f7006e) (w 0xc443ac89390c92 0x42406c84f70352 0x9043d84037838a 0x1cac39382f0807f)) (q (w 0xdec1bb83f70df2 0x1b8419e88f280af 0x21c21181050246 0x32624a82128113) (w 0xaec07980ef0945 0x15e439b818f1036 0x17643cb8687100a 0x1b2c31c85ef0c02))))))) (q (q (q (q (q (q (w 0x1c7c3ac86cd0d8a 0xa8c15087610592 0x7ba06cc0590072 0x2400a40f58b4a) (w 0x52004c013001e 0x484012895901b6 0x4e0828187001f 0x2ba012c25b01c9)) (q (w 0x6740c9809b07a6 0xc49f80a88137 0xa4c1d8804c8007 0x13601488eb0c2e) (w 0xc8c1c7803106d9 0x7c405b81bd09ba 0xa3c11e81d68063 0x2be08382fb0153))) (q (q (w 0x8d2054c0a90521 0x8740f840e583ba 0x3f43e240f7839e 0x41e0e6829081fb) (w 0x44e10e81cb140d 0x22ea090c1f31449 0x3e4373413d91da 0x6d411940f98e72)) (q (w 0x1e400441638522 0x1c0068014830f 0x58c05b40078022 0x229c30c400d9116) (w 0x2144079831300da 0x118c09e401181a2 0x3d405680090936 0x42036c5a505e6)))) (q (q (q (w 0x34c0d980b31272 0x117410280088023 0x243420d800708ce 0x1b9a056c4970b62) (w 0x41400640d182de 0x185a006c08701fa 0x235c30a40f3839e 0x223207ac4790656)) (q (w 0x3340f240fd8bde 0x2440a48186819b 0x186a048c4970b62 0x26c209ec2c101ea) (w 0x86c290414980c6 0x57405a812e82c7 0xae413740b582be 0x724397412f8b76))) (q (q (w 0x17dc0aa87b682bb 0x57e08289d082ab 0x12a09bc273026d 0x12e31a86370bd2) (w 0x34c02581b30279 0x179c3e682c50302 0x14209ec5ef0d16 0x17bc34d811706a2)) (q (w 0xeec36686c70f6e 0x17dc3c688c30b2e 0x60409b80730546 0x1e5c00882ba80a3) (w 0x1a0c31c85ef0bb2 0x34c25782670d16 0x22437240118302 0x7c092416f8ade))))) (q (q (q (q (w 0x18e42ec81b2803f 0x49e2408126824b 0xc340d2821b09a1 0x26a436182870e9a) (w 0x18cc0c3c7cd01a6 0x954074418f85ce 0x99c25780630d16 0x7f423b83bb0c42)) (q (w 0x63c15189cd0f6e 0x1c7c3ac82c9026e 0x80436540e981a6 0xbac23d85970d9a) (w 0x34c24280510096 0x1b43b180e9058e 0x1d6438f86150d5e 0x1c22684510ade))) (q (q (w 0x1d8c07482c7024e 0x11442b7872b00da 0x1d4a028c007089a 0xeec3c685f701e6) (w 0xa8c4e687b708ee 0x4dc38f87590072 0x8b430080b4824f 0x14bc0aa88c30d9a)) (q (w 0x17d424280b583ea 0x5040cec0eb0327 0x3cc3a9871f0eb2 0x1d8c1648127026e) (w 0x1134228856f00da 0x120404541a3800e 0xb24093852f0346 0x3cc3a9806d0ec6)))) (q (q (q (w 0x1c22684510ade 0x1d6430e80388117 0x49e003806d0ec6 0x12041dd852d0f19) (w 0x1b2424281548347 0x7d429784db0d3a 0x49c0e1832d03f2 0x68c075808b0dee)) (q (w 0x1d8c16480f30ea6 0x15bc38f875900da 0x1b94003844d08a2 0x1462b7872b00a2) (w 0x1b0c14389c7003d 0x22841d5401f8f9a 0x22e34586a10d9a 0x15bc093c06d04f1))) (q (q (w 0x7c43241bd800e 0x113407587b70c3a 0x232200fc13708a2 0x441d183bd04aa) (w 0x1cc15181fd0c42 0x1c7c3ac801f0902 0x4dc1a5806d0ec6 0x1440b780d3037a)) (q (w 0x70e003856f02ea 0x23240e7852b02b1 0x4405a80bd0ea6 0x50407585f5090a) (w 0x1c7c3ac8451089a 0x4dc1a5806d0ec6 0x1c0b780d302ea 0x165c06c8298816b)))))) (q (q (q (q (q (w 0x2d605a84810a62 0x1440b781bd0386 0x15bc036876302ea 0x265c01c4051800e) (w 0x3cc16487530346 0x114422680e90dca 0x1d8c0ba871f0eb2 0x672074c00700da)) (q (w 0x1b9407987530346 0x1d64228844d0282 0xb1c0fc81750e3e 0x1c036876301d2) (w 0x1b341aa883082b3 0xadc11780210f1a 0x56406984850096 0xb1c0ba871f0eb2))) (q (q (w 0x144074806d0ec6 0xa8c12140e9800e 0x1e3403988c3077a 0x4dc00f84810a5a) (w 0x49e0038126826f 0x13e4039861d0d45 0x49c00f81370902 0x1440ba871f0eb2)) (q (w 0x5bc069806d0ec6 0x7e00380e90e56 0x1d8c00f82c70169 0x3a4395806d02de) (w 0x1ecc2b7800702ea 0x14602c8762803f 0x7c37784530bf5 0x1ce3b0801f8ade)))) (q (q (q (w 0xeec2418055100d 0xf7c108888f0d4e 0x1dd40d983ed013e 0x12c0b287cd0f2e) (w 0x203c278818101a6 0x1d7439185710e9e 0x113439680290eaa 0x4c42b9873908a2)) (q (w 0x1eda025c1dd0ed6 0xa840d180eb0326 0x113401c82c90546 0x5040ba80b588a2) (w 0x12c2b980750e72 0x1d543ae87230e5a 0x1dac2bf404b8052 0x3a6025842103ba))) (q (q (w 0x130c1cf869b09b9 0x1d3c05e82290d8e 0x17dc2b888c90042 0x4415182a1026e) (w 0x1c8c46780390592 0x11340c0834b0eba 0x1d542c880d308a2 0x15cc39c80e90052)) (q (w 0x91446440118096 0x84363869b0062 0xe415182a10bee 0x1dac22684510986) (w 0x15fc04387390e9e 0x4437385730ae2 0x1c8c3aa804b0842 0x7c039802903ba))))) (q (q (q (q (w 0x6a411080988023 0x1cac0b58298803f 0x12e003806c8063 0x213c3eb809d0119) (w 0x6040d480d90ee2 0xf5c14c82c901a6 0x34c16488590da6 0x12c3b184fd0676)) (q (w 0x1d8c24287530062 0x1cdc22986ef0096 0x1ce0088761036e 0x91c36680fd0c31) (w 0xa842fb88c90042 0x1d8c0c080390546 0x1c7c3ac80110096 0x1bbc228844d0ec2))) (q (q (w 0x1cc0db873708a6 0x1ce0db87368043 0xde25383f7006d 0x9ec3b082990e56) (w 0x1cc01086e50022 0x1b43b1408d8ea6 0x1d640ba80b50133 0x114c37787610e3e)) (q (w 0x276003808d00e6 0x1ac0e38043081d 0x17dc46482530da6 0xe414f82a30542) (w 0x12c00387630e3e 0xfdc04e872b0e4e 0x1b943b080110896 0x1bbc228844d0042)))) (q (q (q (w 0x86046807308a6 0x1d52035c425001d 0x84046c0290ade 0x47c04b802c813b) (w 0x19436a81850056 0xa439680ff02ce 0x1aa015c4250182 0x22c3db402d820a)) (q (w 0x67c0ed81bf0bb2 0x13cc0d481ab0bd6 0x1b142cb40658bee 0x42c17084770156) (w 0x17dc0328247116a 0x60402982a30542 0x218a029c4f30352 0x1ae01080658ae6))) (q (q (w 0x60407a813d00c1 0x17bc34585ed0c6e 0x1862f387cd0166 0x112045c56f049d) (w 0x13cc0d4825d0ad6 0x5c3b587a4808b 0x1b9c07c80530e5a 0x15bc391875d0306)) (q (w 0x11341f2808b098a 0x3ec2e5401788a2 0x1b5412980391192 0xb649c802d030a) (w 0x112c407802b0089 0x1d3c016876509e6 0x1d940cb844d08a2 0x15bc2b8874f005a))))))))) (q (q (q (q (q (q (q (w 0x5e228844d002e 0xf9400b856f00e9 0x44010809d00d6 0x1cc00bc1190023) (w 0xc344d186328043 0x53c129839b05c6 0x1c414f81c10da6 0xb243e88523079e)) (q (w 0x2c19780930cb2 0xbfa015c5b90dca 0x106c018402d82d6 0x4ea015c6e50056) (w 0x13bc3a6872b041e 0x81c05381630242 0xf3c03882af0da6 0xcbc32c87d10a46))) (q (q (w 0xc600385b90016 0x32449580931081 0x1b4c194818d043e 0x11637280d302fa) (w 0x24052834102ed 0x74419482090162 0x1d4c06485250226 0xa7c27881d50b1e)) (q (w 0x1142f381870286 0x1cac2bb874d0622 0x16e401580310836 0x112c015c0070dca) (w 0x5c01080110e8e 0x1d82010c0170ec2 0x14e3a680318aee 0x1d82035c72b02d6)))) (q (q (q (w 0x1c6003806d80da 0x8600b80210ec6 0x70425d83cf0191 0x107c0c487610b72) (w 0x443a380210117 0x3a010c0170896 0xb7402d400f820a 0x125c03d876280b7)) (q (w 0x1b9406582a508e6 0x1ac39b407b8dde 0x443a384130836 0x22035c0170dca) (w 0x16e403c800b065e 0x1ac03cc7610017 0x443a3802100f6 0x1e2035c44b002e))) (q (q (w 0x443a3802100f6 0x37203cc44b002e 0x24e1528761030e 0x1d8c05082bf031d) (w 0x1cdc39587610126 0x1ac03c84130836 0x1bbc3728103054a 0x5c00887470042)) (q (w 0x75402d893a80d7 0x107c16f800b0192 0x84225800b8b22 0x4400b874700d6) (w 0x59a010c0170ec2 0xf541e78009044e 0x843b181df0d12 0x5c3a3806b083e))))) (q (q (q (q (w 0xca004c44b0022 0x7740b086d10786 0x20c470811b0316 0x1ccc27880070b82) (w 0x1cc436f85710106 0x15cc376870f0342 0x1d439840118012 0x15bc00881410ae6)) (q (w 0x17040ee857e8023 0x15c404180f9002f 0x15bc00883e50e36 0x15c407c40118012) (w 0x1a9c10840218106 0x43c1f681b10626 0x17bc3cb87750406 0x18c45186510c92))) (q (q (w 0x344278818b0daa 0x1c8c3aa874f101e 0x1d422881830dce 0x1c2e080830052) (w 0x157c0e483ae8067 0x69428d81eb0aae 0xcc062405b813e 0x15bc38d85710e72)) (q (w 0x242b980110842 0xae405d80688023 0x1962019c0070272 0x22dc0788209026a) (w 0x23c08084ef0ea6 0x1b4c0bf85e70eea 0x42439582d3025e 0x146c3a680330352)))) (q (q (q (w 0x4e4118896f007e 0x1b94069844b0482 0x1cdc22986ef0572 0x4438c87470af2) (w 0x52019c0070012 0xa7201fc7fd020e 0xcc3b040698266 0x143b040118022)) (q (w 0x2438c8011000b 0x1bba008c0110076 0x9043d98453035a 0x2438c80110ec2) (w 0x1c62019c0070e8e 0xcc004803b800a 0xcc0dc801a8067 0xbe2004c0090022))) (q (q (w 0x46003828b02ba 0x4e402e80c7125d 0x1d32019c00705a6 0x7a410d81a503c2) (w 0x1ff40e4807703e2 0xcc17c80110e5e 0x1cdc3a9872b0876 0xb7c120819b0af2)) (q (w 0x4600386b90176 0x9a40e482d313d5 0x7cc1eb808503b2 0x42019c0070176) (w 0x1ae40cd8033019a 0x1d8400382df0482 0x2437286ef0196 0x7ac19080268023)))))) (q (q (q (q (q (w 0x4410e81cf01ee 0x6d401f40118176 0x5440a58225017e 0xb4c09c8525029a) (w 0xae412086b905f2 0x1c00880bb05be 0xdec19b802e8023 0x96012807f063a)) (q (w 0x202008c0110ec1 0x11cc0ad40278592 0x164255818f0ec6 0xa9418281810012) (w 0x1bbc0db87370ec2 0x1d1c37280110e32 0x3bc0a4402f8e56 0xbac0888117045e))) (q (q (w 0x47434586390bde 0xb2424283030546 0x1c7c00481810072 0x45430c40338e56) (w 0x17bc15b822f0292 0xa8408e868b0c72 0xb2424283030546 0x33c06181810072)) (q (w 0x1c7c3ac80090066 0xce39587470e32 0x1c019806d0ec5 0xbe3728011005e) (w 0x642ec81250cad 0x45c335822b006a 0x2e449682ed0576 0x12c431985e70742)))) (q (q (q (w 0x1cdc18281950956 0x1c7c3ac8009036e 0x32c38c82a50302 0x37c0ab80688033) (w 0x22e43fe8015081e 0x643778415004a 0x9c3b14015800e 0x1cdc06987610096)) (q (w 0x1c640c08009002a 0x1b9401780190dde 0x2612008c0110e8e 0x563e68797106e) (w 0xb342f782a70081 0x234434583050596 0x960bc848502d2 0x5434189dd0955))) (q (q (w 0x943b185770e9a 0x1c7c3ac80090e32 0x1d1c3b0817901a6 0x6dc39b80110dca) (w 0x9416f8018804b 0x26200cc6e50e8e 0x1d3400a86830606 0x1c06980090aee)) (q (w 0x1cdc3a380110ec2 0x6437786e5036e 0x5600380428023 0x3200cc0070f7d) (w 0xec0084007800e 0x254278889a801b 0x1540a985df0ea6 0x51c10f8275034a))))) (q (q (q (q (w 0x17c031890f050e 0x17f4348804f0432 0x19ac33386bf0bb2 0x1cac38f86bb0622) (w 0x1cc15286e50196 0x1bbc08180310e9a 0x112012c00d0012 0x1cdc06983110d7a)) (q (w 0x4437280090af2 0xc43a68761001a 0x1cda012c72b004a 0x1cac3728579005a) (w 0x7ea012c761004a 0x94011825700f6 0x8e3b0800d0022 0x1cdc00684690055))) (q (q (w 0x8c05687630376 0x363b08011004a 0x1d32008c49d00ad 0x64439b40238212) (w 0x1d840d78138804b 0x4341fb84171232 0x94006810513a2 0x9638c872b001a)) (q (w 0x4144c8809b1395 0x223c1dd8198804f 0x51c44d812d071a 0x17f43268691028a) (w 0xc44278866b0cce 0x1c7c2bb874d120e 0x272c10587470e56 0x1d4c1528761020a)))) (q (q (q (w 0x14439b80d702f6 0x1bbc0128747036e 0x95a015c009001a 0x2443b1800b1232) (w 0xac20f8105004a 0x3cc006402d801a 0x8a015c02b005f 0x15e439b857701ae)) (q (w 0x1d84015872b0dde 0xae12b800a8047 0x95a016c02d0ec1 0x2443b1800b0092) (w 0x34011841f004a 0x85a005c761005a 0x2dc08289d11196 0x2c04381f30176))) (q (q (w 0x7cc05d8007001a 0x1e38c800d0016 0xc03e80af0e41 0x57a001c1050846) (w 0x174063402383fe 0x27440eb813911a6 0x185c08284230046 0x2c38c80070006)) (q (w 0x1c640378761001a 0x1443774003801a 0x11c0138658800f 0x41430b80110146) (w 0x2c211834b010e 0xc00382df001a 0x91c33a40238e8e 0x4a4352862d0bae))))))) (q (q (q (q (q (w 0x51c10a851d0256 0x1a442ea8101028a 0x18a431583150c1e 0x6a427989c5003e) (w 0x1d6438f85770e9a 0x1d8406b8381054a 0x28c32c81b70e6e 0x1c01181050022)) (q (w 0x243a9800302f6 0x2c211834b0dde 0x2c13d8747001a 0x160028003801a) (w 0x3408285190055 0x1c643b0800b0006 0xb92002c763000a 0xc0068005092e))) (q (q (w 0x5b43db40038016 0x68c2b186830a5e 0x12ac08e82a30542 0xe4164803d0e3a) (w 0x1cdc002c175090a 0x1d6438f8009036e 0x943a987630e56 0x1c0388002800f)) (q (w 0x4c38c40078e8e 0x3400384230006 0xc044800c8017 0x1f2425681548023) (w 0x18dc29687830d0e 0x94c0b888c90c62 0x4e164848502ea 0x4c3698015081d)))) (q (q (q (w 0x41401c82a30542 0x1d6438f80090ec6 0x3421187470006 0x2c3a980070022) (w 0x3a003c00300e2 0xc006841f0312 0xdc0178007800e 0x1cdc02987470e56)) (q (w 0x27ea005c025036e 0x34005808b0092 0x1a001c0070006 0xe006800304f6) (w 0x241a003c74b07e1 0x12a2005c73102e6 0x1a44341809f10d2 0x34446786670f2e))) (q (q (w 0x1d3c39c80d3120e 0x17042b788250ae6 0x23400d81dd0176 0x240018571003a) (w 0x1a4402d8704801b 0x2c27883110cce 0x10743a087430e62 0x5c04185c10ae6)) (q (w 0x2e0ee80290176 0x2c06a88770e25 0x241fb8571001a 0x5a005c00303ba) (w 0x1a006c5ab0806 0x157c05b83b9009e 0x27c367851b043e 0x69432686911146))))) (q (q (q (q (w 0x13c448381e10cce 0x34c2b88715104e 0x1c3436d87170e1e 0x7742b98029001a) (w 0x4fc38940078b56 0x16ac003800d01aa 0xa400483f70016 0x15cc00140078006)) (q (w 0x15c42b980e68017 0x2c2b78020801b 0x1c0068003000e 0x143b240078006) (w 0x15bc07187230e72 0x4644068573011a 0x1600180070012 0x13c07680e51395))) (q (q (w 0x78435f8909034a 0x1ce4069874f101e 0x15c42b7872d0eaa 0x2e2b981810052) (w 0x34c08b872300c1 0x15bc39680670e72 0x2c2b9818101c6 0x240018007000a)) (q (w 0xc41280030232 0xd2c00e8002800b 0x233c4624007800a 0x60439c87650306) (w 0x15bc062856f0ae6 0x1b9c0018009000e 0x108447880030ade 0x1600180050a12)))) (q (q (w 0x62003c4250099 0x72004c0db01c2 0x1bc2005c0070696 0xa4c09180590012) (w 0x15bc2128765020a 0x26003800b010e 0xa408287850151 0x15bc06280070012)) (q (w 0xc0028007032e 0xc0d3873c8007 0x1400181d2800b 0x403280048007) (w 0xa030006 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H3 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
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
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h15 h28 h44 h58 h59 h62 h64 h91 h92 h120 h122 h188
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2569962 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u85 Z1061 85),Z2201,Z3467⟩,⟨Z184,(R (R Z1311 u28 28) u58 58),Z2390,Z3758⟩,⟨(R u91 Z546 91),(R Z1658 u92 92),Z2682,(R Z4032 u62 62)⟩,⟨Z796,Z1905,(R u57 Z3117 57),Z796⟩⟩,⟨⟨Z61,(R u85 Z1111 85),Z2257,Z3546⟩,⟨(R Z297 u69 69),Z1501,(R Z2431 u79 79),Z3792⟩,⟨(R Z614 u92 92),Z1763,(R u120 Z2791 120),(R Z4098 u60 60)⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 Z1960 37),(R (R Z3260 u123 123) u125 125),(R u85 (R u65 Z862 65) 85)⟩⟩,⟨⟨(R u65 Z116 65),(R u85 Z1168 85),(R u37 Z2291 37),Z3639⟩,⟨Z459,(R u15 Z1556 15),Z2487,Z3880⟩,⟨Z671,Z1808,Z2850,Z4133⟩,⟨Z946,Z2026,(R u120 Z3308 120),Z946⟩⟩,⟨⟨Z158,Z1220,Z2362,Z3707⟩,⟨Z496,Z1608,Z2630,Z3930⟩,⟨Z777,Z1853,(R u57 Z2923 57),(R (R Z4165 u60 60) u62 62)⟩,⟨(R Z1011 u28 28),(R u57 Z2076 57),Z3401,(R Z1011 u28 28)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u85 (R Z1075 u69 69) 85),(R (R Z2217 u105 105) u123 123),Z3508⟩,⟨Z189,(R u91 Z1384 91),(R u15 Z2395 15),Z3763⟩,⟨(R u91 Z558 91),(R u101 (R u65 Z1692 65) 101),(R u120 Z2690 120),(R Z4048 u62 62)⟩,⟨Z816,(R u37 Z1911 37),(R u122 Z3201 122),Z816⟩⟩,⟨⟨(R u65 Z65 65),(R u21 Z1130 21),Z2264,Z3568⟩,⟨Z353,Z1527,(R Z2457 u44 44),Z3817⟩,⟨(R u15 Z619 15),Z1773,Z2804,Z4105⟩,⟨Z898,(R u37 Z1970 37),Z3294,Z898⟩⟩,⟨⟨(R u65 Z128 65),Z1188,(R (R Z2325 u105 105) u125 125),Z3653⟩,⟨Z469,(R u15 Z1563 15),(R Z2562 u58 58),Z3884⟩,⟨Z700,Z1817,(R u120 Z2889 120),(R Z4139 u62 62)⟩,⟨(R u91 Z967 91),(R u120 Z2045 120),Z3321,(R u91 Z967 91)⟩⟩,⟨⟨Z162,(R u120 Z1224 120),Z2371,Z3713⟩,⟨Z509,(R Z1630 u64 64),(R (R Z2644 u113 113) u123 123),Z3939⟩,⟨(R u15 Z781 15),Z1866,(R u57 Z2927 57),(R u15 Z781 15)⟩,⟨(R Z1036 u92 92),(R (R Z2138 u44 44) u58 58),Z3434,(R Z1036 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u21 Z1083 21),(R (R Z2222 u105 105) u123 123),Z3514⟩,⟨Z261,(R (R (R u91 (R Z1391 u89 89) 91) u92 92) u123 123),Z2409,Z3780⟩,⟨(R (R Z588 u28 28) u44 44),Z1726,(R u37 (R u21 Z2710 21) 37),Z4069⟩,⟨Z820,(R u101 Z1934 101),Z3211,Z820⟩⟩,⟨⟨(R u65 Z71 65),(R u21 Z1142 21),Z2268,Z3614⟩,⟨Z404,Z1537,(R (R Z2461 u44 44) u64 64),Z3825⟩,⟨Z650,Z1785,Z2826,Z4115⟩,⟨Z903,(R u101 Z1995 101),(R u120 Z3298 120),Z903⟩⟩,⟨⟨Z146,Z1196,Z2340,Z3660⟩,⟨Z474,Z1583,(R Z2590 u113 113),Z3907⟩,⟨Z712,Z1825,(R u120 Z2901 120),Z4147⟩,⟨Z972,Z2052,Z3327,Z972⟩⟩,⟨⟨Z175,Z1229,Z2377,Z3719⟩,⟨Z516,Z1635,Z2650,(R Z3959 u62 62)⟩,⟨(R u15 Z785 15),Z1870,(R u122 (R u121 Z2974 121) 122),(R u15 Z785 15)⟩,⟨(R Z1040 u92 92),(R (R Z2143 u44 44) u58 58),Z3445,(R Z1040 u92 92)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u85 Z1104 85),Z2253,Z3521⟩,⟨Z288,(R u85 Z1481 85),Z2416,Z3786⟩,⟨Z596,Z1749,(R u101 (R u85 Z2742 85) 101),(R Z4076 u60 60)⟩,⟨(R Z824 u79 79),(R u101 Z1939 101),(R Z3237 u59 59),(R Z824 u79 79)⟩⟩,⟨⟨(R u1 Z99 1),(R u85 Z1157 85),Z2272,Z3619⟩,⟨Z429,Z1542,Z2482,Z3861⟩,⟨(R (R Z665 u69 69) u79 79),Z1797,(R u120 Z2839 120),(R Z4122 u62 62)⟩,⟨Z931,Z2011,(R u120 Z3304 120),Z931⟩⟩,⟨⟨Z152,(R u120 Z1215 120),(R Z2354 u62 62),Z3668⟩,⟨Z479,(R u91 Z1592 91),(R Z2618 u59 59),Z3923⟩,⟨Z723,(R Z1842 u44 44),(R u120 Z2908 120),(R Z4156 u60 60)⟩,⟨Z989,(R u120 Z2057 120),Z3339,Z989⟩⟩,⟨⟨Z180,Z1296,(R u15 Z2386 15),Z3733⟩,⟨(R u15 Z525 15),(R Z1654 u92 92),(R (R Z2672 u56 56) u60 60),(R Z4012 u60 60)⟩,⟨Z790,(R u101 Z1891 101),(R u122 (R u121 Z2978 121) 122),Z790⟩,⟨(R u21 Z1050 21),(R (R Z2191 u44 44) u59 59),Z3454,(R u21 Z1050 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u85 Z1062 85),Z2203,Z3500⟩,⟨Z185,(R (R Z1312 u28 28) u58 58),(R u15 Z2391 15),Z3759⟩,⟨Z547,(R u37 (R u1 Z1666 1) 37),Z2683,Z4033⟩,⟨Z797,(R u37 Z1906 37),(R u57 Z3118 57),Z797⟩⟩,⟨⟨(R u65 Z62 65),(R u85 Z1112 85),Z2258,Z3563⟩,⟨(R u15 Z308 15),Z1511,(R Z2432 u79 79),Z3800⟩,⟨(R Z615 u92 92),Z1765,(R u120 Z2793 120),(R Z4099 u62 62)⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1961 37),Z3291,(R u85 (R u65 Z868 65) 85)⟩⟩,⟨⟨(R u65 Z117 65),(R u85 Z1170 85),Z2299,Z3645⟩,⟨Z462,Z1557,(R u57 Z2490 57),Z3881⟩,⟨Z678,Z1811,Z2858,Z4134⟩,⟨Z955,Z2029,Z3317,Z955⟩⟩,⟨⟨Z159,(R u120 Z1221 120),Z2365,Z3708⟩,⟨Z500,(R Z1627 u28 28),Z2639,Z3931⟩,⟨(R u15 Z778 15),Z1854,(R u57 Z2924 57),(R Z4166 u60 60)⟩,⟨(R Z1013 u28 28),(R u57 Z2080 57),Z3410,(R Z1013 u28 28)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1076,(R Z2218 u105 105),Z3509⟩,⟨Z192,(R (R u91 (R Z1388 u89 89) 91) u92 92),Z2399,Z3764⟩,⟨(R Z560 u79 79),(R u101 (R u65 Z1698 65) 101),(R u120 Z2691 120),Z4049⟩,⟨Z817,(R u37 Z1913 37),(R u122 Z3202 122),Z817⟩⟩,⟨⟨(R u65 Z67 65),(R u21 Z1131 21),Z2265,Z3569⟩,⟨Z359,Z1529,(R (R Z2458 u44 44) u64 64),Z3821⟩,⟨(R u15 Z621 15),Z1774,Z2806,(R Z4111 u60 60)⟩,⟨Z899,(R u37 Z1972 37),(R u120 Z3295 120),Z899⟩⟩,⟨⟨(R u65 Z129 65),Z1190,Z2329,Z3654⟩,⟨Z471,(R u15 Z1569 15),(R Z2563 u58 58),Z3885⟩,⟨Z701,Z1818,(R u120 Z2893 120),Z4140⟩,⟨Z969,(R u120 Z2049 120),Z3322,Z969⟩⟩,⟨⟨Z163,(R u120 Z1226 120),Z2372,Z3715⟩,⟨Z511,(R (R Z1631 u28 28) u64 64),(R Z2645 u123 123),Z3944⟩,⟨(R u15 Z782 15),Z1867,(R u57 Z2928 57),(R u15 Z782 15)⟩,⟨(R Z1037 u92 92),(R (R Z2140 u44 44) u58 58),Z3436,(R Z1037 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u21 Z1085 21),Z2250,Z3515⟩,⟨Z262,(R (R u91 (R Z1393 u89 89) 91) u123 123),Z2411,Z3782⟩,⟨(R (R Z589 u28 28) u44 44),Z1729,(R u37 (R u21 Z2716 21) 37),Z4070⟩,⟨Z821,(R u101 Z1936 101),(R (R Z3232 u59 59) u64 64),Z821⟩⟩,⟨⟨Z87,(R u21 Z1144 21),Z2269,Z3615⟩,⟨Z405,Z1539,Z2465,Z3830⟩,⟨Z651,Z1788,(R Z2829 u56 56),Z4116⟩,⟨Z920,(R u101 Z1996 101),(R u120 Z3299 120),Z920⟩⟩,⟨⟨Z149,Z1199,Z2342,Z3661⟩,⟨Z475,(R u91 Z1584 91),Z2594,(R Z3915 u60 60)⟩,⟨Z719,Z1830,(R u120 Z2905 120),(R Z4151 u60 60)⟩,⟨(R u91 Z980 91),(R u120 Z2053 120),Z3328,(R u91 Z980 91)⟩⟩,⟨⟨Z176,(R u57 Z1242 57),Z2382,Z3721⟩,⟨(R u15 Z517 15),Z1640,Z2651,Z3988⟩,⟨(R u15 Z786 15),(R u37 Z1873 37),(R u122 (R u121 Z2975 121) 122),(R u15 Z786 15)⟩,⟨(R Z1041 u92 92),Z2161,Z3446,(R Z1041 u92 92)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u85 Z1106 85),Z2254,Z3524⟩,⟨Z289,(R u85 Z1487 85),Z2420,Z3787⟩,⟨Z604,Z1751,Z2753,(R Z4077 u62 62)⟩,⟨(R Z825 u79 79),Z1957,Z3247,(R Z825 u79 79)⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1159 85),Z2275,Z3620⟩,⟨(R u65 Z434 65),Z1546,Z2484,Z3866⟩,⟨(R (R Z666 u69 69) u79 79),Z1799,(R u120 Z2840 120),Z4123⟩,⟨Z934,Z2016,(R u120 Z3305 120),Z934⟩⟩,⟨⟨Z153,Z1216,Z2358,Z3670⟩,⟨Z486,(R u91 Z1597 91),(R Z2619 u59 59),Z3925⟩,⟨(R u15 Z747 15),(R Z1843 u44 44),(R u120 Z2909 120),(R Z4157 u60 60)⟩,⟨Z992,(R u57 Z2067 57),Z3341,Z992⟩⟩,⟨⟨Z181,Z1305,Z2387,Z3742⟩,⟨(R u15 Z530 15),(R Z1655 u92 92),(R u120 Z2678 120),(R Z4013 u62 62)⟩,⟨Z793,(R u101 Z1895 101),(R u122 (R u121 Z2979 121) 122),Z793⟩,⟨(R u21 Z1052 21),(R (R Z2193 u44 44) u59 59),Z3456,(R u21 Z1052 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u85 Z1066 85),Z2205,Z3505⟩,⟨Z186,(R Z1313 u58 58),(R u15 Z2392 15),Z3760⟩,⟨(R u91 Z548 91),(R u37 (R u1 Z1672 1) 37),(R u120 Z2685 120),Z4041⟩,⟨Z814,(R u37 Z1907 37),(R u122 Z3195 122),Z814⟩⟩,⟨⟨(R u65 Z63 65),Z1128,Z2259,Z3564⟩,⟨(R (R Z347 u69 69) u79 79),Z1512,(R Z2433 u79 79),Z3810⟩,⟨(R Z616 u92 92),Z1770,(R u120 Z2794 120),(R Z4100 u62 62)⟩,⟨Z883,(R u37 Z1962 37),(R u120 Z3292 120),Z883⟩⟩,⟨⟨(R u65 Z118 65),Z1182,(R u101 Z2304 101),Z3651⟩,⟨Z463,(R u15 Z1561 15),Z2541,Z3882⟩,⟨Z694,Z1813,(R u120 Z2886 120),Z4136⟩,⟨(R Z957 u27 27),(R Z2034 u56 56),Z3318,(R Z957 u27 27)⟩⟩,⟨⟨Z160,Z1222,Z2369,Z3710⟩,⟨Z503,(R (R Z1628 u28 28) u64 64),(R (R Z2641 u113 113) u123 123),(R Z3937 u60 60)⟩,⟨(R u15 Z779 15),Z1862,(R u57 Z2925 57),(R Z4167 u62 62)⟩,⟨(R Z1015 u28 28),Z2117,Z3432,(R Z1015 u28 28)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u21 Z1077 21),(R (R Z2219 u105 105) u123 123),Z3510⟩,⟨Z193,(R (R (R u91 (R Z1389 u89 89) 91) u92 92) u123 123),(R u15 Z2400 15),Z3775⟩,⟨Z565,Z1712,(R u120 Z2692 120),Z4067⟩,⟨Z818,(R u37 Z1915 37),(R u122 Z3203 122),Z818⟩⟩,⟨⟨(R u65 Z69 65),(R u21 Z1132 21),Z2266,Z3570⟩,⟨Z401,Z1530,(R Z2459 u64 64),Z3823⟩,⟨(R u15 Z622 15),Z1775,Z2823,(R Z4112 u62 62)⟩,⟨Z901,(R u101 Z1985 101),Z3296,Z901⟩⟩,⟨⟨(R u65 Z130 65),Z1193,Z2330,Z3656⟩,⟨Z472,(R u15 Z1573 15),(R Z2565 u58 58),Z3886⟩,⟨Z710,Z1821,(R u120 Z2894 120),(R Z4145 u60 60)⟩,⟨(R u91 Z970 91),Z2050,Z3323,(R u91 Z970 91)⟩⟩,⟨⟨Z164,(R u120 Z1227 120),Z2373,Z3716⟩,⟨Z512,(R (R Z1632 u28 28) u64 64),(R (R Z2646 u113 113) u123 123),Z3950⟩,⟨(R u15 Z783 15),Z1868,(R (R (R u57 Z2929 57) u58 58) u59 59),(R u15 Z783 15)⟩,⟨Z1038,(R (R Z2141 u44 44) u58 58),Z3437,Z1038⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u21 Z1086 21),Z2251,Z3517⟩,⟨(R Z270 u5 5),Z1447,Z2413,Z3783⟩,⟨(R (R Z590 u28 28) u44 44),Z1732,(R u37 (R u21 Z2720 21) 37),Z4071⟩,⟨Z822,(R u101 Z1937 101),(R (R Z3234 u59 59) u64 64),Z822⟩⟩,⟨⟨(R u1 Z90 1),(R u21 Z1145 21),Z2270,Z3616⟩,⟨(R u1 Z417 1),Z1540,Z2468,Z3835⟩,⟨Z654,Z1791,(R u120 Z2837 120),Z4117⟩,⟨Z921,(R u101 Z1998 101),(R u120 Z3301 120),Z921⟩⟩,⟨⟨Z150,(R Z1205 u56 56),Z2347,Z3665⟩,⟨Z476,(R u91 Z1586 91),(R Z2615 u59 59),(R Z3916 u62 62)⟩,⟨Z720,Z1837,(R u120 Z2906 120),(R Z4152 u62 62)⟩,⟨(R u91 Z982 91),(R u120 Z2054 120),Z3337,(R u91 Z982 91)⟩⟩,⟨⟨Z178,(R u57 Z1245 57),Z2383,Z3722⟩,⟨(R u15 Z519 15),Z1646,Z2657,Z3998⟩,⟨(R u15 Z787 15),(R u37 (R Z1888 u5 5) 37),(R u122 (R u121 Z2976 121) 122),(R u15 Z787 15)⟩,⟨(R u21 Z1044 21),(R Z2165 u105 105),Z3449,(R u21 Z1044 21)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u85 Z1107 85),Z2255,Z3525⟩,⟨Z291,(R (R Z1496 u89 89) u125 125),Z2425,Z3789⟩,⟨(R Z612 u92 92),Z1753,(R (R Z2777 u56 56) u62 62),Z4078⟩,⟨(R Z827 u79 79),Z1958,(R (R Z3258 u123 123) u125 125),(R Z827 u79 79)⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1166 85),Z2276,Z3632⟩,⟨(R u65 Z443 65),Z1547,Z2485,Z3868⟩,⟨(R (R Z668 u69 69) u79 79),Z1800,(R u120 Z2841 120),(R Z4130 u60 60)⟩,⟨Z936,Z2020,Z3306,Z936⟩⟩,⟨⟨Z155,(R u120 Z1217 120),Z2359,Z3689⟩,⟨Z489,(R Z1603 u79 79),(R Z2620 u59 59),Z3928⟩,⟨(R u15 Z748 15),(R Z1844 u44 44),(R u120 Z2910 120),(R Z4158 u62 62)⟩,⟨Z995,(R u57 Z2070 57),Z3351,Z995⟩⟩,⟨⟨Z182,(R Z1309 u28 28),Z2388,Z3746⟩,⟨(R u91 Z541 91),Z1656,(R u120 Z2679 120),(R Z4014 u62 62)⟩,⟨Z794,(R u101 Z1898 101),(R u122 Z3090 122),Z794⟩,⟨(R u21 (R Z1059 u5 5) 21),(R (R Z2194 u44 44) u59 59),Z3458,(R u21 (R Z1059 u5 5) 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u85 Z1069 85),Z2214,Z3506⟩,⟨Z187,(R (R Z1314 u28 28) u58 58),Z2394,Z3762⟩,⟨(R u91 Z554 91),(R u37 (R u1 Z1677 1) 37),(R u120 Z2686 120),(R Z4047 u60 60)⟩,⟨Z815,(R u37 Z1910 37),(R u122 Z3196 122),Z815⟩⟩,⟨⟨(R u65 Z64 65),Z1129,Z2263,Z3566⟩,⟨(R (R Z352 u69 69) u79 79),Z1517,Z2435,Z3813⟩,⟨(R Z617 u92 92),Z1771,Z2799,Z4104⟩,⟨Z894,(R u37 Z1969 37),Z3293,Z894⟩⟩,⟨⟨(R u65 Z126 65),Z1187,(R u101 Z2317 101),Z3652⟩,⟨Z465,Z1562,Z2557,Z3883⟩,⟨Z697,Z1814,(R u120 Z2888 120),(R Z4138 u60 60)⟩,⟨(R Z962 u27 27),(R u120 Z2043 120),Z3319,(R Z962 u27 27)⟩⟩,⟨⟨Z161,(R u120 Z1223 120),Z2370,Z3712⟩,⟨Z508,(R (R Z1629 u28 28) u64 64),(R (R Z2642 u113 113) u123 123),(R Z3938 u62 62)⟩,⟨(R u15 Z780 15),Z1865,(R u57 Z2926 57),(R u15 Z780 15)⟩,⟨Z1019,Z2135,Z3433,Z1019⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u21 Z1080 21),(R (R Z2220 u105 105) u123 123),Z3512⟩,⟨Z258,(R (R (R u91 (R Z1390 u89 89) 91) u92 92) u123 123),(R u15 Z2401 15),Z3776⟩,⟨(R Z587 u44 44),Z1723,Z2693,Z4068⟩,⟨Z819,(R u101 Z1932 101),(R Z3208 u125 125),Z819⟩⟩,⟨⟨(R u65 Z70 65),(R u21 Z1133 21),Z2267,Z3613⟩,⟨Z402,Z1536,(R (R Z2460 u44 44) u64 64),Z3824⟩,⟨(R Z643 u5 5),Z1782,Z2824,Z4113⟩,⟨Z902,(R u101 Z1987 101),Z3297,Z902⟩⟩,⟨⟨Z141,Z1194,Z2336,Z3658⟩,⟨Z473,(R u91 Z1580 91),(R Z2567 u58 58),Z3903⟩,⟨Z711,Z1824,(R u120 Z2897 120),(R Z4146 u62 62)⟩,⟨(R u91 Z971 91),(R u120 Z2051 120),Z3325,(R u91 Z971 91)⟩⟩,⟨⟨Z172,(R u120 Z1228 120),Z2375,Z3718⟩,⟨(R u15 Z513 15),Z1634,Z2647,(R Z3958 u60 60)⟩,⟨(R u15 Z784 15),Z1869,(R u122 (R u121 Z2973 121) 122),(R u15 Z784 15)⟩,⟨(R Z1039 u92 92),(R Z2142 u58 58),Z3439,(R Z1039 u92 92)⟩⟩⟩,⟨⟨⟨Z35,(R u85 Z1103 85),Z2252,Z3519⟩,⟨Z284,(R u85 Z1475 85),Z2414,Z3784⟩,⟨(R (R Z591 u28 28) u44 44),Z1735,(R u101 (R u85 Z2736 85) 101),Z4072⟩,⟨Z823,(R u101 Z1938 101),(R (R Z3236 u59 59) u64 64),Z823⟩⟩,⟨⟨(R u1 Z92 1),(R u85 Z1156 85),Z2271,Z3618⟩,⟨(R u1 Z421 1),Z1541,Z2474,Z3854⟩,⟨Z663,Z1796,(R u120 Z2838 120),(R Z4121 u60 60)⟩,⟨Z925,Z2009,Z3303,Z925⟩⟩,⟨⟨Z151,Z1213,(R Z2353 u62 62),Z3666⟩,⟨Z478,Z1588,(R Z2616 u59 59),Z3918⟩,⟨Z722,(R Z1839 u44 44),(R u120 Z2907 120),Z4153⟩,⟨Z985,(R u120 Z2056 120),Z3338,Z985⟩⟩,⟨⟨Z179,Z1288,Z2385,Z3724⟩,⟨Z521,Z1647,Z2663,(R Z4011 u60 60)⟩,⟨Z789,(R u101 Z1889 101),(R u122 (R u121 Z2977 121) 122),Z789⟩,⟨(R u21 Z1046 21),Z2170,Z3451,(R u21 Z1046 21)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u85 Z1109 85),Z2256,Z3545⟩,⟨(R Z296 u69 69),Z1500,(R Z2430 u79 79),Z3791⟩,⟨Z613,Z1759,(R u120 Z2790 120),(R Z4097 u60 60)⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1959 37),(R (R Z3259 u123 123) u125 125),(R u21 (R u1 Z842 1) 21)⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1167 85),(R u37 Z2285 37),Z3635⟩,⟨(R (R Z455 u89 89) u105 105),Z1553,Z2486,Z3875⟩,⟨(R (R Z670 u69 69) u79 79),Z1801,Z2849,(R Z4131 u62 62)⟩,⟨Z943,Z2022,(R u120 Z3307 120),Z943⟩⟩,⟨⟨Z156,Z1219,Z2361,Z3696⟩,⟨Z492,Z1606,Z2626,Z3929⟩,⟨(R u15 Z749 15),Z1849,(R u120 Z2911 120),(R Z4159 u62 62)⟩,⟨Z1008,(R u57 Z2074 57),Z3375,Z1008⟩⟩,⟨⟨Z183,(R (R Z1310 u28 28) u58 58),(R u15 Z2389 15),Z3756⟩,⟨Z542,(R Z1657 u92 92),(R u120 Z2680 120),(R Z4031 u60 60)⟩,⟨Z795,(R u101 (R Z1904 u69 69) 101),(R (R Z3103 u92 92) u123 123),Z795⟩,⟨(R u85 Z1060 85),(R (R Z2195 u44 44) u59 59),Z3460,(R u85 Z1060 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
