import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1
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
private def s2693902 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 15301640227) (lf 286725) (lf 286725)) (lf 8560081976655523119240) (lf 123709085573265) (lf 1859763)) (node (node (lf 112710479126669) (lf 14362894422) (lf 112710479126669) (lf 112710479126669)) (lf 3557187603) (lf 15101305037) (lf 1157561459784024256)) (node (lf 118209782145171) (lf 7084401006900703232156) (lf 13208364209916567371846) (lf 3244363)) (node (lf 15100813471) (lf 14027382981) (lf 132507057823949) (lf 86871082516496))) (node (node (node (lf 4630683653) (lf 11274838056) (lf 4630683653) (lf 4630683653)) (lf 7315234853) (lf 1794259) (lf 16577781943)) (node (node (lf 6493974569610265067656) (lf 125358687682646) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12819292327) (lf 6510338127) (lf 3178773)) (node (lf 10404369013426366930962) (lf 864796144299327646) (lf 66528037642343) (lf 3514795)) (node (lf 1351843) (lf 1925325) (lf 7584210991) (lf 86871887822876))) (node (node (node (lf 1543626759) (lf 123157382692916) (lf 1543626759) (lf 1543626759)) (lf 7449468967) (lf 52232641470535) (lf 68727732019261)) (node (node (lf 7748434236364146507923) (lf 15772450916) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 4228358203) (lf 1004422578034032798) (lf 3195179)) (node (lf 6936696433977169445004) (lf 581699) (lf 136904835915945) (lf 3285391)) (node (lf 125906229436549) (lf 14832738501) (lf 13577312605488242360368) (lf 138548935098396))) (node (node (node (lf 1188959098322862084) (lf 1925302) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 62126769446957) (lf 16846151899) (lf 7449862207)) (node (node (lf 12147990677) (lf 138554572243056) (lf 12147990677) (lf 12147990677)) (lf 68723839311901) (lf 1876069) (lf 3440961)) (node (lf 1318945) (lf 15369543813) (lf 1941739) (lf 3539321)) (node (lf 6715398561535624495238) (lf 14027448463) (lf 1007667) (lf 138549069316126)))) (node (node (node (node (lf 1106053) (lf 1925155) (lf 1106053) (lf 1106053)) (lf 1417379) (lf 14027432081) (lf 16712114405)) (node (node (lf 9961593105863934074886) (lf 15302418532) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 12550856883) (lf 123709890863261) (lf 3252619)) (node (lf 118209782145159) (lf 1564735) (lf 128108608413863) (lf 3359063)) (node (lf 15100813469) (lf 15637995657) (lf 132507057627309) (lf 98965710602256))) (node (node (node (lf 11074084997) (lf 125355600674856) (lf 11074084997) (lf 11074084997)) (lf 15906250925) (lf 14832787605) (lf 17249018101)) (node (node (lf 7674638256168252850312) (lf 131955757547606) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1499317) (lf 6376054863) (lf 3522845)) (node (lf 102815008776339) (lf 35738356260897) (lf 66527500738601) (lf 3457381)) (node (lf 1351717) (lf 1794243) (lf 132507192058063) (lf 98966515908636))) (node (node (node (lf 4765048839) (lf 15772057652) (lf 4765048839) (lf 4765048839)) (lf 11879702671) (lf 1108007568553951382) (lf 1711436586065559612)) (node (node (lf 1243008891726479364) (lf 15435915366) (lf 1243008891726479364) (lf 1243008891726479364)) (lf 9224227824150620029082) (lf 6510321697) (lf 3326251)) (node (lf 1302559) (lf 1630403) (lf 132506789388457) (lf 3441009)) (node (lf 1368103) (lf 14832738445) (lf 141303419363537) (lf 98966650126366))) (node (node (node (lf 1122439) (lf 12885450816) (lf 1122439) (lf 1122439)) (lf 62126769446929) (lf 68725987057755) (lf 210014103650366)) (node (lf 47830836371463) (lf 68723570745373) (lf 13134550210374361710628) (lf 3547567)) (node (lf 35736342749201) (lf 12027664488512300269574) (lf 1941613) (lf 3391869)) (node (lf 26940786663461) (lf 16040845519) (lf 2023669) (lf 12080930868)))) (node (node (node (node (lf 1204359) (lf 16107462768) (lf 1204359) (lf 1204359)) (lf 1532079) (lf 15101206673) (lf 16980549813)) (node (node (lf 113810124972175) (lf 1925315) (lf 113810124972175) (lf 113810124972175)) (lf 1387141674136125476) (lf 16980353181) (lf 3391749)) (node (lf 1237129) (lf 4228341791) (lf 8781695141208057757862) (lf 3277145)) (node (lf 15100813457) (lf 1044949476048404616) (lf 8855504637150434525356) (lf 13087408144))) (node (node (node (lf 13221601413) (lf 131952670539816) (lf 13221601413) (lf 13221601413)) (lf 12684992653) (lf 120960373522580) (lf 1024123)) (node (node (lf 1812111379) (lf 126458870415456) (lf 1812111379) (lf 1812111379)) (lf 2039991) (lf 123710025195679) (lf 3211559)) (node (lf 981886983952621714) (lf 1441187619047702560) (lf 13282196226605860028456) (lf 3178857)) (node (lf 55528894308389) (lf 7315529805) (lf 1080995317913796814) (lf 13087506460))) (node (node (node (lf 10134610055) (lf 12886392896) (lf 10134610055) (lf 10134610055)) (lf 1450033) (lf 23086432342) (lf 141304224653533)) (node (node (lf 99516339626131) (lf 138553901154406) (lf 99516339626131) (lf 99516339626131)) (lf 33539064504349) (lf 1153045214564942032) (lf 3473717)) (node (lf 105014032031887) (lf 1459208065340948484) (lf 16175145129) (lf 3391859)) (node (lf 10847144907794593103878) (lf 5436465223) (lf 9445818464107210014928) (lf 13087522846))) (node (node (node (lf 11342520453) (lf 125357211287616) (lf 11342520453) (lf 11342520453)) (lf 97318390276241) (lf 68725987057693) (lf 141304224686273)) (node (lf 10671546503) (lf 139100906021045) (lf 9003074085041039229124) (lf 3293509)) (node (lf 53328528777233) (lf 15503909063) (lf 68727060930637) (lf 3506557)) (node (lf 10920940888539839889416) (lf 1712209) (lf 2007219) (lf 12886237248)))) (node (node (node (node (lf 1597587) (lf 16912769148) (lf 1597587) (lf 1597587)) (lf 1417261) (lf 1728595) (lf 16712130791)) (node (node (lf 927837190414786694) (lf 16644595832) (lf 927837190414786694) (lf 927837190414786694)) (lf 1387141674136010772) (lf 6510338139) (lf 3383707)) (node (lf 1319049) (lf 106115691307167) (lf 1908841) (lf 3318163)) (node (lf 303139) (lf 12175328519692063703106) (lf 7584211047) (lf 15771762704))) (node (node (node (lf 7231862348606289805445) (lf 105565196386356) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 3288719399) (lf 134155184144532) (lf 1007675)) (node (node (lf 12013707411) (lf 136354475212896) (lf 12013707411) (lf 12013707411)) (lf 1581225) (lf 122610245099679) (lf 3424553)) (node (lf 51131384569877) (lf 17248559295) (lf 136905372803303) (lf 3342701)) (node (lf 88255274378863047984037892) (lf 14027432133) (lf 62129856913489) (lf 126454307012636))) (node (node (node (lf 13355901063) (lf 15033876576) (lf 13355901063) (lf 13355901063)) (lf 35737416605737) (lf 14967087323) (lf 9445872513900345000124)) (node (node (lf 1286293) (lf 16644923512) (lf 1286293) (lf 1286293)) (lf 35738221977629) (lf 1153045214430625952) (lf 3211583)) (node (lf 8191075032088930599054) (lf 1876165) (lf 893035) (lf 3424633)) (node (lf 100617059360903) (lf 7449731087) (lf 9445818464106941382832) (lf 126454441230366))) (node (node (node (lf 1187977) (lf 131954281152576) (lf 1187977) (lf 1187977)) (lf 7084346957107568115856) (lf 139103322218715) (lf 141303419248833)) (node (lf 14429642887) (lf 139101174472861) (lf 9003074083391570215076) (lf 3227975)) (node (lf 88521357631633) (lf 118211393151111) (lf 110016382146554406048989228) (lf 3408255)) (node (lf 11879653543) (lf 15101206735) (lf 2056419) (lf 14362001443))))) (node (node (node (node (node (lf 286727) (lf 15302156388) (lf 286727) (lf 286727)) (lf 385069) (lf 132505178595473) (lf 1728691)) (node (node (lf 112711552966797) (lf 15033172035) (lf 112711552966797) (lf 112711552966797)) (lf 12282405043) (lf 16980386013) (lf 3162371)) (node (lf 100615985488007) (lf 9298023808194401697964) (lf 13208364209916567371814) (lf 3293515)) (node (lf 123705863954577) (lf 15637995717) (lf 132507057823917) (lf 9663963152))) (node (node (node (lf 78582687194285503361908741) (lf 13087604776) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 11879686309) (lf 1728659) (lf 16577650871)) (node (node (lf 7674566190327676371080) (lf 126458199326806) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12282290327) (lf 6510338079) (lf 3277077)) (node (lf 87421711769747) (lf 864796144299262110) (lf 66527500754985) (lf 3375461)) (node (lf 1368227) (lf 1695939) (lf 7449927759) (lf 10469269532))) (node (node (node (lf 4764852231) (lf 125356405981236) (lf 4764852231) (lf 4764852231)) (lf 7449600047) (lf 12617996332616565440534) (lf 68726792364093)) (node (node (lf 1220629) (lf 131956697071716) (lf 1220629) (lf 1220629)) (lf 12819341499) (lf 1843297) (lf 3244331)) (node (lf 8117288054694580748428) (lf 680003) (lf 15638257833) (lf 3342703)) (node (lf 6641602578041397330052) (lf 15906480325) (lf 13577312604388730732592) (lf 10603487262))) (node (node (node (lf 9731907719) (lf 16107618416) (lf 9731907719) (lf 9731907719)) (lf 35737416572945) (lf 14967070875) (lf 210014909087838)) (node (node (lf 12147925125) (lf 138555109113976) (lf 12147925125) (lf 12147925125)) (lf 33538661785629) (lf 59930162274341) (lf 3473729)) (node (lf 18144022470673) (lf 1630279) (lf 1958123) (lf 3187075)) (node (lf 8486322024707362447522) (lf 14966972615) (lf 811091) (lf 11274616867)))) (node (node (node (node (lf 1204357) (lf 1335403) (lf 1204357) (lf 1204357)) (lf 1532077) (lf 132506252353741) (lf 2040053)) (node (node (lf 87420906365063) (lf 15435874371) (lf 87420906365063) (lf 87420906365063)) (lf 12282388627) (lf 139103322218653) (lf 3293443)) (node (lf 10805764245) (lf 4362592315) (lf 131407143297191) (lf 3178841)) (node (lf 123705863938193) (lf 15638077637) (lf 139104127590605) (lf 12214992912))) (node (node (node (lf 13221568645) (lf 126455112319016) (lf 13221568645) (lf 13221568645)) (lf 12684992677) (lf 14161584277) (lf 17249018089)) (node (node (lf 7674638256168252833928) (lf 136353804124246) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1581239) (lf 6376054815) (lf 3359007)) (node (lf 120407194820755) (lf 35738356162593) (lf 66528037642281) (lf 3539301)) (node (lf 29140078370853) (lf 1053962173398220994) (lf 132507192058031) (lf 12215091228))) (node (node (node (lf 10134560903) (lf 131953475846196) (lf 10134560903) (lf 10134560903)) (lf 11745419407) (lf 1108003719927611542) (lf 14020088513050138345532)) (node (node (lf 10537312403) (lf 15772467302) (lf 10537312403) (lf 10537312403)) (lf 1548349) (lf 12986944728738600452128) (lf 3375413)) (node (lf 86441664369572614550798358) (lf 1728707) (lf 16712016101) (lf 3457393)) (node (lf 56628003282983) (lf 15906480269) (lf 141303419347177) (lf 12215107614))) (node (node (node (lf 11342520455) (lf 13087801408) (lf 11342520455) (lf 11342520455)) (lf 97318524493969) (lf 68725718605853) (lf 141304224751857)) (node (lf 10671546515) (lf 95507501207548606221221916) (lf 13134568226422339960868) (lf 3178821)) (node (lf 53328528793617) (lf 14430101703) (lf 68727060930661) (lf 3416479)) (node (lf 26940786663433) (lf 14966972559) (lf 2056437) (lf 1490979)))) (node (node (node (node (lf 1335431) (lf 16643981347) (lf 1335431) (lf 1335431)) (lf 1925295) (lf 16174948497) (lf 2007269)) (node (node (lf 96217938911367) (lf 16107044931) (lf 96217938911367) (lf 96217938911367)) (lf 1387141674136125460) (lf 139103053652125) (lf 3416479)) (node (lf 10805747849) (lf 4228243487) (lf 9076843046387410583718) (lf 3342681)) (node (lf 15101075617) (lf 127556637982856) (lf 9298240007368015970476) (lf 117657408552976))) (node (node (node (lf 11074183301) (lf 136350717116456) (lf 11074183301) (lf 11074183301)) (lf 15906349229) (lf 134155184259220) (lf 8389615707)) (node (node (lf 82814444134824463330082835) (lf 15033262176) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1581237) (lf 123710025162959) (lf 3227943)) (node (lf 1286173) (lf 1441187619047604256) (lf 132506789404901) (lf 3260777)) (node (lf 55528088969221) (lf 5436448781) (lf 1080995317913600174) (lf 117658213859356))) (node (node (node (lf 11208351879) (lf 1491011) (lf 11208351879) (lf 11208351879)) (lf 35737416622121) (lf 6376104027) (lf 139104127525053)) (node (node (lf 10537312403) (lf 16107044971) (lf 10537312403) (lf 10537312403)) (lf 68723570860085) (lf 1013431976714698912) (lf 3506485)) (node (lf 122606218043535) (lf 1679557) (lf 16712016041) (lf 3252619)) (node (lf 127005338443943) (lf 6376005711) (lf 9445818464107210014896) (lf 117658348077086))) (node (node (node (lf 1122437) (lf 126456722931776) (lf 1122437) (lf 1122437)) (lf 132504104607917) (lf 68725718491165) (lf 141304224555201)) (node (lf 12282224791) (lf 139100906021021) (lf 9003074085041039229092) (lf 3342661)) (node (lf 53330676293661) (lf 14430036103) (lf 68727060930605) (lf 3539325)) (node (lf 10920940892388331929608) (lf 62128917192783) (lf 2056439) (lf 1597475)))) (node (node (node (node (lf 873787397950718084) (lf 98967321215016) (lf 873787397950718084) (lf 873787397950718084)) (lf 3288703013) (lf 5839151123) (lf 16712130775)) (node (node (lf 927837191354310790) (lf 16912449603) (lf 927837191354310790) (lf 927837191354310790)) (lf 12148056213) (lf 53332690034719) (lf 3178761)) (node (lf 87970997764232) (lf 105015911309471) (lf 62129454243941) (lf 3408225)) (node (lf 319523) (lf 1695949) (lf 62129856897103) (lf 131951059927056))) (node (node (node (lf 1105927) (lf 12080144436) (lf 1105927) (lf 1105927)) (lf 4228259887) (lf 1761367) (lf 16980599003)) (node (node (lf 14161191059) (lf 138553498501216) (lf 14161191059) (lf 14161191059)) (lf 2040001) (lf 122609976598687) (lf 3457321)) (node (lf 85837127663781805736280076) (lf 17248559265) (lf 16175145191) (lf 3162479)) (node (lf 125905692598437) (lf 14832771277) (lf 62129722499121) (lf 15771861020))) (node (node (node (lf 13356032135) (lf 15302312036) (lf 13356032135) (lf 13356032135)) (lf 26941055115281) (lf 16846135515) (lf 9445872513899808129212)) (node (node (lf 1220741) (lf 16912449643) (lf 1220741) (lf 1220741)) (lf 68723839311925) (lf 1859683) (lf 3277119)) (node (lf 8191210140627843104918) (lf 1613957) (lf 909419) (lf 3449251)) (node (lf 127005875364007) (lf 14027448519) (lf 9445818463007429755056) (lf 15771877406))) (node (node (node (lf 1384585) (lf 136352327729216) (lf 1384585) (lf 1384585)) (lf 8855301943827497320616) (lf 123709890977949) (lf 1157563659344281792)) (node (lf 14429905047) (lf 139100905971885) (lf 9003074085041038983332) (lf 3293511)) (node (lf 123705863954589) (lf 127007486173319) (lf 110016824881924623630434348) (lf 3441023)) (node (lf 128104984289447) (lf 16174948559) (lf 2056403) (lf 14362632278))))) (node (node (node (node (node (lf 286739) (lf 15435874339) (lf 286739) (lf 286739)) (lf 10994736881380318609442) (lf 15101206733) (lf 9224480056518695862450)) (node (node (lf 918828891648401540) (lf 15033983072) (lf 918828891648401540) (lf 918828891648401540)) (lf 12550840499) (lf 15101304989) (lf 3187075)) (node (lf 118208171532423) (lf 9298023808194401697948) (lf 13208337187768711561254) (lf 3342667)) (node (lf 10805813393) (lf 13356277897) (lf 139104396091597) (lf 10939924496))) (node (node (node (lf 9463472261) (lf 117659019165736) (lf 9463472261) (lf 9463472261)) (lf 12685025453) (lf 14698602707) (lf 2039929)) (node (node (lf 7674638247921714299016) (lf 14362173526) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 9076653868811560468630) (lf 6376087639) (lf 3162395)) (node (lf 102815008792731) (lf 864796144030826654) (lf 66528037642341) (lf 3391845)) (node (lf 1466531) (lf 1794255) (lf 7449927727) (lf 10940022812))) (node (node (node (lf 2617434119) (lf 126455917625396) (lf 2617434119) (lf 2617434119)) (lf 7449468943) (lf 1108007568553951430) (lf 1711436586065690716)) (node (node (lf 29139004465171) (lf 136354743648356) (lf 29139004465171) (lf 29139004465171)) (lf 12685107355) (lf 6510338141) (lf 3260715)) (node (lf 8117414157133615939732) (lf 811075) (lf 136905372803301) (lf 3375473)) (node (lf 8412490009117514285188) (lf 13758931085) (lf 141303419363565) (lf 10940039198))) (node (node (node (lf 9731907719) (lf 16644489336) (lf 9731907719) (lf 9731907719)) (lf 62126769446953) (lf 9224371956933029675162) (lf 210014909087806)) (node (lf 1237015) (lf 68723570810925) (lf 13134568226422340206660) (lf 3506497)) (node (lf 35736342749213) (lf 56630687948871) (lf 1925347) (lf 3219847)) (node (lf 8486285992611741450374) (lf 16040714439) (lf 811059) (lf 11275624488)))) (node (node (node (node (lf 1335429) (lf 1925283) (lf 1335429) (lf 1335429)) (lf 1925293) (lf 132505178579089) (lf 16980549861)) (node (node (lf 113809185431687) (lf 15436636262) (lf 113809185431687) (lf 113809185431687)) (lf 1482805) (lf 16980353229) (lf 3326211)) (node (lf 10134659209) (lf 4362592303) (lf 9076870068535266394310) (lf 3211609)) (node (lf 123708011454621) (lf 127557309087940) (lf 139104127590573) (lf 105562780467216))) (node (node (node (lf 10000375941) (lf 11275165736) (lf 10000375941) (lf 10000375941)) (lf 11611185293) (lf 14832672917) (lf 1153058410315284712)) (node (node (lf 1204243) (lf 138552827412566) (lf 1204243) (lf 1204243)) (lf 1499305) (lf 6375989279) (lf 3178789)) (node (lf 981886983952629915) (lf 11806208975238779502624) (lf 13282196226605860044900) (lf 3359079)) (node (lf 55528357437477) (lf 5436448837) (lf 132507191861423) (lf 105563585773596))) (node (node (node (lf 11208302727) (lf 136351522422836) (lf 11208302727) (lf 11208302727)) (lf 16040452263) (lf 1108007568553853078) (lf 14020088513050138345532)) (node (node (lf 12147925139) (lf 131956831289446) (lf 12147925139) (lf 12147925139)) (lf 35738222026805) (lf 141302345490653) (lf 3391797)) (node (lf 86441664369572614550798350) (lf 1859779) (lf 15638241449) (lf 3482023)) (node (lf 56627600613383) (lf 8707854109071898083468) (lf 141303419314353) (lf 105563719991326))) (node (node (node (lf 9731907717) (lf 117660629778496) (lf 9731907717) (lf 9731907717)) (lf 132504104607919) (lf 68725987057741) (lf 141304224751841)) (node (lf 12282159251) (lf 139101174472891) (lf 130307766132933) (lf 3227973)) (node (lf 53330676293663) (lf 15503843527) (lf 62129722662989) (lf 3441021)) (node (lf 10920688686960707141640) (lf 16040714383) (lf 2007267) (lf 1491107)))) (node (node (node (node (lf 1597575) (lf 16644333688) (lf 1597575) (lf 1597575)) (lf 1925307) (lf 132506252353681) (lf 16443547829)) (node (node (lf 113810124955783) (lf 16107724912) (lf 113810124955783) (lf 113810124955783)) (lf 1387137825643986964) (lf 9298167940976811278492) (lf 3482023)) (node (lf 1319061) (lf 11732417495893935505438) (lf 9076870068535266164902) (lf 3391835)) (node (lf 8265006124671624773776) (lf 127557309087880) (lf 9298226494919463764140) (lf 123154966773776))) (node (node (node (lf 13221666949) (lf 138549740404776) (lf 13221666949) (lf 13221666949)) (lf 15906218125) (lf 134154513055892) (lf 8389615675)) (node (node (lf 10134659219) (lf 15772418144) (lf 10134659219) (lf 10134659219)) (lf 1482921) (lf 123710025162911) (lf 3309863)) (node (lf 51129237069845) (lf 1441187618913386528) (lf 136904835916005) (lf 3178861)) (node (lf 55528894341157) (lf 7315497029) (lf 1076488969238724782) (lf 123155772080156))) (node (node (node (lf 13355835527) (lf 1597622) (lf 13355835527) (lf 13355835527)) (lf 26941189333009) (lf 6241869907) (lf 9445872513900345131228)) (node (node (lf 12147925139) (lf 16108052592) (lf 12147925139) (lf 12147925139)) (lf 68723570860061) (lf 1153045214564941984) (lf 3522869)) (node (lf 122608365592719) (lf 15369609413) (lf 9150666052579048063144) (lf 3375481)) (node (lf 127005875314855) (lf 7449747535) (lf 8892402629997261095088) (lf 123155906297886))) (node (node (node (lf 11342520453) (lf 12885778496) (lf 11342520453) (lf 11342520453)) (lf 132503030833297) (lf 12839366271999406604316) (lf 141303956250849)) (node (lf 14429708439) (lf 139101174472885) (lf 8707908163813707907236) (lf 3162439)) (node (lf 53330676293649) (lf 15503777927) (lf 68726792429645) (lf 3359103)) (node (lf 10920940892388331913224) (lf 62128917192781) (lf 2023651) (lf 1335363)))) (node (node (node (node (lf 1089541) (lf 12215189544) (lf 1089541) (lf 1089541)) (lf 4094042157) (lf 12470404365078690807826) (lf 16712130743)) (node (node (lf 1187857) (lf 16913031292) (lf 1187857) (lf 1187857)) (lf 103915996881045) (lf 6510338135) (lf 3244303)) (node (lf 1269787) (lf 105015642808479) (lf 66527500755045) (lf 3473761)) (node (lf 417827) (lf 1679555) (lf 62129856897071) (lf 136349106503696))) (node (node (node (lf 1543577607) (lf 13087703092) (lf 1543577607) (lf 1543577607)) (lf 7449485359) (lf 6376054855) (lf 16980598971)) (node (node (lf 10403111059) (lf 126459138850916) (lf 10403111059) (lf 10403111059)) (lf 2039977) (lf 1008928926708973774) (lf 3522857)) (node (lf 121506572230805) (lf 1597507) (lf 132506789404841) (lf 3211631)) (node (lf 125905424130181) (lf 15906513101) (lf 13577312605488510992464) (lf 131951865233436))) (node (node (node (lf 7305658333200028598407) (lf 15436529766) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 62125695672361) (lf 14832853147) (lf 9335178535360133824700)) (node (node (lf 1482901) (lf 16913358972) (lf 1482901) (lf 1482901)) (lf 35738221912093) (lf 6913040483) (lf 3375425)) (node (lf 8191210140627843072142) (lf 15369543813) (lf 876643) (lf 3473785)) (node (lf 127005338427527) (lf 14966989007) (lf 1007715) (lf 131951999451166))) (node (node (node (lf 42333143965709) (lf 138551351017536) (lf 42333143965709) (lf 42333143965709)) (lf 1466419) (lf 16980353243) (lf 1157563659344150720)) (node (lf 100615985488019) (lf 139100905971869) (lf 1892455) (lf 3162443)) (node (lf 10805829777) (lf 127008023044231) (lf 110016824868412175078228012) (lf 3539327)) (node (lf 11342766217) (lf 14027448465) (lf 2056371) (lf 15033172003))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 15436374118) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1433773) (lf 16174948557) (lf 16980582645)) (node (node (lf 918828892453707908) (lf 15301640259) (lf 918828892453707908) (lf 918828892453707908)) (lf 12148170899) (lf 139103322218701) (lf 3227907)) (node (lf 118209782210711) (lf 9298023808193998979228) (lf 13208364209916567142438) (lf 3227987)) (node (lf 12953329821) (lf 15638077639) (lf 139104396091565) (lf 92368640737296))) (node (node (node (lf 10000343173) (lf 123156577386536) (lf 10000343173) (lf 10000343173)) (lf 11879686285) (lf 14430134419) (lf 25233924200)) (node (node (lf 7674638256168252850316) (lf 15772336214) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12953510069) (lf 6376087583) (lf 3391773)) (node (lf 120407194837147) (lf 1581121) (lf 62129454227497) (lf 3424613)) (node (lf 1859747) (lf 1925327) (lf 110620845065368920025317422) (lf 92369446043676))) (node (node (node (lf 4764917767) (lf 12080472116) (lf 4764917767) (lf 4764917767)) (lf 11879702695) (lf 999917328870719638) (lf 1711436586065690684)) (node (node (lf 29139004465157) (lf 138553766936676) (lf 29139004465157) (lf 29139004465157)) (lf 12819325083) (lf 53332690051153) (lf 3309867)) (node (lf 8117414157133615890572) (lf 1614019) (lf 16175145189) (lf 3408241)) (node (lf 8412526037914533249156) (lf 15906611405) (lf 132507192107217) (lf 92369580261406))) (node (node (node (lf 11342520455) (lf 16912924796) (lf 11342520455) (lf 11342520455)) (lf 62125695639569) (lf 1810525) (lf 210014908956734)) (node (lf 47830836371475) (lf 68723570810909) (lf 13134568226422340206628) (lf 3522881)) (node (lf 53328528793629) (lf 56630687883271) (lf 2056427) (lf 3375485)) (node (lf 1384489) (lf 13893165199) (lf 1666398938913718322) (lf 12080021539)))) (node (node (node (node (lf 1597573) (lf 16107044899) (lf 1597573) (lf 1597573)) (lf 1433763) (lf 16175079633) (lf 2072821)) (node (node (lf 96217938927759) (lf 1925187) (lf 96217938927759) (lf 96217938927759)) (lf 33538661834789) (lf 14832738461) (lf 3350935)) (node (lf 1319063) (lf 4362592287) (lf 9076870068535266394278) (lf 3227993)) (node (lf 12953329809) (lf 114362498449544) (lf 130307497500845) (lf 9664225296))) (node (node (node (lf 11074117765) (lf 15771959336) (lf 11074117765) (lf 11074117765)) (lf 15906218149) (lf 134155184259268) (lf 2056315)) (node (node (lf 1543675923) (lf 125359358771296) (lf 1543675923) (lf 1543675923)) (lf 16711606441) (lf 123710025195735) (lf 3195173)) (node (lf 981886983818403986) (lf 1441187619047702576) (lf 13282196226605860044840) (lf 3457383)) (node (lf 29139809902597) (lf 6241787981) (lf 131407143362735) (lf 10469531676))) (node (node (node (lf 13355786375) (lf 138550545711156) (lf 13355786375) (lf 13355786375)) (lf 12819226767) (lf 8120967255) (lf 1711436585126035516)) (node (node (lf 1220755) (lf 136354877866086) (lf 1220755) (lf 1220755)) (lf 68723839311931) (lf 141302345474257) (lf 3424565)) (node (lf 86441664369572614550765582) (lf 1613893) (lf 16712081641) (lf 3359091)) (node (lf 10846892702916925472774) (lf 1695823) (lf 132506789224625) (lf 10603749406))) (node (node (node (lf 9731907717) (lf 123158187999296) (lf 9731907717) (lf 9731907717)) (lf 132503030849681) (lf 53332555702301) (lf 141304224686305)) (node (lf 14429642899) (lf 103916399665309) (lf 130307497435301) (lf 3260741)) (node (lf 35736342732817) (lf 13893165191) (lf 62129722662957) (lf 3473789)) (node (lf 10920940892388331929636) (lf 8781650092566125265038) (lf 2007251) (lf 12885426211)))) (node (node (node (node (lf 1335443) (lf 16912449571) (lf 1335443) (lf 1335443)) (lf 1053944579064430754) (lf 8855446076609906966672) (lf 2007221)) (node (node (lf 113811198828687) (lf 16643981379) (lf 113811198828687) (lf 113811198828687)) (lf 11363464594523139899412) (lf 1826911) (lf 3547567)) (node (lf 1220745) (lf 106115691405471) (lf 9076870067985174806694) (lf 3244381)) (node (lf 1335331) (lf 127557309071496) (lf 1957999) (lf 125353990062096))) (node (node (node (lf 13221798021) (lf 12215287860) (lf 13221798021) (lf 13221798021)) (lf 8707709976289488437388) (lf 1098999269451923604) (lf 1007707)) (node (node (lf 10403094675) (lf 131956428636256) (lf 10403094675) (lf 10403094675)) (lf 2039989) (lf 123710025097375) (lf 3408169)) (node (lf 51129505521685) (lf 12953575601) (lf 15638257893) (lf 3309933)) (node (lf 55528894275589) (lf 7315628109) (lf 1974385) (lf 125354795368476))) (node (node (node (lf 11208417415) (lf 14362787926) (lf 11208417415) (lf 11208417415)) (lf 62125695688745) (lf 104576584825608357357961242) (lf 9445872513900345131196)) (node (node (lf 10537312389) (lf 16643981419) (lf 10537312389) (lf 10537312389)) (lf 35738221977645) (lf 1153045214564843680) (lf 3178813)) (node (lf 7010483411371519295630) (lf 13758931077) (lf 1925227) (lf 3408249)) (node (lf 127004935774343) (lf 7449731143) (lf 9445818464107209818288) (lf 125354929586206))) (node (node (node (lf 11342585993) (lf 15772155968) (lf 11342585993) (lf 11342585993)) (lf 132503030800529) (lf 15101305051) (lf 141303956119745)) (node (lf 12282159239) (lf 139101174472877) (lf 9003056068993060733092) (lf 3211591)) (node (lf 10805829789) (lf 127008023109831) (lf 68726792429613) (lf 3383707)) (node (lf 11342766245) (lf 53331750395921) (lf 2023635) (lf 1597603)))) (node (node (node (node (lf 2483200005) (lf 105564391079976) (lf 2483200005) (lf 2483200005)) (lf 7315267629) (lf 1761491) (lf 16577781975)) (node (node (lf 44531361882121) (lf 123159664394326) (lf 44531361882121) (lf 44531361882121)) (lf 9002857884217955877012) (lf 53332690001951) (lf 3490067)) (node (lf 17044376608787) (lf 864796144299327662) (lf 57731273498665) (lf 3490145)) (node (lf 811043) (lf 1794253) (lf 7584211023) (lf 138548129792016))) (node (node (node (lf 2617319431) (lf 117659824472116) (lf 2617319431) (lf 2617319431)) (lf 4228243495) (lf 5839052823) (lf 2072701)) (node (node (lf 12013723795) (lf 15301697636) (lf 12013723795) (lf 12013723795)) (lf 1116998272919437480) (lf 1008928926708908190) (lf 3162411)) (node (lf 121506572181645) (lf 565315) (lf 16712016103) (lf 3244399)) (node (lf 125905692565637) (lf 14027432077) (lf 13577312605488510992432) (lf 136349911810076))) (node (node (node (lf 1122313) (lf 1491051) (lf 1122313) (lf 1122313)) (lf 35737416605713) (lf 14967070931) (lf 9445872510601273245884)) (node (node (lf 10537312389) (lf 136355548954736) (lf 10537312389) (lf 10537312389)) (lf 68723839311917) (lf 15504023779) (lf 3408193)) (node (lf 8191210140077751713934) (lf 15369609413) (lf 1007723) (lf 3506553)) (node (lf 127005875298439) (lf 16040730831) (lf 1007699) (lf 136350046027806))) (node (node (node (lf 86321394720901) (lf 14362001475) (lf 86321394720901) (lf 86321394720901)) (lf 3959857203) (lf 14832853149) (lf 1157563658807279808)) (node (lf 118208171532435) (lf 139100905906333) (lf 61029808365607) (lf 3195211)) (node (lf 12953329823) (lf 8486466157489704943750) (lf 139104396091621) (lf 85771570872336)) (node (lf 15637815465) (lf 132506252353743) (lf 1859795) (lf 15033720928))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2396436844f10dd 0x215c473c44f10b1 0x197424887be91d3 0x199a475c2cb05b2) (w 0x177c33348ed8c62 0x1a4039801a8bbf 0x1c963b5872491df 0x196a478c3c50109)) (q (w 0x1c2232dc65f0bd6 0x1dac3b4465f8eee 0x13ea479c71b0e13 0x199227ac4f50bda) (w 0x23405244fb8b32 0x4c2046c3ab010e 0x2960a18147058a 0x23d625b84b10755))) (q (q (w 0x10c621c85ef0861 0x195421cc5fb0865 0x1ddc3ba48f78c1e 0x199c47dc76711f3) (w 0x23f631884ab0c92 0x23fe07580f10035 0x111e22385f70899 0x10d2226c4b306d6)) (q (w 0x38e071890186b6 0x19143a3c7090e8d 0xa2409749038b7a 0xaf440f49058516) (w 0xc6410b490790f6 0x13742804317862e 0x1a9e3b586a69213 0x242e3ba87770ea9)))) (q (q (q (w 0x1b7a486c0dd0865 0xaec483490f8ed6 0x244e3b286fe9223 0x241c48882b91065) (w 0x244620784d0920f 0x1d3e34c874f0bcd 0x18b248ac6070c59 0x1dd433349178c16)) (q (w 0x1b3a48cc6dd0d32 0x1c6c26546cf8eb6 0x246e29085c08e37 0x21c248ec37300b9) (w 0x13c248fc81f0a9a 0xab442849218a9a 0x2072492c81f1247 0x2494493c2ab0572))) (q (q (w 0x1c7e390871e924b 0x132a494c90f0d99 0xdc4225492b8e3e 0x24be3188662925b) (w 0x10ba498c4b50891 0x1b7c19a493386a6 0x243630b890c926b 0x1b7249bc373088d)) (q (w 0x147445749398eee 0x1a6436e83329277 0x3743d446998eea 0x24fe1a98430927b) (w 0x206a4a0c40f09b1 0x1ddc3a2494381ba 0x15fc32d49458e5a 0x252606e884a928f))))) (q (q (q (q (w 0x1c0a4a5c5991235 0x8141cc86c70e32 0x253e1b9801a929b 0x1b224a8c2f50cb1) (w 0x10ca364c2050d1e 0x17942744953883e 0xbf4308865892ab 0x25660bb811a92af)) (q (w 0x19a249ec0d91279 0x183c219495b8b32 0x5dc3e3495d8922 0x206c156883692bf) (w 0xad4154881c92c3 0xee41ca496192c2 0x1dac36649638726 0x205444c801a92cb))) (q (q (w 0x20b4156885e9133 0xab415e886492cf 0x25ae2f7865892d3 0x1dd24b6c3730895) (w 0x1a6433449399272 0x25c6494833492df 0x25ce42081931071 0x21ba4a7c349129d)) (q (w 0x1f524bac189030e 0x196a4bbc18902ee 0x1d6c3ac49798ad2 0x189c4bec6e112f7) (w 0x46a4c0c33312ff 0x1ddc39649838312 0x261631b86668e5b 0x8124c3c5e10ccd)))) (q (q (q (w 0x1a543ae46c78d8e 0x246c34ac74b0c4e 0xf0c2e8491b8b32 0x1f143e8801a9313) (w 0x1f4607a80f901de 0x1fec44088ff0fa5 0x1b3c3b648ff8fa2 0x262e3ad876c8d9f)) (q (w 0xa64367c6cf0c91 0x9944b88298931b 0x11c432449718362 0x2646247893e931f) (w 0xd4c1cb83bb0861 0x108421183ab11de 0x16542ea867e91df 0xd641c083ab08fa))) (q (q (w 0x23bc21a843306a6 0x33c00d43818692 0xe061a4838101b6 0x1922477c0790235) (w 0x18c432349938c62 0xac415b8836932b 0x243e4878768932f 0xdb41c049998662)) (q (w 0x142c284805b0346 0x7841038213048e 0x130c15d82b1057a 0x182c316805b0346) (w 0x13da1c0c5090c32 0x1a5c3b9450986b2 0x1b3c148499b8c92 0x1cf2367c2e708e2)))))) (q (q (q (q (q (w 0xcca39ec3991226 0x1a1a489c16d061e 0x267600386c30ea6 0x13c427b822f0b25) (w 0xbee17d8216933f 0xbea35cc75b0d71 0x177427342f185e2 0x26862c584f085f7)) (q (w 0xbce17982ff042d 0x1a324d1c1b109d1 0xa24302468d8d1e 0x269603783968d1f) (w 0x149c4d3c1b103dd 0x26ae31886449353 0x218a4d6c63b0c09 0x19224d7c85b0ad6))) (q (q (w 0x24a419849b19332 0x17424dac2931367 0x1654114c5d90452 0x7e40f049b78ba2) (w 0x243c32349b9848e 0x26ee2b98646921f 0x1a1e3448687000d 0x1f4a344c60909e1)) (q (w 0x1d0a4dec49d0946 0xa0c42449bf8d92 0x1af634b86bc9383 0x81234bc6970da9) (w 0x1b0c10246d5933a 0x26762ee84e48d87 0x1d2a380c7010731 0x1c7638e874b8e9a)))) (q (q (q (w 0x85c0f0863d0d1d 0x1764114824703f2 0x9944d442298346 0x270e2c684f28d1f) (w 0x1a0e3428683000d 0x1aea342c12302b5 0x1da44c946bb8e9a 0x68c4dc49c58d26)) (q (w 0x169c18589be9373 0x26fe33186670486 0x1b9a4e3c36109ed 0x1784324499b9336) (w 0x1da44e5c2931393 0x1a92349c6930d9a 0x48c06046a58ec6 0x108c14586cd81a6))) (q (q (w 0x192e318864a8ed3 0x272a4e6c5e10525 0x28a369c7710da6 0x124421949cb80da) (w 0x274615e8834939f 0x19124d9c9b30521 0x107c22449d38ad6 0x15cc172864693ab)) (q (w 0x272e03f89ca93af 0x2624ecc2c50605 0x98c19a49db8496 0xc14105830693bb) (w 0xc1e1a78430860b 0x1c8a4efc41f0869 0xc3c33347238eee 0x139a4f1c4ab13c3))))) (q (q (q (q (w 0x279e14a89e58bca 0x17662ec83bd0ba5 0x2a24f4c5990b81 0x1664331408f811e) (w 0x1c8e391877493d7 0xe3c1c9840f0aa9 0x27b64c587268eeb 0x12cc22249ef8c8e)) (q (w 0x1094257844493e3 0x404213844a93e7 0x40444c49f58c46 0x27e62ee864493ef) (w 0xf942d949fb89ca 0x168c2d2894c93fb 0x1d263ad874893ff 0x16fa500c5990a01))) (q (q (w 0x17742804a038b32 0x121c20284d8940b 0x1c9e3ad8726940f 0x1f223adc54f11a9) (w 0x23d641e884911ea 0x135a397c74d0e5d 0x12d426b4a0987fe 0xffc25984d69417)) (q (w 0x12bc23d84d4941b 0x28462b58646941f 0x10c2394c74d0e51 0x262c3ac474d88ce) (w 0x284e09282c89317 0x237250ac57f0cad 0x16642814a178cae 0x286e02785129433)))) (q (q (q (w 0x145a50ec0dd0869 0x107c50e4a1f8c3e 0x1a340034a218c2e 0x288e25784468d1b) (w 0x289629585291185 0x140a47ec30f11f9 0xdd41ca4a2789ba 0x1d263a487589453)) (q (w 0x1d6613282630f35 0x1412373c6e90dcd 0x14ec1ca4a2b89ba 0x2ec3024a2d881e) (w 0x28be24184328177 0x28c617b82ed042d 0x10d2519c4df0a19 0x99c43c4a358056))) (q (q (w 0xdd45164a378f1a 0x28ee31889e29473 0x28f643382e10f55 0x1a6651d830f0d31) (w 0x28fe32a85f909f1 0x23c2520c4ab11d9 0x14c4ed48f18062 0x78e0d181e280a7)) (q (w 0x16c22dac5630b69 0xd241bf45b18ac6 0x7860d181e086ff 0x16ca0f2c1a303c9) (w 0x15842c845b38ac6 0x164e2b085928b23 0x7122cac5610b29 0x6840e141c58342))))))) (q (q (q (q (q (q (w 0x71e0d081c68387 0x15f24edc56313f9 0x15642bd457d8ab2 0x15e62ac85788af7) (w 0x7420e7c19b039d 0xd0c20e41d18336 0xda61a083688687 0x169a1a8c33f06a1)) (q (w 0x6640dc441d8ab6 0x142630985088373 0x272a2d3c60d1385 0x184c4e349c3830a) (w 0x272e30b8a1c938f 0x23aa4fec60d147d 0x156c4ff48eb8c1e 0x23600a808c93ff))) (q (q (w 0x8a003c68b000d 0x1a7c05940238d22 0x1a2e35f82048167 0x812348c6c10409) (w 0x1bf41cc42058d8a 0x1afe37f83988d3f 0xe62360c7030731 0x1c1c1a143998e0a)) (q (w 0x115e38a84568687 0x1aaa2f3c7510bcd 0x1dac01146ab8eee 0x115e3b584568047) (w 0x2ca2f3c76b0bcd 0x1ba435440b38e42 0x1b163b186f48d53 0x1a2a374c7630e75)))) (q (q (q (w 0x1d8c34f468b8ec6 0x1abe3b286ae8d3f 0x1afa348c7650d21 0x1d4c35946bf8eca) (w 0x1bb63a986ec8d67 0x1c3a37ac7530df1 0x1d4c1a146f98ea6 0x1bf63a087328687)) (q (w 0x812377c7410ddd 0x1c6437842058e82 0x1bee38c86fa8de3 0x1b02003c719000d) (w 0x224400d46c18e32 0xe8e1d1801a8dff 0x6a1a5c34b0035 0x1fcc00d4347868e))) (q (q (w 0xcf619e801a8e07 0x6a1a4c3490035 0xe7400d434d869a 0xea61d4801a873b) (w 0x6a382c8230035 0x21ac00d47079112 0x1c5644e801a8e1f 0x6a38cc8950035)) (q (w 0x215400d47219102 0x1cee446801a8e67 0x6a3a0c8850035 0x1e4400d4751907a) (w 0x6e3d8801a8ea7 0xeaa00cc0190755 0x3c1d547638fee 0x5600a83aa801f))))) (q (q (q (q (w 0x1bfa1d5c80d0ec5 0x65c38146ff901a 0xcf63fa833c832f 0x1c121a6c1a70699) (w 0x200c38347038fca 0x1c1e3f8870e8e0b 0x1c62387c8190e29 0x1fec39047159022)) (q (w 0x1c863f687328e33 0x1d02399c8070e75 0x1fa43a8473b8ffe 0x1d463c287528e83) (w 0x23200dc7a50035 0x6c44f3408d8012 0x3dc07687068ea7 0x193c2b484f88ec7))) (q (q (w 0x10c421a84670bfe 0x25fc19a464f8c26 0x1dae0d884ea8ecb 0x1dde0d889550521) (w 0x28e23c2c30f1301 0xd6c1a5479180d2 0x120c21984310846 0xb6c3e047a58c1e)) (q (w 0x9fc36a47b185b2 0xa4c0d787f38502 0xd641cb47f78532 0x1dda411c40f0a8e) (w 0x22623bbc9650e4a 0x236400780150032 0x103c1ae8396907b 0x3b41a348558a8e)))) (q (q (q (w 0x3b444c486b81ee 0x2794148488181ee 0x1dcc3b686970e4e 0x6c4293856b0c8e) (w 0x22263108512910b 0x8cc32c488d83aa 0xf0c2fd88918b22 0x23dc30784330862)) (q (w 0x25f419848958906 0x255616c8764913b 0xc3c44ec89d0c4d 0x33c06d870292fb) (w 0x103c2a8839492ff 0x2606134898093cf 0x287642585251085 0x28fe42d852510c5))) (q (q (w 0x290e28e85251199 0x291616d82e10f51 0xd1a448c8910ca9 0x291e218890d0846) (w 0x292607b80ed0e05 0x292e07b80ed0e81 0x139a3a4c7490b85 0xa442ee86d10e52)) (q (w 0x15ac0d88527110a 0x29361a784368da3 0x1b4644285e10da1 0x139a442c5970cc9) (w 0x27e6392870913f2 0x1b522c8c22f0b21 0x7ba36ac1cb039a 0xc9c3404a4f8392)))))) (q (q (q (q (q (w 0x294e24c898494a3 0xfce1f983f50731 0xcd252ac5fb0895 0x156c2df4a5784ca) (w 0x6640f74a598ab2 0x3fc0604a5b8336 0x3440918287084e 0x1b0439b857c81a3)) (q (w 0x14ac29388c48e6f 0x297e1b7838e94bb 0x24ca530c0e10865 0x12e441e4a63891a) (w 0x41c2248a658976 0x299e20f8a630c46 0x1c1a534c4dd1401 0x29ae00780150032))) (q (q (w 0x29b603f806f0155 0x199a537c6390629 0x139c4004a718622 0x24da539c199033e) (w 0x15ac2724937820a 0x29de3188a1094eb 0x1912175c6d705d5 0x185c53046d78abe)) (q (w 0x4144b64a79883e 0x29f625d844694f7 0x26aa071c61701c5 0x41444c4a7f8ad6) (w 0x4244fb4a8181fe 0x8ec11e866493ef 0x1a7c39a857a8477 0x2a0e2ac821f0762)))) (q (q (q (w 0x2a1630f83710889 0x1bca543c21f0af5 0xcfc01083510d1a 0x2a262ae84e68de7) (w 0x7c236bc5590dad 0x27ea545c19b0332 0x14124fdc575075a 0x8e45134047808e)) (q (w 0x1ca43ae4a8d847a 0x11e02280468e53 0x218a547c3ad06a1 0x2a4643388510ce2) (w 0x2a4e14f85fd0cb1 0x157e2af855b0cc5 0x2a5618586390ccd 0x1432549c6111525))) (q (q (w 0x15a432a4a9786e2 0x2a262ac8a889533 0x8762bb821d0c8d 0x191a54dc30b0661) (w 0xdc1a3499d933a 0x15dc17d821c953b 0x6400a8704843b 0x107c4964a9f801e)) (q (w 0x2a8e53c87aa9543 0x29aa54ec1a11539 0x6a42754a6b90ee 0x2a9e2508666954b) (w 0x1252554c6390cc9 0x1d72555c4350782 0x724152472f8e5e 0x2abe00c8348955b))))) (q (q (q (q (w 0x2a6a3a1c7430839 0x76c2874a9b859e 0x5438c4ab18b56 0x2ace4538019001e) (w 0x27de31189f70891 0x188c1b981090895 0x2ade3738330956b 0x253255cc9190661)) (q (w 0x29942234abb952a 0x107c5424abd9502 0x2afe1b88394950b 0x101c41e4ac18a76) (w 0x26644c94ac387f6 0x18f631e86569333 0x26c2562c0151539 0xcc24d8c47105c2))) (q (q (w 0x1264380490f921e 0x9b410b4ac78942 0xdcc557427384e6 0x5438a4aaf86d6) (w 0x132a564c8d50032 0x107c071471d8e3a 0x10241ab839681c7 0x2b2e1b8844686af)) (q (w 0x2b361b584bb0889 0xd240d289ad0755 0x1bc1ca49ad869a 0x9340f04acf8826) (w 0xd5a568c5130a1a 0x104c1ca435780de 0xac1c64ad380ca 0x128c4b74ad5872a)))) (q (q (q (w 0x35421a4ad7861e 0xef41dd865c95b3 0x2b76025838e95b7 0x16ca56fc4270695) (w 0x1241b44ae187be 0xf541e8850095c7 0x2a401280a687a3 0x2b9e16d864695cb)) (q (w 0x29c0548025010d 0x2ba604380aa804b 0x12dc575c3f909ad 0x1664318890295db) (w 0x564127809895df 0xe94258824f82b6 0xc84108832495e3 0xfac028809a8643))) (q (q (w 0xf2409f808680a3 0x28c0548227005a 0x4fe1f1837e805b 0x1c0a192c60b0869) (w 0x1952579c0eb01e2 0x120c2184af58cde 0x2be62bf865495ef 0x24c257dc56b1339)) (q (w 0x13450d493181ea 0x23ce47984ca9437 0x112257dc2db15f5 0x14944184afd81f6) (w 0x142c0f24aff9052 0x1c0a285c05b049a 0x1a41a54b01809e 0xc3c251895a9607)))))))) (q (q (q (q (q (q (q (w 0x14341c0850e960b 0x2c1e26f84f28703 0x2c2629a84df0d11 0x29d2585c41f0895) (w 0x107c2174a7589ba 0x2c3e1ac842e961b 0x2c2a588c4830cb5 0x103c26b41098212)) (q (w 0x2c5630584329627 0x1b4258bc35b085d 0x182c58b4b1985b6 0x2c761ad84309637) (w 0x1ca427240df81be 0x10442694b1f8c4e 0x2c8e1b6850c9643 0x2a5a592c52909d1))) (q (q (w 0xac08d4b278c3e 0x1ec15f4b298862 0x3c19e4b2b8236 0x27143ab4b2d8032) (w 0xd6421a49c58c4e 0xf861f0815c965f 0x2c92598c61f0895 0xcfe1a2833f0362)) (q (w 0x2cba592c7570c4d 0x1c945924b2f8c26 0x70a19fc33f1667 0x13c40398b35845e) (w 0x184c1ac88230a12 0x224c445888709be 0x146429585230a52 0xd643274b379042)))) (q (q (q (w 0x24b630f892c8c9f 0x1972277c4ef086d 0x142259cc60f0922 0x183c5174b3b89be) (w 0x36c2488b1c967b 0xf6c56d800e963b 0x1caa56dc3970726 0xdac2254b3f8d2e)) (q (w 0x2d0e0be88ee9683 0x18b25a2c607145d 0x2d2629f8b478c32 0xf0621983c10869) (w 0x18b2555caab0865 0x2d1a5a5c6190a72 0x7044e34b478a6a 0x111402c8448969b))) (q (q (w 0xde61bc8446969f 0x107c5a74105820a 0x3e44b64b518c36 0x13924b6c41f0c36) (w 0xfa42d94b538c82 0x2d56289850d03ba 0x2d5e30d86750c59 0x112c22385ef16aa)) (q (w 0x186c1be851300ae 0x2d662bf84f296ab 0x13425adc58f0385 0x18b25aec3f1092e) (w 0x23dc57b85f709da 0x23de1ac84f089db 0x107c531c60f14c5 0x183c06c89ce96bf))))) (q (q (q (q (w 0x46a5b0c41f139f 0xdcc4b1433b8676 0x25ae2fd896a96c7 0x2be25b2c3750725) (w 0x1a408d4af98c1a 0x2da62fd865896cf 0x1664313872f0a01 0x19cc0c984d48e5f)) (q (w 0x2db60618b2e96d7 0x3745b7c3590861 0x2dce20f8b0e96e3 0x3025bac41f1219) (w 0x3bc0668287084e 0x2dde2118432819b 0x18f2596c0151659 0x223c596463d8afe))) (q (q (w 0x2de617089c4965b 0xde24f3c07b13cd 0x1cc42a437981f2 0x2df611a859296f7) (w 0x134a5bfc423165d 0x19cc4a84b81896e 0x28563068a1492a3 0x2e0e25784b31659)) (q (w 0x19525c2c36d0719 0xee41de842f0bf6 0x1cc1c74b878c1e 0x2e2e034837e9713) (w 0x26ea5c6c1810981 0x146c53449bb85be 0x2e3e1dd8b8694d3 0xa425c8c2650b81)))) (q (q (q (w 0x109c4964b9385b6 0x176c1ef85d2972b 0x2e661ac838c972f 0x2e6e1b583fb0a8e) (w 0xe3a5cec1730661 0x3e4223806907ba 0x2e8603483a2973f 0x254a5d1c60f12a5)) (q (w 0x2e841c94ba581ba 0x1fd45578b2d13ea 0x3025d0c853111e 0x118c19e828b019e) (w 0x2e842128449156a 0x2e8642980fb0c46 0x7945d3c3090549 0x70c0ba82071302))) (q (q (w 0xaac15482ad10d2 0xcf4445828b0a42 0x224c3c7888309ea 0x10141de837306e2) (w 0xe5c1c984070812 0x188c158889701f6 0x1e125d0cba110a6 0x45c5974ba982d2)) (q (w 0x2e84034833d084e 0x2eae21284489743 0x188c2028b2d1706 0x104c3c74b8390a6) (w 0x5b43c2889304c6 0x140425c87cf0b32 0x148c31387550e5a 0x26023e7c3450682)))))) (q (q (q (q (q (w 0x101c3c7889302ea 0x1f3c224498186ae 0x1f3e4298623084a 0x17f42f88adb1135) (w 0x1d9415282cb05b6 0x1e3c3ac830902ea 0x2cb41ab84071302 0x1cb428281c90f9e)) (q (w 0x208429186270eaa 0xaa415688691076 0xd1444783410556 0x220c1b8888b0c46) (w 0xe5c1c983db1706 0x2e8442980fb00e6 0xd5e42982b1112e 0x1e3e31180fb13a9))) (q (q (w 0x13c23e7c5ff09e1 0x17bc2ff84f7166a 0x1a45bf833c9303 0xe5a19ec11700e6) (w 0x5cc4aa4adb881e 0x120c0f488831707 0x222c44d85230a0a 0x13dc2b484df0c9a)) (q (w 0xa642f081a909ea 0x1a5c384872d0526 0xd043b087570eaa 0xb642338613068a) (w 0x220c59b86268c9b 0x30c3d7864d089e 0x184c21a80d9085e 0xac444b82ad1042)))) (q (q (q (w 0xaac43482a91076 0x19361ab887f10a6 0x113c44183f9072d 0x36c21883c7165a) (w 0x17fc210898109e2 0x225c19e86130c9a 0x214c15482b1055a 0x2dfa19ec35710fe)) (q (w 0x120449f4357819e 0x224c397888a8c9b 0xd141a085470a6e 0xac444b833d0a32) (w 0xc24197433d90a6 0x1ebe31182a48e5f 0x225c4108529067d 0xaa415882ad1076))) (q (q (w 0xcf419fc88710a6 0x21a622c84be867b 0x10ba43fc2d912f9 0xcfa443c4830c1e) (w 0x12fa19ec33d06b2 0x188c4ea433f873e 0xd141a08a009117 0x226e11681c2868b)) (q (w 0xe3a1a2c3451125 0xdf456f406f80de 0x224e30f84470892 0xe341cb83e51715) (w 0x2a8630f8aa087cb 0x1eb256fc0370385 0x9040e742fd85fa 0x1e02596c5010a0a))))) (q (q (q (q (w 0x5259bc17502da 0x2b225bfc3f9080a 0xa4a564c8d5001e 0x184c5b947f38fe6) (w 0x2e2e078895896e7 0x263e31882e7131d 0x24ca5d0c2e50c91 0x6745c949338902)) (q (w 0x3ec3f54b938332 0x2ebe15887ea975b 0x1fe25d8c61b13a9 0x41c3e14bad975a) (w 0x2ed607d844a9767 0x20125dbc069032d 0x151c29b880f1432 0x2ee628c819f0336))) (q (q (w 0x1aee35d875d0c4d 0x17525ddc16512f9 0x107c5974bbd881e 0x2f061ab8196977f) (w 0x10545e1c1910151 0x14ac1328a5a978b 0x18442418ba494b7 0x5400c8196974b)) (q (w 0xb2c32e4bc7801e 0x137c54b4bc98ad2 0x12e425d8bc6952f 0x66c50c4bcb9012) (w 0x12743314a19833e 0x113c4094bcd8c62 0x1e445bd8bc0979f 0x1faa5e0c8051002)))) (q (q (q (w 0xfa400a4bd18552 0x189c3948a7297a7 0x20042b58a728e53 0x1d543968a1894e7) (w 0xb9c3d14a198c4e 0x67406180d9052e 0xa5e5e887e70332 0x13a4273857506a1)) (q (w 0x2f560cf81990002 0x2f5e29482bb1025 0x2f545eb82b90fc5 0xa5406486a30dde) (w 0x67416d82e70fde 0x1f9c0cc80050002 0xa444b2872517a2 0x6640ce8b2f1002))) (q (q (w 0x259414b8bd10fce 0x67c2f384190003 0x2e4c3f34297833a 0x149453946a397a2) (w 0xdd428946ef9002 0x18c414b4a7383ae 0x2e4e2958626852f 0x148c2948bc10ff9)) (q (w 0x296c4078627089e 0xaac3f188130fde 0x1adc3f582ad0562 0x1ff214bc2970eae) (w 0xb2c4bc4bc1889e 0xc1e061830692f3 0x2e1c25b84b1178d 0x202424184d909aa))))))) (q (q (q (q (q (q (w 0x120c5b48a2e970f 0x2ebc5e74a2f8c1e 0x2f3e1ee84d896d3 0x1fbc00a819316d6) (w 0x1e8c44382d90786 0x33c2fd863b032e 0x2c4432c80db01b2 0x1f9c40482cb145e)) (q (w 0xf0e241860f17a2 0x2e1a5b5c30f0661 0x10443c14b878302 0x2dac0b0816909b2) (w 0xaac3f78b870f86 0xf0c14889650dbe 0x6745b487fd0906 0x1f9c14b88170332))) (q (q (w 0x296a1e1c7eb17a2 0x1f8a52dc52b0d76 0x1fbc4078a5b055a 0xa5c40b86730cde) (w 0xf0c3f58baf1026 0xa5e5d788131782 0xf0e400851d1009 0x2f1a509c2891425)) (q (w 0x1cc1c94a5b9012 0x2e525c3c35d16d3 0x10945e94b9581de 0x286c496844712c6) (w 0x2e1c5ca819701f2 0x187c26f83710a1a 0x65e14b87f91012 0x2ebc40985211431)))) (q (q (q (w 0x2e1e0cb88051433 0x17c03d81f10fc5 0x2eb25e0c1990336 0xf7452d4bad852e) (w 0x2eb44968447084a 0x1af45e0839512c6 0x2f0614b87f906e2 0xd3c1c98073176d)) (q (w 0x2e545e0872b09d2 0x149450c880506e2 0x67c0cc8b871002 0x2ebc40982970ff2) (w 0xf7c2da472b901e 0x20025c3c5d30bb6 0x2ebc4098529032e 0x2ede15587ea832f))) (q (q (w 0xb645e0cb610f45 0x1fe40cc819d0522 0x2f1e5e887e7052e 0x273c3d182d91739) (w 0x1fe45e887e7083e 0x10545054bd3852e 0x5bc0b287830f86 0x1f9c16c833102c2)) (q (w 0x2f5614b87f917a2 0x1b7c5e987fd1782 0xa5c3fc8bc712ca 0x2f063958bb70fde) (w 0x259412881731269 0x124c14885db0f46 0x195c32a82cb0776 0x2f443f38199033a))))) (q (q (q (q (w 0x89413c44938b0a 0xeec20682470cb6 0x16c28582290bb2 0x17f422582a5055a) (w 0x161424985f90bf6 0x12d45e586230ffa 0x202418787c30fd6 0x1cac30782970ff2)) (q (w 0x2edc3f78bc10612 0x8a444587ea8453 0x8a65d682970ff2 0x10365d787291025) (w 0x2eb414b8aa10ff1 0x201450c880e8927 0x1b141b444938926 0x1414281873507ae))) (q (q (w 0x7bc27483b5150e 0x1f8c400840d100a 0x1cb42a885470a76 0x1d5c3aa86bd0e4a) (w 0xc0cd86270ec2 0x204c14b819f0332 0x16dc1148519175e 0x174a001c8170926)) (q (w 0x198c19a859704a2 0x131426485190ad2 0x18c44c986270c8e 0x23e45e887e705b6) (w 0x25943ab86df0d96 0x204c35186970ee6 0xf0a114c003175e 0x107c06c8aa1165e)))) (q (q (q (w 0xa5c3fc8627175a 0x2dca1e1cbaf1026 0x1474400899308ce 0xb6c14b87f90c4e) (w 0x25943ab8bd10fce 0x204c35186970ee6 0x2a821ebc003175e 0x11d45ea830f1766)) (q (w 0xedc22a83430e2e 0x264c323874f0fd6 0x67c002819d0c62 0x1f9c16d82970ff2) (w 0x259436f86cb17a2 0xc35186970ee6 0xf5c40282290ffa 0x1d5c1e187a2800b))) (q (q (w 0x6640ce80010d9e 0x1fe420f8bd10fce 0x60018631052e 0x67e240847714b5) (w 0x1364257840b14b5 0xa5c3fc8a0d09aa 0xa5c3fc8a0d033e 0x1ff40c980010ffa)) (q (w 0x1600287ef0002 0x1c9414a8b6d0ddd 0x6743b087570d2e 0x1f9c5d788130332) (w 0x14407800317a2 0xe14b87f9083e 0x203c40085250c4d 0x165d78813000a)))))) (q (q (q (q (q (w 0x1b2c1c6872d1771 0x67c14a83f906d6 0x2cbc1ac8b730186 0x6640ce8003000a) (w 0x43fe8bd10fce 0x614b87f9083e 0x2012001c2ad0fd5 0x204c28c8523032e)) (q (w 0x1600187e3175e 0x98c3d181850f05 0xcec08d87ef05b2 0xa440cd81ef175a) (w 0x30c35e8a8b00be 0x189c3b08697052a 0x204c00187e30002 0x2f443f3819d175e))) (q (q (w 0x142000c0050332 0xf2c5be400382a6 0x1463058952800b 0x289a0a9c51d1455) (w 0x18641c041978a3a 0x66e3098b0e8333 0x4220cec60d0c79 0x18444a841098c46)) (q (w 0x8a62dd8a82833f 0x291a14bc60f14cd 0x156439b433b81ba 0xe060b989b08687) (w 0x8721e1c16d15ad 0x17d428a421d8436 0xebc4fd43d78a22 0x148c29488bc881b)))) (q (q (q (w 0x11d626e89a288ab 0x196c54985fb09dd 0x6456244938cb2 0x38421c8956898b) (w 0xd42264c60f0922 0x1bb41a844ef876a 0x9d42ed43518e02 0x19ac48a45058b0e)) (q (w 0x14464608a9e8a17 0x103c242818d09b1 0x5dc097418d8cf2 0x2842097c15d02be) (w 0x5c43d042fb85f6 0x5ac3bf45158f02 0x135228ac51502ce 0x9042e04585979e))) (q (q (w 0x1c943a945878472 0x12c02784468b77 0x176648586268ba7 0x139c1da856f1299) (w 0x27ca2fec00109d2 0x1ba31ec61f06e2 0x1294331406f86b6 0x12a44a646a38c6e)) (q (w 0xcba362c001094a 0x10da367c7730dce 0x142a376c5ed0bfe 0x44df450b8c36) (w 0x1c5e00089fe8ddf 0x1b52394c0010fed 0x434146d58002 0x1a36000868c8d07))))) (q (q (q (q (w 0x1a343c0010d0d 0x436340078002 0x1b2600086c88d8f 0x1a2a361c0010d85) (w 0x4348468b8002 0x81600082048d23 0x2532395c0011575 0x437947378002)) (q (w 0x600087f28de7 0x22623a7c61910b9 0x26d23c1c0cb01ae 0xc3c251898702da) (w 0xab45d188e88f47 0x216c28e885c8f87 0x107c5978ac10fc7 0x16e415688e910c6))) (q (q (w 0x1f0c23384cb07e2 0xab443345b98986 0x1f0c03d85b88f87 0x23b433489690c4e) (w 0x1b844bd80c30946 0x1e8c19886e50e3e 0x21a22dcc16d061e 0x1f9e22587c387c6)) (q (w 0x107c30789d50866 0x209440e80fb0c46 0x52441a8833089e 0x10ca3f5c0c30986) (w 0x188c20f84490f86 0x228459d88a28f87 0x107c3e1844a8fdf 0x3ec30787ef0c46)))) (q (q (q (w 0x216a3e1c4c30fde 0x1f0a3f9c8e9177e 0x1f0e26187f30a32 0x107c3e18b2f118d) (w 0x113c28c85230fde 0x1f0e0d881a90c4e 0x237a3f7c537152d 0x14dc2a388cf0b32)) (q (w 0x231459785ff0a12 0x5243f581b10f86 0xc3c25188ed0cd2 0x6a4370897b0186) (w 0xcc436f89650522 0x128c4c3816d0b72 0x1c422dcc7a3061e 0x1f0e22885310dfa))) (q (q (w 0xfd422886f90e01 0x1fce158881c8fd7 0x2c40a547f7857a 0x1a9435040af815e) (w 0x1fda058c0c90242 0x18e42ad868b0356 0x5b40a782450cce 0x486251830f0cd2)) (q (w 0x222352c62508a1 0x1a1c34e870107ee 0x1c2c35284430086 0x2c409a84cb0242) (w 0x52c0a7824507b2 0x197c00f855b0bbe 0x294c355816d015e 0x128c33386390cd2))))))))) (q (q (q (q (q (q (q (q (w 0x14c45964043861e 0x1b0c20e81b50356 0x7ca044c73f0ab6 0x1ab4090c1b90a5a) (w 0x14bc272414b8e62 0x9040a5814f8362 0x22410185a5047a 0x1c041d883f700c2)) (q (w 0x156c1ea8a8f07e6 0x22639886eb0d36 0x4d438083d90299 0x1ad404484cb08de) (w 0x3a434380070d1a 0x294c334855b087e 0x32433386390bba 0x128c0b680af0d42))) (q (q (w 0x1c2c228801f061e 0x53c09040898c4a 0x32610185a5047a 0x6d40d587c3008d) (w 0x1bf406486c3083a 0x1c3438886f90d5e 0x1a7c1d883ad08a2 0x4d426583d50fd6)) (q (w 0xf4020814d0162 0x1ba434180e9008a 0x17742ad80430112 0x2bc396801f0c4a) (w 0x19a452986ab02da 0xc3c25186670c72 0x1c9435c871f067a 0x1b7436f86e10dca)))) (q (q (q (w 0x1e8c187816d0662 0x261c0b689b30b72 0x209200fc30f0946 0x1df201ec8a10362) (w 0xc3c00f8041956e 0xed42bd401f82da 0x6c426e847509ce 0x8bc11185d48087)) (q (w 0x11e341869a808b 0x22636186b3039d 0x1cea057c49d0cd1 0x22d400c800f002a) (w 0x188c08084488163 0x6c414a40c9884e 0x4860c984d881d3 0x4d611a8233028d))) (q (q (w 0x167c33183d30b79 0x1d743a5875511f2 0x81c10883008297 0x53e11e841c829b) (w 0x6e61ad80db0861 0xd6c2188027071d 0x80e29b88f6839f 0x158c287805b0a19)) (q (w 0x18c427d42118aca 0x8ce4bd86268447 0x15841ac861309e1 0x1aec0fa42458aca) (w 0xfce2b9873687b3 0x21821fbc1b10531 0x1534122441d8556 0x188c302443f9182))))) (q (q (q (q (w 0xa0c2b28567083e 0x914460446f8c2e 0x237459c87ba89cb 0x13cc56f84f089f7) (w 0x14be06783488a5b 0x83429d854304f5 0x1e12298c41d0426 0x7e4287457b82ca)) (q (w 0x15942b185310b73 0x1a0e2ec88ec8bbf 0xa8c1ad852f0235 0x104c45a83970322) (w 0xdc4453844f00f2 0x177c13c827b03c2 0x14c428782110a1a 0x84c4068563041a))) (q (q (w 0x2182108c41d0aca 0x84646c82110c42 0x15942b185410b71 0x1742151c2110c32) (w 0x66445a8675082a 0xa8c13c827b0a72 0x84c2b1820d0422 0x84620e85650ac2)) (q (w 0x2de01a80b70691 0x46c06b80cb0691 0x183c32a42a3830a 0x195a297c5610ace) (w 0xb2c46e865d099a 0x15842b3832f11da 0x125c20e887704a2 0x237416d88488a63)))) (q (q (q (w 0xb6416d84fa8a83 0x13ee2b085670596 0x21822dcc48514f1 0x147427245df855a) (w 0xb3416b86c889cb 0x1a76494832e8d37 0x1b5234fc0790729 0x2182350c27f0502)) (q (w 0x27843ed46a58562 0x188c3c78931092e 0x2b4c1a346ab883e 0x1ab61c68acf13ea) (w 0xa2c25a83230549 0x85410981010192 0xd6c37f40c98c46 0x32437f89a506e6))) (q (q (w 0x218440686ad06e6 0x83413d8279082a 0x10742ef88b50426 0xe9c1bf869e8193) (w 0xaa442443a78422 0xd3c12288c108ea 0x3241d3806515b6 0x189c3ab872510c2)) (q (w 0x9ec13c88b5082a 0x20bc2918213041a 0x236410888cb0bbe 0x229a064c41d0d4a) (w 0x1a9446c83a7889e 0x27043d7469f8192 0x1eec357c30912aa 0x9440b081790666)))))) (q (q (q (q (q (w 0x5e6083841d10ee 0x9440b986af0665 0x1bfa357c41d10ee 0x32c06b86ad06e6) (w 0x5e435787bb11de 0x1d843738861020e 0x232c4178523101a 0x32435288d90422)) (q (w 0x177c13d82790826 0x1a7c109841d041a 0x1d8437389130fb6 0x20bc29182510c4e) (w 0x236410888cb0bbe 0x32420e88770d4a 0x32e0d888c08193 0x1d6a023c04700c1))) (q (q (w 0x84c106827b0b6e 0x3242a980c9083a 0x154e28c862680c3 0x17bc15486570a81) (w 0x188c2b085670892 0xe2415145418596 0x195c2f78ab50896 0x150424b88ed11ba)) (q (w 0x282c45a81730f76 0x15844068567020e 0x1d5447c88610c46 0x9ec2e785cd04f2) (w 0x5840648213041a 0x94419782cb0666 0x1d84373841d10ee 0xa942f885308713)))) (q (q (q (w 0x244c45a80fb0a82 0xcbc1c487db0646 0x188c43b8251042a 0x23e43b086e710c2) (w 0x83413d85cd0eaa 0xc8e0648213083a 0x159c16582db142d 0x30c47743898ac2)) (q (w 0xa0c42483890526 0x5e4152827d0be2 0xc2418787db020e 0x9e413d85cd0646) (w 0x32428c8213041a 0x107443b806111b2 0x1a5c37388610c46 0x189c06481ff0ec2))) (q (q (w 0x18446c80c90a32 0xa0e27d832e82f3 0x1f6c27d830f065d 0x364180865c8647) (w 0x23721c4c4830c1e 0x121424187bb16f2 0x22d40c884d908ce 0x173c298c519089e)) (q (w 0x83413c827b0b9a 0x18446c80c90426 0x5e4453841d10ee 0x2302030c0c903fe) (w 0x1d54122872d144e 0x232c03081c90c4e 0x14842cc81fb0422 0x84c10688d504f6))))) (q (q (q (q (w 0x107403082111196 0x14c408488a68193 0x3242098ad30b9a 0x107443b820d04f2) (w 0x84c0f2805b03c6 0x1840fc80610422 0x78c02d81088193 0x7e4030410983ca)) (q (w 0x32415888d882f3 0x184109817903c6 0x11a438b40618422 0x5e60d482988193) (w 0x1cda0f2c1e90a05 0xa420fcc56f0ada 0x24e419741fb8362 0x6a427c41ff8446))) (q (q (w 0x91601981c28423 0x198a13cc27f0521 0x1cd2250c4a10b46 0x3f436645318d16) (w 0x54a2a0c4230516 0x2aa22e7c1cd06ce 0x167c2e045df8616 0x99419743d387a6)) (q (w 0x18cc22986448d3f 0x14be241852e88a7 0x13e2356c63113d5 0x1abe2b285610c1a) (w 0x15c432283af0b79 0x1d743a587570e12 0xc3418586c6875f 0x1ace15488608c8b)))) (q (q (q (w 0x2ea297c66f0a5d 0x17c460811b0c1a 0xa940e481f30d1e 0xa2c13285650ace) (w 0x6bc0d586d48177 0x223c2ab81f503e6 0x17c067811a8d6b 0x2ec31088cb0d6a)) (q (w 0x21dc1328849015a 0xb641fb88c08177 0xcc01a87bb0d5e 0x32a1fbc0c301ae) (w 0xa401581f50d5e 0x1bfc1fb811b00be 0x21dc42482650176 0x20bc3b086970d7a))) (q (q (w 0x8341c440bb855a 0x1acc2b082150ace 0x2ec5b388dd116a 0x14bc46a83090616) (w 0x1a9446c862711ba 0xa0c43b88b50d66 0x20bc29788d504ca 0x189c3b086e7055a)) (q (w 0x22d4359884910ee 0x2ee46e86a511b2 0xc8a065c52f11b9 0x2ec41780f304ca) (w 0x189c3b086e7055a 0x1a9446c86b31092 0x22d443b80cb11aa 0x1e6413487848177))))))) (q (q (q (q (q (q (w 0x5840c081910fb6 0x2182141c6a511b2 0x32c46a82830176 0x51a05dc8b510ee) (w 0x18841524085810a 0x7cc35a81c91196 0x1b9c19783090616 0x236431387610d7a)) (q (w 0x2d0c3cc40cb8d4a 0x46c02f80cb04c6 0x1bfc056828b019e 0x1f6c0c080f305b6) (w 0x189c3aa88f91476 0x1a9446c86b31092 0x6ac39440ad905e 0x32e44785570532))) (q (q (w 0x46c3dd80630109 0xc3406580c3026e 0xe841068335065e 0x46a042c03b08ce) (w 0x1ca43cc80c300c6 0x21412c823b04c6 0x223c2ab80ad0076 0x18c43b086970dce)) (q (w 0x1d5c38482db1326 0x28ec3ed818101e6 0x2124313875511f2 0x20bc35288d90d66) (w 0x36c5944085855a 0xb6c4c98467010a 0x60407987570e12 0x1d5447c8a3b0fb6)))) (q (q (q (w 0x236435988490c4e 0x18fc18188770d4a 0x1acc10682150176 0x1aac4534085916a) (w 0x18c43aa88f9010a 0x1a9446c88b50c4e 0x107443080bb10ee 0x15842b18bbc810b)) (q (w 0x21428c88b500c2 0x14ac5de88d4815b 0x236403085610ac6 0x21428c88b50d4a) (w 0x2364292843e80c3 0x214030882f0d4a 0x18405688d480c3 0x1a9422788d880c3))) (q (q (w 0x98c4aa408580c2 0x2ee2ee8502815b 0x140a065c59913d6 0x229a0f9c23f0486) (w 0x2ab2106c08508de 0x30c480421584fa 0x17c414582930dfe 0xab4084424384fa)) (q (w 0x1d8434b8243054a 0x2a8420f8ab50c4e 0x188c07d82130612 0x8344248085114e) (w 0x23ba084c6a511b2 0x5cc3cc87bb01b2 0xcbc198826302c2 0x20bc31387610dce))))) (q (q (q (q (w 0x21445380fb00c2 0x42435288d910ee 0x21841558861055a 0x13ec3598848810b) (w 0x21620e808510ee 0x182084c05502b1 0x2c9c35288d9074e 0x21428c84e51196)) (q (w 0x158c2b286a511b2 0x2162bb864680c3 0x191a106c2f505f9 0x16f446942138c6a) (w 0x6c416c82988487 0xb5c0da82988507 0x21616f808485fb 0xe32181c66f1281))) (q (q (w 0x176a191c53b081e 0x99452c43898a8e 0xd940e587368743 0xfde0ef8512874f) (w 0x1e0220ec2a910cd 0x1b0a21fc1810322 0x26ac46d425584aa 0xb5c14c446f8ab2)) (q (w 0x18e453844e58356 0x14be045805c89f7 0x155e31c82c10ccd 0x9522b0c1891281) (w 0x151c27a425584b6 0x11c0f8425b8afe 0x1a1c36182550472 0xb4c13c4047867a)))) (q (q (q (w 0x1b5402381ee83e3 0x5e44fe4047867a 0x5e62bf89470596 0x1e8211cc48b0ac1) (w 0x19c443742558302 0xbc44d42798cde 0xa622b0c4f90917 0x2ca2b1c1ab05c6)) (q (w 0x1d92059c11f01ce 0x47e13180e782de 0x70a2b2c0f70e1d 0x4dc19845678b1a) (w 0x18410b41398272 0x236030808c842f 0xbca18bc061062d 0x1844cf42f380c2))) (q (q (w 0x19c603089b68c6b 0xbc2343c0611461 0x18400742f180c2 0x560308014801f) (w 0x9ca00cc0610031 0x184557427380c2 0x1aae0308b7e8d4b 0x1d02030c0610989)) (q (w 0xaa442c44c5801e 0x1ace13285c28d5f 0x1c82175c68b05d5 0x1c3a35ac00f0032) (w 0x5439946bb8032 0x2b6a366c00f0032 0x131236ac07b0aa2 0x1c0a262c019002a)))))) (q (q (q (q (q (w 0x139a374c00f0032 0x178414846eb89ba 0x3c00a86ba8dfb 0x1bfe17087a68d77) (w 0x1ed237ec6fd0c91 0x1dfa12ac97704aa 0x1e02380c17702fa 0x1c0638087a1030a)) (q (w 0x1c0a385c95f0f4d 0x15ac275470d80e6 0x64c0c487ac89d7 0xc7418d82168e23) (w 0x6400a801a8637 0x8ac32d4717801e 0x15962b288668e63 0x1e9c3c3818911dd))) (q (q (w 0x1ba600a86e88e67 0x255235ac0150d69 0x15a4273473f84d2 0x1e6605a87408eb7) (w 0x1cea3d1c97d0f8d 0x199207ec0fd0206 0x88414847af8b42 0x1f0e11d832e8f77)) (q (w 0x28423edc5a10b7d 0x3c444c47478e8e 0x16ac28747eb81d6 0x1fe623d883c8b57) (w 0x2bc23fec4b71079 0x166450248018256 0x20260758720900b 0x203638280eb0fad)))) (q (q (q (w 0xef426c8b8d09a1 0x224432a839b073e 0x204e11d87da901f 0x1b121f9c57107e5) (w 0x17742fe48178aee 0x1ea417c8838905f 0x42602c810885f3 0x13d23fcc4890ff1)) (q (w 0x1f0a424c58106aa 0xf6c1bf47c3861a 0x13da430c393072e 0x202243bc5e90bea) (w 0xf9c1c7480981e2 0x14c629885789117 0x13622bcc31d0549 0x49c0a1488f8816))) (q (q (w 0x229e30085169137 0x170a446c9db1119 0x9ac10b48b58e96 0xc3c4ad426b84e2) (w 0x2306158885c84e3 0x1ca2465c2cb0531 0x25e43a948d58ac6 0x152c31647538532)) (q (w 0x236e2d483d691b3 0x20ba46ec22b0385 0x19a433385a10b3e 0x159c27b45a189f6) (w 0x22622b3c60d09e2 0x15c289466780d2 0xd545cb806080af 0x13cc278863b04e6))))) (q (q (q (q (w 0x209c29488ae80c3 0x200c3068b58905f 0x6840d387e50a52 0x289457f48ef8a32) (w 0x6742fc806091ef 0x1862bf860d142a 0x242e45b8525115d 0x245642185291035)) (q (w 0x24d6415852b1199 0x253639688f90195 0x5740ab84b11209 0x22bc2a38060920b) (w 0x23bc4084061916e 0x22f2477c52b03ce 0x236a4a8c8c30a42 0xd544d048db86da))) (q (q (w 0x23e137808e92a7 0x2c8a333c0730ccd 0x284c10b49578b52 0x1bae28f86ea92bf) (w 0xcc449cc939130d 0x25e607982a492ef 0x2c1a4cfc0f30235 0x3cc5a149a18a66)) (q (w 0x269615888629347 0x2ac051824904f5 0x157c3918a888157 0x163418d895e8493) (w 0x82c18f47238cba 0x257e3608644863f 0x26c632a85f90a59 0x22424d9c30d0e51)))) (q (q (q (w 0xb0c18049b7877a 0x26de4db86548587 0x169a2bcc1db0af1 0xa622d3c58d0e62) (w 0xcc27b47318d3a 0xd76039835d0236 0x15e249cc9391369 0x261c14945798c42)) (q (w 0x1b7436f88f912ca 0x163410849b5865e 0x1834184831b0e62 0x1fbe30f87ee8e63) (w 0x2122404c0f31011 0x14ec46d48498a8e 0x26fe3048b4691b7 0x8e223ac51f08e9))) (q (q (w 0x14ac1d042398cde 0x236630488d88743 0x255a4e0c6211561 0x148450149578a76) (w 0x2ce20d80b293b7 0xfca20dc0111001 0x15640fc43f38ab2 0x10e28f804283f3)) (q (w 0x1c8a1a0c341074d 0x157c37743a78c1a 0x17f654485fc8ddf 0x2d22179c2f3074d) (w 0x2bb21d3c6070cda 0x12ac13847238302 0xf961f285d084e3 0x2006375834f0ad2)))))))) (q (q (q (q (q (q (q (w 0x278631d8479101d 0xe523fec4b10ff9 0xfe400749fb80d2 0x24e419849ff880a) (w 0x1b6036811a9273 0x1f5a501c66b1695 0x20aa502c7c70a52 0x282e22a88290a3a)) (q (w 0x284e41385231161 0x285629085231061 0x285e413852b116d 0x2e02477c8ef0fc9) (w 0x8ac2964a1987f2 0xd224d0c4df1342 0x14744224a2b86ea 0x24ec4584a319086))) (q (q (w 0x200c28e88069277 0x25465218950948f 0x290e42585211089 0x6c44b287250ea5) (w 0xa640db80008ea7 0x25942dd41b785fa 0x1ac401f81d085fb 0xb3416b823f0d22)) (q (w 0x74613289710666 0x19522ddc63b1121 0xcc57b4a598c76 0x14dc1ac85090ace) (w 0x10042694a5b89be 0x11f424686e894cf 0x34c211895c94e3 0x14be032852e92bb)))) (q (q (q (w 0xd844e380330861 0x77c1ba852e94f3 0x2a0e29482fc8a5f 0x1eda543c30d0f5d) (w 0x2440ae4a8b94b6 0x14dc2844a8f896e 0xd7c27c4a9389be 0x20f254bc60f0b16)) (q (w 0x278a54fc47d091a 0x6f44e34aad8c5e 0xed436241bd89be 0x261c3d784e909ce) (w 0xa3e2f085e5051e 0x69c107888d0a1d 0xa3a446c1d50c42 0x2abe14c829504fe))) (q (q (w 0xb4616882e30d8d 0xe5a171c27f0525 0x2262558c3590822 0x86c19a4ab781a6) (w 0x66a55dc2d70532 0x641a34ac58bf6 0xd841af83ab002a 0x1312567c42106bf)) (q (w 0x28a56bc47d091a 0x2e0a56fc0310056 0x26cc4da4aed84ca 0x22c48244e589ca) (w 0x26ce2f08a86920b 0xc4015899f0149 0x9941348786814b 0x267c3ac8830933f))))) (q (q (q (q (w 0x26d60b0819112aa 0xdec28b83ed00b9 0x1a41a9801515e3 0x1cea57fc62103be) (w 0x28a583c0cf01b6 0x1cfc12a4b238116 0x6040b087dd087e 0xee41ef8014887f)) (q (w 0x1cfe16c87b48773 0xb6432c8aad04a9 0xd1c4434aad8596 0x3c00c83ab0696) (w 0x120c4a04b27802a 0x27940fd4b298cde 0x22bc2b489e58362 0x293259dcaf90caa))) (q (q (w 0x1d4c3bb8a4d8186 0x6c42734b478c1e 0x15a42bf88af1693 0x1ddc18382989697) (w 0x22bc41781b1060f 0x1b243a14b59904e 0x31406380068e87 0x7441948aae800f)) (q (w 0x7d402f811b0186 0xb5c19e81b11352 0x8544d441d184ca 0xec394432983f6) (w 0x1e00382d0955f 0x2cba168c69d03f5 0x15fc1ac85470f9e 0xa04379469d8c1e)))) (q (q (q (w 0x10ba379c2990503 0x1f3e307847d0842 0x26862bf85331341 0x1daa5b6c0c30ea5) (w 0x10843024a4d949a 0x2de60d281a70756 0x2df642882d90f55 0x1d3a5bfc54f0c59)) (q (w 0xb2c32b461d8c3a 0x280e3078a028e9f 0x2cea5c0c1931651 0x1a5c3078b470bf6) (w 0x2cee3ab87250ec2 0x10dc5c1c34f0ed5 0x196c5cbc5fb0ad2 0x30c59d82cb0cb2))) (q (q (w 0x183c3ab87250ea6 0x2eb615588589677 0x17ec2f2875b15e9 0x120c3078b4703f6) (w 0x19623adc1b10e4a 0x1d6c1658b11172e 0x120c30787530186 0x17ec217475b8e4a)) (q (w 0x22c431089569623 0x15a45a586eb09b6 0x1a5c3ad4b978362 0xa625d7c7610eae) (w 0x151c4d84b3f967e 0x175a17bc2f70afe 0x123405885ad07f6 0x1a1c13982f708fa)))))) (q (q (q (q (q (w 0x15fc3ff860f05da 0x13842db87ff00c2 0x10dc061817884e7 0x91421b41798c1e) (w 0x25943ad42ed89f2 0x16dc17a806085ef 0x1e52030c4e10ffe 0x94413185d70806)) (q (w 0x1ec1fd839485eb 0x16b628c893b06da 0x1a1e23e848d0161 0x130421081150865) (w 0xd1c217475b8302 0x33c5c783ab002a 0x13644f085fb01b6 0x183c0c9880f112a))) (q (q (w 0x10840cd480f8906 0x64c26c8b8f1592 0x64c2c2493b8906 0x7741bd85169363) (w 0x120c4d841dd8b5e 0x120c4d8880e93c3 0x183c2768b44971f 0xeac1a544ed8906)) (q (w 0x81c13780249767 0x2ede129833284df 0x10cc08d84231605 0x3ac1a34bb98372) (w 0x6e45dc843101e2 0x65a5dec0dd01d7 0x3aa0cbc6eb03d2 0x2eda5e0c0d90922)))) (q (q (q (w 0x2ef43ea4bb7861a 0x210426487b502ca 0x5843ff860f1676 0x2f1e2278bac977b) (w 0x2cec357c6af1081 0x3f259dc8af104e 0xfb40be8b4315ca 0x175c3ca87d50186)) (q (w 0x944131897d0532 0x6c44aa82d9172e 0x1d5c39287610d2e 0x210207ec3fb0c4e) (w 0x1ed442c80fd0552 0x209c59d84910d0e 0x21bc457882f0c4e 0x216207ec44f178e))) (q (q (w 0x1e4016811b01e6 0x5943ca87d50122 0x1a1c3da83fb02de 0x3f40b08bbd0922) (w 0x20bc5e3886f0c4e 0xb62278827115e 0x9605382310049 0xc0416182c502ad)) (q (w 0x27f414e8436814f 0x18413940fd8c1e 0x5e2030c44f005a 0x189c3b0869706b2) (w 0x183c14689a11426 0xb457c85fb089e 0x21041ac80fc82f3 0x15fc57c85fb02f2))))) (q (q (q (q (w 0xe2207ec44f005a 0x5e612882f507be 0x29a139c7b512aa 0x2440798025044a) (w 0x5943ca87d50806 0x2164139816102de 0x15fc42089a11426 0x29e3da886f104e)) (q (w 0x1742139c0dd0d39 0x29a14ec51907f6 0x1244246868704e6 0x184016860f01fa) (w 0x5e43b240a7889e 0x284c2d4829c81fb 0x85c2a3850482f3 0x1f54201809104de))) (q (q (w 0x5840b781650f2a 0x1ffc2bf82d901fa 0x9cc42040fd8f6a 0x1234343817901fa) (w 0x29c0ce89470922 0x113c413806110de 0x65a016c02d0afe 0x1d5c39289db0b32)) (q (w 0x1d743a587550e5a 0x183c526875280c3 0x30c14c40a78e4a 0x5e610682f881fb) (w 0xe5a0cbc22504f5 0x29bc4f5419d80f2 0x18bc54c420d92b6 0x183c5888658844b)))) (q (q (q (w 0x9ce0ee801484df 0x1b6a13dc60f0925 0x8944ed4205840a 0x1d2c3aa88f913d6) (w 0xd6417642258eba 0x15a432a85f90bf6 0x2a4a14ec60f13b6 0x1a32161c1b90386)) (q (w 0x7bc06280c7039a 0xe641a181ab0ac6 0x276c35185c10762 0x1d8434b86bd0b32) (w 0x1d743a5875511f2 0x17dc19440c58c4e 0x3cc1548841168e 0x1a5c19788590612))) (q (q (w 0x1d5c3ea86e70d7a 0x1d9431381650ec2 0x31e4138265115e 0x18fc11284a90189) (w 0x14dc2d342ed8c4e 0xbb445884df0586 0x22cc441860f1082 0x31c270882704ca)) (q (w 0x22dc1658bc710de 0x2dc4227802d142e 0x21bc1658a17018e 0x113c01688b7178e) (w 0x27942fd8a98818f 0xbb6392860f168e 0x22bc161829d1161 0x1d7434b874b05da))))))) (q (q (q (q (q (q (w 0x210431387610eae 0x31c3da84c905fe 0x21bc13282cb142e 0x209c01688b7178e) (w 0x65c01240c7889e 0xaa40ae814d07ba 0xcbc42c830901e6 0x1e543ea86e70122)) (q (w 0x5840b781650ec2 0xb2c50b87650c4e 0x209c45b886f04ca 0x124424686870f6a) (w 0xb42278bc7018e 0xa642b68280804b 0x1a5c4f281fb0eee 0x26a401f87570e4a))) (q (q (w 0x189c3b086bd03ea 0x2eb443740c78362 0x159a0cbc44f029b 0xd6429b836d16d2) (w 0x37413d428189be 0x15a42fd80a684f7 0x1ed4248865b0cb2 0x9430780c705b2)) (q (w 0x209c45b819704ca 0x113c50b86270eae 0x113c45786af005a 0xb0c1408686814f) (w 0x15a42c689db1162 0x209c45b819704ca 0x1d743a5828d014e 0xb42278a170c4e)))) (q (q (q (w 0xa0406288b0818f 0x31c32d8687079e 0x22cc441863f051a 0x65c1328025142e) (w 0x113c413802d116e 0x2e12140c0a709c2 0xfc445883590a6e 0x1a5413286b313b6)) (q (w 0x374597429d8ad2 0x1a1c14e86570bf6 0x183c140884104f6 0x22dc0cb8025142e) (w 0x29c2278827005a 0x196c0638840805b 0xb43da84910992 0x1dda012c025089e))) (q (q (w 0xb60d881fb0de6 0x29e2cd83651211 0xcd2063c3a111a5 0x83213dc2dd04b2) (w 0x23e44a6895b047e 0x2dc40dc8566841b 0x61c5dc428186b2 0x364218429d81b2)) (q (w 0x2aec12987288587 0x30c01d82d912aa 0x2dc421887151096 0xd5c1ac833d0372) (w 0x77c02e42dd91a6 0xbd63078bc085db 0xe5a17cc2ad10c5 0xbfe1ac807b0a9a))))) (q (q (q (q (w 0x90e2ac855b0485 0xbd2180c5ff12a5 0x110428042f582ee 0x153428443298bc6) (w 0xd6451583928687 0x6840de807b06ae 0xc0453141bd9526 0xe4c1ed837f002a)) (q (w 0x183c03d82ff0f9e 0x3c1a5430186b2 0x17d40fb82a486cb 0x30c46541f78c02) (w 0x17e430786ed0cba 0x207c5d788708713 0x9e45948b8112e6 0xbdc41b43998c4e))) (q (q (w 0x2164337881d10b6 0x282c22786270eae 0x239c5c088508743 0xb2c4be87ca87db) (w 0x58406e8181145e 0x120c4a08a0b0cde 0x239c33783ed0742 0x120c5628af48743)) (q (w 0x183c1d0857f11ce 0xc342d286648743 0x2ce439a862f0d16 0xb3416b87b50086) (w 0xed401682cb05b2 0x11d42e78b4b0dd6 0x16dc31f84dd0362 0x1d8434b844f1166)))) (q (q (q (w 0x23e439687570e4a 0x1a72021c6270eaa 0x1ed416c82990186 0x13c40d483890922) (w 0x15fc1ac854704b6 0x1d8434b8043115e 0x209c30788410c4e 0xaa4227802504f2)) (q (w 0xe8422788b11426 0x1e2417b87968087 0x282c1cc425b8cde 0xf92166c043089e) (w 0xbde2bf83590a8e 0xbdc1d082a90599 0x10ec021866f081e 0x60455687a2859b))) (q (q (w 0x189c3aa88f902c2 0x2504227860f1036 0x28ba1c4c4830cde 0x98c3b282cb022a) (w 0x584337819104b6 0x25041c486270eae 0xaa412dc4830cde 0x103c17b8a0b059a)) (q (w 0x10ec1d080430cde 0x18e412e82048087 0x27ac112820d0396 0x8163aa88f9129a) (w 0x20a2106c0dd1129 0xd02166c83114d2 0x36c4c042f78bbe 0x22545b688448713)))))) (q (q (q (q (q (w 0xe8645e8483041a 0x1ba440783590f9d 0x19cc0c989b1140e 0x26cc14943e58906) (w 0x10de16c83ed836e 0x3ac3d380c31286 0xd9c3e3818105ea 0x1cb447c82cd04e2)) (q (w 0x189c3b087550d2e 0x208450a860f1052 0x120c418882d0fca 0x113c41383e5103e) (w 0x256a138c43b0086 0x125c47c82a50612 0x1d5402c805b103a 0x26d4313838f09a6))) (q (q (w 0xd2c35587a700d2 0xb0c40d85f70c06 0x2dc40cd83570f9e 0xf9440f827106b2) (w 0x1f9450a843b0372 0x209c24180431062 0xb040164271889e 0xa9c1a088411552)) (q (w 0x289c351856f0ada 0x16640308a6910b2 0x1d5c45b88b310de 0x173c47c87610d2e) (w 0x113c31387550e5a 0x29441388043142a 0x1894021844f115e 0xed401642a7804a)))) (q (q (q (w 0x6c423a82d90dd6 0x17744f542cd8e4a 0x3142e084a907a2 0x1d2c3aa88f90e5a) (w 0x3162cc86270eba 0x16342de83f10119 0xb2c32e85690b16 0x99c12b879511aa)) (q (w 0x18fc2cc80c504a2 0x1ed427088b31106 0x1d2c3b086970076 0x17ec03486270eba) (w 0xb0c39d88410186 0x6e45b88b6f161e 0x1f3c1ab844f0c1e 0xf9c05443e586b2))) (q (q (w 0x1e40c783fd071e 0x31412882670f2a 0x18fc43782b31082 0x294422788b31106) (w 0xf9424886870f6a 0x189415384e106b2 0x22dc0128271142a 0x2e3a153c44f0086)) (q (w 0x10ec43c83e58ce6 0x10ec5c788708883 0x132621d8b8e8927 0x1d4c264820d1071) (w 0x30c24986270eae 0x8362418a15112a 0x2aa4160802d1071 0x1a8c42883410552))))) (q (q (q (q (w 0x15b42e78a69144e 0x1a5c39688f90ade 0x1d843ab875500c2 0x21d443885990c4e) (w 0x2854220820d0ce6 0x83635589fa80c3 0xb341a782c30f79 0x173c154884b08ea)) (q (w 0x1a5c392872d10c6 0x189c3b087570eaa 0x1842418a151186 0x15bc2b682f68583) (w 0x276c5348a270d46 0x23e43a580c70b32 0x189c3aa875d0e5a 0x9c41328043142a))) (q (q (w 0x216c4358bb8859b 0x1edc06c81890586 0x22fc4018265018a 0xdbc28842f78372) (w 0x1084355835313f6 0x374486833b15ee 0x200c0dc82f71086 0xcf403082c1059a)) (q (w 0x9c450a860f0c7e 0x10c2aa82a70906 0x2d742e040618c4a 0x16643ae874b044a) (w 0xe5c027838c844b 0x19cc4f0893a8583 0x79411242cd90f2 0x1cb414c82930bca)))) (q (q (q (w 0x189c3b087550d2e 0x89431341e58b32 0xecc1d68022844b 0x2cc1e88737008e) (w 0x7ac2f085dd0c72 0x27ac10281cd03d2 0x134424b855f0196 0x1d2c35185bd07e2)) (q (w 0x1d7435e872d11f2 0x1d843ab87550ebe 0x95c12e8599067a 0x7940bc8627044a) (w 0x9bc32a82cb0ad2 0x17ec1ac8a150c1e 0x120c5b780c30336 0x2f0c3c64023859a))) (q (q (w 0xe3c128826700aa 0x1eb403486ab018a 0x2dc416187071072 0x8c33988750372) (w 0x285431f833d059a 0x108c1ac87cf09c2 0x261a011c4830336 0xb7414984e50656)) (q (w 0x1b9c34b88f9092e 0x26d43b0875509a6 0x189c01d86ab05b2 0x6e416187150f7a) (w 0x108c1ac88d31292 0xcf45b780c30336 0x8f 0x0))))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,51177427936563469212387987540404125700),(1,122607224676495),(2,138554573168781),(3,262463237855265752723526688774),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(15,436884902009806879),(17,42041703712047387150193135368559657001),(18,9445872499601592754263),(22,8458527407222744255625150104674310),(30,8412679160296561352741),(32,1724914395572043808),(33,9335137995262341881943),(34,8892402627796626940069),(35,326709125959567188473268727323876135542825),(40,136903963369620),(41,113260906021007),(43,74357498236005667501695111),(48,76473044619812283832131671),(54,720658413684662405),(55,114362498031749),(66,14020088513049668362285),(68,32038674249289998237229062),(70,4422080338314117699579800034803847),(71,72845455265533977341075592),(82,4462669914206844764081977826623621),(83,108203030288100962368938063),(85,4868293345967529398097962876371080),(86,299612923976687449788758859793),(87,1720435537305329726),(88,1008926177124515936),(91,7342691439533838475398),(93,13208422760010325221414),(99,13577884568688433569833),(100,2535576054278599099717986134999084),(102,118209647952019),(104,968373436358566035),(111,14765236357),(113,14429888645),(115,36573843258876828470976529),(116,11363649242107862130708),(117,9003001988959463268500),(126,1387190602873348132),(130,999917328669073543),(132,8191250673024489439367),(143,36573843258876828001214481),(144,1153045214430625985),(151,549711270910478344306795102350),(154,8744747577974843482260),(156,11806335077677747380245),(159,1035950524204638342),(165,13909394532861196697679),(166,15033172032),(167,13503521126143398363185),(169,13208413748962578186278),(198,132506252222621),(203,123153423196224),(204,9187550532977523703905),(205,15369732306),(206,127557309071505),(207,9335178524913699397813),(219,51177428023221085793878941840464576518),(220,1802373),(222,127558852845737),(225,810742502202318980),(226,1026915284316102788),(227,1026919682362613892),(231,120960239321221),(232,157163564371742350602717788453561596511552740701403275622751838249),(238,9076838540037728886919),(240,819750800968704134),(241,1035927981531660455),(248,1387177408666705956),(249,13208337187768711503919),(251,8375677594009993519254),(252,279807395833728110513388732462),(253,11363649245956354228265),(255,37783101291024319976538160),(257,1099008066954502370),(262,1044958823239434375),(264,9003074083391570214949),(265,1711436585125773371),(266,9076653868809680478247),(267,102266259734690),(270,114861087508177387602190381),(273,1720443784716410942),(276,37480722203630075017445425),(281,28253823080),(284,139104395993245),(285,210014908588079),(289,1657456611449176144),(290,810742502202318997),(292,481942341512052772),(295,549707643026093256057979797638),(298,88517128732700),(301,42041723991981111166226335614274035777),(309,837766848812695697),(312,76473044349570466458558504),(313,74357461319995124302078087),(316,1157564208629153856),(317,11806208965891655467037),(320,9335097462319832858792),(321,93091014645392451370721300),(327,285878855907294329666446895710177554464893026297077804),(331,9335169512214403211384),(334,9003002006002027700374),(337,60150036978055297937506438),(339,76473044601797885322649687),(352,127557309071495),(353,14765555869),(360,250083535267882063511752671273),(369,1387141674538803220),(373,262462633392378466706752110620),(374,69822771817639228533178503),(376,1139514621721690274),(377,5132068668962635871980456785469597),(378,139099093852317),(380,16107511920),(381,7708197100478707265419444872511524),(382,126034501659974902867107860),(383,15369633961),(384,9335097462869789950121),(385,1139543211977179296),(386,1135012671898681500),(387,8458527442281703817503829112725540),(395,869299742987010207),(397,860288145685758111),(399,864796144030826669),(400,105565935550622),(401,1085494518890414276),(402,136903292125332),(404,108202919607636519708975187),(413,990891434696556676),(414,67),(415,1008928925903593630),(417,125909249368228),(418,1612420614974136387),(419,887298196832829572),(420,896305396087570564),(421,950348591616016516),(422,124804368744580),(424,32039854985043497856811012),(427,1876115),(430,73753035317191151109456005),(431,125908712800453),(434,65894242622850079749456006),(436,1468220762757849094),(444,122060220784775),(447,1035945575865442438),(448,4612235510912603635741),(452,70126147096801536703266965),(460,42041723991981111166226335614274109504),(462,923326993851793540),(464,69291202203617478616847988686353907753),(465,932334193106534532),(467,139104932913377),(468,986377388634980484),(469,119860593524899),(471,113945870734198511432958029),(476,1076480171736342663),(480,134154513129620),(481,495449289687171103),(489,13577312602189103489072),(491,1071984270166769830),(492,4464580466589988847624),(496,67103094659984316997820566),(498,9335133490567028850881),(502,520002634225206450461922663505961637019654),(505,309519165997544756919495245870),(507,74357498236005667501957255),(518,114861087508177387602452557),(525,68010157747890537482051728),(526,16912916604),(536,14765555860),(539,520002634225206450461922663502111735709702),(540,138005085651092),(543,4868335426557808142852849075134494),(544,76473413554725093500444736),(547,122060220711062),(550,123709488226454),(553,1711436585126060123),(554,1035953266741813289),(555,126035018123768025208995866),(567,208924121587804),(570,13134545706772720951337),(581,98967322140813),(592,1720442134777831503),(610,981897982156111924),(629,107599010140684363212816420),(630,9445872513349582594196),(631,178128199131140),(634,1062977070777794724),(637,210013029621791),(642,77380587593332631719485585),(644,127558718603428),(645,1139547611097530583),(648,1026940575633997924),(650,711654512695975969),(662,604186074354943536044875022504),(663,8523220008206863573127),(664,277331515939669825596911108140),(672,100615985537171),(681,25234841721),(683,210013029638203),(687,25636462686),(688,604186074244249544311061151885),(689,11363433064927097757716),(690,1134990129024237692),(691,626467786025566774630070681732),(700,8523220018653901873302),(701,4464580475936307404829),(702,13429788191944442740780),(706,1153045214430617760),(707,13577312602188096593959),(712,1080994217999302821),(713,1135039063399170220),(714,1135037413527748780),(720,4259926913787340069807274834045645698254536735),(725,74357830281905344559308966),(726,596756015972345009425934524512),(728,131957436235982),(729,131957436039342),(730,131407076245678),(732,123709488013469),(733,633901773675297423283573186764),(743,108203325431501441642864647),(745,122060220211335),(748,25703686248),(751,210014103412795),(755,1878068121400131634),(766,484580867950477526198262923972349360717860),(782,16712130662),(794,623995533130310267332200071364),(798,127008694296791),(802,1819512527936544812),(805,1711436585126035516),(806,15101173908),(807,14020556910503813685308),(815,3383639),(819,136349240860792),(824,633901471333153050184327495884),(833,563016480854884414),(834,67102393472023290916814995),(835,1139533865859792992),(836,9187541525778134745284),(839,89464680070542517336350758),(840,1769972931565568044),(841,15385147558008749203476),(842,24764162152),(843,3547445),(844,4612077867332318527519),(845,15089914069593136472110),(847,11806425149670295044137),(848,2150190453584401461496005454520324),(849,210014103625815),(850,8043748802220791185540),(851,3416349),(852,3547421),(853,123709689569415),(854,1720443784716410974),(857,111225344855152482161532969),(858,119860593524918),(860,3449129),(861,1135026966690889852),(862,3547433),(863,14499618272979467206722),(864,14942340130748496445506),(865,1783483730447679532),(866,262472003526792244406432153644),(867,1819512527466643500),(868,1842030525603495980),(870,1035947774888738918),(871,1715907196317302832),(872,4612194980714644938793),(873,15790975927630359339028),(874,132506252247209),(875,208915598762076),(883,3547457),(884,981897982156013608),(885,13134568225872583925796),(887,945823066384058867567972327468),(888,3318085),(890,3252551),(892,3252569),(893,3318087),(894,114859316620739711664037924),(895,6198808639032118452264),(896,88512699531280),(897,756685010740740136),(898,1026900988382969956),(899,864771401797632064),(900,3416445),(901,756693250768879644),(902,756685010942083112),(903,1134987379439861884),(904,123705863176220),(906,1080944183911415920),(907,981897982155915292),(908,963850593599782998),(909,15348127970173423058976),(910,13614134027244725207072),(911,3514721),(912,100065357119620),(913,140752589545631),(914,3416421),(915,3449189),(916,51177427936563469212387987541813526534),(917,63472786966907651102848931733105393708),(918,3383655),(919,1441256888481579056),(920,23112548383267963807263942986054783806421172879380),(921,68008276134952968137179152),(923,262470492037476332793191841836),(925,1008886589873487968),(926,13540387581146570522690),(927,8264843959344669630517),(928,810728206269186100),(929,277332120402588641210264829996),(931,13614260143428863828028),(932,13909353997715502661680),(933,3481969),(934,13154549853),(935,9445872513900345131069),(936,657604719426961424),(940,1080943079768596521),(941,73752777035749226500964513),(945,864791743903596608),(946,4464580475937112850464),(948,824246153520529555),(949,107598382910851808959569961),(954,614087781132905173920030982280),(955,126034354072493372836585513),(961,1116979029250982008),(962,4464580475936307413023),(967,14899929271),(968,132506655137927),(972,6641507992001781465140),(978,1139534411655708806),(983,1720442135448633391),(984,1134992872366907445),(989,11363685274753373192237),(993,14094753691269427855407),(999,16980336836),(1000,118207634505758),(1005,13577312604388730470447),(1009,1035953270835585129),(1011,609134207402548785087855706262),(1013,1116980128896811128),(1015,130857387729111),(1017,16711483432),(1019,2039848),(1020,9150598491985956544632),(1022,9150598493085333971064),(1024,3969881134529877421745685483828732001161388068),(1026,13208422761659592663110),(1028,10671546500),(1030,8412395414831426732062),(1033,115465993126336620609208367),(1035,20771398479259925756917312190813782062),(1041,132506520920200),(1047,8412724196295184293984),(1054,1117012568181407864),(1060,132506520756388),(1066,1085493419378278533),(1072,8560325195776425787526),(1076,1008928926910234782),(1077,887309742778802308),(1083,1112516666678870180),(1087,36573843258872979106553885),(1088,1116993323036344440),(1090,210022760923198),(1091,139103322128580),(1092,8560329705973257527462),(1093,936862535101046920),(1094,8855482117500010045603),(1095,9445818456959310471328),(1096,633901773896676373164203933900),(1097,8523395679379461947524),(1098,9445872508401713160340),(1100,1116972980930379896),(1101,66499000473372251483439244),(1102,4464580475937247166496),(1107,9076870067983295602854),(1114,15680241428791619616816),(1120,16711991398),(1130,51177427936563469212387985891740778502),(1132,140754200477925),(1133,132506654990502),(1134,851279296895164548),(1138,1008923977161056320),(1140,123159665098873),(1141,626473226892776309469433274421),(1142,210015110283326),(1143,1139503075641204841),(1144,108313439240333),(1145,14056855885013754445856),(1146,8302039248048467902494),(1147,1080989266169765993),(1148,3383679),(1149,3137917),(1150,4612100397426224365599),(1151,83021986971678),(1152,134154512662661),(1153,309521886228302930912586989648),(1154,37388391492415612455351320516559511687),(1155,8053588008),(1157,8855464099249048592480),(1158,14765670581),(1159,37783433354935644885319712),(1160,1153054010859307228),(1161,1441205211434975263),(1162,8412526037911579992116),(1163,140754200477928),(1164,176479804309566),(1165,4464621029777121869872),(1166,7932847631706153353351),(1167,1049444273005002792),(1168,9003074083391570215081),(1169,12886286400),(1170,524328),(1171,1581096),(1172,2629941),(1173,15827743316089871400992),(1174,127008023134358),(1175,210015110414430),(1176,1108009217821393055),(1177,134155519803597),(1178,8855473075661977755750),(1179,122060220391559),(1180,28412155116929533650141204),(1182,9999646748),(1183,14765629588),(1184,1153054010859290784),(1186,3023207),(1189,13577348635934461657136),(1190,15237519568823500128294),(1191,968383332164452484),(1192,1080990369707925609),(1193,9335151507164830122189),(1194,36573843258872980180303901),(1195,1108018014988288207),(1196,716158662482231432),(1197,1720437186975481918),(1198,16979828883),(1199,262470492037476332793661743148),(1200,426024),(1201,127557107761288),(1202,3416373),(1203,876584),(1204,1384568),(1205,1153060607593439420),(1206,16711868551),(1207,4058707070319363227680),(1208,279804976653788186213557207060),(1209,810736450055700532),(1210,88521222914112),(1211,3468280653922062196768),(1212,9076653868811560468639),(1213,3449209),(1214,4464580475937112719391),(1215,92368977051688),(1216,70126147096801536703266948),(1217,1013396237888684168),(1218,210013029883966),(1219,210013029646387),(1220,77380144857964063808397509),(1221,3121529),(1222,37783433282875301464145940),(1223,1711436584387518493),(1224,13758603412),(1225,208915598639164),(1226,208915598770236),(1227,2039860),(1228,4612100385331395133472),(1229,1445724208050700348),(1230,940942028867007175288410374204),(1231,756683909819277361),(1233,100615985463441),(1234,16712073328),(1235,89464348029142593159110694),(1236,89464680070535919931039782),(1237,208915598770268),(1238,42041825443638678169279933591151755396),(1239,1080989267109322861),(1240,1153045214430617793),(1243,633901773896676373164203933905),(1244,100067437764742),(1245,14020088513050473668653),(1246,117658348167263),(1247,140754200355045),(1248,8892375605650314944687),(1249,936835043887792261),(1250,563016480854868028),(1251,1044961022799282309),(1252,1711436584052031539),(1253,14094467253),(1254,1387176309222187028),(1255,16980263069),(1256,138555176222760),(1257,14020088513050473963612),(1258,135254830145686),(1259,14020088513050473570349),(1260,9298023808193998979227),(1261,13577348635934797389872),(1262,11806208974137992675345),(1263,134154848600212),(1265,1720442133703827487),(1267,132506252263593),(1268,13577312602189640368176),(1269,1720442135448969310),(1270,3121509),(1271,1607853794636169276),(1272,9076811512392852299974),(1273,1108009218089869510),(1274,118210789040275),(1275,74961592138865116760277112),(1276,126035128867289459990429732),(1277,127557309087879),(1279,123709689569413),(1280,13208377720715449483334),(1281,139104932995303),(1282,8412471989218493407262),(1283,1153060607928934560),(1284,9445818456959444705440),(1285,1035953269896061033),(1286,9445818456958974943392),(1287,9445746396066401747101),(1288,14020088513050473963580),(1289,8486511172590022500448),(1290,1080956277666685031),(1291,8855446054064213532768),(1292,1013430876330262687),(1293,9076843046387410083975),(1294,8855464075059792781364),(1295,8781690634858913120422),(1296,14430011573),(1297,1013430327111630998),(1298,1080989263015518249),(1299,13208364209916567396390),(1300,1044962121102721159),(1302,1085494518890414216),(1304,8486529193585601749044),(1305,9076870068535266418886),(1306,1098993767732551813),(1307,8855301925678172479529),(1308,1085494518889906311),(1309,1720443782971269151),(1310,1135007172125007933),(1311,1080989267109290089),(1312,1720443782971244575),(1313,8855473082259047522356),(1314,810733703222796349),(1315,1035953269560516713),(1316,824251100920053800),(1317,824257697989820468),(1319,10921224649951651635236),(1321,210013231210558),(1322,1130538760830238870),(1323,11806425149670160670752),(1324,9445872510601273245915),(1325,9335092958720138051752),(1326,1117018059497611305),(1327,936862535100989575),(1328,1098999269451800733),(1329,16980263117),(1330,9150589481488032718968),(1331,8302034753246746378385),(1332,1612350795918647366),(1333,981897982156210240),(1334,7674638256169058181253),(1336,1139532215585407016),(1337,9076843046387410346119),(1338,107599010140684363347304516),(1339,1711436585461653564),(1340,1044961022799741061),(1341,1108003719927292039),(1342,968387732626989206),(1343,1711436585461653596),(1344,9150553421901131186296),(1345,126034981293335217824931860),(1346,15503966423),(1347,1720442135448657967),(1348,1603340298196131876),(1349,626467483646330737405467590684),(1350,13208337187768912715823),(1351,68009715161141307633746065),(1352,1157525168114761792),(1353,15504023716),(1354,210013029670971),(1355,1139536614974398628),(1357,1441220604597854240),(1358,108312969494662),(1359,1139547059999326328),(1360,15503909014),(1361,990910127736791068),(1362,13134824933800324931652),(1363,1720442134375030846),(1365,76171329655755785660235924),(1367,51178016225478991900676069276831260692),(1368,1044961022732017800),(1369,981902380337037398),(1370,118211594346631),(1371,9150292207624044707960),(1372,4501428928088392564768),(1373,96725429056282854917668884),(1374,74961333834901890245099640),(1375,1044962121573073032),(1376,1085494518219407496),(1377,1117025213370474616),(1379,14610298741271156064322),(1380,1080983771162443888),(1381,127008492937366),(1382,1108003719927685279),(1383,125908243038405),(1384,609136625549358428175966994566),(1385,1085495066833854599),(1386,127557309087877),(1387,1139532215585505332),(1388,1098993770954137747),(1389,1085495068646211720),(1390,936857587298787463),(1391,7674732831760427630725),(1392,131957436063918),(1393,1468220762757849127),(1395,14020088513050138124341),(1396,4219246330294658346999938901147780),(1397,1153045214564835488),(1398,299615645498825792032900194333),(1399,37783101313563761341857872),(1400,609136323133350497794323972231),(1401,756692158707171368),(1403,139103322013844),(1405,7708197100478707247403394881036341),(1406,1108007568553951415),(1407,69823804992959184500867207),(1408,7342560826347343609896),(1409,950348591616041092),(1410,14093821435703349223455),(1411,123155302629472),(1412,1121526065091354820),(1413,135254360244374),(1414,134155184300228),(1415,134155788320978),(1417,1153054010859307168),(1418,136903963328660),(1419,134155184259205),(1420,4612194980714980483113),(1421,136903963328645),(1422,16979828869),(1423,4464598511778850947140),(1424,1013431976714305681),(1425,62870046294216368882516103),(1426,27918278760),(1427,1139534415414280396),(1428,139104395993248),(1429,74960485185585412266180756),(1430,886453928013460644046087454726),(1431,15369650324),(1432,1040449725517054102),(1433,23958855784),(1434,1067452079008948356),(1435,711647912471830561),(1438,139103322128532),(1439,1607818055877165076),(1440,1108003719927685270),(1441,87421241950353),(1442,1139547610023608468),(1444,107598382910851810972835881),(1446,1044961022799421573),(1447,1108007568553951367),(1448,136904097587335),(1449,881451091441421184915596673085),(1450,75264192600716641195188359),(1451,9187577559523157352663),(1452,69292256827015030466957407054790623285),(1453,71637304344289428509073540),(1455,16980304077),(1456,16980304029),(1457,1044953324808372359),(1458,1044962120297414791),(1459,87970997764231),(1461,1441187618913255455),(1463,15369732244),(1464,15369732277),(1465,15369732311),(1466,14765711541),(1467,134155183751315),(1468,9224480056517353636003),(1469,132506520920197),(1470,864791194482745397),(1471,1153058410315284721),(1473,107601666449312979251273769),(1474,1044962121103302852),(1475,77380144848956866029813934),(1476,114362498449541),(1477,716158662347915399),(1478,8302039255747332260001),(1480,111225344864159681416273961),(1481,206716307120169),(1482,15503909011),(1484,127558718456006),(1485,132506520838351),(1486,11806353092076257116189),(1487,968387732627292295),(1488,14020088513049064284205),(1489,139102986625172),(1490,139103322169525),(1491,9076622340864584368191),(1492,4464580475936307404817),(1493,1108007568822427798),(1496,136904097587350),(1497,65894242622850078675615876),(1498,1108003719927611575),(1499,1441187618040913952),(1500,9003001988959463194772),(1501,4464580475937112711197),(1503,15369691284),(1506,8892344050210917433480),(1508,9335178535359059173437),(1510,1720443784515035223)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2693902,get4 s2693902 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2693902 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13e432e822b0489 0x1d743a589db0ad2 0x2854307828d0c4e 0x1972059c26506b2) (w 0x542c58a9711ba 0x1a4355838f06de 0x183c0dc8b710e82 0x17fc2fd83590f9e)) (q (w 0x316241819b0846 0x2dbc50a80470166 0x17fc2fd83590f9e 0x8e01184830336) (w 0x182023c1030549 0x10c13882a70046 0x20ac33983a08047 0x10c49a86270eae))) (q (q (w 0x18622780231162 0x1aac4fd836f0d99 0x2bdc3d2842106a6 0x2112059c807167a) (w 0x3643dc828301ba 0xa92059c0b30186 0x2cc43940cb809a 0x189c3b0869700c2)) (q (w 0x24d43128555117a 0x8c45880431056 0x26c43664061889e 0x183c33986550b16) (w 0x66c2fd83590f9e 0x8c458848300c2 0x1cc415240b3889e 0x16402d87d910ba)))) (q (q (q (w 0x255416c838f02ca 0xd2c3dc80690d56 0x201c0dc80c50586 0x180c2fb83590f9e) (w 0x30c0cd84230bfe 0x21cc132848316de 0x20ac46680610166 0x10c01188b1126a)) (q (w 0xae44374023889e 0x1d6a021c023089e 0x2ca448889e707c6 0x120c307843b00c3) (w 0x8c059c44f04f2 0xf9449141798086 0x10c011843b03cb 0xab442c404382f2))) (q (q (w 0x7a6011844f02f3 0x7ae534843d12b5 0x4fe488813f13cd 0x279c09f836f0eb5) (w 0x19bc241860f1222 0x8c21d813f9652 0x86c4ed420583d2 0xd9c0fc85fd0112)) (q (w 0x29a40538a270d46 0x1374431885f0b32 0x23e439687570e4a 0xab43ae874b0eaa) (w 0x189c0f3830b061a 0x23e40f582f8814f 0x29c31387550e5a 0x29c156885a814f))))) (q (q (q (q (w 0xcf40218023040a 0x10c09f89508087 0x10e011843b03d2 0x29e1fd8407001d) (w 0x8c21d854d0601 0x1eec4ed40438086 0x217209fc26105ae 0x8e0218023055a)) (q (w 0x10e5838b770e75 0x180c1a78aa5053d 0x197448684310ad2 0x2e120f4c0dd0c1e) (w 0x1ddc343834f07f6 0x14ec41388af16b2 0xd4c4ab801483d7 0x6e42ff84210696))) (q (q (w 0x12444e7895d0586 0x21040f582d90f6a 0x1d8434b87570ffe 0x189401286810c4e) (w 0x21643108197064e 0x21641548023089e 0x5e62278179089e 0x2c42e485c714b1)) (q (w 0x75c4b1839507ae 0x1a1c0dc804306ea 0x146430785ad00f6 0x113c0bc890b105e) (w 0x108457f40438046 0x2cf457b87a50bfe 0x15bc184828e82f3 0x9f413f81df054a)))) (q (q (q (w 0x3a454182990e0e 0x1d8c0bc80c3019e 0x6c442886210372 0x1fc443a88711072) (w 0xe641f28441103e 0xcf4241844f0876 0x1c943b086970046 0x189c3aa88f90eae)) (q (w 0x96c02141798086 0x2f243b5419782f2 0x2bdc2fd834f0eee 0x1c94241860f167a) (w 0x1a407b8af083af 0x1c0c40e81eb83be 0x7ac42d41f98dd2 0x7e40eb85110e0a))) (q (q (w 0x17fc211842106a6 0x6e459e8af70bee 0xec21b41d78906 0x20a4418897f0f4e) (w 0x364061833d105a 0x3dc21f81d083d7 0x1ef400d87ab13c6 0x3a414182990bc2)) (q (w 0x1a5c35e86e70362 0x23e43ab87250ec2 0x1d743a580c70eaa 0xc3419740e98c4e) (w 0x99401d82d911aa 0x3a446187051516 0x33c06c81eb018e 0x13f422781d70186)))))) (q (q (q (q (q (w 0x1d2c47c86e7067a 0x1d540dc81970eba 0x1d5c3b0869702f2 0x8c02184830c4e) (w 0x1a457884c4818f 0x17fc210835303be 0x1fa459e8af70f4a 0x120c0dc8a4b0c42)) (q (w 0x28642d988a681d3 0xccc18482a50302 0x14bc049878902de 0xdd402e857b0f92) (w 0x24f43a081df00d2 0x188452580e9019e 0x206c425883704ca 0x5e40cb81b9018e))) (q (q (w 0x120c31387610dce 0x79202ec0430046 0x174021843b0166 0x183c33780608127) (w 0x150c53940618906 0x1c82059c5ff0bee 0x108c05987a5111a 0xfb2059c543167a)) (q (w 0x216c3908b7d0076 0x23e4193886310be 0x189c3b087550d2e 0x33c06c82ad106e) (w 0x6e403080b30186 0x10ec19e805d0126 0x17602184830046 0xd4c3d281dd14d5)))) (q (q (q (w 0x1d5c39281e905e2 0x8c3f888710c4e 0x17fc2fb80dd15ee 0x24342fd819f0842) (w 0x24e021805d0906 0x2ca448889571719 0x832059c4830cde 0xdb45bc40c786ea)) (q (w 0x17dc063833b15a2 0x243421085ff0bf6 0x164414f40c78372 0x9cc17840e98cba) (w 0x58426941798f4a 0x145c13283e90eca 0x68c40887e516f2 0xe2c07482cb02f2))) (q (q (w 0xd4c05980c70706 0x180c2ff84210126 0xaa457b85f70bf6 0x183c21d80dd121a) (w 0x10c02e84830046 0x11e0ef80468127 0x17602e82b50125 0x33c08983491459)) (q (w 0x19bc4a087910f4a 0x120c0dc88ef11ee 0x24c21d80608127 0x186011804300ba) (w 0x24c03082ad147d 0x10e021805d0046 0x1760e0836109f1 0x9614086510049))))) (q (q (q (q (w 0x183c1ac84f114b6 0x8c29b81bd09be 0x31401240618086 0x137c307835909e2) (w 0x10c0118537037a 0x1dfa011c061051a 0x7ea012c17302ea 0x5cc16c83351252)) (q (w 0x1864c285a08087 0x189a049cb49117d 0x107c22240b39316 0x148c49688c8818b) (w 0x157c3bd897b0c4e 0x259c20f8449092e 0xac446b80fb0c46 0x16a451940c790be))) (q (q (w 0x44e2f7844481d3 0x22920bcc10713a9 0x160424a40c7818e 0x10c42ff842109e2) (w 0x1120cbc359165e 0x81c1cd84070b6a 0x12c423b84d2808b 0x10c41c4842e833f)) (q (w 0x75e25b8a6683a3 0x77625b83e109a5 0x15a42968207063d 0x217438484df15ce) (w 0xc2419781ff0dbe 0x2c6442d82650c62 0xd640e841e5903a 0xbc00284f483d3)))) (q (q (q (w 0x44440480a306c2 0x5bc3c58a8f0122 0x1ad43b986e7066a 0x11dc24084cf1326) (w 0x1ec40c081e908ce 0x2c6442d82650f56 0xbe40e886710c6 0x36c0678b550e41)) (q (w 0x2174233805109be 0x1a640ff899910ae 0xbc3e58165061e 0x99458c885b03ca) (w 0x219c42c867510c6 0xaf415d881d0f56 0xadc158862b0c52 0x1f2a017c9970f62))) (q (q (w 0x265c15887b1003e 0x3ec15241e5805e 0x22ec41188c683d3 0xb1c13a821683d7) (w 0x2a3c0488159178a 0x23e0c883ff011e 0x2462b585270b7d 0x7e62f485f50c69)) (q (w 0x18ec207819b136d 0x1344307842108f2 0x8c436420588f2 0x2b60b780ac841b) (w 0x86e0d281a70c09 0x1112102c4af0409 0x8b4296422586d6 0x12cc112422d89e6))))))) (q (q (q (q (q (q (w 0x9162598aea844b 0x1b341a386a50645 0x5400c800f1592 0x22ac29488a084b7) (w 0x188c5da4261904a 0x44e2f4811284df 0x9141028a07164d 0x2952102c6730326)) (q (w 0x117c25f42718be6 0x13d2139c4470896 0x213a13ac3590a9a 0x9e63b28a450f62) (w 0x30213fc0790f11 0xa06213828b0202 0x8cc3b68b331339 0x1b2439c857c8467))) (q (q (w 0xa9e16c801e851f 0x13da15ac2e70da1 0xb6c00f42c78a6a 0xb7616d832e859b) (w 0x30c2ff82110531 0x119c2b48b6f161e 0xd6430986490c8e 0x68c0d385128423)) (q (w 0xbc63fd861f06e2 0x1a2217bc023107d 0x151430484f7166a 0x69c0d18a1e85f3) (w 0xcce1588720863f 0x2054009800d002e 0x107c307821a8677 0xc240f487208437)))) (q (q (q (w 0x4c00681a5002e 0x18c42ec86648683 0xe0e522899286cf 0x1fa449e8617053d) (w 0x69416582db05c2 0x68c1a043898342 0x99434a80908683 0x150c38288110e06)) (q (w 0x3400b85370a76 0xedc40b438b8026 0x24bc185830d0c8e 0x23e41b386311326) (w 0x1c143ab87550e12 0xbc41c48a930c4e 0x4c00680170716 0xe2e40587f50342))) (q (q (w 0x1f941ccc2ad0e41 0x5c54987050a52 0xe2c0d08013001a 0x1f1431089788717) (w 0x5c184830f0e42 0x68c009800d034a 0xe2e1c588068743 0x4c00680170e0e)) (q (w 0xf4607d87208767 0x14ec2d983e9088e 0x8c38c82f106e2 0x83c2cb83b31032) (w 0x201c009800d002e 0xc7e1b8831e8767 0x28440a785750e79 0x1c24382832f0c8e))))) (q (q (q (q (w 0x1d843ab8a930dce 0x189c1c484a9094a 0x202c3fa81a10d06 0x18c440383a10716) (w 0x5c00980231032 0x1c820a7c519001a 0x5c0a7850f0c42 0x69c0d18013001a)) (q (w 0x53e403831f0ff6 0xc7e21884670c95 0x5c38383b3029d 0x1c520a7c013001a) (w 0x6c450887e50aa2 0xa642f082110e0a 0x30c06e87410526 0xe2e009800d002e))) (q (q (w 0x1c841d0c2a90fd1 0x154438184750767 0x1c141a78a110e2a 0xe2c233864f0862) (w 0x1a5c39287091326 0x189c1c487610eae 0x206431881a10a32 0x3400b80130046)) (q (w 0x1c8401683a08717 0x1a5c38287030b9e 0xedc3aa872d0ec2 0x1d5c38486471326) (w 0x18c427e8a470c4e 0x4c01188190712 0x14241cc800d002e 0x5c00981a70342)))) (q (q (q (w 0x53c383838b001a 0xcec00680170026 0xd3c271831e8717 0x54c01086a0863f) (w 0xd8c23a81fb043a 0xc242258703065e 0x188c0f480fb055a 0x1fd40d181a50e42)) (q (w 0x1b9c1c4841f1016 0x1c2439287610d2e 0x189c3aa872d0eae 0x5c00687190a3a) (w 0xab43f2421d8026 0x5c14c87210362 0x1a5c10e8013001a 0x14741c486270ec2))) (q (q (w 0x1f1447f8a7c843b 0x1ffc1d5836b054e 0x107c5d18b3d08fa 0x1c645b0801b16be) (w 0xe2600680170026 0x5c1d0c6230e41 0x26b21f0c013001a 0x4c006801706d6)) (q (w 0x28c59b87fe87cb 0xf74086810b1272 0x125c00184b30976 0x11141d583410896) (w 0xf8410d863b07ca 0x6c16c83890186 0x2d7c5b0860f010e 0x83c104821d1032)))))) (q (q (q (q (q (w 0x1c6420f8707029e 0xe0098017001a 0x69c0d085190a11 0x4c00687208217) (w 0xb64397414f802e 0x6c132862303d2 0x1c0c06c8811029e 0xd0c2848bbf0a8e)) (q (w 0x42c31387610dce 0x6840d280031006 0x1c1c38c81a70346 0xe009800d002e) (w 0xeca085c2a90e41 0x4c00680170006 0x562001c33b0716 0x53e223824f07ce))) (q (q (w 0x68624086791281 0x1c820d1c4ab0d05 0x3400181a58556 0x22d2006c013002e) (w 0x15a457740138ad6 0x7a62cc83c2834f 0x8262818ae30a01 0x83e3ab87091355)) (q (w 0x31210dc4850861 0x1d1c2df421d8966 0x15ac28d85990c62 0xcee23b84d4849f) (w 0xeaa1a0c5691355 0x66a1c4c48108ee 0x16641b3438b88ee 0xe8422543b38a42)))) (q (q (q (w 0xf44006834b0692 0xf0e443870e8743 0x6c17389cd0421 0x84659780c301b2) (w 0x2a0c4fc80c30e99 0x844382856b0362 0x1d843ab86970e12 0xd2c1a3852b1726)) (q (w 0x182431a4211801a 0x1c1c58c85110a96 0x16dc108883d0576 0xe8c1a383a9069a) (w 0xf0c31f800d073a 0x846006834b068e 0x2262107c20f0c4d 0x8440588333089e))) (q (q (w 0xe8c1d483a11566 0x1c0a108c00d073a 0x84610883998732 0x42e108810b0e81) (w 0x88c1d7823f0d89 0x204c39b42118a0e 0x11cc23582d505d2 0xb562598b4e8447)) (q (w 0x1a62174c4af169d 0xa41c843c382d2 0x13c411783bd0386 0x167c49743918c6a) (w 0x36c21a43d387a6 0x52c1118a1087c3 0x1c242b586311356 0x1d2c3aa88f90eae))))) (q (q (q (q (w 0x3dc38c42238eba 0x2a3419643e581da 0x1d8437384dd03e6 0x2c8a0f9c7550e5a) (w 0x27240fd406580ca 0x27720fdc9650e12 0x1c2437e432d82ea 0x5a419a43ed92ca)) (q (w 0x13b444a443784c6 0xd644c0819a887b 0x2cbc1ac8980887f 0x124e25c8baa8883) (w 0xc9216ec26505b9 0xcc19244c9883e 0xd7a01bc41f006e 0x224c225845907c6))) (q (q (w 0x1112267c61f083e 0xfa630f850d07d2 0x3a02bc05715a1 0x27c2222c48f08fe) (w 0x2b62271c61f06ee 0x120444744e58c2e 0x13d626f888889db 0x51a272c42309c9)) (q (w 0xcd227bc14313b2 0x2eaa283c2e102de 0x137c1634509895e 0x12e41af42c78c12) (w 0x145e1b883228a1b 0x10ca1f0c35b07c1 0x17745a9454588fe 0x86e06c821a8adf)))) (q (q (q (w 0x10ca2bdc48509a5 0x15f630b842301aa 0xa0a285c54f0a15 0x3bc225457f8186) (w 0xe6c1d284948b03 0x1a941b5800e8b1b 0xf741dd84c48b23 0x24f4219459b88b2)) (q (w 0x35c039811a8b3f 0x169e30d80c48b43 0x1d021e1c2630785 0x270a2d6c0f901de) (w 0x16fe03983fd1116 0x1afc563863713d5 0x112a2e3c6f70dea 0x2d7c4ea84b90b22))) (q (q (w 0x19ac5bf45c9883e 0x172608385c88b9f 0x175e1ff840b0989 0x16d20bcc62302f1) (w 0x20da136c5d104da 0x182c5bf45b581f6 0x9b613685da8ba3 0x8222edc2bb1099)) (q (w 0x1cb447c82098b8e 0x21041ac821a8b8f 0x291407345dd889e 0x118430245e38f52) (w 0x2e605a80b90892 0x116c26780bf0c09 0x107c05c8433086a 0x2e626f861f0c26)))))))) (q (q (q (q (q (q (q (w 0x2a141b8859b0719 0x1ac3cc8446817f 0xe341c9859b00ea 0xd5c06d83a880d7) (w 0x2e6c3f48407098a 0x2efc5b9806b06e6 0x148c40d82ff06b2 0x2dcc05f88451486)) (q (w 0x2b02035c51906b2 0x6e42d6407580f6 0x24b403a859b017f 0x28745188915150a) (w 0x290a035c41f00d6 0x188c57e4075881e 0x11dc1fc84c488c3 0x1e3c41b44c58776))) (q (q (w 0x133e227883f0b36 0x131626784c51081 0x2eaa267c08b02b1 0x21322cdc61b01ea) (w 0x131626285fd932e 0x181617084711389 0x18a62258623106d 0x18ae20f84c5017e)) (q (w 0x18be251830f0cd1 0x144a31bc0f51685 0xdc426f8537049a 0x9362d885b30c3e) (w 0x2a82289c069071d 0x1cc58145b1820e 0x213420f82f68b67 0x16b43144639932e)))) (q (q (q (w 0x265c426863905ee 0x1cc1ad838e8c53 0x213417b862b0c52 0x33c3a04629932e) (w 0xdcc56b81b91746 0x213417b862906d6 0xe6c19f4629932e 0x18ae55a8836867f)) (q (w 0x18e626b84c509a9 0x1642327c37d1661 0x16044ea80c108c6 0x10c41a987e9017e) (w 0x107c21985f10bd2 0x18ae20f862a817f 0x28d2328c1870929 0xc3c341465581b6))) (q (q (w 0x16b603985ac8caf 0x123c41c82630bc5 0x27d422c85910556 0x33c05f88370f1e) (w 0x1cc3a0884f1036 0x18ac13f862900f6 0x132205fc06b0fd2 0x13c3a080cf070a)) (q (w 0x182c30d86550896 0x16b420f80bf109a 0x2fe4a285bc809f 0x260a225c629109d) (w 0x1ac32b44c981b2 0xaac41c45ad892e 0x1ea449e89588b7b 0x16b43e486050bc7))))) (q (q (q (q (w 0x213c2de806b009e 0x20dc3c785b50c52 0x1ea45228bba8b5b 0x210449884c90f92) (w 0x18a442785bd0b5a 0x13c20f88370c46 0x13e2fe806b0b6a 0x2d445d880b50691)) (q (w 0x2dc232406b8b4e 0x11fc44d40b7885e 0x7de0fb84f08b4f 0x107c58d806b00a1) (w 0x1c94384899c80d7 0x16d607c8b668b5b 0xbb6034837505d9 0x12a432283b70d81))) (q (q (w 0x24bc33286470c92 0x1a5c47c87730d46 0x192302c6310d96 0x14c0ab40658812) (w 0x14e1448125054a 0x2382144c5610799 0xdd41fb440983d6 0x35414f43f78c42)) (q (w 0x1586227873a81ab 0x1972315c10b0e29 0x18840234655891a 0x195e3ac8a36808f) (w 0x196e309835f09e1 0xf2c1e283bf0511 0x2d6c16343bf8792 0x14d426f835f0cb6)))) (q (q (q (w 0x15240fb8274858f 0x3020fbc3590c26 0x1ba421180cf0256 0x9d61ad8353068e) (w 0x264c2db88fb0ddd 0xac4233867b0c62 0x6043918a19106a 0xf3c27e8327167a)) (q (w 0x754154881b05b2 0x141c4cf883083ab 0x2d0c2c687870646 0x4cc1b688350862) (w 0x33c06d83a2878b 0x1da403983a28797 0x1f1c38587a70236 0x154c1c645498796))) (q (q (w 0x163437083f912f6 0x10c42a48133078a 0x8c3e3836d0796 0xac44198aa1104a) (w 0x11dc24086e8878b 0x154e22788268a93 0x1c32334c4310a92 0x1c2c3d3811b0ed2)) (q (w 0x9d2345c97f0f8e 0x19a41ad83470516 0x39a13ac97f0f8e 0xd643c3899f11ee) (w 0x1a2c1e28b4305c2 0x8c41a87c712fe 0xac44198aa1104a 0x25417640e79062)))))) (q (q (q (q (q (w 0x19a63e388db01ce 0x15ac40d82db0465 0xd6441488f70552 0x1d72119c831069e) (w 0x14dc31388290026 0xe3c1c983f10a32 0x20cc418899f0466 0x1e442a940138562)) (q (w 0xdd429780690026 0x2a844128023106a 0x19a413a82b11066 0x2a8415888251066) (w 0x4e19380030f8e 0x2312119c2630a0d 0xfb40fd81a91526 0x98c23883350dbe))) (q (q (w 0x6043df879d1172 0xb6c0b0817702fa 0xd1c19185608cd3 0x13d450245618692) (w 0x14ec569468d8a32 0x98c13287810fba 0xdd40f3868d0eca 0x18041fb469583be)) (q (w 0x1d64184853b054a 0x77c3108765113a 0x103c227882e8d3b 0x14a44fd84f51186) (w 0x14bc34e85190a56 0x77c1ba81e70d2a 0x230c20788ae8d2b 0x14ac29489fb09ea)))) (q (q (q (w 0x13d60ef83750a32 0x11c0a8815508c9 0x18042ff83b9085a 0x27ec1eb83930bf2) (w 0x1a40ef837507ee 0x24f4283878882a3 0xc24152827d0526 0x54429d8759065e)) (q (w 0x189c3b086e70d2e 0x1884297802509ea 0x36406182ed03be 0x55603481610236) (w 0xa0c4fd85370fad 0x1f543c086970822 0x189c0b9816f0ec2 0x5543e4868d0f42))) (q (q (w 0x58408d80c301b2 0x77c1ba81e70d2a 0x178c3e4415580d2 0x237a1dcc2e105b6) (w 0x14dc29d88c51632 0x2134334811b02a2 0xbb41dc81550fbe 0x22620aac2b100d2)) (q (w 0x621ebc0cf01b6 0x119c2188a1906a6 0x33c382882f1326 0x264c23381b90e0a) (w 0x245416d882f0302 0x13d60c0819e87ef 0x113c294882f07ee 0x1b84384897b0c4e))))) (q (q (q (q (w 0x24fa1fbc1e70dbe 0x28643828511019e 0x2a3c3cb45e38372 0x12043db85110466) (w 0x14460cf85e3090a 0x46c5a180730ea1 0x1d022f1c0d90ed2 0x29141dc876900e6)) (q (w 0xc8c31543b985b6 0x1cc1a4873b068e 0x1da42f1811b02ea 0x1d422fcc16101b2) (w 0xf62346c01b02de 0x1edc3d485290362 0xa0a34ac26302de 0xfdc34b81fb0272))) (q (q (w 0x103c3b087570656 0x6c43cd862707b2 0x9fc3bf8b190a52 0xd5c34a87950f2e) (w 0x1cc03c80250d1a 0x2c2012c2a900be 0xea43158173145a 0xf2c00d8349073a)) (q (w 0x9408d80cf01b6 0xe4a012c1610bf2 0xd241a3862b0a76 0x57c18489988163) (w 0x10d42f689c10132 0x29c210845908ba 0x2d0c1ad853b072e 0x6e423380f301b6)))) (q (q (q (w 0x1d942278a168133 0x2d0c0f380990eb2 0x3cc06d811b0302 0x4e6334884c8133) (w 0x46c0c0858d0132 0xee431f80db0372 0xcae07982b10292 0x17e63ac8a250ec9)) (q (w 0xd4c334c407072d 0x14ec4ab80190d1b 0x2aac2f681390bf2 0x46c5a1812b0302) (w 0xd5c067828b0182 0x18fc19580b10846 0x3cc15881490772 0xcae19380030c42))) (q (q (w 0x20fc01e826107b1 0xfdc19a403d83ce 0xc15483b9004a 0xf40a480f3064e) (w 0xeec1e3823704a2 0x2a841a984310792 0x71c034805f0562 0x46c03981e706ae)) (q (w 0x18fc1548769060a 0x108c0608129042e 0xc079828b0af2 0x47c3c9403d864e) (w 0x47e0f387b304c2 0x119c28885291389 0xa841fb80eb1556 0x255c46d83fb0bda))))))) (q (q (q (q (q (q (w 0x17e408c803d0032 0x4ac08f80250656 0x3043b483b91686 0x108c1ab80cf0516) (w 0x2a840a4863f0022 0x188407982b10552 0xe4a008c3270006 0xd6c039809906da)) (q (w 0x442fc853b0ac2 0xaa40aa83b9004a 0xc9c00180f30292 0x5f42f1832a807b) (w 0x9401e809d00f2 0xaa40a481550772 0x96193800301e6 0x2d0c08d8177023d))) (q (q (w 0x20fc16d80db00e6 0x5445c5811e807b 0x1c6403482ed0a5e 0x2c64454853b007a) (w 0x9441f88a105b6 0x3cc15882a91542 0x5dc0cb40118022 0x36c039885506ba)) (q (w 0xf1c11786350386 0x2a4c1ac81d109e2 0x9630984df0a6e 0x7242f683851111) (w 0x119c0f680eb0862 0x1b7c37081fb0d72 0x1da43df816f066a 0x17c03982631132)))) (q (q (q (w 0x2d0c08d853b0f3a 0x2c640d883d711be 0x231409c815505b6 0x9400888ab109a) (w 0x2a840a4863f03ce 0xc15482b101e6 0x1f43624011864e 0x86435481d50276)) (q (w 0x85c3b9830d0616 0x47409489931332 0x2aac0b780c108ce 0x17fc3c387030866) (w 0x4cc1ad85ed0c02 0xf1407389571686 0x9d44bf868b074a 0x20cc0ed81df05b6))) (q (q (w 0x20b4009881b104a 0xac41548011055a 0x52431f86211542 0xc9c001833d01e6) (w 0xe6c1cf84bc8023 0xcbc10f86468027 0x120441e402585be 0x59434c403d88ee)) (q (w 0x26612581e080fb 0x1a1a04eca151269 0x3ec1f240e78906 0x47e25a81788233) (w 0x254a094c4b90b35 0x15340de41398c1a 0x17630a805c82a3 0xba2074c53301d1))))) (q (q (q (q (w 0x19b421e4155884a 0x65e213858082f3 0x19520dec6070b9d 0x156414741c78c1e) (w 0x76e1bb83e883ab 0x1d0a0efc0f907a1 0x544180421f8ab6 0x8de1d5825a82a3)) (q (w 0x742125c1031209 0x12dc04741d18c26 0xd601a80a4811f 0xb2052c5250445) (w 0x2a24030402d92ca 0x13dc115814680c3 0x4d427b41478916 0x23c427b4005800a))) (q (q (w 0x19e40c98b12826b 0x130c12a84d28447 0x9564c486708457 0x18aa12dc3ff07dd) (w 0x9bc3904275801e 0xfca137c3490696 0x12a42528995150e 0x23e43ab87090c62)) (q (w 0x2b841c6428b8eaa 0x14fc0cc836d0b5e 0x20c2c483cc851f 0x18d41bd80e88107) (w 0xf1c210834b002a 0x137c218843509ca 0x196040806481d3 0x161426983ff0cf5)))) (q (q (q (w 0x23e444285d48103 0x243c36e85190ad2 0xa863188331113a 0x2daa174c0d316ed) (w 0x1ab2176c30f1232 0xc2c3aa828b11f2 0x20d2145c1ff0c4e 0x12c419d43018046)) (q (w 0xcee2a78b568657 0xdee26a83bb09ad 0x219a1d5c4851641 0x121406f43b98562) (w 0x49c23d8464878b 0xe2e210838a8793 0xe421e6c44f1175 0x184c26f8a9306b2))) (q (q (w 0xf461e688e28723 0xf5e21084771219 0xf9624080dd127d 0xfa628e84dd163d) (w 0xfde227804f107d 0x10443c4826904f1 0x9e631c84d102c2 0x10fa134c2690a0d)) (q (w 0x84a212c48501be 0x84e167830b0d9e 0x186429f8a4f0a1d 0x136c2cb8627109a) (w 0x1d2c42284e70122 0x93c35e897b0e4e 0xb7c3b9876d0ede 0x15ac29389bb035a)))))) (q (q (q (q (q (w 0xfdc420424f8c62 0x10f61fb884c884f 0x6cc31983510add 0x149c4fc89d30c96) (w 0x6ce38487250ad6 0xc3c3e4817b09b1 0x11a422988410d06 0x119c1f8840d0e6e)) (q (w 0x1ea453f86b30fb6 0x52c39287090e96 0x2e4c3ab875d014a 0x19ec318824f0426) (w 0x16dc41d88470c4a 0xc9c2b5863f0a4e 0x52e2fe82650896 0x29dc052855705d5))) (q (q (w 0x2941d587a88427 0x125c420883b108e 0x99c3c4844b1726 0x134c23389aa849f) (w 0x6ca1a8c84112e6 0x211c24b8351098e 0x10341f8856b1076 0x1c9422587090296)) (q (w 0xd3c27541b38a4e 0x1ea4175821b035a 0x29dc05287db0aae 0xf540d983f71082) (w 0x23e43a580910b86 0x1d543ae87250e12 0x20ec4238b930eae 0x20e42ed856b0a4e)))) (q (q (q (w 0x176a048c44b0296 0x2960a5883907ee 0x23e4052824f0425 0x2e4c3ab87550e12) (w 0x95c12e8789031e 0x20e42ed809104ce 0x112c41d88470296 0x16740e585028123)) (q (w 0x14c0ec8216814b 0x1304081831b054a 0xdcc03c82a280a7 0x19fc4df4103888e) (w 0x6b617f881a8297 0x1e2428c827f1561 0x12ac18783c30d06 0x1f220d9c997109a))) (q (q (w 0x18a442781b30022 0x2104027883f0b7a 0x20fc51d85bc8367 0x119c4e241d9809e) (w 0xaac00888388427 0x1d5447c81d90f92 0x79c0d989150c4e 0x265c4268629109e)) (q (w 0x6ce4cb884d07ee 0x25820ecc9970879 0x1b540e141b38366 0x21241aa8b7b008a) (w 0x35c03642178a8e 0x93e0bd863880db 0x93c522821304f1 0x213402782f7109e))))) (q (q (q (q (w 0x17644f5424f932e 0x18c4422824f092e 0x19ec521884b109e 0x265c426804f05ee) (w 0xc3c0d1424f864e 0x764420824f0f92 0xbdc427883f1486 0x68e4cb884d009e)) (q (w 0x189c29181ad1461 0x21340d98845081e 0x119c1a041ad932e 0x28c440d819b03ee) (w 0x213c0d988450a46 0x265c426804f05ee 0x289c10a85e683ef 0x1d54396875709ba))) (q (q (w 0x93e2338382842b 0x210c2a3819b084a 0x7dc19482ad042a 0x20fc39687570e12) (w 0x23e43328309125e 0x21140d181ad0eaa 0xbdc42786310366 0x7de4cb884d009e)) (q (w 0x6042bd824f09a5 0x28ec3e488ed092e 0x265c42682f7109e 0x210a10ac04f107e) (w 0x11cc0cd872b010a 0x29144c9846708d6 0x18c441d88470f52 0x213402782f7109e)))) (q (q (q (w 0x20c0294085932e 0x24cc1a980650be2 0x67c0ee874111ea 0x15040bd80df0af6) (w 0xc243308085090a 0x16942d1840f042a 0x23e451d87c903ee 0x6b43ab87550e12)) (q (w 0x213c41f88450fd2 0x265c426804f05ee 0x167a029c1b30346 0x14c2f487a9090a) (w 0x24ca032c1d91082 0x76442080530bd2 0x20e20784d280a7 0x119c0c0805311ea))) (q (q (w 0x1f2403282e11326 0x1d5438488f91476 0x76442081ad0eae 0x213c41f81b30346) (w 0x265c426804f05ee 0x2cbc518862680a7 0x36c51d877b12f6 0x6cc0798a4b0f92)) (q (w 0x13c17b884f107e 0x13e0298997109a 0x146451880751731 0xa2a029c997109a) (w 0x99442185dd148a 0x20fc422883b0122 0x13c20f82f7109e 0x21340d98a431096))))))))) (q (q (q (q (q (q (q (q (w 0x291447e4065932e 0x1f240dc83c508ce 0x1944b040759496 0xd6c262838e80cb) (w 0x8cc3c440858372 0x2d9c37387a90322 0x1d0421587610992 0x2141c786271496)) (q (w 0x14c4f385b31036 0x108c0d987e906c6 0x213420f82f7109e 0x108403285d7132e) (w 0xc2410a4053809e 0x210c0a981c9054a 0x17dc3f485b31046 0x1942eb84230c06))) (q (q (w 0x1d5c38480530842 0x189c3aa88f90e5a 0x6cc42289610a46 0x14e4cb884d009e) (w 0x20fc02980f300e9 0x13c20f82f7109e 0x21342138997109a 0xe42027c5bd132e)) (q (w 0x13c41b40538a6e 0x11e42438ab2809f 0x55416a801480cb 0x46c03b82be80eb) (w 0x524078880c80ef 0x1fe06c807f1686 0x193a042c80513d5 0xd3c23a409181f2)))) (q (q (q (w 0xc642c18b8681e3 0xf220aac337062e 0x2e0c218419f8962 0x22a20d1c4670c86) (w 0x144c31541ad889e 0x18aa0d9cb9506e2 0x7662d0811b00d2 0x22da0eec2b3009d)) (q (w 0xaac43141ad835a 0x16c026838e83ef 0x2ce0598994842b 0x93e29d837115a9) (w 0x87212bc2e70165 0xdb4191421d86d6 0x135c22c84d884bb 0x9fe103859484f3))) (q (q (w 0x4044fa85090b21 0x14ec17841018c46 0x88611082988517 0xa8e18883130e6d) (w 0x228a159c0270745 0x8c44f42d58046 0xbae31185c885c3 0x322178c0231141)) (q (w 0x1b6418a40c988da 0xaec0a542f78d22 0x1c042d3865a8297 0x30c238832d0f56) (w 0x181414c83ed0dce 0x6a43e5877d0ef2 0x13cc1668bcd0432 0x17142d4822d0a5a))))) (q (q (q (q (w 0xaec42882db0296 0x182442c81990b2e 0x217c429853509be 0x215c15e881d137e) (w 0x13ca0a5c867009e 0x121406c8005028e 0x19dc428802f0312 0x18240a584c30cea)) (q (w 0xaf44df853509be 0xbe50c86b4800b 0x2d3414d80e91611 0x182430c8a9306b2) (w 0x143f6853509be 0xdf402b864e800b 0xd7c27282c680af 0x1fb439080b90d6a))) (q (q (w 0xaf420f805703b6 0x15e30c84df0a6a 0x137c02b8037138d 0x1ad2002c0050a6a) (w 0xd6409c828f0f9e 0x216429a866b09be 0xac44df80050cda 0xde2f08ae6800b)) (q (w 0x68a02bc17b09ed 0x1c944fc82fd0186 0xbd43e540b98362 0x214419a891316fa) (w 0x214c187806081d3 0x1b7c39286dd11f2 0x17942b684e680c3 0x1eac5be8043005a)))) (q (q (q (w 0xfc03087cb05ea 0x1c9435c868f03ea 0x6c429386df0dc2 0x214458c886704ca) (w 0x5cc17a87aa80c3 0x18448980e90f96 0x341d38859093a 0x214458c886704ca)) (q (w 0x216c15e881d10c6 0xd6c0854061800a 0x2e5407c81110726 0x215c29f8aa106e2) (w 0x218c4cb82bb00c2 0x3a60b4878a80c3 0x182085c03b036d 0xdc14940618562))) (q (q (w 0x1edc58c87ac806f 0x6c44b28306828f 0x52c23381fa8297 0x1c9438482fa8333) (w 0xac442c41a38ad6 0x6dc33a8916836f 0x76e03085390c32 0x8b61fd84070d69)) (q (w 0x18411681111581 0x13a088c8571542 0xc3c16683811546 0x44422c84b90f96) (w 0xaec42881db150a 0x1ad2088c8570c62 0xe5c1ca836d06a6 0x7f40268098851f)))))) (q (q (q (q (q (w 0x1ad42d488db07de 0x8b4147838d06a6 0x16ca04cc0610a72 0x45c3f684350846) (w 0xa3c04c83850c16 0x266030822d0a72 0x108423f80d91629 0x1bbc1ea84ca822f)) (q (w 0x1c7c40e827b179a 0x1dc415e86e711f2 0x11c432487730ece 0x45c3d58a3d02e6) (w 0x13f4318849d0132 0x16dc15d88510c7e 0x26608881db00c2 0x265c34b82831039))) (q (q (w 0x11c43248773057a 0x10cc3d58a3d0186 0x18fc22c845f022e 0xaec428800510b6) (w 0x18c4305809903b6 0x78413f85d4822f 0xa3c02681fd1372 0x12f411685a911b6)) (q (w 0x14e40028013022e 0x18431f81db0986 0x1604c81110876 0x1840028a0310cd) (w 0xa1c06a40058562 0x1b4031834a80c3 0x182c58640638236 0x2664f68a7e80db)))) (q (q (q (w 0x29f206ac0d91321 0x10842a2411181ea 0x16b418f81a2822f 0x28a20d1c7090ad6) (w 0x3643d341db9436 0x8b606e804e83fb 0x2b5213fc4910f65 0x1aac1b2428793fe)) (q (w 0x2eca147c40507f2 0x1bfc41a429b801e 0x89c04342c7903e 0x9d2051c0a90146) (w 0xa6a113c019002a 0x12341134275802a 0x1014113429b88fa 0x1dac1d685c285f7))) (q (q (w 0x66c531889085fb 0xba624282e8860f 0x240c3b383f50b8d 0x16642b5851b13a6) (w 0x822188c63109ba 0xc4423684c7017e 0x146c26e86ad0942 0x2fe2cc856b0c62)) (q (w 0xadc43080090881 0x152c00283250b66 0x20c2004c35706b2 0x1044207878704d2) (w 0xc9c31289068413 0x183c05b843284d3 0xdfa05bc63b08fa 0x186c10e41098212))))) (q (q (q (q (w 0xade1cf85ba843b 0x29fa188c51b14e9 0xada05fc0bf11f6 0xe2c37442b788fa) (w 0x20cc47b840507f2 0xc5e155881c862b 0xc66413844f1049 0x1c0a088c36b0221)) (q (w 0xc7e5508b9501f2 0x1a409380c10e05 0x46c37485ef0be2 0x36457983531772) (w 0x49e3f281b90586 0x1204381857d0385 0x13c431a80290b1e 0xd6454984df072e))) (q (q (w 0x23dc04e83150c26 0x111a014c8330a32 0xdac5cf432381fe 0xa1e31e82868653) (w 0xe341cb8a791601 0xd6421784230bfe 0x152404143378c26 0x20a2041c8270302)) (q (w 0x85c061897f0216 0x193400882c7009e 0xc3434b812707ca 0x189c40f8761103a) (w 0x12c437486830342 0x20b44108083092e 0x60459488350a92 0xdd45054083904e)))) (q (q (q (w 0x37403481d112c6 0x14641a9843112fe 0x42e1ac81d081bb 0x68608d8a49057d) (w 0x20a430984df0405 0x13a0e8c5690ad6 0x282c3134203921a 0xd062dc804e842f)) (q (w 0xb6c070c0e1009d 0xd4640f863f058e 0x2a821afc4bb0dd1 0xa7c027436581f2) (w 0xdd6308804e853f 0x13a1bec617009d 0xa1402742a98552 0xbbe177804e850b))) (q (q (w 0xafa0e0c1c1009d 0xa340e142bf851a 0xc1614683048387 0x13a1c0c9cb009d) (w 0x34402743839442 0xe165b8804e81a3 0x13a066c0cd009d 0xa344c04391974a)) (q (w 0x38e071804e873f 0x159a1d3cb75009d 0x17402743ab851a 0xbe614682f880bb) (w 0x23721d6c28d1655 0xa3424543c9851a 0xefe14683be87ab 0xa2209ac28d0269))))))) (q (q (q (q (q (q (w 0xf5c0274289851a 0xfbe20e804e87af 0x1da029c28d00a5 0x1840274077851a) (w 0x15e146805680c3 0x13a1f2c3e5009d 0xa34085404f94c2 0x68614681a08217)) (q (w 0xa8a146c5230d05 0xf4a151c4ad094e 0x1d743a5875511f2 0x295c34986de87a7) (w 0xbee1fc82fa87eb 0xa1614282ef053d 0x2532096c45d0259 0x2e240d942ef893a))) (q (q (w 0xeec41e41b386e2 0x23cc4c743f788b2 0x37c55b43f988e2 0x36c1e484f8880f) (w 0xf2621784310bfe 0xde4b28709006d 0x73e0e789f305f5 0x5c08080cf0c99)) (q (w 0x406305833a802f 0x2ad40dc800304dd 0x5e00b82ab083e 0x8de11b85b7044d) (w 0x9be00b863d10b9 0x5c20f84e310b9 0x5e00b885c8677 0x8de19d826f046d)))) (q (q (q (w 0x2d41c7804b0c55 0x145c5508371039e 0x193449985e9002e 0x107c11b840506a6) (w 0xdcc56e8b0a802f 0x33c00683488097 0x341ce40b58372 0x17a402581b9019e)) (q (w 0x10141a9864d1266 0x288c00a404b883e 0x1dd20e7c373089a 0x2c2c4f38101021a) (w 0x1d405a862b068e 0x12c27e8b73083e 0x5c00680cf0372 0xd1c07c81ce802f))) (q (q (w 0x3400b85e9085e 0x12c20f81b9019e 0x2d60068346802f 0x1d4218810d86b6) (w 0x107c00b84330bd2 0x2f423240758096 0x1d400c84af1756 0x10cc2f485eb044a)) (q (w 0x5e20f804b002e 0xb9c31386930ead 0x15ac4a8820e8097 0x234446788bd119a) (w 0x219c04c831080eb 0x113204cc85b10c6 0x120423b801901de 0x174c15940bd802e))))) (q (q (q (q (w 0xd6459781cf871e 0x10b40e7420f883e 0x8de0fb8878839f 0xd3c006820f0131) (w 0x1d420f8113086a 0x894311820f039e 0x164410e84b309c6 0x107c006822705f6)) (q (w 0x120423b848308ce 0xe8a03ac0bd002e 0x44c20f81cf1202 0x12cc1bc800d06d6) (w 0x1d420780bd002e 0x192417383828133 0x18c431387570e12 0xd241a3838d0a32))) (q (q (w 0xe2400786bb0e2e 0x40404c803d002a 0x121405e8075081e 0x119c24184770902) (w 0xfb43ab4017802e 0x219a03ac2e70c4e 0x266011887d0556 0x1f84456811f10cd)) (q (w 0x47c10640bd9176 0x215a080c2ab0f9a 0x4060808113802e 0x1f5442c87ff05d5) (w 0x26405e8101113e 0x70a04cc30d0626 0x1a241928033045e 0xce2fa85f710ee)))) (q (q (q (w 0xb6c16c827f1159 0x22ac1588856817b 0x47e0b383f88203 0x28a0e7c6530b25) (w 0x2cba106c39b0802 0x8d401c420f81b2 0x19ea01cc1bf09f2 0x215a0dfc68115ee)) (q (w 0x896432821d8046 0x18c40f88ba10421 0x217443384430b32 0x1c243b0869710ae) (w 0x23e4396865f0eae 0x1d5c384846f0eaa 0x107c20c833d0c4e 0x46c0c986508423))) (q (q (w 0x6a4432821101ca 0x119c210859309f2 0x89430985ff0072 0x107c1b1851903ee) (w 0xdbc1e5834916de 0x151c29b839b071e 0xd5c2d983970a96 0x152c15f800d06b2)) (q (w 0x16cc17f8359072e 0x2712072c00d06ae 0x209440f830105b6 0x23442f28a008423) (w 0x6a41f682910812 0x8c227859309f2 0x1a5c3ab861309c2 0x189c3aa872d0ec2)))))) (q (q (q (q (q (w 0xec409f81d4844b 0x177c2f289db061a 0x99434f89c51722 0x22a443685990a02) (w 0x1b9c27082251146 0x23e439687610d2e 0x189c3ae874b0eaa 0x2f605e886c827f)) (q (w 0xb6c3d884851175 0x89603a87ac83ab 0x754437887d0436 0x113c2c984f90352) (w 0x184c09f80bd0046 0x2f6233821108ce 0x4bc0af81250929 0x1f7c18480f30e46))) (q (q (w 0x238c16d88fd03fe 0xbba092c4670736 0x3cc36e82a50392 0x25bc3ef8a570612) (w 0x1274153817305b2 0x1e9424888b90f7e 0x21ec2cc8265024a 0x22ac467883311be)) (q (w 0x108430181bf017a 0xe6c1b185470a32 0x17fc01c8b6f07ce 0xf8c1e583490c26) (w 0xe5c2a5853706de 0x16cc17f8359071e 0x342fb841f06ae 0x2f607282ab01ca)))) (q (q (q (w 0x70402e81cf053d 0xd245b78039017a 0x184c1cd836f0796 0x151c1c785ff0c06) (w 0xd5c00685b3072e 0x28f452b405d86b2 0x1b9c4728319035a 0x77443286270ec2)) (q (w 0x123c246811b02c2 0xaa41c2822d07ca 0x151c2a5851905fe 0xdfc02c842104ea) (w 0xe5c29b841f00ba 0x342d98359071e 0x26f442c40bd86ae 0x1d5439688f9010a))) (q (q (w 0xafc0bf88650c4e 0x216214811b083e 0xaac43d822510f9 0x234403a88ce81cb) (w 0x8dc07280850f72 0x22b203ac1a908ce 0xcc436f83ed07a2 0x1ec415f82a50612)) (q (w 0x5840d48075064e 0x12041e3811b09f2 0x119c214848f091a 0x152c28c86030bee) (w 0x16410a83630a8e 0xe5c29b841f06fe 0x342d98359071e 0x17413a8613017a))))) (q (q (q (q (w 0xbfc2ff83570842 0x1d5c01b88ba80eb 0x1ec444e86270a2a 0x238c3ac81fe810b) (w 0x214467883311be 0x2ac260867b06f6 0xa9408a83090636 0x1ec4061837f00b2)) (q (w 0x21619382bf064e 0x219c055c5e10c8d 0xb9c43340e58526 0x29043e641258f56) (w 0xc2418d886d10fa 0x392097c2a50556 0x1c2447c812f024a 0x1d843ab87550d2e))) (q (q (w 0x30c30185f70c4e 0xaac43240e5883e 0x214072812f90f6 0xb0c2b4858f0b16) (w 0xefc03a8b6f0512 0xdfc10a8059017a 0x151c29b805d04ea 0xe5c1c785190a96)) (q (w 0x17dc1ac861305fe 0x107c21085ff0c06 0x1761ab800d0b66 0x21ec03ac17307e9) (w 0xb9c23888650556 0x22e43df88df010b 0x152c2a3883311c6 0xd6406180db073e)))) (q (q (q (w 0x1084006805d051e 0xeec24a40bd86ae 0x127c49586d281cb 0xb9c3f587df02ce) (w 0xb9c03a413f88e2 0x2f45b7407588e2 0x108402e828f01ca 0x164a05ec00d06ae)) (q (w 0x24840dd8ac3077a 0xd643098343057a 0x57e02e84210bfe 0x4bc19683ed0dbd) (w 0xb6c09741ad9066 0x69c27c41ad835a 0x14c46781ad0352 0xff41ed88df0f3a))) (q (q (w 0x9d456188e31172 0xb0c4c8800908ce 0xd6430980bd01b2 0x17414783f10bfe) (w 0x107c1ab8421001a 0xf6c00740bd82be 0xe4c1cf83bb034f 0x57c05e85190216)) (q (w 0x342d9842106b2 0x115a05ec05d06ae 0x161c32083f30932 0x5040f785c3023a) (w 0xcf4493818704ce 0xfb416d82370596 0x21cc32b894a82bf 0x1e2a0d6c237123e)))))))) (q (q (q (q (q (q (w 0xb6c0d6815f0556 0x1a5c1f6874b03e2 0x1d843ab875d0d7a 0xf540d485190c4e) (w 0x13fc32085e682bf 0xb942e185c10d42 0x1af41f6874b03de 0x2e4c3b087570eba)) (q (w 0x22dc459879504ce 0xcf40af88271162 0x760d4801d0a32 0x740afc3cd1159) (w 0x138401c859309f2 0x119c1f885b30832 0x3414780e50852 0x17fc31a83fd079e))) (q (q (w 0xf6c029861306b2 0x10841dd827507f6 0x2f420f805d06ae 0x1cdc0d481f0803b) (w 0x15c42ce849b09f2 0x170426585690ae6 0x1f4c133816b0b86 0xcf422788251146)) (q (w 0x1d7c38f87610d2e 0x1c2436b875d0e96 0xcb201cc6270eae 0xe411b883105b6) (w 0xe631387610dce 0xe601c844f0f25 0x2e4c3ae874b13d1 0x22dc3ca816b84ce)))) (q (q (q (w 0x57c01c88271162 0x146400e834b1716 0xff41ed863500a6 0x39413a83cf07f6) (w 0x184c23384290776 0x16cc20f85ff06b2 0x3402e828f07e2 0x7605e83570842)) (q (w 0xa4c39485e50149 0x1d5434b872d0ac6 0x22cc5c982e70ec2 0x209c45888b70f6a) (w 0x179405280008073 0xa6414981ab035e 0xb9c22787b28003 0x1cb43b086970002))) (q (q (w 0x1a4a000c6270eaa 0x1ef2029c2e708e2 0x14c3dc87a70002 0x1d5c3ae874b0486) (w 0x57c1f880390c4e 0x14642a385370076 0x42c161834b0186 0xd6400e81b916de)) (q (w 0x174147841f067a 0x2f41ab8421001a 0xef41ed82748003 0x184c2a689210726) (w 0x16cc21085ff06b2 0x7602e8357001a 0xe4c1cf8139034d 0xf240e340a58bfe))))) (q (q (q (q (w 0x184c13a829b077a 0x197205ec4210bf6 0x1e4a085c6130792 0x170209cc8a902d6) (w 0x57e2cc849d0e3a 0x1e743df817104ce 0x20cc45c88df119e 0x4e4412416b8202)) (q (w 0x12440b5802305aa 0x107c2fd810b08ce 0x189c13387488217 0x8c41288a90f26) (w 0x21ec58287de8273 0x219415282ab01e6 0xbbc05781c90612 0x23e430185f70b32))) (q (q (w 0x1e7413385c30e8a 0x20cc45c88df119e 0x42c2b481390202 0x151c29b80bd07fa) (w 0x405285190a96 0xfc42d9841f06b2 0x1084006805d051e 0x57a000c01d06ae)) (q (w 0xfc40ee887b02ea 0x233c45c810108ce 0x20cc46f879d04ce 0x22dc32b891a814b) (w 0x77422788271162 0xaa442b40af87e2 0x146429b80a5015e 0xfec1fe83db0726)))) (q (q (q (w 0x8b41dd800904ea 0xa3c00e8001070a 0x108420f85b300ba 0x61ab8359001a) (w 0x22a43c9826713d1 0x163401182d5104a 0x1d2c1f883bb082e 0x22b2004c6270eba)) (q (w 0x7644f87b300a6 0x7422780391175 0xe3c1b780398536 0x189c3ab803b0012) (w 0x1aac52f82268013 0x66c1ac838b0902 0xf841ab862b00d2 0x297a02ec6130002))) (q (q (w 0x189c3ab803907fa 0xec061833d0012 0x14dc5b2400980d2 0xa6c22c80e48073) (w 0xdcc1948447071e 0x22052c06901f2 0x21a004c0a5013a 0x9ac10080a10376)) (q (w 0x4540ac83210592 0x116c30082b9060a 0x105c31a845908ba 0x39402c805b00aa) (w 0xbfc1c9858d0776 0x242a682ad02a2 0xe45978381001a 0x18ac02e80a500d2)))))) (q (q (q (w 0x66c30983e106ae 0x261ac8001041e 0x26f408f405b92d2 0x22e43df88e30fbe) (w 0x127c38d408791b2 0x238c3ef805302ce 0x2142029c8b90f7e 0xaec158809d83ca)) (q (w 0x4540ac808700a6 0x116422e81010186 0x15414d822703f2 0xe041c383db00b2) (w 0x1740528467165e 0x184c1f083570c56 0xfc40048359041e 0x156000819b0776))) (q (q (w 0x21ec0c784cf00a5 0x238c22e8075027e 0xa6c20b822707ee 0x22e41dd83f108ce) (w 0x16641987bf11be 0x152c02c83fd02d5 0xfc402a83930a32 0x119c59780c30702)) (w 0x2408080690072 0xd5c315805d014a 0x83c0cd861307c2 0x15602d83590002))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1876179),(1,1573027),(2,2040039),(3,262463237855265752723526688774),(4,16108003449),(6,163),(7,119860593524869),(8,1040432129907859521),(9,123160269340877),(10,119860593524871),(11,1843415),(12,119860593524883),(13,702641815212294172),(14,1032518163355748072013691265044),(15,436884902009806879),(17,16979533911),(18,114859759342613973703311405),(20,623996742056098323222703710248),(22,1032473428561901739074327486470),(23,68010194902612204447858847),(25,75264746007544099430006837),(26,544759511011577729990475792517),(27,126035128867268016761905172),(28,1040457421158416519),(30,1117016417478754424),(32,1724914395572043808),(33,250093206785087918140614320157),(34,8892375605099149762725),(35,8523251546600273862791),(37,37783396443447941759475732),(39,1098999269451604020),(40,136903963369620),(41,343045836467826290986064575368371408117780),(42,16108003537),(43,41875245954137323693620253704804466741),(45,16108003497),(46,16108003553),(48,1098981674178469940),(49,522459663977790119690865098897),(50,9335065932723589333078),(53,1121518367771648162),(54,136903963369668),(55,114362498031749),(59,614076294640225619794312962101),(62,4612077867332318519325),(63,8412431456273702166628),(64,623996741502682518804737032352),(65,596749364814085593538470084648),(66,5030347102987379599685480364613652),(68,32038674249289998237229062),(70,4422080338314117699579800034803847),(71,596755108650588332469085413512),(72,127008023134343),(73,881482220727887451853708238889),(76,558512880690389039),(78,77682782190754946635514012),(81,515044717463179285298995593348),(83,132505782591621),(85,1711436585125773363),(86,36573843258872979710517265),(88,8523125425466923597956),(89,563016481123401788),(90,108311694327940),(91,76472749431397802812129414),(92,1032479775680835256239520129065),(93,13208422760010325221414),(95,2535581006945672002919285763260482),(98,135254830145734),(99,876630),(100,309518561313305554164122075180),(101,74355948493304302285168775),(102,118207835955252),(104,968361341596360756),(106,1679517),(110,8117490722722911428648),(111,14765236357),(112,10537312308),(113,14429495348),(115,139103053660256),(116,819734301380976671),(117,9003001988959463268500),(120,13134969046239419998249),(126,1387190602873348132),(128,14362280022),(129,8191322731717904744593),(130,999917328669073543),(132,569519521350397852855865434266),(134,13221642374),(136,14430101663),(137,15100985430),(139,134155116716180),(140,100615448461398),(144,1153045214430625985),(146,1135007172124975157),(147,66498520894055681944166440),(148,136903896260767),(150,995397782834741403),(151,16643981376),(154,41875144485144063628145144922815725621),(163,564558692109422070631152033820),(165,126038633730647414276530217),(166,15033172032),(167,549710363109187388973622886534),(169,13208413748962578186278),(170,5192893615759947253175826592841887),(188,1139547611030364308),(198,132506252222621),(203,135254360244371),(204,126035128849273409461723177),(205,15369732306),(206,127557309071505),(207,9224385467181551575197),(208,5030513001461487899690012477136936),(209,126035977494082992298827836),(210,106112671072388),(217,1080990918592037060),(219,16711942240),(220,1802373),(222,139104933036273),(225,774711505958502453),(226,1026915284316102788),(232,8523152435518272020520),(235,8302025738897511932049),(236,8855157817642694377618),(237,9076843046387410665607),(238,1581108),(239,118207634620548),(240,819750800968704134),(241,1035927981531660455),(244,4169428084750654242847),(245,9298244455434923311200),(248,1387177408666705956),(249,933438225492970886117168898080),(251,16107708528),(253,126035128835757662777286697),(254,92368976281628),(257,14765670452),(258,139103322169537),(260,792349634931492395098346684445),(262,557135585493246925617446846596),(263,15369650333),(264,529896371452135261359311331368),(265,995364245246640188),(267,1693479919030698105),(269,15101100189),(270,139102583701625),(271,33854018585804027250196524),(272,11363685274753373151252),(273,132506252460225),(275,131956026753228),(276,37480722203630075017445425),(277,8302034753246812422172),(278,1220660),(281,11806479192864413949969),(283,16107044928),(284,139104395993245),(285,210014908588079),(290,1153045214095073440),(292,481942341512052772),(293,4564012633351515192303627992703111),(294,1080995317578129614),(295,1085494518219407493),(298,633901471333153050184327495877),(299,4612231013362907389981),(301,72846562295392469364818062),(302,1085494518890488004),(304,9150611998933997396054),(308,16711688232),(310,633898146602654646518383493313),(312,138003139313814),(313,74357203016031898994720918),(314,981900731069595794),(316,1153045214363517088),(317,11806208965891655467037),(320,968374535534575763),(321,93091014645392451370721300),(322,9002853371271070253108),(323,8560329705424642687109),(325,132506654629974),(326,4612231010613457305641),(331,9335169512214403211384),(333,139104328851662),(334,9003002006002027700374),(336,4888575750733743584399049871556640),(337,32040039443471537736613919),(339,436884901539864605),(340,1499188),(346,4612194980714175078429),(347,9445872510601541746907),(351,1116998272919339061),(352,127557309071495),(353,14765555869),(355,9298023796647515365416),(358,563003284097769503),(360,250083535267882063511752671273),(362,1139537163924217958),(366,96718677764131257546350633),(368,1139533865389334624),(369,1387141674538803220),(372,134155519369363),(373,1139528915506970783),(374,4501428928088258117663),(376,1139536064412590180),(377,5132068668962635871980456785469597),(378,139099093852317),(379,32038895686787773401235486),(380,616566985794377865345715175477),(381,131956496613585),(382,61151708623732123861249260337978802217),(384,756672915240050728),(385,1139543211977179296),(387,77380587633871627583455442),(394,74962256266687215815172136),(395,12953387048),(399,1040449722697941032),(401,999917328065093779),(405,1153045214363123871),(406,11806353092076122742801),(409,136898996650116),(411,8560320695476138868776),(414,67),(415,123160269267102),(416,123709487816756),(418,1612420614974136387),(420,896305396087570564),(422,124804368744580),(424,7084306410963871440936),(427,1876115),(430,73753035317191151109456005),(431,67405658192317795200655400),(434,15503908999),(435,563016481257619518),(436,1468220762757849094),(442,16980549684),(444,122060220784775),(446,2007092),(448,14094467124),(449,14430011444),(456,139103322169396),(460,80273342496808),(462,923326993851793540),(464,118207298977924),(465,932334193106534532),(467,14765711412),(468,986377388634980484),(469,626467786025566774629265080373),(470,74960485185574416478797877),(471,113945870734198511432958029),(473,563016481458937918),(476,16913473660),(480,134154513129620),(481,4612077867331848757265),(482,15100780677),(489,13909408043659810168880),(491,15101288500),(492,4464580466589988847624),(496,16376283269),(500,544994935452770372),(503,16912449588),(505,309519165997544756919495245870),(515,9150575938799622209656),(525,68010157747890537482051728),(536,14765555860),(539,11806208974137992667153),(540,138005085651092),(546,121509860581509),(547,122060220711062),(550,123709488226454),(554,1035953266741813289),(560,122060220809399),(570,13134545706772720951337),(585,1108005919286091926),(612,123705595445384),(630,1153054010859167904),(631,178128199131140),(634,123709756670111),(637,210013029621791),(642,77380587593332631719485585),(643,11806479192864883712017),(644,1108009218089869462),(645,139104932995287),(646,8449613206687204286623),(664,277331515939669825596911108140),(672,100615985537171),(676,1013431426019033128),(681,1008898683628609576),(687,25636462686),(690,1134990129024237692),(701,1013431975908999325),(703,93092785694959711948185629),(712,981902929958592674),(720,87971467542661),(725,74357830281905344559308966),(728,127008022913183),(729,116009349562505),(730,118208238616711),(735,932352885542494341),(744,140754200477937),(782,16712130662),(789,131951194325124),(791,1720435537305149471),(795,118208171507857),(798,127008694296791),(802,1819512527936544812),(806,15101173908),(819,136349240860792),(820,1085495067304034440),(834,67102393472023290916814995),(838,132506722082952),(839,89464680070542517336350758),(840,1769972931565568044),(843,3547445),(845,15089914069593136472110),(851,3416349),(854,1720443784716410974),(860,3449129),(862,3547433),(864,14942340130748496445506),(865,1783483730447679532),(867,1819512527466643500),(868,1842030525603495980),(872,4612194980714644938793),(883,3547457),(884,981897982156013608),(885,13134568225872583925796),(888,3318085),(892,3252569),(893,3318087),(898,1026900988382969956),(899,864771401797632064),(900,3416445),(901,756693250768879644),(903,1134987379439861884),(904,123705863176220),(908,963850593599782998),(911,3514721),(913,140752589545631),(914,3416421),(915,3449189),(918,3383655),(921,68008276134952968137179152),(927,8264843959344669630517),(933,3481969),(935,9445872513900345131069),(955,126034354072493372836585513),(961,1116979029250982008),(962,4464580475936307413023),(967,14899929271),(968,132506655137927),(983,1720442135448633391),(984,1134992872366907445),(993,14094753691269427855407),(999,16980336836),(1000,118207634505758),(1009,1035953270835585129),(1011,609134207402548785087855706262),(1013,1116980128896811128),(1015,130857387729111),(1017,16711483432),(1019,2039848),(1020,9150598491985956544632),(1022,9150598493085333971064),(1024,3969881134529877421745685483828732001161388068),(1028,10671546500),(1054,1117012568181407864),(1060,132506520756388),(1076,1008928926910234782),(1077,887309742778802308),(1087,36573843258872979106553885),(1088,1116993323036344440),(1096,633901773896676373164203933900),(1100,1116972980930379896),(1120,16711991398),(1130,51177427936563469212387985891740778502),(1133,132506654990502),(1140,123159665098873),(1141,626473226892776309469433274421),(1142,210015110283326),(1147,1080989266169765993),(1148,3383679),(1150,4612100397426224365599),(1160,1153054010859307228),(1161,1441205211434975263),(1163,140754200477928),(1164,176479804309566),(1166,7932847631706153353351),(1170,524328),(1171,1581096),(1174,127008023134358),(1179,122060220391559),(1180,28412155116929533650141204),(1184,1153054010859290784),(1191,968383332164452484),(1195,1108018014988288207),(1198,16979828883),(1199,262470492037476332793661743148),(1200,426024),(1201,127557107761288),(1202,3416373),(1205,1153060607593439420),(1206,16711868551),(1208,279804976653788186213557207060),(1210,88521222914112),(1211,3468280653922062196768),(1213,3449209),(1214,4464580475937112719391),(1215,92368977051688),(1219,210013029646387),(1222,37783433282875301464145940),(1223,1711436584387518493),(1225,208915598639164),(1226,208915598770236),(1227,2039860),(1229,1445724208050700348),(1233,100615985463441),(1234,16712073328),(1235,89464348029142593159110694),(1236,89464680070535919931039782),(1239,1080989267109322861),(1240,1153045214430617793),(1249,936835043887792261),(1250,563016480854868028),(1254,1387176309222187028),(1255,16980263069),(1256,138555176222760),(1258,135254830145686),(1259,14020088513050473570349),(1263,134154848600212),(1265,1720442133703827487),(1269,1720442135448969310),(1271,1607853794636169276),(1275,74961592138865116760277112),(1277,127557309087879),(1283,1153060607928934560),(1284,9445818456959444705440),(1285,1035953269896061033),(1286,9445818456958974943392),(1287,9445746396066401747101),(1288,14020088513050473963580),(1289,8486511172590022500448),(1292,1013430876330262687),(1302,1085494518890414216),(1308,1085494518889906311),(1309,1720443782971269151),(1310,1135007172125007933),(1311,1080989267109290089),(1316,824251100920053800),(1321,210013231210558),(1323,11806425149670160670752),(1326,1117018059497611305),(1329,16980263117),(1330,9150589481488032718968),(1334,7674638256169058181253),(1336,1139532215585407016),(1341,1108003719927292039),(1344,9150553421901131186296),(1346,15503966423),(1352,1157525168114761792),(1354,210013029670971),(1357,1441220604597854240),(1358,108312969494662),(1359,1139547059999326328),(1360,15503909014),(1363,1720442134375030846),(1365,76171329655755785660235924),(1367,51178016225478991900676069276831260692),(1370,118211594346631),(1372,4501428928088392564768),(1373,96725429056282854917668884),(1374,74961333834901890245099640),(1375,1044962121573073032),(1377,1117025213370474616),(1381,127008492937366),(1382,1108003719927685279),(1383,125908243038405),(1386,127557309087877),(1389,1085495068646211720),(1391,7674732831760427630725),(1396,4219246330294658346999938901147780),(1398,299615645498825792032900194333),(1403,139103322013844),(1405,7708197100478707247403394881036341),(1413,135254360244374),(1419,134155184259205),(1420,4612194980714980483113),(1421,136903963328645),(1422,16979828869),(1426,27918278760),(1428,139104395993248),(1430,886453928013460644046087454726),(1431,15369650324),(1438,139103322128532),(1439,1607818055877165076),(1440,1108003719927685270),(1441,87421241950353),(1442,1139547610023608468),(1455,16980304077),(1456,16980304029),(1457,1044953324808372359),(1463,15369732244),(1470,864791194482745397),(1473,107601666449312979251273769),(1481,206716307120169),(1482,15503909011),(1486,11806353092076257116189),(1489,139102986625172),(1491,9076622340864584368191),(1492,4464580475936307404817),(1499,1441187618040913952),(1506,8892344050210917433480),(1510,1720443784515035223)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2693902 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20cc14d808511c5 0xdbc45c88df0f7e 0x1541cb838f0a96 0x1a402e800900b6) (w 0xd641c083570c56 0x30c30983e1041e 0x26000819b165e 0xe5c1c680690691)) (q (w 0xe4c03d82f880ab 0x341a48899069a 0xf841ac838106ae 0x242a386130002) (w 0x454084809c80b3 0xac415e80330c5a 0x2cbc10783810576 0x11f422e84590072))) (q (q (w 0x1541fd83bb002a 0x341ab861307c2 0xe4c1b980010336 0xd64004854700d2) (w 0x45408480528067 0xdcc01981010186 0xe4c22c845d08fa 0x16403480150072)) (q (w 0x119c597820f0702 0x103c0cd83bb07e2 0xf842a3805507f6 0xd641ab86130002) (w 0x23a2019c009001a 0xf8402a840f055a 0x400683570c26 0x242a3839306e6)))) (q (q (q (w 0x14e019835900d2 0x228c00e85231649 0x1ed200ec44f104a 0x7450981eb0096) (w 0xe4c23e837300a6 0x138403480150072 0x119c59780c3041e 0xfec207819b0776)) (q (w 0x184c1f0854700aa 0xcc004800d06ae 0x761ac80010702 0xe4c24a807b0755) (w 0x741a483a9069a 0x151c02a83bb081e 0x83c0cd83e10012 0x341ab80010702))) (q (q (w 0xb82000c3590c26 0x108413a40098906 0x103c2bd401d8846 0xe60008a0a8067) (w 0x135a025c18309a5 0xf8c1b685550b9a 0x2b7c000806f033a 0x1004312820d0152)) (q (w 0x2582029c0790322 0x119c40e82ab0422 0x5c02983eb09a6 0x207a029c1910802) (w 0x1f1c31889e3062e 0x644029848503ae 0xc04313875511f2 0x257a029c017104a))))) (q (q (q (q (w 0x97c4e2847308d6 0xb1c0b785070662 0xf3c410882d103e 0x1b9c01189270f4e) (w 0x209418086270ec2 0x14e0298787002e 0x1f1c25b817b0101 0x15640f863113c6)) (q (w 0x23e40298485124e 0x8c31286270eaa 0x14e00b88250602 0x5a419882db12c1) (w 0x1df43e386e7061e 0x6240408055096e 0x209401183010c4a 0x15640f8485002e))) (q (q (w 0x270c40e8a490e65 0x62c26983eb01b2 0x4cc02a87870802 0xa8202ac927090a) (w 0x16603e830f04a2 0x58402c81810f8d 0x59402c405b8602 0x16c26984b70f8e)) (q (w 0xffc493881f058e 0x5c41280230602 0xcda02dc0550f4e 0x189402d88f7062a) (w 0xb0202dc0530a32 0xa447b831506b2 0x5c41280230c4a 0x440f040298a32)))) (q (q (q (w 0x23f412d87c7012e 0xb1c12a804d099a 0x97451688db103e 0x8c493800106da) (w 0x146400b88250602 0xffc02d846700aa 0x14c01480390b52 0x8c403c81348073)) (q (w 0xf5c0a181450342 0x134c09384c108c6 0xf1406c821b0312 0x20940118625081e) (w 0x249c01c8549002e 0x594207805880a7 0x1e9c00b88250602 0x15427a87c680ab))) (q (q (w 0x5c4128023058e 0x166493881f00a6 0x16437480dd0105 0x1f1c01c85490986) (w 0x209401182c700aa 0x249c40f8053002e 0x2bec1be4053881e 0x741a788290866)) (q (w 0x1524326843116de 0x20aa02ac927103e 0x13440e884970d5a 0x8c312867b0166) (w 0xd443aa88f90a92 0x1d5c392870900aa 0x14c41880290c4e 0x209418089270072)))))) (q (q (q (q (q (w 0x8240fe4059802e 0x249c40f805500b2 0x1d8437388310072 0x189c3ab87090e4a) (w 0x209418080530052 0xe62a98029802e 0x13ea029c4b906bd 0xd3c4ef40558946)) (q (w 0x14c3c783ac80b3 0xb343e3870b01ea 0x36406a8927103e 0x209c312898f0f4e) (w 0x16e01c88250052 0x16e02d82a91039 0xe44128a85042d 0x93c18f406f8002))) (q (q (w 0xfc4313821711ee 0x5cc03784970996 0x11c44938001103e 0xe44128029104e) (w 0x1dc438f876d12f6 0xc3c3e3407580b6 0x249c4768053103e 0x2094037849701aa)) (q (w 0x25ec3b388f90072 0x1d43d3805b0eda 0x20d40888a7080b7 0x1be01c882500b6) (w 0x1c7c52982290995 0x1d543af878511f2 0x85c505834f07d2 0x38c18f83831056)))) (q (q (q (w 0x1f1c153830f0946 0x5cc000882900de 0x124453887a7079e 0xa4413882108ce) (w 0x16c41a8039104a 0xe9a037c927103e 0x207c0148827054e 0xe4412806f124e)) (q (w 0xa45b087a68053 0xe4412805b106a 0x14c49b897e8053 0x1bc5d180290f8e) (w 0x107c02d883514c6 0x20ca014c039104a 0x102014c0290fe6 0x59401cca3b061e))) (q (q (w 0x14e08a84d88083 0x16e59481151689 0x89a024c0490111 0x44d88b29056e) (w 0x19cc0c98a070906 0x9c4ef406f8c1e 0x15e10c8056804f 0x1d623382e70c91)) (q (w 0x125c06182d91271 0x244888b3d0406 0x1c8c3e9830f02ca 0x8e43d9866f0986) (w 0x188416a40098202 0x1f4c4be88570a3a 0x19640b081810596 0x17dc00480650606))))) (q (q (q (q (w 0x228433785e90be6 0x215a03ec1010002 0x18944be8261055a 0x1f4c0b081010002) (w 0x1962040c3030302 0x20416582d906ea 0x13440c084c10c76 0x103c33780650606)) (q (w 0x21fa032c2390f66 0xb5442b82a90a3a 0x1f4c2ff816512ae 0x1f403287230012) (w 0x445082390f66 0xe3a004c1010cde 0xa2c3154065814e 0x100c41e407d8162))) (q (q (w 0x19e03380288103 0x20e244840b0241 0xa2042c00110b5 0x2c2a043c2bd0da2) (w 0x2e5403e4089929e 0x2dc2c8407d8876 0x25e1b9841f16be 0xcd418582590d91)) (q (w 0x2765db869b0662 0x86a04cc0990f5d 0x3b407b801b10d6 0x28601187b28037) (w 0x2e9a052c2af0051 0xccc41e40a78c46 0xe8c1d087190046 0x1c3c006839d0752)))) (q (q (q (w 0x2c62a88028815f 0x18205bc40f05f5 0x12ec082406186fa 0x37600288c0817b) (w 0x13a072c0ef03bd 0x183c15b404f86fa 0x4160c181d681ef 0x92a084c5590a61)) (q (w 0x59443f410b8306 0xde16d8036822b 0xe02005c00b0069 0x18c43e14035803a) (w 0x18e0c28062823f 0x662090c56d05f9 0x14f401440b98172 0x4d62a18028824f))) (q (q (w 0xa209cc2770051 0x1c4014407b80f6 0x4fe156802880e3 0x78a014c1d30051) (w 0x79c0e2414383ce 0x57e0f381c282a3 0xafa0b0c1e70aa9 0x1ec1c9416783ce)) (q (w 0x5ae000887082d3 0x5c629480010e09 0x189c38281990ead 0x69438382db0002) (w 0x2be1cc8171015e 0xc1ce83a30069 0xe05a80af03ba 0xe00183331131))))))) (q (q (q (q (q (q (w 0xfca01ac5f70ba1 0x15ac05c40af88d6 0x76c56a8002816b 0x14dc26f824d07be) (w 0x5c61b8861f0fde 0x5120bac44501bd 0x51616582db12ea 0x14a416d81991649)) (q (w 0x2d43ab8b928307 0x2734116418b8a52 0x1c240d18a110186 0x116022815e831f) (w 0x8c45d8183027d 0x4fa0afc14d115e 0x52a0cdc8af0a52 0x22ec07389cf0e7e))) (q (q (w 0x53431387570306 0x66c20f8b41027e 0x57c44f862301f6 0x39e00082a9115e) (w 0x5361aa85470cd1 0x21620afcb9502e1 0x6dc45c40e781ce 0xac01340e781ce)) (q (w 0xae29489a6804f 0x139a0b8c2d305c5 0x15dc4f78577036a 0xa42d5419b85ca) (w 0x540014029824e 0x12dc007c00f0032 0x20c00740158656 0x660c98a0d141e)))) (q (q (q (w 0x9e426c83c7001d 0x1c40014083848a 0x42401b406780ce 0xb74154412782e2) (w 0x6760ee885082e3 0x21443382db031d 0x3a0c7c86310a2 0x36c00141a188fa)) (q (w 0x107c11683c0834b 0x1ec34641a786fa 0x29c4c341a98162 0x1a5c55d40a784fa) (w 0x8f410f41ab8dce 0x299404b8abc835b 0xa9c3ef8b5f162e 0x183c006841f0f7e))) (q (q (w 0x33c0488002812f 0x119c04b41af883e 0xeb204bc7f716c2 0x2a0406c8177027e) (w 0x119c16687df01be 0x238c23887bf064e 0x29ec00141b5812e 0x186c3d587cb01a6)) (q (w 0x14458d80a5083e 0x119c23882cd083e 0x25c0da89d1036a 0x188c2a08088812f) (w 0x7c3ef8a8110ca 0x3416d87bf01be 0x6c459f84748113 0x34e06c87b8814b))))) (q (q (q (q (w 0x143206fc0d90f6d 0x3643d041b58976 0x29406f82cd036a 0x1441a780c301a6) (w 0x1416d806b00da 0x119c2388089001a 0x1184432406b812e 0x107c15387df036a)) (q (w 0xb641a780a5118a 0x233c4718b610f7e 0x2c5c21780c3035e 0x119c307841f0866) (w 0x1ae03588e3012e 0x144067896d0005 0x146233841f1636 0x91c0a1406b80d6))) (q (q (w 0x22600088c680db 0x1ac04bc01701cd 0x118c41e406b825e 0x62052cb410892) (w 0x14403540198cf2 0x123c23f800e80a3 0xcfc0ba89f680d7 0x192069c41f0736)) (q (w 0x1c41ad83a506d6 0x5d4001406582ea 0x188c2a08ab5159a 0xa040014071883e) (w 0x2944348175080e 0x34c31189d51682 0x3a052c41f156a 0x142400740d38926)))) (q (q (q (w 0x341d141af889a 0x6de0068590836b 0xbd20ddc00d05e5 0x3407541bf801a) (w 0x706006829c81d7 0x16ca047c00d011d 0x340aa41c3801a 0x71600682ea82ab)) (q (w 0x40a031c00d00c5 0x344a74103801a 0x36006801a838f 0x219200dc371050d) (w 0x1be436141cf827e 0x1c4c36f809c83a3 0x231422888e303f6 0x14421d8001052e))) (q (q (w 0x7c3ef817311ae 0x11204ec7bf05b2 0x151c0a6884900e6 0x219404e813e808b) (w 0x27600b88b9025e 0x3ec052886500e2 0x27600b809d10ca 0x216a052c0bd0369)) (q (w 0x2fe0638853017e 0x21420a6c01710b1 0x74e15d81b58562 0x10ec05f8b5f10cd) (w 0x444094800f0562 0x7a43e540bf81ba 0x99405f82b103ab 0x5340e987f701ba)))))) (q (q (q (q (q (w 0xac4028809d0002 0x2fe04e89a5013a 0x216c31b81b101f9 0x3c19680450f16) (w 0x44409486e70d2e 0xb6c32487cb0ee6 0x74c4338631059a 0x142c00287f70562)) (q (w 0x3f4158814c81fb 0x146028809d017e 0x10e2025c7fd0095 0xaac43d409d8bd6) (w 0x18c448c8170817f 0x4a606781a481fb 0x204051414d8116 0x5740ab801308c6))) (q (q (w 0x33c06d88990116 0x199c08d401382fa 0x5dc079854101b2 0x22e2e589fa8103) (w 0x2a7c2ff895711bd 0x7240dc83e11352 0x188402382a50006 0x11e0798001118a)) (q (w 0x7bc1da81cd0059 0x6c428f84750dd6 0x27c26540a38e4a 0x4740f684670276) (w 0x108c06081c90866 0x233c3108047054a 0x30c471860f0146 0x2ae4141898f0612)))) (q (q (q (w 0x259438486b90e3e 0x1b9413e85e10d4e 0xcb402186df0dc2 0xb640b9849d04c6) (w 0x219415387df01e6 0x23140e781b1025e 0x10e02888ab0002 0x24e446f83090025)) (q (w 0x1e45a180c312e2 0x3cc0e780430f3a 0x5cc16c82a70fbe 0x127409784c30266) (w 0x22ac00088c510ca 0x2b0c045401380a2 0x226434088eb06de 0x25ac08b809d003a))) (q (q (w 0x12444e7895d163a 0x7c47182cb0c1e 0x35406c87df059a 0x219400987bf0102) (w 0x4e09783270986 0x1a3c0fa803f0059 0x1c9435c874b0242 0x295c36f86e10dc6)) (q (w 0x149c132817305b2 0x534054402d8362 0xfe079817d0236 0x1e0c09e809502b1) (w 0x11e02e88c48087 0x22e40e7808b856a 0x11a04ac8df0026 0x30c16c816f12e2))))) (q (q (q (q (w 0x199c155811b10f6 0x3cc26980b70836 0x4c45c81cf0302 0x2312023c8df0f3a) (w 0x2ae42f0805d05a2 0xaac43d82d9061e 0x1f7c255809f82c6 0x4c45c8865008e)) (q (w 0x237c13380511156 0x11e3df81cf0f3a 0x2594051c57f1189 0xcd436f805d0c9a) (w 0xaac43d82d902de 0x99c00988b90ffa 0x2a60e7879d11be 0x2194054809f0fbd))) (q (q (w 0x4c45c8047092e 0x73c3ce88df04ce 0x25447140478f7e 0x22e43df80470906) (w 0x1fac02140478026 0x1bc0b3404381ae 0x73c00988b911c6 0x27e06a87fc812b)) (q (w 0x257406c888103b1 0xf0c05f40a9963a 0x2043ef80a911c6 0x22ac023818910ca) (w 0x4c45c81cf00a2 0x266c11940478f3a 0x88c269887b08ce 0x28c32640bf881e)))) (q (q (q (w 0xcd436f89650002 0xaac43d826302de 0x18c443280bf0ffa 0x60459488e305ce) (w 0x1e7400988b9039e 0xb42051c7bf008e 0xb64131830f12ee 0x1bc000887b118a)) (q (w 0x12ac00988b9039e 0x1f7c0b180511156 0x2fe3ce87bf0146 0x2fc47183c3025d) (w 0x22ac0e780a30fbe 0x1a12051c79d00a2 0x46c19786670612 0x21943b980f30dce))) (q (q (w 0x98c16d89930086 0x8ac43d84670ff2 0x4cc20781cf0446 0x22e411c88e30312) (w 0x1e7404f81490026 0x11c00988b90146 0xf0c0c6887a8087 0x8e447180430fbe)) (q (w 0x73c3ce80470146 0x14445580131172 0x12c2fb8a628087 0x4a43ef810b054a) (w 0x46c0b283090392 0x220452b832f0d1e 0x52c43286df0d6e 0x231452e826505b2)))))))) (q (q (q (q (q (q (q (w 0x120c02e81b910f6 0x1e420881cf00de 0x4c45c80430322 0x238a023c7bf11be) (w 0x73c3df80470116 0x11e46f80131172 0x22e47180a90129 0x11c040c08110c9)) (q (w 0x21ec18780fc812b 0x1f7c25588650556 0x237c023808b012a 0x64402888ab039e) (w 0x11e00988b90086 0x1f7c079808f0079 0xb9c155887b0082 0x1efc0238b2911c6))) (q (q (w 0x1e443280511156 0x4c45c80430322 0x1a342e6803e807b 0x1f7c01e84d90096) (w 0x2194155887b0082 0x104445587bf05ce 0x11c59488e300f2 0x4c45c80430322)) (q (w 0xfe040803d80a2 0x46c0618aaf0f05 0x9441298a6d1102 0x1a5c384832f004a) (w 0xc3c3be87790dce 0xaac43d82db1476 0xf401f87df10ca 0x11c59488e30c62)))) (q (q (q (w 0x10c20880790322 0x14445588d7112e 0x4e00988b9039e 0x1e14880070529) (w 0x245c2f985f7060d 0xb43fb40258c0e 0x4c15d808510a2 0xac4009402d90c6)) (q (w 0xfe00088bc807b 0x1eaa016c03d0059 0xb4021c0130562 0x2dc029402d81ce) (w 0x5e4012854b01ee 0x4c1dc866d0906 0x21c0b54025805a 0x8dc009826905ce))) (q (q (w 0xaec15a816a808f 0x9411b8013008e 0x12e3fb8012808f 0x1744318b1910b5) (w 0x12c0238025005a 0x4a012c043007a 0xb600981b50576 0x92021c0dd0025)) (q (w 0xac43e54047837e 0x39c13281e9008e 0x4c016804b0086 0x10c01e88668087) (w 0x5e201ec013134a 0x4c01e83b901b2 0xac40424025804a 0x12c0168b19007b))))) (q (q (q (q (w 0x4c4d280250026 0x54504800e804b 0x1dda00ac4ed0656 0x273a021c7251002) (w 0x1eac165849112d6 0xac43e582a7003e 0x7e00980250cd6 0x14468861d0379)) (q (w 0x19d40c08014808f 0x28ec0cc8778802b 0x144021405385b6 0x4c012854f000a) (w 0x13ba002c51f0362 0x1c9c23a86eb0042 0x1bc44c9898d0eda 0x23b418586450192))) (q (q (w 0x6640cd8779179a 0x52c1fd81a08043 0x298c335851f000a 0x9400981bd0bee) (w 0x14140be8ae8800b 0x1e2c12880790826 0x1436f832d066a 0x298c5be87ab02e6)) (q (w 0x7c2fb81bf07c2 0xac4433866b037a 0xc9c023803d0a9e 0x182c01680250096) (w 0x92401040058026 0xf40d884dd0a3e 0x1431882db01ba 0x40419e8013093a)))) (q (q (q (w 0x16016804b00a2 0x19d41dc803500b5 0x4c012800501ce 0x147c02987ca803f) (w 0x7c06e803d002a 0x4c00280e70562 0x12c0288101004a 0x2843e04005805a)) (q (w 0x56037886c8027 0x7e28080490a05 0x26200ac0151159 0x1414988d50bc2) (w 0x9605582928043 0xb62ac855d0125 0xd617285771329 0x9201ec21d10cd))) (q (q (w 0x12012c2e50442 0x8fc1b34043889e 0x1af411d802b0482 0x189c3aa88f90ec2) (w 0x682015c631000a 0x5444f4047891a 0x12e05b8abe8093 0x14643682ab10ad)) (q (w 0x14e42d82ab10e1 0xda202dc0f1085d 0x1bec00f8b2d0b46 0x7e34886b10d8e) (w 0x16940e580bb0cc5 0x1d8434b802480bb 0x3a012c7570e12 0x286404e801d033e)))))) (q (q (q (q (q (w 0x27aa037c4850c9a 0x23e44eb83450546 0x1d541d787090e5a 0x14841d986270eae) (w 0x18c400285b70b32 0x1be0bd806e8103 0x11543eb85b110b5 0x7c417b40878a52)) (q (w 0x125c0d8802b11da 0x41c03889d50f6e 0x1d5447c87610d2e 0x22e3118005010e) (w 0x15d45298aa70d81 0x2e40f882f70d8e 0x1f5c015c1b10056 0x1a5c3ab86310116))) (q (q (w 0x21c3aa88f90ec2 0xac42d408b800a 0x1a5c3ab86310116 0x21c3aa88f90ec2) (w 0x94093402b800a 0x963b086970eae 0x21e3eb806f0f6d 0x12ec05e83230005)) (q (w 0x11f4023835b036e 0x183c20f8ba3086a 0x48c07f814e8117 0x2b6c51c810c811f) (w 0xda033c0b100ce 0xb6c2b581a30186 0x24e09f8856806f 0x39c45680090091)))) (q (q (q (w 0x12609c8bc48013 0x256433820510a1 0x12a04cc13f10c5 0x2172025c07b026a) (w 0x18f4025409f827e 0x12e0738093013e 0x26c01c804901d1 0xa409f84f50f96)) (q (w 0x11dc21985e90bda 0x4a41b68423001e 0x103c51681a900ce 0x39c16d807b0f22) (w 0x4fc43340298096 0x12c01180290073 0xa64928099000a 0x142db813f147d))) (q (q (w 0x2cc09f89ae8093 0x142db82db0092 0x1402580230072 0x2c92014c029124a) (w 0xf442d8a3f006e 0xde2db80050876 0xa604f80010051 0xd940b4835b00f9)) (q (w 0x24c09a807b06e2 0x1e2c0be80768073 0x5dc40483ac8093 0xa422780388097) (w 0x34a014c00509fa 0x12a01cc0f50222 0xba025c0050c4a 0x28ec3e5818109ea))))) (q (q (q (q (w 0x103c3aa846711f2 0x218c31389c50352 0x214401b87e305b6 0x14014804301ce) (w 0x12017c9270002 0xbe09f802f007a 0x24a01bc44f01cd 0x30c024402f805e)) (q (w 0x1431281ab04be 0x4a401d801e8087 0x19406c804a803f 0xb340c787ab0f96) (w 0x1d8434b863f131e 0x189c42887570e12 0x22a024c005005e 0x1f441858043003e))) (q (q (w 0x2e740f983350f96 0x1eac5be8173054e 0x2d8453183e109ba 0x217443380850c1e) (w 0x10ec42880c70092 0x1d5439687610dce 0x107c00280290c4e 0x7e0178097005e)) (q (w 0x1401480010fc5 0x7e09f8927003e 0x59a014c1150009 0xbe00f80050c4a) (w 0x6e41c783dd10d1 0x10e1b88a8506b6 0x118c0dc8281038d 0x1263c784bf10d2)))) (q (q (q (w 0xcb43cb81830f3d 0x71403886370f62 0x455a81290092 0x2d045858005003e) (w 0x1b9c31180fb083e 0xbc00286270ec2 0x29c00387ac8097 0x1240e481cd00e2)) (q (w 0x4a40d8815300ba 0x2a8455a816b10e6 0x1a5c21d80c7067a 0x1d5447c872d0ec2) (w 0x2d04002801f0c4e 0xd8c3c78497083e 0xbc07d86231616 0x1e00b80e70096))) (q (q (w 0x12600f80ad0009 0xf74139861f007d 0x14641b98447072a 0x7c00285230a52) (w 0xfa025c06901f2 0x14a40398003172a 0x19600f80050a46 0x19e0398b950005)) (q (w 0x6e033801b00f9 0xfe2918529007d 0x9ca038c01f000a 0xdc4565839507ba) (w 0x1464025806500e2 0x14640348b628097 0x115402288cc80cb 0x6bc032801b00e3))))))) (q (q (q (q (q (q (w 0x14291852b0a32 0x1de07d8623003e 0x14291852b00e1 0xdc44b14071803e) (w 0xe4032807100ce 0x188c28c80770096 0x1e017800701f6 0x1c0c380d90b69)) (q (w 0xd3c23a80528097 0x1c193801f13be 0x219c548874e80a7 0x1bac4c788d50ad2) (w 0xcf442d87ab0362 0x30c0038327003e 0x1a5c58585e900a6 0x21643ab87090e4a))) (q (q (w 0x157c138803b0ec2 0x1cb447c805d0002 0x125c00f86270eaa 0x141b980f9088e) (w 0x12e42e85b70096 0x14e00f847510b5 0x5841c9834f10ba 0x1a41b980010096)) (q (w 0x189c3ab87250c4a 0x392025c005003e 0xfec5a0838f00e6 0x277c03585e906d6) (w 0x17620f81290586 0x219c307812913bd 0xd3c02e87ab131e 0x1c94000885b08ea)))) (q (q (q (w 0x7c31387570e12 0x164029405d800a 0x219c09480010c1e 0x7dc42f87cb0102) (w 0x1d5c392800700ba 0x12c42e80050c4e 0x10c001404b90b2 0x10e1b28067172a)) (q (w 0x1d43d5404b8096 0x1c2400c86791282 0x64c00286270eae 0x217200cc0070096) (w 0x7dc42f87cb0102 0x81443386310032 0x2e0a029c0070096 0x57c0d9885b135e))) (q (q (w 0xc9c04a86310032 0x189c3ab8725000e 0x18f405b8005003e 0x1a00cc04b00a6) (w 0xfc00cc0190556 0xfe0218005003e 0x20c13687910035 0x88c33c840f0966)) (q (w 0x14ac0fb803f0326 0x1400f80190a32 0x2d7c0454019800e 0x56c19c81548037) (w 0xd7449b80030256 0x3c2f485f50972 0x7c02285470072 0x444003817f01ea))))) (q (q (q (q (w 0x2d7c007403f8032 0x3e00c81110f9e 0x219c4c780350055 0x217423a834f001e) (w 0x1c193833d10b6 0xb438480190292 0x189c3ab8725007e 0x3e42c801f000a)) (q (w 0x21414d860f00b5 0x64088801f083e 0x189c3ab872510ce 0x23c001402b800a) (w 0x125c2d089370206 0xac4c786ad0f56 0x3c0fb885d10b2 0x1c00c817f01ea))) (q (q (w 0x1d5447c87570e12 0x3d455080050c4e 0x1152007c0170032 0x7c29581f7007e) (w 0x258a015c007000a 0xdc449680390386 0x1464015861f172a 0x3a00cc01901ea)) (q (w 0x1e00380190556 0x143e980230fc1 0x1c01e400f800e 0x43eb4019800a) (w 0x406f80868057 0x1c4748004805b 0x6340928198806b 0x189c3ab8035010a)))) (q (q (q (w 0x6431f8005003e 0x212017c863005e 0x1d5c00c802f016a 0x66002801f0c4e) (w 0xbe00380091151 0xd3c1e784750359 0x154317891305ae 0x3c0a582c3003a)) (q (w 0x6fc24889cf01aa 0x1d5c39287610dce 0x7c313875511f2 0x268c007401d800a) (w 0x12401480c30f26 0x14400e87b30506 0x1a5c00388ad0032 0x1400f86270ec2))) (q (q (w 0x22b4002800105e2 0x1a0200ec00701ce 0x27408c88910382 0x3642488b1d01aa) (w 0x14000860f0c4a 0x2bb4155886c806b 0x6400f80350f66 0x16dc00380e7115a)) (q (w 0x41784035800a 0x7601a801c8073 0x6c418e81bb05e1 0x7c5d483d9001e) (w 0xa9400c8007000a 0x13243c9805f009a 0x180c08c800300c6 0x45c04e800b0bee)))))) (q (q (q (q (q (w 0x36410d82e9139e 0x120c30780190312 0x1c00a8265115a 0x74261802f003e) (w 0x2bdc5678b3c8017 0x4a401d8020806b 0x23e417880350186 0x1e4c08286970296)) (q (w 0x3c3b087570eaa 0xcf401486270092 0x120c4528005003e 0xb64261802f115a) (w 0x7400a800b0f66 0x16fc0ba400b800e 0xaac00c401586b6 0x60c450401d90da))) (q (q (w 0x1c002801f0002 0x1c00e400b8016 0x542b2400b8016 0x36403c811b01da) (w 0xdc0054015830a 0x2ea4007401d800a 0x98c00280d900de 0x2c011879f003e)) (q (w 0x6400e8015000a 0x1c009800b0046 0x10dc0164013800a 0x1d843738797002b) (w 0x60c00082db0c4e 0x74009801f000a 0x42403f80568043 0x47c54a87d7076e)))) (q (q (q (w 0x18c44ca89e3138a 0x8420a84d3092e 0x37c4618189090a 0x1d8437380010f6e) (w 0x1d5447c87570e12 0xb6c19380230c4e 0x14005801d0306 0x1322010c013003e)) (q (w 0xc2fb86030196 0xd841748433001a 0x121410d80d90c26 0x60c16d8014805b) (w 0x1431387610dce 0x5600e801f0026 0xf1403c800d0991 0xb400a8797001b))) (q (q (w 0xc2400e81830032 0x1d84373802105ba 0x7c00980050c4e 0x540008146802b) (w 0x7c19380130042 0x255c23184c08027 0x21cc26d80330c42 0x1bc2748145046e)) (q (w 0x6c40cc818b08ea 0x1d5c392800702d6 0x1c44261801f0c4e 0x86c1a7848501b2) (w 0x7400c82ab10fa 0x1400580230026 0x5415587ac802b 0x3a009c0190026))))) (q (q (q (q (w 0x1e408d80f30052 0xa0c3cf80c30322 0x1a5c43e80890092 0x8c00f86270ec2) (w 0x1415580130016 0x422005c01d0032 0x9409b827b1536 0x95c4e2811f08e6)) (q (w 0x1d5447c87610dce 0xb9c002801f0c4e 0xb9c0cc82ab02d6 0x189c3ab80130016) (w 0x3e00c8005003e 0x47c1e9830b015d 0x23e419e8257138a 0x1b9c16e82e70eaa))) (q (q (w 0x99400286270ec2 0x4c005800f003e 0x3c155816a801f 0x6400582e70332) (w 0x1400f86270eae 0x1c01c400b8026 0x7c002800b0a52 0x1c00088a0801f)) (q (w 0x7c002800b0a52 0x4e002844f000f 0x1043cb800d0f6d 0x1154008802b0786) (w 0xaac0b582db0002 0x1c00980e7010a 0x2c294800f0112 0xa002c01f000a)))) (q (q (q (w 0x187c0488377032e 0x2e0028996800f 0x84a006c00503b9 0x674101800f947a) (w 0xaa2008c0050c7e 0x128c1764013800a 0x344052806a802b 0x66002841f009e)) (q (w 0xdf200ec00501c1 0x141c1401f800a 0x9600280cc8043 0xe9a014c00501c5) (w 0x141a0402b800a 0xbe002822c805b 0x182019c00507dd 0x141c84035800a))) (q (q (w 0xe60028284806f 0x67201dc00512c1 0x140d3403f800a 0x1b4103808c800b) (w 0x1a448e81950286 0x54401a40418b6a 0x94096820b058a 0x102012c0010056)) (q (w 0xc07c837907d6 0xbc01483fb004a 0x7442284005800a 0x1b9c5db828d11ae) (w 0x23b416f82cf0efa 0x5b418784a3002a 0x217401f87cb0c62 0xb2c4e28864802b))))))))) (q (q (q (q (w 0x95409885190282 0xc408783dd0072 0x2d040cb80c5153a 0x24400385a906ee) (w 0xcc33e80150c3e 0x7c248811700d6 0xec010802f083e 0x86000802b08ce)) (q (w 0x107c0028029000d 0xac023847d0076 0x5422c8a84800b 0x8400280331556) (w 0x7c017802b0076 0x39c42b8863083e 0x1e017801a800b 0x46a00ac0290031))) (q (q (w 0x440bb8019004e 0xec29480070066 0x107c42d802f01ea 0x215c4328001003e) (w 0xa002c013000a 0xe07c80ef0052 0x107c30f87e71595 0x75442e40198056)) (q (w 0x1401d82650032 0x1c00880328033 0x62003c41f002a 0xec52e80070006) (w 0x215c4328001000a 0x34009885101ce 0x4c43240038016 0x39c0058003089e)))) (q (q (q (w 0x216a002c0170007 0x22a2003c0010026 0x5c004400d806e 0x262618033001a) (w 0x3642b841f0021 0x46001813f0225 0x4c42b802d0019 0xc00480110a52)) (q (w 0x140804009800e 0x28ec01e40058012 0xca004c43b0f96 0x46002800d8046) (w 0x18fc037800f01d5 0xc0c0802f003e 0x189c3aa88f90012 0x4c00380050a52))) (q (q (w 0x4c01f803b0022 0x16005801310ca 0x1e00981130005 0x1bc004400d801a) (w 0x1d5451e88f9003a 0x28fc4d786270166 0x142db80070006 0x4c000800d0c7e)) (w 0x2c4328013007e 0x26 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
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
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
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
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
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
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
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
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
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
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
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
  intro h27 h28 h44 h58 h59 h63 h64 h76 h92 h100 h106
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2693902 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4001,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1038,Z2046,(R u121 Z2943 121)⟩,⟨⟨Z288,Z4084,Z288,Z288⟩,(R u57 Z1245 57),(R u106 Z2366 106),(R Z3315 u127 127)⟩,⟨Z554,Z1547,(R Z2615 u59 59),Z3665⟩,⟨(R u76 Z810 76),(R u100 Z1845 100),Z2791,Z3897⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4020,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1083 21),(R u121 (R u106 Z2096 106) 121),(R u121 Z3040 121)⟩,⟨⟨Z400,Z4125,Z400,Z400⟩,(R u92 Z1372 92),(R u63 Z2390 63),Z3412⟩,⟨(R Z643 u5 5),(R Z1602 u127 127),Z2652,Z3763⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1892 101),(R u63 Z2815 63),Z3940⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4041,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u21 Z1142 21),Z2181,Z3167⟩,⟨⟨Z455,Z4143,Z455,Z455⟩,(R u21 Z1449 21),(R Z2434 u127 127),Z3519⟩,⟨Z718,(R u37 (R u1 Z1672 1) 37),Z2682,Z3823⟩,⟨Z929,(R u101 Z1936 101),(R Z2884 u64 64),Z3959⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R Z4060 u27 27),(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,Z1197,(R u101 Z2316 101),(R u63 Z3231 63)⟩,⟨⟨(R u106 Z504 106),Z4163,(R u106 Z504 106),(R u106 Z504 106)⟩,Z1516,Z2541,Z3616⟩,⟨Z777,(R u106 Z1758 106),(R u101 (R u85 Z2736 85) 101),Z3864⟩,⟨Z983,(R u101 Z1988 101),(R u57 Z2925 57),Z3979⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4006,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1061 85),(R u100 Z2050 100),(R u121 Z2974 121)⟩,⟨⟨(R Z323 u5 5),Z4088,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u121 Z1274 121),Z2370,Z3322⟩,⟨Z558,Z1553,Z2630,Z3716⟩,⟨(R u76 Z816 76),(R u100 Z1854 100),Z2795,Z3901⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4026,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1106 85),(R u106 Z2150 106),(R u92 Z3091 92)⟩,⟨⟨Z404,Z4129,Z404,Z404⟩,(R u92 (R u76 Z1423 76) 92),(R u63 Z2399 63),Z3458⟩,⟨Z656,Z1609,Z2662,Z3780⟩,⟨Z883,(R u101 Z1898 101),Z2838,Z3944⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4045,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1158 85),(R Z2219 u108 108),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R (R Z481 u12 12) u42 42),Z4148,(R (R Z481 u12 12) u42 42),(R (R Z481 u12 12) u42 42)⟩,Z1496,(R u44 Z2448 44),Z3525⟩,⟨Z724,(R u101 (R u65 Z1698 65) 101),Z2686,Z3828⟩,⟨Z936,(R u101 Z1940 101),Z2893,Z3964⟩⟩,⟨⟨⟨(R u100 (R u76 Z176 76) 100),Z4065,(R u100 (R u76 Z176 76) 100),(R u100 (R u76 Z176 76) 100)⟩,Z1202,Z2332,(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨Z530,Z1520,(R Z2565 u58 58),Z3620⟩,⟨Z785,(R Z1787 u36 36),Z2753,Z3874⟩,⟨Z990,(R u101 Z1998 101),(R u121 Z2930 121),Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4010,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1066 85),(R u100 Z2055 100),(R u121 Z2979 121)⟩,⟨⟨Z335,Z4094,Z335,Z335⟩,(R (R Z1310 u28 28) u58 58),(R u106 Z2374 106),Z3330⟩,⟨(R u92 (R u76 Z599 76) 92),(R u63 Z1569 63),Z2643,Z3729⟩,⟨(R u76 Z821 76),(R u100 Z1867 100),Z2802,Z3905⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4030,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1110 85),(R (R u106 Z2165 106) u108 108),(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨(R u1 Z411 1),Z4134,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u92 (R u76 Z1430 76) 92),Z2412,Z3500⟩,⟨(R Z670 u69 69),(R (R Z1629 u28 28) u64 64),(R Z2673 u36 36),Z3793⟩,⟨Z898,(R u37 Z1908 37),(R Z2853 u127 127),Z3948⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4050 u27 27),(R u65 Z125 65),(R u65 Z125 65)⟩,Z1182,(R u44 (R (R (R Z2247 u12 12) u36 36) u42 42) 44),Z3198⟩,⟨⟨Z491,Z4152,Z491,Z491⟩,Z1506,(R Z2482 u108 108),Z3568⟩,⟨Z764,(R (R Z1734 u36 36) u42 42),(R u100 Z2692 100),Z3835⟩,⟨(R Z962 u27 27),(R u37 Z1959 37),Z2906,Z3968⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4071,(R u76 Z181 76),(R u76 Z181 76)⟩,Z1220,Z2345,Z3305⟩,⟨(R u76 Z543 76),Z1533,Z2588,Z3639⟩,⟨Z792,(R u100 Z1799 100),Z2767,Z3878⟩,⟨(R Z1013 u28 28),Z2011,(R u121 Z2934 121),Z3988⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4014,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1076,Z2064,(R u121 Z3027 121)⟩,⟨⟨(R Z349 u69 69),Z4098,(R Z349 u69 69),(R Z349 u69 69)⟩,(R (R Z1314 u28 28) u58 58),(R u63 Z2385 63),Z3341⟩,⟨(R u92 (R u76 Z608 76) 92),Z1587,Z2647,Z3756⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 (R Z1888 u5 5) 37),(R u63 Z2811 63),Z3913⟩⟩,⟨⟨⟨Z87,Z4035,Z87,Z87⟩,(R u21 Z1130 21),(R (R u106 Z2169 106) u108 108),(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨(R u65 Z440 65),Z4138,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u92 (R u76 Z1437 76) 92),Z2421,Z3510⟩,⟨Z690,(R u92 Z1639 92),Z2678,Z3817⟩,⟨Z906,(R u101 Z1932 101),Z2865,Z3954⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4056 u27 27),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1193,(R u101 Z2304 101),Z3207⟩,⟨⟨(R u106 (R u76 Z498 76) 106),Z4157,(R u106 (R u76 Z498 76) 106),(R u106 (R u76 Z498 76) 106)⟩,Z1512,(R Z2487 u108 108),Z3608⟩,⟨Z772,(R u106 (R u100 Z1752 100) 106),(R u37 (R u21 Z2710 21) 37),Z3860⟩,⟨Z979,(R u37 Z1974 37),Z2910,Z3974⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),Z4075,(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,Z1229,Z2358,Z3310⟩,⟨(R u76 Z547 76),Z1542,Z2592,Z3645⟩,⟨Z805,Z1809,Z2776,Z3882⟩,⟨(R u92 Z1020 92),(R u100 Z2042 100),(R u121 Z2939 121),Z3997⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4002,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u21 Z1044 21),Z2047,(R u121 Z2944 121)⟩,⟨⟨Z293,Z4085,Z293,Z293⟩,(R u121 Z1265 121),(R u106 Z2367 106),Z3317⟩,⟨Z555,Z1548,(R Z2616 u59 59),Z3668⟩,⟨Z812,(R u100 Z1847 100),Z2792,Z3898⟩⟩,⟨⟨⟨Z61,Z4021,Z61,Z61⟩,(R u85 Z1103 85),(R u121 (R u106 Z2100 106) 121),(R u121 Z3041 121)⟩,⟨⟨Z401,Z4126,Z401,Z401⟩,(R u92 Z1375 92),(R u63 Z2392 63),Z3417⟩,⟨Z645,(R Z1603 u127 127),Z2656,Z3775⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1894 101),(R u63 Z2823 63),Z3941⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4042,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u21 Z1144 21),(R Z2196 u59 59),Z3178⟩,⟨⟨Z459,Z4144,Z459,Z459⟩,(R u85 Z1475 85),Z2435,Z3521⟩,⟨Z719,(R u37 (R u1 Z1677 1) 37),(R u100 Z2683 100),Z3825⟩,⟨Z930,(R u101 Z1937 101),(R Z2885 u64 64),Z3961⟩⟩,⟨⟨⟨(R u76 Z172 76),(R Z4061 u27 27),(R u76 Z172 76),(R u76 Z172 76)⟩,Z1199,(R u101 Z2317 101),(R (R u63 (R Z3232 u59 59) 63) u64 64)⟩,⟨⟨(R u106 Z505 106),Z4165,(R u106 Z505 106),(R u106 Z505 106)⟩,Z1517,Z2560,Z3617⟩,⟨Z779,Z1765,(R u101 (R u85 Z2742 85) 101),Z3866⟩,⟨Z984,(R u101 Z1995 101),(R u57 Z2926 57),Z3981⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4007,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1062 85),Z2051,(R u121 (R u106 Z2975 106) 121)⟩,⟨⟨Z331,Z4089,Z331,Z331⟩,(R u121 Z1277 121),Z2371,Z3325⟩,⟨(R u76 Z592 76),(R u63 Z1557 63),Z2639,Z3725⟩,⟨Z818,(R u100 Z1856 100),Z2796,(R Z3902 u27 27)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4027,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1107 85),(R u106 Z2152 106),(R u92 Z3096 92)⟩,⟨⟨Z405,Z4130,Z405,Z405⟩,(R u92 (R u76 Z1426 76) 92),(R u63 Z2401 63),Z3460⟩,⟨Z657,Z1614,Z2665,Z3783⟩,⟨Z894,(R u101 (R Z1904 u69 69) 101),Z2839,(R Z3945 u27 27)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4046,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1167 85),(R Z2220 u108 108),(R Z3182 u64 64)⟩,⟨⟨(R u76 Z486 76),Z4149,(R u76 Z486 76),(R u76 Z486 76)⟩,Z1500,(R Z2459 u64 64),Z3563⟩,⟨Z747,(R u101 (R u65 Z1703 65) 101),(R u100 Z2687 100),Z3829⟩,⟨Z943,(R u101 Z1941 101),Z2896,(R Z3965 u27 27)⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4066,(R u100 Z177 100),(R u100 Z177 100)⟩,Z1214,Z2339,Z3301⟩,⟨(R u76 Z539 76),Z1521,(R Z2567 u58 58),Z3632⟩,⟨Z786,(R u100 Z1796 100),Z2764,Z3875⟩,⟨Z995,(R u101 Z1999 101),(R u121 Z2931 121),(R Z3985 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4011,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1068 85),(R u100 Z2056 100),(R u121 (R u106 Z2980 106) 121)⟩,⟨⟨Z343,Z4095,Z343,Z343⟩,(R (R Z1311 u28 28) u58 58),Z2375,Z3331⟩,⟨(R u76 Z602 76),(R u63 Z1573 63),Z2644,Z3732⟩,⟨(R u76 Z822 76),(R (R u100 Z1868 100) u108 108),Z2803,Z3908⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4031,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1111 85),(R (R u106 Z2166 106) u108 108),(R u57 Z3111 57)⟩,⟨⟨Z429,Z4135,Z429,Z429⟩,(R u92 (R u76 Z1432 76) 92),Z2413,Z3501⟩,⟨Z671,(R (R Z1631 u28 28) u64 64),Z2674,Z3797⟩,⟨Z899,(R u37 Z1909 37),(R Z2856 u127 127),Z3951⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4051 u27 27),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1187,(R u37 Z2278 37),Z3204⟩,⟨⟨(R u106 Z492 106),Z4154,(R u106 Z492 106),(R u106 Z492 106)⟩,Z1507,(R Z2483 u108 108),Z3569⟩,⟨Z768,(R u106 (R u100 Z1749 100) 106),(R u100 Z2693 100),Z3854⟩,⟨Z969,(R u37 Z1960 37),Z2907,Z3971⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),Z4072,(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,Z1223,Z2349,Z3306⟩,⟨(R u76 Z544 76),Z1536,Z2589,Z3641⟩,⟨Z793,(R u100 Z1800 100),Z2768,Z3879⟩,⟨(R Z1014 u28 28),Z2019,(R u121 Z2935 121),Z3990⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4017,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1077 21),(R u57 Z2080 57),(R u121 Z3028 121)⟩,⟨⟨(R Z352 u69 69),Z4099,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u92 Z1328 92),Z2386,Z3351⟩,⟨(R (R u76 Z613 76) u108 108),Z1591,Z2648,Z3759⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1889 101),Z2812,Z3914⟩⟩,⟨⟨⟨Z88,Z4036,Z88,Z88⟩,(R u21 Z1131 21),Z2170,(R u121 Z3137 121)⟩,⟨⟨(R u65 Z441 65),Z4139,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u92 (R u76 Z1439 76) 92),Z2426,Z3512⟩,⟨Z695,(R u92 Z1651 92),(R u100 Z2679 100),Z3818⟩,⟨Z922,(R u101 Z1933 101),Z2875,Z3956⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4057 u27 27),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1194,(R u101 Z2310 101),Z3208⟩,⟨⟨(R u106 (R u76 Z500 76) 106),Z4158,(R u106 (R u76 Z500 76) 106),(R u106 (R u76 Z500 76) 106)⟩,Z1513,Z2488,Z3610⟩,⟨Z773,(R u106 (R u100 Z1753 100) 106),(R u37 (R u21 Z2716 21) 37),Z3861⟩,⟨Z980,(R u101 Z1985 101),Z2911,Z3976⟩⟩,⟨⟨⟨(R u100 (R u76 Z187 76) 100),Z4076,(R u100 (R u76 Z187 76) 100),(R u100 (R u76 Z187 76) 100)⟩,Z1230,Z2359,(R Z3312 u127 127)⟩,⟨(R u76 Z548 76),Z1544,Z2593,Z3649⟩,⟨Z807,Z1810,Z2777,Z3883⟩,⟨Z1022,(R u100 Z2043 100),(R u121 Z2940 121),Z3998⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4003,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u21 (R Z1059 u5 5) 21),(R u100 Z2048 100),(R u121 Z2945 121)⟩,⟨⟨(R Z296 u69 69),Z4086,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u121 Z1268 121),(R u106 Z2368 106),Z3318⟩,⟨Z556,Z1549,(R Z2618 u59 59),Z3670⟩,⟨(R u76 Z814 76),(R u100 Z1848 100),Z2793,Z3899⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4024,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1104 85),(R u121 Z2102 121),Z3052⟩,⟨⟨Z402,Z4127,Z402,Z402⟩,Z1393,(R u63 Z2394 63),Z3441⟩,⟨Z647,(R Z1604 u127 127),Z2658,Z3776⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1895 101),(R u63 Z2824 63),Z3942⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4043,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1145 21),(R Z2217 u108 108),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z465,Z4145,Z465,Z465⟩,(R u85 Z1481 85),(R u44 Z2436 44),Z3522⟩,⟨Z720,(R u37 (R u1 Z1678 1) 37),Z2684,Z3826⟩,⟨Z932,(R u101 Z1938 101),Z2887,Z3962⟩⟩,⟨⟨⟨(R u100 Z174 100),(R Z4062 u27 27),(R u100 Z174 100),(R u100 Z174 100)⟩,Z1200,Z2325,(R (R u63 (R Z3233 u59 59) 63) u64 64)⟩,⟨Z512,Z1518,(R Z2562 u58 58),Z3618⟩,⟨Z780,Z1782,(R u101 (R u85 Z2745 85) 101),Z3868⟩,⟨Z985,(R u101 Z1996 101),(R u57 Z2927 57),Z3982⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4008,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1064 85),Z2053,(R u121 Z2977 121)⟩,⟨⟨Z333,Z4090,Z333,Z333⟩,Z1288,(R u106 Z2372 106),Z3327⟩,⟨(R u76 Z593 76),(R u63 Z1562 63),Z2641,Z3726⟩,⟨Z819,(R (R u100 Z1865 100) u108 108),Z2797,Z3903⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4028,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1108 85),(R u106 Z2161 106),(R Z3099 u108 108)⟩,⟨⟨Z406,Z4131,Z406,Z406⟩,(R u92 (R u76 Z1428 76) 92),(R u63 Z2402 63),Z3488⟩,⟨(R Z668 u69 69),(R Z1627 u28 28),(R Z2668 u36 36),Z3784⟩,⟨Z896,(R u37 Z1906 37),Z2842,Z3946⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4047,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1168 85),(R Z2221 u108 108),(R Z3183 u58 58)⟩,⟨⟨(R u76 Z488 76),Z4150,(R u76 Z488 76),(R u76 Z488 76)⟩,Z1501,Z2464,Z3564⟩,⟨Z748,(R u101 (R u65 Z1704 65) 101),(R u100 Z2689 100),Z3830⟩,⟨Z946,Z1957,Z2903,Z3966⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4069,(R u76 Z178 76),(R u76 Z178 76)⟩,Z1217,Z2343,Z3302⟩,⟨(R u76 Z541 76),Z1530,Z2579,Z3635⟩,⟨Z787,(R u100 Z1797 100),Z2765,Z3876⟩,⟨(R Z1010 u28 28),(R u101 Z2000 101),(R u121 Z2932 121),(R Z3986 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4012,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1073 85),Z2057,(R u121 Z2981 121)⟩,⟨⟨Z344,Z4096,Z344,Z344⟩,(R (R Z1312 u28 28) u58 58),Z2379,Z3335⟩,⟨(R u92 (R u76 Z603 76) 92),(R Z1574 u27 27),Z2645,Z3735⟩,⟨Z827,(R (R u100 Z1869 100) u108 108),Z2804,Z3909⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4032,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1112 85),(R (R u106 Z2167 106) u108 108),(R u57 Z3112 57)⟩,⟨⟨(R u65 Z434 65),Z4136,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u92 (R u76 Z1434 76) 92),Z2415,Z3505⟩,⟨Z678,(R (R Z1632 u28 28) u64 64),Z2675,Z3810⟩,⟨Z901,(R u37 Z1911 37),(R Z2858 u127 127),Z3952⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4052 u27 27),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1188,(R u37 Z2281 37),Z3205⟩,⟨⟨(R u106 Z495 106),Z4155,(R u106 Z495 106),(R u106 Z495 106)⟩,Z1510,(R Z2484 u108 108),Z3570⟩,⟨Z770,(R u100 Z1750 100),Z2695,Z3858⟩,⟨Z971,(R u37 Z1961 37),Z2908,Z3972⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4073,(R u100 Z183 100),(R u100 Z183 100)⟩,Z1224,(R Z2351 u42 42),Z3307⟩,⟨(R u76 Z545 76),Z1539,Z2590,Z3642⟩,⟨Z797,(R u100 Z1801 100),Z2770,Z3880⟩,⟨(R Z1015 u28 28),Z2025,(R u121 Z2936 121),Z3991⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4018 u27 27),Z35,Z35⟩,(R u21 Z1078 21),(R Z2086 u42 42),(R u121 Z3029 121)⟩,⟨⟨Z353,Z4100,Z353,Z353⟩,Z1331,(R u63 Z2388 63),Z3385⟩,⟨Z618,Z1596,Z2649,Z3761⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1890 101),Z2813,Z3915⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4037,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1133 21),(R u44 Z2175 44),(R u121 Z3138 121)⟩,⟨⟨(R u65 Z443 65),Z4141,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u92 (R u76 Z1440 76) 92),(R Z2429 u127 127),Z3515⟩,⟨Z704,Z1659,Z2680,Z3820⟩,⟨Z925,(R u101 Z1934 101),(R Z2880 u64 64),Z3957⟩⟩,⟨⟨⟨Z139,(R Z4058 u27 27),Z139,Z139⟩,Z1195,(R u101 Z2311 101),Z3209⟩,⟨⟨(R u106 (R u76 Z501 76) 106),Z4159,(R u106 (R u76 Z501 76) 106),(R u106 (R u76 Z501 76) 106)⟩,Z1514,(R u57 Z2490 57),Z3614⟩,⟨Z775,(R u100 Z1754 100),(R u37 (R u21 Z2719 21) 37),Z3862⟩,⟨Z981,(R u101 Z1986 101),(R u57 Z2923 57),Z3977⟩⟩,⟨⟨⟨Z262,Z4077,Z262,Z262⟩,Z1235,(R u106 Z2361 106),(R Z3313 u127 127)⟩,⟨Z550,Z1545,Z2594,Z3661⟩,⟨(R u76 Z808 76),Z1811,Z2778,Z3886⟩,⟨(R u92 Z1023 92),(R u100 Z2044 100),(R u121 Z2941 121),Z3999⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4004,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1060 85),(R u100 Z2049 100),(R u121 Z2973 121)⟩,⟨⟨(R Z298 u69 69),Z4087,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u121 Z1271 121),Z2369,Z3321⟩,⟨Z557,Z1552,(R Z2619 u59 59),Z3701⟩,⟨(R u76 Z815 76),(R u100 Z1850 100),Z2794,Z3900⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4025,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1105 85),(R u121 Z2106 121),(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64)⟩,⟨⟨Z403,Z4128,Z403,Z403⟩,(R u92 Z1421 92),(R u63 Z2398 63),Z3452⟩,⟨Z648,Z1606,Z2660,Z3778⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1896 101),Z2829,Z3943⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4044,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1156 85),(R Z2218 u108 108),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z476,Z4146,Z476,Z476⟩,(R u85 Z1487 85),Z2437,Z3524⟩,⟨Z723,(R u101 (R u65 Z1692 65) 101),(R u100 Z2685 100),Z3827⟩,⟨Z933,(R u101 Z1939 101),Z2888,Z3963⟩⟩,⟨⟨⟨(R u76 Z175 76),(R Z4063 u27 27),(R u76 Z175 76),(R u76 Z175 76)⟩,Z1201,Z2329,(R (R u63 (R Z3234 u59 59) 63) u64 64)⟩,⟨Z525,Z1519,(R Z2563 u58 58),Z3619⟩,⟨Z781,Z1785,(R u101 (R u85 Z2746 85) 101),Z3873⟩,⟨Z989,(R u101 Z1997 101),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4009,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1065 85),(R u100 Z2054 100),(R u121 (R u106 Z2978 106) 121)⟩,⟨⟨Z334,Z4092,Z334,Z334⟩,Z1293,(R u106 Z2373 106),Z3328⟩,⟨(R u92 (R u76 Z597 76) 92),(R u63 Z1563 63),Z2642,Z3727⟩,⟨(R u76 Z820 76),(R (R u100 Z1866 100) u108 108),Z2798,Z3904⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4029,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1109 85),(R (R u106 Z2164 106) u108 108),Z3105⟩,⟨⟨(R u1 Z408 1),Z4133,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u92 Z1429 92),Z2409,Z3489⟩,⟨(R Z669 u69 69),(R (R Z1628 u28 28) u64 64),(R Z2672 u36 36),Z3789⟩,⟨Z897,(R u37 Z1907 37),Z2851,Z3947⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4048,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1169 85),(R u44 Z2229 44),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u106 (R u76 Z489 76) 106),Z4151,(R u106 (R u76 Z489 76) 106),(R u106 (R u76 Z489 76) 106)⟩,Z1504,Z2475,Z3566⟩,⟨Z749,Z1712,(R u100 Z2690 100),Z3833⟩,⟨(R Z957 u27 27),Z1958,Z2904,Z3967⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4070,(R u100 Z180 100),(R u100 Z180 100)⟩,Z1218,Z2344,Z3304⟩,⟨(R u76 Z542 76),Z1532,Z2586,Z3637⟩,⟨Z791,(R u100 Z1798 100),Z2766,Z3877⟩,⟨(R Z1011 u28 28),Z2009,(R u121 Z2933 121),Z3987⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4013,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 (R Z1075 u69 69) 85),Z2061,(R u121 (R u106 Z2982 106) 121)⟩,⟨⟨Z346,Z4097,Z346,Z346⟩,(R Z1313 u58 58),Z2382,Z3339⟩,⟨(R u92 (R u76 Z605 76) 92),Z1582,Z2646,Z3745⟩,⟨Z830,(R (R u100 Z1870 100) u108 108),Z2806,Z3910⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4034 u27 27),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1128,(R u106 Z2168 106),(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨(R u65 Z437 65),Z4137,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u92 (R u76 Z1436 76) 92),Z2417,Z3509⟩,⟨Z684,(R u92 Z1637 92),(R u100 Z2676 100),Z3816⟩,⟨Z903,(R u37 Z1913 37),Z2859,Z3953⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4055 u27 27),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1189,Z2299,Z3206⟩,⟨⟨(R u76 Z496 76),Z4156,(R u76 Z496 76),(R u76 Z496 76)⟩,Z1511,(R Z2486 u108 108),Z3598⟩,⟨Z771,(R u100 Z1751 100),Z2700,Z3859⟩,⟨Z972,(R u37 Z1970 37),Z2909,Z3973⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4074,(R u76 Z184 76),(R u76 Z184 76)⟩,Z1227,(R u106 Z2356 106),Z3309⟩,⟨(R u76 Z546 76),Z1541,Z2591,Z3644⟩,⟨(R u76 Z804 76),Z1808,Z2771,Z3881⟩,⟨(R u92 Z1017 92),Z2026,(R u121 Z2937 121),Z3992⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4019,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1080 21),(R u121 (R u106 Z2093 106) 121),(R u121 Z3039 121)⟩,⟨⟨Z366,Z4124,Z366,Z366⟩,Z1339,Z2389,Z3408⟩,⟨Z619,(R Z1601 u127 127),Z2651,Z3762⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1891 101),(R u63 Z2814 63),Z3916⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4040,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1140 21),(R u44 Z2179 44),Z3158⟩,⟨⟨(R u65 Z446 65),Z4142,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u92 Z1442 92),(R Z2432 u127 127),Z3517⟩,⟨Z715,(R u37 (R u1 Z1666 1) 37),(R u100 Z2681 100),Z3821⟩,⟨Z928,(R u101 Z1935 101),(R Z2881 u64 64),Z3958⟩⟩,⟨⟨⟨Z141,(R Z4059 u27 27),Z141,Z141⟩,Z1196,(R u101 Z2313 101),Z3210⟩,⟨⟨(R u106 Z503 106),Z4162,(R u106 Z503 106),(R u106 Z503 106)⟩,Z1515,(R u121 Z2516 121),Z3615⟩,⟨Z776,(R u106 Z1755 106),(R u37 (R u21 Z2720 21) 37),Z3863⟩,⟨Z982,(R u101 Z1987 101),(R u57 Z2924 57),Z3978⟩⟩,⟨⟨⟨Z284,Z4083,Z284,Z284⟩,(R u57 Z1242 57),(R u106 Z2362 106),(R Z3314 u127 127)⟩,⟨Z551,Z1546,Z2607,Z3663⟩,⟨(R u76 Z809 76),Z1817,Z2790,Z3896⟩,⟨(R u92 Z1033 92),Z2045,(R u121 Z2942 121),Z4000⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
